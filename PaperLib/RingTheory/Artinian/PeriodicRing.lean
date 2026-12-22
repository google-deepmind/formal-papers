/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Nilpotent.Defs
public import PaperLib.RingTheory.Artinian.StronglyPiRegular
public import PaperLib.RingTheory.GeneralizedInverse.Drazin

import Mathlib.RingTheory.Ideal.GoingUp
import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Periodic Rings, $\pi$-UU Rings, Chacron's Criterion, and Matrix Strong $\pi$-Regularity

This module develops periodic semirings and rings (`Ring.IsPeriodicRing`), $\pi$-UU rings
(`Ring.IsPiUURing`), the bridge between strong $\pi$-regularity and universal Drazin
invertibility, the prime-equals-maximal characterization and integral/matrix stability of
commutative strongly $\pi$-regular rings (Borooah--Diesl--Dorsey 2008), Chacron's periodicity
criterion (1969) / Bell's theorem (1980), and the Cui--Danchev characterization of periodic
rings as strongly $\pi$-regular $\pi$-UU rings (2020). All definitions and theorems in this
module are formalized unconditionally under standard Lean axioms.

## Main definitions

- `Ring.IsPeriodicRing`, `Ring.isPeriodicRing_iff`: periodic semirings (`a ^ m = a ^ n` for
  some `1 ≤ n < m`).
- `Ring.IsPiUURing`, `Ring.isPiUURing_iff`: $\pi$-UU rings (every unit has a positive power
  `u ^ n` with `u ^ n - 1` nilpotent).

## Main results

- `RingEquiv.isPeriodicRing_iff`, `Subsingleton.instIsPeriodicRing`,
  `Finite.instIsPeriodicRing`, `RingEquiv.isPiUURing_iff`: isomorphism invariance and finiteness
  instances.
- `Ring.isStronglyPiRegular_iff_forall_isDrazinInvertible`,
  `IsStronglyPiRegular.isNilpotent_of_mem_jacobson`: Drazin-invertibility characterization and
  nilpotency of the Jacobson radical in strongly $\pi$-regular rings.
- `CommRing.isStronglyPiRegular_iff_forall_isPrime_isMaximal`,
  `CommRing.isStronglyPiRegular_of_isIntegral`, `CommRing.isStronglyPiRegular_matrix`: Krull
  dimension zero characterization, integral-extension ascent, and Borooah--Diesl--Dorsey matrix
  strong $\pi$-regularity over commutative strongly $\pi$-regular rings.
- `Ring.isPeriodicRing_of_forall_exists_pow_eq_pow_succ_mul_aeval`,
  `Ring.isPeriodicRing_of_forall_isNilpotent_sub_pow`,
  `Ring.IsPeriodicRing.toIsStronglyPiRegular`, `Ring.IsPeriodicRing.toIsPiUURing`,
  `Ring.isPeriodicRing_iff_isStronglyPiRegular_and_isPiUURing`,
  `CommRing.pow_eq_self_quotient_jacobson_of_forall_isNilpotent_sub_pow`: Chacron's criterion,
  nilpotent-defect periodicity, Cui--Danchev equivalence, and quotient power identity modulo
  the Jacobson radical.
- `ZMod.isPeriodicRing`, `Int.isPiUURing`, `Int.not_isPeriodicRing`, `Rat.not_isPiUURing`,
  `Rat.not_isPeriodicRing`: concrete positive and negative separation witnesses.

## References

- M. Chacron, *On a Theorem of Herstein*, Canad. J. Math. **21** (1969), 1348--1353,
  `doi:10.4153/cjm-1969-148-5`.
- H. E. Bell, *On commutativity of periodic rings and near-rings*, Acta Math. Acad. Sci. Hungar.
  **36** (1980), 293--302, `doi:10.1007/bf01898145`.
- G. Borooah, A. J. Diesl, and T. J. Dorsey, *Strongly clean matrix rings over commutative local
  rings*, J. Pure Appl. Algebra **212** (2008), 281--296, `doi:10.1016/j.jpaa.2007.05.020`.
- I. Kaplansky, *Topological Representation of Algebras. II*, Trans. Amer. Math. Soc. **68**
  (1950), 62--75, `doi:10.1090/s0002-9947-1950-0032612-4`.
- M. P. Drazin, *Pseudo-Inverses in Associative Rings and Semigroups*, Amer. Math. Monthly
  **65** (1958), 506--514, `doi:10.1080/00029890.1958.11991949`.
- J. Cui and P. Danchev, *Some new characterizations of periodic rings*, J. Algebra Appl. **19**
  (2020), 2050235.
* Jian Cui, Peter Danchev, Yuedi Zeng, *Some New Results on Pseudo n-Strong Drazin Inverses in
  Rings*, arXiv:2312.02347 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### Periodic semirings and $\pi$-UU rings -/

section PeriodicAndPiUUDefs

namespace Ring

/-- A semiring `R` is **periodic** (`Ring.IsPeriodicRing R`) if for every `a : R` there exist
natural numbers `1 ≤ n < m` such that `a ^ m = a ^ n`. -/
class IsPeriodicRing (R : Type*) [Semiring R] : Prop where
  /-- Every element has two distinct positive powers that coincide. -/
  exists_pow_eq_pow : ∀ a : R, ∃ m n : ℕ, 1 ≤ n ∧ n < m ∧ a ^ m = a ^ n

/-- Characterization of `Ring.IsPeriodicRing` via coinciding positive powers. -/
@[simp, grind =]
theorem isPeriodicRing_iff {R : Type*} [Semiring R] :
    IsPeriodicRing R ↔ ∀ a : R, ∃ m n : ℕ, 1 ≤ n ∧ n < m ∧ a ^ m = a ^ n :=
  ⟨fun h ↦ h.exists_pow_eq_pow, fun h ↦ ⟨h⟩⟩

/-- A ring `R` is **$\pi$-UU** (`Ring.IsPiUURing R`) if every unit `u : R` has a positive power
`u ^ n` (`1 ≤ n`) whose difference from `1` is nilpotent. -/
class IsPiUURing (R : Type*) [Ring R] : Prop where
  /-- Every unit has a positive unipotent power. -/
  exists_pow_sub_one_isNilpotent :
    ∀ u : R, IsUnit u → ∃ n : ℕ, 1 ≤ n ∧ IsNilpotent (u ^ n - 1)

/-- Characterization of `Ring.IsPiUURing` via unipotent positive powers of units. -/
@[simp, grind =]
theorem isPiUURing_iff {R : Type*} [Ring R] :
    IsPiUURing R ↔ ∀ u : R, IsUnit u → ∃ n : ℕ, 1 ≤ n ∧ IsNilpotent (u ^ n - 1) :=
  ⟨fun h ↦ h.exists_pow_sub_one_isNilpotent, fun h ↦ ⟨h⟩⟩

end Ring

private lemma RingEquiv.isPeriodicRing_of_equiv {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (h : Ring.IsPeriodicRing R) : Ring.IsPeriodicRing S where
  exists_pow_eq_pow b := by
    obtain ⟨m, n, hn, hnm, heq⟩ := h.exists_pow_eq_pow (e.symm b)
    exact ⟨m, n, hn, hnm, by simpa [map_pow] using congrArg e heq⟩

/-- A ring isomorphism between semirings preserves and reflects periodicity. -/
theorem RingEquiv.isPeriodicRing_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    Ring.IsPeriodicRing R ↔ Ring.IsPeriodicRing S :=
  ⟨e.isPeriodicRing_of_equiv, e.symm.isPeriodicRing_of_equiv⟩

namespace Subsingleton

/-- Every subsingleton semiring is periodic. -/
instance (priority := 100) instIsPeriodicRing {R : Type*} [Semiring R] [Subsingleton R] :
    Ring.IsPeriodicRing R where
  exists_pow_eq_pow a := ⟨2, 1, le_rfl, by omega, Subsingleton.elim (a ^ 2) (a ^ 1)⟩

end Subsingleton

namespace Finite

/-- Every finite semiring is periodic by the pigeonhole principle on positive powers. -/
instance (priority := 100) instIsPeriodicRing {R : Type*} [Semiring R] [Finite R] :
    Ring.IsPeriodicRing R where
  exists_pow_eq_pow a := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ a ^ (k + 1))
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    exact ⟨j + 1, i + 1, by omega, by omega, heq.symm⟩

end Finite

private lemma RingEquiv.isPiUURing_of_equiv {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (h : Ring.IsPiUURing R) : Ring.IsPiUURing S where
  exists_pow_sub_one_isNilpotent u hu := by
    obtain ⟨n, hn, hnil⟩ := h.exists_pow_sub_one_isNilpotent (e.symm u) (hu.map e.symm)
    refine ⟨n, hn, ?_⟩
    simpa [map_sub, map_pow, map_one] using hnil.map (e : R →+* S)

/-- A ring isomorphism preserves and reflects the $\pi$-UU property. -/
theorem RingEquiv.isPiUURing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.IsPiUURing R ↔ Ring.IsPiUURing S :=
  ⟨e.isPiUURing_of_equiv, e.symm.isPiUURing_of_equiv⟩

end PeriodicAndPiUUDefs

/-! ### Strongly $\pi$-regular bridges and commutative matrix strong $\pi$-regularity -/

section StronglyPiRegularBridges

namespace Ring

/-- A semiring is strongly $\pi$-regular if and only if every element is Drazin invertible. -/
@[grind =]
theorem isStronglyPiRegular_iff_forall_isDrazinInvertible {R : Type*} [Semiring R] :
    IsStronglyPiRegular R ↔ ∀ a : R, IsDrazinInvertible a := by
  refine ⟨fun h a ↦ ?_, fun h ↦ ⟨fun a ↦ ?_⟩⟩
  · obtain ⟨n, _, c, hac, ha⟩ := h.exists_commute_pow_eq_pow_succ_mul a
    exact hac.isDrazinInvertible_of_pow_succ_mul_eq ha.symm
  · obtain ⟨x, k, hx⟩ := h a
    exact ⟨k + 1, by omega, x, hx.commute, (hx.mul_pow_succ_eq_pow (Nat.le_succ k)).symm⟩

end Ring

/-- Every element of the Jacobson radical of a strongly $\pi$-regular ring is nilpotent. -/
theorem IsStronglyPiRegular.isNilpotent_of_mem_jacobson {R : Type*} [Ring R]
    [IsStronglyPiRegular R] {x : R} (hx : x ∈ Ring.jacobson R) : IsNilpotent x := by
  obtain ⟨n, _, c, -, hxn⟩ := IsStronglyPiRegular.exists_commute_pow_eq_mul_pow_succ x
  have h0 : (1 + (-c) * x) * x ^ n = 0 := by
    rw [add_mul, one_mul, neg_mul, neg_mul, mul_assoc, ← pow_succ', ← hxn, add_neg_cancel]
  obtain ⟨u, hu⟩ := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) (-c)
  refine ⟨n, ?_⟩
  rw [← hu] at h0
  simpa using congrArg (fun y ↦ (↑u⁻¹ : R) * y) h0

/-- A commutative ring is strongly $\pi$-regular if and only if every prime ideal is maximal
(equivalently, it has Krull dimension zero). -/
@[grind =]
theorem CommRing.isStronglyPiRegular_iff_forall_isPrime_isMaximal {R : Type*} [CommRing R] :
    IsStronglyPiRegular R ↔ ∀ P : Ideal R, P.IsPrime → P.IsMaximal := by
  refine ⟨fun h P hP ↦ ?_, fun hmax ↦ ⟨fun a ↦ ?_⟩⟩
  · rw [Ideal.isMaximal_iff]
    refine ⟨hP.one_notMem, fun J x hPJ hxP hxJ ↦ ?_⟩
    obtain ⟨n, _, c, -, hxn⟩ := h.exists_commute_pow_eq_mul_pow_succ x
    have hmul : x ^ n * (1 - c * x) = 0 := by
      have : x ^ n * (1 - c * x) = x ^ n - c * x ^ (n + 1) := by ring
      rw [this, ← hxn, sub_self]
    have hmem : 1 - c * x ∈ P :=
      (hP.mem_or_mem_of_mul_eq_zero hmul).resolve_left fun hpow ↦
        hxP (hP.mem_of_pow_mem n hpow)
    have h1 : (1 - c * x) + c * x = 1 := by ring
    exact h1 ▸ J.add_mem (hPJ hmem) (J.mul_mem_left c hxJ)
  · let M : Submonoid R :=
      { carrier := {x : R | ∃ k : ℕ, ∃ c : R, x = a ^ k * (1 - a * c)}
        one_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨k₁, c₁, rfl⟩ ⟨k₂, c₂, rfl⟩
          exact ⟨k₁ + k₂, c₁ + c₂ - a * c₁ * c₂, by rw [pow_add]; ring⟩ }
    by_cases h0 : (0 : R) ∈ M
    · obtain ⟨k, c, hkc⟩ := h0
      refine ⟨k + 1, by omega, c, Commute.all a c, ?_⟩
      have hmul : a * (a ^ k * (1 - a * c)) = 0 := by rw [← hkc, mul_zero]
      have hsub : a ^ (k + 1) - c * a ^ (k + 1 + 1) = a * (a ^ k * (1 - a * c)) := by ring
      exact sub_eq_zero.mp (hsub.trans hmul)
    · have hdisj : Disjoint ((⊥ : Ideal R) : Set R) (M : Set R) := by
        rw [Set.disjoint_left]
        intro x hx
        rw [SetLike.mem_coe, Ideal.mem_bot] at hx
        exact hx ▸ h0
      obtain ⟨P, hP, _, hPM⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) M hdisj
      have haM : a ∈ M := ⟨1, 0, by simp⟩
      have haP : a ∉ P := fun haP ↦ Set.disjoint_left.mp hPM haP haM
      obtain ⟨c, i, hiP, hci⟩ := (hmax P hP).exists_inv haP
      have hi_eq : i = 1 - a * c := by
        have : i = (c * a + i) - a * c := by ring
        rw [this, hci]
      have hiM : i ∈ M := ⟨0, c, by simpa using hi_eq⟩
      exact absurd hiM (Set.disjoint_left.mp hPM hiP)

/-- An integral extension of a commutative strongly $\pi$-regular ring is strongly
$\pi$-regular. -/
theorem CommRing.isStronglyPiRegular_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [IsStronglyPiRegular R] : IsStronglyPiRegular S := by
  rw [CommRing.isStronglyPiRegular_iff_forall_isPrime_isMaximal]
  intro P hP
  have hunder : (P.under R).IsMaximal :=
    CommRing.isStronglyPiRegular_iff_forall_isPrime_isMaximal.mp ‹IsStronglyPiRegular R›
      (P.under R) (hP.under R)
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under P hunder

/-- **Borooah--Diesl--Dorsey theorem**: over a commutative strongly $\pi$-regular ring `R`,
every matrix ring `Matrix (Fin n) (Fin n) R` is strongly $\pi$-regular. -/
theorem CommRing.isStronglyPiRegular_matrix {R : Type*} [CommRing R] [IsStronglyPiRegular R]
    (n : ℕ) : IsStronglyPiRegular (Matrix (Fin n) (Fin n) R) where
  exists_commute_pow_eq_mul_pow_succ A := by
    let S : Subalgebra R (Matrix (Fin n) (Fin n) R) :=
      Algebra.adjoin R ({A} : Set (Matrix (Fin n) (Fin n) R))
    have hcommA : ∀ x ∈ S, Commute x A := fun x hx ↦ by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · intro y hy
        rw [Set.mem_singleton_iff.mp hy]
      · intro r
        exact Algebra.commutes r A
      · intro y z _ _ ihy ihz
        exact ihy.add_left ihz
      · intro y z _ _ ihy ihz
        exact ihy.mul_left ihz
    have hcommS : ∀ x y : S, x * y = y * x := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      apply Subtype.ext
      change x * y = y * x
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact (hcommA y hy).symm.eq
      · intro r
        exact Algebra.commutes r y
      · intro z₁ z₂ _ _ ih₁ ih₂
        rw [add_mul, mul_add, ih₁, ih₂]
      · intro z₁ z₂ _ _ ih₁ ih₂
        rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    let instCommRingS : CommRing S := { (inferInstance : Ring S) with mul_comm := hcommS }
    have instIsIntegralRS : Algebra.IsIntegral R S := ⟨fun ⟨x, hx⟩ ↦ by
      refine Algebra.adjoin_induction
        (p := fun y hy ↦ IsIntegral R (⟨y, hy⟩ : S)) ?_ ?_ ?_ ?_ hx
      · intro y hy
        have hyA : y = A := Set.mem_singleton_iff.mp hy
        subst hyA
        refine ⟨y.charpoly, Matrix.charpoly_monic y, Subtype.ext ?_⟩
        rw [← Polynomial.aeval_def]
        have hval := Polynomial.aeval_algHom_apply S.val
          (⟨y, Algebra.subset_adjoin (Set.mem_singleton y)⟩ : S) y.charpoly
        exact hval.symm.trans (Matrix.aeval_self_charpoly y)
      · intro r
        exact isIntegral_algebraMap (x := r)
      · intro y z hy hz ihy ihz
        exact ihy.add ihz
      · intro y z hy hz ihy ihz
        exact ihy.mul ihz⟩
    have hS : IsStronglyPiRegular S :=
      CommRing.isStronglyPiRegular_of_isIntegral (R := R) (S := S)
    let aS : S := ⟨A, Algebra.subset_adjoin rfl⟩
    obtain ⟨k, hk, B, hAB, hpow⟩ := hS.exists_commute_pow_eq_mul_pow_succ aS
    refine ⟨k, hk, B.val, congrArg Subtype.val hAB.eq, ?_⟩
    simpa [aS] using congrArg Subtype.val hpow

end StronglyPiRegularBridges

/-! ### Chacron's criterion, Cui--Danchev equivalence, and corollaries -/

section ChacronAndCorollaries

private lemma exists_pos_natCast_eq_zero_of_forall_pow_eq_pow_succ_mul_aeval
    {R : Type*} [Ring R]
    (h : ∀ a : R, ∃ l : ℕ, 1 ≤ l ∧ ∃ f : Polynomial ℤ,
      a ^ l = a ^ (l + 1) * Polynomial.aeval a f) :
    ∃ N : ℕ, 1 ≤ N ∧ ((N : ℕ) : R) = 0 := by
  obtain ⟨l, _, f, hf⟩ := h (2 : R)
  have haeval : Polynomial.aeval (2 : R) f = ((f.eval 2 : ℤ) : R) := by
    have h2 : (2 : R) = algebraMap ℤ R 2 := by simp
    rw [h2, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
    rfl
  let z : ℤ := (2 : ℤ) ^ l * (1 - 2 * f.eval 2)
  have hz_ne : z ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero l (by decide)) ?_
    omega
  have hz_zero : (z : R) = 0 := by
    have hcast : (z : R) = (2 : R) ^ l - (2 : R) ^ (l + 1) * Polynomial.aeval (2 : R) f := by
      rw [haeval]
      push_cast [z]
      rw [mul_sub, mul_one, pow_succ, mul_assoc]
    rw [hcast, ← hf, sub_self]
  refine ⟨z.natAbs, Int.natAbs_pos.mpr hz_ne, ?_⟩
  rcases Int.natAbs_eq z with hpos | hneg
  · have := congrArg (Int.cast (R := R)) hpos.symm
    simpa [hz_zero] using this
  · have := congrArg (Int.cast (R := R)) hneg.symm
    have hneg0 : -((z.natAbs : ℕ) : R) = 0 := by simpa [hz_zero] using this
    exact neg_eq_zero.mp hneg0

private lemma zsmul_eq_mod_nsmul {R : Type*} [Ring R] {N : ℕ} (hNpos : 0 < N)
    (hN0 : ((N : ℕ) : R) = 0) (k : ℤ) (x : R) :
    k • x = (k % (N : ℤ)).toNat • x := by
  have hNsmul : (N : ℤ) • x = 0 := by
    rw [natCast_zsmul, nsmul_eq_mul, hN0, zero_mul]
  have hmod_nonneg : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr (by omega))
  calc
    k • x = ((N : ℤ) * (k / (N : ℤ)) + k % (N : ℤ)) • x := by rw [Int.mul_ediv_add_emod]
    _ = (k / (N : ℤ)) • ((N : ℤ) • x) + (k % (N : ℤ)) • x := by
      rw [add_zsmul, mul_comm (N : ℤ), mul_zsmul]
    _ = (k % (N : ℤ)).toNat • x := by
      rw [hNsmul, smul_zero, zero_add, ← natCast_zsmul, Int.toNat_of_nonneg hmod_nonneg]

private lemma commute_aeval_int {R : Type*} [Ring R] (a : R) (f : Polynomial ℤ) :
    Commute a (Polynomial.aeval a f) := by
  rw [Commute, SemiconjBy]
  calc
    a * Polynomial.aeval a f = Polynomial.aeval a Polynomial.X * Polynomial.aeval a f := by
      rw [Polynomial.aeval_X]
    _ = Polynomial.aeval a (Polynomial.X * f) := (map_mul _ _ _).symm
    _ = Polynomial.aeval a (f * Polynomial.X) := by rw [mul_comm]
    _ = Polynomial.aeval a f * a := by rw [map_mul, Polynomial.aeval_X]

/-- **Chacron's criterion (1969) / Bell's theorem (1980)**: a ring `R` in which every element
`a` satisfies `a ^ l = a ^ (l + 1) * Polynomial.aeval a f` for some `l ≥ 1` and
`f : Polynomial ℤ` is periodic. -/
theorem Ring.isPeriodicRing_of_forall_exists_pow_eq_pow_succ_mul_aeval {R : Type*} [Ring R]
    (h : ∀ a : R, ∃ l : ℕ, 1 ≤ l ∧ ∃ f : Polynomial ℤ,
      a ^ l = a ^ (l + 1) * Polynomial.aeval a f) : Ring.IsPeriodicRing R := by
  -- Step 1: obtain a positive `N` with `(N : R) = 0`.
  obtain ⟨N, hN1, hN0⟩ := exists_pos_natCast_eq_zero_of_forall_pow_eq_pow_succ_mul_aeval h
  have hNpos : 0 < N := by omega
  -- Step 2: fix `a` and split along the idempotent `e = (a * b) ^ l`.
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨l, hl1, f, ha⟩ := h a
  let b : R := Polynomial.aeval a f
  have hab : Commute a b := commute_aeval_int a f
  let e : R := (a * b) ^ l
  have he_eq : e = a ^ l * b ^ l := hab.mul_pow l
  have hal_add : a ^ l = a ^ (l + l) * b ^ l := pow_eq_pow_add_mul_pow ha l
  have hae_pow : a ^ l * e = a ^ l := by
    rw [he_eq, ← mul_assoc, ← pow_add, ← hal_add]
  have hbe_comm : Commute b e := (hab.symm.mul_right (Commute.refl b)).pow_right l
  have hae_comm : Commute a e := ((Commute.refl a).mul_right hab).pow_right l
  have he_idem : IsIdempotentElem e := by
    rw [IsIdempotentElem]
    calc
      e * e = (a ^ l * b ^ l) * e := by rw [he_eq]
      _ = (a ^ l * e) * b ^ l := by rw [mul_assoc, (hbe_comm.pow_left l).eq, ← mul_assoc]
      _ = e := by rw [hae_pow, he_eq]
  let u : R := a * e
  let v : R := b * e
  have huv_comm : Commute u v :=
    (hab.mul_left hbe_comm.symm).mul_right (hae_comm.mul_left (Commute.refl e))
  have hue : u * e = u := by rw [mul_assoc, he_idem.eq]
  have huv : u * v = e := by
    calc
      u * v = a * b * e := by
        rw [mul_assoc a e (b * e), ← mul_assoc e b e, hbe_comm.symm.eq, mul_assoc b e e,
          he_idem.eq, ← mul_assoc]
      _ = (a ^ (l + 1) * b) * b ^ l := by
        rw [he_eq, ← mul_assoc (a * b), mul_assoc a b (a ^ l), (hab.pow_left l).symm.eq,
          ← mul_assoc a (a ^ l) b, ← pow_succ', mul_assoc]
      _ = e := by rw [← ha, he_eq]
  have huv_pow : ∀ k : ℕ, 1 ≤ k → u ^ k * v ^ k = e := fun k hk ↦ by
    rw [← huv_comm.mul_pow, huv]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact he_idem.pow_succ_eq t
  have hu_pow_e : ∀ k : ℕ, 1 ≤ k → u ^ k * e = u ^ k := fun k hk ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ, mul_assoc, hue]
  -- Step 3: apply `h` to `v` to derive a monic integral relation for `u`.
  obtain ⟨m, hm1, g, hv⟩ := h v
  let d : ℕ := g.natDegree
  let powU : ℕ → R := fun j ↦ match j with | 0 => e | k + 1 => u ^ (k + 1)
  have hu_mul_powU : ∀ j : ℕ, u * powU j = powU (j + 1) := fun j ↦ by
    cases j with
    | zero => simpa [powU] using hue
    | succ k => simp [powU, pow_succ']
  have huv_sub : ∀ k j : ℕ, 1 ≤ k → j ≤ k → u ^ k * v ^ j = powU (k - j) :=
    fun k j hk hjk ↦ by
      rcases j with _ | j
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp [powU]
      · by_cases heq : j + 1 = k
        · subst heq
          simp [powU, huv_pow (j + 1) (by omega)]
        · have hpos : 1 ≤ k - (j + 1) := by omega
          calc
            u ^ k * v ^ (j + 1) = u ^ (k - (j + 1)) * (u ^ (j + 1) * v ^ (j + 1)) := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjk]
            _ = u ^ (k - (j + 1)) := by rw [huv_pow (j + 1) (by omega), hu_pow_e _ hpos]
            _ = powU (k - (j + 1)) := by
              obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - (j + 1) ≠ 0)
              rw [ht]
  have hrel : powU (d + 1) = ∑ j : Fin (d + 1), g.coeff (d - j.val) • powU j.val := by
    have hlhs : u ^ (m + 1 + d) * v ^ m = powU (d + 1) := by
      rw [huv_sub (m + 1 + d) m (by omega) (by omega), Nat.add_assoc, Nat.add_sub_cancel_left,
        Nat.add_comm]
    have hsum :
        u ^ (m + 1 + d) * (v ^ (m + 1) * Polynomial.aeval v g) =
          ∑ i ∈ Finset.range (d + 1), g.coeff i • powU (d - i) := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← mul_assoc,
        (Algebra.commutes (g.coeff i) _).symm, mul_assoc (algebraMap ℤ R _),
        mul_assoc (u ^ (m + 1 + d)), ← pow_add,
        huv_sub (m + 1 + d) (m + 1 + i) (by omega) (by omega)]
      congr 2; omega
    have hreflect :
        ∑ i ∈ Finset.range (d + 1), g.coeff i • powU (d - i) =
          ∑ j ∈ Finset.range (d + 1), g.coeff (d - j) • powU j := by
      have := Finset.sum_range_reflect (fun i ↦ g.coeff i • powU (d - i)) (d + 1)
      rw [← this]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : d + 1 - 1 - j = d - j := by omega
      have h2 : d - (d - j) = j := by omega
      rw [h1, h2]
    rw [← hlhs, hv, hsum, hreflect, ← Fin.sum_univ_eq_sum_range]
  -- Step 4: every `powU k` lies in the finite image of `Fin (d + 1) → Fin N`.
  let evalVec : (Fin (d + 1) → Fin N) → R := fun r ↦ ∑ j : Fin (d + 1), (r j : ℕ) • powU j.val
  have hreduce : ∀ w : Fin (d + 1) → ℤ, ∃ r : Fin (d + 1) → Fin N,
      (∑ j : Fin (d + 1), w j • powU j.val) = evalVec r := fun w ↦ by
    refine ⟨fun j ↦ ⟨(w j % (N : ℤ)).toNat, ?_⟩, ?_⟩
    · have hlt := Int.emod_lt_of_pos (w j) (Int.natCast_pos.mpr hNpos)
      have hnn := Int.emod_nonneg (w j) (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hNpos))
      exact Int.ofNat_lt.mp (by rwa [Int.toNat_of_nonneg hnn])
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact zsmul_eq_mod_nsmul hNpos hN0 (w j) (powU j.val)
  have hpowU_mem : ∀ k : ℕ, ∃ r : Fin (d + 1) → Fin N, powU k = evalVec r := by
    intro k
    induction k with
    | zero =>
      obtain ⟨r, hr⟩ := hreduce (fun j ↦ if j.val = 0 then (1 : ℤ) else 0)
      refine ⟨r, ?_⟩
      rw [← hr, Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp
      · intro j _ hj0
        have : j.val ≠ 0 := fun h0 ↦ hj0 (Fin.ext h0)
        simp [this]
      · simp
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      have hstep : powU (k + 1) =
          (∑ i : Fin d, ((r i.castSucc : ℕ) : ℤ) • powU (i.val + 1)) +
            ((r (Fin.last d) : ℕ) : ℤ) • powU (d + 1) := by
        rw [← hu_mul_powU k, hr]
        simp only [evalVec, Fin.sum_univ_castSucc, mul_add, Finset.mul_sum, mul_smul_comm,
          hu_mul_powU, natCast_zsmul, Fin.val_castSucc, Fin.val_last]
      let w : Fin (d + 1) → ℤ := fun j ↦
        (if hj : j.val = 0 then 0 else ((r ⟨j.val - 1, by omega⟩ : ℕ) : ℤ)) +
          ((r (Fin.last d) : ℕ) : ℤ) * g.coeff (d - j.val)
      obtain ⟨r', hr'⟩ := hreduce w
      refine ⟨r', ?_⟩
      rw [← hr', hstep, hrel, Finset.smul_sum]
      simp only [w, add_zsmul, Finset.sum_add_distrib, mul_zsmul]
      congr 1
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, zero_zsmul, zero_add, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      rfl
  -- Step 5: pigeonhole on positive powers of `u` yields `u ^ r = e` and `a ^ (l + r) = a ^ l`.
  choose φ hφ using fun k : ℕ ↦ hpowU_mem (k + 1)
  obtain ⟨p, q, hpq, hφeq⟩ := Finite.exists_ne_map_eq_of_infinite φ
  have hupq : u ^ (p + 1) = u ^ (q + 1) := by
    have hp := hφ p
    have hq := hφ q
    simp only [powU] at hp hq
    rw [hp, hφeq, ← hq]
  wlog hlt : p < q generalizing p q
  · exact this q p hpq.symm hφeq.symm hupq.symm (by omega)
  let r : ℕ := q - p
  have hr1 : 1 ≤ r := by omega
  have hur : u ^ r = e := by
    calc
      u ^ r = u ^ r * e := (hu_pow_e r hr1).symm
      _ = u ^ r * (u ^ (p + 1) * v ^ (p + 1)) := by rw [huv_pow (p + 1) (by omega)]
      _ = u ^ (q + 1) * v ^ (p + 1) := by
        rw [← mul_assoc, ← pow_add, show r + (p + 1) = q + 1 by omega]
      _ = u ^ (p + 1) * v ^ (p + 1) := by rw [← hupq]
      _ = e := huv_pow (p + 1) (by omega)
  have he_pow_r : e ^ r = e := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [ht]
    exact he_idem.pow_succ_eq t
  refine ⟨l + r, l, hl1, by omega, ?_⟩
  calc
    a ^ (l + r) = a ^ l * a ^ r := pow_add a l r
    _ = (a ^ l * e) * a ^ r := by rw [hae_pow]
    _ = a ^ l * (a ^ r * e ^ r) := by rw [mul_assoc, (hae_comm.pow_left r).symm.eq, he_pow_r]
    _ = a ^ l * u ^ r := by rw [← hae_comm.mul_pow]
    _ = a ^ l := by rw [hur, hae_pow]

/-- If every element `a` of a ring `R` satisfies `IsNilpotent (a - a ^ (n + 1))` for some
`n ≥ 1`, then `R` is periodic. -/
theorem Ring.isPeriodicRing_of_forall_isNilpotent_sub_pow {R : Type*} [Ring R]
    (h : ∀ a : R, ∃ n : ℕ, 1 ≤ n ∧ IsNilpotent (a - a ^ (n + 1))) :
    Ring.IsPeriodicRing R := by
  refine Ring.isPeriodicRing_of_forall_exists_pow_eq_pow_succ_mul_aeval fun a ↦ ?_
  obtain ⟨n, hn1, k, hk⟩ := h a
  let l : ℕ := k + 1
  have hnil : (a - a ^ (n + 1)) ^ l = 0 := by rw [pow_succ, hk, zero_mul]
  have hfact : a - a ^ (n + 1) = a * (1 - a ^ n) := by
    rw [mul_sub, mul_one, ← pow_succ']
  have hcomm : Commute a (1 - a ^ n) :=
    (Commute.one_right a).sub_right ((Commute.refl a).pow_right n)
  have h0 : a ^ l * (1 - a ^ n) ^ l = 0 := by
    rw [← hcomm.mul_pow, ← hfact, hnil]
  let p : Polynomial ℤ := 1 - (1 - Polynomial.X ^ n) ^ l
  have hp0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [p, zero_pow (by omega : n ≠ 0)]
  obtain ⟨f, hf⟩ := Polynomial.X_dvd_iff.mpr hp0
  have h1 : (1 : Polynomial ℤ) = (1 - Polynomial.X ^ n) ^ l + Polynomial.X * f := by
    rw [← hf]
    simp [p]
  have ha1 : (1 : R) = (1 - a ^ n) ^ l + a * Polynomial.aeval a f := by
    have := congrArg (Polynomial.aeval a) h1
    simpa [map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X] using this
  refine ⟨l, by omega, f, ?_⟩
  calc
    a ^ l = a ^ l * ((1 - a ^ n) ^ l + a * Polynomial.aeval a f) := by rw [← ha1, mul_one]
    _ = a ^ l * (1 - a ^ n) ^ l + a ^ (l + 1) * Polynomial.aeval a f := by
      rw [mul_add, ← mul_assoc, ← pow_succ]
    _ = a ^ (l + 1) * Polynomial.aeval a f := by rw [h0, zero_add]

namespace Ring

namespace IsPeriodicRing

/-- Every periodic semiring is strongly $\pi$-regular. -/
instance (priority := 100) toIsStronglyPiRegular {R : Type*} [Semiring R] [IsPeriodicRing R] :
    IsStronglyPiRegular R where
  exists_commute_pow_eq_mul_pow_succ a := by
    obtain ⟨m, n, hn1, hnm, heq⟩ := IsPeriodicRing.exists_pow_eq_pow a
    refine ⟨n, hn1, a ^ (m - n - 1), (Commute.refl a).pow_right _, ?_⟩
    rw [← pow_add, show m - n - 1 + (n + 1) = m by omega, heq]

/-- Every periodic ring is $\pi$-UU. -/
instance (priority := 100) toIsPiUURing {R : Type*} [Ring R] [IsPeriodicRing R] :
    IsPiUURing R where
  exists_pow_sub_one_isNilpotent u hu := by
    obtain ⟨m, n, _, hnm, heq⟩ := IsPeriodicRing.exists_pow_eq_pow u
    obtain ⟨v, hv⟩ := hu.pow n
    have hmul : (v : R) * u ^ (m - n) = (v : R) * 1 := by
      rw [hv, ← pow_add, Nat.add_sub_cancel' (le_of_lt hnm), heq, mul_one]
    have hur : u ^ (m - n) = 1 := by
      simpa using congrArg (fun x ↦ (↑v⁻¹ : R) * x) hmul
    exact ⟨m - n, by omega, by rw [hur, sub_self]; exact IsNilpotent.zero⟩

end IsPeriodicRing

end Ring

/-- **Cui--Danchev theorem (2020)**: a ring `R` is periodic if and only if it is both strongly
$\pi$-regular and $\pi$-UU. -/
theorem Ring.isPeriodicRing_iff_isStronglyPiRegular_and_isPiUURing {R : Type*} [Ring R] :
    Ring.IsPeriodicRing R ↔ IsStronglyPiRegular R ∧ Ring.IsPiUURing R := by
  refine ⟨fun h ↦ ⟨h.toIsStronglyPiRegular, h.toIsPiUURing⟩, fun ⟨hSPR, hPUU⟩ ↦ ?_⟩
  refine Ring.isPeriodicRing_of_forall_isNilpotent_sub_pow fun a ↦ ?_
  have ha : IsDrazinInvertible a :=
    Ring.isStronglyPiRegular_iff_forall_isDrazinInvertible.mp hSPR a
  let p : R := drazinSpectralIdempotent a
  have hp : IsIdempotentElem p := isIdempotentElem_drazinSpectralIdempotent a
  have hcp : Commute a p := commute_drazinSpectralIdempotent a
  have hnil_ap : IsNilpotent (a * p) := ha.isNilpotent_mul_drazinSpectralIdempotent
  have hu : IsUnit (a + p) := ha.isUnit_add_drazinSpectralIdempotent
  obtain ⟨n, hn1, hnil_u⟩ := hPUU.exists_pow_sub_one_isNilpotent (a + p) hu
  have h1p_idem : IsIdempotentElem (1 - p) := hp.one_sub
  have hca1p : Commute a (1 - p) := (Commute.one_right a).sub_right hcp
  have hcu1p : Commute (a + p) (1 - p) := hca1p.add_left ((Commute.one_right p).sub_right rfl)
  have hap1p : (a + p) ^ n * (1 - p) = a ^ n * (1 - p) := by
    have h1p_pow : (1 - p) ^ n = 1 - p := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact h1p_idem.pow_succ_eq t
    calc
      (a + p) ^ n * (1 - p) = (a + p) ^ n * (1 - p) ^ n := by rw [h1p_pow]
      _ = ((a + p) * (1 - p)) ^ n := (hcu1p.mul_pow n).symm
      _ = (a * (1 - p)) ^ n := by rw [add_mul, hp.mul_one_sub_self, add_zero]
      _ = a ^ n * (1 - p) ^ n := hca1p.mul_pow n
      _ = a ^ n * (1 - p) := by rw [h1p_pow]
  have hterm1 : (a - a ^ (n + 1)) * (1 - p) = (-a * (1 - p)) * ((a + p) ^ n - 1) := by
    calc
      (a - a ^ (n + 1)) * (1 - p) = a * (1 - p) - a * (a ^ n * (1 - p)) := by
        rw [sub_mul, pow_succ', mul_assoc]
      _ = a * (1 - p) - a * ((a + p) ^ n * (1 - p)) := by rw [hap1p]
      _ = a * (1 - p) - a * ((1 - p) * (a + p) ^ n) := by rw [(hcu1p.pow_left n).eq]
      _ = -(a * (1 - p) * ((a + p) ^ n - 1)) := by
        rw [mul_sub (a * (1 - p)), mul_one, mul_assoc a (1 - p), neg_sub]
      _ = (-a * (1 - p)) * ((a + p) ^ n - 1) := by rw [neg_mul, neg_mul]
  have hcomm1 : Commute (-a * (1 - p)) ((a + p) ^ n - 1) := by
    have hca_u : Commute a (a + p) := (Commute.refl a).add_right hcp
    exact ((hca_u.neg_left.mul_left hcu1p.symm).pow_right n).sub_right (Commute.one_right _)
  have hnil1 : IsNilpotent ((a - a ^ (n + 1)) * (1 - p)) := by
    rw [hterm1]
    exact hcomm1.isNilpotent_mul_left hnil_u
  have hterm2 : (a - a ^ (n + 1)) * p = (1 - a ^ n) * (a * p) := by
    rw [sub_mul, sub_mul, one_mul, ← mul_assoc, ← pow_succ]
  have hcomm2 : Commute (1 - a ^ n) (a * p) :=
    ((Commute.one_left _).sub_left ((Commute.refl a).pow_left n)).mul_right
      ((Commute.one_left p).sub_left (hcp.pow_left n))
  have hnil2 : IsNilpotent ((a - a ^ (n + 1)) * p) := by
    rw [hterm2]
    exact hcomm2.isNilpotent_mul_left hnil_ap
  have hcomm12 : Commute ((a - a ^ (n + 1)) * (1 - p)) ((a - a ^ (n + 1)) * p) := by
    have h1 : Commute (a - a ^ (n + 1)) (1 - p) :=
      hca1p.sub_left (hca1p.pow_left (n + 1))
    have h2 : Commute (a - a ^ (n + 1)) p :=
      hcp.sub_left (hcp.pow_left (n + 1))
    have h3 : Commute (1 - p) p := (Commute.one_left p).sub_left rfl
    exact ((Commute.refl _).mul_left h1.symm).mul_right (h2.mul_left h3)
  have hsplit : a - a ^ (n + 1) = (a - a ^ (n + 1)) * (1 - p) + (a - a ^ (n + 1)) * p := by
    rw [← mul_add, sub_add_cancel, mul_one]
  exact ⟨n, hn1, hsplit ▸ hcomm12.isNilpotent_add hnil1 hnil2⟩

/-- If `R` is a commutative ring and `1 < m` with `a - a ^ m` nilpotent for every `a : R`,
then `R` is strongly $\pi$-regular and periodic, its Jacobson radical is nil, and every `x` in
`R ⧸ Ring.jacobson R` satisfies `x ^ m = x`. -/
theorem CommRing.pow_eq_self_quotient_jacobson_of_forall_isNilpotent_sub_pow {R : Type*}
    [CommRing R] {m : ℕ} (hm : 1 < m) (h : ∀ a : R, IsNilpotent (a - a ^ m)) :
    IsStronglyPiRegular R ∧ Ring.IsPeriodicRing R ∧
      (∀ x ∈ Ring.jacobson R, IsNilpotent x) ∧
      (∀ x : R ⧸ Ring.jacobson R, x ^ m = x) := by
  have hper : Ring.IsPeriodicRing R :=
    Ring.isPeriodicRing_of_forall_isNilpotent_sub_pow fun a ↦
      ⟨m - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact h a⟩
  have hspr : IsStronglyPiRegular R := hper.toIsStronglyPiRegular
  refine ⟨hspr, hper, fun _ hx ↦ hspr.isNilpotent_of_mem_jacobson hx, fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmem : a - a ^ m ∈ Ring.jacobson R :=
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
      (Commute.all y _).isNilpotent_mul_left (h a)
  have h0 : Ideal.Quotient.mk (Ring.jacobson R) (a - a ^ m) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  rw [map_sub, map_pow, sub_eq_zero] at h0
  exact h0.symm

end ChacronAndCorollaries

/-! ### Concrete positive and negative separation witnesses -/

section Witnesses

/-- Every finite modular ring `ZMod n` (`n ≠ 0`) is periodic. -/
theorem ZMod.isPeriodicRing (n : ℕ) [NeZero n] : Ring.IsPeriodicRing (ZMod n) :=
  inferInstance

/-- The ring of integers `ℤ` is $\pi$-UU (its only units are `±1`, both satisfying
`u ^ 2 = 1`). -/
theorem Int.isPiUURing : Ring.IsPiUURing ℤ where
  exists_pow_sub_one_isNilpotent u hu := by
    rcases Int.isUnit_iff.mp hu with rfl | rfl
    · exact ⟨1, le_rfl, by simp⟩
    · exact ⟨2, by omega, by simp⟩

/-- The ring of integers `ℤ` is not periodic (witnessing that $\pi$-UU does not imply
periodicity). -/
theorem Int.not_isPeriodicRing : ¬ Ring.IsPeriodicRing ℤ :=
  fun h ↦ not_isStronglyPiRegular_int h.toIsStronglyPiRegular

/-- The field of rational numbers `ℚ` is not $\pi$-UU (witnessed at the unit `2 : ℚ`). -/
theorem Rat.not_isPiUURing : ¬ Ring.IsPiUURing ℚ := by
  intro h
  obtain ⟨n, hn1, hnil⟩ := h.exists_pow_sub_one_isNilpotent (2 : ℚ) (by norm_num)
  have hsub : (2 : ℚ) ^ n - 1 = 0 := hnil.eq_zero
  have hlt : (1 : ℚ) < (2 : ℚ) ^ n := by
    simpa using pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (by omega : 0 < n)
  linarith

/-- The field of rational numbers `ℚ` is not periodic (witnessing that strong $\pi$-regularity
does not imply periodicity). -/
theorem Rat.not_isPeriodicRing : ¬ Ring.IsPeriodicRing ℚ :=
  fun h ↦ Rat.not_isPiUURing h.toIsPiUURing

end Witnesses

end

