module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import Mathlib.RingTheory.ZMod.LocalRing

import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
import PaperLib.RingTheory.Artinian.QuasiFrobenius
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Commutative Artinian Principal Ideal Rings

This module develops the structure theory of commutative Artinian principal ideal rings:

1. **Canonical local decomposition of commutative Artinian rings**: defines
   `PaperLib.IsArtinianRing.nilradicalPowBotIndex`
   ($m = \max(\min\{k \mid \mathrm{Nil}(R)^k = 0\}, 1) \ge 1$) and constructs the canonical ring
   isomorphism `PaperLib.IsArtinianRing.equivPiQuotientMaximalPow`
   $$R \simeq \prod_{\mathfrak{m} \in \mathrm{MaxSpec}(R)} R / \mathfrak{m}^m$$
   whose factors are Artinian local rings (finite if $R$ is finite, and principal ideal rings if
   $R$ is a principal ideal ring), characterizing commutative Artinian principal ideal rings as
   finite direct products of Artinian local principal ideal rings.
2. **Artinian local principal ideal rings and canonical valuation**: for a commutative Artinian
   local ring $(R, \mathfrak{m})$, defines the nilpotency index
   `PaperLib.IsLocalRing.nilpotencyIndex` ($\min\{k \mid \mathfrak{m}^k = 0\} \ge 1$) and the
   canonical truncated valuation `PaperLib.IsLocalRing.localVal`
   ($v(0) = \mathrm{nilpotencyIndex}(R)$).
   When $\mathfrak{m} = \langle \pi \rangle$ is principal (in particular whenever $R$ is a principal
   ideal ring), classifies every ideal as $\langle \pi^k \rangle$ for
   $k \le \mathrm{nilpotencyIndex}(R)$ (unique for $k$, and with $k < \mathrm{nilpotencyIndex}(R)$
   when nonzero), factors every nonzero $x \in R$ as $u \pi^k$ with $u \in R^\times$ and unique
   $k < \mathrm{nilpotencyIndex}(R)$, and establishes divisibility comparison and truncated
   additivity under multiplication for `PaperLib.IsLocalRing.localVal`.
3. **Concrete witnesses and sharpness**: evaluates the nilpotency index and canonical valuation on
   `ZMod 2` and `ZMod 8`, exhibits the two-factor local decomposition of `ZMod 12` via
   `PaperLib.IsArtinianRing.equivPiQuotientMaximalPow`, and shows via `ZMod 2 × ZMod 2` that a
   finite commutative Artinian principal ideal ring need not be local.

## Main declarations

- `PaperLib.IsArtinianRing.nilradicalPowBotIndex`,
  `PaperLib.IsArtinianRing.nilradicalPowBotIndex_def`,
  `PaperLib.IsArtinianRing.nilradicalPowBotIndex_pos`,
  `PaperLib.IsArtinianRing.nilradical_pow_nilradicalPowBotIndex_eq_bot`,
  `PaperLib.IsArtinianRing.equivPiQuotientMaximalPow`,
  `PaperLib.IsArtinianRing.equivPiQuotientMaximalPow_def`,
  `PaperLib.IsArtinianRing.equivPiQuotientMaximalPow_apply`,
  `PaperLib.IsArtinianRing.equivPiQuotientMaximalPow_symm_const`,
  `PaperLib.IsArtinianRing.isLocalRing_quotient_maximalPow`,
  `PaperLib.IsArtinianRing.isArtinianRing_quotient_maximalPow`,
  `PaperLib.IsArtinianRing.finite_quotient_maximalPow`,
  `PaperLib.IsArtinianRing.isPrincipalIdealRing_quotient_maximalPow`,
  `PaperLib.IsArtinianRing.isPrincipalIdealRing_iff_forall_quotient_maximalPow`,
  `PaperLib.IsArtinianRing.isUnit_quotientMk_maximalPow_iff`: canonical local decomposition of
  commutative Artinian rings and Artinian principal ideal rings.
- `PaperLib.Ideal.span_singleton_pow_eq_span_pow`,
  `PaperLib.IsLocalRing.maximalIdeal_pow_eq_span_pow`,
  `PaperLib.IsLocalRing.exists_maximalIdeal_pow_eq_bot`,
  `PaperLib.IsLocalRing.nilpotencyIndex`, `PaperLib.IsLocalRing.nilpotencyIndex_def`,
  `PaperLib.IsLocalRing.nilpotencyIndex_pos`,
  `PaperLib.IsLocalRing.maximalIdeal_pow_nilpotencyIndex`,
  `PaperLib.IsLocalRing.maximalIdeal_pow_ne_bot_of_lt`,
  `PaperLib.IsLocalRing.nilpotencyIndex_le_iff`,
  `PaperLib.IsLocalRing.nilpotencyIndex_eq_one_iff`,
  `PaperLib.IsLocalRing.pow_nilpotencyIndex_eq_zero`,
  `PaperLib.IsLocalRing.pow_ne_zero_of_lt_nilpotencyIndex`,
  `PaperLib.IsLocalRing.pow_eq_zero_iff_nilpotencyIndex_le`,
  `PaperLib.IsLocalRing.eq_of_unit_mul_pow_eq`,
  `PaperLib.IsLocalRing.exists_unit_mul_pow_of_ne_zero`,
  `PaperLib.IsLocalRing.ideal_eq_span_pow_of_isPrincipalIdealRing`,
  `PaperLib.IsLocalRing.existsUnique_ideal_eq_span_pow_of_ne_bot`,
  `PaperLib.IsLocalRing.existsUnique_pow_unit_mul_of_ne_zero`,
  `PaperLib.IsLocalRing.isPrincipalIdealRing_of_maximalIdeal_eq_span`: nilpotency index, ideal
  classification, and unit-times-power factorization in Artinian local principal ideal rings.
- `PaperLib.IsLocalRing.localVal`, `PaperLib.IsLocalRing.localVal_def`,
  `PaperLib.IsLocalRing.localVal_le_nilpotencyIndex`,
  `PaperLib.IsLocalRing.mem_maximalIdeal_pow_localVal`,
  `PaperLib.IsLocalRing.localVal_zero`,
  `PaperLib.IsLocalRing.localVal_lt_of_ne_zero`,
  `PaperLib.IsLocalRing.localVal_eq_nilpotencyIndex_iff`,
  `PaperLib.IsLocalRing.mem_maximalIdeal_pow_iff_le_localVal`,
  `PaperLib.IsLocalRing.localVal_unit_mul_pow_eq_min`,
  `PaperLib.IsLocalRing.localVal_unit_mul_pow`,
  `PaperLib.IsLocalRing.exists_unit_mul_pow_localVal`,
  `PaperLib.IsLocalRing.localVal_pow_eq_min`,
  `PaperLib.IsLocalRing.localVal_pow`,
  `PaperLib.IsLocalRing.localVal_one`,
  `PaperLib.IsLocalRing.localVal_eq_zero_iff`,
  `PaperLib.IsLocalRing.pow_dvd_iff_le_localVal`,
  `PaperLib.IsLocalRing.dvd_iff_localVal_le`,
  `PaperLib.IsLocalRing.localVal_mul`,
  `PaperLib.IsLocalRing.localVal_mul_of_ne_zero`,
  `PaperLib.IsLocalRing.min_localVal_le_localVal_add`: canonical truncated valuation on commutative
  Artinian local rings and principal ideal specializations.
- `PaperLib.ZMod.isArtinianRing_of_neZero`, `PaperLib.ZMod.isLocalRing_eight`,
  `PaperLib.ZMod.nilpotencyIndex_prime_pow`, `PaperLib.ZMod.nilpotencyIndex_two`,
  `PaperLib.ZMod.localVal_two_one`, `PaperLib.ZMod.localVal_two_zero`,
  `PaperLib.ZMod.nilpotencyIndex_eight`, `PaperLib.ZMod.localVal_eight_four`,
  `PaperLib.ZMod.isMaximal_span_two_twelve`, `PaperLib.ZMod.isMaximal_span_three_twelve`,
  `PaperLib.ZMod.maxSpec_twelve_dichotomy`, `PaperLib.ZMod.nilradical_twelve_eq_span_six`,
  `PaperLib.ZMod.nilradicalPowBotIndex_twelve`,
  `PaperLib.ZMod.exists_two_distinct_maximal_factors_twelve`,
  `PaperLib.ZMod.finite_pir_not_isLocalRing_prod_two_two`: concrete `ZMod` evaluations and
  sharpness witnesses.
-/

public section

namespace PaperLib

section LocalDecomposition

namespace IsArtinianRing

variable (R : Type*) [CommRing R] [_root_.IsArtinianRing R]

/-- A positive exponent `m ≥ 1` at which `nilradical R ^ m = ⊥` in a commutative Artinian ring
`R`, defined as `max (Nat.find (_root_.IsArtinianRing.isNilpotent_nilradical R)) 1`. -/
@[expose] noncomputable def nilradicalPowBotIndex : ℕ :=
  max (@Nat.find (fun k ↦ nilradical R ^ k = 0) (Classical.decPred _)
    (_root_.IsArtinianRing.isNilpotent_nilradical R)) 1

/-- Definitional characterization of `PaperLib.IsArtinianRing.nilradicalPowBotIndex`. -/
lemma nilradicalPowBotIndex_def :
    nilradicalPowBotIndex R =
      max (@Nat.find (fun k ↦ nilradical R ^ k = 0) (Classical.decPred _)
        (_root_.IsArtinianRing.isNilpotent_nilradical R)) 1 :=
  rfl

/-- `PaperLib.IsArtinianRing.nilradicalPowBotIndex R` is strictly positive. -/
theorem nilradicalPowBotIndex_pos : 0 < nilradicalPowBotIndex R :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1)

/-- Raising the nilradical of `R` to `PaperLib.IsArtinianRing.nilradicalPowBotIndex R` gives
`⊥`. -/
theorem nilradical_pow_nilradicalPowBotIndex_eq_bot :
    nilradical R ^ nilradicalPowBotIndex R = ⊥ := by
  have hmin : nilradical R ^ (@Nat.find (fun k ↦ nilradical R ^ k = 0) (Classical.decPred _)
      (_root_.IsArtinianRing.isNilpotent_nilradical R)) = 0 :=
    @Nat.find_spec (fun k ↦ nilradical R ^ k = 0) (Classical.decPred _)
      (_root_.IsArtinianRing.isNilpotent_nilradical R)
  have hle : nilradical R ^ nilradicalPowBotIndex R ≤
      nilradical R ^ (@Nat.find (fun k ↦ nilradical R ^ k = 0) (Classical.decPred _)
        (_root_.IsArtinianRing.isNilpotent_nilradical R)) :=
    _root_.Ideal.pow_le_pow_right (le_max_left _ 1)
  rw [hmin, _root_.Ideal.zero_eq_bot] at hle
  exact le_bot_iff.mp hle

/-- Canonical local product decomposition of a commutative Artinian ring `R` into local quotients
`R ⧸ I.asIdeal ^ PaperLib.IsArtinianRing.nilradicalPowBotIndex R` over `MaximalSpectrum R`. -/
@[expose] noncomputable def equivPiQuotientMaximalPow :
    R ≃+* ∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ nilradicalPowBotIndex R :=
  ((RingEquiv.quotientBot R).symm.trans
    (_root_.Ideal.quotEquivOfEq (nilradical_pow_nilradicalPowBotIndex_eq_bot R).symm)).trans
    (_root_.IsArtinianRing.quotNilradicalPowEquivPi R (nilradicalPowBotIndex R)).toRingEquiv

/-- Definitional unfolding of `PaperLib.IsArtinianRing.equivPiQuotientMaximalPow`. -/
lemma equivPiQuotientMaximalPow_def :
    equivPiQuotientMaximalPow R =
      ((RingEquiv.quotientBot R).symm.trans
        (_root_.Ideal.quotEquivOfEq (nilradical_pow_nilradicalPowBotIndex_eq_bot R).symm)).trans
        (_root_.IsArtinianRing.quotNilradicalPowEquivPi R (nilradicalPowBotIndex R)).toRingEquiv :=
  rfl

variable {R}

/-- Componentwise evaluation of `PaperLib.IsArtinianRing.equivPiQuotientMaximalPow`. -/
@[simp, grind =]
theorem equivPiQuotientMaximalPow_apply (x : R) (I : MaximalSpectrum R) :
    equivPiQuotientMaximalPow R x I =
      _root_.Ideal.Quotient.mk (I.asIdeal ^ nilradicalPowBotIndex R) x :=
  rfl

/-- Inverse evaluation of `PaperLib.IsArtinianRing.equivPiQuotientMaximalPow` on diagonal quotient
classes. -/
@[simp]
theorem equivPiQuotientMaximalPow_symm_const (x : R) :
    (equivPiQuotientMaximalPow R).symm
      (fun I ↦ _root_.Ideal.Quotient.mk (I.asIdeal ^ nilradicalPowBotIndex R) x) = x := by
  apply (equivPiQuotientMaximalPow R).injective
  ext I
  rw [RingEquiv.apply_symm_apply, equivPiQuotientMaximalPow_apply]

/-- Each factor `R ⧸ I.asIdeal ^ nilradicalPowBotIndex R` in the canonical decomposition is a
local ring. -/
theorem isLocalRing_quotient_maximalPow (I : MaximalSpectrum R) :
    _root_.IsLocalRing (R ⧸ I.asIdeal ^ nilradicalPowBotIndex R) := by
  have _ : I.asIdeal.IsMaximal := I.isMaximal
  exact _root_.Ideal.isLocalRing_quotient_pow_of_isMaximal I.asIdeal (nilradicalPowBotIndex R)
    (nilradicalPowBotIndex_pos R).ne'

/-- Each factor `R ⧸ I.asIdeal ^ nilradicalPowBotIndex R` in the canonical decomposition is
Artinian. -/
theorem isArtinianRing_quotient_maximalPow (I : MaximalSpectrum R) :
    _root_.IsArtinianRing (R ⧸ I.asIdeal ^ nilradicalPowBotIndex R) :=
  _root_.Ideal.Quotient.mk_surjective.isArtinianRing

/-- If `R` is finite, then each factor `R ⧸ I.asIdeal ^ nilradicalPowBotIndex R` is finite. -/
theorem finite_quotient_maximalPow [Finite R] (I : MaximalSpectrum R) :
    Finite (R ⧸ I.asIdeal ^ nilradicalPowBotIndex R) :=
  Finite.of_surjective _ _root_.Ideal.Quotient.mk_surjective

/-- If `R` is a principal ideal ring, then each factor
`R ⧸ I.asIdeal ^ nilradicalPowBotIndex R` is a principal ideal ring. -/
theorem isPrincipalIdealRing_quotient_maximalPow [IsPrincipalIdealRing R]
    (I : MaximalSpectrum R) :
    IsPrincipalIdealRing (R ⧸ I.asIdeal ^ nilradicalPowBotIndex R) :=
  IsPrincipalIdealRing.of_surjective (_root_.Ideal.Quotient.mk _)
    _root_.Ideal.Quotient.mk_surjective

/-- A commutative Artinian ring is a principal ideal ring if and only if each local factor
`R ⧸ I.asIdeal ^ nilradicalPowBotIndex R` is a principal ideal ring. -/
theorem isPrincipalIdealRing_iff_forall_quotient_maximalPow :
    IsPrincipalIdealRing R ↔
      ∀ I : MaximalSpectrum R,
        IsPrincipalIdealRing (R ⧸ I.asIdeal ^ nilradicalPowBotIndex R) := by
  refine ⟨fun _ I ↦ isPrincipalIdealRing_quotient_maximalPow I, fun h ↦ ?_⟩
  have :
      IsPrincipalIdealRing
        (∀ I : MaximalSpectrum R, R ⧸ I.asIdeal ^ nilradicalPowBotIndex R) :=
    _root_.isPrincipalIdealRing_pi_iff.mpr h
  exact IsPrincipalIdealRing.of_surjective (equivPiQuotientMaximalPow R).symm.toRingHom
    (equivPiQuotientMaximalPow R).symm.surjective

/-- Unit criterion in the local factor `R ⧸ I.asIdeal ^ nilradicalPowBotIndex R`. -/
theorem isUnit_quotientMk_maximalPow_iff (I : MaximalSpectrum R) (a : R) :
    IsUnit (_root_.Ideal.Quotient.mk (I.asIdeal ^ nilradicalPowBotIndex R) a) ↔
      a ∉ I.asIdeal := by
  have hI : I.asIdeal.IsMaximal := I.isMaximal
  refine ⟨fun hu ha ↦ ?_, _root_.Ideal.isUnit_quotientMk_pow_of_not_mem⟩
  rcases hu with ⟨u, hu⟩
  obtain ⟨b, hb⟩ :=
    _root_.Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ I.asIdeal ^ nilradicalPowBotIndex R)
  have hmul : _root_.Ideal.Quotient.mk (I.asIdeal ^ nilradicalPowBotIndex R) (a * b - 1) = 0 := by
    rw [map_sub, map_mul, map_one, ← hu, hb, Units.mul_inv, sub_self]
  rw [_root_.Ideal.Quotient.eq_zero_iff_mem] at hmul
  have hle : I.asIdeal ^ nilradicalPowBotIndex R ≤ I.asIdeal :=
    _root_.Ideal.pow_le_self (nilradicalPowBotIndex_pos R).ne'
  have hone : (1 : R) ∈ I.asIdeal := by
    have hsub := I.asIdeal.sub_mem (I.asIdeal.mul_mem_right b ha) (hle hmul)
    simpa using hsub
  exact hI.ne_top ((_root_.Ideal.eq_top_iff_one _).mpr hone)

end IsArtinianRing

end LocalDecomposition

section ArtinianLocalPIR

namespace Ideal

/-- Over a commutative semiring, the `k`-th power of a principal ideal `span {π}` equals
`span {π ^ k}`. -/
theorem span_singleton_pow_eq_span_pow {R : Type*} [CommSemiring R] (π : R) (k : ℕ) :
    _root_.Ideal.span {π} ^ k = _root_.Ideal.span {π ^ k} :=
  _root_.Ideal.span_singleton_pow π k

end Ideal

namespace IsLocalRing

section LocalSpanHelpers

variable {R : Type*} [CommRing R] [_root_.IsLocalRing R]

/-- When `maximalIdeal R = _root_.Ideal.span {π}`,
`maximalIdeal R ^ k = _root_.Ideal.span {π ^ k}`. -/
theorem maximalIdeal_pow_eq_span_pow {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π}) (k : ℕ) :
    _root_.IsLocalRing.maximalIdeal R ^ k = _root_.Ideal.span {π ^ k} := by
  rw [hπ, PaperLib.Ideal.span_singleton_pow_eq_span_pow]

private lemma isUnit_of_mem_span_pow_notMem_succ {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π}) {k : ℕ} {x : R}
    (hxk : x ∈ _root_.Ideal.span {π ^ k}) (hxk1 : x ∉ _root_.Ideal.span {π ^ (k + 1)}) :
    ∃ u : Rˣ, x = (u : R) * π ^ k := by
  obtain ⟨u, hu⟩ := _root_.Ideal.mem_span_singleton'.mp hxk
  have hum : u ∉ _root_.IsLocalRing.maximalIdeal R := by
    intro hum
    rw [hπ, _root_.Ideal.mem_span_singleton'] at hum
    obtain ⟨r, rfl⟩ := hum
    apply hxk1
    rw [← hu, mul_assoc, ← pow_succ']
    exact _root_.Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩
  obtain ⟨u', rfl⟩ := _root_.IsLocalRing.notMem_maximalIdeal.mp hum
  exact ⟨u', hu.symm⟩

end LocalSpanHelpers

section ArtinianLocal

variable (R : Type*) [CommRing R] [_root_.IsLocalRing R] [_root_.IsArtinianRing R]

/-- In a commutative Artinian local ring `R`, some power of `maximalIdeal R` is `⊥`. -/
theorem exists_maximalIdeal_pow_eq_bot : ∃ k : ℕ, _root_.IsLocalRing.maximalIdeal R ^ k = ⊥ := by
  rw [← _root_.IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact _root_.IsArtinianRing.isNilpotent_jacobson R

/-- The nilpotency index of a commutative Artinian local ring `R`: the least `k : ℕ` with
`maximalIdeal R ^ k = ⊥`. -/
@[expose] noncomputable def nilpotencyIndex : ℕ :=
  @Nat.find (fun k ↦ _root_.IsLocalRing.maximalIdeal R ^ k = ⊥) (Classical.decPred _)
    (exists_maximalIdeal_pow_eq_bot R)

/-- Definitional unfolding of `PaperLib.IsLocalRing.nilpotencyIndex`. -/
lemma nilpotencyIndex_def :
    nilpotencyIndex R =
      @Nat.find (fun k ↦ _root_.IsLocalRing.maximalIdeal R ^ k = ⊥) (Classical.decPred _)
        (exists_maximalIdeal_pow_eq_bot R) :=
  rfl

/-- The nilpotency index of a commutative Artinian local ring `R` is positive. -/
theorem nilpotencyIndex_pos : 0 < nilpotencyIndex R := by
  refine Nat.pos_of_ne_zero fun h0 ↦ (top_ne_bot : (⊤ : _root_.Ideal R) ≠ ⊥) ?_
  have hspec :=
    @Nat.find_spec (fun k ↦ _root_.IsLocalRing.maximalIdeal R ^ k = ⊥) (Classical.decPred _)
      (exists_maximalIdeal_pow_eq_bot R)
  rw [← nilpotencyIndex_def, h0, pow_zero, _root_.Ideal.one_eq_top] at hspec
  exact hspec

/-- Raising `maximalIdeal R` to `nilpotencyIndex R` gives `⊥`. -/
theorem maximalIdeal_pow_nilpotencyIndex :
    _root_.IsLocalRing.maximalIdeal R ^ nilpotencyIndex R = ⊥ :=
  @Nat.find_spec (fun k ↦ _root_.IsLocalRing.maximalIdeal R ^ k = ⊥) (Classical.decPred _)
    (exists_maximalIdeal_pow_eq_bot R)

variable {R}

/-- Any power of `maximalIdeal R` strictly below `nilpotencyIndex R` is nonzero. -/
theorem maximalIdeal_pow_ne_bot_of_lt {k : ℕ} (hk : k < nilpotencyIndex R) :
    _root_.IsLocalRing.maximalIdeal R ^ k ≠ ⊥ :=
  @Nat.find_min (fun m ↦ _root_.IsLocalRing.maximalIdeal R ^ m = ⊥) (Classical.decPred _)
    (exists_maximalIdeal_pow_eq_bot R) k hk

/-- `nilpotencyIndex R ≤ k` if and only if `maximalIdeal R ^ k = ⊥`. -/
theorem nilpotencyIndex_le_iff {k : ℕ} :
    nilpotencyIndex R ≤ k ↔ _root_.IsLocalRing.maximalIdeal R ^ k = ⊥ := by
  refine ⟨fun h ↦ le_bot_iff.mp ?_, fun h ↦ ?_⟩
  · calc
      _root_.IsLocalRing.maximalIdeal R ^ k ≤
          _root_.IsLocalRing.maximalIdeal R ^ nilpotencyIndex R :=
        _root_.Ideal.pow_le_pow_right h
      _ = ⊥ := maximalIdeal_pow_nilpotencyIndex R
  · exact @Nat.find_min' (fun m ↦ _root_.IsLocalRing.maximalIdeal R ^ m = ⊥) (Classical.decPred _)
      (exists_maximalIdeal_pow_eq_bot R) k h

/-- `nilpotencyIndex R = 1` if and only if `R` is a field. -/
theorem nilpotencyIndex_eq_one_iff : nilpotencyIndex R = 1 ↔ IsField R := by
  rw [_root_.IsLocalRing.isField_iff_maximalIdeal_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm ?_ (nilpotencyIndex_pos R)⟩
  · simpa [h] using maximalIdeal_pow_nilpotencyIndex R
  · exact nilpotencyIndex_le_iff.mpr (by simpa using h)

end ArtinianLocal

section PrincipalMaximal

variable {R : Type*} [CommRing R] [_root_.IsLocalRing R] [_root_.IsArtinianRing R]

/-- If `maximalIdeal R = _root_.Ideal.span {π}`, then `π ^ nilpotencyIndex R = 0`. -/
theorem pow_nilpotencyIndex_eq_zero {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π}) :
    π ^ nilpotencyIndex R = 0 := by
  rw [← _root_.Ideal.mem_bot, ← maximalIdeal_pow_nilpotencyIndex R,
    maximalIdeal_pow_eq_span_pow hπ (nilpotencyIndex R)]
  exact _root_.Ideal.mem_span_singleton_self (π ^ nilpotencyIndex R)

/-- If `maximalIdeal R = _root_.Ideal.span {π}` and `k < nilpotencyIndex R`, then `π ^ k ≠ 0`. -/
theorem pow_ne_zero_of_lt_nilpotencyIndex {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    {k : ℕ} (hk : k < nilpotencyIndex R) : π ^ k ≠ 0 := by
  intro h0
  apply maximalIdeal_pow_ne_bot_of_lt hk
  rw [maximalIdeal_pow_eq_span_pow hπ k, h0, _root_.Ideal.span_singleton_eq_bot]

/-- If `maximalIdeal R = _root_.Ideal.span {π}`, then `π ^ k = 0` iff `nilpotencyIndex R ≤ k`. -/
theorem pow_eq_zero_iff_nilpotencyIndex_le {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    {k : ℕ} : π ^ k = 0 ↔ nilpotencyIndex R ≤ k := by
  refine ⟨fun h0 ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt
    exact pow_ne_zero_of_lt_nilpotencyIndex hπ (Nat.lt_of_not_ge hlt) h0
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [pow_add, pow_nilpotencyIndex_eq_zero hπ, zero_mul]

private lemma le_of_span_pow_le_span_pow {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    {j k : ℕ} (hj : j ≤ nilpotencyIndex R)
    (hle : _root_.Ideal.span {π ^ j} ≤ _root_.Ideal.span {π ^ k}) :
    k ≤ j ∨ j = nilpotencyIndex R := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hjk, hjne⟩
  have hjlt : j < nilpotencyIndex R := lt_of_le_of_ne hj hjne
  have hmem : π ^ j ∈ _root_.Ideal.span {π ^ k} := hle (_root_.Ideal.mem_span_singleton_self _)
  obtain ⟨r, hr⟩ := _root_.Ideal.mem_span_singleton'.mp hmem
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjk)
  have hc : r * π ^ (d + 1) ∈ _root_.IsLocalRing.maximalIdeal R := by
    rw [hπ, pow_succ, ← mul_assoc]
    exact _root_.Ideal.mul_mem_left _ (r * π ^ d) (_root_.Ideal.mem_span_singleton_self π)
  have h1c : IsUnit (1 - r * π ^ (d + 1)) := by
    rw [← _root_.IsLocalRing.notMem_maximalIdeal]
    intro h1
    have hone : (1 : R) ∈ _root_.IsLocalRing.maximalIdeal R := by
      simpa using (_root_.IsLocalRing.maximalIdeal R).add_mem h1 hc
    exact (_root_.IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((_root_.Ideal.eq_top_iff_one _).mpr hone)
  have hmul : (1 - r * π ^ (d + 1)) * π ^ j = 0 := by
    rw [sub_mul, one_mul, mul_assoc, ← pow_add, show d + 1 + j = k by omega, hr, sub_self]
  exact pow_ne_zero_of_lt_nilpotencyIndex hπ hjlt (h1c.mul_right_eq_zero.mp hmul)

/-- For `k₁, k₂ < nilpotencyIndex R`, equality `(u₁ : R) * π ^ k₁ = (u₂ : R) * π ^ k₂` with
units `u₁, u₂` forces `k₁ = k₂`. -/
theorem eq_of_unit_mul_pow_eq {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    {k₁ k₂ : ℕ} (hk₁ : k₁ < nilpotencyIndex R) (hk₂ : k₂ < nilpotencyIndex R)
    {u₁ u₂ : Rˣ} (heq : (u₁ : R) * π ^ k₁ = (u₂ : R) * π ^ k₂) : k₁ = k₂ := by
  have hspan : _root_.Ideal.span {π ^ k₁} = _root_.Ideal.span {π ^ k₂} := by
    rw [← _root_.Ideal.span_singleton_mul_left_unit u₁.isUnit, heq,
      _root_.Ideal.span_singleton_mul_left_unit u₂.isUnit]
  have h1 := le_of_span_pow_le_span_pow hπ hk₁.le hspan.le
  have h2 := le_of_span_pow_le_span_pow hπ hk₂.le hspan.ge
  rcases h1 with h21 | hne1
  · rcases h2 with h12 | hne2
    · exact le_antisymm h12 h21
    · exact absurd hne2 hk₂.ne
  · exact absurd hne1 hk₁.ne

/-- Every nonzero element `x` of a commutative Artinian local ring with `maximalIdeal R = span {π}`
factors as `x = (u : R) * π ^ k` for some unit `u` and exponent `k < nilpotencyIndex R`. -/
theorem exists_unit_mul_pow_of_ne_zero {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    {x : R} (hx : x ≠ 0) :
    ∃ k < nilpotencyIndex R, ∃ u : Rˣ, x = (u : R) * π ^ k := by
  classical
  have hex : ∃ m : ℕ, x ∉ _root_.IsLocalRing.maximalIdeal R ^ (m + 1) := by
    refine ⟨nilpotencyIndex R - 1, ?_⟩
    rw [Nat.sub_add_cancel (nilpotencyIndex_pos R), maximalIdeal_pow_nilpotencyIndex R,
      _root_.Ideal.mem_bot]
    exact hx
  let k := Nat.find hex
  have hk_lt : k < nilpotencyIndex R := by
    have hle : k ≤ nilpotencyIndex R - 1 := Nat.find_min' hex (by
      rw [Nat.sub_add_cancel (nilpotencyIndex_pos R), maximalIdeal_pow_nilpotencyIndex R,
        _root_.Ideal.mem_bot]
      exact hx)
    exact lt_of_le_of_lt hle (Nat.sub_lt (nilpotencyIndex_pos R) Nat.zero_lt_one)
  have hxk : x ∈ _root_.Ideal.span {π ^ k} := by
    rw [← maximalIdeal_pow_eq_span_pow hπ k]
    cases hk_eq : k with
    | zero =>
      rw [pow_zero, _root_.Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ j =>
      by_contra hnot
      have hlt : j < k := by rw [hk_eq]; exact Nat.lt_succ_self j
      exact Nat.find_min hex hlt hnot
  have hxk1 : x ∉ _root_.Ideal.span {π ^ (k + 1)} := by
    rw [← maximalIdeal_pow_eq_span_pow hπ (k + 1)]
    exact Nat.find_spec hex
  exact ⟨k, hk_lt, isUnit_of_mem_span_pow_notMem_succ hπ hxk hxk1⟩

/-- Every ideal `I` of a commutative Artinian local principal ideal ring with
`maximalIdeal R = _root_.Ideal.span {π}` equals `_root_.Ideal.span {π ^ k}` for some
`k ≤ nilpotencyIndex R`. -/
theorem ideal_eq_span_pow_of_isPrincipalIdealRing [IsPrincipalIdealRing R]
    {π : R} (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π}) (I : _root_.Ideal R) :
    ∃ k ≤ nilpotencyIndex R, I = _root_.Ideal.span {π ^ k} := by
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal I
  have ha' : I = _root_.Ideal.span {a} := ha
  rcases eq_or_ne a 0 with rfl | ha0
  · refine ⟨nilpotencyIndex R, le_rfl, ?_⟩
    rw [ha', pow_nilpotencyIndex_eq_zero hπ]
  · obtain ⟨k, hk, u, rfl⟩ := exists_unit_mul_pow_of_ne_zero hπ ha0
    refine ⟨k, hk.le, ?_⟩
    rw [ha', _root_.Ideal.span_singleton_mul_left_unit u.isUnit]

/-- Every nonzero ideal `I` of a commutative Artinian local principal ideal ring with
`maximalIdeal R = _root_.Ideal.span {π}` equals `_root_.Ideal.span {π ^ k}` for a unique
`k < nilpotencyIndex R`. -/
theorem existsUnique_ideal_eq_span_pow_of_ne_bot [IsPrincipalIdealRing R]
    {π : R} (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    {I : _root_.Ideal R} (hI : I ≠ ⊥) :
    ∃! k : ℕ, k < nilpotencyIndex R ∧ I = _root_.Ideal.span {π ^ k} := by
  obtain ⟨k, hkle, hk_eq⟩ := ideal_eq_span_pow_of_isPrincipalIdealRing hπ I
  have hk_lt : k < nilpotencyIndex R := by
    refine lt_of_le_of_ne hkle fun heq ↦ hI ?_
    rw [hk_eq, heq, pow_nilpotencyIndex_eq_zero hπ, _root_.Ideal.span_singleton_eq_bot]
  refine ⟨k, ⟨hk_lt, hk_eq⟩, fun k' ⟨hk'lt, hk'_eq⟩ ↦ ?_⟩
  have hspan : _root_.Ideal.span {π ^ k'} = _root_.Ideal.span {π ^ k} := hk'_eq.symm.trans hk_eq
  rcases le_of_span_pow_le_span_pow hπ hk'lt.le hspan.le with hkk' | hbot
  · rcases le_of_span_pow_le_span_pow hπ hk_lt.le hspan.ge with hk'k | hbot
    · exact le_antisymm hk'k hkk'
    · exact absurd hbot hk_lt.ne
  · exact absurd hbot hk'lt.ne

/-- Uniqueness form of element factorization: for any nonzero `x : R` and
`maximalIdeal R = span {π}`, there exists a unique `k < nilpotencyIndex R` such that
`x = (u : R) * π ^ k` for some `u : Rˣ`. -/
theorem existsUnique_pow_unit_mul_of_ne_zero {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    {x : R} (hx : x ≠ 0) :
    ∃! k : ℕ, k < nilpotencyIndex R ∧ ∃ u : Rˣ, x = (u : R) * π ^ k := by
  obtain ⟨k, hk, u, hux⟩ := exists_unit_mul_pow_of_ne_zero hπ hx
  refine ⟨k, ⟨hk, u, hux⟩, fun k' ⟨hk', u', hux'⟩ ↦ ?_⟩
  exact eq_of_unit_mul_pow_eq hπ hk' hk (hux'.symm.trans hux)

/-- A commutative Artinian local ring whose maximal ideal is principal is a principal ideal
ring. -/
theorem isPrincipalIdealRing_of_maximalIdeal_eq_span {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π}) : IsPrincipalIdealRing R := by
  classical
  refine ⟨fun I ↦ ?_⟩
  by_cases hI : I = ⊥
  · exact ⟨0, hI ▸ _root_.Ideal.span_singleton_zero.symm⟩
  · have hex : ∃ m : ℕ, ¬ I ≤ _root_.IsLocalRing.maximalIdeal R ^ (m + 1) := by
      refine ⟨nilpotencyIndex R - 1, fun hle ↦ hI ?_⟩
      rw [Nat.sub_add_cancel (nilpotencyIndex_pos R), maximalIdeal_pow_nilpotencyIndex R] at hle
      exact le_bot_iff.mp hle
    let k := Nat.find hex
    have hIk : I ≤ _root_.Ideal.span {π ^ k} := by
      rw [← maximalIdeal_pow_eq_span_pow hπ k]
      cases hk_eq : k with
      | zero =>
        rw [pow_zero, _root_.Ideal.one_eq_top]
        exact le_top
      | succ j =>
        by_contra hnot
        have hlt : j < k := by rw [hk_eq]; exact Nat.lt_succ_self j
        exact Nat.find_min hex hlt hnot
    have hnot : ¬ I ≤ _root_.Ideal.span {π ^ (k + 1)} := by
      rw [← maximalIdeal_pow_eq_span_pow hπ (k + 1)]
      exact Nat.find_spec hex
    rw [not_le_iff_exists_mem_notMem] at hnot
    obtain ⟨x, hxI, hxk1⟩ := hnot
    obtain ⟨u, hux⟩ := isUnit_of_mem_span_pow_notMem_succ hπ (hIk hxI) hxk1
    refine ⟨π ^ k, le_antisymm hIk ((_root_.Ideal.span_singleton_le_iff_mem I).mpr ?_)⟩
    have hmul : (↑u⁻¹ : R) * x = π ^ k := by
      rw [hux, ← mul_assoc, Units.inv_mul, one_mul]
    rw [← hmul]
    exact I.mul_mem_left _ hxI

end PrincipalMaximal

section CanonicalValuation

private lemma localVal_set_nonempty {R : Type*} [CommRing R] [_root_.IsLocalRing R]
    [_root_.IsArtinianRing R] (x : R) :
    {k : ℕ | k ≤ nilpotencyIndex R ∧ x ∈ _root_.IsLocalRing.maximalIdeal R ^ k}.Nonempty :=
  ⟨0, Nat.zero_le _, by rw [pow_zero, _root_.Ideal.one_eq_top]; exact Submodule.mem_top⟩

private lemma localVal_set_bddAbove {R : Type*} [CommRing R] [_root_.IsLocalRing R]
    [_root_.IsArtinianRing R] (x : R) :
    BddAbove {k : ℕ | k ≤ nilpotencyIndex R ∧ x ∈ _root_.IsLocalRing.maximalIdeal R ^ k} :=
  ⟨nilpotencyIndex R, fun _ hk ↦ hk.1⟩

/-- Canonical truncated valuation on a commutative Artinian local ring `R`, mapping `x` to the
largest `k ≤ nilpotencyIndex R` with `x ∈ maximalIdeal R ^ k` (so
`localVal R 0 = nilpotencyIndex R`). -/
@[expose] noncomputable def localVal (R : Type*) [CommRing R] [_root_.IsLocalRing R]
    [_root_.IsArtinianRing R] (x : R) : ℕ :=
  sSup {k : ℕ | k ≤ nilpotencyIndex R ∧ x ∈ _root_.IsLocalRing.maximalIdeal R ^ k}

/-- Definitional unfolding of `PaperLib.IsLocalRing.localVal`. -/
lemma localVal_def (R : Type*) [CommRing R] [_root_.IsLocalRing R] [_root_.IsArtinianRing R]
    (x : R) :
    localVal R x =
      sSup {k : ℕ | k ≤ nilpotencyIndex R ∧ x ∈ _root_.IsLocalRing.maximalIdeal R ^ k} :=
  rfl

variable {R : Type*} [CommRing R] [_root_.IsLocalRing R] [_root_.IsArtinianRing R]

/-- `localVal R x` is always at most `nilpotencyIndex R`. -/
theorem localVal_le_nilpotencyIndex (x : R) : localVal R x ≤ nilpotencyIndex R :=
  csSup_le (localVal_set_nonempty x) fun _ hk ↦ hk.1

/-- Every element `x : R` belongs to `maximalIdeal R ^ localVal R x`. -/
theorem mem_maximalIdeal_pow_localVal (x : R) :
    x ∈ _root_.IsLocalRing.maximalIdeal R ^ localVal R x :=
  (Nat.sSup_mem (localVal_set_nonempty x) (localVal_set_bddAbove x)).2

/-- The canonical valuation of `0` is `nilpotencyIndex R`. -/
@[simp, grind =]
theorem localVal_zero : localVal R (0 : R) = nilpotencyIndex R :=
  le_antisymm (localVal_le_nilpotencyIndex 0)
    (le_csSup (localVal_set_bddAbove 0)
      ⟨le_rfl, (_root_.IsLocalRing.maximalIdeal R ^ nilpotencyIndex R).zero_mem⟩)

/-- Every nonzero element `x` has `localVal R x < nilpotencyIndex R`. -/
theorem localVal_lt_of_ne_zero {x : R} (hx : x ≠ 0) : localVal R x < nilpotencyIndex R := by
  refine lt_of_le_of_ne (localVal_le_nilpotencyIndex x) fun heq ↦ hx ?_
  have hmem := mem_maximalIdeal_pow_localVal x
  rw [heq, maximalIdeal_pow_nilpotencyIndex R, _root_.Ideal.mem_bot] at hmem
  exact hmem

/-- `localVal R x = nilpotencyIndex R` if and only if `x = 0`. -/
@[simp, grind =]
theorem localVal_eq_nilpotencyIndex_iff {x : R} :
    localVal R x = nilpotencyIndex R ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (localVal_lt_of_ne_zero hx).ne h, fun h ↦ h ▸ localVal_zero⟩

/-- For `k ≤ nilpotencyIndex R`, `x ∈ maximalIdeal R ^ k` if and only if `k ≤ localVal R x`. -/
theorem mem_maximalIdeal_pow_iff_le_localVal {k : ℕ} (hk : k ≤ nilpotencyIndex R) {x : R} :
    x ∈ _root_.IsLocalRing.maximalIdeal R ^ k ↔ k ≤ localVal R x :=
  ⟨fun hx ↦ le_csSup (localVal_set_bddAbove x) ⟨hk, hx⟩,
   fun hle ↦ _root_.Ideal.pow_le_pow_right hle (mem_maximalIdeal_pow_localVal x)⟩

/-- Unconditional formula `localVal R ((u : R) * π ^ k) = min k (nilpotencyIndex R)`. -/
theorem localVal_unit_mul_pow_eq_min {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π}) (u : Rˣ) (k : ℕ) :
    localVal R ((u : R) * π ^ k) = min k (nilpotencyIndex R) := by
  by_cases hk : nilpotencyIndex R ≤ k
  · have h0 : (u : R) * π ^ k = 0 := by
      rw [(pow_eq_zero_iff_nilpotencyIndex_le hπ).mpr hk, mul_zero]
    rw [h0, localVal_zero, Nat.min_eq_right hk]
  · have hk_lt : k < nilpotencyIndex R := Nat.lt_of_not_ge hk
    rw [Nat.min_eq_left hk_lt.le]
    have hmem : (u : R) * π ^ k ∈ _root_.IsLocalRing.maximalIdeal R ^ k := by
      rw [maximalIdeal_pow_eq_span_pow hπ k]
      exact _root_.Ideal.mul_mem_left _ (u : R) (_root_.Ideal.mem_span_singleton_self _)
    have hle : k ≤ localVal R ((u : R) * π ^ k) :=
      (mem_maximalIdeal_pow_iff_le_localVal hk_lt.le).mp hmem
    have hspan_le :
        _root_.Ideal.span {π ^ k} ≤
          _root_.Ideal.span {π ^ localVal R ((u : R) * π ^ k)} := by
      rw [← _root_.Ideal.span_singleton_mul_left_unit u.isUnit,
        _root_.Ideal.span_singleton_le_iff_mem, ← maximalIdeal_pow_eq_span_pow hπ]
      exact mem_maximalIdeal_pow_localVal ((u : R) * π ^ k)
    rcases le_of_span_pow_le_span_pow hπ hk_lt.le hspan_le with hge | heqn
    · exact le_antisymm hge hle
    · exact absurd heqn hk_lt.ne

/-- For `k ≤ nilpotencyIndex R` and any unit `u`, `localVal R ((u : R) * π ^ k) = k`. -/
theorem localVal_unit_mul_pow {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    (u : Rˣ) {k : ℕ} (hk : k ≤ nilpotencyIndex R) :
    localVal R ((u : R) * π ^ k) = k := by
  rw [localVal_unit_mul_pow_eq_min hπ u k, Nat.min_eq_left hk]

/-- Every nonzero element `x : R` factors as `(u : R) * π ^ localVal R x` for a unit `u`. -/
theorem exists_unit_mul_pow_localVal {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    {x : R} (hx : x ≠ 0) : ∃ u : Rˣ, x = (u : R) * π ^ localVal R x := by
  obtain ⟨k, hk, u, rfl⟩ := exists_unit_mul_pow_of_ne_zero hπ hx
  exact ⟨u, by rw [localVal_unit_mul_pow hπ u hk.le]⟩

/-- Unconditional power formula `localVal R (π ^ k) = min k (nilpotencyIndex R)`. -/
theorem localVal_pow_eq_min {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π}) (k : ℕ) :
    localVal R (π ^ k) = min k (nilpotencyIndex R) := by
  simpa using localVal_unit_mul_pow_eq_min hπ 1 k

/-- For `k ≤ nilpotencyIndex R`, `localVal R (π ^ k) = k`. -/
theorem localVal_pow {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    {k : ℕ} (hk : k ≤ nilpotencyIndex R) :
    localVal R (π ^ k) = k := by
  rw [localVal_pow_eq_min hπ k, Nat.min_eq_left hk]

/-- `localVal R 1 = 0`. -/
@[simp, grind =]
theorem localVal_one [IsPrincipalIdealRing R] : localVal R (1 : R) = 0 := by
  obtain ⟨π, hπ⟩ := _root_.IsLocalRing.exists_maximalIdeal_eq_span_singleton R
  simpa using localVal_pow hπ (Nat.zero_le _)

/-- `localVal R x = 0` if and only if `IsUnit x`. -/
@[simp, grind =]
theorem localVal_eq_zero_iff {x : R} : localVal R x = 0 ↔ IsUnit x := by
  rw [← _root_.IsLocalRing.notMem_maximalIdeal]
  have h1 : x ∈ _root_.IsLocalRing.maximalIdeal R ↔ 1 ≤ localVal R x := by
    simpa [pow_one] using
      mem_maximalIdeal_pow_iff_le_localVal (R := R) (k := 1) (nilpotencyIndex_pos R) (x := x)
  rw [h1]
  omega

/-- For `k ≤ nilpotencyIndex R`, `π ^ k ∣ x` if and only if `k ≤ localVal R x`. -/
theorem pow_dvd_iff_le_localVal {π : R}
    (hπ : _root_.IsLocalRing.maximalIdeal R = _root_.Ideal.span {π})
    {k : ℕ} (hk : k ≤ nilpotencyIndex R) {x : R} :
    π ^ k ∣ x ↔ k ≤ localVal R x := by
  rw [← _root_.Ideal.mem_span_singleton, ← maximalIdeal_pow_eq_span_pow hπ k,
    mem_maximalIdeal_pow_iff_le_localVal hk]

/-- Divisibility in `R` is completely ordered by `localVal`:
`x ∣ y ↔ localVal R x ≤ localVal R y`. -/
theorem dvd_iff_localVal_le [IsPrincipalIdealRing R] {x y : R} :
    x ∣ y ↔ localVal R x ≤ localVal R y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [zero_dvd_iff, localVal_zero]
    refine ⟨fun hy ↦ by rw [hy, localVal_zero], fun hle ↦ ?_⟩
    exact localVal_eq_nilpotencyIndex_iff.mp
      (le_antisymm (localVal_le_nilpotencyIndex y) hle)
  · obtain ⟨π, hπ⟩ := _root_.IsLocalRing.exists_maximalIdeal_eq_span_singleton R
    obtain ⟨u, hux⟩ := exists_unit_mul_pow_localVal hπ hx
    have hdvd : x ∣ y ↔ π ^ localVal R x ∣ y := by
      nth_rw 1 [hux]
      exact Units.mul_left_dvd
    rw [hdvd, pow_dvd_iff_le_localVal hπ (localVal_lt_of_ne_zero hx).le]

/-- Truncated multiplicativity of `localVal`:
`localVal R (x * y) = min (localVal R x + localVal R y) (nilpotencyIndex R)`. -/
theorem localVal_mul [IsPrincipalIdealRing R] (x y : R) :
    localVal R (x * y) = min (localVal R x + localVal R y) (nilpotencyIndex R) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨π, hπ⟩ := _root_.IsLocalRing.exists_maximalIdeal_eq_span_singleton R
  obtain ⟨u, hux⟩ := exists_unit_mul_pow_localVal hπ hx
  obtain ⟨v, hvy⟩ := exists_unit_mul_pow_localVal hπ hy
  have hxy : x * y = ((u * v : Rˣ) : R) * π ^ (localVal R x + localVal R y) := by
    calc
      x * y = ((u : R) * π ^ localVal R x) * ((v : R) * π ^ localVal R y) := by
        nth_rw 1 [hux]
        nth_rw 1 [hvy]
      _ = ((u * v : Rˣ) : R) * π ^ (localVal R x + localVal R y) := by
        rw [Units.val_mul, pow_add]
        ring
  rw [hxy, localVal_unit_mul_pow_eq_min hπ (u * v)]

/-- Additivity of `localVal` on nonzero products: if `x * y ≠ 0`, then
`localVal R (x * y) = localVal R x + localVal R y`. -/
theorem localVal_mul_of_ne_zero [IsPrincipalIdealRing R] {x y : R} (hxy : x * y ≠ 0) :
    localVal R (x * y) = localVal R x + localVal R y := by
  have hlt : localVal R (x * y) < nilpotencyIndex R := localVal_lt_of_ne_zero hxy
  rw [localVal_mul] at hlt ⊢
  omega

/-- Ultrametric inequality for `localVal`:
`min (localVal R x) (localVal R y) ≤ localVal R (x + y)`. -/
theorem min_localVal_le_localVal_add (x y : R) :
    min (localVal R x) (localVal R y) ≤ localVal R (x + y) := by
  let m := min (localVal R x) (localVal R y)
  have hm : m ≤ nilpotencyIndex R := le_trans (min_le_left _ _) (localVal_le_nilpotencyIndex x)
  rw [← mem_maximalIdeal_pow_iff_le_localVal hm]
  have hx : x ∈ _root_.IsLocalRing.maximalIdeal R ^ m :=
    (mem_maximalIdeal_pow_iff_le_localVal hm).mpr (min_le_left _ _)
  have hy : y ∈ _root_.IsLocalRing.maximalIdeal R ^ m :=
    (mem_maximalIdeal_pow_iff_le_localVal hm).mpr (min_le_right _ _)
  exact (_root_.IsLocalRing.maximalIdeal R ^ m).add_mem hx hy

end CanonicalValuation

end IsLocalRing

end ArtinianLocalPIR

section ConcreteWitnesses

namespace ZMod

/-- For `n ≠ 0`, `ZMod n` is an Artinian ring. -/
theorem isArtinianRing_of_neZero (n : ℕ) [NeZero n] : _root_.IsArtinianRing (_root_.ZMod n) :=
  Finite.wellFounded_of_trans_of_irrefl _

attribute [local instance] isArtinianRing_of_neZero

/-- `ZMod 8` is a local ring. -/
theorem isLocalRing_eight : _root_.IsLocalRing (_root_.ZMod 8) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  inferInstanceAs (_root_.IsLocalRing (_root_.ZMod (2 ^ 3)))

attribute [local instance] isLocalRing_eight

private theorem isMaximal_span_prime_of_dvd {p n : ℕ} [Fact p.Prime] [NeZero n] (hp : p ∣ n) :
    (_root_.Ideal.span {(p : _root_.ZMod n)} : _root_.Ideal (_root_.ZMod n)).IsMaximal := by
  let φ : _root_.ZMod n →+* _root_.ZMod p := _root_.ZMod.castHom hp (_root_.ZMod p)
  have hsurj : Function.Surjective φ := fun y ↦ ⟨(y.val : _root_.ZMod n), by simp [φ]⟩
  have hker : RingHom.ker φ = _root_.Ideal.span {(p : _root_.ZMod n)} := by
    ext x
    rw [RingHom.mem_ker, _root_.Ideal.mem_span_singleton']
    refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hval : ((x.val : ℕ) : _root_.ZMod p) = 0 := by
        have hφ : φ x = 0 := hx
        rwa [_root_.ZMod.castHom_apply, _root_.ZMod.cast_eq_val] at hφ
      rw [_root_.ZMod.natCast_eq_zero_iff] at hval
      obtain ⟨k, hk⟩ := hval
      refine ⟨(k : _root_.ZMod n), ?_⟩
      rw [← _root_.ZMod.natCast_zmod_val x, hk, Nat.cast_mul, mul_comm]
    · rw [← hc, map_mul, map_natCast, _root_.ZMod.natCast_self, mul_zero]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective φ hsurj

/-- For any prime `p` and `r ≠ 0`,
`PaperLib.IsLocalRing.nilpotencyIndex (ZMod (p ^ r)) = r`. -/
theorem nilpotencyIndex_prime_pow (p r : ℕ) [Fact p.Prime] [NeZero r] :
    have : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
    PaperLib.IsLocalRing.nilpotencyIndex (_root_.ZMod (p ^ r)) = r := by
  have _ : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  have hmax := _root_.ZMod.maximalIdeal_prime_pow_eq_span_polynomial_zero_divisor p r
  have hle : PaperLib.IsLocalRing.nilpotencyIndex (_root_.ZMod (p ^ r)) ≤ r := by
    rw [PaperLib.IsLocalRing.nilpotencyIndex_le_iff, hmax,
      PaperLib.Ideal.span_singleton_pow_eq_span_pow]
    have hpr : (p : _root_.ZMod (p ^ r)) ^ r = 0 := by
      rw [← Nat.cast_pow, _root_.ZMod.natCast_self]
    rw [hpr, _root_.Ideal.span_singleton_eq_bot]
  refine le_antisymm hle ?_
  by_contra hlt
  have hk_lt : PaperLib.IsLocalRing.nilpotencyIndex (_root_.ZMod (p ^ r)) < r :=
    Nat.lt_of_not_ge hlt
  have hzero :
      (p : _root_.ZMod (p ^ r)) ^
          PaperLib.IsLocalRing.nilpotencyIndex (_root_.ZMod (p ^ r)) = 0 :=
    PaperLib.IsLocalRing.pow_nilpotencyIndex_eq_zero hmax
  rw [← Nat.cast_pow, _root_.ZMod.natCast_eq_zero_iff] at hzero
  have hpos : 0 < p ^ PaperLib.IsLocalRing.nilpotencyIndex (_root_.ZMod (p ^ r)) :=
    pow_pos (Fact.out : p.Prime).pos _
  have hlt_pow : p ^ PaperLib.IsLocalRing.nilpotencyIndex (_root_.ZMod (p ^ r)) < p ^ r :=
    pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt hk_lt
  exact (Nat.le_of_dvd hpos hzero).not_gt hlt_pow

/-- `PaperLib.IsLocalRing.nilpotencyIndex (ZMod 2) = 1`. -/
theorem nilpotencyIndex_two : PaperLib.IsLocalRing.nilpotencyIndex (_root_.ZMod 2) = 1 :=
  PaperLib.IsLocalRing.nilpotencyIndex_eq_one_iff.mpr (Field.toIsField (_root_.ZMod 2))

/-- `PaperLib.IsLocalRing.localVal (ZMod 2) 1 = 0`. -/
theorem localVal_two_one : PaperLib.IsLocalRing.localVal (_root_.ZMod 2) (1 : _root_.ZMod 2) = 0 :=
  PaperLib.IsLocalRing.localVal_one

/-- `PaperLib.IsLocalRing.localVal (ZMod 2) 0 = 1`. -/
theorem localVal_two_zero :
    PaperLib.IsLocalRing.localVal (_root_.ZMod 2) (0 : _root_.ZMod 2) = 1 := by
  rw [PaperLib.IsLocalRing.localVal_zero, nilpotencyIndex_two]

/-- `PaperLib.IsLocalRing.nilpotencyIndex (ZMod 8) = 3`. -/
theorem nilpotencyIndex_eight : PaperLib.IsLocalRing.nilpotencyIndex (_root_.ZMod 8) = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using nilpotencyIndex_prime_pow 2 3

/-- `PaperLib.IsLocalRing.localVal (ZMod 8) 4 = 2`. -/
theorem localVal_eight_four :
    PaperLib.IsLocalRing.localVal (_root_.ZMod 8) (4 : _root_.ZMod 8) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmax : _root_.IsLocalRing.maximalIdeal (_root_.ZMod 8) =
      _root_.Ideal.span {(2 : _root_.ZMod 8)} := by
    simpa using _root_.ZMod.maximalIdeal_prime_pow_eq_span_polynomial_zero_divisor 2 3
  have h4 : (4 : _root_.ZMod 8) = (2 : _root_.ZMod 8) ^ 2 := by norm_num
  rw [h4]
  exact PaperLib.IsLocalRing.localVal_pow hmax (by rw [nilpotencyIndex_eight]; decide)

/-- The ideal `(2)` is maximal in `ZMod 12`. -/
theorem isMaximal_span_two_twelve :
    (_root_.Ideal.span {(2 : _root_.ZMod 12)} : _root_.Ideal (_root_.ZMod 12)).IsMaximal :=
  isMaximal_span_prime_of_dvd (p := 2) (n := 12) (by decide)

/-- The ideal `(3)` is maximal in `ZMod 12`. -/
theorem isMaximal_span_three_twelve :
    (_root_.Ideal.span {(3 : _root_.ZMod 12)} : _root_.Ideal (_root_.ZMod 12)).IsMaximal :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  isMaximal_span_prime_of_dvd (p := 3) (n := 12) (by decide)

/-- Every maximal ideal of `ZMod 12` is either `(2)` or `(3)`. -/
theorem maxSpec_twelve_dichotomy (M : MaximalSpectrum (_root_.ZMod 12)) :
    M.asIdeal = _root_.Ideal.span {(2 : _root_.ZMod 12)} ∨
      M.asIdeal = _root_.Ideal.span {(3 : _root_.ZMod 12)} := by
  have h12 : (2 : _root_.ZMod 12) * ((2 : _root_.ZMod 12) * (3 : _root_.ZMod 12)) = 0 := by decide
  have hmem : (2 : _root_.ZMod 12) * ((2 : _root_.ZMod 12) * (3 : _root_.ZMod 12)) ∈ M.asIdeal :=
    h12 ▸ M.asIdeal.zero_mem
  rcases M.isMaximal.isPrime.mem_or_mem hmem with h2 | h23
  · left
    exact (isMaximal_span_two_twelve.eq_of_le M.isMaximal.ne_top
      ((_root_.Ideal.span_singleton_le_iff_mem _).mpr h2)).symm
  · rcases M.isMaximal.isPrime.mem_or_mem h23 with h2 | h3
    · left
      exact (isMaximal_span_two_twelve.eq_of_le M.isMaximal.ne_top
        ((_root_.Ideal.span_singleton_le_iff_mem _).mpr h2)).symm
    · right
      exact (isMaximal_span_three_twelve.eq_of_le M.isMaximal.ne_top
        ((_root_.Ideal.span_singleton_le_iff_mem _).mpr h3)).symm

/-- `nilradical (ZMod 12) = _root_.Ideal.span {(6 : ZMod 12)}`. -/
theorem nilradical_twelve_eq_span_six :
    nilradical (_root_.ZMod 12) = _root_.Ideal.span {(6 : _root_.ZMod 12)} := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [_root_.IsArtinianRing.nilradical_eq_iInf (_root_.ZMod 12), _root_.Ideal.mem_iInf] at hx
    have hx2 : x ∈ _root_.Ideal.span {(2 : _root_.ZMod 12)} :=
      hx ⟨_root_.Ideal.span {(2 : _root_.ZMod 12)}, isMaximal_span_two_twelve⟩
    have hx3 : x ∈ _root_.Ideal.span {(3 : _root_.ZMod 12)} :=
      hx ⟨_root_.Ideal.span {(3 : _root_.ZMod 12)}, isMaximal_span_three_twelve⟩
    obtain ⟨a, ha⟩ := _root_.Ideal.mem_span_singleton'.mp hx2
    obtain ⟨b, hb⟩ := _root_.Ideal.mem_span_singleton'.mp hx3
    have h2 : 2 ∣ x.val := by
      have hcast : ((x.val : ℕ) : _root_.ZMod 2) = 0 := by
        have hφ : _root_.ZMod.castHom (by decide : 2 ∣ 12) (_root_.ZMod 2) x = 0 := by
          rw [← ha, map_mul,
            show _root_.ZMod.castHom (by decide : 2 ∣ 12) (_root_.ZMod 2) 2 = 0 from by decide,
            mul_zero]
        rwa [_root_.ZMod.castHom_apply, _root_.ZMod.cast_eq_val] at hφ
      exact (_root_.ZMod.natCast_eq_zero_iff x.val 2).mp hcast
    have h3 : 3 ∣ x.val := by
      have hcast : ((x.val : ℕ) : _root_.ZMod 3) = 0 := by
        have hφ : _root_.ZMod.castHom (by decide : 3 ∣ 12) (_root_.ZMod 3) x = 0 := by
          rw [← hb, map_mul,
            show _root_.ZMod.castHom (by decide : 3 ∣ 12) (_root_.ZMod 3) 3 = 0 from by decide,
            mul_zero]
        rwa [_root_.ZMod.castHom_apply, _root_.ZMod.cast_eq_val] at hφ
      exact (_root_.ZMod.natCast_eq_zero_iff x.val 3).mp hcast
    obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
    rw [_root_.Ideal.mem_span_singleton']
    refine ⟨(k : _root_.ZMod 12), ?_⟩
    rw [← _root_.ZMod.natCast_zmod_val x, hk, Nat.cast_mul, mul_comm]
    norm_num
  · rw [_root_.Ideal.span_singleton_le_iff_mem, mem_nilradical]
    exact ⟨2, by decide⟩

/-- `PaperLib.IsArtinianRing.nilradicalPowBotIndex (ZMod 12) = 2`. -/
theorem nilradicalPowBotIndex_twelve :
    PaperLib.IsArtinianRing.nilradicalPowBotIndex (_root_.ZMod 12) = 2 := by
  rw [PaperLib.IsArtinianRing.nilradicalPowBotIndex_def]
  have hsq : nilradical (_root_.ZMod 12) ^ 2 = 0 := by
    rw [nilradical_twelve_eq_span_six, PaperLib.Ideal.span_singleton_pow_eq_span_pow,
      show (6 : _root_.ZMod 12) ^ 2 = 0 by decide, _root_.Ideal.span_singleton_zero,
      _root_.Ideal.zero_eq_bot]
  have hle :
      @Nat.find (fun k ↦ nilradical (_root_.ZMod 12) ^ k = 0) (Classical.decPred _)
          (_root_.IsArtinianRing.isNilpotent_nilradical (_root_.ZMod 12)) ≤ 2 :=
    @Nat.find_min' (fun k ↦ nilradical (_root_.ZMod 12) ^ k = 0) (Classical.decPred _)
      (_root_.IsArtinianRing.isNilpotent_nilradical (_root_.ZMod 12)) 2 hsq
  have h0 : nilradical (_root_.ZMod 12) ^ 0 ≠ 0 := by
    intro h
    have hone : (1 : _root_.ZMod 12) ∈ (0 : _root_.Ideal (_root_.ZMod 12)) := by
      rw [← h, pow_zero, _root_.Ideal.one_eq_top]
      exact Submodule.mem_top
    exact (by decide : (1 : _root_.ZMod 12) ≠ 0) hone
  have h1 : nilradical (_root_.ZMod 12) ^ 1 ≠ 0 := by
    rw [pow_one, nilradical_twelve_eq_span_six, _root_.Ideal.zero_eq_bot, ne_eq,
      _root_.Ideal.span_singleton_eq_bot]
    decide
  have hfind :
      @Nat.find (fun k ↦ nilradical (_root_.ZMod 12) ^ k = 0) (Classical.decPred _)
          (_root_.IsArtinianRing.isNilpotent_nilradical (_root_.ZMod 12)) = 2 := by
    by_contra hne
    have hlt :
        @Nat.find (fun k ↦ nilradical (_root_.ZMod 12) ^ k = 0) (Classical.decPred _)
            (_root_.IsArtinianRing.isNilpotent_nilradical (_root_.ZMod 12)) < 2 :=
      lt_of_le_of_ne hle hne
    have hspec :=
      @Nat.find_spec (fun k ↦ nilradical (_root_.ZMod 12) ^ k = 0) (Classical.decPred _)
        (_root_.IsArtinianRing.isNilpotent_nilradical (_root_.ZMod 12))
    interval_cases
        @Nat.find (fun k ↦ nilradical (_root_.ZMod 12) ^ k = 0) (Classical.decPred _)
          (_root_.IsArtinianRing.isNilpotent_nilradical (_root_.ZMod 12))
    · exact h0 hspec
    · exact h1 hspec
  rw [hfind]
  decide

/-- `PaperLib.IsArtinianRing.equivPiQuotientMaximalPow (ZMod 12)` decomposes `ZMod 12` over two
distinct maximal ideals whose corresponding factors are nontrivial finite Artinian local principal
ideal rings. -/
theorem exists_two_distinct_maximal_factors_twelve :
    ∃ M₁ M₂ : MaximalSpectrum (_root_.ZMod 12), M₁ ≠ M₂ ∧
      (∀ M : MaximalSpectrum (_root_.ZMod 12), M = M₁ ∨ M = M₂) ∧
      _root_.IsLocalRing (_root_.ZMod 12 ⧸
        M₁.asIdeal ^ PaperLib.IsArtinianRing.nilradicalPowBotIndex (_root_.ZMod 12)) ∧
      _root_.IsArtinianRing (_root_.ZMod 12 ⧸
        M₁.asIdeal ^ PaperLib.IsArtinianRing.nilradicalPowBotIndex (_root_.ZMod 12)) ∧
      IsPrincipalIdealRing (_root_.ZMod 12 ⧸
        M₁.asIdeal ^ PaperLib.IsArtinianRing.nilradicalPowBotIndex (_root_.ZMod 12)) ∧
      Finite (_root_.ZMod 12 ⧸
        M₁.asIdeal ^ PaperLib.IsArtinianRing.nilradicalPowBotIndex (_root_.ZMod 12)) ∧
      _root_.IsLocalRing (_root_.ZMod 12 ⧸
        M₂.asIdeal ^ PaperLib.IsArtinianRing.nilradicalPowBotIndex (_root_.ZMod 12)) ∧
      _root_.IsArtinianRing (_root_.ZMod 12 ⧸
        M₂.asIdeal ^ PaperLib.IsArtinianRing.nilradicalPowBotIndex (_root_.ZMod 12)) ∧
      IsPrincipalIdealRing (_root_.ZMod 12 ⧸
        M₂.asIdeal ^ PaperLib.IsArtinianRing.nilradicalPowBotIndex (_root_.ZMod 12)) ∧
      Finite (_root_.ZMod 12 ⧸
        M₂.asIdeal ^ PaperLib.IsArtinianRing.nilradicalPowBotIndex (_root_.ZMod 12)) ∧
      Function.Bijective
        (PaperLib.IsArtinianRing.equivPiQuotientMaximalPow (_root_.ZMod 12)) := by
  let M₁ : MaximalSpectrum (_root_.ZMod 12) :=
    ⟨_root_.Ideal.span {(2 : _root_.ZMod 12)}, isMaximal_span_two_twelve⟩
  let M₂ : MaximalSpectrum (_root_.ZMod 12) :=
    ⟨_root_.Ideal.span {(3 : _root_.ZMod 12)}, isMaximal_span_three_twelve⟩
  refine ⟨M₁, M₂, ?_, ?_,
    PaperLib.IsArtinianRing.isLocalRing_quotient_maximalPow M₁,
    PaperLib.IsArtinianRing.isArtinianRing_quotient_maximalPow M₁,
    PaperLib.IsArtinianRing.isPrincipalIdealRing_quotient_maximalPow M₁,
    PaperLib.IsArtinianRing.finite_quotient_maximalPow M₁,
    PaperLib.IsArtinianRing.isLocalRing_quotient_maximalPow M₂,
    PaperLib.IsArtinianRing.isArtinianRing_quotient_maximalPow M₂,
    PaperLib.IsArtinianRing.isPrincipalIdealRing_quotient_maximalPow M₂,
    PaperLib.IsArtinianRing.finite_quotient_maximalPow M₂,
    (PaperLib.IsArtinianRing.equivPiQuotientMaximalPow (_root_.ZMod 12)).bijective⟩
  · intro heq
    have h2 : (2 : _root_.ZMod 12) ∈ _root_.Ideal.span {(3 : _root_.ZMod 12)} := by
      have hm : _root_.Ideal.span {(2 : _root_.ZMod 12)} =
          _root_.Ideal.span {(3 : _root_.ZMod 12)} :=
        congrArg MaximalSpectrum.asIdeal heq
      rw [← hm]
      exact _root_.Ideal.mem_span_singleton_self (2 : _root_.ZMod 12)
    obtain ⟨c, hc⟩ := _root_.Ideal.mem_span_singleton'.mp h2
    revert c
    decide
  · intro M
    simpa only [MaximalSpectrum.ext_iff] using maxSpec_twelve_dichotomy M

/-- Sharpness: `ZMod 2 × ZMod 2` is a finite commutative Artinian principal ideal ring that is
not local. -/
theorem finite_pir_not_isLocalRing_prod_two_two :
    Finite (_root_.ZMod 2 × _root_.ZMod 2) ∧
      _root_.IsArtinianRing (_root_.ZMod 2 × _root_.ZMod 2) ∧
      IsPrincipalIdealRing (_root_.ZMod 2 × _root_.ZMod 2) ∧
      ¬ _root_.IsLocalRing (_root_.ZMod 2 × _root_.ZMod 2) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun hloc ↦ ?_⟩
  have hsum : ((1, 0) : _root_.ZMod 2 × _root_.ZMod 2) + (0, 1) = 1 := by ext <;> simp
  rcases hloc.isUnit_or_isUnit_of_add_one hsum with ⟨u, hu⟩ | ⟨u, hu⟩
  · have h := congrArg Prod.snd u.mul_inv
    rw [Prod.snd_mul, congrArg Prod.snd hu, zero_mul] at h
    exact zero_ne_one h
  · have h := congrArg Prod.fst u.mul_inv
    rw [Prod.fst_mul, congrArg Prod.fst hu, zero_mul] at h
    exact zero_ne_one h

end ZMod

end ConcreteWitnesses

end PaperLib
