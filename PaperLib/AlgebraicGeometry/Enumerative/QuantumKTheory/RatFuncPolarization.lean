/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.PartialFractions

/-!
# Rational Function Polarization, Localizations, and Adams Automorphisms

Reusable algebraic infrastructure on `RatFunc K`, `PowerSeries K`, and `LaurentSeries K`, proved
under standard Lean axioms:

1. **Canonical polarization `RatFunc K = K_+ ⊕ K_-`** over any field `K`:
   `PaperLib.RatFunc.laurentPolyAlgHom` embeds `K[T;T⁻¹]` into `K⟮X⟯`
   (`PaperLib.RatFunc.laurentPolySubmodule K`), complementary to
   `PaperLib.RatFunc.reducedSubmodule K` (regular at `0`, vanishing at `∞`), giving
   `PaperLib.RatFunc.isCompl_laurentPoly_reduced`, projections
   `PaperLib.RatFunc.polarPlusProj` / `PaperLib.RatFunc.polarMinusProj`, and
   `PaperLib.RatFunc.polarizationEquiv : K⟮X⟯ ≃ₗ[K] K[T;T⁻¹] × K_-`.
2. **Localization ring homomorphisms `RatFunc K →+* LaurentSeries K`** at `ζ⁻¹ ∈ Kˣ`:
   `PaperLib.RatFunc.shiftLaurentHom`, `PaperLib.RatFunc.locAtOneHom`, regularity/unit criteria,
   exact pole-splitting and cotangent-twist pole cancellation (`CharZero K`), and a negative
   witness over `ℚ`.
3. **Adams scaling automorphisms** `q ↦ q^m` and `q ↦ q^{1/m}` (`1 ≤ m`, `CharZero K`) on
   `PowerSeries K` (`PaperLib.PowerSeries.qPowSubst`, `PaperLib.PowerSeries.qRootSeries`,
   `PaperLib.PowerSeries.qRootSubst`, `PaperLib.PowerSeries.adamsSubstEquiv`) and
   `LaurentSeries K` (`PaperLib.LaurentSeries.adamsEquiv`), plus principal-part identities at
   roots of unity.

## Main definitions

- `PaperLib.RatFunc.laurentPolyAlgHom`, `PaperLib.RatFunc.laurentPolySubalgebra`,
  `PaperLib.RatFunc.laurentPolySubmodule`, `PaperLib.RatFunc.laurentPolyEquiv`,
  `PaperLib.RatFunc.reducedSubmodule`, `PaperLib.RatFunc.polarPlusProj`,
  `PaperLib.RatFunc.polarMinusProj`, `PaperLib.RatFunc.polarizationEquiv`.
- `PaperLib.RatFunc.shiftPolyHom`, `PaperLib.RatFunc.shiftLaurentHom`,
  `PaperLib.RatFunc.locAtOneHom`.
- `PaperLib.PowerSeries.qPowSubst`, `PaperLib.PowerSeries.adamsCoord`,
  `PaperLib.PowerSeries.qRootSeries`, `PaperLib.PowerSeries.qRootSubst`,
  `PaperLib.PowerSeries.adamsSubstEquiv`, `PaperLib.LaurentSeries.adamsEquiv`.

## Main results

- `PaperLib.RatFunc.isCompl_laurentPoly_reduced`: canonical direct-sum splitting
  `RatFunc K = K_+ ⊕ K_-`.
- `PaperLib.RatFunc.shiftLaurentHom_div_mem_powerSeries`,
  `PaperLib.RatFunc.shiftLaurentHom_inv_one_sub_X_pow_isUnit`,
  `PaperLib.RatFunc.inv_one_sub_X_pow_sub_div_one_sub`,
  `PaperLib.RatFunc.locAtOneHom_inv_one_sub_X_pow_sub_div_one_sub`,
  `PaperLib.RatFunc.cotangentTwist_pair_regular`,
  `PaperLib.RatFunc.inv_one_sub_X_shift_not_mem_laurentPoly`,
  `PaperLib.RatFunc.mem_laurentPolySubmodule_of_forall_shiftLaurentHom_mem_powerSeries`.
- `PaperLib.PowerSeries.qRootSeries_eq_binomialSeries`,
  `PaperLib.LaurentSeries.inv_one_sub_one_add_X_pow_sub_mem_powerSeries`,
  `PaperLib.LaurentSeries.inv_one_sub_adamsEquiv_symm_sub_mem_powerSeries`,
  `PaperLib.LaurentSeries.adamsEquiv_symm_shiftLaurentHom_inv_one_sub_X_pow_mul`,
  `PaperLib.LaurentSeries.adamsEquiv_symm_shiftLaurentHom_inv_one_sub_X_pow_isUnit`.
- `PaperLib.LaurentSeries.adamsEquiv_symm_shiftLaurentHom_inv_one_sub_X_pow_mul_sub_mem_powerSeries`

## References

- A. Givental and Y.-P. Lee (2003), *Quantum K-theory on flag manifolds, finite-difference Toda
  lattices and quantum groups*, Inventiones Mathematicae, DOI: 10.1007/s00222-002-0250-y.
- Y.-P. Lee (2004), *Quantum K-theory, I: Foundations*, Duke Mathematical Journal,
  DOI: 10.1215/s0012-7094-04-12131-1.
- T. Coates and A. Givental (2007), *Quantum Riemann-Roch, Lefschetz and Serre*, Annals of
  Mathematics, DOI: 10.4007/annals.2007.165.15.
- M. A. Guest (1997), *Harmonic Maps, Loop Groups, and Integrable Systems*, Cambridge University
  Press, DOI: 10.1017/cbo9781139174848.
- D. Knutson (1973), *Lambda-Rings and the Representation Theory of the Symmetric Group*, Springer.

## Tags

rational functions, polarization, Laurent polynomials, Laurent series, Adams operations,
quantum K-theory
-/

public section

open scoped LaurentPolynomial LaurentSeries PowerSeries Polynomial

/-! ### Section 1: Canonical polarization of `RatFunc K` -/
namespace PaperLib.RatFunc
open _root_.RatFunc
section Polarization
open Polynomial (toLaurent toLaurent_X X_mul_divX_add X_dvd_iff natDegree_X_mul
  degree_eq_natDegree natDegree_sub_eq_of_prod_eq mul_coeff_zero degree_add_le degree_mul
  degree_ne_bot degree_zero degree_C_mul natDegree_zero natDegree_X_add_C
  natDegree_eq_zero_of_isUnit div_eq_quo_add_rem_div_add_rem_div monic_X_pow coeff_X_pow
  natDegree_one natDegree_neg natDegree_X_pow_sub_C)
variable (K : Type*) [Field K]

/-- The canonical `K`-algebra embedding `K[T;T⁻¹] →ₐ[K] K⟮X⟯` sending `T n` to `X ^ n`. -/
@[expose] noncomputable def laurentPolyAlgHom : LaurentPolynomial K →ₐ[K] RatFunc K where
  toRingHom := LaurentPolynomial.eval₂ (C : K →+* RatFunc K) (Units.mk0 (X : RatFunc K) X_ne_zero)
  commutes' r := by change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.C r) = _; simp

theorem laurentPolyAlgHom_def : (laurentPolyAlgHom K : LaurentPolynomial K →+* RatFunc K) =
    LaurentPolynomial.eval₂ (C : K →+* RatFunc K) (Units.mk0 (X : RatFunc K) X_ne_zero) := rfl

variable {K}
@[simp, grind =] theorem laurentPolyAlgHom_C (r : K) :
    laurentPolyAlgHom K (LaurentPolynomial.C r) = C r := by
  change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.C r) = C r; simp

@[simp, grind =] theorem laurentPolyAlgHom_T (n : ℤ) :
    laurentPolyAlgHom K (LaurentPolynomial.T n) = (X : RatFunc K) ^ n := by
  change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T n) = _
  simp [Units.val_zpow_eq_zpow_val]

@[simp, grind =] theorem laurentPolyAlgHom_toLaurent (p : K[X]) :
    laurentPolyAlgHom K (toLaurent p) = algebraMap K[X] (RatFunc K) p := by
  have h : (laurentPolyAlgHom K).toRingHom.comp toLaurent = algebraMap K[X] (RatFunc K) :=
    Polynomial.ringHom_ext (fun r ↦ by simp [algebraMap_C]) <| by
      change laurentPolyAlgHom K (toLaurent Polynomial.X) = _
      rw [toLaurent_X, laurentPolyAlgHom_T, zpow_one, algebraMap_X]
  exact DFunLike.congr_fun h p

/-- The canonical embedding `LaurentPolynomial K →ₐ[K] RatFunc K` is injective. -/
theorem laurentPolyAlgHom_injective : Function.Injective (laurentPolyAlgHom K) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  have h0 : algebraMap K[X] (RatFunc K) p = 0 := by
    rw [← laurentPolyAlgHom_toLaurent, hp, map_mul, hf, zero_mul]
  rw [(map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mp h0, map_zero] at hp
  simpa [LaurentPolynomial.mul_T_assoc] using congrArg (· * LaurentPolynomial.T (-(n : ℤ))) hp.symm

variable (K)
/-- The subalgebra `K_+ ⊆ K⟮X⟯` of Laurent polynomials in `X`. -/
@[expose] noncomputable def laurentPolySubalgebra : Subalgebra K (RatFunc K) :=
  (laurentPolyAlgHom K).range

theorem laurentPolySubalgebra_def : laurentPolySubalgebra K = (laurentPolyAlgHom K).range := rfl

/-- The `K`-submodule `K_+ ⊆ K⟮X⟯` of Laurent polynomials in `X`. -/
@[expose] noncomputable def laurentPolySubmodule : Submodule K (RatFunc K) :=
  Subalgebra.toSubmodule (laurentPolySubalgebra K)

theorem laurentPolySubmodule_def :
    laurentPolySubmodule K = Subalgebra.toSubmodule (laurentPolySubalgebra K) := rfl

/-- The canonical `K`-algebra isomorphism `LaurentPolynomial K ≃ₐ[K] laurentPolySubalgebra K`. -/
@[expose] noncomputable def laurentPolyEquiv : LaurentPolynomial K ≃ₐ[K] laurentPolySubalgebra K :=
  AlgEquiv.ofInjective (laurentPolyAlgHom K) laurentPolyAlgHom_injective

variable {K}
@[grind =] theorem mem_laurentPolySubalgebra_iff {f : RatFunc K} :
    f ∈ laurentPolySubalgebra K ↔ ∃ g : LaurentPolynomial K, laurentPolyAlgHom K g = f := Iff.rfl

@[grind =] theorem mem_laurentPolySubmodule_iff {f : RatFunc K} :
    f ∈ laurentPolySubmodule K ↔ ∃ g : LaurentPolynomial K, laurentPolyAlgHom K g = f := Iff.rfl

@[simp, grind =] theorem coe_laurentPolyEquiv_apply (g : LaurentPolynomial K) :
    ((laurentPolyEquiv K g : laurentPolySubalgebra K) : RatFunc K) = laurentPolyAlgHom K g := rfl

@[simp, grind =] theorem laurentPolyEquiv_symm_apply_laurentPolyAlgHom (g : LaurentPolynomial K) :
    (laurentPolyEquiv K).symm ⟨laurentPolyAlgHom K g, ⟨g, rfl⟩⟩ = g :=
  laurentPolyAlgHom_injective <|
    congrArg Subtype.val ((laurentPolyEquiv K).apply_symm_apply ⟨laurentPolyAlgHom K g, g, rfl⟩)

theorem algebraMap_mem_laurentPolySubmodule (p : K[X]) :
    algebraMap K[X] (RatFunc K) p ∈ laurentPolySubmodule K :=
  ⟨toLaurent p, laurentPolyAlgHom_toLaurent p⟩

theorem X_zpow_mem_laurentPolySubmodule (n : ℤ) :
    (X : RatFunc K) ^ n ∈ laurentPolySubmodule K := ⟨LaurentPolynomial.T n, laurentPolyAlgHom_T n⟩

/-- An element of `K⟮X⟯` is a Laurent polynomial iff it can be written as `p / X ^ n`. -/
theorem mem_laurentPolySubmodule_iff_exists_div_X_pow {f : RatFunc K} :
    f ∈ laurentPolySubmodule K ↔ ∃ (n : ℕ) (p : K[X]),
      f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) (Polynomial.X ^ n) := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨n, p, hf⟩ ↦ ⟨toLaurent p * LaurentPolynomial.T (-(n : ℤ)), ?_⟩⟩
  · subst hg; obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow g
    refine ⟨n, p, (eq_div_iff (by simp [algebraMap_X, X_ne_zero])).mpr ?_⟩
    have hm := congrArg (laurentPolyAlgHom K) hp
    simp only [map_mul, laurentPolyAlgHom_toLaurent, laurentPolyAlgHom_T, zpow_natCast] at hm
    simpa [map_pow, algebraMap_X] using hm.symm
  · change laurentPolyAlgHom K (toLaurent p * LaurentPolynomial.T (-(n : ℤ))) = f
    rw [hf, map_mul, laurentPolyAlgHom_toLaurent, laurentPolyAlgHom_T, zpow_neg, zpow_natCast,
      map_pow, algebraMap_X, div_eq_mul_inv]

/-- An element of `K⟮X⟯` is a Laurent polynomial iff its denominator divides some `X ^ n`. -/
theorem mem_laurentPolySubmodule_iff_denom_dvd_X_pow {f : RatFunc K} :
    f ∈ laurentPolySubmodule K ↔ ∃ n : ℕ, f.denom ∣ (Polynomial.X : K[X]) ^ n := by
  rw [mem_laurentPolySubmodule_iff_exists_div_X_pow]
  refine ⟨fun ⟨n, p, hf⟩ ↦ ⟨n, (denom_dvd (pow_ne_zero n Polynomial.X_ne_zero)).mpr ⟨p, hf⟩⟩,
    fun ⟨n, q, hq⟩ ↦ ⟨n, f.num * q, ?_⟩⟩
  have hq_ne : algebraMap K[X] (RatFunc K) q ≠ 0 := fun h0 ↦ pow_ne_zero n Polynomial.X_ne_zero <|
    by rw [hq, (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mp h0, mul_zero]
  rw [hq, map_mul, map_mul, mul_div_mul_right _ _ hq_ne, num_div_denom]

private lemma ne_zero_of_coeff_zero {q : K[X]} (hq : q.coeff 0 ≠ 0) : q ≠ 0 :=
  fun h ↦ by simp [h] at hq

private lemma isCoprime_X_of_coeff_zero_ne_zero {q : K[X]} (hq : q.coeff 0 ≠ 0) :
    IsCoprime (Polynomial.X : K[X]) q :=
  ⟨-Polynomial.C (q.coeff 0)⁻¹ * q.divX, Polynomial.C (q.coeff 0)⁻¹, by
    calc _ = Polynomial.C (q.coeff 0)⁻¹ * (q - Polynomial.X * q.divX) := by ring
      _ = 1 := by rw [sub_eq_of_eq_add' (X_mul_divX_add q).symm, ← map_mul, inv_mul_cancel₀ hq,
          map_one]⟩

private lemma exists_X_pow_mul_monic_coeff_zero_ne_zero (q : K[X]) (hq : q.Monic) :
    ∃ (a : ℕ) (q₀ : K[X]), q₀.Monic ∧ q₀.coeff 0 ≠ 0 ∧ q = Polynomial.X ^ a * q₀ := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    by_cases h0 : q.coeff 0 ≠ 0
    · exact ⟨0, q, hq, h0, by simp⟩
    · obtain ⟨r, hr⟩ := X_dvd_iff.mpr (not_ne_iff.mp h0)
      have hr_ne : r ≠ 0 := fun hr0 ↦ hq.ne_zero (by rw [hr, hr0, mul_zero])
      have hr_m : r.Monic := (by rw [hr, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X,
        one_mul] : q.leadingCoeff = r.leadingCoeff).symm.trans hq.leadingCoeff
      obtain ⟨a, q₀, hm, hc, heq⟩ := ih r.natDegree
        (by rw [← hn, hr, natDegree_X_mul hr_ne]; exact Nat.lt_succ_self _) r hr_m rfl
      exact ⟨a + 1, q₀, hm, hc, by rw [hr, heq, pow_succ', mul_assoc]⟩

private lemma reduced_iff_exists_degree_lt (f : RatFunc K) :
    (f = 0 ∨ (f.intDegree < 0 ∧ f.denom.coeff 0 ≠ 0)) ↔
      ∃ p q : K[X], q.coeff 0 ≠ 0 ∧ p.degree < q.degree ∧
        f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q := by
  refine ⟨?_, fun ⟨p, q, hq0, hdeg, hf⟩ ↦ ?_⟩
  · rintro (rfl | ⟨hdeg, hc⟩)
    · exact ⟨0, 1, by simp, by simp, by simp⟩
    · refine ⟨f.num, f.denom, hc, ?_, (num_div_denom f).symm⟩
      rw [degree_eq_natDegree (num_ne_zero fun h0 ↦ by simp [h0] at hdeg),
        degree_eq_natDegree f.denom_ne_zero]
      exact WithBot.coe_lt_coe.mpr (Int.ofNat_lt.mp (sub_neg.mp hdeg))
  · have hq_ne := ne_zero_of_coeff_zero hq0
    by_cases hp : p = 0
    · exact Or.inl (by simp [hf, hp])
    · right
      have hinj := IsFractionRing.injective K[X] (RatFunc K)
      have hf_ne : f ≠ 0 := hf ▸ div_ne_zero
        ((map_ne_zero_iff _ hinj).mpr hp) ((map_ne_zero_iff _ hinj).mpr hq_ne)
      obtain ⟨r, hr⟩ := (denom_dvd hq_ne).mpr ⟨p, hf⟩
      have hint : f.intDegree = (p.natDegree : ℤ) - (q.natDegree : ℤ) :=
        natDegree_sub_eq_of_prod_eq (num_ne_zero hf_ne) f.denom_ne_zero hp hq_ne
          ((num_mul_eq_mul_denom_iff hq_ne).mpr hf)
      rw [degree_eq_natDegree hp, degree_eq_natDegree hq_ne] at hdeg
      have hnat : p.natDegree < q.natDegree := WithBot.coe_lt_coe.mp hdeg
      exact ⟨by omega, fun h0 ↦ hq0 (by rw [hr, mul_coeff_zero, h0, zero_mul])⟩

variable (K)
/-- The `K`-submodule `K_- ⊆ K⟮X⟯` of reduced rational functions: those regular at `0` and
vanishing at `∞` (`f = 0` or `f.intDegree < 0 ∧ f.denom.coeff 0 ≠ 0`). -/
@[expose]
noncomputable def reducedSubmodule : Submodule K (RatFunc K) where
  carrier := {f : RatFunc K | f = 0 ∨ (f.intDegree < 0 ∧ f.denom.coeff 0 ≠ 0)}
  zero_mem' := Or.inl rfl
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, reduced_iff_exists_degree_lt] at hx hy ⊢
    obtain ⟨p₁, q₁, hq₁, hd₁, rfl⟩ := hx; obtain ⟨p₂, q₂, hq₂, hd₂, rfl⟩ := hy
    have hinj := IsFractionRing.injective K[X] (RatFunc K)
    refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [mul_coeff_zero]; exact mul_ne_zero hq₁ hq₂,
      lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_), by
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _
          ((map_ne_zero_iff _ hinj).mpr (ne_zero_of_coeff_zero hq₁))
          ((map_ne_zero_iff _ hinj).mpr (ne_zero_of_coeff_zero hq₂))]; ring⟩
    · rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr (ne_zero_of_coeff_zero hq₂)) hd₁
    · rw [degree_mul, degree_mul, add_comm q₁.degree]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr (ne_zero_of_coeff_zero hq₁)) hd₂
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq, reduced_iff_exists_degree_lt] at hx ⊢
    obtain ⟨p, q, hq, hd, rfl⟩ := hx
    refine ⟨Polynomial.C c * p, q, hq, ?_, by
      rw [map_mul, algebraMap_C, Algebra.smul_def, mul_div_assoc]; rfl⟩
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_mul, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (ne_zero_of_coeff_zero hq))
    · rw [degree_C_mul hc]; exact hd

variable {K}
@[simp, grind =] theorem mem_reducedSubmodule_iff {f : RatFunc K} :
    f ∈ reducedSubmodule K ↔ f = 0 ∨ (f.intDegree < 0 ∧ f.denom.coeff 0 ≠ 0) := Iff.rfl

/-- Fraction characterization of `reducedSubmodule K` using `Polynomial.degree`. -/
theorem mem_reducedSubmodule_iff_exists_degree_lt {f : RatFunc K} :
    f ∈ reducedSubmodule K ↔ ∃ p q : K[X], q.coeff 0 ≠ 0 ∧ p.degree < q.degree ∧
      f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
  reduced_iff_exists_degree_lt f

/-- Fraction characterization of `reducedSubmodule K` using `Polynomial.natDegree`. -/
theorem mem_reducedSubmodule_iff_exists_div {f : RatFunc K} :
    f ∈ reducedSubmodule K ↔ ∃ p q : K[X], q.coeff 0 ≠ 0 ∧ p.natDegree < q.natDegree ∧
      f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q := by
  rw [mem_reducedSubmodule_iff_exists_degree_lt]
  refine ⟨fun ⟨p, q, hq0, hdeg, hf⟩ ↦ ?_, fun ⟨p, q, hq0, hnat, hf⟩ ↦ ⟨p, q, hq0, ?_, hf⟩⟩
  · by_cases hp : p = 0
    · exact ⟨0, Polynomial.X + Polynomial.C 1, by simp, by
        rw [natDegree_zero, natDegree_X_add_C]; exact Nat.zero_lt_one, by simp [hf, hp]⟩
    · rw [degree_eq_natDegree hp, degree_eq_natDegree (ne_zero_of_coeff_zero hq0)] at hdeg
      exact ⟨p, q, hq0, WithBot.coe_lt_coe.mp hdeg, hf⟩
  · by_cases hp : p = 0
    · rw [hp, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (ne_zero_of_coeff_zero hq0))
    · rw [degree_eq_natDegree hp, degree_eq_natDegree (ne_zero_of_coeff_zero hq0)]
      exact WithBot.coe_lt_coe.mpr hnat

/-- `reducedSubmodule K` is closed under multiplication. -/
theorem reducedSubmodule_mul_mem {x y : RatFunc K} (hx : x ∈ reducedSubmodule K)
    (hy : y ∈ reducedSubmodule K) : x * y ∈ reducedSubmodule K := by
  rw [mem_reducedSubmodule_iff_exists_degree_lt] at hx hy ⊢
  obtain ⟨p₁, q₁, hq₁, hd₁, rfl⟩ := hx; obtain ⟨p₂, q₂, hq₂, hd₂, rfl⟩ := hy
  refine ⟨p₁ * p₂, q₁ * q₂, by rw [mul_coeff_zero]; exact mul_ne_zero hq₁ hq₂, ?_, by
    rw [map_mul, map_mul, div_mul_div_comm]⟩
  rw [degree_mul, degree_mul]
  by_cases hp₁ : p₁ = 0
  · simp [hp₁, bot_lt_iff_ne_bot, ne_zero_of_coeff_zero hq₁, ne_zero_of_coeff_zero hq₂]
  · exact (WithBot.add_lt_add_left (degree_ne_bot.mpr hp₁) hd₂).trans
      (WithBot.add_lt_add_right (degree_ne_bot.mpr (ne_zero_of_coeff_zero hq₂)) hd₁)

variable (K)
/-- **Canonical polarization theorem (`RatFunc K = K_+ ⊕ K_-`)**: over any field `K`,
`laurentPolySubmodule K` and `reducedSubmodule K` are complementary `K`-submodules of `K⟮X⟯`. -/
theorem isCompl_laurentPoly_reduced :
    IsCompl (laurentPolySubmodule K) (reducedSubmodule K) := by
  constructor
  · rw [Submodule.disjoint_def]; intro f hfL hfR; by_contra hf0
    obtain ⟨n, hdvd⟩ := mem_laurentPolySubmodule_iff_denom_dvd_X_pow.mp hfL
    rcases mem_reducedSubmodule_iff.mp hfR with rfl | ⟨hdeg, hc⟩
    · exact hf0 rfl
    have hdeg0 : f.denom.natDegree = 0 := natDegree_eq_zero_of_isUnit
      ((isCoprime_X_of_coeff_zero_ne_zero hc).pow_left.isUnit_of_dvd' hdvd dvd_rfl)
    have : f.intDegree = (f.num.natDegree : ℤ) := by simp [intDegree, hdeg0]
    omega
  · rw [Submodule.codisjoint_iff_exists_add_eq]; intro f
    obtain ⟨a, q₀, hq₀_m, hq₀_c, hfac⟩ :=
      exists_X_pow_mul_monic_coeff_zero_ne_zero f.denom (monic_denom f)
    obtain ⟨q, r₁, r₂, _, hr₂_deg, hpf⟩ := div_eq_quo_add_rem_div_add_rem_div (K := RatFunc K)
      f.num (monic_X_pow a) hq₀_m ((isCoprime_X_of_coeff_zero_ne_zero hq₀_c).pow_left)
    exact ⟨algebraMap K[X] (RatFunc K) q +
        algebraMap K[X] (RatFunc K) r₁ / algebraMap K[X] (RatFunc K) (Polynomial.X ^ a),
      algebraMap K[X] (RatFunc K) r₂ / algebraMap K[X] (RatFunc K) q₀,
      Submodule.add_mem _ (algebraMap_mem_laurentPolySubmodule q)
        (mem_laurentPolySubmodule_iff_exists_div_X_pow.mpr ⟨a, r₁, rfl⟩),
      mem_reducedSubmodule_iff_exists_degree_lt.mpr ⟨r₂, q₀, hq₀_c, hr₂_deg, rfl⟩,
      by rw [← hpf, ← map_mul, ← hfac, num_div_denom]⟩

/-- Projection `π_+ : K⟮X⟯ →ₗ[K] K⟮X⟯` onto `laurentPolySubmodule K` along `reducedSubmodule K`. -/
@[expose]
noncomputable def polarPlusProj : RatFunc K →ₗ[K] RatFunc K :=
  (laurentPolySubmodule K).projection (reducedSubmodule K) (isCompl_laurentPoly_reduced K)

/-- Projection `π_- : K⟮X⟯ →ₗ[K] K⟮X⟯` onto `reducedSubmodule K` along `laurentPolySubmodule K`. -/
@[expose]
noncomputable def polarMinusProj : RatFunc K →ₗ[K] RatFunc K :=
  (reducedSubmodule K).projection (laurentPolySubmodule K) (isCompl_laurentPoly_reduced K).symm

theorem polarPlusProj_def : polarPlusProj K =
    (laurentPolySubmodule K).projection (reducedSubmodule K) (isCompl_laurentPoly_reduced K) := rfl

theorem polarMinusProj_def : polarMinusProj K = (reducedSubmodule K).projection
    (laurentPolySubmodule K) (isCompl_laurentPoly_reduced K).symm := rfl

theorem polarPlusProj_mem (f : RatFunc K) : polarPlusProj K f ∈ laurentPolySubmodule K :=
  Submodule.projection_apply_mem (isCompl_laurentPoly_reduced K) f

theorem polarMinusProj_mem (f : RatFunc K) : polarMinusProj K f ∈ reducedSubmodule K :=
  Submodule.projection_apply_mem (isCompl_laurentPoly_reduced K).symm f

@[simp, grind =] theorem polarPlusProj_add_polarMinusProj (f : RatFunc K) :
    polarPlusProj K f + polarMinusProj K f = f :=
  Submodule.projection_add_projection_eq_self (isCompl_laurentPoly_reduced K) f

theorem polarPlusProj_of_mem {f : RatFunc K} (hf : f ∈ laurentPolySubmodule K) :
    polarPlusProj K f = f :=
  Submodule.projection_apply_of_mem_left (isCompl_laurentPoly_reduced K) hf

theorem polarMinusProj_of_mem {f : RatFunc K} (hf : f ∈ reducedSubmodule K) :
    polarMinusProj K f = f :=
  Submodule.projection_apply_of_mem_left (isCompl_laurentPoly_reduced K).symm hf

theorem polarPlusProj_of_mem_reduced {f : RatFunc K} (hf : f ∈ reducedSubmodule K) :
    polarPlusProj K f = 0 :=
  Submodule.projection_apply_of_mem_right (isCompl_laurentPoly_reduced K) hf

theorem polarMinusProj_of_mem_laurentPoly {f : RatFunc K} (hf : f ∈ laurentPolySubmodule K) :
    polarMinusProj K f = 0 :=
  Submodule.projection_apply_of_mem_right (isCompl_laurentPoly_reduced K).symm hf

@[simp, grind =] theorem polarPlusProj_polarPlusProj (f : RatFunc K) :
    polarPlusProj K (polarPlusProj K f) = polarPlusProj K f :=
  polarPlusProj_of_mem K (polarPlusProj_mem K f)

@[simp, grind =] theorem polarMinusProj_polarMinusProj (f : RatFunc K) :
    polarMinusProj K (polarMinusProj K f) = polarMinusProj K f :=
  polarMinusProj_of_mem K (polarMinusProj_mem K f)

@[simp, grind =] theorem polarPlusProj_comp_self :
    polarPlusProj K ∘ₗ polarPlusProj K = polarPlusProj K := LinearMap.ext (by simp)

@[simp, grind =] theorem polarMinusProj_comp_self :
    polarMinusProj K ∘ₗ polarMinusProj K = polarMinusProj K := LinearMap.ext (by simp)

@[simp, grind =] theorem ker_polarPlusProj : LinearMap.ker (polarPlusProj K) = reducedSubmodule K :=
  Submodule.ker_projection (isCompl_laurentPoly_reduced K)

@[simp, grind =] theorem ker_polarMinusProj : LinearMap.ker (polarMinusProj K) =
    laurentPolySubmodule K := Submodule.ker_projection (isCompl_laurentPoly_reduced K).symm

@[simp, grind =] theorem range_polarPlusProj : LinearMap.range (polarPlusProj K) =
    laurentPolySubmodule K := Submodule.range_projection (isCompl_laurentPoly_reduced K)

@[simp, grind =] theorem range_polarMinusProj : LinearMap.range (polarMinusProj K) =
    reducedSubmodule K := Submodule.range_projection (isCompl_laurentPoly_reduced K).symm

/-- Direct-sum `K`-linear equivalence `K⟮X⟯ ≃ₗ[K] K[T;T⁻¹] × K_-`. -/
@[expose]
noncomputable def polarizationEquiv : RatFunc K ≃ₗ[K] LaurentPolynomial K × reducedSubmodule K :=
  (Submodule.prodEquivOfIsCompl (laurentPolySubmodule K) (reducedSubmodule K)
    (isCompl_laurentPoly_reduced K)).symm.trans
    (LinearEquiv.prodCongr (laurentPolyEquiv K).toLinearEquiv.symm (LinearEquiv.refl K _))

@[simp, grind =] theorem polarizationEquiv_symm_apply
    (p : LaurentPolynomial K) (r : reducedSubmodule K) :
    (polarizationEquiv K).symm (p, r) = laurentPolyAlgHom K p + (r : RatFunc K) := rfl

@[simp, grind =] theorem polarizationEquiv_laurentPolyAlgHom (p : LaurentPolynomial K) :
    polarizationEquiv K (laurentPolyAlgHom K p) = (p, 0) :=
  (polarizationEquiv K).symm.injective (by simp)

@[simp, grind =] theorem polarizationEquiv_reduced (r : reducedSubmodule K) :
    polarizationEquiv K (r : RatFunc K) = (0, r) := (polarizationEquiv K).symm.injective (by simp)

@[simp, grind =] theorem laurentPolyAlgHom_polarizationEquiv_fst (f : RatFunc K) :
    laurentPolyAlgHom K (polarizationEquiv K f).1 = polarPlusProj K f := by
  have h := congrArg (polarPlusProj K) ((polarizationEquiv K).symm_apply_apply f)
  have hm : laurentPolyAlgHom K (polarizationEquiv K f).1 ∈ laurentPolySubmodule K := ⟨_, rfl⟩
  rwa [polarizationEquiv_symm_apply, map_add, polarPlusProj_of_mem K hm,
    polarPlusProj_of_mem_reduced K (polarizationEquiv K f).2.property, add_zero] at h

@[simp, grind =] theorem coe_polarizationEquiv_snd (f : RatFunc K) :
    ((polarizationEquiv K f).2 : RatFunc K) = polarMinusProj K f := by
  have h := congrArg (polarMinusProj K) ((polarizationEquiv K).symm_apply_apply f)
  have hm : laurentPolyAlgHom K (polarizationEquiv K f).1 ∈ laurentPolySubmodule K := ⟨_, rfl⟩
  rwa [polarizationEquiv_symm_apply, map_add, polarMinusProj_of_mem_laurentPoly K hm,
    polarMinusProj_of_mem K (polarizationEquiv K f).2.property, zero_add] at h

variable {K} in
private lemma notMem_laurentPoly_of_mem_reduced {f : RatFunc K} (hf0 : f ≠ 0)
    (hred : f ∈ reducedSubmodule K) : f ∉ laurentPolySubmodule K :=
  fun hmem ↦ hf0 (Submodule.disjoint_def.mp (isCompl_laurentPoly_reduced K).disjoint _ hmem hred)

variable {K} in
private lemma notMem_reduced_of_mem_laurentPoly {f : RatFunc K} (hf0 : f ≠ 0)
    (hL : f ∈ laurentPolySubmodule K) : f ∉ reducedSubmodule K :=
  fun hmem ↦ hf0 (Submodule.disjoint_def.mp (isCompl_laurentPoly_reduced K).disjoint _ hL hmem)

/-- For every `k ≥ 1`, `1 / (1 - X ^ k)` lies in `reducedSubmodule K`. -/
theorem inv_one_sub_X_pow_mem_reducedSubmodule {k : ℕ} (hk : 1 ≤ k) :
    (1 : RatFunc K) / (1 - X ^ k) ∈ reducedSubmodule K := by
  rw [mem_reducedSubmodule_iff_exists_div]
  refine ⟨1, 1 - Polynomial.X ^ k, by simp [coeff_X_pow, show (0 : ℕ) ≠ k by omega], ?_,
    by simp [algebraMap_X]⟩
  rw [natDegree_one, show (1 - (Polynomial.X : K[X]) ^ k) = -(Polynomial.X ^ k - Polynomial.C 1) by
    simp, natDegree_neg, natDegree_X_pow_sub_C]; exact hk

/-- `1 / (1 - X)` lies in `reducedSubmodule K`. -/
theorem inv_one_sub_X_mem_reducedSubmodule : (1 : RatFunc K) / (1 - X) ∈ reducedSubmodule K := by
  simpa using inv_one_sub_X_pow_mem_reducedSubmodule K (k := 1) le_rfl

/-- `1 - X` lies in `laurentPolySubmodule K`. -/
theorem one_sub_X_mem_laurentPolySubmodule : (1 - X : RatFunc K) ∈ laurentPolySubmodule K := by
  have h := algebraMap_mem_laurentPolySubmodule (1 - Polynomial.X : K[X])
  rwa [map_sub, map_one, algebraMap_X] at h

/-- Negative witness: `1 / (1 - X)` does not lie in `laurentPolySubmodule K`. -/
theorem inv_one_sub_X_notMem_laurentPolySubmodule :
    (1 : RatFunc K) / (1 - X) ∉ laurentPolySubmodule K :=
  notMem_laurentPoly_of_mem_reduced (div_ne_zero one_ne_zero fun h ↦ by
    have hp := (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mp
      (by rwa [map_sub, map_one, algebraMap_X] : algebraMap K[X] (RatFunc K) (1 - Polynomial.X) = 0)
    simpa using congrArg (fun p : K[X] ↦ p.coeff 0) hp) (inv_one_sub_X_mem_reducedSubmodule K)

/-- Negative witness: `1` does not lie in `reducedSubmodule K`. -/
theorem one_notMem_reducedSubmodule : (1 : RatFunc K) ∉ reducedSubmodule K :=
  notMem_reduced_of_mem_laurentPoly one_ne_zero
    (by simpa using algebraMap_mem_laurentPolySubmodule (1 : K[X]))

/-- Negative witness: `X` does not lie in `reducedSubmodule K`. -/
theorem X_notMem_reducedSubmodule : (X : RatFunc K) ∉ reducedSubmodule K :=
  notMem_reduced_of_mem_laurentPoly X_ne_zero
    (by simpa [algebraMap_X] using algebraMap_mem_laurentPolySubmodule (Polynomial.X : K[X]))

end Polarization

/-! ### Section 2: Localization ring homomorphisms `RatFunc K →+* LaurentSeries K` -/
section Localization
open HahnSeries (single ofPowerSeries ofPowerSeries_injective C_mul_eq_smul)
open Polynomial (eval₂RingHom mul_comp sub_comp one_comp pow_comp X_comp C_comp comp_X
  coe_evalRingHom)
variable {K : Type*} [Field K]

/-- Polynomial endomorphism `p(X) ↦ p(ζ⁻¹ * (1 + X))` for `ζ : K`. -/
@[expose]
noncomputable def shiftPolyHom (ζ : K) : K[X] →+* K[X] :=
  eval₂RingHom Polynomial.C (Polynomial.C ζ⁻¹ * (1 + Polynomial.X))

private lemma shiftPolyHom_injective {ζ : K} (hζ : ζ ≠ 0) : Function.Injective (shiftPolyHom ζ) :=
  Function.LeftInverse.injective
    (g := eval₂RingHom Polynomial.C (Polynomial.C ζ * Polynomial.X - 1)) fun p ↦ by
      have hleft : (eval₂RingHom Polynomial.C (Polynomial.C ζ * Polynomial.X - 1)).comp
          (shiftPolyHom ζ) = RingHom.id K[X] :=
        Polynomial.ringHom_ext (fun r ↦ by simp [shiftPolyHom]) <| by
          simp only [RingHom.comp_apply, RingHom.id_apply, shiftPolyHom,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_mul,
            Polynomial.eval₂_C, Polynomial.eval₂_add, Polynomial.eval₂_one]
          rw [show Polynomial.C ζ⁻¹ * (1 + (Polynomial.C ζ * Polynomial.X - 1)) =
            Polynomial.C (ζ⁻¹ * ζ) * Polynomial.X by rw [map_mul]; ring,
            inv_mul_cancel₀ hζ, map_one, one_mul]
      exact DFunLike.congr_fun hleft p

/-- For nonzero `ζ` and `p ≠ 0`, `p(ζ⁻¹ * (1 + X))` is nonzero in `LaurentSeries K`. -/
theorem coe_shiftPolyHom_ne_zero {ζ : K} (hζ : ζ ≠ 0) {p : K[X]} (hp : p ≠ 0) :
    (((shiftPolyHom ζ p : K[X]) : PowerSeries K) : LaurentSeries K) ≠ 0 :=
  (map_ne_zero_iff (ofPowerSeries ℤ K) ofPowerSeries_injective).mpr <| by
    simpa [Polynomial.coe_eq_zero_iff] using fun h0 ↦
      hp (shiftPolyHom_injective hζ (h0.trans (map_zero _).symm))

/-- Localization ring homomorphism `RatFunc K →+* LaurentSeries K` expanding `f(q / ζ)` around
`q = 1` in powers of `u = q - 1 = HahnSeries.single 1 1`, sending `X ↦ ζ⁻¹ • (1 + u)`. -/
@[expose]
noncomputable def shiftLaurentHom (ζ : K) (hζ : ζ ≠ 0) : RatFunc K →+* LaurentSeries K :=
  IsLocalization.lift (M := nonZeroDivisors K[X])
    (g := ((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).comp (shiftPolyHom ζ))
    fun ⟨_, hp⟩ ↦ isUnit_iff_ne_zero.mpr (coe_shiftPolyHom_ne_zero hζ (nonZeroDivisors.ne_zero hp))

theorem shiftLaurentHom_def (ζ : K) (hζ : ζ ≠ 0) :
    shiftLaurentHom ζ hζ = IsLocalization.lift (M := nonZeroDivisors K[X])
      (g := ((ofPowerSeries ℤ K).comp Polynomial.coeToPowerSeries.ringHom).comp (shiftPolyHom ζ))
      fun ⟨_, hp⟩ ↦
        isUnit_iff_ne_zero.mpr (coe_shiftPolyHom_ne_zero hζ (nonZeroDivisors.ne_zero hp)) := rfl

@[simp, grind =] theorem shiftLaurentHom_algebraMap (ζ : K) (hζ : ζ ≠ 0) (p : K[X]) :
    shiftLaurentHom ζ hζ (algebraMap K[X] (RatFunc K) p) =
      (((p.comp (Polynomial.C ζ⁻¹ * (1 + Polynomial.X)) : K[X]) : K⟦X⟧) : K⸨X⸩) := by
  rw [shiftLaurentHom_def, IsLocalization.lift_eq]; rfl

theorem shiftLaurentHom_div (ζ : K) (hζ : ζ ≠ 0) (p g : K[X]) :
    shiftLaurentHom ζ hζ (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) g) =
      ((((p.comp (Polynomial.C ζ⁻¹ * (1 + Polynomial.X)) : K[X]) : K⟦X⟧) : K⸨X⸩)) /
      ((((g.comp (Polynomial.C ζ⁻¹ * (1 + Polynomial.X)) : K[X]) : K⟦X⟧) : K⸨X⸩)) := by
  rw [map_div₀, shiftLaurentHom_algebraMap, shiftLaurentHom_algebraMap]

@[simp, grind =] theorem shiftLaurentHom_C (ζ : K) (hζ : ζ ≠ 0) (r : K) :
    shiftLaurentHom ζ hζ (C r) = HahnSeries.C r := by
  rw [← algebraMap_C, shiftLaurentHom_algebraMap]; simp

@[simp, grind =] theorem shiftLaurentHom_smul (ζ : K) (hζ : ζ ≠ 0) (r : K) (f : RatFunc K) :
    shiftLaurentHom ζ hζ (r • f) = r • shiftLaurentHom ζ hζ f := by
  rw [Algebra.smul_def, show algebraMap K (RatFunc K) r = C r from rfl,
    map_mul, shiftLaurentHom_C, C_mul_eq_smul]

@[simp, grind =] theorem shiftLaurentHom_X (ζ : K) (hζ : ζ ≠ 0) :
    shiftLaurentHom ζ hζ X = ζ⁻¹ • (1 + single 1 1) := by
  rw [← algebraMap_X, shiftLaurentHom_algebraMap, X_comp]; simp

/-- Localization ring homomorphism `RatFunc K →+* LaurentSeries K` expanding around `q = 1` in
powers of `u = q - 1 = HahnSeries.single 1 1`, sending `X ↦ 1 + u`. -/
@[expose]
noncomputable def locAtOneHom : RatFunc K →+* LaurentSeries K := shiftLaurentHom (1 : K) one_ne_zero

theorem locAtOneHom_def : (locAtOneHom (K := K)) = shiftLaurentHom (1 : K) one_ne_zero := rfl

@[simp, grind =] theorem locAtOneHom_X : locAtOneHom (X : RatFunc K) = 1 + single 1 1 := by
  rw [locAtOneHom_def, shiftLaurentHom_X, inv_one, one_smul]

@[simp, grind =] theorem locAtOneHom_C (r : K) : locAtOneHom (C r) = HahnSeries.C r :=
  shiftLaurentHom_C 1 one_ne_zero r

@[simp, grind =] theorem locAtOneHom_smul (r : K) (f : RatFunc K) :
    locAtOneHom (r • f) = r • locAtOneHom f := shiftLaurentHom_smul 1 one_ne_zero r f

@[simp, grind =] theorem locAtOneHom_algebraMap (p : K[X]) :
    locAtOneHom (algebraMap K[X] (RatFunc K) p) = (((p.comp (1 + Polynomial.X) : K[X]) : K⟦X⟧) :
      K⸨X⸩) := by rw [locAtOneHom_def, shiftLaurentHom_algebraMap]; simp

private lemma constantCoeff_comp_shift (ζ : K) (p : K[X]) :
    PowerSeries.constantCoeff ((p.comp (Polynomial.C ζ⁻¹ * (1 + Polynomial.X)) : K[X]) : K⟦X⟧) =
      p.eval ζ⁻¹ := by
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]; simp

private lemma isUnit_comp_shift {ζ : K} {g : K[X]} (hg : g.eval ζ⁻¹ ≠ 0) :
    IsUnit ((g.comp (Polynomial.C ζ⁻¹ * (1 + Polynomial.X)) : K[X]) : K⟦X⟧) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr <|
    isUnit_iff_ne_zero.mpr (by rw [constantCoeff_comp_shift]; exact hg)

/-- Any rational function `p / g` with `g.eval ζ⁻¹ ≠ 0` maps under `shiftLaurentHom ζ hζ` into
`PowerSeries K ⊆ LaurentSeries K` with constant term `p.eval ζ⁻¹ / g.eval ζ⁻¹`. -/
theorem shiftLaurentHom_div_mem_powerSeries {ζ : K} (hζ : ζ ≠ 0) {p g : K[X]}
    (hg : g.eval ζ⁻¹ ≠ 0) :
    ∃ s : PowerSeries K, (s : LaurentSeries K) =
        shiftLaurentHom ζ hζ (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) g) ∧
      PowerSeries.constantCoeff s = p.eval ζ⁻¹ / g.eval ζ⁻¹ := by
  obtain ⟨u, hu⟩ := isUnit_comp_shift (ζ := ζ) hg
  refine ⟨((p.comp (Polynomial.C ζ⁻¹ * (1 + Polynomial.X)) : K[X]) : K⟦X⟧) * ↑u⁻¹, ?_, ?_⟩
  · have hu_ne : ((u : K⟦X⟧) : K⸨X⸩) ≠ 0 :=
      (map_ne_zero_iff (ofPowerSeries ℤ K) ofPowerSeries_injective).mpr u.ne_zero
    rw [shiftLaurentHom_div, PowerSeries.coe_mul, ← hu, eq_div_iff hu_ne, mul_assoc,
      ← PowerSeries.coe_mul, Units.inv_mul, PowerSeries.coe_one, mul_one]
  · rw [map_mul, constantCoeff_comp_shift, div_eq_mul_inv]
    exact congrArg _ <| eq_inv_of_mul_eq_one_right <| by
      rw [← constantCoeff_comp_shift ζ g, ← hu, ← map_mul, Units.mul_inv, map_one]

/-- If `ζ ≠ 0` and `ζ ^ k ≠ 1`, then `shiftLaurentHom ζ hζ ((1 - X ^ k)⁻¹)` is a power-series unit
in `(PowerSeries K)ˣ` with constant term `(1 - ζ⁻¹ ^ k)⁻¹`. -/
theorem shiftLaurentHom_inv_one_sub_X_pow_isUnit {ζ : K} (hζ : ζ ≠ 0) {k : ℕ} (hζk : ζ ^ k ≠ 1) :
    ∃ s : (PowerSeries K)ˣ,
      ((s : PowerSeries K) : LaurentSeries K) = shiftLaurentHom ζ hζ ((1 - X ^ k)⁻¹) ∧
      PowerSeries.constantCoeff (s : PowerSeries K) = (1 - ζ⁻¹ ^ k)⁻¹ := by
  have hge : (1 - Polynomial.X ^ k : K[X]).eval ζ⁻¹ ≠ 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      sub_ne_zero]
    intro h; apply hζk
    have h1 : (ζ⁻¹) ^ k * ζ ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hζ, one_pow]
    rwa [← h, one_mul] at h1
  obtain ⟨u, hu⟩ := isUnit_comp_shift (ζ := ζ) hge
  refine ⟨u⁻¹, ?_, eq_inv_of_mul_eq_one_right ?_⟩
  · rw [show (1 - X ^ k : RatFunc K)⁻¹ = algebraMap K[X] (RatFunc K) 1 /
        algebraMap K[X] (RatFunc K) (1 - Polynomial.X ^ k) by simp [algebraMap_X],
      shiftLaurentHom_div, one_comp, Polynomial.coe_one, PowerSeries.coe_one, one_div, ← hu]
    exact eq_inv_of_mul_eq_one_left (by rw [← PowerSeries.coe_mul, Units.inv_mul,
      PowerSeries.coe_one])
  · rw [show (1 - ζ⁻¹ ^ k : K) = PowerSeries.constantCoeff (u : K⟦X⟧) by
      rw [hu, constantCoeff_comp_shift]; simp, ← map_mul, Units.mul_inv, map_one]

private noncomputable abbrev geomSum (k : ℕ) : K[X] := ∑ i ∈ Finset.range k, Polynomial.X ^ i

private lemma one_sub_X_mul_geomSum (k : ℕ) :
    (1 - Polynomial.X : K[X]) * geomSum k = 1 - Polynomial.X ^ k := by
  induction k with
  | zero => simp [geomSum]
  | succ k ih => rw [geomSum, Finset.sum_range_succ, mul_add, ih, pow_succ']; ring

private lemma eval_one_geomSum (k : ℕ) : (geomSum (K := K) k).eval 1 = (k : K) := by
  rw [geomSum, ← coe_evalRingHom, map_sum]; simp

section PoleSplitting
variable [CharZero K]

private noncomputable abbrev weightedSum (k : ℕ) : K[X] :=
  ∑ j ∈ Finset.range k, Polynomial.C (((k - 1 - j : ℕ) : K)) * Polynomial.X ^ j

private lemma one_sub_X_mul_weighted_sum (k : ℕ) :
    (1 - Polynomial.X : K[X]) * weightedSum k = Polynomial.C (k : K) - geomSum k := by
  induction k with
  | zero => simp [weightedSum, geomSum]
  | succ k ih =>
    have hsplit : weightedSum (K := K) (k + 1) = weightedSum k + geomSum k := by
      rw [weightedSum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero,
        map_zero, zero_mul, add_zero, weightedSum, geomSum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [show k - j = (k - 1 - j) + 1 by have := Finset.mem_range.mp hj; omega,
          Nat.cast_add, Nat.cast_one, map_add, map_one, add_mul, one_mul]
    rw [hsplit, mul_add, ih, one_sub_X_mul_geomSum]
    simp only [geomSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

private lemma eval_one_weighted_sum (k : ℕ) :
    (weightedSum (K := K) k).eval 1 = (k : K) * ((k : K) - 1) / 2 := by
  rw [weightedSum, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one, ← Nat.cast_sum]
  rw [Finset.sum_range_reflect (fun i ↦ i) k]
  rcases k with _ | k
  · simp
  · rw [eq_div_iff (two_ne_zero : (2 : K) ≠ 0), Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact_mod_cast (Finset.sum_range_id_mul_two (k + 1)).trans (by simp)

private lemma rat_pole_split_comp {k : ℕ} (hk : 1 ≤ k) {y : K[X]} (hy1 : y.eval 1 = 1)
    (hy_ne : 1 - y ≠ 0) :
    (1 - algebraMap K[X] (RatFunc K) y ^ k)⁻¹ -
        (k : K)⁻¹ • (1 - algebraMap K[X] (RatFunc K) y)⁻¹ =
      algebraMap K[X] (RatFunc K) ((weightedSum k).comp y) /
        algebraMap K[X] (RatFunc K) (Polynomial.C (k : K) * (geomSum k).comp y) := by
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set Y : RatFunc K := algebraMap K[X] (RatFunc K) y
  set G : RatFunc K := algebraMap K[X] (RatFunc K) ((geomSum k).comp y)
  set Ck : RatFunc K := C (k : K)
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have h1y : 1 - Y ≠ 0 := by simpa [Y] using (map_ne_zero_iff _ hinj).mpr hy_ne
  have hG_ne : G ≠ 0 := (map_ne_zero_iff _ hinj).mpr fun h0 ↦ hk_ne <| by
    rw [← eval_one_geomSum k, ← hy1, ← Polynomial.eval_comp, h0, Polynomial.eval_zero]
  have hCk_ne : Ck ≠ 0 := (map_ne_zero_iff (C : K →+* RatFunc K) (RingHom.injective _)).mpr hk_ne
  have hgeom : (1 - Y) * G = 1 - Y ^ k := by
    simpa [Y, G, mul_comp, sub_comp, one_comp, pow_comp, X_comp] using
      congrArg (fun r : K[X] ↦ algebraMap K[X] (RatFunc K) (r.comp y))
        (one_sub_X_mul_geomSum (K := K) k)
  have hnum : (1 - Y) * algebraMap K[X] (RatFunc K) ((weightedSum k).comp y) = Ck - G := by
    simpa [Y, G, Ck, mul_comp, sub_comp, one_comp, X_comp, C_comp, algebraMap_C] using
      congrArg (fun r : K[X] ↦ algebraMap K[X] (RatFunc K) (r.comp y))
        (one_sub_X_mul_weighted_sum (K := K) k)
  rw [show (k : K)⁻¹ • (1 - Y)⁻¹ = Ck⁻¹ * (1 - Y)⁻¹ by
      rw [Algebra.smul_def]; change C (k : K)⁻¹ * _ = _; rw [map_inv₀],
    eq_div_iff (by rw [map_mul, algebraMap_C]; exact mul_ne_zero hCk_ne hG_ne)]
  refine mul_left_cancel₀ h1y ?_
  calc _ = ((1 - Y) * G) * (1 - Y ^ k)⁻¹ * Ck - ((1 - Y) * (1 - Y)⁻¹) * (Ck⁻¹ * Ck) * G := by
        rw [map_mul, algebraMap_C]; ring
    _ = Ck - G := by
        rw [hgeom, mul_inv_cancel₀ (hgeom ▸ mul_ne_zero h1y hG_ne), mul_inv_cancel₀ h1y,
          inv_mul_cancel₀ hCk_ne, one_mul, one_mul, one_mul]
    _ = _ := hnum.symm

private lemma locAtOneHom_pole_split_comp {k : ℕ} (hk : 1 ≤ k) {y : K[X]} (hy1 : y.eval 1 = 1)
    (hy_ne : 1 - y ≠ 0) :
    ∃ s : PowerSeries K, (s : LaurentSeries K) =
        locAtOneHom ((1 - algebraMap K[X] (RatFunc K) y ^ k)⁻¹ -
          (k : K)⁻¹ • (1 - algebraMap K[X] (RatFunc K) y)⁻¹) ∧
      PowerSeries.constantCoeff s = ((k : K) - 1) / (2 * (k : K)) := by
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rat_pole_split_comp hk hy1 hy_ne, locAtOneHom_def]
  have hg1 : (Polynomial.C (k : K) * (geomSum k).comp y).eval 1 = (k : K) * (k : K) := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hy1, eval_one_geomSum]
  obtain ⟨s, hs, hc⟩ := shiftLaurentHom_div_mem_powerSeries (K := K) one_ne_zero
    (p := (weightedSum k).comp y) (g := Polynomial.C (k : K) * (geomSum k).comp y)
    (by rw [inv_one, hg1]; exact mul_ne_zero hk_ne hk_ne)
  refine ⟨s, hs, ?_⟩
  rw [hc, inv_one, hg1, Polynomial.eval_comp, hy1, eval_one_weighted_sum]; field_simp [hk_ne]

/-- **Exact algebraic pole-splitting identity in `RatFunc K`**: for `1 ≤ k`,
`(1 - X ^ k)⁻¹ - k⁻¹ • (1 - X)⁻¹` equals the ratio of `∑_{j < k} (k - 1 - j) X ^ j` by
`k * ∑_{i < k} X ^ i`, whose denominator does not vanish at `X = 1`. -/
theorem inv_one_sub_X_pow_sub_div_one_sub {k : ℕ} (hk : 1 ≤ k) :
    (1 - X ^ k)⁻¹ - (k : K)⁻¹ • (1 - X)⁻¹ =
      algebraMap K[X] (RatFunc K)
          (∑ j ∈ Finset.range k, Polynomial.C (((k - 1 - j : ℕ) : K)) * Polynomial.X ^ j) /
        algebraMap K[X] (RatFunc K)
          (Polynomial.C (k : K) * ∑ i ∈ Finset.range k, Polynomial.X ^ i) := by
  simpa [algebraMap_X, comp_X] using rat_pole_split_comp (K := K) hk (y := Polynomial.X)
    (by simp) (fun h ↦ by simpa using congrArg (fun p : K[X] ↦ p.coeff 0) h)

/-- Under `locAtOneHom`, `(1 - X ^ k)⁻¹ - k⁻¹ • (1 - X)⁻¹` is a formal power series with
constant term `(k - 1) / (2 * k)`. -/
theorem locAtOneHom_inv_one_sub_X_pow_sub_div_one_sub {k : ℕ} (hk : 1 ≤ k) :
    ∃ s : PowerSeries K,
      (s : LaurentSeries K) = locAtOneHom ((1 - X ^ k)⁻¹ - (k : K)⁻¹ • (1 - X)⁻¹) ∧
      PowerSeries.constantCoeff s = ((k : K) - 1) / (2 * (k : K)) := by
  simpa [algebraMap_X] using locAtOneHom_pole_split_comp (K := K) hk (y := Polynomial.X) (by simp)
    (fun h ↦ by simpa using congrArg (fun p : K[X] ↦ p.coeff 0) h)

/-- **Exact cotangent-twist pole cancellation**: for `1 ≤ m` and `1 ≤ l`,
`m⁻¹ • (1 - X ^ l)⁻¹ - (1 - X ^ (m * l))⁻¹` is regular at `q = 1` under `locAtOneHom`,
with constant term `-((m - 1) / (2 * m))`. -/
theorem cotangentTwist_pair_regular {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) :
    ∃ s : PowerSeries K,
      (s : LaurentSeries K) = locAtOneHom ((m : K)⁻¹ • (1 - X ^ l)⁻¹ - (1 - X ^ (m * l))⁻¹) ∧
      PowerSeries.constantCoeff s = -(((m : K) - 1) / (2 * (m : K))) := by
  have hy_ne : (1 - Polynomial.X ^ l : K[X]) ≠ 0 := fun h ↦ by
    simpa [Polynomial.coeff_X_pow, show (0 : ℕ) ≠ l by omega] using
      congrArg (fun q : K[X] ↦ q.coeff 0) h
  obtain ⟨s, hs, hc⟩ := locAtOneHom_pole_split_comp (K := K) hm (y := Polynomial.X ^ l)
    (by simp) hy_ne
  refine ⟨-s, ?_, by rw [map_neg, hc]⟩
  rw [PowerSeries.coe_neg, hs, ← map_neg, neg_sub]
  simp [map_pow, algebraMap_X, ← pow_mul, mul_comm l m]

end PoleSplitting

/-- Negative witness: over `ℚ` at `ζ = 2`, `(1 - X / 2)⁻¹ = 2 / (2 - X)` is regular at `q = 1`
under `locAtOneHom` (constant term `2`), yet does **not** belong to `laurentPolySubmodule ℚ`. -/
theorem inv_one_sub_X_shift_not_mem_laurentPoly :
    (∃ s : PowerSeries ℚ,
      (s : LaurentSeries ℚ) = locAtOneHom (1 - C (2 : ℚ)⁻¹ * X)⁻¹ ∧
      PowerSeries.constantCoeff s = 2) ∧
    (1 - C (2 : ℚ)⁻¹ * X : RatFunc ℚ)⁻¹ ∉ laurentPolySubmodule ℚ := by
  have heq : (1 - C (2 : ℚ)⁻¹ * X : RatFunc ℚ)⁻¹ =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C 2) /
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C 2 - Polynomial.X) := by
    rw [map_sub, algebraMap_C, algebraMap_X]
    have hmul : (1 - C (2 : ℚ)⁻¹ * X : RatFunc ℚ) * C 2 = C 2 - X := by
      rw [sub_mul, one_mul, mul_assoc, mul_comm X, ← mul_assoc, ← map_mul]; norm_num
    rw [eq_div_of_mul_eq (by norm_num : (C 2 : RatFunc ℚ) ≠ 0) hmul, inv_div]
  refine ⟨?_, notMem_laurentPoly_of_mem_reduced (K := ℚ) (heq ▸ div_ne_zero (by simp) fun h ↦ by
      have h0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0)
        ((map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp h); norm_num at h0) ?_⟩
  · rw [heq, locAtOneHom_def]
    obtain ⟨s, hs, hc⟩ := shiftLaurentHom_div_mem_powerSeries (K := ℚ) one_ne_zero
      (p := Polynomial.C 2) (g := Polynomial.C 2 - Polynomial.X) (by norm_num)
    exact ⟨s, hs, by rw [hc]; norm_num⟩
  · rw [mem_reducedSubmodule_iff_exists_div]
    refine ⟨Polynomial.C 2, Polynomial.C 2 - Polynomial.X, by norm_num, ?_, heq⟩
    rw [show Polynomial.C (2 : ℚ) - Polynomial.X = -(Polynomial.X - Polynomial.C 2) by ring,
      Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_C]
    exact Nat.zero_lt_one

/-- Over an algebraically closed field `K`, a rational function whose shifted Laurent expansion
at every nonzero `ζ : K` is a formal power series (i.e. has no poles on `Kˣ`) must be a Laurent
polynomial. -/
theorem mem_laurentPolySubmodule_of_forall_shiftLaurentHom_mem_powerSeries
    [IsAlgClosed K] {f : RatFunc K}
    (hf : ∀ (ζ : K) (hζ : ζ ≠ 0),
      ∃ s : PowerSeries K, (s : LaurentSeries K) = shiftLaurentHom ζ hζ f) :
    f ∈ laurentPolySubmodule K := by
  rw [mem_laurentPolySubmodule_iff_denom_dvd_X_pow]
  obtain ⟨a, q₀, hq₀_m, hq₀_0, hdenom⟩ :=
    exists_X_pow_mul_monic_coeff_zero_ne_zero f.denom (monic_denom f)
  by_cases hdeg : q₀.natDegree = 0
  · refine ⟨a, ?_⟩
    rw [hdenom, Polynomial.eq_one_of_monic_natDegree_zero hq₀_m hdeg, mul_one]
  · exfalso
    have hq₀_deg_ne : q₀.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hq₀_m.ne_zero]; exact_mod_cast hdeg
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q₀ hq₀_deg_ne
    have hr_ne : r ≠ 0 := fun hr0 ↦ hq₀_0 <| by
      subst hr0; rw [Polynomial.coeff_zero_eq_eval_zero]; exact hr.eq_zero
    have hdenom_r : f.denom.eval r = 0 := by
      rw [hdenom, Polynomial.eval_mul, hr.eq_zero, mul_zero]
    set ζ : K := r⁻¹
    have hζ : ζ ≠ 0 := inv_ne_zero hr_ne
    obtain ⟨s, hs⟩ := hf ζ hζ
    have hmul : shiftLaurentHom ζ hζ (algebraMap K[X] (RatFunc K) f.num) =
        (s : LaurentSeries K) * shiftLaurentHom ζ hζ (algebraMap K[X] (RatFunc K) f.denom) := by
      have hd_ne : shiftLaurentHom ζ hζ (algebraMap K[X] (RatFunc K) f.denom) ≠ 0 := by
        rw [map_ne_zero_iff _ (RingHom.injective _)]
        exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr (denom_ne_zero f)
      have hf_eq : shiftLaurentHom ζ hζ (algebraMap K[X] (RatFunc K) f.num) /
          shiftLaurentHom ζ hζ (algebraMap K[X] (RatFunc K) f.denom) = (s : LaurentSeries K) := by
        rw [← map_div₀, num_div_denom f, ← hs]
      rw [← hf_eq, div_mul_cancel₀ _ hd_ne]
    rw [shiftLaurentHom_algebraMap, shiftLaurentHom_algebraMap, ← PowerSeries.coe_mul] at hmul
    have hps := HahnSeries.ofPowerSeries_injective hmul
    have hnum_r : f.num.eval r = 0 := by
      have hc := congrArg PowerSeries.constantCoeff hps
      rw [map_mul, constantCoeff_comp_shift, constantCoeff_comp_shift, inv_inv, hdenom_r,
        mul_zero] at hc
      exact hc
    have hcop : IsCoprime f.num f.denom := isCoprime_num_denom f
    have hunit : IsUnit (Polynomial.X - Polynomial.C r) :=
      hcop.isUnit_of_dvd' (Polynomial.dvd_iff_isRoot.mpr hnum_r)
        (Polynomial.dvd_iff_isRoot.mpr hdenom_r)
    have hnd := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.natDegree_X_sub_C] at hnd
    exact one_ne_zero hnd

end Localization
end PaperLib.RatFunc

/-! ### Section 3: Adams scaling automorphisms on `PowerSeries K` and `LaurentSeries K` -/
namespace PaperLib.PowerSeries
open _root_.PowerSeries
section CommRing
variable {R : Type*} [CommRing R]

private lemma coeff_one_one_add_X_pow_sub_one (m : ℕ) :
    coeff 1 ((1 + X : R⟦X⟧) ^ m - 1) = (m : R) := by
  rw [map_sub, coeff_one]; simp only [one_ne_zero, ↓reduceIte, sub_zero]
  rw [show (1 + X : R⟦X⟧) ^ m = (((1 + Polynomial.X : R[X]) ^ m : R[X]) : R⟦X⟧) by simp,
    Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, Nat.choose_one_right]

/-- Adams power substitution `u ↦ (1 + u)^m - 1` (`q ↦ q^m` for `q = 1 + u`) on `PowerSeries R`. -/
@[expose]
noncomputable def qPowSubst (m : ℕ) : PowerSeries R →+* PowerSeries R :=
  (substAlgHom (.of_constantCoeff_zero'
    (by simp : constantCoeff ((1 + X : R⟦X⟧) ^ m - 1) = 0))).toRingHom

theorem qPowSubst_def (m : ℕ) : (qPowSubst (R := R) m) = (substAlgHom (.of_constantCoeff_zero'
    (by simp : constantCoeff ((1 + X : R⟦X⟧) ^ m - 1) = 0))).toRingHom := rfl

theorem qPowSubst_apply (m : ℕ) (f : PowerSeries R) :
    qPowSubst m f = f.subst ((1 + X : R⟦X⟧) ^ m - 1) := congrFun (coe_substAlgHom _) f

@[simp, grind =] theorem qPowSubst_X (m : ℕ) :
    qPowSubst m (X : R⟦X⟧) = (1 + X : R⟦X⟧) ^ m - 1 :=
  (qPowSubst_apply m X).trans (subst_X (.of_constantCoeff_zero' (by simp)))

@[simp, grind =] theorem qPowSubst_C (m : ℕ) (r : R) : qPowSubst m (C r) = C r :=
  (qPowSubst_apply m (C r)).trans (subst_C r)

@[simp, grind =] theorem qPowSubst_one_add_X (m : ℕ) :
    qPowSubst m (1 + X : R⟦X⟧) = (1 + X : R⟦X⟧) ^ m := by
  rw [map_add, map_one, qPowSubst_X, add_sub_cancel]

@[simp, grind =] theorem constantCoeff_qPowSubst (m : ℕ) (f : PowerSeries R) :
    constantCoeff (qPowSubst m f) = constantCoeff f := by
  rw [qPowSubst_apply]
  exact (constantCoeff_subst_of_constantCoeff_zero
    (by simp : constantCoeff ((1 + X : R⟦X⟧) ^ m - 1) = 0) f).trans
    (Algebra.algebraMap_self_apply _)

@[simp, grind =] theorem qPowSubst_one : qPowSubst (R := R) 1 = RingHom.id (PowerSeries R) :=
  RingHom.ext fun f ↦ by simp [qPowSubst_apply, X_subst]

theorem qPowSubst_comp (m n : ℕ) :
    (qPowSubst (R := R) m).comp (qPowSubst n) = qPowSubst (m * n) :=
  RingHom.ext fun f ↦ by
    simp only [RingHom.comp_apply, qPowSubst_apply]
    rw [subst_comp_subst_apply (.of_constantCoeff_zero' (by simp))
      (.of_constantCoeff_zero' (by simp))]
    congr 1; rw [← qPowSubst_apply, map_sub, map_pow, map_one, qPowSubst_one_add_X, ← pow_mul]
end CommRing

section FieldCharZero
open TauCeti
variable {K : Type*} [Field K] [CharZero K]

/-- The formal coordinate `u ↦ (1 + u)^m - 1` (`1 ≤ m`) in characteristic zero. -/
@[expose]
noncomputable def adamsCoord (m : ℕ) (hm : 1 ≤ m) : FormalCoordinate K where
  toPowerSeries := (1 + X : K⟦X⟧) ^ m - 1
  constantCoeff_toPowerSeries := by simp
  isUnit_coeff_one := by
    rw [coeff_one_one_add_X_pow_sub_one]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))

@[simp, grind =] theorem toPowerSeries_adamsCoord (m : ℕ) (hm : 1 ≤ m) :
    (adamsCoord (K := K) m hm).toPowerSeries = (1 + X : K⟦X⟧) ^ m - 1 := rfl

private lemma binomialSeries_pow_nat (r : ℚ) (n : ℕ) :
    (binomialSeries K r) ^ n = binomialSeries K (n * r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← binomialSeries_add]; push_cast; ring_nf

/-- The binomial formal power series `(1 + u)^{1/m} - 1` (`1 ≤ m`), defined as the compositional
inverse of `(1 + u)^m - 1`. See `qRootSeries_eq_binomialSeries` for its explicit expansion. -/
@[expose]
noncomputable def qRootSeries (m : ℕ) (hm : 1 ≤ m) : PowerSeries K :=
  ((adamsCoord (K := K) m hm)⁻¹).toPowerSeries

theorem qRootSeries_def (m : ℕ) (hm : 1 ≤ m) :
    (qRootSeries (K := K) m hm) = ((adamsCoord (K := K) m hm)⁻¹).toPowerSeries := rfl

/-- Explicit binomial expansion: `qRootSeries m hm = binomialSeries K (m⁻¹ : ℚ) - 1`. -/
theorem qRootSeries_eq_binomialSeries (m : ℕ) (hm : 1 ≤ m) :
    qRootSeries (K := K) m hm = binomialSeries K ((m : ℚ)⁻¹) - 1 := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let b : FormalCoordinate K :=
    { toPowerSeries := binomialSeries K ((m : ℚ)⁻¹) - 1
      constantCoeff_toPowerSeries := by simp
      isUnit_coeff_one := by
        rw [map_sub, coeff_one]
        simp only [one_ne_zero, ↓reduceIte, sub_zero, binomialSeries_coeff, Ring.choose_one_right,
          Rat.smul_def, mul_one, Rat.cast_inv, Rat.cast_natCast]
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))) }
  have hmul : adamsCoord (K := K) m hm * b = 1 := by
    ext1
    rw [FormalCoordinate.toPowerSeries_mul, toPowerSeries_adamsCoord,
      FormalCoordinate.toPowerSeries_one, subst_sub b.hasSubst, subst_pow b.hasSubst,
      subst_add b.hasSubst, show subst b.toPowerSeries (1 : K⟦X⟧) = 1 by simp, subst_X b.hasSubst,
      show (1 : K⟦X⟧) + b.toPowerSeries = binomialSeries K ((m : ℚ)⁻¹) by simp [b],
      binomialSeries_pow_nat, mul_inv_cancel₀ hm_ne]
    simpa using congrArg (· - (1 : K⟦X⟧)) (binomialSeries_nat (A := K) (R := ℚ) 1)
  exact congrArg FormalCoordinate.toPowerSeries (eq_inv_of_mul_eq_one_right hmul).symm

@[simp, grind =] theorem constantCoeff_qRootSeries (m : ℕ) (hm : 1 ≤ m) :
    constantCoeff (qRootSeries (K := K) m hm) = 0 :=
  ((adamsCoord (K := K) m hm)⁻¹).constantCoeff_toPowerSeries

@[simp, grind =] theorem coeff_one_qRootSeries (m : ℕ) (hm : 1 ≤ m) :
    coeff 1 (qRootSeries (K := K) m hm) = (m : K)⁻¹ := by
  rw [qRootSeries_eq_binomialSeries, map_sub, coeff_one]
  simp only [one_ne_zero, ↓reduceIte, sub_zero, binomialSeries_coeff, Ring.choose_one_right,
    Rat.smul_def, mul_one, Rat.cast_inv, Rat.cast_natCast]

@[simp, grind =] theorem one_add_qRootSeries_pow (m : ℕ) (hm : 1 ≤ m) :
    (1 + qRootSeries (K := K) m hm) ^ m = 1 + X := by
  rw [qRootSeries_eq_binomialSeries, add_sub_cancel, binomialSeries_pow_nat,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (m : ℚ) ≠ 0)]
  simpa using binomialSeries_nat (A := K) (R := ℚ) 1

theorem hasSubst_qRootSeries (m : ℕ) (hm : 1 ≤ m) : HasSubst (qRootSeries (K := K) m hm) :=
  .of_constantCoeff_zero' (constantCoeff_qRootSeries m hm)

/-- Fractional-power substitution `u ↦ qRootSeries m hm = (1 + u)^{1/m} - 1` on `PowerSeries K`. -/
@[expose]
noncomputable def qRootSubst (m : ℕ) (hm : 1 ≤ m) : PowerSeries K →+* PowerSeries K :=
  (substAlgHom (hasSubst_qRootSeries (K := K) m hm)).toRingHom

theorem qRootSubst_def (m : ℕ) (hm : 1 ≤ m) :
    (qRootSubst (K := K) m hm) = (substAlgHom (hasSubst_qRootSeries (K := K) m hm)).toRingHom := rfl

theorem qRootSubst_apply (m : ℕ) (hm : 1 ≤ m) (f : PowerSeries K) :
    qRootSubst m hm f = f.subst (qRootSeries m hm) :=
  congrFun (coe_substAlgHom (hasSubst_qRootSeries m hm)) f

@[simp, grind =] theorem qRootSubst_X (m : ℕ) (hm : 1 ≤ m) :
    qRootSubst m hm (X : K⟦X⟧) = qRootSeries m hm :=
  (qRootSubst_apply m hm X).trans (subst_X (hasSubst_qRootSeries m hm))

@[simp, grind =] theorem qRootSubst_C (m : ℕ) (hm : 1 ≤ m) (r : K) :
    qRootSubst m hm (C r) = C r := (qRootSubst_apply m hm (C r)).trans (subst_C r)

@[simp, grind =] theorem qRootSubst_smul (m : ℕ) (hm : 1 ≤ m) (r : K) (f : PowerSeries K) :
    qRootSubst m hm (r • f) = r • qRootSubst m hm f := by
  rw [smul_eq_C_mul, map_mul, qRootSubst_C, ← smul_eq_C_mul]

@[simp, grind =] theorem constantCoeff_qRootSubst (m : ℕ) (hm : 1 ≤ m) (f : PowerSeries K) :
    constantCoeff (qRootSubst m hm f) = constantCoeff f :=
  (congrArg constantCoeff (qRootSubst_apply m hm f)).trans <|
    (constantCoeff_subst_of_constantCoeff_zero (constantCoeff_qRootSeries m hm) f).trans
      (Algebra.algebraMap_self_apply _)

theorem qPowSubst_comp_qRootSubst (m : ℕ) (hm : 1 ≤ m) :
    (qPowSubst (R := K) m).comp (qRootSubst m hm) = RingHom.id (PowerSeries K) :=
  RingHom.ext fun f ↦ by
    simp only [RingHom.comp_apply, RingHom.id_apply, qPowSubst_apply, qRootSubst_apply]
    have h := FormalCoordinate.subst_subst ((adamsCoord (K := K) m hm)⁻¹) (adamsCoord m hm) f
    rwa [inv_mul_cancel, FormalCoordinate.toPowerSeries_one, X_subst] at h

theorem qRootSubst_comp_qPowSubst (m : ℕ) (hm : 1 ≤ m) :
    (qRootSubst (K := K) m hm).comp (qPowSubst m) = RingHom.id (PowerSeries K) :=
  RingHom.ext fun f ↦ by
    simp only [RingHom.comp_apply, RingHom.id_apply, qPowSubst_apply, qRootSubst_apply]
    have h := FormalCoordinate.subst_subst (adamsCoord (K := K) m hm) ((adamsCoord m hm)⁻¹) f
    rwa [mul_inv_cancel, FormalCoordinate.toPowerSeries_one, X_subst] at h

/-- **Adams substitution automorphism on `PowerSeries K`**: `q ↦ q^m` with inverse `q ↦ q^{1/m}`
for `1 ≤ m` in characteristic zero. -/
@[expose]
noncomputable def adamsSubstEquiv (m : ℕ) (hm : 1 ≤ m) : PowerSeries K ≃+* PowerSeries K where
  toFun := qPowSubst m
  invFun := qRootSubst m hm
  left_inv f := DFunLike.congr_fun (qRootSubst_comp_qPowSubst m hm) f
  right_inv f := DFunLike.congr_fun (qPowSubst_comp_qRootSubst m hm) f
  map_mul' := (qPowSubst m).map_mul
  map_add' := (qPowSubst m).map_add

@[simp, grind =] theorem adamsSubstEquiv_apply (m : ℕ) (hm : 1 ≤ m) (f : PowerSeries K) :
    adamsSubstEquiv m hm f = qPowSubst m f := rfl

@[simp, grind =] theorem adamsSubstEquiv_symm_apply (m : ℕ) (hm : 1 ≤ m) (f : PowerSeries K) :
    (adamsSubstEquiv m hm).symm f = qRootSubst m hm f := rfl

theorem adamsCoord_mul (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    adamsCoord (K := K) m hm * adamsCoord n hn = adamsCoord (m * n) (Nat.mul_pos hm hn) := by
  ext1
  rw [FormalCoordinate.toPowerSeries_mul, toPowerSeries_adamsCoord, toPowerSeries_adamsCoord,
    toPowerSeries_adamsCoord, ← qPowSubst_apply, map_sub, map_pow, map_one, qPowSubst_one_add_X,
    ← pow_mul, mul_comm n m]

theorem adamsCoord_one : adamsCoord (K := K) 1 le_rfl = 1 := by ext1; simp
end FieldCharZero
end PaperLib.PowerSeries

namespace PaperLib.LaurentSeries
open _root_.LaurentSeries
section AdamsEquiv
open _root_.PowerSeries PaperLib.PowerSeries TauCeti.LaurentSeries HahnSeries
variable {K : Type*} [Field K] [CharZero K]

/-- **Adams scaling automorphism on `LaurentSeries K`**: `q ↦ q^m` (where `q = 1 + u`,
`u = single 1 1`) with inverse `q ↦ q^{1/m}` for `1 ≤ m` in characteristic zero. -/
@[expose]
noncomputable def adamsEquiv (m : ℕ) (hm : 1 ≤ m) : LaurentSeries K ≃+* LaurentSeries K :=
  (substAlgEquiv (adamsCoord m hm)).toRingEquiv

theorem adamsEquiv_def (m : ℕ) (hm : 1 ≤ m) :
    (adamsEquiv (K := K) m hm) = (substAlgEquiv (adamsCoord m hm)).toRingEquiv := rfl

@[simp, grind =] theorem adamsEquiv_coe (m : ℕ) (hm : 1 ≤ m) (g : PowerSeries K) :
    adamsEquiv m hm (g : LaurentSeries K) = (adamsSubstEquiv m hm g : LaurentSeries K) := by
  change substAlgEquiv (adamsCoord m hm) (g : LaurentSeries K) = _
  rw [substAlgEquiv_coe, TauCeti.FormalCoordinate.substAlgEquiv_apply, adamsSubstEquiv_apply,
    qPowSubst_apply, toPowerSeries_adamsCoord]

@[simp, grind =] theorem adamsEquiv_symm_coe (m : ℕ) (hm : 1 ≤ m) (g : PowerSeries K) :
    (adamsEquiv m hm).symm (g : LaurentSeries K) =
      ((adamsSubstEquiv m hm).symm g : LaurentSeries K) := by
  change (substAlgEquiv (adamsCoord m hm)).symm (g : LaurentSeries K) = _
  rw [substAlgEquiv_symm, substAlgEquiv_coe, TauCeti.FormalCoordinate.substAlgEquiv_apply,
    adamsSubstEquiv_symm_apply, qRootSubst_apply, qRootSeries_def]

theorem adamsEquiv_C (m : ℕ) (hm : 1 ≤ m) (r : K) :
    adamsEquiv m hm (HahnSeries.C r) = HahnSeries.C r := by
  rw [← _root_.PowerSeries.coe_C, adamsEquiv_coe, adamsSubstEquiv_apply, qPowSubst_C,
    _root_.PowerSeries.coe_C]

theorem adamsEquiv_symm_C (m : ℕ) (hm : 1 ≤ m) (r : K) :
    (adamsEquiv m hm).symm (HahnSeries.C r) = HahnSeries.C r := by
  rw [← _root_.PowerSeries.coe_C, adamsEquiv_symm_coe, adamsSubstEquiv_symm_apply, qRootSubst_C,
    _root_.PowerSeries.coe_C]

@[simp, grind =] theorem adamsEquiv_smul (m : ℕ) (hm : 1 ≤ m) (r : K) (f : LaurentSeries K) :
    adamsEquiv m hm (r • f) = r • adamsEquiv m hm f := by
  rw [← C_mul_eq_smul, map_mul, adamsEquiv_C, C_mul_eq_smul]

@[simp, grind =] theorem adamsEquiv_symm_smul (m : ℕ) (hm : 1 ≤ m) (r : K) (f : LaurentSeries K) :
    (adamsEquiv m hm).symm (r • f) = r • (adamsEquiv m hm).symm f := by
  rw [← C_mul_eq_smul, map_mul, adamsEquiv_symm_C, C_mul_eq_smul]

@[simp, grind =] theorem adamsEquiv_one_add_X (m : ℕ) (hm : 1 ≤ m) :
    adamsEquiv m hm (1 + single (1 : ℤ) (1 : K)) = (1 + single (1 : ℤ) (1 : K)) ^ m := by
  rw [show (1 + single (1 : ℤ) (1 : K) : K⸨X⸩) = ((1 + _root_.PowerSeries.X : K⟦X⟧) : K⸨X⸩) by
      simp,
    adamsEquiv_coe, adamsSubstEquiv_apply, qPowSubst_one_add_X, _root_.PowerSeries.coe_pow]

theorem adamsEquiv_symm_one_add_X_pow (m : ℕ) (hm : 1 ≤ m) :
    ((adamsEquiv m hm).symm (1 + single (1 : ℤ) (1 : K))) ^ m = 1 + single (1 : ℤ) (1 : K) := by
  rw [← map_pow, ← adamsEquiv_one_add_X m hm, RingEquiv.symm_apply_apply]

@[simp, grind =] theorem adamsEquiv_one :
    adamsEquiv (K := K) 1 le_rfl = RingEquiv.refl (LaurentSeries K) :=
  RingEquiv.ext fun f ↦ by
    change substAlgEquiv (adamsCoord 1 le_rfl) f = f; rw [adamsCoord_one, substAlgEquiv_one]; rfl

theorem adamsEquiv_comp (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    adamsEquiv (K := K) (m * n) (Nat.mul_pos hm hn) = (adamsEquiv m hm).trans (adamsEquiv n hn) :=
  RingEquiv.ext fun f ↦ by
    change substAlgEquiv (adamsCoord (m * n) (Nat.mul_pos hm hn)) f =
      substAlgEquiv (adamsCoord n hn) (substAlgEquiv (adamsCoord m hm) f)
    rw [← adamsCoord_mul m n hm hn, substAlgEquiv_mul]; rfl

/-- Principal-part identity 1: `(1 - (1 + u)^m)⁻¹ - m⁻¹ • (1 - (1 + u))⁻¹` is a formal power
series with constant term `(m - 1) / (2 * m)`. -/
theorem inv_one_sub_one_add_X_pow_sub_mem_powerSeries {m : ℕ} (hm : 1 ≤ m) :
    ∃ s : PowerSeries K, (s : LaurentSeries K) =
        (1 - (1 + single (1 : ℤ) (1 : K)) ^ m)⁻¹ - (m : K)⁻¹ • (1 - (1 + single 1 1))⁻¹ ∧
      constantCoeff s = ((m : K) - 1) / (2 * (m : K)) := by
  obtain ⟨s, hs, hc⟩ := RatFunc.locAtOneHom_inv_one_sub_X_pow_sub_div_one_sub (K := K) hm
  exact ⟨s, by simpa only [map_sub, map_inv₀, map_one, map_pow, RatFunc.locAtOneHom_smul,
    RatFunc.locAtOneHom_X] using hs, hc⟩

/-- Principal-part identity 2: `(1 - q^{1/m})⁻¹ - m • (1 - q)⁻¹` (`q = 1 + u`,
`q^{1/m} = (adamsEquiv m hm).symm (1 + u)`) is a power series with constant term
`-((m - 1) / 2)`. -/
theorem inv_one_sub_adamsEquiv_symm_sub_mem_powerSeries {m : ℕ} (hm : 1 ≤ m) :
    ∃ s : PowerSeries K, (s : LaurentSeries K) =
        (1 - (adamsEquiv m hm).symm (1 + single (1 : ℤ) (1 : K)))⁻¹ -
          (m : K) • (1 - (1 + single (1 : ℤ) (1 : K)))⁻¹ ∧
      constantCoeff s = -(((m : K) - 1) / 2) := by
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨t, ht, htc⟩ := inv_one_sub_one_add_X_pow_sub_mem_powerSeries (K := K) hm
  refine ⟨(adamsSubstEquiv m hm).symm ((-(m : K)) • t), ?_, ?_⟩
  · rw [← adamsEquiv_symm_coe, _root_.PowerSeries.coe_smul, ht, smul_sub, neg_smul, neg_smul,
      smul_smul, mul_inv_cancel₀ hm_ne, one_smul, sub_neg_eq_add, neg_add_eq_sub, map_sub,
      adamsEquiv_symm_smul, map_inv₀, map_sub, RingEquiv.map_one, map_inv₀, map_sub,
      RingEquiv.map_one, map_pow, adamsEquiv_symm_one_add_X_pow m hm]
  · simp only [adamsSubstEquiv_symm_apply, constantCoeff_qRootSubst]
    rw [_root_.PowerSeries.smul_eq_C_mul, map_mul, constantCoeff_C, htc]; field_simp [hm_ne]

/-- Exact Adams-root simplification at an `m`-th root of unity: when `ζ ^ m = 1`,
`(adamsEquiv m hm).symm (shiftLaurentHom ζ hζ ((1 - X ^ (m * l))⁻¹)) = (1 - (1 + u)^l)⁻¹`. -/
theorem adamsEquiv_symm_shiftLaurentHom_inv_one_sub_X_pow_mul {m l : ℕ} (hm : 1 ≤ m)
    {ζ : K} (hζ : ζ ≠ 0) (hζm : ζ ^ m = 1) :
    (adamsEquiv m hm).symm
        (RatFunc.shiftLaurentHom ζ hζ ((1 - _root_.RatFunc.X ^ (m * l))⁻¹)) =
      (1 - (1 + single (1 : ℤ) (1 : K)) ^ l)⁻¹ := by
  rw [map_inv₀, map_sub, map_one, map_pow, RatFunc.shiftLaurentHom_X, _root_.smul_pow,
    pow_mul, show (ζ⁻¹ : K) ^ m = 1 by rw [inv_pow, hζm, inv_one], one_pow, one_smul,
    map_inv₀, map_sub, map_one, map_pow, pow_mul, adamsEquiv_symm_one_add_X_pow m hm]

/-- Principal-part identity 3: for `k = m * l` (`1 ≤ l`) and `IsPrimitiveRoot ζ m`,
`(adamsEquiv m hm).symm (shiftLaurentHom ζ hζ ((1 - X ^ (m * l))⁻¹)) - l⁻¹ • (1 - (1 + u))⁻¹`
is a power series with constant term `(l - 1) / (2 * l)`. -/
theorem adamsEquiv_symm_shiftLaurentHom_inv_one_sub_X_pow_mul_sub_mem_powerSeries
    {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    ∃ s : PowerSeries K, (s : LaurentSeries K) =
        (adamsEquiv m hm).symm
            (RatFunc.shiftLaurentHom ζ (hζ.ne_zero (by omega))
              ((1 - _root_.RatFunc.X ^ (m * l))⁻¹)) -
          (l : K)⁻¹ • (1 - (1 + single (1 : ℤ) (1 : K)))⁻¹ ∧
      constantCoeff s = ((l : K) - 1) / (2 * (l : K)) := by
  rw [adamsEquiv_symm_shiftLaurentHom_inv_one_sub_X_pow_mul hm (hζ.ne_zero (by omega))
    hζ.pow_eq_one]
  exact inv_one_sub_one_add_X_pow_sub_mem_powerSeries hl

/-- Principal-part identity 4: for `m ∤ k` and `IsPrimitiveRoot ζ m`,
`(adamsEquiv m hm).symm (shiftLaurentHom ζ hζ ((1 - X ^ k)⁻¹))` is a power-series unit in
`(PowerSeries K)ˣ` with constant term `(1 - ζ⁻¹ ^ k)⁻¹`. -/
theorem adamsEquiv_symm_shiftLaurentHom_inv_one_sub_X_pow_isUnit {m k : ℕ} (hm : 1 ≤ m)
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) (hndvd : ¬ m ∣ k) :
    ∃ s : (PowerSeries K)ˣ,
      ((s : PowerSeries K) : LaurentSeries K) =
        (adamsEquiv m hm).symm
          (RatFunc.shiftLaurentHom ζ (hζ.ne_zero (by omega))
            ((1 - _root_.RatFunc.X ^ k)⁻¹)) ∧
      constantCoeff (s : PowerSeries K) = (1 - ζ⁻¹ ^ k)⁻¹ := by
  obtain ⟨u, hu, huc⟩ := RatFunc.shiftLaurentHom_inv_one_sub_X_pow_isUnit
    (hζ.ne_zero (by omega)) ((hζ.pow_eq_one_iff_dvd k).not.mpr hndvd)
  refine ⟨Units.map (adamsSubstEquiv m hm).symm.toMonoidHom u, ?_, ?_⟩
  · change ((adamsSubstEquiv m hm).symm (u : K⟦X⟧) : K⸨X⸩) = _; rw [← adamsEquiv_symm_coe m hm, hu]
  · change constantCoeff ((adamsSubstEquiv m hm).symm (u : K⟦X⟧)) = _
    rw [adamsSubstEquiv_symm_apply, constantCoeff_qRootSubst, huc]

end AdamsEquiv
end PaperLib.LaurentSeries
