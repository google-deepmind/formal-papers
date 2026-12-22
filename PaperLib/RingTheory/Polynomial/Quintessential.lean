/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import PaperLib.RingTheory.Polynomial.ReducedFraction
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

import Mathlib.RingTheory.PrincipalIdealDomain
import PaperLib.RingTheory.DedekindDomain.AbsoluteIrred

/-!
# Quintessential Factorizations in Integer-Valued Polynomials

Given a principal ideal domain `D` with fraction field `K` and a prime element `p : D`, this
module develops the adic-valuation bridge between `IsDedekindDomain.HeightOneSpectrum` and prime
powers in `D`, and proves the quintessential factorization theorem for integer-valued polynomials
of the form `F = (∏ i : Fin q, f i) / p ^ e`, together with concrete `(ℤ, ℚ)` sharpness
examples. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_irreducible_eq_ofIrreducible`: every height-one
  prime of a principal ideal domain arises from an irreducible element via `ofIrreducible`.
* `IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_le_exp_iff`,
  `IsDedekindDomain.HeightOneSpectrum.exp_le_intValuation_ofIrreducible_iff`,
  `IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_eq_exp_iff`,
  `IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_eq_one_iff`,
  `IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_self`,
  `IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_pow`: exact dictionary between
  `(ofIrreducible hp).intValuation` and `p ^ n ∣ r` over a Dedekind decomposition domain.
* `Polynomial.quintessential_mem_intValued`,
  `Polynomial.quintessential_isImagePrimitive`,
  `Polynomial.quintessential_factorization_prod`,
  `Polynomial.quintessential_factorization_mul`,
  `Polynomial.quintessential_factorization_multiset`: quintessential factorization theorem in
  `intValued D K`.
* `Polynomial.fixedDivisorPoly_X_mul_X_sub_one`,
  `Polynomial.quintessential_ringChoose_X_two_witness`, and
  `Polynomial.not_quintessential_half_X_sq_add_three_mul_X`: positive and negative sharpness
  examples on `(ℤ, ℚ)`.

## References

* Paul-Jean Cahen and Jean-Luc Chabert, *Integer-Valued Polynomials*, Mathematical Surveys and
  Monographs, vol. 48, American Mathematical Society, Providence, RI, 1997,
  `doi:10.1090/surv/048`.
* Sophie Frisch, *A construction of integer-valued polynomials with prescribed sets of lengths of
  factorizations*, Monatsh. Math. (2013), `doi:10.1007/s00605-013-0508-z`.
* Sophie Frisch, Sarah Nakato, and Roswitha Rissner, *Sets of lengths of factorizations of
  integer-valued polynomials on Dedekind domains with finite residue fields*, J. Algebra (2019),
  `doi:10.1016/j.jalgebra.2019.02.040`.
* Sarah Nakato, *Non-absolutely irreducible elements in the ring of integer-valued polynomials*,
  Comm. Algebra (2020), `doi:10.1080/00927872.2019.1705474`.
* Sarah Nakato, Roswitha Rissner, *Irreducible integer-valued polynomials with prescribed
  minimal power that factors non-uniquely*, arXiv:2405.16131 (2025) (source licensed under CC BY
  4.0).

## Tags

integer-valued polynomials, quintessential polynomials, adic valuation, factorization
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

section DedekindIrreducibleValuation

/-- Every height-one prime of a principal ideal domain `D` arises from an irreducible element
`p : D` via `ofIrreducible`. -/
theorem exists_irreducible_eq_ofIrreducible {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] (P : HeightOneSpectrum D) :
    ∃ (p : D) (hp : Irreducible p), P = ofIrreducible hp := by
  obtain ⟨p, hp_span⟩ := Submodule.IsPrincipal.principal P.asIdeal
  have hp_span' : P.asIdeal = Ideal.span {p} := hp_span
  have hp0 : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (by rw [← hp_span']; exact P.ne_bot)
  have hp : Prime p := (Ideal.span_singleton_prime hp0).mp (by rw [← hp_span']; exact P.isPrime)
  exact ⟨p, hp.irreducible,
    HeightOneSpectrum.ext (hp_span'.trans (ofIrreducible_asIdeal _).symm)⟩

section

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [DecompositionMonoid D]

/-- Over a Dedekind decomposition domain, `(ofIrreducible hp).intValuation r ≤ WithZero.exp (-n)`
iff `p ^ n ∣ r`. -/
theorem intValuation_ofIrreducible_le_exp_iff {p : D} (hp : Irreducible p) (r : D) (n : ℕ) :
    (ofIrreducible hp).intValuation r ≤ WithZero.exp (-(n : ℤ)) ↔ p ^ n ∣ r := by
  rw [intValuation_le_pow_iff_dvd, ofIrreducible_asIdeal, Ideal.span_singleton_pow,
    Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]

/-- Over a Dedekind decomposition domain, `WithZero.exp (-n) ≤ (ofIrreducible hp).intValuation r`
iff `¬ p ^ (n + 1) ∣ r`. -/
theorem exp_le_intValuation_ofIrreducible_iff {p : D} (hp : Irreducible p) (r : D) (n : ℕ) :
    WithZero.exp (-(n : ℤ)) ≤ (ofIrreducible hp).intValuation r ↔ ¬ p ^ (n + 1) ∣ r := by
  rw [← not_iff_not, not_not, not_le, ← intValuation_ofIrreducible_le_exp_iff hp r (n + 1)]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Valuation.map_zero, zero_le, iff_true]
    exact WithZero.zero_lt_coe _
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (ofIrreducible hp).intValuation r = WithZero.exp (-(k : ℤ)) := by
      rw [intValuation_if_neg _ hr0]
      exact ⟨_, rfl⟩
    rw [hk, WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

/-- Over a Dedekind decomposition domain,
`(ofIrreducible hp).intValuation r = WithZero.exp (-n)` iff `p ^ n ∣ r` and
`¬ p ^ (n + 1) ∣ r`. -/
theorem intValuation_ofIrreducible_eq_exp_iff {p : D} (hp : Irreducible p) (r : D) (n : ℕ) :
    (ofIrreducible hp).intValuation r = WithZero.exp (-(n : ℤ)) ↔
      p ^ n ∣ r ∧ ¬ p ^ (n + 1) ∣ r := by
  rw [le_antisymm_iff, intValuation_ofIrreducible_le_exp_iff,
    exp_le_intValuation_ofIrreducible_iff]

/-- Over a Dedekind decomposition domain, `(ofIrreducible hp).intValuation r = 1` iff
`¬ p ∣ r`. -/
theorem intValuation_ofIrreducible_eq_one_iff {p : D} (hp : Irreducible p) (r : D) :
    (ofIrreducible hp).intValuation r = 1 ↔ ¬ p ∣ r := by
  simpa using intValuation_ofIrreducible_eq_exp_iff hp r 0

/-- Over a Dedekind decomposition domain,
`(ofIrreducible hp).intValuation p = WithZero.exp (-1)`. -/
theorem intValuation_ofIrreducible_self {p : D} (hp : Irreducible p) :
    (ofIrreducible hp).intValuation p = WithZero.exp (-1) := by
  rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, intValuation_ofIrreducible_eq_exp_iff hp p 1,
    pow_one]
  refine ⟨dvd_rfl, fun ⟨k, hk⟩ ↦ hp.not_isUnit (isUnit_of_dvd_one ⟨k, ?_⟩)⟩
  rw [sq, mul_assoc] at hk
  exact mul_left_cancel₀ hp.ne_zero (by simpa only [mul_one] using hk)

/-- Over a Dedekind decomposition domain, `(ofIrreducible hp).intValuation (p ^ n) =
WithZero.exp (-n)`. -/
theorem intValuation_ofIrreducible_pow {p : D} (hp : Irreducible p) (n : ℕ) :
    (ofIrreducible hp).intValuation (p ^ n) = WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, intValuation_ofIrreducible_self hp, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul,
    mul_one]

end

end DedekindIrreducibleValuation

end IsDedekindDomain.HeightOneSpectrum

namespace Polynomial

open Factorization

section QuintessentialHelpers

private lemma associated_fin_prod_pow_local {M ι : Type*} [CommMonoid M] {r : ℕ}
    (s : Finset ι) (g : ι → M) (h : Fin r → M) (e : Fin r → ι → ℕ)
    (he : ∀ t : Fin r, Associated (h t) (∏ i ∈ s, g i ^ e t i)) :
    Associated (∏ t : Fin r, h t) (∏ i ∈ s, g i ^ (∑ t : Fin r, e t i)) := by
  have h1 : Associated (∏ t : Fin r, h t) (∏ t : Fin r, ∏ i ∈ s, g i ^ e t i) :=
    Associated.prod Finset.univ h _ fun t _ ↦ he t
  refine h1.trans (Associated.of_eq ?_)
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_pow_eq_pow_sum Finset.univ (e · i) (g i)

private lemma associated_fin_prod_prime_pow_local {M : Type*} [CommMonoid M] {r : ℕ}
    (p : M) (d : Fin r → M) (c : Fin r → ℕ) (hc : ∀ t : Fin r, Associated (d t) (p ^ c t)) :
    Associated (∏ t : Fin r, d t) (p ^ (∑ t : Fin r, c t)) :=
  (Associated.prod Finset.univ d _ fun t _ ↦ hc t).trans
    (Associated.of_eq (Finset.prod_pow_eq_pow_sum Finset.univ c p))

private lemma eq_of_associated_prime_pow_local {R : Type*}
    [CommMonoidWithZero R] [IsCancelMulZero R]
    {p : R} (hp : Prime p) {a b : ℕ} (h : Associated (p ^ a) (p ^ b)) : a = b :=
  eq_of_associated_prod_pow (s := ({()} : Finset Unit)) (g := fun _ ↦ p)
    (α := fun _ ↦ a) (β := fun _ ↦ b) (fun _ _ ↦ hp)
    (fun x _ y _ hxy ↦ absurd (Subsingleton.elim x y) hxy)
    (by simpa using h) () (Finset.mem_singleton_self ())

private lemma quintessential_pairwise_not_associated {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {p : D} (hp : Prime p) {q e : ℕ} (hq : 2 ≤ q) (he : 1 ≤ e)
    {f : Fin q → D[X]}
    (hw : ∀ j : Fin q, j.val < q - 1 →
      ∃ w : D, (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
          ((f j).eval w) = WithZero.exp (-(e : ℤ)) ∧
        ∀ i : Fin q, i ≠ j →
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
            ((f i).eval w) = 1) :
    Pairwise fun i₁ i₂ : Fin q ↦ ¬ Associated (f i₁) (f i₂) := by
  intro i₁ i₂ hne hassoc
  have hsep : ∀ (j i : Fin q), j.val < q - 1 → i ≠ j → ¬ Associated (f j) (f i) := by
    intro j i hj hij hji
    obtain ⟨w, hwj, hwi⟩ := hw j hj
    have hpdvd : p ∣ (f j).eval w := (dvd_pow_self p (by omega : e ≠ 0)).trans
      ((IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_eq_exp_iff
        hp.irreducible _ _).mp hwj).1
    have hndvd : ¬ p ∣ (f i).eval w :=
      (IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_eq_one_iff
        hp.irreducible _).mp (hwi i hij)
    have hm : Associated ((f j).eval w) ((f i).eval w) := by
      simpa using hji.map (evalRingHom w).toMonoidHom
    exact hndvd (hpdvd.trans hm.dvd)
  by_cases h1 : i₁.val < q - 1
  · exact hsep i₁ i₂ h1 hne.symm hassoc
  · have h2 : i₂.val < q - 1 := by
      have hi1 : i₁.val = q - 1 := by omega
      by_contra h2'
      have hi2 : i₂.val = q - 1 := by omega
      exact hne (Fin.ext (hi1.trans hi2.symm))
    exact hsep i₂ i₁ h2 hne hassoc.symm

private lemma prod_fin_pred_mul_last {R : Type*} [CommMonoid R] {q : ℕ} (hq : 1 ≤ q)
    (g : Fin q → R) :
    (∏ i : Fin (q - 1), g ⟨i.val, by omega⟩) * g ⟨q - 1, by omega⟩ = ∏ i : Fin q, g i := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [show (∏ i : Fin (q' + 1 - 1), g ⟨i.val, by omega⟩) = ∏ i : Fin q', g i.castSucc from rfl,
    show (⟨q' + 1 - 1, by omega⟩ : Fin (q' + 1)) = Fin.last q' from rfl]
  exact (Fin.prod_univ_castSucc g).symm

private lemma quintessential_exponent_le_mul_of_witness {D K : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {p : D} (hp : Prime p) {q e : ℕ} {f : Fin q → D[X]}
    (hw : ∀ j : Fin q, j.val < q - 1 →
      ∃ w : D, (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
          ((f j).eval w) = WithZero.exp (-(e : ℤ)) ∧
        ∀ i : Fin q, i ≠ j →
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
            ((f i).eval w) = 1)
    {g : D[X]} {d : D} {G : intValued D K} (hred : IsReducedFraction g d (G : K[X]))
    {α : Fin q → ℕ} (hg : Associated g (∏ i : Fin q, f i ^ α i))
    {c : ℕ} (hd : Associated d (p ^ c)) {j : Fin q} (hj : j.val < q - 1) :
    c ≤ e * α j := by
  obtain ⟨w, hwj, hwi⟩ := hw j hj
  have hdt_dvd : d ∣ g.eval w :=
    (C_inv_mul_map_mem_intValued_iff_forall_dvd hred.ne_zero).mp (hred.eq ▸ G.property) w
  have hpct_dvd : p ^ c ∣ ∏ i : Fin q, ((f i).eval w) ^ α i := by
    have hm := hg.map (evalRingHom w).toMonoidHom
    simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, coe_evalRingHom, eval_prod,
      eval_pow] at hm
    exact (hd.symm.dvd.trans hdt_dvd).trans hm.dvd
  let P := IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible
  have hval_le : P.intValuation (∏ i : Fin q, ((f i).eval w) ^ α i) ≤
      P.intValuation (p ^ c) := by
    obtain ⟨z, hz⟩ := hpct_dvd
    rw [hz, map_mul]
    exact mul_le_of_le_one_right' (P.intValuation_le_one z)
  have hval_prod : P.intValuation (∏ i : Fin q, ((f i).eval w) ^ α i) =
      WithZero.exp (-((e * α j : ℕ) : ℤ)) := by
    rw [map_prod, Finset.prod_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij ↦ by
        rw [map_pow, hwi i hij, one_pow],
      map_pow, hwj, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  rw [hval_prod, IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_pow
    hp.irreducible, WithZero.exp_le_exp] at hval_le
  omega

end QuintessentialHelpers

section QuintessentialTheorem

/-- Membership of the quintessential polynomial `(∏ i : Fin q, f i) / p ^ e` in `intValued D K`
from `fixedDivisorPoly D (∏ i : Fin q, f i) = Ideal.span {p ^ e}`. -/
theorem quintessential_mem_intValued {D K : Type*} [CommRing D] [IsDomain D] [Field K] [Algebra D K]
    [IsFractionRing D K] {p : D} (hp0 : p ≠ 0) {q e : ℕ} {f : Fin q → D[X]}
    (hfd : fixedDivisorPoly D (∏ i : Fin q, f i) = Ideal.span {p ^ e}) :
    C (algebraMap D K (p ^ e))⁻¹ * (∏ i : Fin q, f i).map (algebraMap D K) ∈ intValued D K :=
  (C_inv_mul_map_mem_intValued_iff (pow_ne_zero e hp0)).mpr hfd.le

/-- Image-primitivity of the quintessential polynomial `(∏ i : Fin q, f i) / p ^ e` in
`intValued D K`. -/
theorem quintessential_isImagePrimitive {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {p : D} (hp0 : p ≠ 0) {q e : ℕ} {f : Fin q → D[X]}
    (hfd : fixedDivisorPoly D (∏ i : Fin q, f i) = Ideal.span {p ^ e})
    (hmem : C (algebraMap D K (p ^ e))⁻¹ * (∏ i : Fin q, f i).map (algebraMap D K) ∈
        intValued D K :=
      quintessential_mem_intValued hp0 hfd) :
    IsImagePrimitive (⟨C (algebraMap D K (p ^ e))⁻¹ *
      (∏ i : Fin q, f i).map (algebraMap D K), hmem⟩ : intValued D K) :=
  isImagePrimitive_of_fixedDivisorPoly_eq_span_singleton (pow_ne_zero e hp0) hfd hmem

/-- **Quintessential factorizations**: over a principal ideal domain `D` with fraction field `K`,
given a prime element `p : D`, `q ≥ 2`, `e ≥ 1`, and monic, irreducible polynomials
`f : Fin q → D[X]` whose product has fixed divisor `(p ^ e)` such that each `f j` (`j < q - 1`)
is quintessential for `p` at some `w_j : D`, every factorization of `F ^ n`
(`F = (∏ i, f i) / p ^ e`) into `r` elements `G : Fin r → intValued D K` satisfies
`G t ~ ((∏_{i < q - 1} f i) ^ (a t) * f_{q-1} ^ (b t)) / p ^ (e * a t)` in `intValued D K` for
exponents `a t, b t : ℕ` with `∑ t, a t = n` and `∑ t, b t = n`. -/
theorem quintessential_factorization_prod {D K : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {p : D} (hp : Prime p) {q e : ℕ} (hq : 2 ≤ q) (he : 1 ≤ e) {f : Fin q → D[X]}
    (hf_monic : ∀ i, (f i).Monic) (hf_irr : ∀ i, Irreducible (f i))
    (hfd : fixedDivisorPoly D (∏ i : Fin q, f i) = Ideal.span {p ^ e})
    (hw : ∀ j : Fin q, j.val < q - 1 →
      ∃ w : D, (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
          ((f j).eval w) = WithZero.exp (-(e : ℤ)) ∧
        ∀ i : Fin q, i ≠ j →
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
            ((f i).eval w) = 1)
    (n r : ℕ) (G : Fin r → intValued D K)
    (hprod : Associated (∏ t : Fin r, G t)
      ((⟨C (algebraMap D K (p ^ e))⁻¹ * (∏ i : Fin q, f i).map (algebraMap D K),
        quintessential_mem_intValued hp.ne_zero hfd⟩ : intValued D K) ^ n)) :
    ∃ a b : Fin r → ℕ,
      (∑ t : Fin r, a t = n) ∧
      (∑ t : Fin r, b t = n) ∧
      ∀ t : Fin r, ∃ hmem : C (algebraMap D K (p ^ (e * a t)))⁻¹ *
          (((∏ i : Fin (q - 1), f ⟨i.val, by omega⟩) ^ a t *
            f ⟨q - 1, by omega⟩ ^ b t).map (algebraMap D K)) ∈ intValued D K,
        Associated (G t) ⟨C (algebraMap D K (p ^ (e * a t)))⁻¹ *
          (((∏ i : Fin (q - 1), f ⟨i.val, by omega⟩) ^ a t *
            f ⟨q - 1, by omega⟩ ^ b t).map (algebraMap D K)), hmem⟩ := by
  -- Step 1: express `F ^ n` and each factor `G t` in reduced fraction form and match products.
  let F : intValued D K := ⟨C (algebraMap D K (p ^ e))⁻¹ *
    (∏ i : Fin q, f i).map (algebraMap D K), quintessential_mem_intValued hp.ne_zero hfd⟩
  let fprod : D[X] := ∏ i : Fin q, f i
  have hfprod_monic : fprod.Monic := monic_prod_of_monic Finset.univ f fun i _ ↦ hf_monic i
  have hf_prime : ∀ i : Fin q, Prime (f i) := fun i ↦
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (hf_irr i)
  have hf_pair := quintessential_pairwise_not_associated hp hq he hw
  have hF_img : IsImagePrimitive F := quintessential_isImagePrimitive hp.ne_zero hfd
  have hFn_img : IsImagePrimitive (F ^ n) := isImagePrimitive_pow hF_img n
  have hF_red : IsReducedFraction fprod (p ^ e) (F : K[X]) :=
    IsReducedFraction.of_isPrimitive hfprod_monic.isPrimitive (pow_ne_zero e hp.ne_zero)
  have hFn_red :
      IsReducedFraction (fprod ^ n) (p ^ (e * n)) ((F ^ n : intValued D K) : K[X]) := by
    rw [pow_mul]
    exact IsReducedFraction.pow hfprod_monic.isPrimitive (pow_ne_zero e hp.ne_zero) hF_red n
  choose g d hred using fun t : Fin r ↦ exists_isReducedFraction (D := D) (G t : K[X])
  have hg_prim : ∀ t : Fin r, (g t).IsPrimitive := fun t ↦
    (hred t).isPrimitive_of_isImagePrimitive
      (hFn_img.of_dvd ((Finset.dvd_prod_of_mem G (Finset.mem_univ t)).trans hprod.dvd))
  have hGprod_red : IsReducedFraction (∏ t : Fin r, g t) (∏ t : Fin r, d t)
      (((∏ t : Fin r, G t : intValued D K) : K[X])) :=
    IsReducedFraction.finset_prod Finset.univ G g d (fun t _ ↦ hred t) (fun t _ ↦ hg_prim t)
  obtain ⟨hd_assoc, hg_assoc⟩ :=
    hGprod_red.associated_of_associated_intValued hFn_red hprod
  -- Step 2: factor each reduced numerator `g t` in `D[X]` and denominator `d t` in `D`.
  have hfprod_n : fprod ^ n = ∏ i : Fin q, f i ^ n :=
    (Finset.prod_pow Finset.univ n f).symm
  have hα_ex : ∀ t : Fin r, ∃ α : Fin q → ℕ,
      (∀ i, α i ≤ n) ∧ Associated (g t) (∏ i : Fin q, f i ^ α i) := fun t ↦ by
    obtain ⟨α, hα_le, hα_ass⟩ :=
      exists_associated_prod_pow_of_dvd Finset.univ f (fun _ ↦ n) (fun i _ ↦ hf_prime i)
        (hfprod_n ▸ ((Finset.dvd_prod_of_mem g (Finset.mem_univ t)).trans hg_assoc.dvd))
    exact ⟨α, fun i ↦ hα_le i (Finset.mem_univ i), hα_ass⟩
  have hc_ex : ∀ t : Fin r, ∃ c : ℕ, c ≤ e * n ∧ Associated (d t) (p ^ c) := fun t ↦ by
    obtain ⟨c, hc_le, y, hy, hassoc⟩ := exists_associated_prime_pow_mul hp (e * n) (B := 1)
      (by simpa only [mul_one] using
        (Finset.dvd_prod_of_mem d (Finset.mem_univ t)).trans hd_assoc.dvd)
    have hu : Associated (p ^ c * y) (p ^ c) := by
      simpa only [mul_one] using
        (associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hy)).mul_left (p ^ c)
    exact ⟨c, hc_le, hassoc.trans hu⟩
  choose α _ hα using hα_ex
  choose c _ hc using hc_ex
  have hsum_c : ∑ t : Fin r, c t = e * n := eq_of_associated_prime_pow_local hp
    ((associated_fin_prod_prime_pow_local p d c hc).symm.trans hd_assoc)
  have hsum_α : ∀ i : Fin q, ∑ t : Fin r, α t i = n := fun i ↦
    eq_of_associated_prod_pow (fun k _ ↦ hf_prime k) (fun _ _ _ _ hne ↦ hf_pair hne)
      ((associated_fin_prod_pow_local Finset.univ f g α hα).symm.trans
        (hfprod_n ▸ hg_assoc)) i (Finset.mem_univ i)
  -- Step 3: apply the witnesses `w_j` (`j < q - 1`) to force `c t = e * α t j`.
  have hle_c_α : ∀ (j : Fin q), j.val < q - 1 → ∀ t : Fin r, c t ≤ e * α t j := fun j hj t ↦
    quintessential_exponent_le_mul_of_witness hp hw (hred t) (hα t) (hc t) hj
  have heq_c_α : ∀ (j : Fin q), j.val < q - 1 → ∀ t : Fin r, c t = e * α t j := by
    intro j hj
    have hsum_eq : ∑ t : Fin r, c t = ∑ t : Fin r, e * α t j := by
      rw [hsum_c, ← Finset.mul_sum, hsum_α j]
    exact fun t ↦ (Finset.sum_eq_sum_iff_of_le fun s _ ↦ hle_c_α j hj s).mp hsum_eq t
      (Finset.mem_univ t)
  -- Step 4: collapse `α t j` for `j < q - 1` to `a t` and transfer `Associated` to `intValued D K`.
  have hq0 : (0 : ℕ) < q - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le Nat.one_lt_two hq)
  let a : Fin r → ℕ := fun t ↦ α t ⟨0, by omega⟩
  let b : Fin r → ℕ := fun t ↦ α t ⟨q - 1, by omega⟩
  have hα_const : ∀ t : Fin r, ∀ i : Fin (q - 1), α t ⟨i.val, by omega⟩ = a t := fun t i ↦ by
    have he1 : e * α t ⟨i.val, by omega⟩ = c t := (heq_c_α ⟨i.val, by omega⟩ i.isLt t).symm
    have he2 : e * a t = c t := (heq_c_α ⟨0, by omega⟩ hq0 t).symm
    exact mul_left_cancel₀ (by omega : e ≠ 0) (he1.trans he2.symm)
  refine ⟨a, b, hsum_α ⟨0, by omega⟩, hsum_α ⟨q - 1, by omega⟩, fun t ↦ ?_⟩
  let base : D[X] := ∏ i : Fin (q - 1), f ⟨i.val, by omega⟩
  let num : D[X] := base ^ a t * f ⟨q - 1, by omega⟩ ^ b t
  have hnum_eq : num = ∏ i : Fin q, f i ^ α t i := by
    have h1 : base ^ a t = ∏ i : Fin (q - 1), f ⟨i.val, by omega⟩ ^ α t ⟨i.val, by omega⟩ := by
      dsimp only [base]
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hα_const t i]
    have h2 := prod_fin_pred_mul_last (by omega : 1 ≤ q) (fun i : Fin q ↦ f i ^ α t i)
    dsimp only [num, b]
    rw [h1, h2]
  have hgt_num : Associated (g t) num := hnum_eq ▸ hα t
  have hdt_pe : Associated (d t) (p ^ (e * a t)) := by
    have hct : c t = e * a t := heq_c_α ⟨0, by omega⟩ hq0 t
    exact hct ▸ hc t
  have hmem : C (algebraMap D K (p ^ (e * a t)))⁻¹ * num.map (algebraMap D K) ∈
      intValued D K := by
    rw [C_inv_mul_map_mem_intValued_iff_forall_dvd (pow_ne_zero (e * a t) hp.ne_zero)]
    intro x
    have hd_dvd := (C_inv_mul_map_mem_intValued_iff_forall_dvd (hred t).ne_zero).mp
      ((hred t).eq ▸ (G t).property) x
    exact hdt_pe.symm.dvd.trans (hd_dvd.trans (hgt_num.map (evalRingHom x).toMonoidHom).dvd)
  have hbase_monic : base.Monic := monic_prod_of_monic Finset.univ _ fun i _ ↦ hf_monic _
  have hnum_monic : num.Monic :=
    (hbase_monic.pow (a t)).mul ((hf_monic ⟨q - 1, by omega⟩).pow (b t))
  have hnum_red : IsReducedFraction num (p ^ (e * a t))
      ((⟨C (algebraMap D K (p ^ (e * a t)))⁻¹ * num.map (algebraMap D K), hmem⟩ :
        intValued D K) : K[X]) :=
    IsReducedFraction.of_isPrimitive hnum_monic.isPrimitive (pow_ne_zero (e * a t) hp.ne_zero)
  exact ⟨hmem, associated_intValued_of_associated_isReducedFraction (hred t) hnum_red
    hdt_pe hgt_num⟩

/-- Two-factor specialization of `quintessential_factorization_prod`: every two-factor
decomposition `F ^ n = G₁ * G₂` in `intValued D K` satisfies
`G₁ ~ ((∏_{i < q - 1} f i) ^ a₁ * f_{q-1} ^ b₁) / p ^ (e * a₁)` and
`G₂ ~ ((∏_{i < q - 1} f i) ^ a₂ * f_{q-1} ^ b₂) / p ^ (e * a₂)` with `a₁ + a₂ = n` and
`b₁ + b₂ = n`. -/
theorem quintessential_factorization_mul {D K : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {p : D} (hp : Prime p) {q e : ℕ} (hq : 2 ≤ q) (he : 1 ≤ e) {f : Fin q → D[X]}
    (hf_monic : ∀ i, (f i).Monic) (hf_irr : ∀ i, Irreducible (f i))
    (hfd : fixedDivisorPoly D (∏ i : Fin q, f i) = Ideal.span {p ^ e})
    (hw : ∀ j : Fin q, j.val < q - 1 →
      ∃ w : D, (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
          ((f j).eval w) = WithZero.exp (-(e : ℤ)) ∧
        ∀ i : Fin q, i ≠ j →
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
            ((f i).eval w) = 1)
    {n : ℕ} {G₁ G₂ : intValued D K}
    (hprod : Associated (G₁ * G₂)
      ((⟨C (algebraMap D K (p ^ e))⁻¹ * (∏ i : Fin q, f i).map (algebraMap D K),
        quintessential_mem_intValued hp.ne_zero hfd⟩ : intValued D K) ^ n)) :
    ∃ a₁ a₂ b₁ b₂ : ℕ, a₁ + a₂ = n ∧ b₁ + b₂ = n ∧
      (∃ hmem₁ : C (algebraMap D K (p ^ (e * a₁)))⁻¹ *
          (((∏ i : Fin (q - 1), f ⟨i.val, by omega⟩) ^ a₁ *
            f ⟨q - 1, by omega⟩ ^ b₁).map (algebraMap D K)) ∈ intValued D K,
        Associated G₁ ⟨C (algebraMap D K (p ^ (e * a₁)))⁻¹ *
          (((∏ i : Fin (q - 1), f ⟨i.val, by omega⟩) ^ a₁ *
            f ⟨q - 1, by omega⟩ ^ b₁).map (algebraMap D K)), hmem₁⟩) ∧
      (∃ hmem₂ : C (algebraMap D K (p ^ (e * a₂)))⁻¹ *
          (((∏ i : Fin (q - 1), f ⟨i.val, by omega⟩) ^ a₂ *
            f ⟨q - 1, by omega⟩ ^ b₂).map (algebraMap D K)) ∈ intValued D K,
        Associated G₂ ⟨C (algebraMap D K (p ^ (e * a₂)))⁻¹ *
          (((∏ i : Fin (q - 1), f ⟨i.val, by omega⟩) ^ a₂ *
            f ⟨q - 1, by omega⟩ ^ b₂).map (algebraMap D K)), hmem₂⟩) := by
  obtain ⟨a, b, ha, hb, hG⟩ := quintessential_factorization_prod hp hq he hf_monic hf_irr hfd hw
    n 2 ![G₁, G₂] (by simpa only [Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hprod)
  rw [Fin.sum_univ_two] at ha hb
  exact ⟨a 0, a 1, b 0, b 1, ha, hb, hG 0, hG 1⟩

/-- Multiset version of `quintessential_factorization_prod`. -/
theorem quintessential_factorization_multiset {D K : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {p : D} (hp : Prime p) {q e : ℕ} (hq : 2 ≤ q) (he : 1 ≤ e) {f : Fin q → D[X]}
    (hf_monic : ∀ i, (f i).Monic) (hf_irr : ∀ i, Irreducible (f i))
    (hfd : fixedDivisorPoly D (∏ i : Fin q, f i) = Ideal.span {p ^ e})
    (hw : ∀ j : Fin q, j.val < q - 1 →
      ∃ w : D, (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
          ((f j).eval w) = WithZero.exp (-(e : ℤ)) ∧
        ∀ i : Fin q, i ≠ j →
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
            ((f i).eval w) = 1)
    {n : ℕ} {L : Multiset (intValued D K)}
    (hprod : Associated L.prod
      ((⟨C (algebraMap D K (p ^ e))⁻¹ * (∏ i : Fin q, f i).map (algebraMap D K),
        quintessential_mem_intValued hp.ne_zero hfd⟩ : intValued D K) ^ n)) :
    ∃ (l : List (intValued D K)) (a b : Fin l.length → ℕ),
      (l : Multiset (intValued D K)) = L ∧
      (∑ t : Fin l.length, a t = n) ∧
      (∑ t : Fin l.length, b t = n) ∧
      ∀ t : Fin l.length, ∃ hmem : C (algebraMap D K (p ^ (e * a t)))⁻¹ *
          (((∏ i : Fin (q - 1), f ⟨i.val, by omega⟩) ^ a t *
            f ⟨q - 1, by omega⟩ ^ b t).map (algebraMap D K)) ∈ intValued D K,
        Associated l[t] ⟨C (algebraMap D K (p ^ (e * a t)))⁻¹ *
          (((∏ i : Fin (q - 1), f ⟨i.val, by omega⟩) ^ a t *
            f ⟨q - 1, by omega⟩ ^ b t).map (algebraMap D K)), hmem⟩ := by
  let l := L.toList
  have hl_eq : (l : Multiset (intValued D K)) = L := Multiset.coe_toList L
  have hl_prod : (∏ t : Fin l.length, l[t]) = L.prod := by
    have hofFn : List.ofFn (fun t : Fin l.length ↦ l[t]) = l := List.ofFn_getElem
    rw [← Fin.prod_ofFn, hofFn, ← Multiset.prod_coe, hl_eq]
  obtain ⟨a, b, ha, hb, hG⟩ := quintessential_factorization_prod hp hq he hf_monic hf_irr hfd hw
    n l.length (fun t ↦ l[t]) (hl_prod.symm ▸ hprod)
  exact ⟨l, a, b, hl_eq, ha, hb, hG⟩

end QuintessentialTheorem

section ConcreteWitnesses

/-- The polynomial `X * (X - 1) : ℤ[X]` has fixed divisor ideal `Ideal.span {2 ^ 1}` over `ℤ`. -/
theorem fixedDivisorPoly_X_mul_X_sub_one :
    fixedDivisorPoly ℤ (∏ i : Fin 2, (![X, X - 1] : Fin 2 → ℤ[X]) i) = Ideal.span {2 ^ 1} := by
  refine le_antisymm (fixedDivisorPoly_le_span_singleton_iff.mpr fun a ↦ ?_) ?_
  · rw [pow_one, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_mul, eval_X, eval_sub, eval_one]
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * ((k + k) - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  · rw [pow_one, Ideal.span_singleton_le_iff_mem]
    have h2 := eval_mem_fixedDivisorPoly (∏ i : Fin 2, (![X, X - 1] : Fin 2 → ℤ[X]) i) 2
    simpa [Fin.prod_univ_two] using h2

/-- Positive `(ℤ, ℚ)` witness for `quintessential_factorization_mul`: `f = ![X, X - 1]` with
`p = 2`, `e = 1`, `w₀ = 2` satisfies all hypotheses, so every two-factor decomposition of
`(X * (X - 1) / 2) ^ n` has the quintessential exponent shape. -/
theorem quintessential_ringChoose_X_two_witness (n : ℕ) {G₁ G₂ : intValued ℤ ℚ}
    (hprod : G₁ * G₂ =
      (⟨C (algebraMap ℤ ℚ (2 ^ 1))⁻¹ * (∏ i : Fin 2, (![X, X - 1] : Fin 2 → ℤ[X]) i).map
          (algebraMap ℤ ℚ),
        quintessential_mem_intValued Int.prime_two.ne_zero
          fixedDivisorPoly_X_mul_X_sub_one⟩ : intValued ℤ ℚ) ^ n) :
    ∃ a₁ a₂ b₁ b₂ : ℕ, a₁ + a₂ = n ∧ b₁ + b₂ = n ∧
      (∃ hmem₁ : C (algebraMap ℤ ℚ (2 ^ (1 * a₁)))⁻¹ *
          (((X : ℤ[X]) ^ a₁ * (X - 1 : ℤ[X]) ^ b₁).map (algebraMap ℤ ℚ)) ∈ intValued ℤ ℚ,
        Associated G₁ ⟨C (algebraMap ℤ ℚ (2 ^ (1 * a₁)))⁻¹ *
          (((X : ℤ[X]) ^ a₁ * (X - 1 : ℤ[X]) ^ b₁).map (algebraMap ℤ ℚ)), hmem₁⟩) ∧
      (∃ hmem₂ : C (algebraMap ℤ ℚ (2 ^ (1 * a₂)))⁻¹ *
          (((X : ℤ[X]) ^ a₂ * (X - 1 : ℤ[X]) ^ b₂).map (algebraMap ℤ ℚ)) ∈ intValued ℤ ℚ,
        Associated G₂ ⟨C (algebraMap ℤ ℚ (2 ^ (1 * a₂)))⁻¹ *
          (((X : ℤ[X]) ^ a₂ * (X - 1 : ℤ[X]) ^ b₂).map (algebraMap ℤ ℚ)), hmem₂⟩) := by
  let f : Fin 2 → ℤ[X] := ![X, X - 1]
  have hf_monic : ∀ i : Fin 2, (f i).Monic :=
    Fin.forall_fin_two.mpr ⟨monic_X, monic_X_sub_C 1⟩
  have hf_irr : ∀ i : Fin 2, Irreducible (f i)
    | 0 => irreducible_X
    | 1 => by
      simpa only [f, Matrix.cons_val_one, Matrix.cons_val_zero, map_one] using
        irreducible_X_sub_C (1 : ℤ)
  have hw : ∀ j : Fin 2, j.val < 2 - 1 →
      ∃ w : ℤ, (IsDedekindDomain.HeightOneSpectrum.ofIrreducible
          Int.prime_two.irreducible).intValuation ((f j).eval w) = WithZero.exp (-(1 : ℤ)) ∧
        ∀ i : Fin 2, i ≠ j →
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible
            Int.prime_two.irreducible).intValuation ((f i).eval w) = 1 := by
    intro j hj
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    refine ⟨2, ?_, fun i hi ↦ ?_⟩
    · rw [show (-(1 : ℤ)) = -((1 : ℕ) : ℤ) from rfl,
        IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_eq_exp_iff]
      refine ⟨?_, ?_⟩ <;> simp [f]
    · have hi1 : i = 1 := Fin.ext (by omega)
      subst hi1
      rw [IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_eq_one_iff]
      simp [f]
  obtain ⟨a₁, a₂, b₁, b₂, ha, hb, ⟨h₁, hG₁⟩, ⟨h₂, hG₂⟩⟩ :=
    quintessential_factorization_mul Int.prime_two le_rfl le_rfl hf_monic hf_irr
      fixedDivisorPoly_X_mul_X_sub_one hw (Associated.of_eq hprod)
  have hprod1_eq : (∏ i : Fin 1, f ⟨i.val, by omega⟩) = X := by
    simp [f]
  have hlast_eq : f ⟨2 - 1, by omega⟩ = X - 1 := by
    simp [f]
  have h₁' : C (algebraMap ℤ ℚ (2 ^ (1 * a₁)))⁻¹ *
      (((X : ℤ[X]) ^ a₁ * (X - 1 : ℤ[X]) ^ b₁).map (algebraMap ℤ ℚ)) ∈ intValued ℤ ℚ := by
    simpa only [hprod1_eq, hlast_eq] using h₁
  have h₂' : C (algebraMap ℤ ℚ (2 ^ (1 * a₂)))⁻¹ *
      (((X : ℤ[X]) ^ a₂ * (X - 1 : ℤ[X]) ^ b₂).map (algebraMap ℤ ℚ)) ∈ intValued ℤ ℚ := by
    simpa only [hprod1_eq, hlast_eq] using h₂
  refine ⟨a₁, a₂, b₁, b₂, ha, hb, ⟨h₁', hG₁.trans (Associated.of_eq (Subtype.ext ?_))⟩,
    ⟨h₂', hG₂.trans (Associated.of_eq (Subtype.ext ?_))⟩⟩ <;>
    simp only [hprod1_eq, hlast_eq]

/-- Negative sharpness witness on `(ℤ, ℚ)`: `f = ![X ^ 2 + 3, X]` has fixed divisor `(2)`,
yet `X ^ 2 + 3` is not quintessential for `2 ^ 1` because `v₂(X(w)) = 0` forces `w` to be odd,
which forces `4 ∣ w ^ 2 + 3` and hence `v₂(w ^ 2 + 3) ≥ 2`. -/
theorem not_quintessential_half_X_sq_add_three_mul_X :
    fixedDivisorPoly ℤ (∏ i : Fin 2, ![X ^ 2 + 3, X] i) = Ideal.span {(2 : ℤ) ^ 1} ∧
      ¬ ∃ w : ℤ,
        (IsDedekindDomain.HeightOneSpectrum.ofIrreducible
            Int.prime_two.irreducible).intValuation
            ((X ^ 2 + 3 : ℤ[X]).eval w) = WithZero.exp (-(1 : ℤ)) ∧
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible
            Int.prime_two.irreducible).intValuation ((X : ℤ[X]).eval w) = 1 := by
  refine ⟨le_antisymm (fixedDivisorPoly_le_span_singleton_iff.mpr fun a ↦ ?_) ?_, ?_⟩
  · rw [pow_one, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_mul, eval_X, eval_add, eval_pow,
      eval_ofNat]
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨((k + k) ^ 2 + 3) * k, by ring⟩
    · exact ⟨(2 * k ^ 2 + 2 * k + 2) * (2 * k + 1), by ring⟩
  · rw [pow_one, Ideal.span_singleton_le_iff_mem]
    have h1 := eval_mem_fixedDivisorPoly (∏ i : Fin 2, (![X ^ 2 + 3, X] : Fin 2 → ℤ[X]) i) 1
    have h1eq : (∏ i : Fin 2, (![X ^ 2 + 3, X] : Fin 2 → ℤ[X]) i).eval 1 = 4 := by
      rw [Fin.prod_univ_two]; norm_num
    have h2 := eval_mem_fixedDivisorPoly (∏ i : Fin 2, (![X ^ 2 + 3, X] : Fin 2 → ℤ[X]) i) 2
    have h2eq : (∏ i : Fin 2, (![X ^ 2 + 3, X] : Fin 2 → ℤ[X]) i).eval 2 = 14 := by
      rw [Fin.prod_univ_two]; norm_num
    rw [h1eq] at h1
    rw [h2eq] at h2
    rw [show (2 : ℤ) = 14 - 3 * 4 by decide]
    exact (fixedDivisorPoly ℤ _).sub_mem h2 ((fixedDivisorPoly ℤ _).mul_mem_left 3 h1)
  · rintro ⟨w, hw0, hw1⟩
    rw [show (-(1 : ℤ)) = -((1 : ℕ) : ℤ) from rfl,
      IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_eq_exp_iff] at hw0
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_eq_one_iff] at hw1
    rcases Int.even_or_odd w with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact hw1 ⟨k, by rw [eval_X, hk]; ring⟩
    · exact hw0.2 ⟨k ^ 2 + k + 1, by simp only [eval_add, eval_pow, eval_X, eval_ofNat, hk]; ring⟩

end ConcreteWitnesses

end Polynomial
