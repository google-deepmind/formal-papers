/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.DedekindDomain.AbsoluteIrred
public import PaperLib.RingTheory.Polynomial.ReducedFraction

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Squarefree Denominator Criterion for Absolute Irreducibility in `Int(D)`

Given a principal ideal domain `D` with fraction field `K`, this module proves the cubic unique
factorization criterion for squarefree denominators: every irreducible integer-valued polynomial
`F : intValued D K` having a squarefree denominator over `D` such that `F ^ 3` admits a unique
irreducible factorization is an absolutely irreducible atom in `intValued D K`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

It also provides concrete `(ℤ, ℚ)` witnesses demonstrating both sides of the criterion:
* `Ring.choose (X : ℚ[X]) 2 = X * (X - 1) / 2` satisfies all hypotheses (irreducible, squarefree
  denominator `2`, and unique irreducible factorization of its cube) and is therefore an
  absolutely irreducible atom.
* `X * (X ^ 2 + 3) / 2` is irreducible with squarefree denominator `2`, yet fails unique
  irreducible factorization at the square and cube (and thus fails to be an absolutely irreducible
  atom), showing that the cubic hypothesis cannot be omitted.

## Main results

* `Polynomial.isAbsolutelyIrreducibleAtom_of_hasSquarefreeDenom_of_cube`: cubic unique
  factorization criterion for squarefree denominators over a PID.
* `Polynomial.irreducible_ringChoose_X_two_intValued`,
  `Polynomial.hasUniqueIrreducibleFactorization_ringChoose_X_two_cube`,
  `Polynomial.isAbsolutelyIrreducibleAtom_ringChoose_X_two`: positive `(ℤ, ℚ)` witness.
* `Polynomial.half_X_mul_X_sq_add_three_mem_intValued`,
  `Polynomial.irreducible_half_X_mul_X_sq_add_three`,
  `Polynomial.hasSquarefreeDenom_half_X_mul_X_sq_add_three`,
  `Polynomial.not_hasUniqueIrreducibleFactorization_half_X_mul_X_sq_add_three_sq`,
  `Polynomial.not_hasUniqueIrreducibleFactorization_half_X_mul_X_sq_add_three_cube`,
  `Polynomial.not_isAbsolutelyIrreducibleAtom_half_X_mul_X_sq_add_three`: negative sharpness
  witness on `(ℤ, ℚ)`.

## References

* P.-J. Cahen and J.-L. Chabert, *Integer-Valued Polynomials*, Mathematical Surveys and
  Monographs 48, American Mathematical Society, 1997, DOI `10.1090/surv/048`.
* S. Nakato, *Non-absolutely irreducible elements in the ring of integer-valued polynomials*,
  Communications in Algebra, 2020, DOI `10.1080/00927872.2019.1705474`.
* S. Frisch, S. Nakato, and R. Rissner, *Split absolutely irreducible integer-valued polynomials
  over discrete valuation domains*, Journal of Algebra, 2022, DOI `10.1016/j.jalgebra.2022.03.006`.
* Sarah Nakato, Roswitha Rissner, *Irreducible integer-valued polynomials with prescribed
  minimal power that factors non-uniquely*, arXiv:2405.16131 (2025) (source licensed under CC BY
  4.0).

## Tags

integer-valued polynomials, squarefree denominator, absolute irreducibility, unique factorization
-/

public section

namespace Polynomial

open Factorization

section GeneralHelpers

private lemma algebraMap_ne_zero_of_ne_zero {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] {b : D} (hb : b ≠ 0) : algebraMap D K b ≠ 0 :=
  (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr hb

private lemma natDegree_eq_zero_of_isUnit_intValued {D K : Type*} [CommRing D] [Field K]
    [Algebra D K] [IsFractionRing D K] {F : intValued D K} (hF : IsUnit F) :
    (F : K[X]).natDegree = 0 :=
  (isUnit_intValued_iff_natDegree_eq_zero_and.mp hF).1

private lemma natDegree_pos_of_isPrimitive_of_prime {D : Type*} [CommRing D]
    {p : D[X]} (hp_prim : p.IsPrimitive) (hp : Prime p) : 0 < p.natDegree := by
  by_contra h0
  have hC := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
  exact hp.not_isUnit (hC ▸ isUnit_C.mpr (hp_prim _ (hC ▸ dvd_rfl)))

private lemma eq_algebraMap_of_natDegree_eq_zero {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] {F : intValued D K} (hdeg : (F : K[X]).natDegree = 0) :
    F = algebraMap D (intValued D K)
      (intValuedEvalAlgHom (IsFractionRing.injective D K) 0 F) := by
  apply Subtype.ext
  have hev : (F : K[X]).coeff 0 =
      algebraMap D K (intValuedEvalAlgHom (IsFractionRing.injective D K) 0 F) := by
    rw [coeff_zero_eq_eval_zero, ← map_zero (algebraMap D K),
      algebraMap_intValuedEvalAlgHom (IsFractionRing.injective D K) 0 F]
  rw [eq_C_of_natDegree_eq_zero hdeg, hev]; rfl

private lemma irreducible_eval_of_irreducible_of_natDegree_eq_zero {D K : Type*} [CommRing D]
    [Field K] [Algebra D K] [IsFractionRing D K] {F : intValued D K} (hF : Irreducible F)
    (hdeg : (F : K[X]).natDegree = 0) :
    Irreducible (intValuedEvalAlgHom (IsFractionRing.injective D K) 0 F) := by
  have hFp := eq_algebraMap_of_natDegree_eq_zero hdeg
  refine ⟨fun hu ↦ hF.not_isUnit (hFp ▸ isUnit_algebraMap_intValued_iff.mpr hu), fun a b hab ↦ ?_⟩
  rcases hF.isUnit_or_isUnit (by rw [hFp, hab, map_mul]) with ha | hb
  · exact Or.inl (isUnit_algebraMap_intValued_iff.mp ha)
  · exact Or.inr (isUnit_algebraMap_intValued_iff.mp hb)

private lemma irreducible_of_irreducible_toIntValuedAlgHom_of_isPrimitive {D K : Type*}
    [CommRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {h : D[X]} (hh : h.IsPrimitive) (hirr : Irreducible (toIntValuedAlgHom D K h)) :
    Irreducible h := by
  refine ⟨fun hu ↦ hirr.not_isUnit ((toIntValuedAlgHom D K).toRingHom.isUnit_map hu),
    fun a b hab ↦ ?_⟩
  rcases hirr.isUnit_or_isUnit (show toIntValuedAlgHom D K h = toIntValuedAlgHom D K a *
      toIntValuedAlgHom D K b by rw [hab, map_mul]) with ha | hb
  · left
    have hK := natDegree_eq_zero_of_isUnit_intValued ha
    rw [coe_toIntValuedAlgHom, natDegree_map_eq_of_injective (IsFractionRing.injective D K)] at hK
    have haC := eq_C_of_natDegree_eq_zero hK
    exact haC ▸ isUnit_C.mpr (hh (a.coeff 0) (haC ▸ ⟨b, hab⟩))
  · right
    have hK := natDegree_eq_zero_of_isUnit_intValued hb
    rw [coe_toIntValuedAlgHom, natDegree_map_eq_of_injective (IsFractionRing.injective D K)] at hK
    have hbC := eq_C_of_natDegree_eq_zero hK
    exact hbC ▸ isUnit_C.mpr (hh (b.coeff 0) (hbC ▸ ⟨a, mul_comm a b ▸ hab⟩))

private lemma ne_zero_and_not_isUnit_of_pos_natDegree {D K : Type*} [CommRing D] [Field K]
    [Algebra D K] [IsFractionRing D K] {H : intValued D K} (hpos : 0 < (H : K[X]).natDegree) :
    H ≠ 0 ∧ ¬ IsUnit H :=
  ⟨fun h0 ↦ by simp [h0] at hpos, fun hu ↦ hpos.ne' (natDegree_eq_zero_of_isUnit_intValued hu)⟩

private lemma pow_dvd_of_prime_pow_dvd_mul {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    {p v z : R} (hp : Prime p) (hpv : ¬ p ∣ v) : ∀ e : ℕ, p ^ e ∣ v * z → p ^ e ∣ z
  | 0, _ => by simp
  | e + 1, hdvd => by
    obtain ⟨z', rfl⟩ :=
      (hp.dvd_or_dvd (dvd_trans ⟨p ^ e, by rw [pow_succ']⟩ hdvd)).resolve_left hpv
    obtain ⟨w, hw⟩ := hdvd
    have he : p ^ e ∣ v * z' := ⟨w, mul_left_cancel₀ hp.ne_zero
      (by rw [mul_left_comm, hw, pow_succ', mul_assoc])⟩
    simpa only [← pow_succ'] using mul_dvd_mul_left p (pow_dvd_of_prime_pow_dvd_mul hp hpv e he)

private lemma pow_dvd_of_squarefree_of_forall_prime_pow_dvd {D : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] {b y : D} (hb : Squarefree b) (e : ℕ)
    (h : ∀ p : D, Prime p → p ∣ b → p ^ e ∣ y) : b ^ e ∣ y := by
  revert h hb
  refine (wellFounded_dvdNotUnit (α := D)).induction
    (C := fun b : D ↦ Squarefree b → (∀ p : D, Prime p → p ∣ b → p ^ e ∣ y) → b ^ e ∣ y) b ?_
  intro b ih hb h
  by_cases hbu : IsUnit b
  · exact (hbu.pow e).dvd
  · obtain ⟨p, hpirr, b', rfl⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb.ne_zero
    have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
    have hpb' : ¬ p ∣ b' := fun hdiv ↦ hp.not_isUnit (hb p (mul_dvd_mul_left p hdiv))
    obtain ⟨z, hz⟩ := ih b' ⟨right_ne_zero_of_mul hb.ne_zero, p, hp.not_isUnit, mul_comm p b'⟩
      hb.of_mul_right fun q hq hqb' ↦ h q hq (dvd_mul_of_dvd_right hqb' p)
    obtain ⟨w, hw⟩ := pow_dvd_of_prime_pow_dvd_mul hp (fun hdiv ↦ hpb' (hp.dvd_of_dvd_pow hdiv))
      e (hz ▸ h p hp (dvd_mul_right p b'))
    exact ⟨w, by rw [hz, hw, mul_pow]; ring⟩

private lemma forall_eq_of_forall_le_of_sum_eq {α : Type*} (L : Multiset α) (f g : α → ℕ)
    (hle : ∀ x ∈ L, f x ≤ g x) (hsum : (L.map f).sum = (L.map g).sum) :
    ∀ x ∈ L, f x = g x := by
  have hle_sum : ∀ M : Multiset α, (∀ x ∈ M, f x ≤ g x) → (M.map f).sum ≤ (M.map g).sum := by
    intro M hM
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
      have hx := hM x (Multiset.mem_cons_self x M)
      have hM' := ih fun y hy ↦ hM y (Multiset.mem_cons_of_mem hy)
      omega
  induction L using Multiset.induction_on with
  | empty => intro x hx; exact False.elim (Multiset.notMem_zero x hx)
  | cons x L ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons] at hsum
    have hxle := hle x (Multiset.mem_cons_self x L)
    have hLle := hle_sum L fun z hz ↦ hle z (Multiset.mem_cons_of_mem hz)
    have hxeq : f x = g x := by omega
    exact fun y hy ↦ (Multiset.mem_cons.mp hy).elim (fun h ↦ h ▸ hxeq)
      (ih (fun z hz ↦ hle z (Multiset.mem_cons_of_mem hz)) (by omega) y)

private lemma reducedFraction_pow_decomposition {D K : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] [Field K] [Algebra D K] [IsFractionRing D K]
    {F : intValued D K} (himg : IsImagePrimitive F) {f : D[X]} {b : D}
    (hred : IsReducedFraction f b (F : K[X])) (hf_prim : f.IsPrimitive) {n : ℕ}
    {L : Multiset (intValued D K)} (hL : IsIrreducibleFactorization (F ^ n) L) :
    ∃ (hfun : intValued D K → D[X]) (dfun : intValued D K → D),
      (∀ H : intValued D K, IsReducedFraction (hfun H) (dfun H) (H : K[X])) ∧
      (∀ H ∈ L, (hfun H).IsPrimitive) ∧
      Associated (L.map dfun).prod (b ^ n) ∧ Associated (L.map hfun).prod (f ^ n) := by
  choose hfun dfun hrfun using fun H : intValued D K ↦ exists_isReducedFraction (D := D) (H : K[X])
  have hprim_mem : ∀ H ∈ L, (hfun H).IsPrimitive := fun H hH ↦
    (hrfun H).isPrimitive_of_isImagePrimitive
      ((isImagePrimitive_pow himg n).of_dvd ((Multiset.dvd_prod hH).trans hL.2.dvd))
  obtain ⟨hd, hh⟩ :=
    (IsReducedFraction.multiset_prod L hfun dfun hrfun
      hprim_mem).associated_of_associated_intValued
      (IsReducedFraction.pow hf_prim hred.ne_zero hred n) hL.2
  exact ⟨hfun, dfun, hrfun, hprim_mem, hd, hh⟩

private lemma exists_prod_pow_sum_eq {D K : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] [Field K] [Algebra D K] [IsFractionRing D K]
    {F : intValued D K} (himg : IsImagePrimitive F) {f : D[X]} {b : D}
    (hred : IsReducedFraction f b (F : K[X])) (hf_prim : f.IsPrimitive)
    {k m n : ℕ} {fi : Fin k → D[X]} {pj : Fin m → D}
    (hf_prod : Associated (∏ i : Fin k, fi i) f) (hb_prod : Associated (∏ j : Fin m, pj j) b)
    (hfi_prime : ∀ i, Prime (fi i)) (hpj : ∀ j, Prime (pj j))
    (hfi_pair : Pairwise fun i₁ i₂ ↦ ¬ Associated (fi i₁) (fi i₂))
    (hpj_pair : Pairwise fun j₁ j₂ ↦ ¬ Associated (pj j₁) (pj j₂))
    {L : Multiset (intValued D K)} (hL : IsIrreducibleFactorization (F ^ n) L) :
    ∃ (hfun : intValued D K → D[X]) (dfun : intValued D K → D)
      (α : intValued D K → Fin k → ℕ) (γ : intValued D K → Fin m → ℕ),
      (∀ H : intValued D K, IsReducedFraction (hfun H) (dfun H) (H : K[X])) ∧
      (∀ H ∈ L, Associated (hfun H) (∏ i : Fin k, fi i ^ α H i)) ∧
      (∀ H ∈ L, Associated (dfun H) (∏ j : Fin m, pj j ^ γ H j)) ∧
      (∀ i : Fin k, (L.map fun H ↦ α H i).sum = n) ∧
      (∀ j : Fin m, (L.map fun H ↦ γ H j).sum = n) := by
  obtain ⟨hfun, dfun, hrfun, _, hd_assoc, hh_assoc⟩ :=
    reducedFraction_pow_decomposition himg hred hf_prim hL
  have hfn_assoc : Associated (f ^ n) (∏ i : Fin k, fi i ^ n) := by
    rw [Finset.prod_pow]; exact hf_prod.symm.pow_pow
  have hbn_assoc : Associated (b ^ n) (∏ j : Fin m, pj j ^ n) := by
    rw [Finset.prod_pow]; exact hb_prod.symm.pow_pow
  have hα_ex : ∀ H : intValued D K, ∃ α : Fin k → ℕ, H ∈ L →
      Associated (hfun H) (∏ i : Fin k, fi i ^ α i) := fun H ↦ by
    classical
    by_cases hHL : H ∈ L
    · obtain ⟨α, _, hα⟩ := exists_associated_prod_pow_of_dvd Finset.univ fi (fun _ ↦ n)
        (fun i _ ↦ hfi_prime i) (((Multiset.dvd_prod
          (Multiset.mem_map.mpr ⟨H, hHL, rfl⟩)).trans hh_assoc.dvd).trans hfn_assoc.dvd)
      exact ⟨α, fun _ ↦ hα⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hHL⟩
  have hγ_ex : ∀ H : intValued D K, ∃ γ : Fin m → ℕ, H ∈ L →
      Associated (dfun H) (∏ j : Fin m, pj j ^ γ j) := fun H ↦ by
    classical
    by_cases hHL : H ∈ L
    · obtain ⟨γ, _, hγ⟩ := exists_associated_prod_pow_of_dvd Finset.univ pj (fun _ ↦ n)
        (fun j _ ↦ hpj j) (((Multiset.dvd_prod
          (Multiset.mem_map.mpr ⟨H, hHL, rfl⟩)).trans hd_assoc.dvd).trans hbn_assoc.dvd)
      exact ⟨γ, fun _ ↦ hγ⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hHL⟩
  choose α hα using hα_ex; choose γ hγ using hγ_ex
  refine ⟨hfun, dfun, α, γ, hrfun, hα, hγ, fun i ↦ ?_, fun j ↦ ?_⟩
  · exact eq_of_associated_prod_pow (fun t _ ↦ hfi_prime t) (fun _ _ _ _ hij ↦ hfi_pair hij)
      ((associated_multiset_prod_pow_of_forall_associated L Finset.univ fi hfun α hα).symm.trans
        (hh_assoc.trans hfn_assoc)) i (Finset.mem_univ i)
  · exact eq_of_associated_prod_pow (fun t _ ↦ hpj t) (fun _ _ _ _ hij ↦ hpj_pair hij)
      ((associated_multiset_prod_pow_of_forall_associated L Finset.univ pj dfun γ hγ).symm.trans
        (hd_assoc.trans hbn_assoc)) j (Finset.mem_univ j)

end GeneralHelpers

section SquarefreeBoundProof

private lemma hasUniqueIrreducibleFactorization_pow_of_natDegree_eq_zero {D K : Type*}
    [CommRing D] [IsDomain D] [IsPrincipalIdealRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] {F : intValued D K} (hF : Irreducible F)
    (hdeg : (F : K[X]).natDegree = 0) (n : ℕ) : HasUniqueIrreducibleFactorization (F ^ n) := by
  let eval0 : intValued D K →* D :=
    (intValuedEvalAlgHom (IsFractionRing.injective D K) 0).toMonoidHom
  let p : D := eval0 F; have hFp := eq_algebraMap_of_natDegree_eq_zero hdeg
  have hp_irr := irreducible_eval_of_irreducible_of_natDegree_eq_zero hF hdeg
  have hFn_deg : ((F ^ n : intValued D K) : K[X]).natDegree = 0 := by
    rw [Subalgebra.coe_pow, hFp]; change (C (algebraMap D K p) ^ n).natDegree = 0
    rw [← map_pow, natDegree_C]
  have hFn_ne : ((F ^ n : intValued D K) : K[X]) ≠ 0 := by
    rw [Subalgebra.coe_pow, hFp]; change C (algebraMap D K p) ^ n ≠ 0
    exact pow_ne_zero n (C_ne_zero.mpr (algebraMap_ne_zero_of_ne_zero hp_irr.ne_zero))
  refine hasUniqueIrreducibleFactorization_pow_of_forall_rel hF n fun L hL ↦ ?_
  have hdeg_mem : ∀ H ∈ L, (H : K[X]).natDegree = 0 := fun H hH ↦ by
    obtain ⟨u, hu⟩ := hL.2; obtain ⟨G, hG⟩ := Multiset.dvd_prod hH
    have hdvdK : (H : K[X]) ∣ ((F ^ n : intValued D K) : K[X]) := ⟨(G : K[X]) * (u : K[X]), by
      have := congrArg (Subtype.val : intValued D K → K[X]) (hu.symm.trans (by rw [hG]))
      simpa only [Subalgebra.coe_mul, mul_assoc] using this⟩
    exact Nat.eq_zero_of_le_zero (hFn_deg ▸ natDegree_le_of_dvd hdvdK hFn_ne)
  have hL_map : IsIrreducibleFactorization (p ^ n) (L.map eval0) :=
    ⟨fun _ hx ↦ let ⟨H, hHL, h⟩ := Multiset.mem_map.mp hx
      h ▸ irreducible_eval_of_irreducible_of_natDegree_eq_zero (hL.1 H hHL) (hdeg_mem H hHL),
     by rw [← map_multiset_prod]; simpa [eval0, p, map_pow] using hL.2.map eval0⟩
  have hp_rep : IsIrreducibleFactorization (p ^ n) (Multiset.replicate n p) :=
    ⟨fun _ hq ↦ (Multiset.mem_replicate.mp hq).2 ▸ hp_irr, by rw [Multiset.prod_replicate]; rfl⟩
  have hrelD := UniqueFactorizationMonoid.factors_unique
    hL_map.1 hp_rep.1 (hL_map.2.trans hp_rep.2.symm)
  rw [show Multiset.replicate n p = (Multiset.replicate n F).map eval0 by
    rw [Multiset.map_replicate], Multiset.rel_map] at hrelD
  refine rel_associated_replicate_of_forall_associated
    (by simpa using Multiset.card_eq_card_of_rel hrelD) fun H hHL ↦ ?_
  obtain ⟨F', hF', hHF'⟩ := Multiset.exists_mem_of_rel_of_mem hrelD hHL
  rw [(Multiset.mem_replicate.mp hF').2] at hHF'
  rw [eq_algebraMap_of_natDegree_eq_zero (hdeg_mem H hHL), hFp]
  exact hHF'.map (algebraMap D (intValued D K)).toMonoidHom

private lemma isAbsolutelyIrreducibleAtom_of_isField {D K : Type*} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] (hfield : IsField D)
    {F : intValued D K} (hF : Irreducible F) : IsAbsolutelyIrreducibleAtom F := by
  have hsurj := (IsFractionRing.surjective_iff_isField (R := D) (K := K)).mpr hfield
  let e : intValued D K ≃+* K[X] := RingEquiv.ofBijective (intValued D K).val.toRingHom
    ⟨Subtype.val_injective, fun p ↦ ⟨⟨p, fun _ ↦ hsurj _⟩, rfl⟩⟩
  rw [← e.toMulEquiv.isAbsolutelyIrreducibleAtom_iff]
  exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp
    ((MulEquiv.irreducible_iff e.toMulEquiv).mpr hF)).isAbsolutelyIrreducibleAtom

private lemma squarefree_of_irreducible_of_hasSquarefreeDenom {D K : Type*} [CommRing D]
    [IsDomain D] [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {F : intValued D K} (hF : Irreducible F) (hdeg : 0 < (F : K[X]).natDegree)
    {f : D[X]} {b : D} (hred : IsReducedFraction f b (F : K[X]))
    (hf_prim : f.IsPrimitive) (hb_sq : Squarefree b) : Squarefree f := by
  intro q hq; by_contra hqu
  have hq_prim := isPrimitive_of_dvd hf_prim ((dvd_mul_left q q).trans hq)
  have hq_deg : 0 < q.natDegree := by
    by_contra hq0; have hqC := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hq0)
    exact hqu (hqC ▸ isUnit_C.mpr (hq_prim (q.coeff 0) (hqC ▸ dvd_rfl)))
  obtain ⟨r, hf_eq⟩ := hq; let h : D[X] := q * r
  have hf_qh : f = q * h := by rw [hf_eq, mul_assoc]
  have hb_dvd_h : ∀ a : D, b ∣ h.eval a := fun a ↦ by
    simpa only [pow_one] using pow_dvd_of_squarefree_of_forall_prime_pow_dvd hb_sq 1
      fun p hp hpb ↦ by
        rw [pow_one]
        have hbf := (C_inv_mul_map_mem_intValued_iff_forall_dvd hred.ne_zero).mp
            (hred.eq ▸ F.property) a
        have hpf : p ∣ q.eval a * h.eval a := by simpa only [hf_qh, eval_mul] using hpb.trans hbf
        exact (hp.dvd_or_dvd hpf).elim (fun hpq ↦ hpq.trans ((evalRingHom a).map_dvd ⟨r, rfl⟩)) id
  let H : intValued D K := ⟨C (algebraMap D K b)⁻¹ * h.map (algebraMap D K),
    (C_inv_mul_map_mem_intValued_iff_forall_dvd hred.ne_zero).mpr hb_dvd_h⟩
  have hF_eq : F = H * toIntValuedAlgHom D K q := Subtype.ext <| by
    rw [Subalgebra.coe_mul, hred.eq, hf_qh]
    change C (algebraMap D K b)⁻¹ * (q * h).map (algebraMap D K) =
      C (algebraMap D K b)⁻¹ * h.map (algebraMap D K) * q.map (algebraMap D K)
    rw [Polynomial.map_mul]; ring
  rcases hF.isUnit_or_isUnit hF_eq with hHu | hQu
  · have hHdeg := natDegree_eq_zero_of_isUnit_intValued hHu
    have hHdeg' : (H : K[X]).natDegree = h.natDegree := by
      change (C (algebraMap D K b)⁻¹ * h.map (algebraMap D K)).natDegree = h.natDegree
      rw [natDegree_C_mul (inv_ne_zero (algebraMap_ne_zero_of_ne_zero hred.ne_zero)),
        natDegree_map_eq_of_injective (IsFractionRing.injective D K)]
    have hh0 : h ≠ 0 := fun hh0 ↦
      hdeg.ne' (by rw [hred.natDegree_eq, hf_qh, hh0, mul_zero, natDegree_zero])
    have hqle := natDegree_le_of_dvd (⟨r, rfl⟩ : q ∣ h) hh0; omega
  · have hQdeg := natDegree_eq_zero_of_isUnit_intValued hQu
    have hQdeg' : (toIntValuedAlgHom D K q : K[X]).natDegree = q.natDegree := by
      rw [coe_toIntValuedAlgHom, natDegree_map_eq_of_injective (IsFractionRing.injective D K)]
    omega

private lemma hasUniqueIrreducibleFactorization_pow_of_isUnit_denom {D K : Type*} [CommRing D]
    [IsDomain D] [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {F : intValued D K} (hF : Irreducible F) (himg : IsImagePrimitive F)
    {f : D[X]} {b : D} (hred : IsReducedFraction f b (F : K[X]))
    (hf_prim : f.IsPrimitive) (hb_unit : IsUnit b) (n : ℕ) :
    HasUniqueIrreducibleFactorization (F ^ n) := by
  have hF_to := associated_intValued_of_associated_isReducedFraction hred
    (IsReducedFraction.toIntValuedAlgHom hf_prim)
    (associated_one_iff_isUnit.mpr hb_unit) Associated.rfl
  have hf_irr :=
    irreducible_of_irreducible_toIntValuedAlgHom_of_isPrimitive hf_prim (hF_to.irreducible hF)
  refine hasUniqueIrreducibleFactorization_pow_of_forall_rel hF n fun L hL ↦ ?_
  obtain ⟨hfun, dfun, hrfun, hprim_mem, hd_assoc, hh_assoc⟩ :=
    reducedFraction_pow_decomposition himg hred hf_prim hL
  have hd_mem_unit : ∀ H ∈ L, IsUnit (dfun H) := fun H hH ↦
    isUnit_of_dvd_unit (Multiset.dvd_prod (Multiset.mem_map.mpr ⟨H, hH, rfl⟩))
      (hd_assoc.symm.isUnit (hb_unit.pow n))
  have h_irr_mem : ∀ H ∈ L, Irreducible (hfun H) := fun H hH ↦
    irreducible_of_irreducible_toIntValuedAlgHom_of_isPrimitive (hprim_mem H hH)
      ((associated_intValued_of_associated_isReducedFraction (hrfun H)
        (IsReducedFraction.toIntValuedAlgHom (hprim_mem H hH))
        (associated_one_iff_isUnit.mpr (hd_mem_unit H hH)) Associated.rfl).irreducible (hL.1 H hH))
  have hf_rep : IsIrreducibleFactorization (f ^ n) (Multiset.replicate n f) :=
    ⟨fun _ hq ↦ (Multiset.mem_replicate.mp hq).2 ▸ hf_irr, by rw [Multiset.prod_replicate]; rfl⟩
  have hrel_D := UniqueFactorizationMonoid.factors_unique
    (fun _ hq ↦ let ⟨H, hH, hqH⟩ := Multiset.mem_map.mp hq; hqH ▸ h_irr_mem H hH)
    hf_rep.1 (hh_assoc.trans hf_rep.2.symm)
  refine rel_associated_replicate_of_forall_associated
    (by simpa using Multiset.card_eq_card_of_rel hrel_D) fun H hHL ↦ ?_
  have hrel_map : Multiset.Rel Associated (L.map hfun) ((Multiset.replicate n F).map fun _ ↦ f) :=
    by simpa [Multiset.map_replicate] using hrel_D
  rw [Multiset.rel_map] at hrel_map
  obtain ⟨_, _, hHF'⟩ := Multiset.exists_mem_of_rel_of_mem hrel_map hHL
  exact associated_intValued_of_associated_isReducedFraction (hrfun H) hred
    ((associated_one_iff_isUnit.mpr (hd_mem_unit H hHL)).trans
      (associated_one_iff_isUnit.mpr hb_unit).symm) hHF'

private def bipartiteEdge {D : Type*} [CommRing D] {k m : ℕ} (fi : Fin k → D[X]) (pj : Fin m → D)
    (j : Fin m) (i : Fin k) : Prop :=
  ∃ a : D, pj j ∣ (fi i).eval a ∧ ¬ pj j ^ 2 ∣ (fi i).eval a ∧ ∀ i' ≠ i, ¬ pj j ∣ (fi i').eval a

private def bipartiteAdj {D : Type*} [CommRing D] {k m : ℕ} (fi : Fin k → D[X]) (pj : Fin m → D)
    (u v : Fin m ⊕ Fin k) : Prop :=
  (∃ j i, u = Sum.inl j ∧ v = Sum.inr i ∧ bipartiteEdge fi pj j i) ∨
    (∃ j i, u = Sum.inr i ∧ v = Sum.inl j ∧ bipartiteEdge fi pj j i)

private lemma exists_edge_of_denom_prime {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {F : intValued D K} (himg : IsImagePrimitive F)
    {f : D[X]} {b : D} (hred : IsReducedFraction f b (F : K[X])) (hb_sq : Squarefree b)
    {k m : ℕ} {fi : Fin k → D[X]} {pj : Fin m → D}
    (hf_prod : Associated (∏ i : Fin k, fi i) f) (hb_prod : Associated (∏ j : Fin m, pj j) b)
    (hpj : ∀ j, Prime (pj j)) (j : Fin m) : ∃ i : Fin k, bipartiteEdge fi pj j i := by
  by_contra hno; push Not at hno
  obtain ⟨b', hb_eq⟩ := (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans hb_prod.dvd
  have hpb' : ¬ pj j ∣ b' := fun hdiv ↦
    (hpj j).not_isUnit (hb_sq (pj j) (hb_eq ▸ mul_dvd_mul_left (pj j) hdiv))
  have hdiv_F : ∀ a : D, pj j ∣ intValuedEvalAlgHom (IsFractionRing.injective D K) a F :=
    fun a ↦ by
      have hbf := (C_inv_mul_map_mem_intValued_iff_forall_dvd hred.ne_zero).mp
          (hred.eq ▸ F.property) a
      have hprod_eval : Associated (∏ i : Fin k, (fi i).eval a) (f.eval a) := by
        have hm := hf_prod.map (evalRingHom a).toMonoidHom
        simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
          coe_evalRingHom, eval_prod] using hm
      have hpj_sq_f : pj j ^ 2 ∣ f.eval a := by
        obtain ⟨i, _, hi⟩ := (hpj j).exists_mem_finset_dvd
          (((show pj j ∣ b from ⟨b', hb_eq⟩).trans hbf).trans hprod_eval.symm.dvd)
        refine dvd_trans ?_ hprod_eval.dvd
        by_cases hex : ∃ i' ≠ i, pj j ∣ (fi i').eval a
        · obtain ⟨i', hne, hi'⟩ := hex
          rw [sq, ← Finset.mul_prod_erase Finset.univ (fun t ↦ (fi t).eval a) (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun t ↦ (fi t).eval a)
              (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i'⟩), ← mul_assoc]
          exact dvd_mul_of_dvd_left (mul_dvd_mul hi hi') _
        · push Not at hex
          exact (by_contra fun hnsq ↦ hno i ⟨a, hi, hnsq, hex⟩ : pj j ^ 2 ∣ (fi i).eval a).trans
            (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      obtain ⟨w, hw⟩ := hbf
      obtain ⟨z, hz⟩ : pj j * pj j ∣ pj j * (b' * w) := by
        simpa only [sq, hw, hb_eq, mul_assoc] using hpj_sq_f
      obtain ⟨w', rfl⟩ := ((hpj j).dvd_or_dvd ⟨z, mul_left_cancel₀ (hpj j).ne_zero
        (by simpa [mul_assoc] using hz)⟩).resolve_left hpb'
      have hmem : C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) ∈ intValued D K :=
          hred.eq ▸ F.property
      have hF' : (⟨C (algebraMap D K b)⁻¹ * f.map (algebraMap D K), hmem⟩ : intValued D K) = F :=
        Subtype.ext hred.eq.symm
      exact ⟨w', mul_left_cancel₀ hred.ne_zero
        (by rw [← hF', mul_intValuedEvalAlgHom_C_inv_mul_map hred.ne_zero hmem a, hw])⟩
  have hP := Ideal.isPrime_span_singleton_of_prime (hpj j)
  exact himg.not_le_prime (P := Ideal.span {pj j})
    (fixedDivisor_le_iff.mpr fun a ↦ Ideal.mem_span_singleton.mpr (hdiv_F a))

private lemma mem_intValued_weighted_prod_of_no_crossing {D K : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {F : intValued D K} {f : D[X]} {b : D} (hred : IsReducedFraction f b (F : K[X]))
    (hb_sq : Squarefree b) {k m : ℕ} {fi : Fin k → D[X]} {pj : Fin m → D}
    (hf_prod : Associated (∏ i : Fin k, fi i) f) (hb_prod : Associated (∏ j : Fin m, pj j) b)
    (hpj : ∀ j, Prime (pj j)) {P₁ P₂ : Finset (Fin m)} {I₁ I₂ : Finset (Fin k)}
    (hP_disj : Disjoint P₁ P₂) (hP_univ : P₁ ∪ P₂ = Finset.univ)
    (hI_disj : Disjoint I₁ I₂) (hI_univ : I₁ ∪ I₂ = Finset.univ)
    (hno_cross : ∀ j ∈ P₁, ∀ i ∈ I₂, ¬ bipartiteEdge fi pj j i) :
    C (algebraMap D K ((∏ j ∈ P₁, pj j) ^ 2 * ∏ j ∈ P₂, pj j))⁻¹ *
        (((∏ i ∈ I₁, fi i) ^ 2 * ∏ i ∈ I₂, fi i).map (algebraMap D K)) ∈ intValued D K := by
  let d₁ : D := ∏ j ∈ P₁, pj j; let d₂ : D := ∏ j ∈ P₂, pj j
  let g₁ : D[X] := ∏ i ∈ I₁, fi i; let g₂ : D[X] := ∏ i ∈ I₂, fi i
  have hd₁₂_sq := ((show d₁ * d₂ = ∏ j : Fin m, pj j by
    rw [← Finset.prod_union hP_disj, hP_univ]) ▸ hb_prod).squarefree_iff.mpr hb_sq
  have hg₁₂_assoc : Associated (g₁ * g₂) f :=
    (show g₁ * g₂ = ∏ i : Fin k, fi i by rw [← Finset.prod_union hI_disj, hI_univ]) ▸ hf_prod
  rw [C_inv_mul_map_mem_intValued_iff_forall_dvd
    (mul_ne_zero (pow_ne_zero 2 hd₁₂_sq.of_mul_left.ne_zero) hd₁₂_sq.of_mul_right.ne_zero)]
  intro a
  have hbf := (C_inv_mul_map_mem_intValued_iff_forall_dvd hred.ne_zero).mp (hred.eq ▸ F.property) a
  have hg_eval_assoc : Associated (g₁.eval a * g₂.eval a) (f.eval a) := by
    have hm := hg₁₂_assoc.map (evalRingHom a).toMonoidHom
    simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      coe_evalRingHom, eval_mul] using hm
  obtain ⟨z, hz⟩ : d₁ ^ 2 ∣ (g₁ ^ 2 * g₂).eval a := by
    refine pow_dvd_of_squarefree_of_forall_prime_pow_dvd hd₁₂_sq.of_mul_left 2 fun p hp hpd₁ ↦ ?_
    obtain ⟨j, hjP₁, hpj_dvd⟩ := hp.exists_mem_finset_dvd hpd₁
    suffices hsuff : pj j ^ 2 ∣ (g₁ ^ 2 * g₂).eval a from
      ((hp.irreducible.associated_of_dvd (hpj j).irreducible hpj_dvd).pow_pow
        (n := 2)).dvd_iff_dvd_left.mpr hsuff
    rw [eval_mul, eval_pow]
    by_cases hpjg₁ : pj j ∣ g₁.eval a
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpjg₁ 2) _
    · have hpjb : pj j ∣ b := (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans hb_prod.dvd
      obtain ⟨i, hiI₂, hi⟩ := (hpj j).exists_mem_finset_dvd (by simpa only [g₂, eval_prod] using
        ((hpj j).dvd_or_dvd ((hpjb.trans hbf).trans hg_eval_assoc.symm.dvd)).resolve_left hpjg₁)
      refine dvd_mul_of_dvd_right ?_ (g₁.eval a ^ 2)
      by_cases hex : ∃ i' ∈ I₂, i' ≠ i ∧ pj j ∣ (fi i').eval a
      · obtain ⟨i', hi'I₂, hne, hi'⟩ := hex; dsimp only [g₂]
        rw [eval_prod, ← Finset.mul_prod_erase I₂ (fun t ↦ (fi t).eval a) hiI₂,
          ← Finset.mul_prod_erase (I₂.erase i) (fun t ↦ (fi t).eval a)
            (Finset.mem_erase.mpr ⟨hne, hi'I₂⟩), ← mul_assoc]
        exact dvd_mul_of_dvd_left (by rw [sq]; exact mul_dvd_mul hi hi') _
      · push Not at hex
        have hall_ne : ∀ i' ≠ i, ¬ pj j ∣ (fi i').eval a := fun i' hne hi' ↦ by
          rcases Finset.mem_union.mp (hI_univ.symm ▸ Finset.mem_univ i') with hi'I₁ | hi'I₂
          · refine hpjg₁ (hi'.trans ?_)
            dsimp only [g₁]; rw [eval_prod]
            exact Finset.dvd_prod_of_mem (fun t ↦ (fi t).eval a) hi'I₁
          · exact hex i' hi'I₂ hne hi'
        refine (by_contra fun hnsq ↦ hno_cross j hjP₁ i hiI₂ ⟨a, hi, hnsq, hall_ne⟩ :
          pj j ^ 2 ∣ (fi i).eval a).trans ?_
        dsimp only [g₂]; rw [eval_prod]; exact Finset.dvd_prod_of_mem (fun t ↦ (fi t).eval a) hiI₂
  obtain ⟨w, hw⟩ : d₂ ∣ z := by
    simpa only [pow_one] using pow_dvd_of_squarefree_of_forall_prime_pow_dvd hd₁₂_sq.of_mul_right 1
      fun p hp hpd₂ ↦ by
        rw [pow_one]
        have hnpd₁ : ¬ p ∣ d₁ := fun hpd₁ ↦ hp.not_isUnit (hd₁₂_sq p (mul_dvd_mul hpd₁ hpd₂))
        obtain ⟨j, _, hpj_dvd⟩ := hp.exists_mem_finset_dvd hpd₂
        have hpjb : pj j ∣ b := (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans hb_prod.dvd
        have hpy : p ∣ (g₁ ^ 2 * g₂).eval a := by
          rw [eval_mul, eval_pow, sq, mul_assoc]
          exact dvd_mul_of_dvd_right
            ((hpj_dvd.trans (hpjb.trans hbf)).trans hg_eval_assoc.symm.dvd) _
        exact (hp.dvd_or_dvd (hz ▸ hpy)).resolve_left fun hdiv ↦ hnpd₁ (hp.dvd_of_dvd_pow hdiv)
  exact ⟨w, by rw [hz, hw, mul_assoc]⟩

private lemma bipartite_connected {D K : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {F : intValued D K} (hF : Irreducible F) (hcube : HasUniqueIrreducibleFactorization (F ^ 3))
    {f : D[X]} {b : D} (hred : IsReducedFraction f b (F : K[X])) (hb_sq : Squarefree b)
    {k m : ℕ} (hk : 0 < k) {fi : Fin k → D[X]} {pj : Fin m → D}
    (hf_prod : Associated (∏ i : Fin k, fi i) f) (hb_prod : Associated (∏ j : Fin m, pj j) b)
    (hfi_prim : ∀ i, (fi i).IsPrimitive)
    (hfi_pair : Pairwise fun i₁ i₂ ↦ ¬ Associated (fi i₁) (fi i₂))
    (hfi_prime : ∀ i, Prime (fi i)) (hpj : ∀ j, Prime (pj j))
    (hdeg_j : ∀ j : Fin m, ∃ i : Fin k, bipartiteEdge fi pj j i) :
    ∀ w : Fin m ⊕ Fin k, Relation.ReflTransGen (bipartiteAdj fi pj) (Sum.inr ⟨0, hk⟩) w := by
  classical
  -- Step 1: Assume disconnectedness and split into the component cut `(P₁ ⊔ I₁, P₂ ⊔ I₂)`.
  let r₀ : Fin m ⊕ Fin k := Sum.inr ⟨0, hk⟩
  let P₁ := Finset.univ.filter fun j ↦ Relation.ReflTransGen (bipartiteAdj fi pj) r₀ (Sum.inl j)
  let P₂ := Finset.univ.filter fun j ↦ ¬ Relation.ReflTransGen (bipartiteAdj fi pj) r₀ (Sum.inl j)
  let I₁ := Finset.univ.filter fun i ↦ Relation.ReflTransGen (bipartiteAdj fi pj) r₀ (Sum.inr i)
  let I₂ := Finset.univ.filter fun i ↦ ¬ Relation.ReflTransGen (bipartiteAdj fi pj) r₀ (Sum.inr i)
  by_contra hnot; push Not at hnot; obtain ⟨w, hw⟩ := hnot
  have hI₁_ne : I₁.Nonempty := ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩⟩
  have hI₂_ne : I₂.Nonempty := match w with
    | Sum.inl j => let ⟨i, hi⟩ := hdeg_j j; ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h ↦ hw (h.tail (Or.inr ⟨j, i, rfl, rfl, hi⟩))⟩⟩
    | Sum.inr i => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have hP_disj : Disjoint P₁ P₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hP_univ : P₁ ∪ P₂ = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hI_disj : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hI_univ : I₁ ∪ I₂ = Finset.univ := Finset.filter_union_filter_not_eq _ _
  -- Step 2: Construct weighted cross-elements `G₁, G₂ ∈ intValued D K` with `G₁ * G₂ ~ F ^ 3`.
  let d₁ : D := ∏ j ∈ P₁, pj j; let d₂ : D := ∏ j ∈ P₂, pj j
  let g₁ : D[X] := ∏ i ∈ I₁, fi i; let g₂ : D[X] := ∏ i ∈ I₂, fi i
  let G₁ : intValued D K :=
    ⟨_, mem_intValued_weighted_prod_of_no_crossing hred hb_sq hf_prod hb_prod hpj hP_disj hP_univ
      hI_disj hI_univ fun j hj i hi hE ↦ (Finset.mem_filter.mp hi).2
        ((Finset.mem_filter.mp hj).2.tail (Or.inl ⟨j, i, rfl, rfl, hE⟩))⟩
  let G₂ : intValued D K :=
    ⟨_, mem_intValued_weighted_prod_of_no_crossing hred hb_sq hf_prod hb_prod hpj hP_disj.symm
      (Finset.union_comm P₂ P₁ ▸ hP_univ) hI_disj.symm (Finset.union_comm I₂ I₁ ▸ hI_univ)
      fun j hj i hi hE ↦ (Finset.mem_filter.mp hj).2
        ((Finset.mem_filter.mp hi).2.tail (Or.inr ⟨j, i, rfl, rfl, hE⟩))⟩
  have hg₁_prim := IsPrimitive.finset_prod_of_ufd I₁ fi fun i _ ↦ hfi_prim i
  have hg₂_prim := IsPrimitive.finset_prod_of_ufd I₂ fi fun i _ ↦ hfi_prim i
  have hd₁_ne : d₁ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hpj j).ne_zero
  have hd₂_ne : d₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hpj j).ne_zero
  have hG₁_red : IsReducedFraction (g₁ ^ 2 * g₂) (d₁ ^ 2 * d₂) (G₁ : K[X]) :=
    IsReducedFraction.of_isPrimitive ((hg₁_prim.pow_of_ufd 2).mul_of_ufd hg₂_prim)
      (mul_ne_zero (pow_ne_zero 2 hd₁_ne) hd₂_ne)
  have hG₂_red : IsReducedFraction (g₂ ^ 2 * g₁) (d₂ ^ 2 * d₁) (G₂ : K[X]) :=
    IsReducedFraction.of_isPrimitive ((hg₂_prim.pow_of_ufd 2).mul_of_ufd hg₁_prim)
      (mul_ne_zero (pow_ne_zero 2 hd₂_ne) hd₁_ne)
  have hf_prim := isPrimitive_of_dvd
    (IsPrimitive.finset_prod_of_ufd _ _ fun i _ ↦ hfi_prim i) hf_prod.symm.dvd
  have hG₁G₂_assoc : Associated (G₁ * G₂) (F ^ 3) := by
    have hprod_red : IsReducedFraction ((g₁ ^ 2 * g₂) * (g₂ ^ 2 * g₁))
        ((d₁ ^ 2 * d₂) * (d₂ ^ 2 * d₁)) ((G₁ * G₂ : intValued D K) : K[X]) := by
      simpa only [Subalgebra.coe_mul] using
        hG₁_red.mul ((hg₁_prim.pow_of_ufd 2).mul_of_ufd hg₂_prim)
          ((hg₂_prim.pow_of_ufd 2).mul_of_ufd hg₁_prim) hG₂_red
    have hd₁₂_assoc : Associated (d₁ * d₂) b :=
      (show d₁ * d₂ = ∏ j : Fin m, pj j by rw [← Finset.prod_union hP_disj, hP_univ]) ▸ hb_prod
    have hg₁₂_assoc : Associated (g₁ * g₂) f :=
      (show g₁ * g₂ = ∏ i : Fin k, fi i by rw [← Finset.prod_union hI_disj, hI_univ]) ▸ hf_prod
    exact associated_intValued_of_associated_isReducedFraction hprod_red
      (IsReducedFraction.pow hf_prim hred.ne_zero hred 3)
      (by rw [show (d₁ ^ 2 * d₂) * (d₂ ^ 2 * d₁) = (d₁ * d₂) ^ 3 by ring]; exact hd₁₂_assoc.pow_pow)
      (by rw [show (g₁ ^ 2 * g₂) * (g₂ ^ 2 * g₁) = (g₁ * g₂) ^ 3 by ring]; exact hg₁₂_assoc.pow_pow)
  -- Step 3: Factor `G₁, G₂` and derive `2 = c = 1` from unique factorization of `F ^ 3`.
  have hG_deg_pos : ∀ {I : Finset (Fin k)} {g g' : D[X]} {d : D} {G : intValued D K},
      I.Nonempty → g = ∏ i ∈ I, fi i → g.IsPrimitive → g'.IsPrimitive →
      IsReducedFraction (g ^ 2 * g') d (G : K[X]) → 0 < (G : K[X]).natDegree :=
    fun {I g g' d G} ⟨i₀, hi₀⟩ hg hg_p hg'_p hGred ↦ by
      rw [hGred.natDegree_eq, hg]
      exact (natDegree_pos_of_isPrimitive_of_prime (hfi_prim i₀) (hfi_prime i₀)).trans_le
        (natDegree_le_of_dvd ((Finset.dvd_prod_of_mem _ hi₀).trans
          (dvd_mul_of_dvd_left (hg ▸ dvd_pow_self _ two_ne_zero) _))
          (((hg ▸ hg_p).pow_of_ufd 2).mul_of_ufd hg'_p).ne_zero)
  obtain ⟨hG₁_ne, hG₁_nu⟩ := ne_zero_and_not_isUnit_of_pos_natDegree
    (hG_deg_pos hI₁_ne rfl hg₁_prim hg₂_prim hG₁_red)
  obtain ⟨hG₂_ne, hG₂_nu⟩ := ne_zero_and_not_isUnit_of_pos_natDegree
    (hG_deg_pos hI₂_ne rfl hg₂_prim hg₁_prim hG₂_red)
  obtain ⟨L₁, hL₁⟩ := IsAtomicMonoid.exists_factors G₁ hG₁_ne hG₁_nu
  obtain ⟨L₂, hL₂⟩ := IsAtomicMonoid.exists_factors G₂ hG₂_ne hG₂_nu
  have hrel := hcube.rel_associated
    ⟨fun _ hq ↦ (Multiset.mem_add.mp hq).elim (hL₁.1 _) (hL₂.1 _),
      by rw [Multiset.prod_add]; exact (hL₁.2.mul_mul hL₂.2).trans hG₁G₂_assoc⟩
    ⟨fun _ hq ↦ (Multiset.mem_replicate.mp hq).2 ▸ hF, by rw [Multiset.prod_replicate]; rfl⟩
  let c : ℕ := L₁.card
  have hG₁_Fc : Associated G₁ (F ^ c) := hL₁.2.symm.trans
    (associated_prod_pow_of_forall_associated L₁ fun H hHL₁ ↦ by
      obtain ⟨F', hF', hHF'⟩ := Multiset.exists_mem_of_rel_of_mem hrel
        (Multiset.mem_add.mpr (Or.inl hHL₁))
      rwa [(Multiset.mem_replicate.mp hF').2] at hHF')
  obtain ⟨_, hh_assoc⟩ := hG₁_red.associated_of_associated_intValued
    (IsReducedFraction.pow hf_prim hred.ne_zero hred c) hG₁_Fc
  let α : Fin k → ℕ := fun i ↦ if i ∈ I₁ then 2 else 1
  have hLHS_eq : g₁ ^ 2 * g₂ = ∏ i : Fin k, fi i ^ α i := by
    have hI₁_eq : g₁ ^ 2 = ∏ i ∈ I₁, fi i ^ α i := by
      dsimp only [g₁]; rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [α, hi]
    have hI₂_eq : g₂ = ∏ i ∈ I₂, fi i ^ α i :=
      Finset.prod_congr rfl fun i hi ↦ by simp [α, Finset.disjoint_right.mp hI_disj hi]
    rw [hI₁_eq, hI₂_eq, ← Finset.prod_union hI_disj, hI_univ]
  have hα_eq := eq_of_associated_prod_pow (fun i _ ↦ hfi_prime i) (fun _ _ _ _ hij ↦ hfi_pair hij)
    (hLHS_eq ▸ hh_assoc.trans (by rw [Finset.prod_pow]; exact hf_prod.symm.pow_pow))
  obtain ⟨i₁, hi₁⟩ := hI₁_ne; obtain ⟨i₂, hi₂⟩ := hI₂_ne
  have hc2 : 2 = c := by simpa [α, hi₁] using hα_eq i₁ (Finset.mem_univ i₁)
  have hc1 : 1 = c := by
    simpa [α, Finset.disjoint_right.mp hI_disj hi₂] using hα_eq i₂ (Finset.mem_univ i₂)
  omega

private lemma le_of_bipartiteEdge {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {k m : ℕ} {fi : Fin k → D[X]} {pj : Fin m → D}
    (hpj : ∀ j, Prime (pj j)) (hpj_pair : Pairwise fun j₁ j₂ ↦ ¬ Associated (pj j₁) (pj j₂))
    {H : intValued D K} {h : D[X]} {d : D} (hr : IsReducedFraction h d (H : K[X]))
    {α : Fin k → ℕ} {γ : Fin m → ℕ} (hα : Associated h (∏ i : Fin k, fi i ^ α i))
    (hγ : Associated d (∏ j : Fin m, pj j ^ γ j))
    {j : Fin m} {i : Fin k} (hE : bipartiteEdge fi pj j i) : γ j ≤ α i := by
  obtain ⟨a, ha_dvd, ha_nsq, ha_other⟩ := hE
  have hd_eval := (C_inv_mul_map_mem_intValued_iff_forall_dvd hr.ne_zero).mp (hr.eq ▸ H.property) a
  have hpj_dvd_h : pj j ^ γ j ∣ h.eval a :=
    ((pow_dvd_prod_pow_iff (fun t _ ↦ hpj t) (fun _ _ _ _ hne ↦ hpj_pair hne)
      (Finset.mem_univ j)).mpr le_rfl).trans (hγ.symm.dvd.trans hd_eval)
  have heval_assoc : Associated (h.eval a) (∏ i' : Fin k, ((fi i').eval a) ^ α i') := by
    have hm := hα.map (evalRingHom a).toMonoidHom
    simpa only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, coe_evalRingHom, eval_prod,
      eval_pow] using hm
  obtain ⟨r, hr_eq⟩ := ha_dvd
  have hnr : ¬ pj j ∣ r := fun ⟨s, hs⟩ ↦ ha_nsq ⟨s, by rw [hr_eq, hs, sq]; ring⟩
  let S : D := r ^ α i * ∏ i' ∈ Finset.univ.erase i, ((fi i').eval a) ^ α i'
  have hnS : ¬ pj j ∣ S := fun hdiv ↦ ((hpj j).dvd_or_dvd hdiv).elim
    (fun h1 ↦ hnr ((hpj j).dvd_of_dvd_pow h1))
    (fun h2 ↦ let ⟨i', hi', hi'dvd⟩ := (hpj j).exists_mem_finset_dvd h2
      ha_other i' (Finset.mem_erase.mp hi').1 ((hpj j).dvd_of_dvd_pow hi'dvd))
  have hprod_split : ∏ i' : Fin k, ((fi i').eval a) ^ α i' = pj j ^ α i * S := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i' ↦ ((fi i').eval a) ^ α i')
      (Finset.mem_univ i), hr_eq, mul_pow, mul_assoc]
  have hpj_dvd_split := hprod_split ▸ (hpj_dvd_h.trans heval_assoc.dvd)
  by_contra! hlt; obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt hlt
  rw [he, show α i + e + 1 = α i + (e + 1) by omega, pow_add] at hpj_dvd_split
  obtain ⟨w, hw⟩ := hpj_dvd_split
  have hmul : S = pj j ^ (e + 1) * w := mul_left_cancel₀ (pow_ne_zero (α i) (hpj j).ne_zero)
    (by rw [hw, mul_assoc])
  exact hnS ⟨pj j ^ e * w, by rw [hmul, pow_succ', mul_assoc]⟩

private lemma hasUniqueIrreducibleFactorization_pow_of_connected {D K : Type*} [CommRing D]
    [IsDomain D] [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {F : intValued D K} (hF : Irreducible F) (himg : IsImagePrimitive F)
    {f : D[X]} {b : D} (hred : IsReducedFraction f b (F : K[X]))
    (hf_prim : f.IsPrimitive) {k m : ℕ} (hk : 0 < k) {fi : Fin k → D[X]} {pj : Fin m → D}
    (hf_prod : Associated (∏ i : Fin k, fi i) f) (hb_prod : Associated (∏ j : Fin m, pj j) b)
    (hfi_pair : Pairwise fun i₁ i₂ ↦ ¬ Associated (fi i₁) (fi i₂))
    (hpj_pair : Pairwise fun j₁ j₂ ↦ ¬ Associated (pj j₁) (pj j₂))
    (hfi_prime : ∀ i, Prime (fi i)) (hpj : ∀ j, Prime (pj j))
    (hconn : ∀ w : Fin m ⊕ Fin k,
      Relation.ReflTransGen (bipartiteAdj fi pj) (Sum.inr ⟨0, hk⟩) w) (n : ℕ) :
    HasUniqueIrreducibleFactorization (F ^ n) := by
  refine hasUniqueIrreducibleFactorization_pow_of_forall_rel hF n fun L hL ↦ ?_
  obtain ⟨hfun, dfun, α, γ, hrfun, hα, hγ, hα_sum, hγ_sum⟩ :=
    exists_prod_pow_sum_eq himg hred hf_prim hf_prod hb_prod hfi_prime hpj hfi_pair hpj_pair hL
  have heq_edge : ∀ j : Fin m, ∀ i : Fin k, bipartiteEdge fi pj j i → ∀ H ∈ L, γ H j = α H i :=
    fun j i hE ↦ forall_eq_of_forall_le_of_sum_eq L (fun H ↦ γ H j) (fun H ↦ α H i)
      (fun H hHL ↦ le_of_bipartiteEdge hpj hpj_pair (hrfun H) (hα H hHL) (hγ H hHL) hE)
      ((hγ_sum j).trans (hα_sum i).symm)
  have hconst_one : ∀ H ∈ L, α H ⟨0, hk⟩ = 1 ∧ Associated H F := fun H hHL ↦ by
    let exp : (Fin m ⊕ Fin k) → ℕ := Sum.elim (γ H) (α H)
    have hexp_adj : ∀ u v : Fin m ⊕ Fin k, bipartiteAdj fi pj u v → exp u = exp v := by
      rintro u v (⟨j, i, rfl, rfl, hE⟩ | ⟨j, i, rfl, rfl, hE⟩)
      · exact heq_edge j i hE H hHL
      · exact (heq_edge j i hE H hHL).symm
    have hexp_all : ∀ w : Fin m ⊕ Fin k, exp w = exp (Sum.inr ⟨0, hk⟩) := fun w ↦ by
      induction hconn w with
      | refl => rfl
      | tail _ hstep ih => exact (hexp_adj _ _ hstep).symm.trans ih
    let c : ℕ := exp (Sum.inr ⟨0, hk⟩)
    have hc_i : ∀ i : Fin k, α H i = c := fun i ↦ by simpa [exp, c] using hexp_all (Sum.inr i)
    have hc_j : ∀ j : Fin m, γ H j = c := fun j ↦ by simpa [exp, c] using hexp_all (Sum.inl j)
    have hh_fc : Associated (hfun H) (f ^ c) :=
      (hα H hHL).trans ((by simp [hc_i, Finset.prod_pow] :
        ∏ i : Fin k, fi i ^ α H i = (∏ i : Fin k, fi i) ^ c) ▸ hf_prod.pow_pow)
    have hd_bc : Associated (dfun H) (b ^ c) :=
      (hγ H hHL).trans ((by simp [hc_j, Finset.prod_pow] :
        ∏ j : Fin m, pj j ^ γ H j = (∏ j : Fin m, pj j) ^ c) ▸ hb_prod.pow_pow)
    have hHFc := associated_intValued_of_associated_isReducedFraction (hrfun H)
      (IsReducedFraction.pow hf_prim hred.ne_zero hred c) hd_bc hh_fc
    have hc_eq := eq_one_of_associated_pow hF (hL.1 H hHL) hHFc
    exact ⟨(hc_i ⟨0, hk⟩).trans hc_eq, by simpa [hc_eq] using hHFc⟩
  have hcard : L.card = n := by
    have hsum1 : (L.map fun H ↦ α H ⟨0, hk⟩).sum = L.card := by
      rw [Multiset.map_congr rfl fun H hHL ↦ (hconst_one H hHL).1,
        Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
    exact hsum1.symm.trans (hα_sum ⟨0, hk⟩)
  exact rel_associated_replicate_of_forall_associated hcard fun H hHL ↦ (hconst_one H hHL).2

private lemma factors_fin_of_squarefree {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {x : R} (hx0 : x ≠ 0) (hxsq : Squarefree x) :
    let l := (UniqueFactorizationMonoid.factors x).toList; let g : Fin l.length → R := fun i ↦ l[i]
    (∀ i, Prime (g i)) ∧ Pairwise (fun i₁ i₂ ↦ ¬ Associated (g i₁) (g i₂)) ∧
    Associated (∏ i : Fin l.length, g i) x := by
  intro l g
  have hprime : ∀ i, Prime (g i) := fun i ↦ UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (UniqueFactorizationMonoid.irreducible_of_factor _
      (Multiset.mem_toList.mp (List.getElem_mem _)))
  have hprod : Associated (∏ i : Fin l.length, g i) x := by
    have hlist : (List.ofFn g).prod = l.prod := by simp [g]
    exact (by rw [← Fin.prod_ofFn, hlist, Multiset.prod_toList] :
      ∏ i : Fin l.length, g i = (UniqueFactorizationMonoid.factors x).prod) ▸
        UniqueFactorizationMonoid.factors_prod hx0
  refine ⟨hprime, fun i₁ i₂ hne hassoc ↦ ?_, hprod⟩
  have hdvd2 : g i₁ * g i₁ ∣ ∏ i : Fin l.length, g i := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i₁),
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) g
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩), ← mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left (g i₁) hassoc.dvd) _
  exact (hprime i₁).not_isUnit (hxsq (g i₁) (hdvd2.trans hprod.dvd))

end SquarefreeBoundProof

section MainTheorem

/-- Cubic unique factorization criterion for squarefree denominators: over a principal ideal domain
`D` with fraction field `K`, if an irreducible element `F : intValued D K` has a squarefree
denominator over `D` and `F ^ 3` has a unique irreducible factorization in `intValued D K`, then
`F` is an absolutely irreducible atom. -/
theorem isAbsolutelyIrreducibleAtom_of_hasSquarefreeDenom_of_cube
    {D K : Type*} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    {F : intValued D K} (hF : Irreducible F) (hsq : HasSquarefreeDenom D (F : K[X]))
    (hcube : HasUniqueIrreducibleFactorization (F ^ 3)) :
    IsAbsolutelyIrreducibleAtom F := by
  -- Step 1: Handle constant polynomials and the field case.
  by_cases hdeg0 : (F : K[X]).natDegree = 0
  · exact ⟨hF, hasUniqueIrreducibleFactorization_pow_of_natDegree_eq_zero hF hdeg0⟩
  · by_cases hfield : IsField D
    · exact isAbsolutelyIrreducibleAtom_of_isField hfield hF
    · -- Step 2: Take a reduced fraction `(f, b)` and factor `f` and `b` into distinct primes.
      have hdeg := Nat.pos_of_ne_zero hdeg0
      have himg := Polynomial.Irreducible.isImagePrimitive_of_natDegree_pos hF hdeg
      obtain ⟨f, b, hred⟩ := exists_isReducedFraction (D := D) (F : K[X])
      have hb_sq := hsq.squarefree_of_isReducedFraction hred
      have hf_prim := hred.isPrimitive_of_irreducible_of_natDegree_pos hF hdeg
      have hf_sq := squarefree_of_irreducible_of_hasSquarefreeDenom hF hdeg hred hf_prim hb_sq
      let fs := (UniqueFactorizationMonoid.factors f).toList
      let ps := (UniqueFactorizationMonoid.factors b).toList
      let k : ℕ := fs.length; let m : ℕ := ps.length
      let fi : Fin k → D[X] := fun i ↦ fs[i]
      obtain ⟨hfi_prime, hfi_pair, hf_prod⟩ := factors_fin_of_squarefree hf_prim.ne_zero hf_sq
      obtain ⟨hpj_prime, hpj_pair, hb_prod⟩ := factors_fin_of_squarefree hred.ne_zero hb_sq
      have hk_pos : 0 < k := by
        by_contra hk0
        have hfac0 : UniqueFactorizationMonoid.factors f = 0 := by
          rw [← Multiset.card_eq_zero, ← Multiset.length_toList]; exact Nat.eq_zero_of_not_pos hk0
        exact (hred.natDegree_eq ▸ hdeg).ne' (natDegree_eq_zero_of_isUnit
          ((UniqueFactorizationMonoid.factors_eq_zero hf_prim.ne_zero).mp hfac0))
      have hfi_prim : ∀ i : Fin k, (fi i).IsPrimitive := fun i ↦ isPrimitive_of_dvd hf_prim
        ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hf_prod.dvd)
      -- Step 3: Split on whether `b` is a unit or apply connectedness of the bipartite graph.
      by_cases hm0 : m = 0
      · have hfac0 : UniqueFactorizationMonoid.factors b = 0 := by
          rw [← Multiset.card_eq_zero, ← Multiset.length_toList]; exact hm0
        exact ⟨hF, hasUniqueIrreducibleFactorization_pow_of_isUnit_denom hF himg hred hf_prim
          ((UniqueFactorizationMonoid.factors_eq_zero hred.ne_zero).mp hfac0)⟩
      · have hconn := bipartite_connected hF hcube hred hb_sq hk_pos hf_prod hb_prod
          hfi_prim hfi_pair hfi_prime hpj_prime
          (exists_edge_of_denom_prime himg hred hb_sq hf_prod hb_prod hpj_prime)
        exact ⟨hF, hasUniqueIrreducibleFactorization_pow_of_connected hF himg hred hf_prim
          hk_pos hf_prod hb_prod hfi_pair hpj_pair hfi_prime hpj_prime hconn⟩

end MainTheorem

section ConcreteWitnesses

private lemma intValuedEvalAlgHom_eq_of_eval {F : intValued ℤ ℚ} {a k : ℤ}
    (h : (F : ℚ[X]).eval (algebraMap ℤ ℚ a) = algebraMap ℤ ℚ k) :
    intValuedEvalAlgHom Int.cast_injective a F = k :=
  IsFractionRing.injective ℤ ℚ (by rw [algebraMap_intValuedEvalAlgHom Int.cast_injective a F, h])

private lemma reducedFraction_mul_split {D K : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] [Field K] [Algebra D K] [IsFractionRing D K]
    {F G H : intValued D K} (himg : IsImagePrimitive F)
    {f : D[X]} {b : D} (hred : IsReducedFraction f b (F : K[X]))
    (hGH : F = G * H) (hGnu : ¬ IsUnit G) (hHnu : ¬ IsUnit H) :
    ∃ (g : D[X]) (dG : D) (h : D[X]) (dH : D),
      IsReducedFraction g dG (G : K[X]) ∧ IsReducedFraction h dH (H : K[X]) ∧
      0 < g.natDegree ∧ 0 < h.natDegree ∧ Associated (dG * dH) b ∧ Associated (g * h) f := by
  have hGimg := himg.of_dvd ⟨H, hGH⟩; have hHimg := himg.of_dvd ⟨G, mul_comm G H ▸ hGH⟩
  obtain ⟨g, dG, hGred⟩ := exists_isReducedFraction (D := D) (G : K[X])
  obtain ⟨h, dH, hHred⟩ := exists_isReducedFraction (D := D) (H : K[X])
  have hg_prim := hGred.isPrimitive_of_isImagePrimitive hGimg
  have hh_prim := hHred.isPrimitive_of_isImagePrimitive hHimg
  have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero fun hg0 ↦
    hGnu (isUnit_intValued_iff_natDegree_eq_zero_and_isImagePrimitive.mpr
      ⟨hGred.natDegree_eq.trans hg0, hGimg⟩)
  have hh_pos : 0 < h.natDegree := Nat.pos_of_ne_zero fun hh0 ↦
    hHnu (isUnit_intValued_iff_natDegree_eq_zero_and_isImagePrimitive.mpr
      ⟨hHred.natDegree_eq.trans hh0, hHimg⟩)
  have hGH_red : IsReducedFraction (g * h) (dG * dH) ((G * H : intValued D K) : K[X]) :=
    hGred.mul hg_prim hh_prim hHred
  obtain ⟨hd, hh⟩ := hGH_red.associated_of_associated_intValued hred (Associated.of_eq hGH.symm)
  exact ⟨g, dG, h, dH, hGred, hHred, hg_pos, hh_pos, hd, hh⟩

private lemma isReducedFraction_ringChoose_two :
    IsReducedFraction (X * (X - 1) : ℤ[X]) 2
      ((⟨Ring.choose (X : ℚ[X]) 2, ringChoose_X_two_mem_intValued⟩ : intValued ℤ ℚ) : ℚ[X]) := by
  have h := TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer ℚ 2
  rw [show (TauCeti.moduleNNRat : Module NNRat ℚ[X]) = (inferInstance : Module NNRat ℚ[X])
    from Subsingleton.elim _ _] at h
  have hmul : (2 : ℚ[X]) * Ring.choose (X : ℚ[X]) 2 = X * (X - 1) := by
    simpa [descPochhammer_succ_right, smul_eq_C_mul, map_ofNat] using h
  have heq : (Ring.choose (X : ℚ[X]) 2 : ℚ[X]) =
      C (algebraMap ℤ ℚ 2)⁻¹ * (X * (X - 1) : ℤ[X]).map (algebraMap ℤ ℚ) := by
    rw [show Ring.choose (X : ℚ[X]) 2 = C (algebraMap ℤ ℚ 2)⁻¹ * (2 * Ring.choose (X : ℚ[X]) 2)
      by rw [← map_ofNat C 2, ← mul_assoc, ← C_mul]; norm_num, hmul]; simp
  change IsReducedFraction (X * (X - 1) : ℤ[X]) 2 (Ring.choose (X : ℚ[X]) 2); rw [heq]
  exact IsReducedFraction.of_isPrimitive (monic_X.mul (monic_X_sub_C 1)).isPrimitive (by decide)

private lemma isImagePrimitive_ringChoose_two :
    IsImagePrimitive (⟨Ring.choose (X : ℚ[X]) 2, ringChoose_X_two_mem_intValued⟩ :
      intValued ℤ ℚ) := by
  let F₁ : intValued ℤ ℚ := ⟨Ring.choose (X : ℚ[X]) 2, ringChoose_X_two_mem_intValued⟩
  have hev2 := intValuedEvalAlgHom_eq_of_eval (F := F₁) (a := 2) (k := 1)
    (by rw [isReducedFraction_ringChoose_two.eq]; norm_num)
  rw [isImagePrimitive_iff, Ideal.eq_top_iff_one, ← hev2]; exact eval_mem_fixedDivisor F₁ 2

/-- Positive `(ℤ, ℚ)` benchmark witness: `Ring.choose (X : ℚ[X]) 2 = X * (X - 1) / 2` is
irreducible in `intValued ℤ ℚ`. -/
theorem irreducible_ringChoose_X_two_intValued :
    Irreducible (⟨Ring.choose (X : ℚ[X]) 2, ringChoose_X_two_mem_intValued⟩ : intValued ℤ ℚ) := by
  let F₁ : intValued ℤ ℚ := ⟨Ring.choose (X : ℚ[X]) 2, ringChoose_X_two_mem_intValued⟩
  change Irreducible F₁; have hred := isReducedFraction_ringChoose_two
  have h1 : (X - 1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℤ)
  have hdeg2 : (F₁ : ℚ[X]).natDegree = 2 := by
    rw [hred.natDegree_eq, natDegree_mul X_ne_zero (by rw [← map_one C]; exact X_sub_C_ne_zero 1),
      natDegree_X, h1]
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit_intValued hu; omega, fun G H hGH ↦ ?_⟩
  by_contra hnot; rw [not_or] at hnot
  obtain ⟨g, dG, h, dH, hGred, hHred, hg_pos, hh_pos, hd_assoc, _⟩ :=
    reducedFraction_mul_split isImagePrimitive_ringChoose_two hred hGH hnot.1 hnot.2
  have hdeg_sum : g.natDegree + h.natDegree = 2 := by
    have h1' : (F₁ : ℚ[X]).natDegree = (G : ℚ[X]).natDegree + (H : ℚ[X]).natDegree := by
      rw [congrArg Subtype.val hGH, Subalgebra.coe_mul, natDegree_mul]
      · exact fun hG0 ↦ hg_pos.ne' (by rw [← hGred.natDegree_eq, hG0, natDegree_zero])
      · exact fun hH0 ↦ hh_pos.ne' (by rw [← hHred.natDegree_eq, hH0, natDegree_zero])
    rw [← hGred.natDegree_eq, ← hHred.natDegree_eq]; omega
  have hfail : ∀ {p : ℤ[X]} {d : ℤ} {P : intValued ℤ ℚ}, IsReducedFraction p d (P : ℚ[X]) →
      IsImagePrimitive P → p.natDegree = 1 → (2 : ℤ) ∣ d → False :=
    fun {p d P} hPred hPimg hp1 h2d ↦ by
      obtain ⟨a₁, a₀, hp⟩ := exists_eq_X_add_C_of_natDegree_le_one hp1.le
      have hev := fun a : ℤ ↦ h2d.trans
        ((C_inv_mul_map_mem_intValued_iff_forall_dvd hPred.ne_zero).mp (hPred.eq ▸ P.property) a)
      obtain ⟨k₀, hk₀⟩ : 2 ∣ a₀ := by simpa [hp] using hev 0
      obtain ⟨k₁, hk₁⟩ : 2 ∣ a₁ + a₀ := by simpa [hp] using hev 1
      exact Int.prime_two.not_isUnit (hPred.isPrimitive_of_isImagePrimitive hPimg 2
        (by rw [C_dvd_iff_dvd_coeff]; intro n; rw [hp]
            rcases n with _ | _ | n <;> simp [hk₀, show a₁ = 2 * (k₁ - k₀) by omega]))
  rcases Int.prime_two.dvd_or_dvd hd_assoc.symm.dvd with h2G | h2H
  · exact hfail hGred (isImagePrimitive_ringChoose_two.of_dvd ⟨H, hGH⟩) (by omega) h2G
  · exact hfail hHred (isImagePrimitive_ringChoose_two.of_dvd ⟨G, mul_comm G H ▸ hGH⟩)
      (by omega) h2H

/-- Positive `(ℤ, ℚ)` benchmark witness: `(Ring.choose (X : ℚ[X]) 2) ^ 3` has a unique
irreducible factorization in `intValued ℤ ℚ`. -/
theorem hasUniqueIrreducibleFactorization_ringChoose_X_two_cube :
    HasUniqueIrreducibleFactorization
      ((⟨Ring.choose (X : ℚ[X]) 2, ringChoose_X_two_mem_intValued⟩ : intValued ℤ ℚ) ^ 3) := by
  let fi : Fin 2 → ℤ[X] := ![X, X - 1]; let pj : Fin 1 → ℤ := ![2]
  have hfi_prime : ∀ i : Fin 2, Prime (fi i) := fun i ↦ by
    fin_cases i
    · exact UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_X
    · exact UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (by dsimp only [fi]; simpa using irreducible_X_sub_C (1 : ℤ))
  have hfi_pair : Pairwise fun i₁ i₂ : Fin 2 ↦ ¬ Associated (fi i₁) (fi i₂) := fun i₁ i₂ _ h ↦ by
    have hev := h.map (evalRingHom (0 : ℤ)).toMonoidHom
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [fi]
  have hpj_prime : ∀ j : Fin 1, Prime (pj j) := fun j ↦ by fin_cases j; exact Int.prime_two
  have hpj_pair : Pairwise fun j₁ j₂ : Fin 1 ↦ ¬ Associated (pj j₁) (pj j₂) :=
    fun j₁ j₂ hne _ ↦ hne (Subsingleton.elim j₁ j₂)
  have he0 : bipartiteEdge fi pj 0 0 := ⟨2, by simp [fi, pj], by simp [fi, pj],
    fun i' hne ↦ by fin_cases i' <;> [exact absurd rfl hne; simp [fi, pj]]⟩
  have he1 : bipartiteEdge fi pj 0 1 := ⟨-1, by simp [fi, pj], by simp [fi, pj],
    fun i' hne ↦ by fin_cases i' <;> [simp [fi, pj]; exact absurd rfl hne]⟩
  have hconn : ∀ w : Fin 1 ⊕ Fin 2,
      Relation.ReflTransGen (bipartiteAdj fi pj) (Sum.inr ⟨0, by decide⟩) w := fun w ↦ by
    rcases w with j | i
    · fin_cases j; exact .single (Or.inr ⟨0, 0, rfl, rfl, he0⟩)
    · fin_cases i
      · exact .refl
      · exact .tail (.single (Or.inr ⟨0, 0, rfl, rfl, he0⟩)) (Or.inl ⟨0, 1, rfl, rfl, he1⟩)
  exact hasUniqueIrreducibleFactorization_pow_of_connected irreducible_ringChoose_X_two_intValued
    isImagePrimitive_ringChoose_two isReducedFraction_ringChoose_two
    (monic_X.mul (monic_X_sub_C 1)).isPrimitive (by decide)
    (by rw [Fin.prod_univ_two]; exact Associated.rfl)
    (by rw [Fin.prod_univ_one]; exact Associated.rfl)
    hfi_pair hpj_pair hfi_prime hpj_prime hconn 3

/-- Positive `(ℤ, ℚ)` benchmark witness: `Ring.choose (X : ℚ[X]) 2 = X * (X - 1) / 2` is an
absolutely irreducible atom in `intValued ℤ ℚ` by
`isAbsolutelyIrreducibleAtom_of_hasSquarefreeDenom_of_cube`. -/
theorem isAbsolutelyIrreducibleAtom_ringChoose_X_two :
    IsAbsolutelyIrreducibleAtom
      (⟨Ring.choose (X : ℚ[X]) 2, ringChoose_X_two_mem_intValued⟩ : intValued ℤ ℚ) :=
  isAbsolutelyIrreducibleAtom_of_hasSquarefreeDenom_of_cube irreducible_ringChoose_X_two_intValued
    hasSquarefreeDenom_ringChoose_two_rat hasUniqueIrreducibleFactorization_ringChoose_X_two_cube

/-- Negative sharpness benchmark witness on `(ℤ, ℚ)`: `C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3))` belongs
to `intValued ℤ ℚ`. -/
theorem half_X_mul_X_sq_add_three_mem_intValued :
    C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3)) ∈ intValued ℤ ℚ := by
  have hmem : C (algebraMap ℤ ℚ 2)⁻¹ * (X * (X ^ 2 + 3) : ℤ[X]).map (algebraMap ℤ ℚ) ∈
      intValued ℤ ℚ := by
    rw [C_inv_mul_map_mem_intValued_iff_forall_dvd (by decide : (2 : ℤ) ≠ 0)]
    intro a; rw [eval_mul, eval_X, eval_add, eval_pow, eval_X, eval_ofNat]
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * ((k + k) ^ 2 + 3), by ring⟩
    · exact ⟨(2 * k + 1) * (2 * k ^ 2 + 2 * k + 2), by ring⟩
  simpa using hmem

private lemma monic_X_sq_add_three : (X ^ 2 + 3 : ℤ[X]).Monic := by
  rw [← map_ofNat C 3]; exact monic_X_pow_add_C (3 : ℤ) (by decide)

private lemma natDegree_X_sq_add_three : (X ^ 2 + 3 : ℤ[X]).natDegree = 2 := by
  rw [← map_ofNat C 3, natDegree_X_pow_add_C]

private lemma irreducible_X_sq_add_three_rat : Irreducible (X ^ 2 + 3 : ℚ[X]) := by
  have hmonic : (X ^ 2 + 3 : ℚ[X]).Monic := by
    rw [← map_ofNat C 3]; exact monic_X_pow_add_C 3 (by decide)
  have hdeg2 : (X ^ 2 + 3 : ℚ[X]).natDegree = 2 := by rw [← map_ofNat C 3, natDegree_X_pow_add_C]
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun p q hpq ↦ ?_⟩
  by_contra hnot; rw [not_or] at hnot
  have hp0 : p ≠ 0 := fun h0 ↦ hmonic.ne_zero (by rw [h0, zero_mul] at hpq; exact hpq)
  have hq0 : q ≠ 0 := fun h0 ↦ hmonic.ne_zero (by rw [h0, mul_zero] at hpq; exact hpq)
  have hpos : ∀ {r : ℚ[X]}, r ≠ 0 → ¬ IsUnit r → 0 < r.natDegree := fun {r} hr0 hru ↦
    Nat.pos_of_ne_zero fun h0 ↦ hru ((eq_C_of_natDegree_eq_zero h0) ▸ isUnit_C.mpr
      (Ne.isUnit fun hc0 ↦ hr0 ((eq_C_of_natDegree_eq_zero h0).trans (hc0 ▸ C_0))))
  have hp_pos := hpos hp0 hnot.1; have hq_pos := hpos hq0 hnot.2
  have hsum : p.natDegree + q.natDegree = 2 := by rw [← natDegree_mul hp0 hq0, ← hpq, hdeg2]
  obtain ⟨a₁, a₀, hp⟩ := exists_eq_X_add_C_of_natDegree_le_one (show p.natDegree ≤ 1 by omega)
  have ha₁ : a₁ ≠ 0 := fun h0 ↦ by
    have : p.natDegree = 0 := by rw [hp, h0, C_0, zero_mul, zero_add, natDegree_C]
    omega
  have hev := congrArg (eval (-a₀ / a₁)) hpq
  have hp_root : p.eval (-a₀ / a₁) = 0 := by
    rw [hp, eval_add, eval_mul, eval_C, eval_X, eval_C]; field_simp; ring
  rw [eval_mul, hp_root, zero_mul, eval_add, eval_pow, eval_X, eval_ofNat] at hev
  nlinarith [sq_nonneg (-a₀ / a₁)]

private lemma prime_X_sq_add_three_int : Prime (X ^ 2 + 3 : ℤ[X]) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp <| by
    rw [show (X ^ 2 + 3 : ℤ[X]) = X ^ 2 + C 3 by simp,
      (monic_X_pow_add_C 3 (by decide)).irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
    simpa using irreducible_X_sq_add_three_rat

private lemma split_X_pow_mul_X_sq_add_three {a b : ℤ[X]} (m : ℕ) (ha_pos : 0 < a.natDegree)
    (hb_pos : 0 < b.natDegree) (hmul : Associated (a * b) (X ^ m * (X ^ 2 + 3))) :
    ∃ α₀ α₁ β₀ β₁ : ℕ, α₀ + β₀ = m ∧ α₁ + β₁ = 1 ∧
      Associated a (X ^ α₀ * (X ^ 2 + 3) ^ α₁) ∧ Associated b (X ^ β₀ * (X ^ 2 + 3) ^ β₁) ∧
      ¬ (α₀ = 0 ∧ α₁ = 0) ∧ ¬ (β₀ = 0 ∧ β₁ = 0) := by
  let fi : Fin 2 → ℤ[X] := ![X, X ^ 2 + 3]; let exp : Fin 2 → ℕ := ![m, 1]
  have hfi_prime : ∀ i : Fin 2, Prime (fi i) := fun i ↦ by
    fin_cases i
    · exact UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_X
    · exact prime_X_sq_add_three_int
  have hfi_pair : Pairwise fun i₁ i₂ : Fin 2 ↦ ¬ Associated (fi i₁) (fi i₂) := fun i₁ i₂ _ h ↦ by
    have hev := h.map (evalRingHom (0 : ℤ)).toMonoidHom
    fin_cases i₁ <;> fin_cases i₂ <;> first
      | exact absurd rfl ‹_›
      | (obtain ⟨u, hu⟩ := hev; simp only [fi, RingHom.toMonoidHom_eq_coe,
          MonoidHom.coe_ofClass, coe_evalRingHom] at hu
         rcases Int.isUnit_iff.mp u.isUnit with h1 | h1 <;> rw [h1] at hu <;> norm_num at hu)
  have hprod_eq : ∏ i : Fin 2, fi i ^ exp i = X ^ m * (X ^ 2 + 3) := by
    simp [fi, exp, Fin.prod_univ_two]
  obtain ⟨α, _, ha_assoc⟩ := exists_associated_prod_pow_of_dvd Finset.univ fi exp
    (fun i _ ↦ hfi_prime i) (hprod_eq ▸ (dvd_mul_right a b).trans hmul.dvd)
  obtain ⟨β, _, hb_assoc⟩ := exists_associated_prod_pow_of_dvd Finset.univ fi exp
    (fun i _ ↦ hfi_prime i) (hprod_eq ▸ (dvd_mul_left b a).trans hmul.dvd)
  have hmul_pow : ∏ i : Fin 2, fi i ^ (α i + β i) =
      (∏ i : Fin 2, fi i ^ α i) * (∏ i : Fin 2, fi i ^ β i) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ pow_add _ _ _
  have hsum_exp := eq_of_associated_prod_pow (fun i _ ↦ hfi_prime i)
    (fun _ _ _ _ hne ↦ hfi_pair hne)
    ((hmul_pow ▸ ha_assoc.symm.mul_mul hb_assoc.symm).trans (hprod_eq ▸ hmul))
  refine ⟨α 0, α 1, β 0, β 1, hsum_exp 0 (Finset.mem_univ 0), hsum_exp 1 (Finset.mem_univ 1),
    by simpa [fi, Fin.prod_univ_two] using ha_assoc,
    by simpa [fi, Fin.prod_univ_two] using hb_assoc,
    fun ⟨h0, h1⟩ ↦ ha_pos.ne' (natDegree_eq_zero_of_isUnit
      (associated_one_iff_isUnit.mp (by simpa [fi, h0, h1] using ha_assoc))),
    fun ⟨h0, h1⟩ ↦ hb_pos.ne' (natDegree_eq_zero_of_isUnit
      (associated_one_iff_isUnit.mp (by simpa [fi, h0, h1] using hb_assoc)))⟩

private lemma isImagePrimitive_half_X_mul_X_sq_add_three :
    IsImagePrimitive (⟨C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3)),
      half_X_mul_X_sq_add_three_mem_intValued⟩ : intValued ℤ ℚ) := by
  let F₂ : intValued ℤ ℚ :=
    ⟨C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3)), half_X_mul_X_sq_add_three_mem_intValued⟩
  have hev1 := intValuedEvalAlgHom_eq_of_eval (F := F₂) (a := 1) (k := 2)
    (by change (C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3))).eval (algebraMap ℤ ℚ 1) = algebraMap ℤ ℚ 2
        norm_num)
  have hev2 := intValuedEvalAlgHom_eq_of_eval (F := F₂) (a := 2) (k := 7)
    (by change (C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3))).eval (algebraMap ℤ ℚ 2) = algebraMap ℤ ℚ 7
        norm_num)
  have h1mem := eval_mem_fixedDivisor F₂ 1; have h2mem := eval_mem_fixedDivisor F₂ 2
  rw [hev1] at h1mem; rw [hev2] at h2mem
  rw [isImagePrimitive_iff, Ideal.eq_top_iff_one, show (1 : ℤ) = 7 - 3 * 2 by decide]
  exact (fixedDivisor F₂).sub_mem h2mem ((fixedDivisor F₂).mul_mem_left 3 h1mem)

private lemma isReducedFraction_half_X_mul_X_sq_add_three :
    IsReducedFraction (X * (X ^ 2 + 3) : ℤ[X]) 2
      ((⟨C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3)),
        half_X_mul_X_sq_add_three_mem_intValued⟩ : intValued ℤ ℚ) : ℚ[X]) := by
  change IsReducedFraction (X * (X ^ 2 + 3) : ℤ[X]) 2 (C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3)))
  rw [show C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3) : ℚ[X]) =
    C (algebraMap ℤ ℚ 2)⁻¹ * (X * (X ^ 2 + 3) : ℤ[X]).map (algebraMap ℤ ℚ) by simp]
  exact IsReducedFraction.of_isPrimitive
    (monic_X.mul monic_X_sq_add_three).isPrimitive (by decide)

private lemma false_of_assoc_X_or_X_sq_add_three {p : ℤ[X]} {d : ℤ}
    (hp_mem : ∀ a : ℤ, d ∣ p.eval a) (hd : 2 ∣ d)
    (hp : Associated p (X : ℤ[X]) ∨ Associated p (X ^ 2 + 3 : ℤ[X])) : False := by
  rcases hp with hpX | hpQ
  · have h2 : (2 : ℤ) ∣ 1 := hd.trans ((hp_mem 1).trans
      (by simpa using (hpX.map (evalRingHom (1 : ℤ)).toMonoidHom).dvd))
    omega
  · have h2 : (2 : ℤ) ∣ 3 := hd.trans ((hp_mem 0).trans
      (by simpa using (hpQ.map (evalRingHom (0 : ℤ)).toMonoidHom).dvd))
    omega

/-- Negative sharpness benchmark witness on `(ℤ, ℚ)`: `C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3))` is
irreducible in `intValued ℤ ℚ`. -/
theorem irreducible_half_X_mul_X_sq_add_three :
    Irreducible (⟨C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3)),
      half_X_mul_X_sq_add_three_mem_intValued⟩ : intValued ℤ ℚ) := by
  let F₂ : intValued ℤ ℚ :=
    ⟨C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3)), half_X_mul_X_sq_add_three_mem_intValued⟩
  change Irreducible F₂; have hred := isReducedFraction_half_X_mul_X_sq_add_three
  have hdeg3 : (F₂ : ℚ[X]).natDegree = 3 := by
    rw [hred.natDegree_eq, natDegree_mul X_ne_zero monic_X_sq_add_three.ne_zero, natDegree_X,
      natDegree_X_sq_add_three]
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit_intValued hu; omega, fun G H hGH ↦ ?_⟩
  by_contra hnot; rw [not_or] at hnot
  obtain ⟨g, dG, h, dH, hGred, hHred, hg_pos, hh_pos, hd_assoc, hgh_assoc⟩ :=
    reducedFraction_mul_split isImagePrimitive_half_X_mul_X_sq_add_three hred hGH hnot.1 hnot.2
  obtain ⟨α₀, α₁, β₀, β₁, hs0, hs1, hga, hhb, hnz_a, hnz_b⟩ :=
    split_X_pow_mul_X_sq_add_three 1 hg_pos hh_pos (by simpa using hgh_assoc)
  have hG_eval :=
      (C_inv_mul_map_mem_intValued_iff_forall_dvd hGred.ne_zero).mp (hGred.eq ▸ G.property)
  have hH_eval :=
      (C_inv_mul_map_mem_intValued_iff_forall_dvd hHred.ne_zero).mp (hHred.eq ▸ H.property)
  have hcases : (Associated g X ∧ Associated h (X ^ 2 + 3)) ∨
      (Associated g (X ^ 2 + 3) ∧ Associated h X) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : α₀ ≤ 1) with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : α₁ ≤ 1) with rfl | rfl
    · exact absurd ⟨rfl, rfl⟩ hnz_a
    · exact Or.inr ⟨by simpa using hga,
        by simpa [show β₀ = 1 by omega, show β₁ = 0 by omega] using hhb⟩
    · exact Or.inl ⟨by simpa using hga,
        by simpa [show β₀ = 0 by omega, show β₁ = 1 by omega] using hhb⟩
    · exact absurd ⟨by omega, by omega⟩ hnz_b
  rcases Int.prime_two.dvd_or_dvd hd_assoc.symm.dvd with h2G | h2H
  · rcases hcases with ⟨hgX, _⟩ | ⟨hgQ, _⟩ <;>
      exact false_of_assoc_X_or_X_sq_add_three hG_eval h2G (by simp [*])
  · rcases hcases with ⟨_, hhQ⟩ | ⟨_, hhX⟩ <;>
      exact false_of_assoc_X_or_X_sq_add_three hH_eval h2H (by simp [*])

/-- Negative sharpness benchmark witness on `(ℤ, ℚ)`: `C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3))` has
squarefree denominator `2` over `ℤ`. -/
theorem hasSquarefreeDenom_half_X_mul_X_sq_add_three :
    HasSquarefreeDenom ℤ (C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3))) :=
  ⟨X * (X ^ 2 + 3), 2, isReducedFraction_half_X_mul_X_sq_add_three,
    Int.prime_two.irreducible.squarefree⟩

private lemma quarter_X_sq_mul_X_sq_add_three_mem_intValued :
    C (4⁻¹ : ℚ) * (X ^ 2 * (X ^ 2 + 3)) ∈ intValued ℤ ℚ := by
  have hmem : C (algebraMap ℤ ℚ 4)⁻¹ * (X ^ 2 * (X ^ 2 + 3) : ℤ[X]).map (algebraMap ℤ ℚ) ∈
      intValued ℤ ℚ := by
    rw [C_inv_mul_map_mem_intValued_iff_forall_dvd (by decide : (4 : ℤ) ≠ 0)]
    intro a; rw [eval_mul, eval_pow, eval_X, eval_add, eval_pow, eval_X, eval_ofNat]
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k ^ 2 * ((k + k) ^ 2 + 3), by ring⟩
    · exact ⟨(2 * k + 1) ^ 2 * (k ^ 2 + k + 1), by ring⟩
  simpa using hmem

private lemma irreducible_quarter_X_sq_mul_X_sq_add_three :
    Irreducible (⟨C (4⁻¹ : ℚ) * (X ^ 2 * (X ^ 2 + 3)),
      quarter_X_sq_mul_X_sq_add_three_mem_intValued⟩ : intValued ℤ ℚ) := by
  let G₁ : intValued ℤ ℚ :=
    ⟨C (4⁻¹ : ℚ) * (X ^ 2 * (X ^ 2 + 3)), quarter_X_sq_mul_X_sq_add_three_mem_intValued⟩
  change Irreducible G₁
  have hred : IsReducedFraction (X ^ 2 * (X ^ 2 + 3) : ℤ[X]) 4 (G₁ : ℚ[X]) := by
    rw [show (G₁ : ℚ[X]) =
      C (algebraMap ℤ ℚ 4)⁻¹ * (X ^ 2 * (X ^ 2 + 3) : ℤ[X]).map (algebraMap ℤ ℚ) by simp [G₁]]
    exact IsReducedFraction.of_isPrimitive
      ((monic_X.pow 2).mul monic_X_sq_add_three).isPrimitive (by decide)
  have himg : IsImagePrimitive G₁ := by
    have hev1 := intValuedEvalAlgHom_eq_of_eval (F := G₁) (a := 1) (k := 1)
      (by change (C (4⁻¹ : ℚ) * (X ^ 2 * (X ^ 2 + 3))).eval (algebraMap ℤ ℚ 1) = algebraMap ℤ ℚ 1
          norm_num)
    rw [isImagePrimitive_iff, Ideal.eq_top_iff_one, ← hev1]; exact eval_mem_fixedDivisor G₁ 1
  have hdeg4 : (G₁ : ℚ[X]).natDegree = 4 := by
    rw [hred.natDegree_eq, natDegree_mul (pow_ne_zero 2 X_ne_zero) monic_X_sq_add_three.ne_zero,
      natDegree_pow, natDegree_X, natDegree_X_sq_add_three]
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit_intValued hu; omega, fun A B hAB ↦ ?_⟩
  by_contra hnot; rw [not_or] at hnot
  obtain ⟨a, dA, b, dB, hAred, hBred, ha_pos, hb_pos, hd_assoc, hab_assoc⟩ :=
    reducedFraction_mul_split himg hred hAB hnot.1 hnot.2
  obtain ⟨α₀, α₁, β₀, β₁, hs0, hs1, haa, hbb, hnz_a, hnz_b⟩ :=
    split_X_pow_mul_X_sq_add_three 2 ha_pos hb_pos hab_assoc
  have hA_eval :=
      (C_inv_mul_map_mem_intValued_iff_forall_dvd hAred.ne_zero).mp (hAred.eq ▸ A.property)
  have hB_eval :=
      (C_inv_mul_map_mem_intValued_iff_forall_dvd hBred.ne_zero).mp (hBred.eq ▸ B.property)
  have hfail4 : ∀ {p₁ p₂ : ℤ[X]} {d₁ d₂ : ℤ}, (∀ x : ℤ, d₁ ∣ p₁.eval x) →
      (∀ x : ℤ, d₂ ∣ p₂.eval x) → Associated (d₁ * d₂) 4 → (∃ e : ℕ, Associated p₁ (X ^ e)) →
      (Associated p₂ (X ^ 2 + 3) ∨ Associated p₂ (X * (X ^ 2 + 3))) → False := by
    intro p₁ p₂ d₁ d₂ hp₁ hp₂ hd4 ⟨e, hp₁X⟩ hp₂Q
    have hd₁_unit : IsUnit d₁ := isUnit_of_dvd_unit (hp₁ 1)
      ((hp₁X.map (evalRingHom (1 : ℤ)).toMonoidHom).symm.isUnit_iff.mp (by simp))
    have h4_dvd_d₂ : (4 : ℤ) ∣ d₂ := by
      obtain ⟨k, hk⟩ := hd4.symm.dvd
      rcases Int.isUnit_iff.mp hd₁_unit with rfl | rfl
      · exact ⟨k, by omega⟩
      · exact ⟨-k, by omega⟩
    rcases hp₂Q with hpQ | hpXQ
    · have := h4_dvd_d₂.trans ((hp₂ 0).trans
        (by simpa using (hpQ.map (evalRingHom (0 : ℤ)).toMonoidHom).dvd))
      omega
    · have := h4_dvd_d₂.trans ((hp₂ 2).trans
        (by simpa using (hpXQ.map (evalRingHom (2 : ℤ)).toMonoidHom).dvd))
      omega
  have hα0_le : α₀ ≤ 2 := by omega
  have hα1_le : α₁ ≤ 1 := by omega
  interval_cases α₀ <;> interval_cases α₁
  · exact absurd ⟨rfl, rfl⟩ hnz_a
  · exact hfail4 hB_eval hA_eval (mul_comm dA dB ▸ hd_assoc)
      ⟨2, by simpa [show β₀ = 2 by omega, show β₁ = 0 by omega] using hbb⟩
      (Or.inl (by simpa using haa))
  · exact hfail4 hA_eval hB_eval hd_assoc ⟨1, by simpa using haa⟩
      (Or.inr (by simpa [show β₀ = 1 by omega, show β₁ = 1 by omega] using hbb))
  · exact hfail4 hB_eval hA_eval (mul_comm dA dB ▸ hd_assoc)
      ⟨1, by simpa [show β₀ = 1 by omega, show β₁ = 0 by omega] using hbb⟩
      (Or.inr (by simpa using haa))
  · exact hfail4 hA_eval hB_eval hd_assoc ⟨2, by simpa using haa⟩
      (Or.inl (by simpa [show β₀ = 0 by omega, show β₁ = 1 by omega] using hbb))
  · exact absurd ⟨by omega, by omega⟩ hnz_b

private lemma irreducible_X_sq_add_three_intValued :
    Irreducible (toIntValuedAlgHom ℤ ℚ (X ^ 2 + 3)) := by
  let G₂ : intValued ℤ ℚ := toIntValuedAlgHom ℤ ℚ (X ^ 2 + 3)
  have himg : IsImagePrimitive G₂ := by
    have hev0 := intValuedEvalAlgHom_eq_of_eval (F := G₂) (a := 0) (k := 3) (by simp [G₂])
    have hev1 := intValuedEvalAlgHom_eq_of_eval (F := G₂) (a := 1) (k := 4)
      (by dsimp only [G₂]; rw [coe_toIntValuedAlgHom, eval_map, eval₂_add, eval₂_pow, eval₂_X,
        eval₂_ofNat]; norm_num)
    have h0mem := eval_mem_fixedDivisor G₂ 0; have h1mem := eval_mem_fixedDivisor G₂ 1
    rw [hev0] at h0mem; rw [hev1] at h1mem
    rw [isImagePrimitive_iff, Ideal.eq_top_iff_one, show (1 : ℤ) = 4 - 3 by decide]
    exact (fixedDivisor G₂).sub_mem h1mem h0mem
  exact irreducible_of_isImagePrimitive_of_irreducible_map himg
    (by simpa [G₂] using irreducible_X_sq_add_three_rat)

private lemma G₁_mul_G₂_eq_F₂_sq :
    (⟨C (4⁻¹ : ℚ) * (X ^ 2 * (X ^ 2 + 3)),
      quarter_X_sq_mul_X_sq_add_three_mem_intValued⟩ : intValued ℤ ℚ) *
      toIntValuedAlgHom ℤ ℚ (X ^ 2 + 3) =
    (⟨C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3)), half_X_mul_X_sq_add_three_mem_intValued⟩ :
      intValued ℤ ℚ) ^ 2 := by
  apply Subtype.ext
  change (C (4⁻¹ : ℚ) * (X ^ 2 * (X ^ 2 + 3))) * (X ^ 2 + 3 : ℤ[X]).map (algebraMap ℤ ℚ) =
    (C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3))) ^ 2
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    show (3 : ℤ[X]) = C 3 from rfl, map_C, eq_intCast, Int.cast_ofNat, map_ofNat C 3]
  have hhalf : (C (2⁻¹ : ℚ)) ^ 2 = C (4⁻¹ : ℚ) := by rw [← C_pow]; norm_num
  rw [mul_pow, hhalf]; ring

private lemma not_associated_G₂_F₂ :
    ¬ Associated (toIntValuedAlgHom ℤ ℚ (X ^ 2 + 3))
      (⟨C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3)),
        half_X_mul_X_sq_add_three_mem_intValued⟩ : intValued ℤ ℚ) := fun hassoc ↦ by
  have hdeg := natDegree_eq_of_associated_intValued hassoc
  rw [coe_toIntValuedAlgHom, natDegree_map_eq_of_injective Int.cast_injective,
    natDegree_X_sq_add_three, isReducedFraction_half_X_mul_X_sq_add_three.natDegree_eq,
    natDegree_mul X_ne_zero monic_X_sq_add_three.ne_zero, natDegree_X, natDegree_X_sq_add_three]
    at hdeg
  omega

private lemma not_hasUniqueIrreducibleFactorization_of_split {M : Type*} [CommMonoid M]
    {F G₁ G₂ : M} (hF : Irreducible F) (hG₁ : Irreducible G₁) (hG₂ : Irreducible G₂)
    (hprod : G₁ * G₂ = F ^ 2) (hne : ¬ Associated G₂ F) :
    ¬ HasUniqueIrreducibleFactorization (F ^ 2) ∧ ¬ HasUniqueIrreducibleFactorization (F ^ 3) := by
  have hrep : ∀ k : ℕ, IsIrreducibleFactorization (F ^ k) (Multiset.replicate k F) := fun k ↦
    ⟨fun _ hq ↦ (Multiset.mem_replicate.mp hq).2 ▸ hF, by rw [Multiset.prod_replicate]⟩
  refine ⟨fun huniq ↦ ?_, fun huniq ↦ ?_⟩
  · have hL1 : IsIrreducibleFactorization (F ^ 2) {G₁, G₂} :=
      ⟨fun _ hq ↦ (Multiset.mem_cons.mp hq).elim (· ▸ hG₁)
        fun hq' ↦ (Multiset.mem_singleton.mp hq') ▸ hG₂,
       by rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, hprod]⟩
    obtain ⟨y, hy, hG₂y⟩ := Multiset.exists_mem_of_rel_of_mem (huniq.rel_associated hL1 (hrep 2))
      (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self G₂))
    exact hne ((Multiset.mem_replicate.mp hy).2 ▸ hG₂y)
  · have hL1 : IsIrreducibleFactorization (F ^ 3) {F, G₁, G₂} :=
      ⟨fun _ hq ↦ (Multiset.mem_cons.mp hq).elim (· ▸ hF) fun hq' ↦
        (Multiset.mem_cons.mp hq').elim (· ▸ hG₁) fun hq'' ↦ (Multiset.mem_singleton.mp hq'') ▸ hG₂,
       by rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.insert_eq_cons,
            Multiset.prod_cons, Multiset.prod_singleton, hprod, ← pow_succ']⟩
    obtain ⟨y, hy, hG₂y⟩ := Multiset.exists_mem_of_rel_of_mem (huniq.rel_associated hL1 (hrep 3))
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self G₂)))
    exact hne ((Multiset.mem_replicate.mp hy).2 ▸ hG₂y)

/-- Negative sharpness benchmark witness on `(ℤ, ℚ)`: `(C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3))) ^ 2`
does not have a unique irreducible factorization in `intValued ℤ ℚ`. -/
theorem not_hasUniqueIrreducibleFactorization_half_X_mul_X_sq_add_three_sq :
    ¬ HasUniqueIrreducibleFactorization ((⟨C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3)),
        half_X_mul_X_sq_add_three_mem_intValued⟩ : intValued ℤ ℚ) ^ 2) :=
  (not_hasUniqueIrreducibleFactorization_of_split irreducible_half_X_mul_X_sq_add_three
    irreducible_quarter_X_sq_mul_X_sq_add_three irreducible_X_sq_add_three_intValued
    G₁_mul_G₂_eq_F₂_sq not_associated_G₂_F₂).1

/-- Negative sharpness benchmark witness on `(ℤ, ℚ)`: `(C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3))) ^ 3`
does not have a unique irreducible factorization in `intValued ℤ ℚ`. -/
theorem not_hasUniqueIrreducibleFactorization_half_X_mul_X_sq_add_three_cube :
    ¬ HasUniqueIrreducibleFactorization ((⟨C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3)),
        half_X_mul_X_sq_add_three_mem_intValued⟩ : intValued ℤ ℚ) ^ 3) :=
  (not_hasUniqueIrreducibleFactorization_of_split irreducible_half_X_mul_X_sq_add_three
    irreducible_quarter_X_sq_mul_X_sq_add_three irreducible_X_sq_add_three_intValued
    G₁_mul_G₂_eq_F₂_sq not_associated_G₂_F₂).2

/-- Negative sharpness benchmark witness on `(ℤ, ℚ)`: `C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3))` is
irreducible with squarefree denominator `2`, yet is not an absolutely irreducible atom. -/
theorem not_isAbsolutelyIrreducibleAtom_half_X_mul_X_sq_add_three :
    ¬ IsAbsolutelyIrreducibleAtom (⟨C (2⁻¹ : ℚ) * (X * (X ^ 2 + 3)),
        half_X_mul_X_sq_add_three_mem_intValued⟩ : intValued ℤ ℚ) :=
  fun h ↦ not_hasUniqueIrreducibleFactorization_half_X_mul_X_sq_add_three_cube
    (h.hasUniqueIrreducibleFactorization_pow 3)

end ConcreteWitnesses

end Polynomial
