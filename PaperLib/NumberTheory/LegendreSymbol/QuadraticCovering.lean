/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Quadratic Residue Covering Sets Modulo Almost All Primes

This module proves the Filaseta--Richman characterization of finite sets of nonzero integers that
contain at least one quadratic residue modulo every prime not dividing their product: a finite
family `a : ι → ℤ` of nonzero integers contains a square modulo every prime `p` not dividing
`∏ i, a i` if and only if some odd-cardinality subfamily has a square product in `ℤ`.

## Main results

* `ZMod.exists_isSquare_mod_prime_iff_exists_odd_card_isSquare_prod`: Filaseta--Richman
  characterization for finite indexed families `a : ι → ℤ`.
* `ZMod.exists_isSquare_mod_prime_finset_iff_exists_odd_card_isSquare_prod`: `Finset`-indexed
  version of the characterization.
* `ZMod.exists_isSquare_mod_prime_mul_triple`: classical `{a, b, a * b}` covering triple
  corollary for primes not dividing `a * b * (a * b)`.
* `ZMod.exists_prime_not_isSquare_two_three`: sharpness witness `{2, 3}`, showing that some
  prime `p ∉ {2, 3}` has neither `2` nor `3` as a quadratic residue modulo `p`.

## References

* M. Filaseta and D. R. Richman, *Sets Which Contain a Quadratic Residue Modulo $p$ for Almost All
  $p$*, *Math. J. Okayama Univ.* (1989), doi:10.18926/mjou/33242.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics
  138, Springer, 1993, doi:10.1007/978-3-662-02945-9.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics 84, Springer, 1990, doi:10.1007/978-1-4757-2103-4.
* F. Lemmermeyer, *Reciprocity Laws*, Springer Monographs in Mathematics, Springer, 2000,
  doi:10.1007/978-3-662-12893-0.
* Bhawesh Mishra, *Polynomials Consisting of Quadratic Factors with Roots Modulo Any Positive
  Integer*, arXiv:2102.08379 (2021) (source licensed under CC BY 4.0).

## Tags

quadratic residue, Legendre symbol, covering set, quadratic reciprocity
-/

public section

namespace ZMod

/-! ### Sign-and-valuation vectors over `F₂` -/

section SignValVec

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private def signValVec (P : Finset ℕ) (x : ℤ) : (Fin 2 ⊕ P) → ZMod 2
  | Sum.inl 0 => if x < 0 then 1 else 0
  | Sum.inl 1 => (x.natAbs.factorization 2 : ZMod 2)
  | Sum.inr q => (x.natAbs.factorization q.val : ZMod 2)

private lemma signValVec_one (P : Finset ℕ) : signValVec P 1 = 0 := by
  ext idx
  rcases idx with i | q
  · fin_cases i <;> simp [signValVec]
  · simp [signValVec]

private lemma signValVec_mul (P : Finset ℕ) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    signValVec P (x * y) = signValVec P x + signValVec P y := by
  ext idx
  rcases idx with i | q
  · fin_cases i
    · simp only [signValVec, Pi.add_apply]
      rcases lt_or_gt_of_ne hx with hx0 | hx0 <;>
        rcases lt_or_gt_of_ne hy with hy0 | hy0 <;>
        split_ifs <;> first | decide | (exfalso; nlinarith)
    · simp only [signValVec, Pi.add_apply, Int.natAbs_mul]
      rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hx) (Int.natAbs_ne_zero.mpr hy)]
      simp [Nat.cast_add]
  · simp only [signValVec, Pi.add_apply, Int.natAbs_mul]
    rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hx) (Int.natAbs_ne_zero.mpr hy)]
    simp [Nat.cast_add]

private lemma signValVec_prod {ι : Type*} (P : Finset ℕ) (a : ι → ℤ) (ha : ∀ i, a i ≠ 0)
    (T : Finset ι) :
    signValVec P (∏ j ∈ T, a j) = ∑ j ∈ T, signValVec P (a j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [signValVec_one]
  | @insert j T hj ih =>
    have hprod_ne : ∏ k ∈ T, a k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ ha k
    rw [Finset.prod_insert hj, Finset.sum_insert hj, signValVec_mul P (ha j) hprod_ne, ih]

private lemma signValVec_eval {P : Finset ℕ}
    (ψ : ((Fin 2 ⊕ P) → ZMod 2) →ₗ[ZMod 2] ZMod 2) (v : (Fin 2 ⊕ P) → ZMod 2) :
    ψ v =
      v (Sum.inl 0) * ψ (Pi.single (Sum.inl 0) 1) +
        v (Sum.inl 1) * ψ (Pi.single (Sum.inl 1) 1) +
        ∑ q : P, v (Sum.inr q) * ψ (Pi.single (Sum.inr q) 1) := by
  classical
  have hv : v = ∑ k : Fin 2 ⊕ P, v k • Pi.single k (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [smul_eq_mul, add_assoc]

private lemma isSquare_prod_of_signValVec_eq_zero {ι : Type*} [Fintype ι] (a : ι → ℤ)
    (ha : ∀ i, a i ≠ 0) {T : Finset ι}
    (h0 : signValVec ((∏ i : ι, a i).natAbs.primeFactors.erase 2) (∏ j ∈ T, a j) = 0) :
    IsSquare (∏ j ∈ T, a j) := by
  classical
  set N : ℕ := (∏ i : ι, a i).natAbs
  set P : Finset ℕ := N.primeFactors.erase 2
  set m : ℤ := ∏ j ∈ T, a j
  have hm_nonneg : 0 ≤ m := by
    by_contra hm_neg
    have hfst := congrFun h0 (Sum.inl 0)
    simp [signValVec, lt_of_not_ge hm_neg] at hfst
  have hm_dvd_N : m.natAbs ∣ N :=
    Int.natAbs_dvd_natAbs.mpr
      (Finset.prod_dvd_prod_of_subset T Finset.univ a (Finset.subset_univ T))
  have hN_ne : N ≠ 0 := Int.natAbs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i)
  have hm_sq_nat : IsSquare m.natAbs := by
    rw [Nat.isSquare_iff_even_factorization]
    intro q hq
    by_cases hqm : q ∣ m.natAbs
    · have hqN : q ∣ N := hqm.trans hm_dvd_N
      by_cases hq2 : q = 2
      · subst hq2
        have h1 := congrFun h0 (Sum.inl 1)
        simp only [signValVec, Pi.zero_apply] at h1
        exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp h1)
      · have hqP : q ∈ P :=
          Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqN, hN_ne⟩⟩
        have hq0 := congrFun h0 (Sum.inr ⟨q, hqP⟩)
        simp only [signValVec, Pi.zero_apply] at hq0
        exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp hq0)
    · rw [Nat.factorization_eq_zero_of_not_dvd hqm]
      exact Even.zero
  rcases hm_sq_nat with ⟨k, hk⟩
  refine ⟨(k : ℤ), ?_⟩
  rw [← Int.natAbs_of_nonneg hm_nonneg, hk]
  push_cast
  rfl

private lemma not_mem_span_one_zero {ι : Type*} [Fintype ι] (a : ι → ℤ) (ha : ∀ i, a i ≠ 0)
    (hno : ¬ ∃ T : Finset ι, Odd T.card ∧ IsSquare (∏ j ∈ T, a j)) :
    ((1 : ZMod 2), (0 : (Fin 2 ⊕ ((∏ i : ι, a i).natAbs.primeFactors.erase 2)) → ZMod 2)) ∉
      Submodule.span (ZMod 2)
        (Set.range (fun i : ι ↦
          ((1 : ZMod 2), signValVec ((∏ i : ι, a i).natAbs.primeFactors.erase 2) (a i)))) := by
  classical
  set P : Finset ℕ := (∏ i : ι, a i).natAbs.primeFactors.erase 2
  intro hmem
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  let T : Finset ι := Finset.univ.filter (fun i ↦ c i = 1)
  have hsum_eq : ∑ i ∈ T, ((1 : ZMod 2), signValVec P (a i)) = ((1 : ZMod 2), 0) := by
    rw [← hc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases zmod2_eq_zero_or_one (c i) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcard_mod : (T.card : ZMod 2) = (1 : ℕ) := by
    have h := congrArg Prod.fst hsum_eq
    simpa [Prod.fst_sum] using h
  have hTodd : Odd T.card := Nat.odd_iff.mpr ((ZMod.natCast_eq_natCast_iff T.card 1 2).mp hcard_mod)
  have hsnd : ∑ i ∈ T, signValVec P (a i) = 0 := by
    have h := congrArg Prod.snd hsum_eq
    simpa [Prod.snd_sum] using h
  have hvec0 : signValVec P (∏ j ∈ T, a j) = 0 := by rw [signValVec_prod P a ha T, hsnd]
  exact hno ⟨T, hTodd, isSquare_prod_of_signValVec_eq_zero a ha hvec0⟩

private lemma exists_linearMap_signValVec_eq_one {ι : Type*} [Fintype ι] (a : ι → ℤ)
    (ha : ∀ i, a i ≠ 0) (hno : ¬ ∃ T : Finset ι, Odd T.card ∧ IsSquare (∏ j ∈ T, a j)) :
    ∃ ψ : ((Fin 2 ⊕ ((∏ i : ι, a i).natAbs.primeFactors.erase 2)) → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ∀ i : ι, ψ (signValVec ((∏ i : ι, a i).natAbs.primeFactors.erase 2) (a i)) = 1 := by
  set P : Finset ℕ := (∏ i : ι, a i).natAbs.primeFactors.erase 2
  let E := (Fin 2 ⊕ P) → ZMod 2
  let W : Submodule (ZMod 2) (ZMod 2 × E) :=
    Submodule.span (ZMod 2) (Set.range (fun i : ι ↦ ((1 : ZMod 2), signValVec P (a i))))
  have hnot : ((1 : ZMod 2), (0 : E)) ∉ W := not_mem_span_one_zero a ha hno
  obtain ⟨f, hf10_ne, hW⟩ := Submodule.exists_le_ker_of_notMem hnot
  have hf10 : f (1, 0) = 1 := (zmod2_eq_zero_or_one (f (1, 0))).resolve_left hf10_ne
  let ψ : E →ₗ[ZMod 2] ZMod 2 := f.comp (LinearMap.inr (ZMod 2) (ZMod 2) E)
  refine ⟨ψ, fun i ↦ ?_⟩
  have hfi : f (1, signValVec P (a i)) = 0 := hW (Submodule.subset_span ⟨i, rfl⟩)
  have hsplit : ((1 : ZMod 2), signValVec P (a i)) =
      ((1 : ZMod 2), (0 : E)) + ((0 : ZMod 2), signValVec P (a i)) := by ext <;> simp
  rw [hsplit, map_add, hf10] at hfi
  change (1 : ZMod 2) + ψ (signValVec P (a i)) = 0 at hfi
  exact (zmod2_eq_zero_or_one _).resolve_left fun h0 ↦ by
    rw [h0, add_zero] at hfi
    exact one_ne_zero hfi

end SignValVec

/-! ### Legendre-symbol realization via CRT and primes in arithmetic progressions -/

section PrimeRealization

private def zmod2Sign (z : ZMod 2) : ℤ := if z = 1 then -1 else 1

private lemma zmod2Sign_zero : zmod2Sign 0 = 1 := by decide

private lemma zmod2Sign_one : zmod2Sign 1 = -1 := by decide

private lemma zmod2Sign_add (x y : ZMod 2) :
    zmod2Sign (x + y) = zmod2Sign x * zmod2Sign y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma zmod2Sign_mul_natCast (n : ℕ) (x : ZMod 2) :
    zmod2Sign ((n : ZMod 2) * x) = (zmod2Sign x) ^ n := by
  induction n with
  | zero => simp [zmod2Sign_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, zmod2Sign_add, ih, pow_succ]

private lemma zmod2Sign_sum {α : Type*} (s : Finset α) (g : α → ZMod 2) :
    zmod2Sign (∑ i ∈ s, g i) = ∏ i ∈ s, zmod2Sign (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmod2Sign_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zmod2Sign_add, ih]

private def modEightTarget (eNeg eTwo : ZMod 2) : ℕ :=
  if eNeg = 0 then (if eTwo = 0 then 1 else 5) else (if eTwo = 0 then 7 else 3)

private lemma modEightTarget_coprime (eNeg eTwo : ZMod 2) :
    (modEightTarget eNeg eTwo).Coprime 8 := by
  fin_cases eNeg <;> fin_cases eTwo <;> decide

private lemma legendreSym_neg_one_of_modEq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {eNeg eTwo : ZMod 2} (hmod : p ≡ modEightTarget eNeg eTwo [MOD 8]) :
    legendreSym p (-1) = zmod2Sign eNeg := by
  have hp4 : p % 4 = modEightTarget eNeg eTwo % 4 := by
    have h8 : p % 8 = modEightTarget eNeg eTwo % 8 := hmod
    omega
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_mod_four, hp4]
  fin_cases eNeg <;> fin_cases eTwo <;> decide

private lemma legendreSym_two_of_modEq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    {eNeg eTwo : ZMod 2} (hmod : p ≡ modEightTarget eNeg eTwo [MOD 8]) :
    legendreSym p 2 = zmod2Sign eTwo := by
  have hp8 : p % 8 = modEightTarget eNeg eTwo % 8 := hmod
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_mod_eight, hp8]
  fin_cases eNeg <;> fin_cases eTwo <;> decide

private lemma exists_coprime_legendreSym_eq (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ rq : ℕ, rq.Coprime q ∧ ∀ [Fact q.Prime], legendreSym q rq = s := by
  have : Fact q.Prime := ⟨hq⟩
  rcases hs with rfl | rfl
  · exact ⟨1, Nat.coprime_one_left q, fun {_} ↦ legendreSym.at_one q⟩
  · have hchar : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n q]; exact hq2
    obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod q) hchar
    have hu0 : u ≠ 0 := fun h0 ↦ hu ⟨0, by simp [h0]⟩
    have hndvd : ¬ q ∣ u.val := Nat.not_dvd_of_pos_of_lt (ZMod.val_pos.mpr hu0) (ZMod.val_lt u)
    refine ⟨u.val, (hq.coprime_iff_not_dvd.mpr hndvd).symm, fun {_} ↦ ?_⟩
    rw [legendreSym.eq_neg_one_iff q]
    simpa [ZMod.natCast_zmod_val] using hu

private lemma int_eq_sign_mul_two_pow_mul_prod {N : ℕ} (hN : N ≠ 0) {x : ℤ}
    (hx : x ≠ 0) (hxN : x.natAbs ∣ N) :
    x = (if x < 0 then (-1 : ℤ) else 1) * (2 : ℤ) ^ (x.natAbs.factorization 2) *
      ∏ q ∈ N.primeFactors.erase 2, (q : ℤ) ^ (x.natAbs.factorization q) := by
  classical
  set P : Finset ℕ := N.primeFactors.erase 2
  have hx_ne : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hsub : x.natAbs.primeFactors ⊆ insert 2 P := by
    intro q hq
    have hqN : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans hxN, hN⟩
    by_cases hq2 : q = 2
    · subst hq2; exact Finset.mem_insert_self 2 P
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hq2, hqN⟩)
  have hprod_pf :
      ∏ q ∈ x.natAbs.primeFactors, q ^ (x.natAbs.factorization q) = x.natAbs := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hx_ne
  have h2notP : 2 ∉ P := Finset.notMem_erase 2 N.primeFactors
  have hnat : 2 ^ (x.natAbs.factorization 2) *
      ∏ q ∈ P, q ^ (x.natAbs.factorization q) = x.natAbs := by
    calc
      2 ^ (x.natAbs.factorization 2) * ∏ q ∈ P, q ^ (x.natAbs.factorization q)
          = ∏ q ∈ insert 2 P, q ^ (x.natAbs.factorization q) := by rw [Finset.prod_insert h2notP]
      _ = ∏ q ∈ x.natAbs.primeFactors, q ^ (x.natAbs.factorization q) := by
          refine (Finset.prod_subset hsub fun q _ hq_not ↦ ?_).symm
          have hq_supp : q ∉ x.natAbs.factorization.support := by
            simpa [Nat.support_factorization] using hq_not
          simp [Finsupp.notMem_support_iff.mp hq_supp]
      _ = x.natAbs := hprod_pf
  have hsign : (if x < 0 then (-1 : ℤ) else 1) * (x.natAbs : ℤ) = x := by
    split_ifs with hlt
    · rw [Int.ofNat_natAbs_of_nonpos hlt.le]; ring
    · rw [Int.natAbs_of_nonneg (not_lt.mp hlt)]; ring
  have hcast : ((2 : ℤ) ^ (x.natAbs.factorization 2) *
      ∏ q ∈ P, (q : ℤ) ^ (x.natAbs.factorization q)) = (x.natAbs : ℤ) := by
    exact_mod_cast hnat
  rw [mul_assoc, hcast, hsign]

private lemma exists_prime_legendreSym_eq_targets (bound : ℕ) (P : Finset ℕ)
    (hP_prime : ∀ q ∈ P, q.Prime) (hP_two : 2 ∉ P) (eNeg eTwo : ZMod 2)
    (target : P → ZMod 2) :
    ∃ p : ℕ, p.Prime ∧ max 2 bound < p ∧
      ∀ [Fact p.Prime],
        legendreSym p (-1) = zmod2Sign eNeg ∧
        legendreSym p 2 = zmod2Sign eTwo ∧
        ∀ q : P, legendreSym p q.val = zmod2Sign (target q) := by
  classical
  let r8 : ℕ := modEightTarget eNeg eTwo
  let sgn8 : ℕ → ℤ := fun q ↦ (-1 : ℤ) ^ (r8 / 2 * (q / 2))
  -- Step 1: Choose local residue targets modulo 8 and each odd prime `q ∈ P`.
  have hrq_exists : ∀ (q : ℕ) (hqP : q ∈ P), ∃ rq : ℕ, rq.Coprime q ∧ ∀ [Fact q.Prime],
      legendreSym q rq = sgn8 q * zmod2Sign (target ⟨q, hqP⟩) := by
    intro q hqP
    have hqp : q.Prime := hP_prime q hqP
    have hq2 : q ≠ 2 := fun h ↦ hP_two (h ▸ hqP)
    have hs : sgn8 q * zmod2Sign (target ⟨q, hqP⟩) = 1 ∨
        sgn8 q * zmod2Sign (target ⟨q, hqP⟩) = -1 := by
      rcases neg_one_pow_eq_or ℤ (r8 / 2 * (q / 2)) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (target ⟨q, hqP⟩) with h2 | h2 <;>
        simp [sgn8, h1, h2, zmod2Sign_zero, zmod2Sign_one]
    exact exists_coprime_legendreSym_eq q hqp hq2 hs
  choose rq hrq_coprime hrq_leg using fun q (hqP : q ∈ P) ↦ hrq_exists q hqP
  -- Step 2: Combine congruences via CRT and pick a large prime `p` via Dirichlet's theorem.
  let t : Finset ℕ := insert 8 P
  let res : ℕ → ℕ := fun m ↦ if _ : m = 8 then r8 else if hmP : m ∈ P then rq m hmP else 1
  have ht_ne : ∀ m ∈ t, m ≠ 0 := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hmP
    · decide
    · exact (hP_prime m hmP).ne_zero
  have not_dvd_eight : ∀ q ∈ P, ¬ q ∣ 8 := fun q hqP hd ↦ by
    have hqp : q.Prime := hP_prime q hqP
    rcases (Nat.dvd_prime Nat.prime_two).mp (hqp.dvd_of_dvd_pow (by exact hd : q ∣ 2 ^ 3))
      with h1 | rfl
    · exact hqp.ne_one h1
    · exact hP_two hqP
  have ht_pair : (t : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro x hx y hy hxy
    change x.Coprime y
    rcases Finset.mem_insert.mp hx with rfl | hxP <;>
      rcases Finset.mem_insert.mp hy with rfl | hyP
    · exact absurd rfl hxy
    · exact ((hP_prime y hyP).coprime_iff_not_dvd.mpr (not_dvd_eight y hyP)).symm
    · exact (hP_prime x hxP).coprime_iff_not_dvd.mpr (not_dvd_eight x hxP)
    · exact (Nat.coprime_primes (hP_prime x hxP) (hP_prime y hyP)).mpr hxy
  obtain ⟨k, hk_mod⟩ := Nat.chineseRemainderOfFinset res id t ht_ne ht_pair
  set Qmod : ℕ := ∏ m ∈ t, m
  have hk_coprime : k.Coprime Qmod := by
    rw [Nat.coprime_prod_right_iff]
    intro m hm
    change k.gcd (id m) = 1
    rw [(hk_mod m hm).gcd_eq]
    rcases Finset.mem_insert.mp hm with rfl | hmP
    · simpa [res, r8] using modEightTarget_coprime eNeg eTwo
    · have hm8 : m ≠ 8 := fun h8 ↦ by
        have hmp : m.Prime := hP_prime m hmP
        rw [h8] at hmp
        exact absurd hmp (by decide)
      simpa [res, hm8, hmP] using hrq_coprime m hmP
  obtain ⟨p, hp_gt, hp_prime, hp_mod_Q⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max 2 bound)
      (Finset.prod_ne_zero_iff.mpr ht_ne) hk_coprime
  -- Step 3: Verify Legendre symbols at `-1`, `2`, and every `q ∈ P` via quadratic reciprocity.
  have hp2 : p ≠ 2 := (lt_of_le_of_lt (le_max_left 2 bound) hp_gt).ne'
  have hp_mod8 : p ≡ r8 [MOD 8] :=
    (hp_mod_Q.of_dvd (Finset.dvd_prod_of_mem id (Finset.mem_insert_self 8 P))).trans
      (by simpa [res] using hk_mod 8 (Finset.mem_insert_self 8 P))
  refine ⟨p, hp_prime, hp_gt, fun {_} ↦ ⟨legendreSym_neg_one_of_modEq p hp2 hp_mod8,
    legendreSym_two_of_modEq p hp2 hp_mod8, fun q ↦ ?_⟩⟩
  have hqp : q.val.Prime := hP_prime q.val q.property
  have hq2 : q.val ≠ 2 := fun h ↦ hP_two (h ▸ q.property)
  have hq8 : q.val ≠ 8 := fun h8 ↦ by rw [h8] at hqp; exact absurd hqp (by decide)
  have : Fact q.val.Prime := ⟨hqp⟩
  have hp_q : p ≡ rq q.val q.property [MOD q.val] :=
    (hp_mod_Q.of_dvd (Finset.dvd_prod_of_mem id (Finset.mem_insert_of_mem q.property))).trans
      (by simpa [res, hq8, q.property] using hk_mod q.val (Finset.mem_insert_of_mem q.property))
  have hleg_qp : legendreSym q.val p = legendreSym q.val (rq q.val q.property) := by
    have hmod_int : ((p : ℤ) % q.val) = ((rq q.val q.property : ℤ) % q.val) := by
      have hnat : p % q.val = rq q.val q.property % q.val := hp_q
      exact_mod_cast hnat
    rw [legendreSym.mod q.val p, legendreSym.mod q.val (rq q.val q.property), hmod_int]
  have hpow_eq : (-1 : ℤ) ^ (p / 2 * (q.val / 2)) = sgn8 q.val := by
    have hp_div2 : p / 2 % 2 = r8 / 2 % 2 := by
      have h8 : p % 8 = r8 % 8 := hp_mod8
      omega
    have hpar : (p / 2 * (q.val / 2)) % 2 = (r8 / 2 * (q.val / 2)) % 2 := by
      rw [Nat.mul_mod, hp_div2, ← Nat.mul_mod]
    dsimp only [sgn8]
    rcases Nat.mod_two_eq_zero_or_one (r8 / 2 * (q.val / 2)) with h0 | h1
    · rw [(Nat.even_iff.mpr h0).neg_one_pow, (Nat.even_iff.mpr (hpar.trans h0)).neg_one_pow]
    · rw [(Nat.odd_iff.mpr h1).neg_one_pow, (Nat.odd_iff.mpr (hpar.trans h1)).neg_one_pow]
  have hqr := legendreSym.quadratic_reciprocity' (p := p) (q := q.val) hp2 hq2
  have hsgn2 : sgn8 q.val * sgn8 q.val = 1 := by
    rcases neg_one_pow_eq_or ℤ (r8 / 2 * (q.val / 2)) with h1 | h1 <;> simp [sgn8, h1]
  calc
    legendreSym p q.val
        = sgn8 q.val * (sgn8 q.val * legendreSym p q.val) := by rw [← mul_assoc, hsgn2, one_mul]
    _ = sgn8 q.val * legendreSym q.val p := by rw [← hpow_eq, ← hqr]
    _ = sgn8 q.val * legendreSym q.val (rq q.val q.property) := by rw [hleg_qp]
    _ = sgn8 q.val * (sgn8 q.val * zmod2Sign (target q)) := by rw [hrq_leg q.val q.property]
    _ = zmod2Sign (target q) := by rw [← mul_assoc, hsgn2, one_mul]

private lemma legendreSym_eq_zmod2Sign_eval (p : ℕ) [Fact p.Prime] {P : Finset ℕ}
    (ψ : ((Fin 2 ⊕ P) → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hleg_neg : legendreSym p (-1) = zmod2Sign (ψ (Pi.single (Sum.inl 0) 1)))
    (hleg_two : legendreSym p 2 = zmod2Sign (ψ (Pi.single (Sum.inl 1) 1)))
    (hleg_q : ∀ q : P, legendreSym p q.val = zmod2Sign (ψ (Pi.single (Sum.inr q) 1)))
    {x : ℤ}
    (hdecomp : x = (if x < 0 then (-1 : ℤ) else 1) * (2 : ℤ) ^ (x.natAbs.factorization 2) *
      ∏ q ∈ P, (q : ℤ) ^ (x.natAbs.factorization q)) :
    legendreSym p x = zmod2Sign (ψ (signValVec P x)) := by
  classical
  have hleg_sign : legendreSym p (if x < 0 then (-1 : ℤ) else 1) =
      zmod2Sign (signValVec P x (Sum.inl 0) * ψ (Pi.single (Sum.inl 0) 1)) := by
    by_cases hlt : x < 0 <;> simp [hlt, signValVec, hleg_neg, legendreSym.at_one, zmod2Sign_zero]
  have hleg_two_pow : (legendreSym p 2) ^ (x.natAbs.factorization 2) =
      zmod2Sign (signValVec P x (Sum.inl 1) * ψ (Pi.single (Sum.inl 1) 1)) := by
    rw [hleg_two, ← zmod2Sign_mul_natCast]
    rfl
  have hleg_odd_prod :
      ∏ q ∈ P, (legendreSym p (q : ℤ)) ^ (x.natAbs.factorization q) =
        zmod2Sign (∑ q : P, signValVec P x (Sum.inr q) * ψ (Pi.single (Sum.inr q) 1)) := by
    rw [zmod2Sign_sum, ← Finset.prod_attach P, ← Finset.univ_eq_attach]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [hleg_q q, ← zmod2Sign_mul_natCast]
    rfl
  calc
    legendreSym p x
        = (legendreSym.hom p) x := (legendreSym.hom_apply p x).symm
    _ = (legendreSym.hom p) (if x < 0 then (-1 : ℤ) else 1) *
          ((legendreSym.hom p) 2) ^ (x.natAbs.factorization 2) *
          ∏ q ∈ P, ((legendreSym.hom p) (q : ℤ)) ^ (x.natAbs.factorization q) := by
            conv_lhs => rw [hdecomp]
            simp only [map_mul, map_pow, map_prod]
    _ = legendreSym p (if x < 0 then (-1 : ℤ) else 1) *
          (legendreSym p 2) ^ (x.natAbs.factorization 2) *
          ∏ q ∈ P, (legendreSym p (q : ℤ)) ^ (x.natAbs.factorization q) := by
            simp [legendreSym.hom_apply]
    _ = zmod2Sign (signValVec P x (Sum.inl 0) * ψ (Pi.single (Sum.inl 0) 1)) *
          zmod2Sign (signValVec P x (Sum.inl 1) * ψ (Pi.single (Sum.inl 1) 1)) *
          zmod2Sign (∑ q : P, signValVec P x (Sum.inr q) * ψ (Pi.single (Sum.inr q) 1)) := by
            rw [hleg_sign, hleg_two_pow, hleg_odd_prod]
    _ = zmod2Sign (ψ (signValVec P x)) := by
            rw [← zmod2Sign_add, ← zmod2Sign_add, signValVec_eval ψ (signValVec P x)]

private lemma exists_prime_all_not_isSquare {ι : Type*} [Fintype ι] (a : ι → ℤ)
    (ha : ∀ i, a i ≠ 0) (hno : ¬ ∃ T : Finset ι, Odd T.card ∧ IsSquare (∏ j ∈ T, a j)) :
    ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ ∏ i : ι, a i ∧ ∀ i : ι, ¬ IsSquare (a i : ZMod p) := by
  classical
  set N : ℕ := (∏ i : ι, a i).natAbs
  let P : Finset ℕ := N.primeFactors.erase 2
  have hN_ne : N ≠ 0 := Int.natAbs_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i)
  have hP_prime : ∀ q ∈ P, q.Prime := fun q hq ↦
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).1
  have hP_two : 2 ∉ P := Finset.notMem_erase 2 N.primeFactors
  -- Step 1: Extract an `F₂`-linear functional `ψ` evaluating to `1` on each `signValVec P (a i)`.
  obtain ⟨ψ, hψ⟩ := exists_linearMap_signValVec_eq_one a ha hno
  -- Step 2: Realize the induced Legendre symbols via CRT, quadratic reciprocity, and Dirichlet.
  obtain ⟨p, hp_prime, hp_gt, hp_leg⟩ := exists_prime_legendreSym_eq_targets N P hP_prime hP_two
    (ψ (Pi.single (Sum.inl 0) 1)) (ψ (Pi.single (Sum.inl 1) 1))
    (fun q ↦ ψ (Pi.single (Sum.inr q) 1))
  have hp_ndvd : ¬ (p : ℤ) ∣ ∏ i : ι, a i := fun hdvd ↦ by
    have hle : p ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN_ne) (Int.natCast_dvd.mp hdvd)
    have hgt : N < p := lt_of_le_of_lt (le_max_right 2 N) hp_gt
    omega
  -- Step 3: Evaluate `(a i / p) = -1` for every `i`.
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨hleg_neg, hleg_two, hleg_q⟩ := hp_leg
  refine ⟨p, hp_prime, hp_ndvd, fun i ↦ ?_⟩
  rw [← legendreSym.eq_neg_one_iff p]
  have hdecomp := int_eq_sign_mul_two_pow_mul_prod hN_ne (ha i)
    (Int.natAbs_dvd_natAbs.mpr (Finset.dvd_prod_of_mem a (Finset.mem_univ i)))
  rw [legendreSym_eq_zmod2Sign_eval p ψ hleg_neg hleg_two hleg_q hdecomp, hψ i, zmod2Sign_one]

end PrimeRealization

/-! ### Main covering characterizations and corollaries -/

section MainTheorems

/-- A finite family of nonzero integers contains a quadratic residue modulo every prime not
dividing its product if and only if some odd-cardinality subfamily has a square product in `ℤ`. -/
theorem exists_isSquare_mod_prime_iff_exists_odd_card_isSquare_prod
    {ι : Type*} [Fintype ι] (a : ι → ℤ) (ha : ∀ i, a i ≠ 0) :
    (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ ∏ i : ι, a i →
      ∃ i : ι, IsSquare (a i : ZMod p)) ↔
    ∃ T : Finset ι, Odd T.card ∧ IsSquare (∏ j ∈ T, a j) := by
  constructor
  · intro hcov
    by_contra hno
    obtain ⟨p, hp_prime, hp_ndvd, hp_not⟩ := exists_prime_all_not_isSquare a ha hno
    obtain ⟨i, hi⟩ := hcov p hp_prime hp_ndvd
    exact hp_not i hi
  · rintro ⟨T, hTodd, hTsq⟩ p hp_prime hp_ndvd
    have hTne : T.Nonempty := Finset.card_pos.mp hTodd.pos
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨i, _⟩ := hTne
      refine ⟨i, ?_⟩
      rcases zmod2_eq_zero_or_one (a i : ZMod 2) with h0 | h1
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by simp [h1]⟩
    · have : Fact p.Prime := ⟨hp_prime⟩
      have hprod_ndvd : ¬ (p : ℤ) ∣ ∏ j ∈ T, a j := fun hdvd ↦
        hp_ndvd (hdvd.trans (Finset.prod_dvd_prod_of_subset T Finset.univ a (Finset.subset_univ T)))
      have hprod_ne0 : ((∏ j ∈ T, a j : ℤ) : ZMod p) ≠ 0 := by
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hprod_sq_mod : IsSquare ((∏ j ∈ T, a j : ℤ) : ZMod p) := by
        rcases hTsq with ⟨r, hr⟩
        exact ⟨(r : ZMod p), by rw [← Int.cast_mul, ← hr]⟩
      have hleg_one : legendreSym p (∏ j ∈ T, a j) = 1 :=
        (legendreSym.eq_one_iff p hprod_ne0).mpr hprod_sq_mod
      by_contra hnone
      push Not at hnone
      have hleg_prod : legendreSym p (∏ j ∈ T, a j) = ∏ j ∈ T, legendreSym p (a j) := by
        rw [← legendreSym.hom_apply, map_prod]
        simp only [legendreSym.hom_apply]
      have hleg_neg : ∏ j ∈ T, legendreSym p (a j) = (-1 : ℤ) ^ T.card := by
        calc
          ∏ j ∈ T, legendreSym p (a j)
              = ∏ _j ∈ T, (-1 : ℤ) :=
                  Finset.prod_congr rfl fun j _ ↦ (legendreSym.eq_neg_one_iff p).mpr (hnone j)
          _ = (-1 : ℤ) ^ T.card := Finset.prod_const (-1 : ℤ)
      rw [hleg_prod, hleg_neg, hTodd.neg_one_pow] at hleg_one
      omega

/-- A finite set `s` of indices for nonzero integers `a i` contains a quadratic residue modulo
every prime not dividing `∏ i ∈ s, a i` if and only if some odd-cardinality subset `T ⊆ s` has
a square product in `ℤ`. -/
theorem exists_isSquare_mod_prime_finset_iff_exists_odd_card_isSquare_prod
    {ι : Type*} (s : Finset ι) (a : ι → ℤ) (ha : ∀ i ∈ s, a i ≠ 0) :
    (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ ∏ i ∈ s, a i →
      ∃ i ∈ s, IsSquare (a i : ZMod p)) ↔
    ∃ T ⊆ s, Odd T.card ∧ IsSquare (∏ j ∈ T, a j) := by
  classical
  have hmain := exists_isSquare_mod_prime_iff_exists_odd_card_isSquare_prod
    (ι := ↥s) (fun i ↦ a i.val) (fun i ↦ ha i.val i.property)
  simp only [Finset.prod_coe_sort, Subtype.exists, exists_prop] at hmain
  rw [hmain]
  constructor
  · rintro ⟨T, hTodd, hTsq⟩
    refine ⟨T.image Subtype.val, Finset.image_subset_iff.mpr fun x _ ↦ x.property, ?_, ?_⟩
    · rwa [Finset.card_image_of_injective T Subtype.val_injective]
    · rwa [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h)]
  · rintro ⟨T, hTs, hTodd, hTsq⟩
    let fEmb : ↥T ↪ ↥s := ⟨fun j ↦ ⟨j.val, hTs j.property⟩, fun _ _ h ↦ by simpa using h⟩
    refine ⟨T.attach.map fEmb, ?_, ?_⟩
    · simpa using hTodd
    · have hprod_eq : ∏ j ∈ T.attach.map fEmb, a j.val = ∏ j ∈ T, a j := by
        rw [Finset.prod_map]
        exact Finset.prod_attach T a
      rwa [hprod_eq]

/-- For any nonzero integers `a` and `b`, at least one of `a`, `b`, or `a * b` is a quadratic
residue modulo every prime `p` not dividing `a * b * (a * b)`. -/
theorem exists_isSquare_mod_prime_mul_triple (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ a * b * (a * b) →
      IsSquare (a : ZMod p) ∨ IsSquare (b : ZMod p) ∨ IsSquare ((a * b : ℤ) : ZMod p) := by
  let f : Fin 3 → ℤ := ![a, b, a * b]
  have hf : ∀ i : Fin 3, f i ≠ 0 := by
    intro i
    fin_cases i <;> [exact ha; exact hb; exact mul_ne_zero ha hb]
  have hprod : ∏ i : Fin 3, f i = a * b * (a * b) := by
    rw [Fin.prod_univ_three]
    simp [f, mul_assoc]
  have hodd : ∃ T : Finset (Fin 3), Odd T.card ∧ IsSquare (∏ j ∈ T, f j) := by
    refine ⟨Finset.univ, ?_, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      exact ⟨1, rfl⟩
    · rw [hprod]
      exact ⟨a * b, rfl⟩
  have hcov := (exists_isSquare_mod_prime_iff_exists_odd_card_isSquare_prod f hf).mpr hodd
  intro p hp hndvd
  rw [← hprod] at hndvd
  obtain ⟨i, hi⟩ := hcov p hp hndvd
  fin_cases i <;> [exact Or.inl hi; exact Or.inr (Or.inl hi); exact Or.inr (Or.inr hi)]

/-- There exists a prime `p` distinct from `2` and `3` modulo which neither `2` nor `3` is a
quadratic residue. -/
theorem exists_prime_not_isSquare_two_three :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧
      ¬ IsSquare (2 : ZMod p) ∧ ¬ IsSquare (3 : ZMod p) := by
  let f : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 3
  have hf : ∀ i : Fin 2, f i ≠ 0 := by intro i; fin_cases i <;> decide
  have hprod : ∏ i : Fin 2, f i = 6 := by rw [Fin.prod_univ_two]; decide
  have hno : ¬ ∃ T : Finset (Fin 2), Odd T.card ∧ IsSquare (∏ j ∈ T, f j) := by
    rintro ⟨T, hTodd, hTsq⟩
    have hle : T.card ≤ 2 := by simpa using Finset.card_le_univ T
    have hcard1 : T.card = 1 := by rcases hTodd with ⟨k, hk⟩; omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨j, rfl⟩
    rw [Finset.prod_singleton] at hTsq
    have hfj : f j = 2 ∨ f j = 3 := by fin_cases j <;> simp [f]
    rcases hfj with hval | hval
    all_goals
      rw [hval] at hTsq
      rcases hTsq with ⟨r, hr⟩
      have h1 : -2 ≤ r := by nlinarith
      have h2' : r ≤ 2 := by nlinarith
      interval_cases r <;> omega
  have hnot_cov : ¬ (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ ∏ i : Fin 2, f i →
      ∃ i : Fin 2, IsSquare (f i : ZMod p)) := fun hcov ↦
    hno ((exists_isSquare_mod_prime_iff_exists_odd_card_isSquare_prod f hf).mp hcov)
  push Not at hnot_cov
  rcases hnot_cov with ⟨p, hp_prime, hp_dvd, hp_none⟩
  rw [hprod] at hp_dvd
  exact ⟨p, hp_prime, fun h2 ↦ hp_dvd (h2 ▸ by decide), fun h3 ↦ hp_dvd (h3 ▸ by decide),
    by simpa [f] using hp_none 0, by simpa [f] using hp_none 1⟩

end MainTheorems

end ZMod
