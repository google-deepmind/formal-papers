/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldL
public import PaperLib.NumberTheory.FunctionField.HayesIdelic
public import PaperLib.NumberTheory.FunctionField.HayesLFunction

import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldPNT
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Unconditional Weil–Rhin Riemann Hypothesis for Hayes Character $L$-Polynomials

This module proves the Weil–Rhin Riemann Hypothesis for every nontrivial complex Hayes character
$\chi : \mathrm{HayesCharacter}(F, \mathbb{C}, \ell, M)$ ($M \neq 0$, $\chi \neq 1$) over a
finite field $F$, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), following A. Weil (*Basic Number Theory*, 3rd ed., Springer, 1974, Ch. VII),
G. Rhin (*Dissertationes Math.* 95, 1972, Thm. 3), and G. W. Effinger & D. R. Hayes
(*Additive Number Theory of Polynomials over a Finite Field*, Oxford Univ. Press, 1991, Thm. 5.6).

Using the idelic bridge `PaperLib.Polynomial.idelicHeckeCharOfHayes` from
`PaperLib.NumberTheory.FunctionField.HayesIdelic`, we compare the formal logarithmic derivative
of `Polynomial.hayesLPoly χ` with that of `TauCeti.FunctionField.heckeCompleteLPoly` for the
lifted non-norm-twist idelic Hecke character $\xi_\chi$, obtaining an exact polynomial
factorization up to the local Euler factors at `Place.infty F` and at the monic irreducible
divisors of $M$. Applying the unconditional Weil Riemann Hypothesis for function-field Hecke
$L$-polynomials (`TauCeti.FunctionField.norm_root_heckeCompleteLRecipPoly_eq_sqrt`) shows that
every complex root $z$ of `hayesLPoly χ` satisfies $\|z^{-1}\| = 1$ or $\|z^{-1}\| = \sqrt{|F|}$,
and produces the corresponding inverse-root factorization
`PaperLib.Polynomial.hayesLPoly_eq_prod_and_norm_mem`.

## Main results

* `PaperLib.Polynomial.hayesLPoly_eq_heckeCompleteLPoly_mul`: exact Euler-factor comparison between
  `hayesLPoly χ` and `heckeCompleteLPoly` of `idelicHeckeCharOfHayes hM χ`.
* `PaperLib.Polynomial.norm_inv_root_hayesLPoly_eq_one_or_sqrt`: unconditional Weil–Rhin Riemann
  Hypothesis for `hayesLPoly χ` under standard Lean axioms.
* `PaperLib.Polynomial.hayesLPoly_eq_prod_and_norm_mem`: unconditional inverse-root factorization
  `hayesLPoly χ = ∏ i, (1 - C (γ i) * X)` with `‖γ i‖ ∈ {1, √|F|}` under standard Lean axioms.

## References

* A. Weil, *Basic Number Theory*, 3rd ed., Springer, 1974, Ch. VII.
* G. Rhin, *Répartition modulo 1 dans un corps de séries formelles sur un corps fini*,
  Dissertationes Math. 95 (1972), Thm. 3.
* G. W. Effinger and D. R. Hayes, *Additive Number Theory of Polynomials over a Finite Field*,
  Oxford Univ. Press, 1991, Thm. 5.6.
* Ofir Gorodetsky, *Mean values of arithmetic functions in short intervals and in arithmetic
  progressions in the large-degree limit*, arXiv:1810.00483 (2018) (source licensed under CC BY
  4.0).
-/

public section

open TauCeti TauCeti.FunctionField Polynomial
open scoped BigOperators Polynomial

namespace PaperLib.Polynomial

section HayesWeilRH

private noncomputable def heckeValAtPoly {F : Type*} [Field F] [Finite F]
    (ξ : FunctionFieldIdeleGroup F (RatFunc F) →* Circle) (P : F[X]) : ℂ := by
  classical
  exact if hP : Irreducible P then
    heckePlaceValue (IsFunctionField.ratFunc F) ξ (Place.adicOfIrreducible hP)
  else 0

private lemma heckeValAtPoly_of_irreducible {F : Type*} [Field F] [Finite F]
    (ξ : FunctionFieldIdeleGroup F (RatFunc F) →* Circle) {P : F[X]} (hP : Irreducible P) :
    heckeValAtPoly ξ P =
      heckePlaceValue (IsFunctionField.ratFunc F) ξ (Place.adicOfIrreducible hP) := by
  classical rw [heckeValAtPoly]; split_ifs; rfl

private theorem exists_eq_prod_one_sub_C_mul_X_of_eval_zero_eq_one :
    ∀ {m : ℕ} {P : ℂ[X]}, P.natDegree = m → P.eval 0 = 1 →
      ∃ γ : Fin m → ℂ,
        P = (∏ i, (1 - Polynomial.C (γ i) * Polynomial.X)) ∧ ∀ i, P.IsRoot (γ i)⁻¹
  | 0, P, hdeg, hP0 => by
    have hP1 : P = 1 := by
      rw [eq_C_of_natDegree_eq_zero hdeg, coeff_zero_eq_eval_zero, hP0, C_1]
    exact ⟨Fin.elim0, by rw [hP1, Fin.prod_univ_zero], fun i ↦ Fin.elim0 i⟩
  | m + 1, P, hdeg, hP0 => by
    have hPne0 : P ≠ 0 := fun h ↦ by rw [h, eval_zero] at hP0; exact zero_ne_one hP0
    have hpos : 0 < P.degree := by
      rw [degree_eq_natDegree hPne0, hdeg]; exact Nat.cast_pos.mpr (Nat.succ_pos m)
    obtain ⟨z₀, hz₀⟩ := Complex.exists_root hpos
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by rw [IsRoot.def, h0, hP0] at hz₀; exact one_ne_zero hz₀
    obtain ⟨Q₀, hPQ₀⟩ := dvd_iff_isRoot.mpr hz₀
    set Q : ℂ[X] := -C z₀ * Q₀
    have hlin : X - C z₀ = (1 - C z₀⁻¹ * X) * (-C z₀) := by
      rw [sub_mul, one_mul, mul_neg, mul_comm (C z₀⁻¹ * X), ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hz₀_ne, C_1, one_mul]; ring
    have hPQ : P = (1 - C z₀⁻¹ * X) * Q := by rw [hPQ₀, hlin, mul_assoc]
    have hQ0 : Q.eval 0 = 1 := by
      have hev := congrArg (eval 0) hPQ
      rwa [hP0, eval_mul, eval_sub, eval_one, eval_mul, eval_X, mul_zero, sub_zero, one_mul,
        eq_comm] at hev
    have hQne0 : Q ≠ 0 := fun h ↦ by rw [h, eval_zero] at hQ0; exact zero_ne_one hQ0
    have hlin_deg : (1 - C z₀⁻¹ * X : ℂ[X]).natDegree = 1 := by
      refine natDegree_eq_of_le_of_coeff_ne_zero
        (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) (by simp [coeff_one, hz₀_ne])
      simp only [coeff_sub, coeff_one, coeff_C_mul, coeff_X]
      split_ifs <;> first | omega | ring
    have hlin_ne0 : (1 - C z₀⁻¹ * X : ℂ[X]) ≠ 0 := fun h ↦ by
      rw [h, natDegree_zero] at hlin_deg; exact zero_ne_one hlin_deg
    have hQdeg : Q.natDegree = m := by
      have hd := congrArg natDegree hPQ
      rw [hdeg, natDegree_mul hlin_ne0 hQne0, hlin_deg] at hd; omega
    obtain ⟨γ', hQprod, hγ'⟩ := exists_eq_prod_one_sub_C_mul_X_of_eval_zero_eq_one hQdeg hQ0
    refine ⟨Fin.cons z₀⁻¹ γ', ?_, fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
    · rw [Fin.prod_univ_succ, Fin.cons_zero]; simp_rw [Fin.cons_succ]; rw [← hQprod, ← hPQ]
    · rwa [Fin.cons_zero, inv_inv]
    · rw [Fin.cons_succ, IsRoot.def, hPQ, eval_mul, (hγ' j).eq_zero, mul_zero]

private lemma X_mul_derivative_one_sub_C_mul_X_pow (c : ℂ) {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X ^ d) =
      -(1 - PowerSeries.C c * PowerSeries.X ^ d) *
        (PowerSeries.mk fun k ↦ if k = 0 ∨ ¬ d ∣ k then 0 else (d : ℂ) * c ^ (k / d)) := by
  let M : PowerSeries ℂ :=
    PowerSeries.mk fun k ↦ if k = 0 ∨ ¬ d ∣ k then 0 else (d : ℂ) * c ^ (k / d)
  have hLHS : PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X ^ d) =
      -(PowerSeries.C ((d : ℂ) * c) * PowerSeries.X ^ d) := by
    rw [map_sub, PowerSeries.derivative_one, zero_sub, Derivation.leibniz,
      PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, mul_one, ← map_natCast PowerSeries.C d]
    calc PowerSeries.X * -(PowerSeries.C c * (PowerSeries.C (d : ℂ) * PowerSeries.X ^ (d - 1)))
        = -(PowerSeries.C c * PowerSeries.C (d : ℂ) *
            (PowerSeries.X * PowerSeries.X ^ (d - 1))) := by ring
      _ = -(PowerSeries.C ((d : ℂ) * c) * PowerSeries.X ^ d) := by
          rw [← pow_succ', Nat.sub_add_cancel hd, map_mul]; ring
  rw [hLHS]; ext n; rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg, map_mul, map_pow,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      zero_pow (by omega : d ≠ 0), mul_zero, neg_zero, map_mul,
      PowerSeries.constantCoeff_mk, ite_eq_left (Or.inl rfl), mul_zero]
  · have hRHS : PowerSeries.coeff (m + 1) (-(1 - PowerSeries.C c * PowerSeries.X ^ d) * M) =
        -(PowerSeries.coeff (m + 1) M -
          if d ≤ m + 1 then c * PowerSeries.coeff (m + 1 - d) M else 0) := by
      rw [neg_mul, map_neg, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul]
      congr 2; split_ifs with hdm
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hdm
        rw [hr, PowerSeries.coeff_X_pow_mul, Nat.add_sub_cancel]
      · rw [PowerSeries.coeff_X_pow_mul', ite_eq_right hdm, mul_zero]
    rw [map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hRHS]
    by_cases hdm : d ≤ m + 1
    · rw [ite_eq_left hdm, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases eq_or_lt_of_le hdm with heq | hlt
      · simp [heq]
      · have hne0 : m + 1 - d ≠ 0 := by omega
        have hdvd_iff : d ∣ (m + 1) ↔ d ∣ (m + 1 - d) :=
          ⟨fun ⟨q, hq⟩ ↦ ⟨q - 1, by rw [Nat.mul_sub_one]; omega⟩,
           fun ⟨q, hq⟩ ↦ ⟨q + 1, by rw [Nat.mul_add, mul_one]; omega⟩⟩
        by_cases hdvd : d ∣ (m + 1)
        · have hquot : (m + 1) / d = (m + 1 - d) / d + 1 := by
            obtain ⟨q, hq⟩ := hdvd; have hq1 : 1 ≤ q := by nlinarith
            rw [hq, show d * q - d = d * (q - 1) by rw [Nat.mul_sub_one],
              Nat.mul_div_right _ hd, Nat.mul_div_right _ hd]; omega
          simp [hdvd, hdvd_iff.mp hdvd, hne0, hlt.ne', hquot, pow_succ', mul_left_comm]
        · simp [hdvd, mt hdvd_iff.mpr hdvd, hlt.ne']
    · have hnd : ¬ d ∣ (m + 1) := fun h ↦ hdm (Nat.le_of_dvd (by omega) h)
      dsimp only [M]
      rw [PowerSeries.coeff_mk, ite_eq_left (Or.inr hnd), ite_eq_right hdm,
        ite_eq_right (show m + 1 ≠ d by omega), sub_zero, neg_zero, mul_zero, neg_zero]

private lemma X_mul_derivative_prod_one_sub_C_mul_X (T : Multiset ℂ) :
    PowerSeries.X *
        PowerSeries.derivative (T.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod =
      -(T.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod *
        (T.map fun c ↦ PowerSeries.mk fun r ↦ if r = 0 then 0 else c ^ r).sum := by
  have hsingle (c : ℂ) :
      PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C c * PowerSeries.X) =
        -(1 - PowerSeries.C c * PowerSeries.X) *
          PowerSeries.mk (fun r ↦ if r = 0 then 0 else c ^ r) := by
    simpa using X_mul_derivative_one_sub_C_mul_X_pow c (d := 1) le_rfl
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    let pa : PowerSeries ℂ := 1 - PowerSeries.C a * PowerSeries.X
    let ps : PowerSeries ℂ := (s.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    change PowerSeries.X * PowerSeries.derivative (pa * ps) =
      -(pa * ps) * ((PowerSeries.mk fun r ↦ if r = 0 then 0 else a ^ r) + _)
    rw [Derivation.leibniz, smul_eq_mul]
    calc PowerSeries.X * (pa * PowerSeries.derivative ps + ps * PowerSeries.derivative pa)
        = (PowerSeries.X * PowerSeries.derivative pa) * ps +
            pa * (PowerSeries.X * PowerSeries.derivative ps) := by ring
      _ = _ := by rw [hsingle a, ih]; dsimp only [pa, ps]; ring

private lemma eq_of_mul_derivative_eq {A B : PowerSeries ℂ} (hA0 : PowerSeries.coeff 0 A = 1)
    (hB0 : PowerSeries.coeff 0 B = 1)
    (h : B * PowerSeries.derivative A = A * PowerSeries.derivative B) : A = B := by
  have hrec : ∀ n : ℕ, PowerSeries.coeff n A = PowerSeries.coeff n B := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact hA0.trans hB0.symm
      | succ m =>
        have hc := congrArg (PowerSeries.coeff m) h
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ PowerSeries.coeff i B * PowerSeries.coeff j (PowerSeries.derivative A)) m,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ PowerSeries.coeff i A * PowerSeries.coeff j (PowerSeries.derivative B)) m,
          Finset.sum_range_succ', Finset.sum_range_succ'] at hc
        simp only [Nat.sub_zero, hB0, hA0, one_mul] at hc
        have htail : (∑ x ∈ Finset.range m,
              PowerSeries.coeff (x + 1) B *
                PowerSeries.coeff (m - (x + 1)) (PowerSeries.derivative A)) =
            ∑ x ∈ Finset.range m,
              PowerSeries.coeff (x + 1) A *
                PowerSeries.coeff (m - (x + 1)) (PowerSeries.derivative B) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxm := Finset.mem_range.mp hx
          rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, ih (x + 1) (by omega),
            ih (m - (x + 1) + 1) (by omega)]
        rw [htail, add_left_cancel_iff, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
          at hc
        exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero m) hc
  ext n; exact hrec n

private lemma coe_finset_prod_poly {ι : Type*} (T : Finset ι) (g : ι → Polynomial ℂ) :
    (((∏ x ∈ T, g x : Polynomial ℂ) : PowerSeries ℂ)) = ∏ x ∈ T, (g x : PowerSeries ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, coe_mul, ih]

private lemma coe_multiset_prod_one_sub (T : Multiset ℂ) :
    (((T.map fun α ↦ 1 - C α * X).prod : Polynomial ℂ) : PowerSeries ℂ) =
      (T.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, coe_mul, ih]
    congr 1; simp [coe_sub, coe_mul, coe_C, coe_X]

private lemma coeff_zero_sum_mk_zero (T : Multiset ℂ) :
    PowerSeries.coeff 0
      (T.map fun α ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else α ^ n).sum = 0 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, map_add,
      PowerSeries.coeff_mk, ↓reduceIte, zero_add, ih]

private lemma coeff_succ_sum_mk (T : Multiset ℂ) (m : ℕ) :
    PowerSeries.coeff (m + 1)
        (T.map fun α ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else α ^ n).sum =
      (T.map (· ^ (m + 1))).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, map_add,
      PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ih]

private lemma heckeWeightedPlaceSum_sub_hayesWeightedPrimeSum {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) {k : ℕ} (hk : 1 ≤ k)
    [DecidablePred (Irreducible : F[X] → Prop)] :
    let hK := IsFunctionField.ratFunc F
    let ξ := idelicHeckeCharOfHayes hM χ
    heckeWeightedPlaceSum hK ξ k -
        (∑ d ∈ k.divisors, (d : ℂ) * ∑ P ∈ monicIrreduciblesFinset F d, χ.evalPoly P ^ (k / d)) =
      heckePlaceValue hK ξ (Place.infty F) ^ k +
        ∑ P ∈ (monicDivisors M).filter Irreducible,
          if P.natDegree ∣ k then
            (P.natDegree : ℂ) * heckeValAtPoly ξ P ^ (k / P.natDegree)
          else 0 := by
  classical
  intro hK ξ
  let S_M := (monicDivisors M).filter Irreducible
  have hmem_SM : ∀ {P : F[X]}, P ∈ S_M ↔ P.Monic ∧ Irreducible P ∧ P ∣ M := fun {P} ↦ by
    simp only [S_M, Finset.mem_filter, mem_monicDivisors_of_ne_zero hM]
    exact ⟨fun ⟨⟨hm, hdvd⟩, hi⟩ ↦ ⟨hm, hi, hdvd⟩, fun ⟨hm, hi, hdvd⟩ ↦ ⟨⟨hm, hdvd⟩, hi⟩⟩
  have hdvd_eq (d : ℕ) :
      ∑ v ∈ placesOfDegreeFinset hK d, heckePlaceValue hK ξ v ^ (k / d) =
        (if d = 1 then heckePlaceValue hK ξ (Place.infty F) ^ k else 0) +
          ∑ P ∈ monicIrreduciblesFinset F d, heckeValAtPoly ξ P ^ (k / d) := by
    have hbij : ∑ v ∈ (placesOfDegreeFinset hK d).erase (Place.infty F),
        heckePlaceValue hK ξ v ^ (k / d) =
        ∑ P ∈ monicIrreduciblesFinset F d, heckeValAtPoly ξ P ^ (k / d) := by
      refine (Finset.sum_bij (fun P hP ↦ Place.adicOfIrreducible
          (mem_monicIrreduciblesFinset.mp hP).2.1) ?_ ?_ ?_ ?_).symm
      · intro P hP; obtain ⟨_, hPi, hPd⟩ := mem_monicIrreduciblesFinset.mp hP
        exact Finset.mem_erase.mpr
          ⟨by rw [Place.adicOfIrreducible_def]; exact Place.ofPrime_ne_infty F _,
            (mem_placesOfDegreeFinset_iff hK).mpr (by rw [Place.degree_adicOfIrreducible, hPd])⟩
      · intro P₁ hP₁ P₂ hP₂ heq
        obtain ⟨hPm₁, hPi₁, _⟩ := mem_monicIrreduciblesFinset.mp hP₁
        obtain ⟨hPm₂, hPi₂, _⟩ := mem_monicIrreduciblesFinset.mp hP₂
        exact eq_of_monic_of_associated hPm₁ hPm₂
          ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hPi₁ hPi₂).mp heq)
      · intro v hv; obtain ⟨hv_ne, hv_d⟩ := Finset.mem_erase.mp hv
        cases hq : (Place.ratFuncEquivMonicIrreducible F).symm v with
        | none =>
          exact absurd (by simpa using congrArg (Place.ratFuncEquivMonicIrreducible F) hq) hv_ne
        | some q =>
          have hqv : Place.adicOfIrreducible q.property.2 = v := by
            rw [← Place.ratFuncEquivMonicIrreducible_some F q, ← hq, Equiv.apply_symm_apply]
          refine ⟨q.val, mem_monicIrreduciblesFinset.mpr ⟨q.property.1, q.property.2, ?_⟩, hqv⟩
          rw [← Place.degree_adicOfIrreducible q.property.2, hqv,
            (mem_placesOfDegreeFinset_iff hK).mp hv_d]
      · intro P hP
        rw [heckeValAtPoly_of_irreducible ξ (mem_monicIrreduciblesFinset.mp hP).2.1]
    rw [← hbij]; by_cases hd1 : d = 1
    · subst hd1
      rw [ite_eq_left rfl, Nat.div_one,
        ← Finset.add_sum_erase _ _ ((mem_placesOfDegreeFinset_iff hK).mpr (Place.degree_infty F))]
    · rw [ite_eq_right hd1, zero_add, Finset.erase_eq_self.mpr fun hm ↦ by
        have hdeg := (mem_placesOfDegreeFinset_iff hK).mp hm
        rw [Place.degree_infty] at hdeg; exact hd1 hdeg.symm]
  have hsum_deg :
      (∑ d ∈ k.divisors, (d : ℂ) *
          ∑ v ∈ placesOfDegreeFinset hK d, heckePlaceValue hK ξ v ^ (k / d)) =
        (∑ d ∈ k.divisors, (d : ℂ) *
          (if d = 1 then heckePlaceValue hK ξ (Place.infty F) ^ k else 0)) +
          ∑ d ∈ k.divisors, (d : ℂ) *
            ∑ P ∈ monicIrreduciblesFinset F d, heckeValAtPoly ξ P ^ (k / d) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [hdvd_eq d, mul_add]
  rw [heckeWeightedPlaceSum_def, hsum_deg]
  have hinf_sum : (∑ d ∈ k.divisors, (d : ℂ) *
      if d = 1 then heckePlaceValue hK ξ (Place.infty F) ^ k else 0) =
      heckePlaceValue hK ξ (Place.infty F) ^ k := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro d _ hd1; simp [hd1]
    · intro h1; exact absurd (Nat.one_mem_divisors.mpr (by omega : k ≠ 0)) h1
  rw [hinf_sum, add_sub_assoc]; congr 1; rw [← Finset.sum_sub_distrib]
  have hdiff_d (d : ℕ) (hd : d ∈ k.divisors) :
      (d : ℂ) * ∑ P ∈ monicIrreduciblesFinset F d, heckeValAtPoly ξ P ^ (k / d) -
        (d : ℂ) * ∑ P ∈ monicIrreduciblesFinset F d, χ.evalPoly P ^ (k / d) =
      ∑ P ∈ (monicIrreduciblesFinset F d).filter (· ∈ S_M),
        (d : ℂ) * heckeValAtPoly ξ P ^ (k / d) := by
    have hd_pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hk
    have hkd_ne : k / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hk (Nat.mem_divisors.mp hd).1) hd_pos).ne'
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not (monicIrreduciblesFinset F d) (· ∈ S_M)]
    have h1 : ∑ P ∈ (monicIrreduciblesFinset F d).filter (· ∈ S_M),
        (d : ℂ) * (heckeValAtPoly ξ P ^ (k / d) - χ.evalPoly P ^ (k / d)) =
        ∑ P ∈ (monicIrreduciblesFinset F d).filter (· ∈ S_M),
          (d : ℂ) * heckeValAtPoly ξ P ^ (k / d) := Finset.sum_congr rfl fun P hP ↦ by
      obtain ⟨_, hPi, hPM⟩ := hmem_SM.mp (Finset.mem_filter.mp hP).2
      have h0 : χ.evalPoly P = 0 := HayesCharacter.evalPoly_of_not_isCoprime χ hM fun hcop ↦
        hPi.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hPM)
      simp [h0, zero_pow hkd_ne]
    have h2 : ∑ P ∈ (monicIrreduciblesFinset F d).filter (· ∉ S_M),
        (d : ℂ) * (heckeValAtPoly ξ P ^ (k / d) - χ.evalPoly P ^ (k / d)) = 0 :=
      Finset.sum_eq_zero fun P hP ↦ by
        obtain ⟨hPm, hPi, _⟩ := mem_monicIrreduciblesFinset.mp (Finset.mem_filter.mp hP).1
        have hndvd : ¬ P ∣ M := fun hPM ↦
          (Finset.mem_filter.mp hP).2 (hmem_SM.mpr ⟨hPm, hPi, hPM⟩)
        rw [heckeValAtPoly_of_irreducible ξ hPi,
          heckePlaceValue_adicOfIrreducible_idelicHeckeCharOfHayes hM χ hPm hPi hndvd,
          sub_self, mul_zero]
    rw [h1, h2, add_zero]
  rw [Finset.sum_congr rfl fun d hd ↦ hdiff_d d hd]
  conv_lhs => rw [Finset.sum_sigma']
  rw [← Finset.sum_filter (p := fun P : F[X] ↦ P.natDegree ∣ k)]
  refine Finset.sum_bij (fun x _ ↦ x.2) ?_ ?_ ?_ ?_
  · rintro ⟨d, P⟩ hx
    have hmem := (Finset.mem_sigma.mp hx).2
    have hPd := (mem_monicIrreduciblesFinset.mp (Finset.mem_filter.mp hmem).1).2.2
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hmem).2, hPd ▸ (Nat.mem_divisors.mp (Finset.mem_sigma.mp hx).1).1⟩
  · rintro ⟨d₁, P₁⟩ hx₁ ⟨d₂, P₂⟩ hx₂ (rfl : P₁ = P₂)
    have h1 := (mem_monicIrreduciblesFinset.mp
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).1).2.2
    have h2 := (mem_monicIrreduciblesFinset.mp
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).2.2
    have hd_eq : d₁ = d₂ := h1.symm.trans h2
    subst hd_eq; rfl
  · intro P hP
    obtain ⟨hPS, hPd⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPm, hPi, _⟩ := hmem_SM.mp hPS
    exact ⟨⟨P.natDegree, P⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hPd, by omega⟩,
      Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨hPm, hPi, rfl⟩, hPS⟩⟩, rfl⟩
  · rintro ⟨d, P⟩ hx
    have hmem := (Finset.mem_sigma.mp hx).2
    have hPd : P.natDegree = d :=
      (mem_monicIrreduciblesFinset.mp (Finset.mem_filter.mp hmem).1).2.2
    dsimp only; rw [hPd]

private lemma eval_reverse_eq_pow_mul_eval_inv (P : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    P.reverse.eval z = z ^ P.natDegree * P.eval z⁻¹ := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le P.reverse_natDegree_le),
    Polynomial.eval_eq_sum_range, Finset.mul_sum,
    ← Finset.sum_range_reflect (fun i ↦ z ^ P.natDegree * (P.coeff i * (z⁻¹) ^ i))
      (P.natDegree + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_reverse, Polynomial.revAt_le hi',
    show P.natDegree + 1 - 1 - i = P.natDegree - i by omega, inv_pow]
  have hpow : z ^ P.natDegree = z ^ i * z ^ (P.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi']
  rw [hpow]
  field_simp [hz]

/-- **Exact Euler-factor identity for Hayes $L$-polynomials**: for any finite field `F`, nonzero
modulus `M : F[X]`, and nontrivial complex Hayes character `χ : HayesCharacter F ℂ ℓ M`, the
Hayes $L$-polynomial `hayesLPoly χ` equals the complete idelic Hecke $L$-polynomial of
`idelicHeckeCharOfHayes hM χ` multiplied by the local Euler factors at `Place.infty F` and at the
monic irreducible divisors of `M`. -/
theorem hayesLPoly_eq_heckeCompleteLPoly_mul {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) {χ : HayesCharacter F ℂ ℓ M} (hχ : χ ≠ 1)
    [DecidablePred (Irreducible : F[X] → Prop)] :
    let hK := IsFunctionField.ratFunc F
    let ξ := idelicHeckeCharOfHayes hM χ
    hayesLPoly χ =
      heckeCompleteLPoly hK ξ *
        (1 - C (heckePlaceValue hK ξ (Place.infty F)) * X) *
        ∏ P ∈ (monicDivisors M).filter Irreducible,
          (1 - C (if hP : Irreducible P then
            heckePlaceValue hK ξ (Place.adicOfIrreducible hP) else 0) * X ^ P.natDegree) := by
  classical
  intro hK ξ
  have hξ := isIdelicHeckeChar_idelicHeckeCharOfHayes hM χ
  have hnot := not_isNormTwist_idelicHeckeCharOfHayes hM hχ
  let L_hay : PowerSeries ℂ := (hayesLPoly χ : PowerSeries ℂ)
  let L_hec : PowerSeries ℂ := (heckeCompleteLPoly hK ξ : PowerSeries ℂ)
  let S_M := (monicDivisors M).filter Irreducible
  let E_fin : Polynomial ℂ := ∏ P ∈ S_M, (1 - C (heckeValAtPoly ξ P) * X ^ P.natDegree)
  let E_poly : Polynomial ℂ := (1 - C (heckePlaceValue hK ξ (Place.infty F)) * X) * E_fin
  let W_hay : PowerSeries ℂ :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else
      ∑ d ∈ k.divisors, (d : ℂ) * ∑ P ∈ monicIrreduciblesFinset F d, χ.evalPoly P ^ (k / d)
  let W_hec : PowerSeries ℂ :=
    PowerSeries.mk fun k ↦ if k = 0 then 0 else heckeWeightedPlaceSum hK ξ k
  have hLhay_deriv : PowerSeries.X * PowerSeries.derivative L_hay = L_hay * W_hay := by
    obtain ⟨γ, hprod, _⟩ :=
      exists_eq_prod_one_sub_C_mul_X_of_eval_zero_eq_one rfl (eval_zero_hayesLPoly hM hχ)
    set T : Multiset ℂ := (Finset.univ : Finset (Fin (hayesLPoly χ).natDegree)).val.map γ
    have hL_eq : L_hay = (T.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod := by
      dsimp only [L_hay]; rw [hprod]
      have hpoly_eq : (∏ i : Fin (hayesLPoly χ).natDegree, (1 - C (γ i) * X)) =
          (T.map fun c ↦ 1 - C c * X).prod := by
        simp only [T, Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod]
      rw [hpoly_eq, coe_multiset_prod_one_sub]
    let Rser : PowerSeries ℂ :=
      (T.map fun α ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else α ^ n).sum
    have hW_eq : W_hay = -Rser := by
      ext k; rcases k with _ | m
      · dsimp only [W_hay, Rser]
        rw [PowerSeries.coeff_mk, ite_eq_left rfl, map_neg, coeff_zero_sum_mk_zero, neg_zero]
      · simp only [W_hay, Rser, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, map_neg, coeff_succ_sum_mk]
        rw [sum_divisors_mul_sum_irreducibles_pow_eq_neg_sum_pow hM hχ hprod (Nat.succ_pos m)]
        congr 1
        simp only [T, Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]
    rw [hL_eq, X_mul_derivative_prod_one_sub_C_mul_X T, hW_eq]; ring
  have hLhec_deriv : PowerSeries.X * PowerSeries.derivative L_hec = L_hec * W_hec := by
    set S := (heckeCompleteLRecipPoly hK ξ).roots
    have hL_eq : L_hec = (S.map fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod := by
      dsimp only [L_hec]
      rw [heckeCompleteLPoly_eq_prod_roots hK isIntegrallyClosedIn_ratFunc hξ hnot,
        coe_multiset_prod_one_sub]
    let Rser : PowerSeries ℂ :=
      (S.map fun α ↦ PowerSeries.mk fun n ↦ if n = 0 then 0 else α ^ n).sum
    have hW_eq : W_hec = -Rser := by
      ext k; rcases k with _ | m
      · dsimp only [W_hec, Rser]
        rw [PowerSeries.coeff_mk, ite_eq_left rfl, map_neg, coeff_zero_sum_mk_zero, neg_zero]
      · simp only [W_hec, Rser, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, map_neg, coeff_succ_sum_mk]
        exact heckeWeightedPlaceSum_eq_neg_sum_roots hK isIntegrallyClosedIn_ratFunc hξ hnot
          (Nat.succ_pos m)
    rw [hL_eq, X_mul_derivative_prod_one_sub_C_mul_X S, hW_eq]; ring
  let F_ser (T : Finset F[X]) : PowerSeries ℂ :=
    ∏ P ∈ T, (1 - PowerSeries.C (heckeValAtPoly ξ P) * PowerSeries.X ^ P.natDegree)
  let W_T (T : Finset F[X]) : PowerSeries ℂ :=
    ∑ P ∈ T, PowerSeries.mk fun k ↦ if k = 0 ∨ ¬ P.natDegree ∣ k then 0 else
      (P.natDegree : ℂ) * heckeValAtPoly ξ P ^ (k / P.natDegree)
  have hF_deriv : ∀ T : Finset F[X], T ⊆ S_M →
      PowerSeries.X * PowerSeries.derivative (F_ser T) = -F_ser T * W_T T := fun T hT ↦ by
    induction T using Finset.induction_on with
    | empty => simp [F_ser, W_T]
    | @insert P s hPs ih =>
      have hP_deg : 1 ≤ P.natDegree :=
        (Finset.mem_filter.mp (hT (Finset.mem_insert_self P s))).2.natDegree_pos
      have hs_sub : s ⊆ S_M := fun x hx ↦ hT (Finset.mem_insert_of_mem hx)
      dsimp only [F_ser, W_T]
      rw [Finset.prod_insert hPs, Finset.sum_insert hPs, Derivation.leibniz, smul_eq_mul]
      calc PowerSeries.X * ((1 - PowerSeries.C _ * PowerSeries.X ^ P.natDegree) * _ + _ * _)
          = (PowerSeries.X *
              PowerSeries.derivative (1 - PowerSeries.C (heckeValAtPoly ξ P) *
                PowerSeries.X ^ P.natDegree)) * F_ser s +
              (1 - PowerSeries.C (heckeValAtPoly ξ P) * PowerSeries.X ^ P.natDegree) *
                (PowerSeries.X * PowerSeries.derivative (F_ser s)) := by ring
        _ = _ := by
          rw [X_mul_derivative_one_sub_C_mul_X_pow _ hP_deg, ih hs_sub]
          dsimp only [F_ser, W_T]; ring
  have hE_eq : (E_poly : PowerSeries ℂ) =
      (1 - PowerSeries.C (heckePlaceValue hK ξ (Place.infty F)) * PowerSeries.X) * F_ser S_M := by
    dsimp only [E_poly, E_fin, F_ser]
    rw [coe_mul, coe_finset_prod_poly]
    congr 1
    · simp [coe_sub, coe_mul, coe_C, coe_X]
    · exact Finset.prod_congr rfl fun P _ ↦ by simp [coe_sub, coe_mul, coe_C, coe_X, coe_pow]
  have hWE_eq : PowerSeries.mk (fun k ↦ if k = 0 then 0 else
      heckePlaceValue hK ξ (Place.infty F) ^ k) + W_T S_M = W_hec - W_hay := by
    ext k; rcases k with _ | m
    · simp [W_T, W_hec, W_hay]
    · simp only [map_add, map_sub, map_sum, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, false_or, W_T, W_hec, W_hay]
      have hsum_k := heckeWeightedPlaceSum_sub_hayesWeightedPrimeSum hM χ (Nat.succ_pos m)
      dsimp only at hsum_k
      rw [hsum_k]; congr 1; refine Finset.sum_congr rfl fun P _ ↦ ?_
      split_ifs <;> rfl
  have hE_deriv : PowerSeries.X * PowerSeries.derivative (E_poly : PowerSeries ℂ) =
      -(E_poly : PowerSeries ℂ) * (W_hec - W_hay) := by
    rw [hE_eq]
    let pinf : PowerSeries ℂ :=
      1 - PowerSeries.C (heckePlaceValue hK ξ (Place.infty F)) * PowerSeries.X
    change PowerSeries.X * PowerSeries.derivative (pinf * F_ser S_M) =
      -(pinf * F_ser S_M) * (W_hec - W_hay)
    rw [Derivation.leibniz, smul_eq_mul]
    calc PowerSeries.X * (pinf * PowerSeries.derivative (F_ser S_M) +
            F_ser S_M * PowerSeries.derivative pinf)
        = (PowerSeries.X * PowerSeries.derivative pinf) * F_ser S_M +
            pinf * (PowerSeries.X * PowerSeries.derivative (F_ser S_M)) := by ring
      _ = -(pinf * F_ser S_M) *
            ((PowerSeries.mk fun k ↦ if k = 0 ∨ ¬ (1 : ℕ) ∣ k then 0 else
              (1 : ℂ) * heckePlaceValue hK ξ (Place.infty F) ^ (k / 1)) + W_T S_M) := by
          have h1 := X_mul_derivative_one_sub_C_mul_X_pow (heckePlaceValue hK ξ (Place.infty F))
            (d := 1) le_rfl
          rw [pow_one] at h1
          dsimp only [pinf]
          rw [h1, hF_deriv S_M (Finset.Subset.refl S_M), Nat.cast_one]; ring
      _ = _ := by
          congr 2; rw [← hWE_eq]; congr 1; ext k; cases k <;> simp
  have hLE_deriv : PowerSeries.X * PowerSeries.derivative (L_hec * (E_poly : PowerSeries ℂ)) =
      (L_hec * (E_poly : PowerSeries ℂ)) * W_hay := by
    rw [Derivation.leibniz, smul_eq_mul]
    calc PowerSeries.X * (L_hec * PowerSeries.derivative (E_poly : PowerSeries ℂ) +
            (E_poly : PowerSeries ℂ) * PowerSeries.derivative L_hec)
        = (PowerSeries.X * PowerSeries.derivative L_hec) * (E_poly : PowerSeries ℂ) +
            L_hec * (PowerSeries.X * PowerSeries.derivative (E_poly : PowerSeries ℂ)) := by ring
      _ = (L_hec * W_hec) * (E_poly : PowerSeries ℂ) +
            L_hec * (-(E_poly : PowerSeries ℂ) * (W_hec - W_hay)) := by rw [hLhec_deriv, hE_deriv]
      _ = (L_hec * (E_poly : PowerSeries ℂ)) * W_hay := by ring
  have hmul_deriv : (L_hec * (E_poly : PowerSeries ℂ)) * PowerSeries.derivative L_hay =
      L_hay * PowerSeries.derivative (L_hec * (E_poly : PowerSeries ℂ)) := by
    refine mul_left_cancel₀ PowerSeries.X_ne_zero ?_
    calc PowerSeries.X * ((L_hec * (E_poly : PowerSeries ℂ)) * PowerSeries.derivative L_hay)
        = (L_hec * (E_poly : PowerSeries ℂ)) *
            (PowerSeries.X * PowerSeries.derivative L_hay) := by ring
      _ = (L_hec * (E_poly : PowerSeries ℂ)) * (L_hay * W_hay) := by rw [hLhay_deriv]
      _ = L_hay * ((L_hec * (E_poly : PowerSeries ℂ)) * W_hay) := by ring
      _ = L_hay * (PowerSeries.X * PowerSeries.derivative
            (L_hec * (E_poly : PowerSeries ℂ))) := by rw [← hLE_deriv]
      _ = PowerSeries.X * (L_hay * PowerSeries.derivative
            (L_hec * (E_poly : PowerSeries ℂ))) := by ring
  have hL0 : PowerSeries.coeff 0 L_hay = 1 := by
    rw [coeff_coe, coeff_zero_eq_eval_zero, eval_zero_hayesLPoly hM hχ]
  have hLE0 : PowerSeries.coeff 0 (L_hec * (E_poly : PowerSeries ℂ)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, coeff_coe,
      coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero,
      heckeCompleteLPoly_eq_prod_roots hK isIntegrallyClosedIn_ratFunc hξ hnot, eval_multiset_prod]
    have h1 : ((heckeCompleteLRecipPoly hK ξ).roots.map fun α ↦ 1 - C α * X).map (eval 0) =
        (heckeCompleteLRecipPoly hK ξ).roots.map fun _ ↦ (1 : ℂ) := by
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun _ _ ↦ by simp
    rw [h1, Multiset.map_const', Multiset.prod_replicate, one_pow, one_mul]
    simp only [E_poly, E_fin, eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_zero, sub_zero,
      one_mul, eval_prod]
    exact Finset.prod_eq_one fun P hP ↦ by
      have hPi := (Finset.mem_filter.mp hP).2
      simp [hPi.natDegree_pos.ne']
  have hser := eq_of_mul_derivative_eq hL0 hLE0 hmul_deriv
  have hser' : (hayesLPoly χ : PowerSeries ℂ) =
      ((heckeCompleteLPoly hK ξ * E_poly : Polynomial ℂ) : PowerSeries ℂ) := by
    simpa [L_hay, L_hec, coe_mul] using hser
  have hpoly : hayesLPoly χ = heckeCompleteLPoly hK ξ * E_poly :=
    Polynomial.coe_injective ℂ hser'
  rw [hpoly]; dsimp only [E_poly, E_fin, S_M]; rw [mul_assoc]
  congr 1; congr 1
  refine Finset.prod_congr (by ext P; simp) fun P hP ↦ ?_
  have hPi : Irreducible P := (Finset.mem_filter.mp hP).2
  rw [heckeValAtPoly_of_irreducible ξ hPi, dite_eq_left hPi]

/-- **Unconditional Weil–Rhin Riemann Hypothesis for Hayes character $L$-polynomials** under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): for every finite field `F`,
every `ℓ : ℕ`, every nonzero modulus `M : F[X]`, and every nontrivial complex Hayes character
`χ : HayesCharacter F ℂ ℓ M`, every complex root `z` of `hayesLPoly χ` satisfies
`‖z⁻¹‖ = 1 ∨ ‖z⁻¹‖ = Real.sqrt (Nat.card F)`. -/
theorem norm_inv_root_hayesLPoly_eq_one_or_sqrt {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) {χ : HayesCharacter F ℂ ℓ M} (hχ : χ ≠ 1)
    {z : ℂ} (hz : (hayesLPoly χ).IsRoot z) :
    ‖z⁻¹‖ = 1 ∨ ‖z⁻¹‖ = Real.sqrt (Nat.card F) := by
  classical
  let hK := IsFunctionField.ratFunc F
  let ξ := idelicHeckeCharOfHayes hM χ
  have hξ := isIdelicHeckeChar_idelicHeckeCharOfHayes hM χ
  have hnot := not_isNormTwist_idelicHeckeCharOfHayes hM hχ
  have hz0 : z ≠ 0 := fun h0 ↦ by
    rw [IsRoot.def, h0, eval_zero_hayesLPoly hM hχ] at hz; exact one_ne_zero hz
  have hL_eval : (hayesLPoly χ).eval z = 0 := hz.eq_zero
  rw [hayesLPoly_eq_heckeCompleteLPoly_mul hM hχ, eval_mul, eval_mul, mul_eq_zero,
    mul_eq_zero] at hL_eval
  rcases hL_eval with (hhec | hinf) | hfin
  · right
    have hrev0 : (heckeCompleteLRecipPoly hK ξ).eval z⁻¹ = 0 := by
      rw [heckeCompleteLRecipPoly_def, eval_reverse_eq_pow_mul_eval_inv _ (inv_ne_zero hz0),
        inv_inv, hhec, mul_zero]
    have hmem : z⁻¹ ∈ (heckeCompleteLRecipPoly hK ξ).roots :=
      (mem_roots (heckeCompleteLRecipPoly_monic_and_degree hK
        isIntegrallyClosedIn_ratFunc hξ hnot).1.ne_zero).mpr hrev0
    exact norm_root_heckeCompleteLRecipPoly_eq_sqrt hK isIntegrallyClosedIn_ratFunc hξ hnot hmem
  · left
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at hinf
    have hnorm := congrArg norm hinf.symm
    rw [norm_mul, norm_one] at hnorm
    have hc1 : ‖heckePlaceValue hK ξ (Place.infty F)‖ = 1 := by
      by_contra hne
      have hc0 : heckePlaceValue hK ξ (Place.infty F) = 0 := by
        rw [heckePlaceValue_def] at hne ⊢; split_ifs at hne ⊢ <;> simp_all
      rw [hc0, norm_zero, zero_mul] at hnorm; exact zero_ne_one hnorm
    rw [hc1, one_mul] at hnorm
    rw [norm_inv, hnorm, inv_one]
  · left
    rw [eval_prod, Finset.prod_eq_zero_iff] at hfin
    obtain ⟨P, hPS, hP0⟩ := hfin
    have hPi : Irreducible P := (Finset.mem_filter.mp hPS).2
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero,
      dite_eq_left hPi] at hP0
    have hnorm := congrArg norm hP0.symm
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hc1 : ‖heckePlaceValue hK ξ (Place.adicOfIrreducible hPi)‖ = 1 := by
      by_contra hne
      have hc0 : heckePlaceValue hK ξ (Place.adicOfIrreducible hPi) = 0 := by
        rw [heckePlaceValue_def] at hne ⊢; split_ifs at hne ⊢ <;> simp_all
      rw [hc0, norm_zero, zero_mul] at hnorm; exact zero_ne_one hnorm
    rw [hc1, one_mul] at hnorm
    have hz1 : ‖z‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg z) hPi.natDegree_pos.ne').mp hnorm
    rw [norm_inv, hz1, inv_one]

/-- **Unconditional inverse-root factorization of `hayesLPoly χ`** under standard Lean axioms:
for every finite field `F`, every `ℓ : ℕ`, every nonzero modulus `M : F[X]`, and every nontrivial
`χ : HayesCharacter F ℂ ℓ M`, `hayesLPoly χ` factors over `ℂ` into `(hayesLPoly χ).natDegree`
linear factors `1 - C (γ i) * X` with `‖γ i‖ = 1 ∨ ‖γ i‖ = Real.sqrt (Nat.card F)`. -/
theorem hayesLPoly_eq_prod_and_norm_mem {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) {χ : HayesCharacter F ℂ ℓ M} (hχ : χ ≠ 1) :
    ∃ γ : Fin (hayesLPoly χ).natDegree → ℂ,
      hayesLPoly χ = (∏ i, (1 - Polynomial.C (γ i) * Polynomial.X)) ∧
        ∀ i, ‖γ i‖ = 1 ∨ ‖γ i‖ = Real.sqrt (Nat.card F) := by
  obtain ⟨γ, hprod, hroots⟩ :=
    exists_eq_prod_one_sub_C_mul_X_of_eval_zero_eq_one rfl (eval_zero_hayesLPoly hM hχ)
  refine ⟨γ, hprod, fun i ↦ ?_⟩
  simpa [inv_inv] using norm_inv_root_hayesLPoly_eq_one_or_sqrt hM hχ (hroots i)

end HayesWeilRH

end PaperLib.Polynomial
