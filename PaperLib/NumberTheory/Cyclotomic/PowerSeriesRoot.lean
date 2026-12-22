/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved. Released under Apache 2.0 license
as described in the file LICENSE. Authors: The PaperLib contributors -/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.RingTheory.PowerSeries.NthRoot
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Integrality of Power-Series Roots and Cyclotomic Formal Products

This module establishes integrality, field descent, and prime-power congruences for formal power
series over number fields and cyclotomic rings of integers, together with formal Siegel `q`-series
identities and a prime-root divisibility criterion, under standard Lean axioms.

## Main definitions

* `PaperLib.PowerSeries.unitOfConstantCoeffOne`: unit constructor for constant-coefficient-one
  formal power series.
* `PaperLib.NumberField.Cyclotomic.siegelETruncPoly`,
  `PaperLib.NumberField.Cyclotomic.siegelEIntSeries`,
  `PaperLib.NumberField.Cyclotomic.siegelFTruncPoly`,
  `PaperLib.NumberField.Cyclotomic.siegelFSeries`: formal truncated polynomials and Siegel
  `q`-series over integers and cyclotomic rings.

## Main results

* `PaperLib.PowerSeries.coeff_mem_ringOfIntegers_of_pow_mem_of_bounded_den`: integrality of a
  formal `ℓ`-th root over a number field with bounded denominators.
* `PaperLib.PowerSeries.coeff_mem_ringOfIntegers_of_mul_mem_of_pow_mem`: integrality of a formal
  `ℓ`-th root lying in the fraction field of `(𝓞 K)⟦X⟧`.
* `PaperLib.PowerSeries.existsUnique_pow_eq_of_constantCoeff_one` and
  `PaperLib.PowerSeries.coeff_mem_range_of_pow_eq_map`: existence, uniqueness, and field descent
  for `ℓ`-th roots in `1 + X·K⟦X⟧`.
* `PaperLib.PowerSeries.coeff_pow_prime_mem_span`: freshman's dream modulo a prime `ℓ` on `R⟦X⟧`.
* `PaperLib.NumberField.Cyclotomic.prod_siegelEIntSeries_mul_siegelFSeries`: cancellation identity
  between the formal Siegel `E`-series and `F`-series products.
* `PaperLib.NumberField.Cyclotomic.dvd_sub_of_pow_prime_eq_siegelProd`: prime-root divisibility for
  exponents of formal Siegel products over cyclotomic rings of integers.

## References

* D. S. Kubert and S. Lang, *Modular Units*, Grundlehren der mathematischen Wissenschaften 244,
  Springer-Verlag, New York–Berlin, 1981.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  83, Springer-Verlag, New York, 1997.
-/

public noncomputable section

namespace PaperLib.PowerSeries

private lemma valuation_sum_lt {K Γ₀ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {s : Finset ι} {f : ι → K} {g : Γ₀} (hg : 0 < g)
    (hf : ∀ i ∈ s, v (f i) < g) : v (∑ i ∈ s, f i) < g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hg
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (v.map_add _ _) (max_lt (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma exists_nat_exp_of_one_lt {x : WithZero (Multiplicative ℤ)} (hx : 1 < x) :
    ∃ k : ℕ, 0 < k ∧ x = WithZero.exp (k : ℤ) := by
  rcases WithZero.ne_zero_iff_exists.mp (ne_of_gt (lt_trans zero_lt_one hx)) with ⟨u, hu⟩
  have hz : (0 : ℤ) < Multiplicative.toAdd u := WithZero.exp_lt_exp.mp <| by
    simpa [WithZero.exp_zero, WithZero.exp_eq_coe_ofAdd, hu] using hx
  exact ⟨(Multiplicative.toAdd u).toNat, by omega, by
    rw [Int.toNat_of_nonneg (le_of_lt hz), WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd, hu]⟩

/-- If `U ∈ K⟦X⟧` over a number field `K` has bounded denominators and `U ^ ℓ` (`ℓ > 0`) has
integral coefficients, then every coefficient of `U` lies in `𝓞 K`. -/
theorem coeff_mem_ringOfIntegers_of_pow_mem_of_bounded_den
    {K : Type*} [Field K] [NumberField K]
    {U : PowerSeries K} {D ℓ : ℕ} (hD : D ≠ 0) (hℓ : 0 < ℓ)
    (hbound : ∀ n : ℕ, (D : K) * U.coeff n ∈ (algebraMap (NumberField.RingOfIntegers K) K).range)
    (hpow : ∀ n : ℕ, (U ^ ℓ).coeff n ∈ (algebraMap (NumberField.RingOfIntegers K) K).range)
    (n : ℕ) :
    U.coeff n ∈ (algebraMap (NumberField.RingOfIntegers K) K).range := by
  classical
  refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := NumberField.RingOfIntegers K) (K := K) (U.coeff n) fun v ↦ ?_
  by_contra hgt
  push Not at hgt
  have hvD0 : v.valuation K (D : K) ≠ 0 :=
    (Valuation.ne_zero_iff (v.valuation K)).mpr (Nat.cast_ne_zero.mpr hD)
  obtain ⟨d, hd⟩ : ∃ d : ℤ, v.valuation K (D : K) = WithZero.exp d := by
    rcases WithZero.ne_zero_iff_exists.mp hvD0 with ⟨u, hu⟩
    exact ⟨Multiplicative.toAdd u, by rw [← hu, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]⟩
  have hval_le : ∀ m : ℕ, v.valuation K (U.coeff m) ≤ WithZero.exp (-d) := fun m ↦ by
    rcases hbound m with ⟨r, hr⟩
    have hmul : WithZero.exp d * v.valuation K (U.coeff m) ≤ 1 := by
      rw [← hd, ← map_mul, ← hr]; exact v.valuation_le_one r
    have h1 := mul_le_mul_of_nonneg_left hmul
      (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-d))
    rwa [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul,
      mul_one] at h1
  let S : Set ℕ := {k : ℕ | 0 < k ∧ ∃ m : ℕ, v.valuation K (U.coeff m) = WithZero.exp (k : ℤ)}
  have hS_ne : S.Nonempty := by
    rcases exists_nat_exp_of_one_lt hgt with ⟨k, hk, hxk⟩; exact ⟨k, hk, n, hxk⟩
  have hS_bdd : BddAbove S := ⟨(-d).toNat, fun k ⟨_, m, hm⟩ ↦ by
    have : (k : ℤ) ≤ -d := WithZero.exp_le_exp.mp (hm ▸ hval_le m); omega⟩
  let M : ℕ := sSup S
  obtain ⟨hM_pos, hM_att⟩ : 0 < M ∧ ∃ m : ℕ, v.valuation K (U.coeff m) = WithZero.exp (M : ℤ) :=
    Nat.sSup_mem hS_ne hS_bdd
  have hM_max : ∀ m : ℕ, v.valuation K (U.coeff m) ≤ WithZero.exp (M : ℤ) := fun m ↦ by
    by_cases h1 : v.valuation K (U.coeff m) ≤ 1
    · exact le_trans h1 (by rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega))
    · rcases exists_nat_exp_of_one_lt (lt_of_not_ge h1) with ⟨k, hk, hxk⟩
      have hkM : k ≤ M := le_csSup hS_bdd ⟨hk, m, hxk⟩
      rw [hxk]; exact WithZero.exp_le_exp.mpr (by omega)
  let n₀ : ℕ := Nat.find hM_att
  have hn₀ : v.valuation K (U.coeff n₀) = WithZero.exp (M : ℤ) := Nat.find_spec hM_att
  have hmin : ∀ m < n₀, v.valuation K (U.coeff m) < WithZero.exp (M : ℤ) := fun m hm ↦
    lt_of_le_of_ne (hM_max m) (Nat.find_min hM_att hm)
  let l₀ : ℕ →₀ ℕ := (Finset.range ℓ).sum fun i ↦ Finsupp.single i n₀
  have hl₀_apply : ∀ i : ℕ, l₀ i = if i < ℓ then n₀ else 0 := fun i ↦ by
    rw [show l₀ i = ∑ j ∈ Finset.range ℓ, Finsupp.single j n₀ i from
      map_sum (FunLike.evalAddMonoidHom (ℕ →₀ ℕ) i) _ _]
    split_ifs with hi
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [show j ≠ i from fun h ↦ hi (h ▸ Finset.mem_range.mp hj)]
  have hl₀_mem : l₀ ∈ Finset.finsuppAntidiag (Finset.range ℓ) (ℓ * n₀) := by
    rw [Finset.mem_finsuppAntidiag]
    have hsum_l0 : ∑ i ∈ Finset.range ℓ, l₀ i = ℓ * n₀ := by
      have hcongr : ∑ i ∈ Finset.range ℓ, l₀ i = ∑ _i ∈ Finset.range ℓ, n₀ :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hl₀_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h]
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    refine ⟨hsum_l0, ?_⟩
    intro i hi
    rw [Finsupp.mem_support_iff, hl₀_apply] at hi
    by_contra hnot
    exact hi (ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr h) hnot))
  have hdiag_val : v.valuation K (∏ i ∈ Finset.range ℓ, U.coeff (l₀ i)) =
      (WithZero.exp (M : ℤ)) ^ ℓ := by
    rw [map_prod, Finset.prod_congr rfl fun i hi ↦ by
      rw [hl₀_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hi) h), hn₀]]
    simp
  have hoff_lt : ∀ l ∈ (Finset.finsuppAntidiag (Finset.range ℓ) (ℓ * n₀)).erase l₀,
      v.valuation K (∏ i ∈ Finset.range ℓ, U.coeff (l i)) < (WithZero.exp (M : ℤ)) ^ ℓ := by
    intro l hl
    rcases Finset.mem_erase.mp hl with ⟨hne, hmem⟩
    rcases Finset.mem_finsuppAntidiag.mp hmem with ⟨hsum, hsupp⟩
    have hex : ∃ i ∈ Finset.range ℓ, l i < n₀ := by
      by_contra hall; push Not at hall
      have heq_on : ∀ i ∈ Finset.range ℓ, l i = n₀ := fun i hi ↦
        ((Finset.sum_eq_sum_iff_of_le hall).mp (by rw [hsum]; simp) i hi).symm
      apply hne; ext i; rw [hl₀_apply]
      split_ifs with hi
      · exact heq_on i (Finset.mem_range.mpr hi)
      · by_contra hli
        exact hi (Finset.mem_range.mp (hsupp (Finsupp.mem_support_iff.mpr hli)))
    rcases hex with ⟨i₀, hi₀, hlt⟩
    rw [map_prod, ← Finset.mul_prod_erase _ _ hi₀]
    have hprod_le : ∏ i ∈ (Finset.range ℓ).erase i₀, v.valuation K (U.coeff (l i)) ≤
        (WithZero.exp (M : ℤ)) ^ (ℓ - 1) :=
      le_trans (Finset.prod_le_prod fun i _ ↦ hM_max (l i)) <| by
        rw [Finset.prod_const, Finset.card_erase_of_mem hi₀, Finset.card_range]
    have hpos : (0 : WithZero (Multiplicative ℤ)) < (WithZero.exp (M : ℤ)) ^ (ℓ - 1) := by
      rw [← WithZero.exp_nsmul]; exact WithZero.zero_lt_coe _
    have hmul_lt : v.valuation K (U.coeff (l i₀)) *
        ∏ i ∈ (Finset.range ℓ).erase i₀, v.valuation K (U.coeff (l i)) <
        WithZero.exp (M : ℤ) * (WithZero.exp (M : ℤ)) ^ (ℓ - 1) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod_le zero_le)
        (mul_lt_mul_of_pos_right (hmin (l i₀) hlt) hpos)
    rwa [← pow_succ', Nat.sub_add_cancel hℓ] at hmul_lt
  have hrest_lt := valuation_sum_lt (v.valuation K)
    (by rw [← WithZero.exp_nsmul]; exact WithZero.zero_lt_coe _) hoff_lt
  have hpow_val : v.valuation K ((U ^ ℓ).coeff (ℓ * n₀)) = (WithZero.exp (M : ℤ)) ^ ℓ := by
    rw [PowerSeries.coeff_pow, ← Finset.add_sum_erase _ _ hl₀_mem,
      Valuation.map_add_of_distinct_val (v.valuation K) (ne_of_gt (hdiag_val ▸ hrest_lt)),
      hdiag_val, max_eq_left (le_of_lt hrest_lt)]
  rcases hpow (ℓ * n₀) with ⟨r, hr⟩
  have hle1 : (WithZero.exp (M : ℤ)) ^ ℓ ≤ 1 := by
    rw [← hpow_val, ← hr]; exact v.valuation_le_one r
  rw [← WithZero.exp_nsmul, ← WithZero.exp_zero] at hle1
  have hle0 : (ℓ • (M : ℤ)) ≤ 0 := WithZero.exp_le_exp.mp hle1
  rw [nsmul_eq_mul] at hle0
  nlinarith

/-- If `U ∈ K⟦X⟧` over a number field `K` satisfies `A * U = B` for some nonzero
`A, B ∈ (𝓞 K)⟦X⟧` and `U ^ ℓ ∈ (𝓞 K)⟦X⟧` (`ℓ > 0`), then every coefficient of `U` lies in `𝓞 K`.
(Proof via Bourbaki's complete-integrality argument on the leading coefficient of `A ^ (ℓ - 1)`.) -/
theorem coeff_mem_ringOfIntegers_of_mul_mem_of_pow_mem
    {K : Type*} [Field K] [NumberField K]
    {U : PowerSeries K} {A B : PowerSeries (NumberField.RingOfIntegers K)} {ℓ : ℕ}
    (hA : A ≠ 0) (hℓ : 0 < ℓ)
    (hmul : A.map (algebraMap (NumberField.RingOfIntegers K) K) * U =
      B.map (algebraMap (NumberField.RingOfIntegers K) K))
    (hpow : ∀ n : ℕ, (U ^ ℓ).coeff n ∈ (algebraMap (NumberField.RingOfIntegers K) K).range)
    (n : ℕ) :
    U.coeff n ∈ (algebraMap (NumberField.RingOfIntegers K) K).range := by
  classical
  let R := NumberField.RingOfIntegers K
  let ι : R →+* K := algebraMap R K
  let P : PowerSeries R := PowerSeries.mk fun m ↦ (RingHom.mem_range.mp (hpow m)).choose
  have hP_map : P.map ι = U ^ ℓ := by
    ext m
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact (RingHom.mem_range.mp (hpow m)).choose_spec
  let Atilde : PowerSeries R := A ^ (ℓ - 1)
  have hAtilde_ne : Atilde ≠ 0 := pow_ne_zero (ℓ - 1) hA
  have hAtilde_mul : ∀ k : ℕ, ∃ C : PowerSeries R, Atilde.map ι * U ^ k = C.map ι := fun k ↦ by
    let q := k / ℓ
    let r := k % ℓ
    have hkr : k = ℓ * q + r := (Nat.div_add_mod k ℓ).symm
    have hr : r ≤ ℓ - 1 := by
      have : r < ℓ := Nat.mod_lt k hℓ
      omega
    refine ⟨A ^ (ℓ - 1 - r) * B ^ r * P ^ q, ?_⟩
    simp only [Atilde, map_mul, map_pow, hP_map]
    rw [hkr, pow_add, pow_mul, ← hmul, mul_pow]
    calc
      (A.map ι) ^ (ℓ - 1) * ((U ^ ℓ) ^ q * U ^ r)
          = (A.map ι) ^ ((ℓ - 1 - r) + r) * (U ^ r * (U ^ ℓ) ^ q) := by
            rw [Nat.sub_add_cancel hr]; ring
      _ = (A.map ι) ^ (ℓ - 1 - r) * ((A.map ι) ^ r * U ^ r) * (U ^ ℓ) ^ q := by
            rw [pow_add]; ring
  have hex : ∃ m : ℕ, Atilde.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hAtilde_ne (PowerSeries.ext fun m ↦ by simp [h m])
  let m₀ : ℕ := Nat.find hex
  have hm₀ : Atilde.coeff m₀ ≠ 0 := Nat.find_spec hex
  have hm₀_min : ∀ i < m₀, Atilde.coeff i = 0 := fun i hi ↦
    Classical.not_not.mp (Nat.find_min hex hi)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let Q : PowerSeries R :=
      ∑ j ∈ (Finset.range n).attach,
        PowerSeries.monomial j.val (RingHom.mem_range.mp (ih j.val
            (Finset.mem_range.mp j.property))).choose
    have hQ_coeff : ∀ j < n, (Q.map ι).coeff j = U.coeff j := fun j hj ↦ by
      rw [PowerSeries.coeff_map, show Q.coeff j =
          ∑ i ∈ (Finset.range n).attach,
            (PowerSeries.monomial i.val
              (RingHom.mem_range.mp (ih i.val
                  (Finset.mem_range.mp i.property))).choose).coeff j from
        map_sum (PowerSeries.coeff j) _ _, map_sum]
      rw [Finset.sum_eq_single ⟨j, Finset.mem_range.mpr hj⟩]
      · rw [PowerSeries.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact (RingHom.mem_range.mp (ih j hj)).choose_spec
      · intro i _ hij
        have hij' : j ≠ i.val := fun h ↦ hij (Subtype.ext h.symm)
        rw [PowerSeries.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h hij', map_zero]
      · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
    have hQ_coeff_ge : ∀ j ≥ n, (Q.map ι).coeff j = 0 := fun j hj ↦ by
      rw [PowerSeries.coeff_map, show Q.coeff j =
          ∑ i ∈ (Finset.range n).attach,
            (PowerSeries.monomial i.val
              (RingHom.mem_range.mp (ih i.val
                  (Finset.mem_range.mp i.property))).choose).coeff j from
        map_sum (PowerSeries.coeff j) _ _, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hij : j ≠ i.val := by have := Finset.mem_range.mp i.property; omega
      rw [PowerSeries.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h hij, map_zero]
    let W : PowerSeries K := U - Q.map ι
    have hW_lt : ∀ j < n, W.coeff j = 0 := fun j hj ↦ by
      simp [W, hQ_coeff j hj]
    have hW_n : W.coeff n = U.coeff n := by
      simp [W, hQ_coeff_ge n le_rfl]
    have hW_pow_lt : ∀ (k j : ℕ), j < k * n → (W ^ k).coeff j = 0 := fun k ↦ by
      induction k with
      | zero => intro j hj; omega
      | succ k ihk =>
        intro j hj
        have hkn : (k + 1) * n = k * n + n := by ring
        rw [pow_succ, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 < k * n
        · rw [ihk x.1 hx1, zero_mul]
        · have hx2 : x.2 < n := by omega
          rw [hW_lt x.2 hx2, mul_zero]
    have hW_pow_diag : ∀ k : ℕ, (W ^ k).coeff (k * n) = (U.coeff n) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        have hkn : (k + 1) * n = k * n + n := by ring
        rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (k * n, n)]
        · rw [ihk, hW_n, pow_succ]
        · intro x hx hne
          have hsum := Finset.mem_antidiagonal.mp hx
          by_cases hx1 : x.1 < k * n
          · rw [hW_pow_lt k x.1 hx1, zero_mul]
          · by_cases hx2 : x.2 < n
            · rw [hW_lt x.2 hx2, mul_zero]
            · exfalso; exact hne (Prod.ext (by omega) (by omega))
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr (by ring)) hnot
    have hAW_mem : ∀ k : ℕ, ι (Atilde.coeff m₀) * (U.coeff n) ^ k ∈ ι.range := fun k ↦ by
      have hAW : ∃ D : PowerSeries R, Atilde.map ι * W ^ k = D.map ι := by
        have hbinom : Atilde.map ι * W ^ k =
            ∑ j ∈ Finset.range (k + 1),
              ((Nat.choose k j : PowerSeries R) * (-Q) ^ (k - j)).map ι *
                (Atilde.map ι * U ^ j) := by
          rw [show W = U + -(Q.map ι) from sub_eq_add_neg _ _, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [map_mul, map_pow, map_neg, map_natCast]
          ring
        choose C hC using hAtilde_mul
        refine ⟨∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : PowerSeries R) * (-Q) ^ (k - j)) * C j, ?_⟩
        rw [hbinom, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [hC j, map_mul]
      rcases hAW with ⟨D, hD⟩
      have hcoeff : (Atilde.map ι * W ^ k).coeff (m₀ + k * n) =
          ι (Atilde.coeff m₀) * (U.coeff n) ^ k := by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (m₀, k * n)]
        · rw [PowerSeries.coeff_map, hW_pow_diag k]
        · intro x hx hne
          have hsum := Finset.mem_antidiagonal.mp hx
          by_cases hx1 : x.1 < m₀
          · rw [PowerSeries.coeff_map, hm₀_min x.1 hx1, map_zero, zero_mul]
          · by_cases hx2 : x.2 < k * n
            · rw [hW_pow_lt k x.2 hx2, mul_zero]
            · exfalso; exact hne (Prod.ext (by omega) (by omega))
        · intro hnot
          have hmem : (m₀, k * n) ∈ Finset.antidiagonal (m₀ + k * n) :=
            Finset.mem_antidiagonal.mpr rfl
          exact absurd hmem hnot
      rw [← hcoeff, hD, PowerSeries.coeff_map]
      exact ⟨D.coeff (m₀ + k * n), rfl⟩
    refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := R) (K := K) (U.coeff n) fun v ↦ ?_
    by_contra hgt
    push Not at hgt
    rcases exists_nat_exp_of_one_lt hgt with ⟨d, hd, hval⟩
    have ha0 : v.valuation K (ι (Atilde.coeff m₀)) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact fun h0 ↦ hm₀ (IsFractionRing.injective R K (by simpa [ι] using h0))
    rcases WithZero.ne_zero_iff_exists.mp ha0 with ⟨u, hu⟩
    let a : ℤ := Multiplicative.toAdd u
    have ha_eq : v.valuation K (ι (Atilde.coeff m₀)) = WithZero.exp a := by
      rw [← hu, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
    let k : ℕ := (-a).toNat + 1
    rcases hAW_mem k with ⟨r, hr⟩
    have hle1 : v.valuation K (ι (Atilde.coeff m₀) * (U.coeff n) ^ k) ≤ 1 := by
      rw [← hr]; exact v.valuation_le_one r
    rw [Valuation.map_mul, Valuation.map_pow, ha_eq, hval, ← WithZero.exp_nsmul, ← WithZero.exp_add,
      ← WithZero.exp_zero] at hle1
    have hle0 : a + k • (d : ℤ) ≤ 0 := WithZero.exp_le_exp.mp hle1
    rw [nsmul_eq_mul] at hle0
    have hk_ge : -a + 1 ≤ (k : ℤ) := by dsimp [k]; omega
    have hd1 : (1 : ℤ) ≤ (d : ℤ) := by omega
    nlinarith

/-- Over a characteristic-zero field `K`, every power series with constant coefficient `1`
has a unique `ℓ`-th root (`ℓ > 0`) with constant coefficient `1`. -/
theorem existsUnique_pow_eq_of_constantCoeff_one
    {K : Type*} [Field K] [CharZero K]
    {S : PowerSeries K} (hS : PowerSeries.constantCoeff S = 1)
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃! U : PowerSeries K, PowerSeries.constantCoeff U = 1 ∧ U ^ ℓ = S := by
  have : NeZero ℓ := ⟨Nat.ne_of_gt hℓ⟩
  have : Invertible (ℓ : K) := invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hℓ))
  exact PowerSeries.existsUnique_pow_eq (k := ℓ) hS

/-- Field descent for `ℓ`-th roots of power series with constant term `1`: if `U ^ ℓ = S.map φ`
and both `S` and `U` have constant term `1`, then every coefficient of `U` lies in `φ.range`. -/
theorem coeff_mem_range_of_pow_eq_map
    {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (φ : K →+* L) {S : PowerSeries K} (hS : PowerSeries.constantCoeff S = 1)
    {U : PowerSeries L} (hU0 : PowerSeries.constantCoeff U = 1)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hpow : U ^ ℓ = S.map φ) (n : ℕ) :
    U.coeff n ∈ φ.range := by
  obtain ⟨U₀, ⟨hU₀0, hU₀pow⟩, _⟩ := existsUnique_pow_eq_of_constantCoeff_one hS hℓ
  have hSφ : PowerSeries.constantCoeff (S.map φ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hS, map_one]
  obtain ⟨_, _, huniq⟩ := existsUnique_pow_eq_of_constantCoeff_one hSφ hℓ
  have hU_eq : U = U₀.map φ :=
    (huniq U ⟨hU0, hpow⟩).trans
      (huniq (U₀.map φ) ⟨by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff, hU₀0, map_one],
        by rw [← map_pow, hU₀pow]⟩).symm
  rw [hU_eq, PowerSeries.coeff_map]
  exact ⟨U₀.coeff n, rfl⟩

private lemma add_pow_prime_of_cast_eq_zero {S : Type*} [CommRing S] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hchar : (ℓ : S) = 0) (a b : S) :
    (a + b) ^ ℓ = a ^ ℓ + b ^ ℓ := by
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
    Nat.cast_one, mul_one]
  have hℓpos : ℓ = (ℓ - 1) + 1 := (Nat.sub_add_cancel hℓ.pos).symm
  have hsplit : ∑ k ∈ Finset.range ℓ, a ^ k * b ^ (ℓ - k) * (ℓ.choose k : S) =
      (∑ k ∈ Finset.range (ℓ - 1),
        a ^ (k + 1) * b ^ (ℓ - (k + 1)) * (ℓ.choose (k + 1) : S)) + b ^ ℓ := by
    conv_lhs => rw [hℓpos, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      ← hℓpos]
  have hmid : ∑ k ∈ Finset.range (ℓ - 1),
      a ^ (k + 1) * b ^ (ℓ - (k + 1)) * (ℓ.choose (k + 1) : S) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k + 1 < ℓ := by have := Finset.mem_range.mp hk; have := hℓ.one_lt; omega
    obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_self hℓ (Nat.succ_ne_zero k) hk_lt
    rw [hq, Nat.cast_mul, hchar, zero_mul, mul_zero]
  rw [hsplit, hmid, zero_add, add_comm]

private lemma sum_pow_prime_of_cast_eq_zero {S ι : Type*} [CommRing S] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hchar : (ℓ : S) = 0) (s : Finset ι) (g : ι → S) :
    (∑ i ∈ s, g i) ^ ℓ = ∑ i ∈ s, (g i) ^ ℓ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hℓ.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      add_pow_prime_of_cast_eq_zero hℓ hchar, ih]

private lemma coeff_mul_eq_of_agree {R : Type*} [CommRing R] {m : ℕ}
    {f₁ g₁ f₂ g₂ : PowerSeries R}
    (h₁ : ∀ k ≤ m, f₁.coeff k = g₁.coeff k)
    (h₂ : ∀ k ≤ m, f₂.coeff k = g₂.coeff k) :
    ∀ k ≤ m, (f₁ * f₂).coeff k = (g₁ * g₂).coeff k := fun k hk ↦ by
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have := Finset.mem_antidiagonal.mp hx
  rw [h₁ x.1 (by omega), h₂ x.2 (by omega)]

private lemma coeff_pow_eq_of_agree {R : Type*} [CommRing R] {m : ℕ}
    {f g : PowerSeries R} (h : ∀ k ≤ m, f.coeff k = g.coeff k) (r : ℕ) :
    ∀ k ≤ m, (f ^ r).coeff k = (g ^ r).coeff k := by
  induction r with
  | zero => intro k _; simp
  | succ r ih => simpa [pow_succ] using coeff_mul_eq_of_agree ih h

/-- For a prime `ℓ` and any commutative ring `R`, the `m`-th coefficient of `V ^ ℓ` lies in
the ideal generated by `ℓ` whenever `¬ ℓ ∣ m`. -/
theorem coeff_pow_prime_mem_span {R : Type*} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (V : PowerSeries R) {m : ℕ} (hm : ¬ ℓ ∣ m) :
    (V ^ ℓ).coeff m ∈ Ideal.span {(ℓ : R)} := by
  let I : Ideal R := Ideal.span {(ℓ : R)}
  let S := R ⧸ I
  let π : R →+* S := Ideal.Quotient.mk I
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change π ((V ^ ℓ).coeff m) = 0
  rw [← PowerSeries.coeff_map, map_pow]
  have hcharS : (ℓ : S) = 0 := by
    change π (ℓ : R) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
  have hcharP : (ℓ : Polynomial S) = 0 := by
    rw [← Polynomial.C_eq_natCast, hcharS, map_zero]
  let P : Polynomial S := (V.map π).trunc (m + 1)
  have hagree : ∀ k ≤ m, (V.map π).coeff k = (P : PowerSeries S).coeff k := fun k hk ↦ by
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_of_le hk) h]
  rw [coeff_pow_eq_of_agree hagree ℓ m le_rfl, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [show P ^ ℓ = (∑ i ∈ P.support, Polynomial.C (P.coeff i) * Polynomial.X ^ i) ^ ℓ from
      congr_arg (· ^ ℓ) (Polynomial.as_sum_support_C_mul_X_pow P),
    sum_pow_prime_of_cast_eq_zero hℓ hcharP]
  change Polynomial.lcoeff S m _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  change ((Polynomial.C (P.coeff k) * Polynomial.X ^ k) ^ ℓ).coeff m = 0
  rw [mul_pow, ← map_pow, ← pow_mul, Polynomial.coeff_C_mul_X_pow]
  exact ite_eq_right_iff.mpr fun heq ↦ absurd ⟨k, by rw [heq, mul_comm]⟩ hm

/-- Construct a unit of `R⟦X⟧` from a formal power series with constant coefficient `1`. -/
def unitOfConstantCoeffOne {R : Type*} [CommRing R] (f : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 1) : (PowerSeries R)ˣ :=
  (Iff.mpr (PowerSeries.isUnit_iff_constantCoeff (φ := f)) (by rw [hf]; exact isUnit_one)).unit

/-- Definitional unfolding of `PowerSeries.unitOfConstantCoeffOne`. -/
theorem unitOfConstantCoeffOne_def {R : Type*} [CommRing R] (f : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 1) :
    unitOfConstantCoeffOne f hf =
      (Iff.mpr (PowerSeries.isUnit_iff_constantCoeff (φ := f))
        (by rw [hf]; exact isUnit_one)).unit := by
  unfold unitOfConstantCoeffOne; rfl

@[simp]
theorem val_unitOfConstantCoeffOne {R : Type*} [CommRing R] (f : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 1) :
    ((unitOfConstantCoeffOne f hf : (PowerSeries R)ˣ) : PowerSeries R) = f := by
  unfold unitOfConstantCoeffOne; rfl

end PaperLib.PowerSeries

namespace PaperLib.NumberField.Cyclotomic

open PaperLib

/-- Truncated integer polynomial for the Siegel `E`-series associated with residue class `±a`
modulo `p`. -/
def siegelETruncPoly (p a M : ℕ) : Polynomial ℤ :=
  ∏ m ∈ (Finset.Icc 1 M).filter (fun m ↦ m % p = a ∨ m % p = p - a), (1 - Polynomial.X ^ m)

/-- Definitional unfolding of `siegelETruncPoly`. -/
theorem siegelETruncPoly_def (p a M : ℕ) :
    siegelETruncPoly p a M =
      ∏ m ∈ (Finset.Icc 1 M).filter (fun m ↦ m % p = a ∨ m % p = p - a),
        (1 - Polynomial.X ^ m) := by
  unfold siegelETruncPoly; rfl

/-- Formal Siegel `E`-series over `ℤ` for residue class `±a` modulo `p`. -/
def siegelEIntSeries (p a : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (siegelETruncPoly p a n).coeff n

/-- Definitional unfolding of `siegelEIntSeries`. -/
theorem siegelEIntSeries_def (p a : ℕ) :
    siegelEIntSeries p a = PowerSeries.mk fun n ↦ (siegelETruncPoly p a n).coeff n := by
  unfold siegelEIntSeries; rfl

/-- Truncated polynomial for the Siegel `F`-series at `ζ` for index `a` modulo `p`. -/
def siegelFTruncPoly {R : Type*} [CommRing R] (p : ℕ) (ζ : R) (a M : ℕ) : Polynomial R :=
  ∏ n ∈ Finset.Icc 1 M,
    ((1 - Polynomial.C (ζ ^ a) * Polynomial.X ^ n) *
      (1 - Polynomial.C (ζ ^ (p - a)) * Polynomial.X ^ n))

/-- Definitional unfolding of `siegelFTruncPoly`. -/
theorem siegelFTruncPoly_def {R : Type*} [CommRing R] (p : ℕ) (ζ : R) (a M : ℕ) :
    siegelFTruncPoly p ζ a M =
      ∏ n ∈ Finset.Icc 1 M,
        ((1 - Polynomial.C (ζ ^ a) * Polynomial.X ^ n) *
          (1 - Polynomial.C (ζ ^ (p - a)) * Polynomial.X ^ n)) := by
  unfold siegelFTruncPoly; rfl

/-- Formal Siegel `F`-series over a commutative ring `R` at `ζ` for index `a` modulo `p`. -/
def siegelFSeries {R : Type*} [CommRing R] (p : ℕ) (ζ : R) (a : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (siegelFTruncPoly p ζ a n).coeff n

/-- Definitional unfolding of `siegelFSeries`. -/
theorem siegelFSeries_def {R : Type*} [CommRing R] (p : ℕ) (ζ : R) (a : ℕ) :
    siegelFSeries p ζ a = PowerSeries.mk fun n ↦ (siegelFTruncPoly p ζ a n).coeff n := by
  unfold siegelFSeries; rfl

private lemma coeff_mul_one_sub_C_mul_X_pow_of_lt {R : Type*} [CommRing R]
    (P : Polynomial R) (c : R) {m k : ℕ} (hmk : m < k) :
    (P * (1 - Polynomial.C c * Polynomial.X ^ k)).coeff m = P.coeff m := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, ← mul_assoc,
    Polynomial.coeff_mul_X_pow', ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hmk), sub_zero]

private lemma coeff_mul_prod_one_sub_of_lt {R : Type*} [CommRing R]
    (P : Polynomial R) (s : Finset ℕ) (c : ℕ → R) {m : ℕ} (hs : ∀ k ∈ s, m < k) :
    (P * ∏ k ∈ s, (1 - Polynomial.C (c k) * Polynomial.X ^ k)).coeff m = P.coeff m := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc,
      ih _ fun k hk ↦ hs k (Finset.mem_insert_of_mem hk),
      coeff_mul_one_sub_C_mul_X_pow_of_lt P (c a) (hs a (Finset.mem_insert_self a s))]

private lemma Icc_one_eq_union_Ioc {m M : ℕ} (hm : m ≤ M) :
    Finset.Icc 1 M = Finset.Icc 1 m ∪ Finset.Ioc m M := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega

private lemma disjoint_Icc_Ioc (m M : ℕ) : Disjoint (Finset.Icc 1 m) (Finset.Ioc m M) := by
  rw [Finset.disjoint_left]
  intro k hk1 hk2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2; omega

/-- The `m`-th coefficient of `siegelEIntSeries p a` stabilizes at any truncation `M ≥ m`. -/
theorem siegelEIntSeries_coeff_eq_trunc {p a m M : ℕ} (hm : m ≤ M) :
    (siegelEIntSeries p a).coeff m = (siegelETruncPoly p a M).coeff m := by
  rw [siegelEIntSeries_def, PowerSeries.coeff_mk, siegelETruncPoly_def, siegelETruncPoly_def,
    Icc_one_eq_union_Ioc hm, Finset.filter_union,
    Finset.prod_union ((disjoint_Icc_Ioc m M).mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]
  symm
  simpa using coeff_mul_prod_one_sub_of_lt
    (∏ k ∈ (Finset.Icc 1 m).filter (fun k ↦ k % p = a ∨ k % p = p - a), (1 - Polynomial.X ^ k))
    ((Finset.Ioc m M).filter (fun k ↦ k % p = a ∨ k % p = p - a))
    (fun _ ↦ (1 : ℤ)) (fun k hk ↦ (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).1)

@[simp]
theorem siegelEIntSeries_constantCoeff (p a : ℕ) :
    PowerSeries.constantCoeff (siegelEIntSeries p a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, siegelEIntSeries_def, PowerSeries.coeff_mk,
    siegelETruncPoly_def]; simp

/-- The linear coefficient of `siegelEIntSeries p a` for `1 ≤ a` and `2 * a < p`. -/
theorem siegelEIntSeries_coeff_one {p a : ℕ} (ha1 : 1 ≤ a) (ha2 : 2 * a < p) :
    (siegelEIntSeries p a).coeff 1 = if a = 1 then -1 else 0 := by
  rw [siegelEIntSeries_coeff_eq_trunc (M := 1) le_rfl, siegelETruncPoly_def,
    show Finset.Icc 1 1 = {1} by decide]
  have hmod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  split_ifs with ha
  · subst ha
    have hfilt : ({1} : Finset ℕ).filter (fun m ↦ m % p = 1 ∨ m % p = p - 1) = {1} := by
      ext m; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; exact Or.inl hmod
    rw [hfilt, Finset.prod_singleton, pow_one, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X]; norm_num
  · have hfilt : ({1} : Finset ℕ).filter (fun m ↦ m % p = a ∨ m % p = p - a) = ∅ := by
      ext m; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl; rw [hmod]; omega
    rw [hfilt, Finset.prod_empty, Polynomial.coeff_one]; norm_num

/-- The `m`-th coefficient of `siegelFSeries p ζ a` stabilizes at any truncation `M ≥ m`. -/
theorem siegelFSeries_coeff_eq_trunc {R : Type*} [CommRing R] (p : ℕ) (ζ : R) (a : ℕ)
    {m M : ℕ} (hm : m ≤ M) :
    (siegelFSeries p ζ a).coeff m = (siegelFTruncPoly p ζ a M).coeff m := by
  rw [siegelFSeries_def, PowerSeries.coeff_mk, siegelFTruncPoly_def, siegelFTruncPoly_def,
    Icc_one_eq_union_Ioc hm, Finset.prod_union (disjoint_Icc_Ioc m M)]
  conv_rhs => rw [Finset.prod_mul_distrib (s := Finset.Ioc m M), ← mul_assoc]
  symm
  rw [coeff_mul_prod_one_sub_of_lt _ _ (fun _ ↦ ζ ^ (p - a))
      (fun k hk ↦ (Finset.mem_Ioc.mp hk).1),
    coeff_mul_prod_one_sub_of_lt _ _ (fun _ ↦ ζ ^ a)
      (fun k hk ↦ (Finset.mem_Ioc.mp hk).1)]

@[simp]
theorem siegelFSeries_constantCoeff {R : Type*} [CommRing R] (p : ℕ) (ζ : R) (a : ℕ) :
    PowerSeries.constantCoeff (siegelFSeries p ζ a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, siegelFSeries_def, PowerSeries.coeff_mk,
    siegelFTruncPoly_def]; simp

/-- The linear coefficient of `siegelFSeries p ζ a` is `-(ζ ^ a + ζ ^ (p - a))`. -/
theorem siegelFSeries_coeff_one {R : Type*} [CommRing R] (p : ℕ) (ζ : R) (a : ℕ) :
    (siegelFSeries p ζ a).coeff 1 = -(ζ ^ a + ζ ^ (p - a)) := by
  rw [siegelFSeries_coeff_eq_trunc p ζ a (M := 1) le_rfl, siegelFTruncPoly_def,
    show Finset.Icc 1 1 = {1} by decide, Finset.prod_singleton, pow_one]
  have hexp : (1 - Polynomial.C (ζ ^ a) * Polynomial.X) *
      (1 - Polynomial.C (ζ ^ (p - a)) * Polynomial.X) =
      1 - Polynomial.C (ζ ^ a + ζ ^ (p - a)) * Polynomial.X +
        Polynomial.C (ζ ^ a * ζ ^ (p - a)) * Polynomial.X ^ 2 := by
    rw [map_add, map_mul]; ring
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  simp

/-- Functoriality of `siegelFSeries` under ring homomorphisms. -/
theorem map_siegelFSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : ℕ) (ζ : R) (a : ℕ) :
    (siegelFSeries p ζ a).map φ = siegelFSeries p (φ ζ) a := by
  ext n
  rw [PowerSeries.coeff_map, siegelFSeries_def, siegelFSeries_def, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, ← Polynomial.coeff_map, siegelFTruncPoly_def, siegelFTruncPoly_def]
  simp [Polynomial.map_prod, map_pow]

private lemma agreeUpTo_prod {R ι : Type*} [CommRing R] {M : ℕ} (s : Finset ι)
    (f g : ι → PowerSeries R) (h : ∀ i ∈ s, ∀ k ≤ M, (f i).coeff k = (g i).coeff k) :
    ∀ k ≤ M, (∏ i ∈ s, f i).coeff k = (∏ i ∈ s, g i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k _; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact PowerSeries.coeff_mul_eq_of_agree (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma map_aeval_prod_one_sub_C_X_pow {S : Type*} [CommRing S] (p : ℕ) (z : S) :
    ((∏ j ∈ Finset.range p, (1 - Polynomial.C (Polynomial.X ^ j : Polynomial ℤ) * Polynomial.X)) -
        (1 - Polynomial.X ^ p)).map (Polynomial.aeval z).toRingHom =
      (∏ j ∈ Finset.range p, (1 - Polynomial.C (z ^ j) * Polynomial.X)) -
        (1 - Polynomial.X ^ p) := by
  simp [Polynomial.map_prod, map_pow]

private lemma prod_one_sub_C_zeta_pow_X {R : Type*} [CommRing R]
    {p : ℕ} (hp : p.Prime) {ζ : R} (hζsum : ∑ j ∈ Finset.range p, ζ ^ j = 0) :
    ∏ j ∈ Finset.range p, (1 - Polynomial.C (ζ ^ j) * Polynomial.X) = 1 - Polynomial.X ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let P_univ : Polynomial (Polynomial ℤ) :=
    (∏ j ∈ Finset.range p, (1 - Polynomial.C (Polynomial.X ^ j) * Polynomial.X)) -
      (1 - Polynomial.X ^ p)
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let ζ₀ : CyclotomicField p ℚ := IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)
  have hζ₀ : IsPrimitiveRoot ζ₀ p := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  have hK₀_zero : P_univ.map (Polynomial.aeval ζ₀).toRingHom = 0 := by
    rw [show P_univ.map (Polynomial.aeval ζ₀).toRingHom =
        (∏ j ∈ Finset.range p, (1 - Polynomial.C (ζ₀ ^ j) * Polynomial.X)) -
          (1 - Polynomial.X ^ p) from map_aeval_prod_one_sub_C_X_pow p ζ₀, sub_eq_zero]
    let f : Polynomial (CyclotomicField p ℚ) :=
      ∏ j ∈ Finset.range p, (1 - Polynomial.C (ζ₀ ^ j) * Polynomial.X)
    let g : Polynomial (CyclotomicField p ℚ) := 1 - Polynomial.X ^ p
    have hdeg_lin : ∀ j : ℕ, (1 - Polynomial.C (ζ₀ ^ j) * Polynomial.X).natDegree ≤ 1 := fun j ↦ by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_one]; exact Nat.zero_le 1
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X])
    have hdeg_f : f.natDegree ≤ p :=
      le_trans (Polynomial.natDegree_prod_le _ _)
        (le_trans (Finset.sum_le_sum fun j _ ↦ hdeg_lin j) (by simp))
    have hdeg_g : g.natDegree ≤ p := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · rw [Polynomial.natDegree_one]; exact Nat.zero_le p
      · rw [Polynomial.natDegree_X_pow]
    have hdeg_sub : (f - g).natDegree ≤ p :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg_f hdeg_g)
    classical
    let roots : Finset (CyclotomicField p ℚ) := insert 0 ((Finset.range p).image (fun k ↦ ζ₀ ^ k))
    have hcard : roots.card = p + 1 := by
      have h0not : (0 : CyclotomicField p ℚ) ∉ (Finset.range p).image (fun k ↦ ζ₀ ^ k) := by
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
        exact fun k _ hk ↦ hζ₀.ne_zero hp.ne_zero (eq_zero_of_pow_eq_zero hk)
      rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injOn, Finset.card_range]
      exact fun a ha b hb hab ↦ hζ₀.injOn_pow ha hb hab
    have hvan : ∀ x ∈ roots, (f - g).eval x = 0 := by
      intro x hx
      rw [Polynomial.eval_sub, sub_eq_zero]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [f, g, hp.ne_zero, Polynomial.eval_prod]
      · rcases Finset.mem_image.mp hx' with ⟨k, hk, rfl⟩
        have hg0 : g.eval (ζ₀ ^ k) = 0 := by
          simp only [g, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
            Polynomial.eval_X]
          rw [← pow_mul, mul_comm k p, pow_mul, hζ₀.pow_eq_one, one_pow, sub_self]
        rw [hg0]
        simp only [f, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.mod_lt (p - k) hp.pos)) ?_
        have hsum_dvd : p ∣ (p - k) % p + k := by
          have hklt : k < p := Finset.mem_range.mp hk
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel (le_of_lt hklt)]
        rw [← pow_add, (hζ₀.pow_eq_one_iff_dvd _).mpr hsum_dvd, sub_self]
    by_contra hne
    have hsub0 : f - g ≠ 0 := sub_ne_zero.mpr hne
    have hcard_le : roots.card ≤ (f - g).roots.card :=
      Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr fun x hx ↦
        (Polynomial.mem_roots hsub0).mpr (hvan x hx))
    have := Polynomial.card_roots' (f - g)
    omega
  have hPhi_monic : (Polynomial.cyclotomic p ℤ).Monic := Polynomial.cyclotomic.monic p ℤ
  have hcoeff_dvd : ∀ k : ℕ, Polynomial.cyclotomic p ℤ ∣ P_univ.coeff k := fun k ↦ by
    have hev0 : Polynomial.aeval ζ₀ (P_univ.coeff k) = 0 := by
      have := congr_arg (fun q ↦ q.coeff k) hK₀_zero
      simpa [Polynomial.coeff_map] using this
    let rem : Polynomial ℤ := P_univ.coeff k %ₘ Polynomial.cyclotomic p ℤ
    have hrem0 : Polynomial.aeval ζ₀ (rem.map (Int.castRingHom ℚ)) = 0 := by
      have hphi0 : Polynomial.aeval ζ₀ (Polynomial.cyclotomic p ℤ) = 0 := by
        rw [Polynomial.cyclotomic_prime, map_sum]
        simpa using hζ₀.geom_sum_eq_zero hp.one_lt
      have hdiv := congr_arg (Polynomial.aeval ζ₀)
        (Polynomial.modByMonic_add_div (P_univ.coeff k) (Polynomial.cyclotomic p ℤ))
      simp only [map_add, map_mul, hphi0, zero_mul, add_zero] at hdiv
      have hrem_ev : Polynomial.aeval ζ₀ rem = 0 := hdiv.trans hev0
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ (CyclotomicField p ℚ)).comp (Int.castRingHom ℚ) =
          algebraMap ℤ (CyclotomicField p ℚ) := Subsingleton.elim _ _
      rw [hcomp]
      exact hrem_ev
    have hdvd_rat : Polynomial.cyclotomic p ℚ ∣ rem.map (Int.castRingHom ℚ) := by
      rw [hζ₀.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hp.pos)]
      exact minpoly.dvd ℚ ζ₀ hrem0
    have hrem_zero : rem = 0 := by
      by_contra hne
      have hPhi_ne1 : Polynomial.cyclotomic p ℤ ≠ 1 := by
        intro h1
        have hdeg1 := congr_arg Polynomial.natDegree h1
        rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_one,
          Nat.totient_prime hp] at hdeg1
        have := hp.two_le; omega
      have hlt : rem.natDegree < (Polynomial.cyclotomic p ℤ).natDegree :=
        Polynomial.natDegree_modByMonic_lt _ hPhi_monic hPhi_ne1
      have hmap_ne : rem.map (Int.castRingHom ℚ) ≠ 0 := fun h0 ↦
        hne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
      have hle := Polynomial.natDegree_le_of_dvd hdvd_rat hmap_ne
      have hdeg_le : (rem.map (Int.castRingHom ℚ)).natDegree ≤ rem.natDegree :=
        Polynomial.natDegree_map_le
      rw [Polynomial.natDegree_cyclotomic] at hle hlt; omega
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hPhi_monic).mp hrem_zero
  rw [← sub_eq_zero, ← map_aeval_prod_one_sub_C_X_pow p ζ]
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_zero]
  rcases hcoeff_dvd k with ⟨q, hq⟩
  rw [hq, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.cyclotomic_prime, map_sum]
  simp [hζsum]

private lemma two_mul_half_pred {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    2 * ((p - 1) / 2) = p - 1 := by
  rcases hp.odd_of_ne_two (by omega) with ⟨k, hk⟩; omega

/-- Formal cancellation identity between the Siegel `E`-series and `F`-series products. -/
theorem prod_siegelEIntSeries_mul_siegelFSeries {R : Type*} [CommRing R]
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {ζ : R}
    (hζsum : ∑ j ∈ Finset.range p, ζ ^ j = 0) :
    (∏ a : Fin ((p - 1) / 2), (siegelEIntSeries p (a.val + 1)).map (Int.castRingHom R)) *
      (∏ a : Fin ((p - 1) / 2), siegelFSeries p ζ (a.val + 1)) = 1 := by
  have h2h := two_mul_half_pred hp hp2
  ext M
  let E_M : Polynomial R :=
    ∏ a : Fin ((p - 1) / 2), (siegelETruncPoly p (a.val + 1) M).map (Int.castRingHom R)
  let F_M : Polynomial R := ∏ a : Fin ((p - 1) / 2), siegelFTruncPoly p ζ (a.val + 1) M
  let D_M : Polynomial R := ∏ n ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ n)
  have hE_agree : ∀ k ≤ M,
      (∏ a : Fin ((p - 1) / 2),
        (siegelEIntSeries p (a.val + 1)).map (Int.castRingHom R)).coeff k =
      (E_M : PowerSeries R).coeff k := fun k hk ↦ by
    have hE_coe :
        (∏ a : Fin ((p - 1) / 2),
          ((siegelETruncPoly p (a.val + 1) M).map (Int.castRingHom R) : PowerSeries R)) =
          (E_M : PowerSeries R) :=
      (map_prod (Polynomial.coeToPowerSeries.ringHom (R := R))
        (fun a : Fin ((p - 1) / 2) ↦
          (siegelETruncPoly p (a.val + 1) M).map (Int.castRingHom R)) Finset.univ).symm
    rw [agreeUpTo_prod (M := M) Finset.univ _
      (fun a : Fin ((p - 1) / 2) ↦
        ((siegelETruncPoly p (a.val + 1) M).map (Int.castRingHom R) : PowerSeries R))
      (fun a _ j hj ↦ by
        rw [PowerSeries.coeff_map, siegelEIntSeries_coeff_eq_trunc hj, Polynomial.coeff_coe,
          Polynomial.coeff_map]) k hk,
      hE_coe]
  have hF_agree : ∀ k ≤ M,
      (∏ a : Fin ((p - 1) / 2), siegelFSeries p ζ (a.val + 1)).coeff k =
      (F_M : PowerSeries R).coeff k := fun k hk ↦ by
    have hF_coe :
        (∏ a : Fin ((p - 1) / 2), (siegelFTruncPoly p ζ (a.val + 1) M : PowerSeries R)) =
          (F_M : PowerSeries R) :=
      (map_prod (Polynomial.coeToPowerSeries.ringHom (R := R))
        (fun a : Fin ((p - 1) / 2) ↦ siegelFTruncPoly p ζ (a.val + 1) M) Finset.univ).symm
    rw [agreeUpTo_prod (M := M) Finset.univ _
      (fun a : Fin ((p - 1) / 2) ↦ (siegelFTruncPoly p ζ (a.val + 1) M : PowerSeries R))
      (fun a _ j hj ↦ by rw [siegelFSeries_coeff_eq_trunc p ζ (a.val + 1) hj, Polynomial.coeff_coe])
      k hk, hF_coe]
  have hE_eq : E_M = ∏ m ∈ (Finset.Icc 1 M).filter (fun m ↦ ¬ p ∣ m), (1 - Polynomial.X ^ m) := by
    have hZ : ∏ a : Fin ((p - 1) / 2), siegelETruncPoly p (a.val + 1) M =
        ∏ m ∈ (Finset.Icc 1 M).filter (fun m ↦ ¬ p ∣ m), (1 - Polynomial.X ^ m) := by
      simp only [siegelETruncPoly_def]
      rw [← Finset.prod_biUnion]
      · congr 1; ext m
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨a, hmIcc, hmod⟩ ↦ ⟨hmIcc, fun hdvd ↦ by
            have := Nat.mod_eq_zero_of_dvd hdvd; omega⟩, fun ⟨hmIcc, hndvd⟩ ↦ ?_⟩
        have hm0 : m % p ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
        have hmlt : m % p < p := Nat.mod_lt m hp.pos
        by_cases hle : m % p ≤ (p - 1) / 2
        · exact ⟨⟨m % p - 1, by omega⟩, hmIcc, Or.inl (by dsimp; omega)⟩
        · exact ⟨⟨p - m % p - 1, by omega⟩, hmIcc, Or.inr (by dsimp; omega)⟩
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro m hma hmb
        have ha := (Finset.mem_filter.mp hma).2; have hb := (Finset.mem_filter.mp hmb).2
        have : a.val ≠ b.val := fun h ↦ hab (Fin.ext h); omega
    simpa [E_M, Polynomial.map_prod] using congr_arg (Polynomial.map (Int.castRingHom R)) hZ
  have hDF : D_M * F_M = ∏ n ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (p * n)) := by
    have hF_eq : F_M = ∏ n ∈ Finset.Icc 1 M,
        ∏ j ∈ Finset.Icc 1 (p - 1), (1 - Polynomial.C (ζ ^ j) * Polynomial.X ^ n) := by
      simp only [F_M, siegelFTruncPoly_def]; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      let h := (p - 1) / 2
      have hsplit : Finset.Icc 1 (p - 1) = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [Finset.prod_mul_distrib, hsplit, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_bij (fun (a : Fin h) _ ↦ a.val + 1)
          (fun a _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun a _ b _ hab ↦ Fin.ext (by omega))
          (fun j hj ↦ ⟨⟨j - 1, by simp only [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
            by simp only [Finset.mem_Icc] at hj; dsimp; omega⟩) (fun _ _ ↦ rfl)
      · refine Finset.prod_bij (fun (a : Fin h) _ ↦ p - (a.val + 1))
          (fun a _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun a _ b _ hab ↦ Fin.ext (by omega))
          (fun j hj ↦ ⟨⟨p - j - 1, by simp only [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
            by simp only [Finset.mem_Icc] at hj; dsimp; omega⟩) (fun _ _ ↦ rfl)
    rw [hF_eq, show D_M = ∏ n ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ n) from rfl,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h1 := congr_arg (fun q : Polynomial R ↦ q.comp (Polynomial.X ^ n))
      (prod_one_sub_C_zeta_pow_X hp hζsum)
    simp only [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp, ← pow_mul, mul_comm n p] at h1
    rwa [hrange, Finset.prod_insert (by simp), pow_zero, map_one, one_mul] at h1
  have hEDF : ∀ k ≤ M, (D_M * (E_M * F_M)).coeff k = D_M.coeff k := by
    rw [show D_M * (E_M * F_M) = E_M * ∏ n ∈ Finset.Icc 1 M, (1 - Polynomial.X ^ (p * n)) by
      rw [← hDF]; ring, hE_eq,
      ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 M) (fun n ↦ p * n ≤ M)]
    have hpart1 :
        ∏ n ∈ (Finset.Icc 1 M).filter (fun n ↦ p * n ≤ M),
            (1 - Polynomial.X ^ (p * n) : Polynomial R) =
          ∏ m ∈ (Finset.Icc 1 M).filter (fun m ↦ p ∣ m), (1 - Polynomial.X ^ m) := by
      refine Finset.prod_bij (fun n _ ↦ p * n)
        (fun n hn ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          exact ⟨⟨by nlinarith [hp.two_le], hn.2⟩, dvd_mul_right p n⟩)
        (fun _ _ _ _ hab ↦ mul_left_cancel₀ hp.ne_zero hab)
        (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          rcases hm.2 with ⟨n, rfl⟩
          exact ⟨n, by simp only [Finset.mem_filter, Finset.mem_Icc]
                       exact ⟨⟨by nlinarith [hp.two_le], by nlinarith [hp.two_le]⟩, hm.1.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← mul_assoc, hpart1, mul_comm (∏ m ∈ (Finset.Icc 1 M).filter (fun m ↦ ¬ p ∣ m), _),
      Finset.prod_filter_mul_prod_filter_not]
    intro k hk
    have hstep : ∀ s : Finset ℕ, (∀ n ∈ s, k < p * n) →
        (D_M * ∏ n ∈ s, (1 - Polynomial.X ^ (p * n))).coeff k = D_M.coeff k := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ← mul_assoc, mul_right_comm]
        have := coeff_mul_one_sub_C_mul_X_pow_of_lt
          (D_M * ∏ n ∈ s, (1 - Polynomial.X ^ (p * n))) (1 : R)
          (hs a (Finset.mem_insert_self a s))
        simp only [map_one, one_mul] at this
        rw [this, ih fun n hn ↦ hs n (Finset.mem_insert_of_mem hn)]
    exact hstep _ fun n hn ↦ by have := not_le.mp (Finset.mem_filter.mp hn).2; omega
  have hD_unit : IsUnit (D_M : PowerSeries R) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    have : D_M.eval 0 = 1 := by
      simp only [D_M, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact Finset.prod_eq_one fun n hn ↦ by
        rw [zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1), sub_zero]
    rw [this]; exact isUnit_one
  rcases hD_unit with ⟨uD, huD⟩
  have hEF_one : (E_M * F_M : PowerSeries R).coeff M = (1 : PowerSeries R).coeff M := by
    have hinv := PowerSeries.coeff_mul_eq_of_agree (m := M)
      (f₁ := ((uD⁻¹ : (PowerSeries R)ˣ) : PowerSeries R))
      (g₁ := ((uD⁻¹ : (PowerSeries R)ˣ) : PowerSeries R))
      (f₂ := ((uD : (PowerSeries R)ˣ) : PowerSeries R) *
        ((E_M : PowerSeries R) * (F_M : PowerSeries R)))
      (g₂ := ((uD : (PowerSeries R)ˣ) : PowerSeries R) * (1 : PowerSeries R))
      (fun _ _ ↦ rfl)
      (fun k hk ↦ by
        rw [huD, mul_one, ← Polynomial.coe_mul, ← Polynomial.coe_mul, Polynomial.coeff_coe,
          Polynomial.coeff_coe]; exact hEDF k hk) M le_rfl
    simpa [← mul_assoc, Units.inv_mul] using hinv
  rw [PowerSeries.coeff_mul_eq_of_agree hE_agree hF_agree M le_rfl, hEF_one]

private def unitOneSubgroup (R : Type*) [CommRing R] : Subgroup (PowerSeries R)ˣ where
  carrier := {u | PowerSeries.constantCoeff (u : PowerSeries R) = 1}
  mul_mem' {a b} ha hb := by
    change PowerSeries.constantCoeff ((a * b : (PowerSeries R)ˣ) : PowerSeries R) = 1
    rw [Units.val_mul, map_mul, ha, hb, mul_one]
  one_mem' := by
    change PowerSeries.constantCoeff ((1 : (PowerSeries R)ˣ) : PowerSeries R) = 1
    simp
  inv_mem' {a} ha := by
    change PowerSeries.constantCoeff ((a⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = 1
    have h := congr_arg PowerSeries.constantCoeff (Units.mul_inv a)
    rw [map_mul, map_one, ha, one_mul] at h
    exact h

private def coeffOneHom (R : Type*) [CommRing R] : unitOneSubgroup R →* Multiplicative R where
  toFun u := Multiplicative.ofAdd ((u.val : PowerSeries R).coeff 1)
  map_one' := by
    change Multiplicative.ofAdd ((1 : PowerSeries R).coeff 1) = Multiplicative.ofAdd 0
    simp
  map_mul' a b := by
    change Multiplicative.ofAdd (((a.val : PowerSeries R) * (b.val : PowerSeries R)).coeff 1) =
      Multiplicative.ofAdd ((a.val : PowerSeries R).coeff 1) *
        Multiplicative.ofAdd ((b.val : PowerSeries R).coeff 1)
    have hmul : ((a.val : PowerSeries R) * (b.val : PowerSeries R)).coeff 1 =
        (a.val : PowerSeries R).coeff 1 + (b.val : PowerSeries R).coeff 1 := by
      have ha : PowerSeries.constantCoeff (a.val : PowerSeries R) = 1 := a.property
      have hb : PowerSeries.constantCoeff (b.val : PowerSeries R) = 1 := b.property
      rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
        Finset.sum_pair (by decide)]
      dsimp only
      rw [PowerSeries.coeff_zero_eq_constantCoeff, ha, hb, one_mul, mul_one, add_comm]
    rw [hmul, ofAdd_add]

private lemma coeff_one_sub_X_pow_pow {m r : ℕ} (hm : 1 ≤ m) :
    (((1 - Polynomial.X ^ m : Polynomial ℤ) ^ r).coeff 0 = 1) ∧
    (∀ k, 0 < k → k < m → ((1 - Polynomial.X ^ m : Polynomial ℤ) ^ r).coeff k = 0) ∧
    (((1 - Polynomial.X ^ m : Polynomial ℤ) ^ r).coeff m = -(r : ℤ)) := by
  induction r with
  | zero =>
    refine ⟨by simp, fun k hk0 _ ↦ ?_, ?_⟩
    · rw [pow_zero, Polynomial.coeff_one]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    · rw [pow_zero, Polynomial.coeff_one]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  | succ r ih =>
    rcases ih with ⟨ih0, ihmid, ihm⟩
    have hstep : ∀ k : ℕ, ((1 - Polynomial.X ^ m : Polynomial ℤ) ^ (r + 1)).coeff k =
        ((1 - Polynomial.X ^ m : Polynomial ℤ) ^ r).coeff k -
          if m ≤ k then ((1 - Polynomial.X ^ m : Polynomial ℤ) ^ r).coeff (k - m) else 0 :=
      fun k ↦ by
        rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
    refine ⟨by rw [hstep 0, ite_eq_right_iff.mpr (by omega), sub_zero, ih0],
      fun k hk0 hkm ↦ by rw [hstep k, ite_eq_right_iff.mpr (by omega), sub_zero, ihmid k hk0 hkm],
      by rw [hstep m, ite_eq_left_iff.mpr (by omega), Nat.sub_self, ih0, ihm]; push_cast; ring⟩

private lemma supportedOnMultiples_mul {ℓ : ℕ} {P Q : Polynomial ℤ}
    (hP : ∀ k, ¬ ℓ ∣ k → P.coeff k = 0) (hQ : ∀ k, ¬ ℓ ∣ k → Q.coeff k = 0) :
    ∀ k, ¬ ℓ ∣ k → (P * Q).coeff k = 0 := fun k hk ↦ by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hx
  by_cases h1 : ℓ ∣ x.1
  · rw [hQ x.2 (fun h2 ↦ hk (hsum ▸ dvd_add h1 h2)), mul_zero]
  · rw [hP x.1 h1, zero_mul]

private lemma supportedOnMultiples_pow {ℓ : ℕ} {P : Polynomial ℤ}
    (hP : ∀ k, ¬ ℓ ∣ k → P.coeff k = 0) (r : ℕ) :
    ∀ k, ¬ ℓ ∣ k → (P ^ r).coeff k = 0 := by
  induction r with
  | zero =>
    intro k hk; rw [pow_zero, Polynomial.coeff_one]
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd (h0 ▸ dvd_zero ℓ) hk
  | succ r ih => rw [pow_succ]; exact supportedOnMultiples_mul ih hP

private lemma supportedOnMultiples_prod {ι : Type*} {ℓ : ℕ} (s : Finset ι)
    (P : ι → Polynomial ℤ) (hP : ∀ i ∈ s, ∀ k, ¬ ℓ ∣ k → (P i).coeff k = 0) :
    ∀ k, ¬ ℓ ∣ k → (∏ i ∈ s, P i).coeff k = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k hk; rw [Finset.prod_empty, Polynomial.coeff_one]
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd (h0 ▸ dvd_zero ℓ) hk
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact supportedOnMultiples_mul (hP a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))

/-- Prime-root divisibility for formal Siegel products over a cyclotomic ring of integers:
if the `ℓ`-th power of a unit power series with constant coefficient `1` over `𝓞 K` equals
a product of integer powers of the Siegel `E`-series and `F`-series, then there is `c : ℤ`
such that `ℓ ∣ e a - c` and `ℓ ∣ f a - c` for all `a : Fin ((p - 1) / 2)`. -/
theorem dvd_sub_of_pow_prime_eq_siegelProd
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {ℓ : ℕ} (hℓ : ℓ.Prime)
    {e f : Fin ((p - 1) / 2) → ℤ}
    {U : PowerSeries (NumberField.RingOfIntegers K)}
    (hU0 : PowerSeries.constantCoeff U = 1)
    (hU : (PowerSeries.unitOfConstantCoeffOne U hU0) ^ ℓ =
      (∏ a : Fin ((p - 1) / 2),
        (PowerSeries.unitOfConstantCoeffOne
          ((siegelEIntSeries p (a.val + 1)).map (Int.castRingHom (NumberField.RingOfIntegers K)))
          (by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
              PowerSeries.coeff_zero_eq_constantCoeff, siegelEIntSeries_constantCoeff,
              map_one])) ^ e a) *
      (∏ a : Fin ((p - 1) / 2),
        (PowerSeries.unitOfConstantCoeffOne
          (siegelFSeries p hζ.toInteger (a.val + 1)) (siegelFSeries_constantCoeff _ _ _)) ^ f a)) :
    ∃ c : ℤ, ∀ a : Fin ((p - 1) / 2), (ℓ : ℤ) ∣ e a - c ∧ (ℓ : ℤ) ∣ f a - c := by
  classical
  let h : ℕ := (p - 1) / 2
  have h2h : 2 * h = p - 1 := two_mul_half_pred hp (by omega)
  let R := NumberField.RingOfIntegers K
  let ζO : R := hζ.toInteger
  have hζO_prim : IsPrimitiveRoot ζO p := hζ.toInteger_isPrimitiveRoot
  have hζO_sum : ∑ j ∈ Finset.range p, ζO ^ j = 0 := hζO_prim.geom_sum_eq_zero (by omega)
  let pb : PowerBasis ℤ R := hζ.integralPowerBasis
  have hpb_dim : pb.dim = p - 1 := by rw [hζ.integralPowerBasis_dim, Nat.totient_prime hp]
  have hrepr_pow : ∀ (k : ℕ) (hk : k < pb.dim) (i : Fin pb.dim),
      pb.basis.repr (ζO ^ k) i = if i.val = k then 1 else 0 := fun k hk i ↦ by
    rw [show ζO ^ k = pb.basis ⟨k, hk⟩ by rw [PowerBasis.basis_eq_pow, hζ.integralPowerBasis_gen],
      Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hik : i.val = k
    · have hfin : i = (⟨k, hk⟩ : Fin pb.dim) := Fin.ext hik
      rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hfin h0),
        ite_eq_left_iff.mpr (fun h0 ↦ absurd hik h0)]
    · have hfin : i ≠ (⟨k, hk⟩ : Fin pb.dim) := fun h0 ↦ hik (congr_arg Fin.val h0)
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hfin),
        ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hik)]
  have hrepr_top : ∀ i : Fin pb.dim, pb.basis.repr (ζO ^ (p - 1)) i = -1 := fun i ↦ by
    have htop : ζO ^ (p - 1) = -∑ j ∈ Finset.range (p - 1), ζO ^ j :=
      eq_neg_of_add_eq_zero_right <| by
        have hp1 : p = (p - 1) + 1 := by omega
        rwa [hp1, Finset.sum_range_succ] at hζO_sum
    rw [htop, map_neg, neg_apply, map_sum,
      show (∑ j ∈ Finset.range (p - 1), pb.basis.repr (ζO ^ j)) i =
          ∑ j ∈ Finset.range (p - 1), pb.basis.repr (ζO ^ j) i from
        map_sum (FunLike.evalAddMonoidHom (Fin pb.dim →₀ ℤ) i) _ _,
      Finset.sum_eq_single i.val]
    · rw [hrepr_pow i.val i.isLt i, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)]
    · intro j hj hji
      have hjlt : j < pb.dim := by have := Finset.mem_range.mp hj; omega
      rw [hrepr_pow j hjlt i, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0.symm hji)]
    · intro hi
      have hilt : i.val < p - 1 := by have := i.isLt; omega
      exact absurd (Finset.mem_range.mpr hilt) hi
  have hE0 : ∀ a : Fin h,
      PowerSeries.constantCoeff
        ((siegelEIntSeries p (a.val + 1)).map (Int.castRingHom R)) = 1 := fun a ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, siegelEIntSeries_constantCoeff, map_one]
  let uU : unitOneSubgroup R :=
    ⟨PowerSeries.unitOfConstantCoeffOne U hU0, by
      change PowerSeries.constantCoeff ((PowerSeries.unitOfConstantCoeffOne U hU0 :
        (PowerSeries R)ˣ) : PowerSeries R) = 1
      rw [PowerSeries.val_unitOfConstantCoeffOne, hU0]⟩
  let uE : Fin h → unitOneSubgroup R := fun a ↦
    ⟨PowerSeries.unitOfConstantCoeffOne
      ((siegelEIntSeries p (a.val + 1)).map (Int.castRingHom R)) (hE0 a), by
      change PowerSeries.constantCoeff _ = 1
      rw [PowerSeries.val_unitOfConstantCoeffOne, hE0 a]⟩
  let uF : Fin h → unitOneSubgroup R := fun a ↦
    ⟨PowerSeries.unitOfConstantCoeffOne (siegelFSeries p ζO (a.val + 1))
      (siegelFSeries_constantCoeff _ _ _), by
      change PowerSeries.constantCoeff _ = 1
      rw [PowerSeries.val_unitOfConstantCoeffOne, siegelFSeries_constantCoeff]⟩
  have hu_eq : uU ^ ℓ = (∏ a : Fin h, uE a ^ e a) * (∏ a : Fin h, uF a ^ f a) := by
    apply Subtype.ext
    simpa [uU, uE, uF] using hU
  have hc1_eq : (ℓ : R) * U.coeff 1 = -(e ⟨0, by omega⟩ : R) -
      ∑ a : Fin h, (f a : R) * (ζO ^ (a.val + 1) + ζO ^ (p - (a.val + 1))) := by
    have h1 := congr_arg (fun x : Multiplicative R ↦ Multiplicative.toAdd x)
      (congr_arg (coeffOneHom R) hu_eq)
    simp only [map_pow, map_mul, map_prod, map_zpow, toAdd_pow, toAdd_zpow, toAdd_mul,
      toAdd_prod, coeffOneHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      nsmul_eq_mul, zsmul_eq_mul] at h1
    have hsumE : ∑ a : Fin h, (e a : R) * ((uE a).val : PowerSeries R).coeff 1 =
        -(e ⟨0, by omega⟩ : R) := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [uE, PowerSeries.val_unitOfConstantCoeffOne, PowerSeries.coeff_map, Nat.zero_add]
        rw [siegelEIntSeries_coeff_one (by omega) (by omega),
          ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), map_neg, map_one, mul_neg, mul_one]
      · intro a _ ha
        have ha1 : a.val + 1 ≠ 1 := fun h0 ↦ ha (Fin.ext (by dsimp; omega))
        have halt : 2 * (a.val + 1) < p := by have := a.isLt; dsimp [h] at this; omega
        simp only [uE, PowerSeries.val_unitOfConstantCoeffOne, PowerSeries.coeff_map]
        rw [siegelEIntSeries_coeff_one (by omega) halt,
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 ha1), map_zero, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hsumF : ∑ a : Fin h, (f a : R) * ((uF a).val : PowerSeries R).coeff 1 =
        -∑ a : Fin h, (f a : R) * (ζO ^ (a.val + 1) + ζO ^ (p - (a.val + 1))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [uF, PowerSeries.val_unitOfConstantCoeffOne, siegelFSeries_coeff_one]; ring
    rw [hsumE, hsumF] at h1
    simpa [uU, sub_eq_add_neg] using h1
  let c : ℤ := f ⟨0, by omega⟩
  have hf_dvd : ∀ a : Fin h, (ℓ : ℤ) ∣ f a - c := fun a ↦ by
    by_cases ha0 : a.val = 0
    · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, sub_self]; exact dvd_zero _
    · let idx : Fin pb.dim := ⟨a.val + 1, by omega⟩
      have hterm : ∀ b : Fin h,
          pb.basis.repr ((f b : R) * (ζO ^ (b.val + 1) + ζO ^ (p - (b.val + 1)))) idx =
            (if b = a then f a else 0) + (if b = ⟨0, by omega⟩ then -c else 0) := fun b ↦ by
        rw [show (f b : R) * (ζO ^ (b.val + 1) + ζO ^ (p - (b.val + 1))) =
            f b • (ζO ^ (b.val + 1) + ζO ^ (p - (b.val + 1))) by rw [zsmul_eq_mul],
          map_zsmul, map_add, smul_apply, add_apply, smul_eq_mul]
        have hblt : b.val < h := b.isLt
        have halt : a.val < h := a.isLt
        by_cases hba : b = a
        · subst hba
          have hne0 : b ≠ ⟨0, by omega⟩ := fun h0 ↦ ha0 (congr_arg Fin.val h0)
          rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
            ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne0), add_zero,
            hrepr_pow (b.val + 1) (by omega) idx,
            ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0),
            hrepr_pow (p - (b.val + 1)) (by omega) idx,
            ite_eq_right_iff.mpr (by dsimp [idx]; omega)]
          ring
        · rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hba), zero_add]
          by_cases hb0 : b = ⟨0, by omega⟩
          · rw [hb0, ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)]
            simp only [Nat.zero_add]
            rw [hrepr_pow 1 (by omega) idx, ite_eq_right_iff.mpr (by dsimp [idx]; omega),
              hrepr_top idx]
            simp [c]
          · have hb1 : b.val ≠ 0 := fun h0 ↦ hb0 (Fin.ext h0)
            rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hb0),
              hrepr_pow (b.val + 1) (by omega) idx,
              ite_eq_right_iff.mpr
                (by dsimp [idx]; intro heq; exact absurd (Fin.ext (by omega)) hba),
              hrepr_pow (p - (b.val + 1)) (by omega) idx,
              ite_eq_right_iff.mpr (by dsimp [idx]; omega)]
            simp
      have hrhs : pb.basis.repr
          (-(e ⟨0, by omega⟩ : R) -
            ∑ b : Fin h, (f b : R) * (ζO ^ (b.val + 1) + ζO ^ (p - (b.val + 1)))) idx =
                c - f a := by
        rw [map_sub, map_neg, map_sum, sub_apply, neg_apply,
          show (∑ b : Fin h, pb.basis.repr
              ((f b : R) * (ζO ^ (b.val + 1) + ζO ^ (p - (b.val + 1))))) idx =
            ∑ b : Fin h, pb.basis.repr
              ((f b : R) * (ζO ^ (b.val + 1) + ζO ^ (p - (b.val + 1)))) idx from
            map_sum (FunLike.evalAddMonoidHom (Fin pb.dim →₀ ℤ) idx) _ _]
        have he0 : pb.basis.repr (e ⟨0, by omega⟩ : R) idx = 0 := by
          rw [show (e ⟨0, by omega⟩ : R) = e ⟨0, by omega⟩ • (ζO ^ 0) by simp [zsmul_eq_mul],
            map_zsmul, smul_apply, smul_eq_mul, hrepr_pow 0 (by omega) idx,
            ite_eq_right_iff.mpr (by dsimp [idx]; omega)]
          simp
        simp_rw [hterm]
        rw [he0, neg_zero, zero_sub, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp; ring
      have hdiv : (ℓ : ℤ) ∣ c - f a := ⟨pb.basis.repr (U.coeff 1) idx, by
        rw [← hrhs, ← hc1_eq, show (ℓ : R) * U.coeff 1 = (ℓ : ℤ) • U.coeff 1 by simp [zsmul_eq_mul],
          map_zsmul, smul_apply, smul_eq_mul]⟩
      exact dvd_neg.mp (by simpa [neg_sub] using hdiv)
  have hshift_unit : (∏ a : Fin h, (uE a).val ^ c) * (∏ a : Fin h, (uF a).val ^ c) = 1 := by
    have hcancel : (∏ a : Fin h, (uE a).val) * (∏ a : Fin h, (uF a).val) = 1 := by
      ext1
      rw [Units.val_mul, Units.val_one,
        show ((∏ a : Fin h, (uE a).val : (PowerSeries R)ˣ) : PowerSeries R) =
            ∏ a : Fin h, ((uE a).val : PowerSeries R) from
          map_prod (Units.coeHom (PowerSeries R)) _ _,
        show ((∏ a : Fin h, (uF a).val : (PowerSeries R)ˣ) : PowerSeries R) =
            ∏ a : Fin h, ((uF a).val : PowerSeries R) from
          map_prod (Units.coeHom (PowerSeries R)) _ _]
      exact prod_siegelEIntSeries_mul_siegelFSeries hp (by omega) hζO_sum
    rw [Finset.prod_zpow, Finset.prod_zpow, ← mul_zpow, hcancel, one_zpow]
  choose qf hqf using hf_dvd
  let qe : Fin h → ℤ := fun a ↦ (e a - c) / (ℓ : ℤ)
  let r : Fin h → ℕ := fun a ↦ ((e a - c) % (ℓ : ℤ)).toNat
  have hr_lt : ∀ a : Fin h, r a < ℓ := fun a ↦ by
    have hlt := Int.emod_lt_of_pos (e a - c) (Nat.cast_pos.mpr hℓ.pos)
    have hnn := Int.emod_nonneg (e a - c) (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    dsimp [r]; omega
  have he_eq : ∀ a : Fin h, e a - c = (ℓ : ℤ) * qe a + (r a : ℤ) := fun a ↦ by
    have hnn := Int.emod_nonneg (e a - c) (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    simpa [qe, r, Int.toNat_of_nonneg hnn] using (Int.mul_ediv_add_emod (e a - c) (ℓ : ℤ)).symm
  let w : (PowerSeries R)ˣ := (∏ a : Fin h, (uE a).val ^ qe a) * (∏ a : Fin h, (uF a).val ^ qf a)
  let vU : (PowerSeries R)ˣ := PowerSeries.unitOfConstantCoeffOne U hU0 * w⁻¹
  have hvU_pow : vU ^ ℓ = ∏ a : Fin h, (uE a).val ^ r a := by
    have hU_sh : (PowerSeries.unitOfConstantCoeffOne U hU0) ^ ℓ =
        (∏ a : Fin h, (uE a).val ^ (e a - c)) * (∏ a : Fin h, (uF a).val ^ (f a - c)) := by
      rw [hU]
      calc
        _ = ((∏ a : Fin h, (uE a).val ^ e a) * (∏ a : Fin h, (uF a).val ^ f a)) *
            (((∏ a : Fin h, (uE a).val ^ c) * (∏ a : Fin h, (uF a).val ^ c))⁻¹) := by
          rw [hshift_unit, inv_one, mul_one]
        _ = _ := by
          rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
          simp_rw [← zpow_neg]
          rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          congr 1 <;> refine Finset.prod_congr rfl fun a _ ↦ by rw [← zpow_add, sub_eq_add_neg]
    have hw_pow : w ^ ℓ =
        (∏ a : Fin h, (uE a).val ^ ((ℓ : ℤ) * qe a)) * (∏ a : Fin h,
          (uF a).val ^ ((ℓ : ℤ) * qf a)) := by
      simp only [w, mul_pow, ← Finset.prod_pow]
      congr 1 <;> refine Finset.prod_congr rfl fun a _ ↦ by rw [← zpow_natCast, ← zpow_mul,
        mul_comm]
    have hF_eq : ∏ a : Fin h, (uF a).val ^ (f a - c) =
        ∏ a : Fin h, (uF a).val ^ ((ℓ : ℤ) * qf a) :=
      Finset.prod_congr rfl fun a _ ↦ by rw [hqf a]
    rw [show vU ^ ℓ = (PowerSeries.unitOfConstantCoeffOne U hU0) ^ ℓ * (w ^ ℓ)⁻¹ by
      simp [vU, mul_pow, inv_pow], hU_sh, hw_pow,
      show ∏ a : Fin h, (uE a).val ^ (e a - c) =
          (∏ a : Fin h, (uE a).val ^ r a) * (∏ a : Fin h, (uE a).val ^ ((ℓ : ℤ) * qe a)) by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ ↦ by rw [he_eq a, zpow_add, zpow_natCast, mul_comm],
      hF_eq]
    group
  let V : PowerSeries R := (vU : PowerSeries R)
  let Pint : PowerSeries ℤ := ∏ a : Fin h, (siegelEIntSeries p (a.val + 1)) ^ r a
  have hV_eq : V ^ ℓ = Pint.map (Int.castRingHom R) := by
    have hval := congr_arg (fun u : (PowerSeries R)ˣ ↦ (u : PowerSeries R)) hvU_pow
    rw [Units.val_pow_eq_pow_val,
      show ((∏ a : Fin h, (uE a).val ^ r a : (PowerSeries R)ˣ) : PowerSeries R) =
          ∏ a : Fin h, ((uE a).val ^ r a : PowerSeries R) from
        map_prod (Units.coeHom (PowerSeries R)) _ _] at hval
    simpa [V, Pint, uE, map_prod, map_pow] using hval
  have hPint_dvd : ∀ m : ℕ, ¬ ℓ ∣ m → (ℓ : ℤ) ∣ Pint.coeff m := fun m hm ↦ by
    have hmem := PowerSeries.coeff_pow_prime_mem_span hℓ V hm
    rw [hV_eq, PowerSeries.coeff_map, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨x, hx⟩
    refine ⟨pb.basis.repr x ⟨0, by omega⟩, ?_⟩
    have h0 := congr_arg (fun y : R ↦ pb.basis.repr y ⟨0, by omega⟩) hx
    have hlhs0 : pb.basis.repr (Int.castRingHom R (Pint.coeff m)) ⟨0, by omega⟩ = Pint.coeff m := by
      rw [show Int.castRingHom R (Pint.coeff m) = Pint.coeff m • (ζO ^ 0) by simp [zsmul_eq_mul],
        map_zsmul, smul_apply, smul_eq_mul, hrepr_pow 0 (by omega) ⟨0, by omega⟩,
        ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0), mul_one]
    have hrhs0 : pb.basis.repr ((ℓ : R) * x) ⟨0, by omega⟩ =
        (ℓ : ℤ) * pb.basis.repr x ⟨0, by omega⟩ := by
      rw [show (ℓ : R) * x = (ℓ : ℤ) • x by simp [zsmul_eq_mul], map_zsmul, smul_apply,
        smul_eq_mul]
    rwa [hlhs0, hrhs0] at h0
  have hr_zero : ∀ a : Fin h, r a = 0 := by
    by_contra hne; push Not at hne
    let Bad : ℕ → Prop := fun m ↦ 1 ≤ m ∧ ¬ p ∣ m ∧ ¬ ℓ ∣ m ∧
      ∃ a : Fin h, (m % p = a.val + 1 ∨ m % p = p - (a.val + 1)) ∧ r a ≠ 0
    have hBad_ex : ∃ m : ℕ, Bad m := by
      rcases hne with ⟨a, ha⟩
      by_cases hdiv1 : ℓ ∣ a.val + 1
      · refine ⟨a.val + 1 + p, by omega, fun hdvd ↦ ?_, fun hdiv2 ↦ ?_, a,
          Or.inl (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]), ha⟩
        · have hmod := Nat.mod_eq_zero_of_dvd hdvd
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · have hℓle := Nat.le_of_dvd (by omega) hdiv1
          have hℓeq :=
            (hp.eq_one_or_self_of_dvd ℓ ((Nat.dvd_add_right hdiv1).mp hdiv2)).resolve_left hℓ.ne_one
          omega
      · exact ⟨a.val + 1, by omega, fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega,
          hdiv1, a, Or.inl (Nat.mod_eq_of_lt (by omega)), ha⟩
    let m₀ : ℕ := Nat.find hBad_ex
    rcases Nat.find_spec hBad_ex with ⟨hm₀1, hm₀p, hm₀ℓ, a₀, ha₀_mod, ha₀_ne⟩
    have hm₀_min : ∀ m < m₀, ¬ Bad m := fun m hm ↦ Nat.find_min hBad_ex hm
    have hPint_trunc : Pint.coeff m₀ =
        (∏ a : Fin h, (siegelETruncPoly p (a.val + 1) m₀) ^ r a).coeff m₀ := by
      have hcoe_poly :
          (∏ a : Fin h, ((siegelETruncPoly p (a.val + 1) m₀ : PowerSeries ℤ) ^ r a)) =
            ((∏ a : Fin h, (siegelETruncPoly p (a.val + 1) m₀) ^ r a : Polynomial ℤ) :
              PowerSeries ℤ) := by
        have hmp := (map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
          (fun a : Fin h ↦ (siegelETruncPoly p (a.val + 1) m₀) ^ r a) Finset.univ).symm
        change (∏ a : Fin h, Polynomial.coeToPowerSeries.ringHom
            (siegelETruncPoly p (a.val + 1) m₀) ^ r a) =
          Polynomial.coeToPowerSeries.ringHom
            (∏ a : Fin h, (siegelETruncPoly p (a.val + 1) m₀) ^ r a)
        simpa only [map_pow] using hmp
      rw [agreeUpTo_prod (M := m₀) Finset.univ _
        (fun a : Fin h ↦ ((siegelETruncPoly p (a.val + 1) m₀ : PowerSeries ℤ) ^ r a))
        (fun a _ ↦ PowerSeries.coeff_pow_eq_of_agree
          (fun k hk ↦ by rw [siegelEIntSeries_coeff_eq_trunc hk, Polynomial.coeff_coe]) (r a))
        m₀ le_rfl, hcoe_poly, Polynomial.coeff_coe]
    let filt : Fin h → Finset ℕ := fun a ↦
      (Finset.Icc 1 m₀).filter (fun m ↦ m % p = a.val + 1 ∨ m % p = p - (a.val + 1))
    let Q₀ : Polynomial ℤ := ∏ m ∈ (filt a₀).erase m₀, (1 - Polynomial.X ^ m)
    let G : Polynomial ℤ :=
      Q₀ ^ r a₀ * ∏ a ∈ Finset.univ.erase a₀, (siegelETruncPoly p (a.val + 1) m₀) ^ r a
    have hprod_split :
        ∏ a : Fin h, (siegelETruncPoly p (a.val + 1) m₀) ^ r a =
          (1 - Polynomial.X ^ m₀) ^ r a₀ * G := by
      have hm₀_mem : m₀ ∈ filt a₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm₀1, le_rfl⟩, ha₀_mod⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀),
        show siegelETruncPoly p (a₀.val + 1) m₀ = (1 - Polynomial.X ^ m₀) * Q₀ from by
          rw [siegelETruncPoly_def]
          exact (Finset.mul_prod_erase (filt a₀) (fun m ↦ (1 - Polynomial.X ^ m : Polynomial ℤ))
            hm₀_mem).symm, mul_pow]
      simp only [G]; ring
    have hdvd_of_lt : ∀ a : Fin h, r a ≠ 0 → ∀ m ∈ filt a, m < m₀ → ℓ ∣ m := fun a hra m hm hlt ↦ by
      by_contra hndvd
      rcases Finset.mem_filter.mp hm with ⟨hmIcc, hmmod⟩
      exact hm₀_min m hlt ⟨(Finset.mem_Icc.mp hmIcc).1,
        fun hdvd ↦ by have := Nat.mod_eq_zero_of_dvd hdvd; omega, hndvd, a, hmmod, hra⟩
    have hfac_supp : ∀ m, ℓ ∣ m → ∀ k, ¬ ℓ ∣ k →
      (1 - Polynomial.X ^ m : Polynomial ℤ).coeff k = 0 :=
      fun m hℓm k hk ↦ by
        have hk0 : k ≠ 0 := fun h0 ↦ hk (h0 ▸ dvd_zero ℓ)
        have hkm : k ≠ m := fun h0 ↦ hk (h0 ▸ hℓm)
        rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk0,
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hkm, sub_self]
    have hG_supp : ∀ k, ¬ ℓ ∣ k → G.coeff k = 0 :=
      supportedOnMultiples_mul
        (supportedOnMultiples_pow (supportedOnMultiples_prod _ _ fun m hm ↦ by
          rcases Finset.mem_erase.mp hm with ⟨hne, hmem⟩
          exact hfac_supp m (hdvd_of_lt a₀ ha₀_ne m hmem
            (lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2 hne))) _)
        (supportedOnMultiples_prod _ _ fun a ha ↦ by
          by_cases hra : r a = 0
          · intro k hk
            have hk0 : k ≠ 0 := fun h0 ↦ hk (h0 ▸ dvd_zero ℓ)
            rw [hra, pow_zero, Polynomial.coeff_one, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk0]
          · refine supportedOnMultiples_pow (by
              rw [siegelETruncPoly_def]
              exact supportedOnMultiples_prod _ _ fun m hm ↦ hfac_supp m (hdvd_of_lt a hra m hm <|
                lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 fun heq ↦
                  (Finset.mem_erase.mp ha).1 (Fin.ext (by
                    have hma := (Finset.mem_filter.mp hm).2
                    have hm₀_mod : m₀ % p = a₀.val + 1 ∨ m₀ % p = p - (a₀.val + 1) := ha₀_mod
                    have ha_lt : a.val < (p - 1) / 2 := a.isLt
                    have ha₀_lt : a₀.val < (p - 1) / 2 := a₀.isLt
                    rw [heq] at hma
                    omega)))) _)
    have hG0 : G.coeff 0 = 1 := by
      have hprod0 : ∀ s : Finset ℕ, (∀ m ∈ s, 1 ≤ m) →
          (∏ m ∈ s, (1 - Polynomial.X ^ m : Polynomial ℤ)).eval 0 = 1 := fun s hs ↦ by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_one fun m hm ↦ by
          simp [zero_pow (Nat.ne_of_gt (hs m hm))]
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp only [G, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod]
      rw [hprod0 _ fun m hm ↦
            (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).1).1,
        one_pow, one_mul]
      exact Finset.prod_eq_one fun a _ ↦ by
        rw [siegelETruncPoly_def,
          hprod0 _ fun m hm ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
          one_pow]
    have hcoeff_m₀ : Pint.coeff m₀ = -(r a₀ : ℤ) := by
      rw [hPint_trunc, hprod_split, Polynomial.coeff_mul]
      rcases coeff_one_sub_X_pow_pow (r := r a₀) hm₀1 with ⟨_, hcmid, hcm⟩
      rw [Finset.sum_eq_single (m₀, 0)]
      · rw [hcm, hG0, mul_one]
      · intro x hx hxne
        have hsum := Finset.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 = 0
        · rw [show x.2 = m₀ by omega, hG_supp m₀ hm₀ℓ, mul_zero]
        · have hxlt : x.1 < m₀ := by
            rcases x with ⟨x1, x2⟩; by_contra hge
            exact hxne (Prod.ext (by omega) (by omega))
          rw [hcmid x.1 (Nat.pos_of_ne_zero hx1) hxlt, zero_mul]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero m₀)) hnot
    have hdiv_nat : ℓ ∣ r a₀ :=
      Int.natCast_dvd_natCast.mp (dvd_neg.mp (hcoeff_m₀ ▸ hPint_dvd m₀ hm₀ℓ))
    exact not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ha₀_ne) hdiv_nat) (hr_lt a₀)
  exact ⟨c, fun a ↦ ⟨⟨qe a, by rw [he_eq a, hr_zero a, Nat.cast_zero, add_zero]⟩, ⟨qf a, hqf a⟩⟩⟩

end PaperLib.NumberField.Cyclotomic

end
