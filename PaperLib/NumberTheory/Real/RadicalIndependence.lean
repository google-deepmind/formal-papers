module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic

import PaperLib.NumberTheory.Real.BesicovitchNthRoot
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Linear Independence of Positive Rational-Root Radicals of Natural Numbers

This module deduces a direct criterion for the `ℚ`-linear independence of families of real
radicals `i ↦ (a i : ℝ) ^ (1 / (d i : ℝ))` with varying positive integer bases `a i` and varying
positive integer root degrees `d i` from Besicovitch's `m`-th root theorem
(`Real.linearIndependent_prod_rpow_of_good`).

Given any finite subfamily indexed by `s : Finset ι`, passing to the common root degree
`m := ∏ i ∈ s, d i` expresses each `(a i : ℝ) ^ (1 / (d i : ℝ))` as a prime-power product with
exponents `v_p(a i) · (m / d i) / m`. The divisibility conditions `¬ (d i ∣ v_p(a i))` for
`p ∣ a i` and `¬ ((d i * d j : ℤ) ∣ v_p(a i) * d j - v_p(a j) * d i)` for `i ≠ j` translate
directly into `Real.IsGoodPrimeExp m v`.

## Main declarations

* `Real.linearIndependent_natCast_rpow_one_div`: `ℚ`-linear independence of
  `i ↦ (a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ))` when no prime valuation of `a i` is divisible by `d i`
  and distinct indices have distinct fractional prime-valuation vectors `p ↦ v_p(a i) / d i`
  modulo `ℤ`.
* `Real.finset_eq_of_sum_natCast_rpow_one_div_eq`: uniqueness of finite sums of such radicals
  (`∑ i ∈ s, (a i) ^ (1 / d i) = ∑ j ∈ t, (a j) ^ (1 / d j) → s = t`).

## References

* Addea Gupta, *Diophantus Equations and Partially Ordered Sets*, arXiv:2105.10710 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Real

section RadicalIndependence

/-- Positive real roots `(a i : ℝ) ^ (1 / (d i : ℝ))` of positive natural numbers are linearly
independent over `ℚ` whenever for each `i` no prime valuation of `a i` is divisible by `d i`, and
for every `i ≠ j` there is a prime `p` at which the reduced fractional exponents
`v_p(a i) / d i` and `v_p(a j) / d j` are incongruent modulo `ℤ`. -/
theorem linearIndependent_natCast_rpow_one_div {ι : Type*} {a d : ι → ℕ}
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i)
    (hnot_dvd : ∀ i p, p ∈ (a i).primeFactors → ¬ (d i ∣ (a i).factorization p))
    (hdiff : ∀ i j, i ≠ j → ∃ p,
      ¬ ((d i : ℤ) * (d j : ℤ) ∣
        ((a i).factorization p : ℤ) * (d j : ℤ) - ((a j).factorization p : ℤ) * (d i : ℤ))) :
    LinearIndependent ℚ (fun i : ι ↦ (a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ))) := by
  rw [linearIndependent_iff']
  intro s g hg i₀ hi₀
  let m : ℕ := ∏ i ∈ s, d i
  have hm : 0 < m := Finset.prod_pos fun i _ ↦ hd i
  have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
  let q : s → ℕ := fun j ↦ m / d j.val
  have hmul : ∀ j : s, d j.val * q j = m := fun j ↦
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem d j.property)
  have hq_pos : ∀ j : s, 0 < q j := fun j ↦ by
    by_contra hq0
    have hq_eq : q j = 0 := Nat.eq_zero_of_not_pos hq0
    have := hmul j
    rw [hq_eq, mul_zero] at this
    exact hm.ne' this.symm
  let v : s → (ℕ →₀ ℤ) := fun j ↦
    (a j.val).factorization.mapRange (fun n : ℕ ↦ (n : ℤ) * (q j : ℤ)) (by simp)
  have hv_apply : ∀ (j : s) (p : ℕ), v j p = ((a j.val).factorization p : ℤ) * (q j : ℤ) :=
    fun j p ↦ Finsupp.mapRange_apply
  have hv_supp : ∀ j : s, (v j).support = (a j.val).primeFactors := fun j ↦ by
    have hinj : Function.Injective (fun n : ℕ ↦ (n : ℤ) * (q j : ℤ)) := by
      intro x y hxy
      have hq_ne : (q j : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (hq_pos j).ne'
      exact Int.ofNat.inj (mul_right_cancel₀ hq_ne hxy)
    rw [Finsupp.support_mapRange_of_injective (by simp) _ hinj, Nat.support_factorization]
  have hv : IsGoodPrimeExp m v := by
    rw [isGoodPrimeExp_iff]
    refine ⟨hm, ?_, ?_, ?_⟩
    · intro j p hp
      have hp_mem : p ∈ (a j.val).primeFactors := by
        rw [← hv_supp j, Finsupp.mem_support_iff]
        exact hp
      exact Nat.prime_of_mem_primeFactors hp_mem
    · intro j p hp hdvd
      have hp_mem : p ∈ (a j.val).primeFactors := by
        rw [← hv_supp j, Finsupp.mem_support_iff]
        exact hp
      rw [hv_apply] at hdvd
      have hm_cast : (m : ℤ) = (d j.val : ℤ) * (q j : ℤ) := by exact_mod_cast (hmul j).symm
      rw [hm_cast] at hdvd
      have hq_ne : (q j : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (hq_pos j).ne'
      have hdvd' : (d j.val : ℤ) ∣ ((a j.val).factorization p : ℤ) :=
        (mul_dvd_mul_iff_right hq_ne).mp hdvd
      exact hnot_dvd j.val p hp_mem (Int.ofNat_dvd.mp hdvd')
    · intro j₁ j₂ hj
      have hne : j₁.val ≠ j₂.val := fun h ↦ hj (Subtype.ext h)
      obtain ⟨p, hp⟩ := hdiff j₁.val j₂.val hne
      refine ⟨p, fun hdvd ↦ hp ?_⟩
      have h1 : (d j₁.val : ℤ) * (q j₁ : ℤ) = (m : ℤ) := by exact_mod_cast hmul j₁
      have h2 : (d j₂.val : ℤ) * (q j₂ : ℤ) = (m : ℤ) := by exact_mod_cast hmul j₂
      have hmul_dvd :
          ((d j₁.val : ℤ) * (d j₂.val : ℤ)) * (m : ℤ) ∣
            ((d j₁.val : ℤ) * (d j₂.val : ℤ)) * (v j₁ p - v j₂ p) :=
        mul_dvd_mul_left _ hdvd
      have hrhs :
          ((d j₁.val : ℤ) * (d j₂.val : ℤ)) * (v j₁ p - v j₂ p) =
            (((a j₁.val).factorization p : ℤ) * (d j₂.val : ℤ) -
              ((a j₂.val).factorization p : ℤ) * (d j₁.val : ℤ)) * (m : ℤ) := by
        rw [hv_apply, hv_apply]
        calc
          ((d j₁.val : ℤ) * (d j₂.val : ℤ)) *
              (((a j₁.val).factorization p : ℤ) * (q j₁ : ℤ) -
                ((a j₂.val).factorization p : ℤ) * (q j₂ : ℤ))
              = ((a j₁.val).factorization p : ℤ) * (d j₂.val : ℤ) * ((d j₁.val : ℤ) * (q j₁ : ℤ)) -
                  ((a j₂.val).factorization p : ℤ) * (d j₁.val : ℤ) * ((d j₂.val : ℤ) *
                      (q j₂ : ℤ)) := by
                ring
          _ = (((a j₁.val).factorization p : ℤ) * (d j₂.val : ℤ) -
                ((a j₂.val).factorization p : ℤ) * (d j₁.val : ℤ)) * (m : ℤ) := by
                rw [h1, h2]
                ring
      rw [hrhs] at hmul_dvd
      exact (mul_dvd_mul_iff_right hm_ne).mp hmul_dvd
  have hprod : ∀ j : s,
      (∏ p ∈ (v j).support, (p : ℝ) ^ ((v j p : ℝ) / (m : ℝ))) =
        (a j.val : ℝ) ^ ((1 : ℝ) / (d j.val : ℝ)) := fun j ↦ by
    have hm_real : (m : ℝ) = (d j.val : ℝ) * (q j : ℝ) := by exact_mod_cast (hmul j).symm
    have hq_real_ne : (q j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq_pos j).ne'
    have hterm : ∀ p ∈ (a j.val).primeFactors,
        (p : ℝ) ^ ((v j p : ℝ) / (m : ℝ)) =
          ((p : ℝ) ^ ((a j.val).factorization p)) ^ ((1 : ℝ) / (d j.val : ℝ)) := fun p _ ↦ by
      have hexp : (v j p : ℝ) / (m : ℝ) =
          ((a j.val).factorization p : ℝ) * ((1 : ℝ) / (d j.val : ℝ)) := by
        rw [hv_apply, hm_real]
        push_cast
        rw [mul_div_mul_right _ _ hq_real_ne, mul_one_div]
      rw [hexp, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    calc
      (∏ p ∈ (v j).support, (p : ℝ) ^ ((v j p : ℝ) / (m : ℝ)))
          = ∏ p ∈ (a j.val).primeFactors,
              ((p : ℝ) ^ ((a j.val).factorization p)) ^ ((1 : ℝ) / (d j.val : ℝ)) := by
            rw [hv_supp j]
            exact Finset.prod_congr rfl hterm
      _ = (∏ p ∈ (a j.val).primeFactors, (p : ℝ) ^ ((a j.val).factorization p)) ^
            ((1 : ℝ) / (d j.val : ℝ)) :=
            Real.finsetProd_rpow (a j.val).primeFactors
              (fun p ↦ (p : ℝ) ^ ((a j.val).factorization p))
              (fun p _ ↦ pow_nonneg (Nat.cast_nonneg p) _)
              ((1 : ℝ) / (d j.val : ℝ))
      _ = (a j.val : ℝ) ^ ((1 : ℝ) / (d j.val : ℝ)) := by
            congr 1
            have hfac := Nat.prod_factorization_pow_eq_self (ha j.val).ne'
            rw [Finsupp.prod, Nat.support_factorization] at hfac
            exact_mod_cast hfac
  have hli := linearIndependent_prod_rpow_of_good hv
  rw [Fintype.linearIndependent_iff] at hli
  have hg' : ∑ j : s, g j.val • (∏ p ∈ (v j).support, (p : ℝ) ^ ((v j p : ℝ) / (m : ℝ))) = 0 := by
    calc
      ∑ j : s, g j.val • (∏ p ∈ (v j).support, (p : ℝ) ^ ((v j p : ℝ) / (m : ℝ)))
          = ∑ j : s, g j.val • ((a j.val : ℝ) ^ ((1 : ℝ) / (d j.val : ℝ))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hprod j]
      _ = ∑ i ∈ s, g i • ((a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ))) :=
            Finset.sum_coe_sort s (fun i ↦ g i • ((a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ))))
      _ = 0 := hg
  exact hli (fun j ↦ g j.val) hg' ⟨i₀, hi₀⟩

/-- Finite sums of positive real radicals `(a i : ℝ) ^ (1 / (d i : ℝ))` satisfying the hypotheses
of `Real.linearIndependent_natCast_rpow_one_div` uniquely determine their index sets. -/
theorem finset_eq_of_sum_natCast_rpow_one_div_eq {ι : Type*} {a d : ι → ℕ}
    (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i)
    (hnot_dvd : ∀ i p, p ∈ (a i).primeFactors → ¬ (d i ∣ (a i).factorization p))
    (hdiff : ∀ i j, i ≠ j → ∃ p,
      ¬ ((d i : ℤ) * (d j : ℤ) ∣
        ((a i).factorization p : ℤ) * (d j : ℤ) - ((a j).factorization p : ℤ) * (d i : ℤ)))
    {s t : Finset ι}
    (heq : ∑ i ∈ s, (a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ)) =
      ∑ j ∈ t, (a j : ℝ) ^ ((1 : ℝ) / (d j : ℝ))) :
    s = t := by
  classical
  have hli := linearIndependent_natCast_rpow_one_div ha hd hnot_dvd hdiff
  rw [linearIndependent_iff'] at hli
  let g : ι → ℚ := fun i ↦ (if i ∈ s then (1 : ℚ) else 0) - (if i ∈ t then (1 : ℚ) else 0)
  have hsum : ∑ i ∈ s ∪ t, g i • ((a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ))) = 0 := by
    have hs :
        ∑ i ∈ s ∪ t, (if i ∈ s then (1 : ℚ) else 0) • ((a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ))) =
          ∑ i ∈ s, (a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ)) := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [hi]
      · intro i _ hi
        simp [hi]
    have ht :
        ∑ i ∈ s ∪ t, (if i ∈ t then (1 : ℚ) else 0) • ((a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ))) =
          ∑ i ∈ t, (a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ)) := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [hi]
      · intro i _ hi
        simp [hi]
    calc
      ∑ i ∈ s ∪ t, g i • ((a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ)))
          = ∑ i ∈ s ∪ t,
              ((if i ∈ s then (1 : ℚ) else 0) • ((a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ))) -
                (if i ∈ t then (1 : ℚ) else 0) • ((a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ)))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact sub_smul _ _ _
      _ = (∑ i ∈ s ∪ t, (if i ∈ s then (1 : ℚ) else 0) • ((a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ)))) -
            ∑ i ∈ s ∪ t, (if i ∈ t then (1 : ℚ) else 0) • ((a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ))) :=
            Finset.sum_sub_distrib _ _
      _ = (∑ i ∈ s, (a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ))) -
            ∑ i ∈ t, (a i : ℝ) ^ ((1 : ℝ) / (d i : ℝ)) := by
            rw [hs, ht]
      _ = 0 := sub_eq_zero.mpr heq
  ext i
  constructor
  · intro hi
    have hg0 : g i = 0 := hli (s ∪ t) g hsum i (Finset.mem_union_left t hi)
    by_contra hni
    simp [g, hi, hni] at hg0
  · intro hi
    have hg0 : g i = 0 := hli (s ∪ t) g hsum i (Finset.mem_union_right s hi)
    by_contra hni
    simp [g, hi, hni] at hg0

end RadicalIndependence

end Real
