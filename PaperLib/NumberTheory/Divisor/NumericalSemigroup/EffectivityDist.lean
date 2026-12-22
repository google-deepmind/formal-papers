module

public import PaperLib.NumberTheory.Divisor.NumericalSemigroup.EffectivityStep

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# O'Dorney's Asymptotic Effectivity Distribution Theorem

This module defines `PaperLib.AddSubmonoid.zhaiLimitConstant`, proves that the total semigroup-tree
effectivity excess across genus `g` is `o(φ^g)`, derives the approximate one-step histogram
recurrence `t(g + 1, j) = ∑_{h = j + 1}^{g + 1} t(g, h) + o(φ^g)`, establishes a bounded `-φ⁻¹`
linear contraction bound on `ℕ`, proves pointwise convergence
`t(g, j) / φ^g → zhaiLimitConstant * φ^{-(j + 2)}` for every `j : ℕ`, and upgrades pointwise
convergence via the exact first-moment identity `∑_{h=0}^{g+1} h * t(g, h) = N(g + 1)` to O'Dorney's
full `ℓ¹` asymptotic distribution theorem.

## Main definitions

- `PaperLib.AddSubmonoid.zhaiLimitConstant`: Zhai's explicit asymptotic genus constant
  `(φ / √5) * (1 + ∑' M : ℕ, zhaoWeight M)`.

## Main results

- `PaperLib.AddSubmonoid.tendsto_sum_effectivityStepExcess_div_goldenRatio_pow`:
  `(∑_{S ∈ 𝒮_g} ∑_{e ∈ eg(S)} effectivityStepExcess S e) / φ^g → 0` as `g → ∞`.
- `PaperLib.AddSubmonoid.zhaiLimitConstant_pos`,
  `PaperLib.AddSubmonoid.tendsto_genusCount_div_goldenRatio_pow`: strict positivity and genus-count
  asymptotic limit `N(g) / φ^g → zhaiLimitConstant`.
- `PaperLib.AddSubmonoid.tendsto_effectivityCount_div_goldenRatio_pow`: pointwise effectivity limit
  `t(g, j) / φ^g → zhaiLimitConstant * φ^{-(j + 2)}` for every `j : ℕ`.
- `PaperLib.AddSubmonoid.odorney_effectivity_l1_tendsto`: O'Dorney's normalized `ℓ¹` limit
  `φ^{-g} ∑_{h=0}^∞ |t(g, h) - zhaiLimitConstant * φ^{g - (h + 2)}| → 0`.

## References

- E. O'Dorney, *Degree of saturation of numerical semigroups of a given genus*, Semigroup Forum
  **87** (2013), no. 3, 601–616.
- A. Zhai, *Fibonacci-like growth of numerical semigroups of a given genus*, Semigroup Forum **86**
  (2013), no. 3, 634–662.
* Sogol Cyrusian, Nathan Kaplan, *Ordinarization numbers of numerical semigroups*,
  arXiv:2506.10222 (2025) (source licensed under CC BY 4.0).
-/

public section

open AddSubmonoid

namespace PaperLib.AddSubmonoid

section TotalExcessTendstoZero

private theorem tendsto_poly_mul_pow_div_atTop {k d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) :
    Filter.Tendsto (fun g : ℕ ↦ ((g : ℝ) + 2) ^ k * q ^ (g / d)) Filter.atTop (nhds 0) := by
  have hbase : ∀ j : ℕ, Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ j * q ^ n)
      Filter.atTop (nhds 0) := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj0
    · simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    · exact tendsto_pow_const_mul_const_pow_of_lt_one j hq0 hq1
  have h0_lim : Filter.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ k * ((n : ℝ) ^ k * q ^ n + (n : ℝ) ^ 0 * q ^ n))
      Filter.atTop (nhds 0) := by
    simpa using (((hbase k).add (hbase 0)).const_mul ((2 : ℝ) ^ k))
  have h1_plus : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ k * q ^ n)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) h0_lim
    have hnk : ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + (n : ℝ) ^ 0) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Nat.cast_zero, zero_add, one_pow, pow_zero]
        have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h0k : (0 : ℝ) ≤ (0 : ℝ) ^ k := by positivity
        nlinarith
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        have hle2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
        calc
          ((n : ℝ) + 1) ^ k ≤ (2 * (n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hle2n k
          _ = (2 : ℝ) ^ k * (n : ℝ) ^ k := mul_pow 2 (n : ℝ) k
          _ ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ k + (n : ℝ) ^ 0) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [pow_zero]
            linarith
    calc
      ((n : ℝ) + 1) ^ k * q ^ n
          ≤ ((2 : ℝ) ^ k * ((n : ℝ) ^ k + (n : ℝ) ^ 0)) * q ^ n :=
            mul_le_mul_of_nonneg_right hnk (pow_nonneg hq0 n)
      _ = (2 : ℝ) ^ k * ((n : ℝ) ^ k * q ^ n + (n : ℝ) ^ 0 * q ^ n) := by ring
  have hdiv_top : Filter.Tendsto (fun g : ℕ ↦ g / d) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b * d, fun g hg ↦ (Nat.le_div_iff_mul_le hd).mpr hg⟩
  have hcomp : Filter.Tendsto
      (fun g : ℕ ↦ ((d : ℝ) + 2) ^ k * ((((g / d : ℕ) : ℝ) + 1) ^ k * q ^ (g / d)))
      Filter.atTop (nhds 0) := by
    simpa using (h1_plus.comp hdiv_top).const_mul (((d : ℝ) + 2) ^ k)
  refine squeeze_zero (fun _ ↦ by positivity) (fun g ↦ ?_) hcomp
  have hg_le : g + 2 ≤ (d + 2) * (g / d + 1) := by
    have hdm := Nat.div_add_mod g d
    have hmod := Nat.mod_lt g hd
    nlinarith
  have hg_real : (g : ℝ) + 2 ≤ ((d : ℝ) + 2) * (((g / d : ℕ) : ℝ) + 1) := by
    exact_mod_cast hg_le
  calc
    ((g : ℝ) + 2) ^ k * q ^ (g / d)
        ≤ (((d : ℝ) + 2) * (((g / d : ℕ) : ℝ) + 1)) ^ k * q ^ (g / d) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg_real k)
            (pow_nonneg hq0 _)
    _ = ((d : ℝ) + 2) ^ k * ((((g / d : ℕ) : ℝ) + 1) ^ k * q ^ (g / d)) := by
          rw [mul_pow, mul_assoc]

/-- The total effectivity excess across all edges `(S, e)` at genus `g` satisfies
`(∑_{S ∈ 𝒮_g} ∑_{e ∈ eg(S)} effectivityStepExcess S e) / φ^g → 0` as `g → ∞`. -/
theorem tendsto_sum_effectivityStepExcess_div_goldenRatio_pow :
    Filter.Tendsto
      (fun g : ℕ ↦
        (∑ S ∈ (finite_numericalSemigroupsOfGenus g).toFinset,
          ∑ e ∈ (finite_effectiveGenerators S).toFinset,
            (effectivityStepExcess S e : ℝ)) / Real.goldenRatio ^ g)
      Filter.atTop (nhds 0) := by
  classical
  have hφ_inv0 : (0 : ℝ) ≤ Real.goldenRatio⁻¹ := inv_nonneg.mpr Real.goldenRatio_pos.le
  have hφ_inv1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  set q_deep : ℝ := ((323 : ℝ) / 200) / Real.goldenRatio
  have hqd0 : 0 ≤ q_deep := div_nonneg (by norm_num) Real.goldenRatio_pos.le
  have hqd1 : q_deep < 1 := by
    rw [div_lt_one Real.goldenRatio_pos, Real.goldenRatio]
    have h5 : (2.236 : ℝ) < √5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  set q_shal : ℝ := (2 : ℝ) / Real.goldenRatio ^ 2
  have hqs0 : 0 ≤ q_shal := div_nonneg (by norm_num) (by positivity)
  have hqs1 : q_shal < 1 := by
    rw [div_lt_one (pow_pos Real.goldenRatio_pos 2), Real.goldenRatio_sq]
    linarith [Real.one_lt_goldenRatio]
  have hlim1 := tendsto_poly_mul_pow_div_atTop (k := 2) (d := 1) le_rfl hφ_inv0 hφ_inv1
  have hlim_s := tendsto_poly_mul_pow_div_atTop (k := 2) (d := 2) (by omega) hqs0 hqs1
  have hlim2 := (tendsto_poly_mul_pow_div_atTop (k := 4) (d := 1) le_rfl hqd0 hqd1).const_mul 306
  have hlim3 := (tendsto_poly_mul_pow_div_atTop (k := 4) (d := 100) (by omega)
    (by norm_num : (0 : ℝ) ≤ 99 / 100) (by norm_num)).const_mul 2
  have hlim4 := tendsto_poly_mul_pow_div_atTop (k := 3) (d := 20) (by omega) hφ_inv0 hφ_inv1
  have hlim_tot : Filter.Tendsto
      (fun g : ℕ ↦
        ((g : ℝ) + 2) ^ 2 * (Real.goldenRatio⁻¹) ^ (g / 1) +
        ((g : ℝ) + 2) ^ 2 * q_shal ^ (g / 2) +
        306 * (((g : ℝ) + 2) ^ 4 * q_deep ^ (g / 1)) +
        2 * (((g : ℝ) + 2) ^ 4 * ((99 : ℝ) / 100) ^ (g / 100)) +
        ((g : ℝ) + 2) ^ 3 * (Real.goldenRatio⁻¹) ^ (g / 20))
      Filter.atTop (nhds 0) := by
    simpa using ((((hlim1.add hlim_s).add hlim2).add hlim3).add hlim4)
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun g ↦ div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (pow_nonneg Real.goldenRatio_pos.le g))
    ?_ hlim_tot
  filter_upwards [Filter.eventually_ge_atTop 200] with g hg
  set AllS := (finite_numericalSemigroupsOfGenus g).toFinset
  let innerSum : AddSubmonoid ℕ → ℝ := fun S ↦
    ∑ e ∈ (finite_effectiveGenerators S).toFinset, (effectivityStepExcess S e : ℝ)
  have hinner_nonordinary_le : ∀ S ∈ AllS, S ≠ ordinaryNumericalSemigroup g →
      innerSum S ≤ (g : ℝ) + 2 := by
    intro S hSm hne
    have hS := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hSm
    have hcard_le : (finite_effectiveGenerators S).toFinset.card ≤ g + 1 := by
      rw [← Set.ncard_eq_toFinset_card _ (finite_effectiveGenerators S),
        ← numericalEffectivity_def]
      exact numericalEffectivity_le_of_mem_numericalSemigroupsOfGenus hS
    calc
      innerSum S ≤ ∑ _e ∈ (finite_effectiveGenerators S).toFinset, (1 : ℝ) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have he' := (finite_effectiveGenerators S).mem_toFinset.mp he
        exact_mod_cast effectivityStepExcess_le_one_of_ne_ordinary hS hne he'
      _ = ((finite_effectiveGenerators S).toFinset.card : ℝ) := by simp
      _ ≤ (g : ℝ) + 2 := by
        have : (finite_effectiveGenerators S).toFinset.card ≤ g + 2 := by omega
        exact_mod_cast this
  let S_ord : Finset (AddSubmonoid ℕ) := {ordinaryNumericalSemigroup g}
  let S_shal := AllS.filter (fun S ↦
    S ≠ ordinaryNumericalSemigroup g ∧
    S.numericalConductor ≤ S.numericalMultiplicity + S.numericalMultiplicity / 2)
  let S_deep := AllS.filter (fun S ↦ S ≠ ordinaryNumericalSemigroup g ∧ S ∈ deepSemigroupsOfGenus g)
  let S_large := AllS.filter (fun S ↦
    S ≠ ordinaryNumericalSemigroup g ∧ S ∈ depthThreeSemigroupsOfGenus g ∧
    2 * S.numericalMultiplicity < S.numericalConductor ∧
    g ≤ 100 * (S.numericalConductor - 1 - 2 * S.numericalMultiplicity))
  let S_small := AllS.filter (fun S ↦
    S ≠ ordinaryNumericalSemigroup g ∧ S ∈ depthThreeSemigroupsOfGenus g ∧
    ¬ (S.numericalConductor ≤ S.numericalMultiplicity + S.numericalMultiplicity / 2) ∧
    ¬ (2 * S.numericalMultiplicity < S.numericalConductor ∧
      g ≤ 100 * (S.numericalConductor - 1 - 2 * S.numericalMultiplicity)))
  have hcov_all : AllS ⊆ S_ord ∪ S_shal ∪ S_deep ∪ S_large ∪ S_small := by
    intro S hSm
    by_cases hord : S = ordinaryNumericalSemigroup g
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_singleton.mpr hord))))
    · by_cases hsh : S.numericalConductor ≤ S.numericalMultiplicity + S.numericalMultiplicity / 2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSm, hord, hsh⟩))))
      · have hS := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hSm
        have hunion := numericalSemigroupsOfGenus_eq_union_depthThree_deep g
        rw [hunion] at hS
        rcases hS with h3 | hd
        · by_cases hlg : 2 * S.numericalMultiplicity < S.numericalConductor ∧
              g ≤ 100 * (S.numericalConductor - 1 - 2 * S.numericalMultiplicity)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hSm, hord, h3, hlg.1, hlg.2⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hSm, hord, h3, hsh, hlg⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSm, hord, hd⟩)))
  have hsum_split : (∑ S ∈ AllS, innerSum S) / Real.goldenRatio ^ g ≤
      (∑ S ∈ S_ord, innerSum S) / Real.goldenRatio ^ g +
      (∑ S ∈ S_shal, innerSum S) / Real.goldenRatio ^ g +
      (∑ S ∈ S_deep, innerSum S) / Real.goldenRatio ^ g +
      (∑ S ∈ S_large, innerSum S) / Real.goldenRatio ^ g +
      (∑ S ∈ S_small, innerSum S) / Real.goldenRatio ^ g := by
    have hnn : ∀ S, 0 ≤ innerSum S := fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have h1 : ∑ S ∈ AllS, innerSum S ≤
        ∑ S ∈ S_ord ∪ S_shal ∪ S_deep ∪ S_large ∪ S_small, innerSum S :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov_all fun S _ _ ↦ hnn S
    have h2 : ∑ S ∈ S_ord ∪ S_shal ∪ S_deep ∪ S_large ∪ S_small, innerSum S ≤
        (∑ S ∈ S_ord, innerSum S) + (∑ S ∈ S_shal, innerSum S) + (∑ S ∈ S_deep, innerSum S) +
        (∑ S ∈ S_large, innerSum S) + (∑ S ∈ S_small, innerSum S) := by
      have hsum_union_le : ∀ A B : Finset (AddSubmonoid ℕ),
          ∑ S ∈ A ∪ B, innerSum S ≤ ∑ S ∈ A, innerSum S + ∑ S ∈ B, innerSum S := fun A B ↦ by
        have hunion_eq : (A \ B) ∪ B = A ∪ B := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          by_cases hx : x ∈ B
          · simp [hx]
          · simp [hx]
        rw [← hunion_eq, Finset.sum_union Finset.sdiff_disjoint]
        exact add_le_add_left
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun S _ _ ↦ hnn S) _
      have u0 := hsum_union_le (S_ord ∪ S_shal ∪ S_deep ∪ S_large) S_small
      have u1 := hsum_union_le (S_ord ∪ S_shal ∪ S_deep) S_large
      have u2 := hsum_union_le (S_ord ∪ S_shal) S_deep
      have u3 := hsum_union_le S_ord S_shal
      linarith
    have hdiv := div_le_div_of_nonneg_right (h1.trans h2) (pow_nonneg Real.goldenRatio_pos.le g)
    simpa only [add_div] using hdiv
  have hb_shal : (∑ S ∈ S_shal, innerSum S) / Real.goldenRatio ^ g ≤
      ((g : ℝ) + 2) ^ 2 * q_shal ^ (g / 2) := by
    have hmaps_m : ∀ S ∈ S_shal, S.numericalMultiplicity ∈ Finset.Icc 1 (g + 1) := by
      intro S hS
      have hSg := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp (Finset.mem_filter.mp hS).1
      exact Finset.mem_Icc.mpr ⟨numericalMultiplicity_pos hSg.1,
        numericalMultiplicity_le_of_mem_numericalSemigroupsOfGenus hSg⟩
    have hfib_m : ∀ m ∈ Finset.Icc 1 (g + 1),
        (S_shal.filter (fun S ↦ S.numericalMultiplicity = m)).card ≤ 2 ^ (g / 2) := by
      intro m hmI
      have hm_le : m ≤ g + 1 := (Finset.mem_Icc.mp hmI).2
      have hcard_inj : (S_shal.filter (fun S ↦ S.numericalMultiplicity = m)).card ≤
          ((Finset.Ico 1 (m / 2)).powerset).card := by
        refine Finset.card_le_card_of_injOn
          (fun S ↦ (Finset.Ico 1 (m / 2)).filter (fun x ↦ 1 ≤ kunzCoord S x)) ?_ ?_
        · intro S _
          exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
        · intro S₁ hS₁ S₂ hS₂ hset_eq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hS₁ hS₂
          have hSg₁ := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hS₁.1.1
          have hSg₂ := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hS₂.1.1
          refine eq_of_numericalMultiplicity_eq_of_kunzCoord_eq hSg₁.1 hSg₂.1
            (hS₁.2.trans hS₂.2.symm) fun x hx ↦ ?_
          rw [hS₁.2] at hx
          have hx' := Finset.mem_Ico.mp hx
          by_cases hlt : x < m / 2
          · have hx_low : x ∈ Finset.Ico 1 (m / 2) := Finset.mem_Ico.mpr ⟨hx'.1, hlt⟩
            have hle₁ : kunzCoord S₁ x ≤ 1 := kunzCoord_le_of_add_one_mul_add_mem
              (mem_of_numericalConductor_le hSg₁.1 (by
                have hc := hS₁.1.2.2
                rw [hS₁.2] at hc ⊢
                omega))
            have hle₂ : kunzCoord S₂ x ≤ 1 := kunzCoord_le_of_add_one_mul_add_mem
              (mem_of_numericalConductor_le hSg₂.1 (by
                have hc := hS₂.1.2.2
                rw [hS₂.2] at hc ⊢
                omega))
            have hmem_iff := Finset.ext_iff.mp hset_eq x
            simp only [Finset.mem_filter, hx_low, true_and] at hmem_iff
            omega
          · have h0₁ : kunzCoord S₁ x ≤ 0 := kunzCoord_le_of_add_one_mul_add_mem
              (mem_of_numericalConductor_le hSg₁.1 (by
                have hc := hS₁.1.2.2
                rw [hS₁.2] at hc ⊢
                omega))
            have h0₂ : kunzCoord S₂ x ≤ 0 := kunzCoord_le_of_add_one_mul_add_mem
              (mem_of_numericalConductor_le hSg₂.1 (by
                have hc := hS₂.1.2.2
                rw [hS₂.2] at hc ⊢
                omega))
            omega
      rw [Finset.card_powerset, Nat.card_Ico] at hcard_inj
      exact hcard_inj.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hcard_shal : S_shal.card ≤ (g + 2) * 2 ^ (g / 2) := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps_m]
      calc
        ∑ m ∈ Finset.Icc 1 (g + 1),
            (S_shal.filter (fun S ↦ S.numericalMultiplicity = m)).card
            ≤ ∑ _m ∈ Finset.Icc 1 (g + 1), 2 ^ (g / 2) := Finset.sum_le_sum hfib_m
        _ = (Finset.Icc 1 (g + 1)).card * 2 ^ (g / 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (g + 2) * 2 ^ (g / 2) := Nat.mul_le_mul_right _ (by
          rw [Nat.card_Icc]
          omega)
    have hsum_s : ∑ S ∈ S_shal, innerSum S ≤ ((g : ℝ) + 2) ^ 2 * (2 : ℝ) ^ (g / 2) := by
      calc
        ∑ S ∈ S_shal, innerSum S ≤ ∑ _S ∈ S_shal, ((g : ℝ) + 2) :=
          Finset.sum_le_sum fun S hS ↦
            hinner_nonordinary_le S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2.1
        _ = (S_shal.card : ℝ) * ((g : ℝ) + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((g + 2 : ℕ) * 2 ^ (g / 2) : ℕ) : ℝ) * ((g : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_shal) (by positivity)
        _ = ((g : ℝ) + 2) ^ 2 * (2 : ℝ) ^ (g / 2) := by
          push_cast
          ring
    have hφ_pos : 0 < Real.goldenRatio ^ g := pow_pos Real.goldenRatio_pos g
    have hφ2_pos : 0 < (Real.goldenRatio ^ 2) ^ (g / 2) := by positivity
    have hφ_pow_le : (Real.goldenRatio ^ 2) ^ (g / 2) ≤ Real.goldenRatio ^ g := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
    calc
      (∑ S ∈ S_shal, innerSum S) / Real.goldenRatio ^ g
          ≤ (((g : ℝ) + 2) ^ 2 * (2 : ℝ) ^ (g / 2)) / Real.goldenRatio ^ g :=
            div_le_div_of_nonneg_right hsum_s hφ_pos.le
      _ ≤ (((g : ℝ) + 2) ^ 2 * (2 : ℝ) ^ (g / 2)) / (Real.goldenRatio ^ 2) ^ (g / 2) :=
            div_le_div_of_nonneg_left (by positivity) hφ2_pos hφ_pow_le
      _ = ((g : ℝ) + 2) ^ 2 * q_shal ^ (g / 2) := by
            rw [mul_div_assoc, ← div_pow]
  have hb1 : (∑ S ∈ S_ord, innerSum S) / Real.goldenRatio ^ g ≤
      ((g : ℝ) + 2) ^ 2 * (Real.goldenRatio⁻¹) ^ (g / 1) := by
    dsimp only [S_ord]
    rw [Finset.sum_singleton, Nat.div_one, inv_pow, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg Real.goldenRatio_pos.le g)
    have hSg := ordinaryNumericalSemigroup_mem_numericalSemigroupsOfGenus g
    have hcard_eg : (finite_effectiveGenerators (ordinaryNumericalSemigroup g)).toFinset.card ≤
        g + 2 := by
      have h := numericalEffectivity_ordinaryNumericalSemigroup g
      rw [numericalEffectivity_def,
        Set.ncard_eq_toFinset_card _ (finite_effectiveGenerators _)] at h
      omega
    have hexc_le : ∀ e ∈ (finite_effectiveGenerators (ordinaryNumericalSemigroup g)).toFinset,
        (effectivityStepExcess (ordinaryNumericalSemigroup g) e : ℝ) ≤ (g : ℝ) + 2 := by
      intro e he
      have he' := (finite_effectiveGenerators _).mem_toFinset.mp he
      have hT := (eraseMinimalGenerator_mem_and_numericalFrobenius_eq hSg he').1
      have hT_eff := numericalEffectivity_le_of_mem_numericalSemigroupsOfGenus hT
      have hex_nat : effectivityStepExcess (ordinaryNumericalSemigroup g) e ≤ g + 2 := by
        rw [effectivityStepExcess_def]
        omega
      exact_mod_cast hex_nat
    calc
      innerSum (ordinaryNumericalSemigroup g)
          ≤ ∑ _e ∈ (finite_effectiveGenerators (ordinaryNumericalSemigroup g)).toFinset,
              ((g : ℝ) + 2) := Finset.sum_le_sum hexc_le
      _ = ((finite_effectiveGenerators (ordinaryNumericalSemigroup g)).toFinset.card : ℝ) *
            ((g : ℝ) + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((g : ℝ) + 2) * ((g : ℝ) + 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_eg) (by positivity)
      _ = ((g : ℝ) + 2) ^ 2 := by ring
  have hb2 : (∑ S ∈ S_deep, innerSum S) / Real.goldenRatio ^ g ≤
      306 * (((g : ℝ) + 2) ^ 4 * q_deep ^ (g / 1)) := by
    have hfin_d : (deepSemigroupsOfGenus g).Finite :=
      (finite_numericalSemigroupsOfGenus g).subset
        (fun _ h ↦ (mem_deepSemigroupsOfGenus_iff.mp h).1)
    have hcard_d : S_deep.card ≤ (deepSemigroupsOfGenus g).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin_d]
      refine Finset.card_le_card fun S hS ↦ ?_
      exact hfin_d.mem_toFinset.mpr (Finset.mem_filter.mp hS).2.2
    have hsum_d : ∑ S ∈ S_deep, innerSum S ≤ (S_deep.card : ℝ) * ((g : ℝ) + 2) := by
      calc
        ∑ S ∈ S_deep, innerSum S ≤ ∑ _S ∈ S_deep, ((g : ℝ) + 2) :=
          Finset.sum_le_sum fun S hS ↦
            hinner_nonordinary_le S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2.1
        _ = (S_deep.card : ℝ) * ((g : ℝ) + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hd_ncard := ncard_deepSemigroupsOfGenus_le g
    have hφ_pos : 0 < Real.goldenRatio ^ g := pow_pos Real.goldenRatio_pos g
    rw [Nat.div_one]
    calc
      (∑ S ∈ S_deep, innerSum S) / Real.goldenRatio ^ g
          ≤ (((deepSemigroupsOfGenus g).ncard : ℝ) * ((g : ℝ) + 2)) / Real.goldenRatio ^ g := by
            refine div_le_div_of_nonneg_right (hsum_d.trans ?_) hφ_pos.le
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_d) (by positivity)
      _ ≤ (306 * ((g : ℝ) + 1) ^ 3 * ((323 : ℝ) / 200) ^ g * ((g : ℝ) + 2)) /
            Real.goldenRatio ^ g :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hd_ncard (by positivity)) hφ_pos.le
      _ ≤ 306 * (((g : ℝ) + 2) ^ 4 * q_deep ^ g) := by
            have h12 : ((g : ℝ) + 1) ^ 3 ≤ ((g : ℝ) + 2) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 3
            have hqg : ((323 : ℝ) / 200) ^ g / Real.goldenRatio ^ g = q_deep ^ g :=
              (div_pow _ _ g).symm
            have hrew : (306 * ((g : ℝ) + 1) ^ 3 * ((323 : ℝ) / 200) ^ g * ((g : ℝ) + 2)) /
                Real.goldenRatio ^ g =
                306 * (((g : ℝ) + 1) ^ 3 * ((g : ℝ) + 2)) * q_deep ^ g := by
              rw [← hqg]
              ring
            rw [hrew]
            have hq_nn : (0 : ℝ) ≤ q_deep ^ g := pow_nonneg hqd0 g
            have h4 : ((g : ℝ) + 1) ^ 3 * ((g : ℝ) + 2) ≤ ((g : ℝ) + 2) ^ 4 := by
              calc
                ((g : ℝ) + 1) ^ 3 * ((g : ℝ) + 2) ≤ ((g : ℝ) + 2) ^ 3 * ((g : ℝ) + 2) :=
                  mul_le_mul_of_nonneg_right h12 (by positivity)
                _ = ((g : ℝ) + 2) ^ 4 := by ring
            nlinarith
  have hb3 : (∑ S ∈ S_large, innerSum S) / Real.goldenRatio ^ g ≤
      2 * (((g : ℝ) + 2) ^ 4 * ((99 : ℝ) / 100) ^ (g / 100)) := by
    set LargeSet := {S ∈ depthThreeSemigroupsOfGenus g |
      2 * S.numericalMultiplicity < S.numericalConductor ∧
      g ≤ 100 * (S.numericalConductor - 1 - 2 * S.numericalMultiplicity)}
    have hfin_l : LargeSet.Finite := (finite_numericalSemigroupsOfGenus g).subset
      (fun _ h ↦ (mem_depthThreeSemigroupsOfGenus_iff.mp h.1).1)
    have hcard_l : S_large.card ≤ LargeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin_l]
      refine Finset.card_le_card fun S hS ↦ ?_
      rcases Finset.mem_filter.mp hS with ⟨_, _, h3, hgt, hge⟩
      exact hfin_l.mem_toFinset.mpr ⟨h3, hgt, hge⟩
    have hsum_l : ∑ S ∈ S_large, innerSum S ≤ (S_large.card : ℝ) * ((g : ℝ) + 2) := by
      calc
        ∑ S ∈ S_large, innerSum S ≤ ∑ _S ∈ S_large, ((g : ℝ) + 2) :=
          Finset.sum_le_sum fun S hS ↦
            hinner_nonordinary_le S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2.1
        _ = (S_large.card : ℝ) * ((g : ℝ) + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hl_div := ncard_largeM_depthThree_le g
    have hφ_pos : 0 < Real.goldenRatio ^ g := pow_pos Real.goldenRatio_pos g
    calc
      (∑ S ∈ S_large, innerSum S) / Real.goldenRatio ^ g
          ≤ ((LargeSet.ncard : ℝ) / Real.goldenRatio ^ g) * ((g : ℝ) + 2) := by
            rw [div_mul_eq_mul_div]
            refine div_le_div_of_nonneg_right (hsum_l.trans ?_) hφ_pos.le
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_l) (by positivity)
      _ ≤ (2 * ((g : ℝ) + 1) ^ 3 * ((99 : ℝ) / 100) ^ (g / 100)) * ((g : ℝ) + 2) :=
            mul_le_mul_of_nonneg_right hl_div (by positivity)
      _ ≤ 2 * (((g : ℝ) + 2) ^ 4 * ((99 : ℝ) / 100) ^ (g / 100)) := by
            have h12 : ((g : ℝ) + 1) ^ 3 ≤ ((g : ℝ) + 2) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 3
            have hpow_nn : (0 : ℝ) ≤ ((99 : ℝ) / 100) ^ (g / 100) := by positivity
            have h4 : ((g : ℝ) + 1) ^ 3 * ((g : ℝ) + 2) ≤ ((g : ℝ) + 2) ^ 4 := by
              calc
                ((g : ℝ) + 1) ^ 3 * ((g : ℝ) + 2) ≤ ((g : ℝ) + 2) ^ 3 * ((g : ℝ) + 2) :=
                  mul_le_mul_of_nonneg_right h12 (by positivity)
                _ = ((g : ℝ) + 2) ^ 4 := by ring
            nlinarith
  have hb4 : (∑ S ∈ S_small, innerSum S) / Real.goldenRatio ^ g ≤
      ((g : ℝ) + 2) ^ 3 * (Real.goldenRatio⁻¹) ^ (g / 20) := by
    let BadEdges := (S_small.sigma fun S ↦ (finite_effectiveGenerators S).toFinset).filter
      (fun p ↦ effectivityStepExcess p.1 p.2 ≠ 0)
    have hsum_eq_edges : ∑ S ∈ S_small, innerSum S = (BadEdges.card : ℝ) := by
      symm
      dsimp only [innerSum, BadEdges]
      rw [← Finset.sum_boole (R := ℝ)
        (p := fun p : Σ _ : AddSubmonoid ℕ, ℕ ↦ effectivityStepExcess p.1 p.2 ≠ 0),
        Finset.sum_sigma]
      refine Finset.sum_congr rfl fun S hSm_s ↦ Finset.sum_congr rfl fun e he_f ↦ ?_
      have hSm := Finset.mem_filter.mp hSm_s
      have hS := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hSm.1
      have he := (finite_effectiveGenerators S).mem_toFinset.mp he_f
      have hle1 := effectivityStepExcess_le_one_of_ne_ordinary hS hSm.2.1 he
      by_cases hne0 : effectivityStepExcess S e ≠ 0
      · rw [ite_eq_left hne0]
        have h1 : effectivityStepExcess S e = 1 := by omega
        simp [h1]
      · rw [ite_eq_right hne0]
        push Not at hne0
        simp [hne0]
    let Msmall : AddSubmonoid ℕ → ℕ := fun S ↦
      if 2 * S.numericalMultiplicity < S.numericalConductor then
        S.numericalConductor - 1 - 2 * S.numericalMultiplicity
      else 0
    let idxTriples := ((Finset.range g).filter (fun M ↦ 100 * M < g) ×ˢ
      Finset.Icc 2 (g + 1)).sigma (fun q ↦ Finset.Ico 1 q.2)
    let tagEdge : (Σ _ : AddSubmonoid ℕ, ℕ) → Σ _ : (ℕ × ℕ), ℕ := fun p ↦
      ⟨(Msmall p.1, p.1.numericalMultiplicity), p.2 % p.1.numericalMultiplicity⟩
    have hmaps_edge : ∀ p ∈ BadEdges, tagEdge p ∈ idxTriples := by
      rintro ⟨S, e⟩ hp
      rw [Finset.mem_filter, Finset.mem_sigma] at hp
      dsimp only at hp
      rcases Finset.mem_filter.mp hp.1.1 with ⟨hSm, hne_ord, h3, _, hnot_lg⟩
      have hS := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hSm
      have he := (finite_effectiveGenerators S).mem_toFinset.mp hp.1.2
      obtain ⟨_, hm_le_g, _⟩ :=
        ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary hS hne_ord
      have hm2 : 2 ≤ S.numericalMultiplicity := by
        have hm_pos := numericalMultiplicity_pos hS.1
        by_contra hlt2
        have hm1 : S.numericalMultiplicity = 1 := by omega
        have htop : S = ⊤ := top_unique fun n _ ↦ by
          have h1 : 1 ∈ S := hm1 ▸ numericalMultiplicity_mem hS.1
          simpa using S.nsmul_mem h1 n
        have hgen0 : S.numericalGenus = 0 := by rw [htop, numericalGenus_top]
        rw [hS.2] at hgen0
        omega
      obtain ⟨hr_pos, hr_lt, _⟩ := effectiveGenerator_eq_apery_of_ne_ordinary hS hne_ord he
      have hM_lt : 100 * Msmall S < g := by
        dsimp only [Msmall]
        by_cases hgt : 2 * S.numericalMultiplicity < S.numericalConductor
        · rw [ite_eq_left hgt]
          have : ¬ g ≤ 100 * (S.numericalConductor - 1 - 2 * S.numericalMultiplicity) :=
            fun h ↦ hnot_lg ⟨hgt, h⟩
          omega
        · rw [ite_eq_right hgt]
          omega
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc, Finset.mem_Ico]
      dsimp only [tagEdge]
      exact ⟨⟨⟨by omega, hM_lt⟩, ⟨hm2, by omega⟩⟩, ⟨hr_pos, hr_lt⟩⟩
    rw [hsum_eq_edges, Finset.card_eq_sum_card_fiberwise hmaps_edge, Nat.cast_sum,
      div_eq_mul_inv, Finset.sum_mul]
    have hfib_edge : ∀ t ∈ idxTriples,
        (((BadEdges.filter (fun p ↦ tagEdge p = t)).card : ℕ) : ℝ) / Real.goldenRatio ^ g ≤
          (Real.goldenRatio⁻¹) ^ (g / 20) := by
      rintro ⟨⟨M, m⟩, r⟩ ht
      rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Icc] at ht
      rcases ht with ⟨⟨⟨_, hM_lt⟩, ⟨hm2, _⟩⟩, hr_ico⟩
      dsimp only at hM_lt hm2 hr_ico
      let BadSet := {S ∈ depthThreeSemigroupsOfGenus g |
        S.numericalMultiplicity = m ∧ S.numericalConductor ≤ 2 * m + M + 1 ∧
        (if m / 2 < r then
          ∀ a ∈ Finset.Ico 1 m, ∀ b ∈ Finset.Ico 1 m, a + b = r →
            ¬ (kunzCoord S a = 0 ∧ kunzCoord S b = 0)
        else
          ∀ a ∈ Finset.Ico 1 m, ∀ b ∈ Finset.Ico 1 m, a ≠ r → b ≠ r → a + b = m + r →
            ¬ (kunzCoord S a = 0 ∧ kunzCoord S b = 0))}
      have hfin_bad : BadSet.Finite :=
        (finite_numericalSemigroupsOfGenus g).subset
          (fun _ h ↦ (mem_depthThreeSemigroupsOfGenus_iff.mp h.1).1)
      have hcard_inj : (BadEdges.filter (fun p ↦ tagEdge p = ⟨(M, m), r⟩)).card ≤
          BadSet.ncard := by
        rw [Set.ncard_eq_toFinset_card _ hfin_bad]
        refine Finset.card_le_card_of_injOn (fun p ↦ p.1) ?_ ?_
        · rintro ⟨S, e⟩ hp
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_sigma,
            Sigma.ext_iff, heq_eq_eq, Prod.mk.injEq] at hp
          dsimp only [tagEdge] at hp
          rcases hp with ⟨⟨⟨hSm_s, he_fin⟩, hne0⟩, ⟨hM_eq, hm_eq⟩, hr_eq⟩
          rcases Finset.mem_filter.mp hSm_s with ⟨hSm, hne_ord, h3, hnot_shal, _⟩
          have hS := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hSm
          have he := (finite_effectiveGenerators S).mem_toFinset.mp he_fin
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]
          dsimp only
          refine ⟨h3, hm_eq, ?_, ?_⟩
          · dsimp only [Msmall] at hM_eq
            subst hm_eq
            by_cases hgt : 2 * S.numericalMultiplicity < S.numericalConductor
            · rw [ite_eq_left hgt] at hM_eq
              omega
            · rw [ite_eq_right hgt] at hM_eq
              omega
          · by_cases hgt_r : m / 2 < r
            · rw [ite_eq_left hgt_r]
              intro a ha b hb hab ⟨hka, hkb⟩
              apply hne0
              refine effectivityStepExcess_eq_zero_of_zero_pair hS hne_ord he (Or.inl ?_)
              rw [hr_eq, hm_eq]
              exact ⟨a, ha, b, hb, hab, hka, hkb⟩
            · rw [ite_eq_right hgt_r]
              intro a ha b hb har hbr hab ⟨hka, hkb⟩
              apply hne0
              obtain ⟨_, _, hap⟩ := effectiveGenerator_eq_apery_of_ne_ordinary hS hne_ord he
              have hF_lt_e : S.numericalFrobenius < (e : ℤ) := he.2
              have hF1 := numericalFrobenius_add_one S
              have hcond_le_e : S.numericalConductor ≤ e := by omega
              have hk1 : 1 ≤ kunzCoord S (e % S.numericalMultiplicity) := by
                by_contra hk0
                have hk_eq0 : kunzCoord S (e % S.numericalMultiplicity) = 0 :=
                  Nat.eq_zero_of_not_pos hk0
                rw [hk_eq0, zero_add, one_mul, hr_eq] at hap
                rw [hm_eq] at hnot_shal hap
                omega
              refine effectivityStepExcess_eq_zero_of_zero_pair hS hne_ord he (Or.inr ⟨hk1, ?_⟩)
              rw [hr_eq, hm_eq]
              exact ⟨a, ha, b, hb, har, hbr, hab, hka, hkb⟩
        · rintro ⟨S₁, e₁⟩ hp₁ ⟨S₂, e₂⟩ hp₂ hS_eq
          dsimp only at hS_eq
          subst hS_eq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_sigma,
            Sigma.ext_iff, heq_eq_eq] at hp₁ hp₂
          dsimp only [tagEdge] at hp₁ hp₂
          rcases Finset.mem_filter.mp hp₁.1.1.1 with ⟨hSm, hne_ord, _⟩
          have hS := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hSm
          have he₁ := (finite_effectiveGenerators S₁).mem_toFinset.mp hp₁.1.1.2
          have he₂ := (finite_effectiveGenerators S₁).mem_toFinset.mp hp₂.1.1.2
          obtain ⟨_, _, hap₁⟩ := effectiveGenerator_eq_apery_of_ne_ordinary hS hne_ord he₁
          obtain ⟨_, _, hap₂⟩ := effectiveGenerator_eq_apery_of_ne_ordinary hS hne_ord he₂
          have hrem_eq : e₁ % S₁.numericalMultiplicity = e₂ % S₁.numericalMultiplicity :=
            hp₁.2.2.trans hp₂.2.2.symm
          have he_eq : e₁ = e₂ := by rw [hap₁, hap₂, hrem_eq]
          exact Sigma.ext rfl (heq_of_eq he_eq)
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_inj)
        (pow_nonneg Real.goldenRatio_pos.le g)).trans
        (ncard_bad_smallM_fiber_le hg hM_lt hm2 hr_ico)
    have hcard_triples : (idxTriples.card : ℝ) ≤ ((g : ℝ) + 2) ^ 3 := by
      dsimp only [idxTriples]
      rw [Finset.card_sigma]
      have hle_each : ∀ q ∈ (Finset.range g).filter (fun M ↦ 100 * M < g) ×ˢ Finset.Icc 2 (g + 1),
          (Finset.Ico 1 q.2).card ≤ g + 2 := by
        rintro ⟨M, m⟩ hq
        rw [Finset.mem_product, Finset.mem_Icc] at hq
        rw [Nat.card_Ico]
        omega
      have h1 : ∑ q ∈ (Finset.range g).filter (fun M ↦ 100 * M < g) ×ˢ Finset.Icc 2 (g + 1),
          (Finset.Ico 1 q.2).card ≤
          (((Finset.range g).filter (fun M ↦ 100 * M < g)).card *
            (Finset.Icc 2 (g + 1)).card) * (g + 2) := by
        rw [← Finset.card_product, ← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum hle_each
      have hcM : ((Finset.range g).filter (fun M ↦ 100 * M < g)).card ≤ g + 2 :=
        (Finset.card_filter_le _ _).trans (by
          rw [Finset.card_range]
          omega)
      have hcm : (Finset.Icc 2 (g + 1)).card ≤ g + 2 := by
        rw [Nat.card_Icc]
        omega
      have htot : ∑ q ∈ (Finset.range g).filter (fun M ↦ 100 * M < g) ×ˢ Finset.Icc 2 (g + 1),
          (Finset.Ico 1 q.2).card ≤ (g + 2) * (g + 2) * (g + 2) :=
        h1.trans (Nat.mul_le_mul_right (g + 2) (Nat.mul_le_mul hcM hcm))
      calc
        ((∑ q ∈ (Finset.range g).filter (fun M ↦ 100 * M < g) ×ˢ Finset.Icc 2 (g + 1),
            (Finset.Ico 1 q.2).card : ℕ) : ℝ)
            ≤ (((g + 2) * (g + 2) * (g + 2) : ℕ) : ℝ) := by exact_mod_cast htot
        _ = ((g : ℝ) + 2) ^ 3 := by
          push_cast
          ring
    calc
      ∑ t ∈ idxTriples,
          (((BadEdges.filter (fun p ↦ tagEdge p = t)).card : ℕ) : ℝ) * (Real.goldenRatio ^ g)⁻¹
          ≤ ∑ _t ∈ idxTriples, (Real.goldenRatio⁻¹) ^ (g / 20) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            rw [← div_eq_mul_inv]
            exact hfib_edge t ht
      _ = (idxTriples.card : ℝ) * (Real.goldenRatio⁻¹) ^ (g / 20) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((g : ℝ) + 2) ^ 3 * (Real.goldenRatio⁻¹) ^ (g / 20) :=
            mul_le_mul_of_nonneg_right hcard_triples (by positivity)
  linarith [hsum_split, hb1, hb_shal, hb2, hb3, hb4]

end TotalExcessTendstoZero

section EffectivityDistribution

/-- Zhai's explicit asymptotic genus constant `(φ / √5) * (1 + ∑' M : ℕ, zhaoWeight M)`. -/
noncomputable def zhaiLimitConstant : ℝ :=
  (Real.goldenRatio / √5) * (1 + ∑' M : ℕ, zhaoWeight M)

/-- Definitional unfolding of `PaperLib.AddSubmonoid.zhaiLimitConstant`. -/
theorem zhaiLimitConstant_def :
    zhaiLimitConstant = (Real.goldenRatio / √5) * (1 + ∑' M : ℕ, zhaoWeight M) := by
  rw [zhaiLimitConstant]

/-- Strict positivity `0 < zhaiLimitConstant`. -/
theorem zhaiLimitConstant_pos : 0 < zhaiLimitConstant := by
  rw [zhaiLimitConstant_def]
  exact zhai_genusCount_limit_pos

/-- Convergence `N(g) / φ^g → zhaiLimitConstant` as `g → ∞`. -/
theorem tendsto_genusCount_div_goldenRatio_pow :
    Filter.Tendsto
      (fun g : ℕ ↦ (numericalSemigroupGenusCount g : ℝ) / Real.goldenRatio ^ g)
      Filter.atTop (nhds zhaiLimitConstant) := by
  rw [zhaiLimitConstant_def]
  exact zhai_genusCount_tendsto

private theorem card_filter_gt_lt {A : Finset ℕ} {e : ℕ} (he : e ∈ A) :
    (A.filter (e < ·)).card < A.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro hEq
  rw [← hEq, Finset.mem_filter] at he
  exact lt_irrefl e he.2

private theorem card_filter_gt_inj (A : Finset ℕ) :
    Set.InjOn (fun e ↦ (A.filter (e < ·)).card) (A : Set ℕ) := by
  intro a ha b hb hEq
  rcases lt_trichotomy a b with hab | rfl | hba
  · exfalso
    have hsub : A.filter (b < ·) ⊂ A.filter (a < ·) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun hEq' ↦ ?_⟩
      · rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hab.trans hx.2⟩
      · have hb_mem : b ∈ A.filter (a < ·) := Finset.mem_filter.mpr ⟨hb, hab⟩
        rw [← hEq', Finset.mem_filter] at hb_mem
        exact lt_irrefl b hb_mem.2
    exact (Finset.card_lt_card hsub).ne hEq.symm
  · rfl
  · exfalso
    have hsub : A.filter (a < ·) ⊂ A.filter (b < ·) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun hEq' ↦ ?_⟩
      · rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hba.trans hx.2⟩
      · have ha_mem : a ∈ A.filter (b < ·) := Finset.mem_filter.mpr ⟨ha, hba⟩
        rw [← hEq', Finset.mem_filter] at ha_mem
        exact lt_irrefl a ha_mem.2
    exact (Finset.card_lt_card hsub).ne hEq

private theorem image_card_filter_gt_eq_range (A : Finset ℕ) :
    A.image (fun e ↦ (A.filter (e < ·)).card) = Finset.range A.card := by
  refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
  · rcases Finset.mem_image.mp hk with ⟨e, he, rfl⟩
    exact Finset.mem_range.mpr (card_filter_gt_lt he)
  · rw [Finset.card_image_of_injOn (card_filter_gt_inj A), Finset.card_range]

private theorem sum_boole_card_filter_gt_eq (A : Finset ℕ) (j : ℕ) :
    ∑ e ∈ A, (if (A.filter (e < ·)).card = j then (1 : ℝ) else 0) =
      if j + 1 ≤ A.card then 1 else 0 := by
  rw [Finset.sum_boole]
  by_cases hj : j + 1 ≤ A.card
  · rw [ite_eq_left hj]
    have hj_mem : j ∈ A.image (fun e ↦ (A.filter (e < ·)).card) := by
      rw [image_card_filter_gt_eq_range A, Finset.mem_range]
      omega
    rcases Finset.mem_image.mp hj_mem with ⟨e₀, he₀, he₀_eq⟩
    have hfilt_eq : A.filter (fun e ↦ (A.filter (e < ·)).card = j) = {e₀} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨he, heq⟩ ↦ card_filter_gt_inj A he he₀ (heq.trans he₀_eq.symm), ?_⟩
      rintro rfl
      exact ⟨he₀, he₀_eq⟩
    rw [hfilt_eq, Finset.card_singleton, Nat.cast_one]
  · rw [ite_eq_right hj]
    have hfilt_empty : A.filter (fun e ↦ (A.filter (e < ·)).card = j) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro he heq
      have hlt := card_filter_gt_lt he
      omega
    rw [hfilt_empty, Finset.card_empty, Nat.cast_zero]

private theorem abs_effectivityCount_succ_sub_sum_le (g j : ℕ) :
    |(numericalEffectivityCount (g + 1) j : ℝ) -
      ∑ h ∈ Finset.Icc (j + 1) (g + 1), (numericalEffectivityCount g h : ℝ)| ≤
      ∑ S ∈ (finite_numericalSemigroupsOfGenus g).toFinset,
        ∑ e ∈ (finite_effectiveGenerators S).toFinset,
          (effectivityStepExcess S e : ℝ) := by
  classical
  set Sset := (finite_numericalSemigroupsOfGenus g).toFinset
  set Tset := (finite_numericalSemigroupsOfGenus (g + 1)).toFinset
  let f : AddSubmonoid ℕ → Finset ℕ := fun S ↦ (finite_effectiveGenerators S).toFinset
  let Edges := Sset.sigma f
  have hLHS1 : (numericalEffectivityCount (g + 1) j : ℝ) =
      ∑ p ∈ Edges,
        if (eraseMinimalGenerator p.1 p.2).numericalEffectivity = j then (1 : ℝ) else 0 := by
    have hcard_T : numericalEffectivityCount (g + 1) j =
        (Tset.filter (fun T ↦ T.numericalEffectivity = j)).card := by
      rw [numericalEffectivityCount_def,
        Set.ncard_eq_toFinset_card _
          ((finite_numericalSemigroupsOfGenus (g + 1)).subset (Set.sep_subset _ _))]
      congr 1
      ext T
      simp only [Tset, Set.Finite.mem_toFinset, Set.mem_sep_iff, Finset.mem_filter]
    rw [hcard_T, ← Finset.sum_boole (R := ℝ)
      (p := fun T : AddSubmonoid ℕ ↦ T.numericalEffectivity = j)]
    symm
    refine Finset.sum_nbij (fun p ↦ eraseMinimalGenerator p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [Finset.mem_sigma] at hp
      exact (finite_numericalSemigroupsOfGenus (g + 1)).mem_toFinset.mpr
        (eraseMinimalGenerator_mem_and_numericalFrobenius_eq
          ((finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hp.1)
          ((finite_effectiveGenerators p.1).mem_toFinset.mp hp.2)).1
    · intro p₁ hp₁ p₂ hp₂ hEq
      rw [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
      have hS₁ := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hp₁.1
      have hS₂ := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hp₂.1
      have he₁ := (finite_effectiveGenerators p₁.1).mem_toFinset.mp hp₁.2
      have he₂ := (finite_effectiveGenerators p₂.1).mem_toFinset.mp hp₂.2
      have hmap := (semigroupTreeEquiv g).injective (a₁ := ⟨⟨p₁.1, hS₁⟩, ⟨p₁.2, he₁⟩⟩)
        (a₂ := ⟨⟨p₂.1, hS₂⟩, ⟨p₂.2, he₂⟩⟩) (Subtype.ext hEq)
      exact Sigma.ext (congr_arg (fun q ↦ q.1.val) hmap)
        (heq_of_eq (congr_arg (fun q ↦ q.2.val) hmap))
    · intro T hT
      have hTm := (finite_numericalSemigroupsOfGenus (g + 1)).mem_toFinset.mp hT
      set p := (semigroupTreeEquiv g).symm ⟨T, hTm⟩
      refine ⟨⟨p.1.val, p.2.val⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
        ⟨(finite_numericalSemigroupsOfGenus g).mem_toFinset.mpr p.1.property,
          (finite_effectiveGenerators p.1.val).mem_toFinset.mpr p.2.property⟩), ?_⟩
      simpa only [semigroupTreeEquiv_apply] using
        congr_arg Subtype.val ((semigroupTreeEquiv g).apply_symm_apply ⟨T, hTm⟩)
  have hLHS2 : ∑ h ∈ Finset.Icc (j + 1) (g + 1), (numericalEffectivityCount g h : ℝ) =
      ∑ p ∈ Edges, if ((f p.1).filter (p.2 < ·)).card = j then (1 : ℝ) else 0 := by
    have htail_eq : ∑ h ∈ Finset.Icc (j + 1) (g + 1), numericalEffectivityCount g h =
        (Sset.filter (fun S ↦ j + 1 ≤ S.numericalEffectivity)).card := by
      have hmaps : ∀ S ∈ Sset.filter (fun S ↦ j + 1 ≤ S.numericalEffectivity),
          S.numericalEffectivity ∈ Finset.Icc (j + 1) (g + 1) := fun S hS ↦ by
        rw [Finset.mem_filter] at hS
        have hSm := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hS.1
        exact Finset.mem_Icc.mpr
          ⟨hS.2, numericalEffectivity_le_of_mem_numericalSemigroupsOfGenus hSm⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hjh : j + 1 ≤ h := (Finset.mem_Icc.mp hh).1
      rw [numericalEffectivityCount_def,
        Set.ncard_eq_toFinset_card _
          ((finite_numericalSemigroupsOfGenus g).subset (Set.sep_subset _ _))]
      congr 1
      ext S
      simp only [Sset, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sep_iff]
      exact ⟨fun ⟨hS, hhS⟩ ↦ ⟨⟨hS, hhS ▸ hjh⟩, hhS⟩, fun ⟨⟨hS, _⟩, hhS⟩ ↦ ⟨hS, hhS⟩⟩
    rw [← Nat.cast_sum, htail_eq,
      ← Finset.sum_boole (R := ℝ)
        (p := fun S : AddSubmonoid ℕ ↦ j + 1 ≤ S.numericalEffectivity)]
    dsimp only [Edges]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [sum_boole_card_filter_gt_eq (f S) j]
    have hcard_f : (f S).card = S.numericalEffectivity := by
      rw [numericalEffectivity_def, Set.ncard_eq_toFinset_card _ (finite_effectiveGenerators S)]
    rw [hcard_f]
  rw [hLHS1, hLHS2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  dsimp only [Edges]
  rw [Finset.sum_sigma]
  refine Finset.sum_le_sum fun S hSm ↦ Finset.sum_le_sum fun e he_f ↦ ?_
  have hS := (finite_numericalSemigroupsOfGenus g).mem_toFinset.mp hSm
  have he := (finite_effectiveGenerators S).mem_toFinset.mp he_f
  have hadd := ncard_effectiveGenerators_gt_add_effectivityStepExcess hS he
  have hcard_gt : ((f S).filter (e < ·)).card = {s ∈ S.effectiveGenerators | e < s}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext s
    simp only [f, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sep_iff]
  rcases eq_or_ne (effectivityStepExcess S e) 0 with hex0 | hex_ne
  · have heff_eq : (eraseMinimalGenerator S e).numericalEffectivity =
        ((f S).filter (e < ·)).card := by
      rw [hcard_gt, ← hadd, hex0, add_zero]
    rw [heff_eq, sub_self, abs_zero, hex0, Nat.cast_zero]
  · have hge1 : (1 : ℝ) ≤ (effectivityStepExcess S e : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hex_ne
    have habs_le1 : |(if (eraseMinimalGenerator S e).numericalEffectivity = j then (1 : ℝ) else 0) -
        (if ((f S).filter (e < ·)).card = j then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    exact habs_le1.trans hge1

private theorem goldenRatio_inv_add_sq :
    Real.goldenRatio⁻¹ + (Real.goldenRatio⁻¹) ^ 2 = 1 := by
  have hφ_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  apply mul_right_cancel₀ (pow_ne_zero 2 hφ_ne)
  calc
    (Real.goldenRatio⁻¹ + (Real.goldenRatio⁻¹) ^ 2) * Real.goldenRatio ^ 2
        = Real.goldenRatio⁻¹ * Real.goldenRatio * Real.goldenRatio +
            (Real.goldenRatio⁻¹ * Real.goldenRatio) ^ 2 := by ring
    _ = Real.goldenRatio + 1 := by
      rw [inv_mul_cancel₀ hφ_ne]
      ring
    _ = Real.goldenRatio ^ 2 := Real.goldenRatio_sq.symm
    _ = 1 * Real.goldenRatio ^ 2 := (one_mul _).symm

private theorem tendsto_of_add_goldenRatio_inv_mul {u : ℕ → ℝ} {B L : ℝ}
    (hbdd : ∀ g, |u g| ≤ B)
    (hlim : Filter.Tendsto (fun g : ℕ ↦ u (g + 1) + Real.goldenRatio⁻¹ * u g)
      Filter.atTop (nhds L)) :
    Filter.Tendsto u Filter.atTop (nhds (L * Real.goldenRatio⁻¹)) := by
  set r := Real.goldenRatio⁻¹
  have hr_pos : 0 < r := inv_pos.mpr Real.goldenRatio_pos
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hr_sq : r + r ^ 2 = 1 := goldenRatio_inv_add_sq
  let v : ℕ → ℝ := fun g ↦ u g - L * r
  let w : ℕ → ℝ := fun g ↦ v (g + 1) + r * v g
  have hw_eq : ∀ g, w g = (u (g + 1) + r * u g) - L := fun g ↦ by
    dsimp only [w, v]
    calc
      (u (g + 1) - L * r) + r * (u g - L * r)
          = (u (g + 1) + r * u g) - L * (r + r ^ 2) := by ring
      _ = (u (g + 1) + r * u g) - L := by rw [hr_sq, mul_one]
  have hw_lim : Filter.Tendsto w Filter.atTop (nhds 0) := by
    have hsub := hlim.sub_const L
    rw [sub_self] at hsub
    exact hsub.congr fun g ↦ (hw_eq g).symm
  set M_v : ℝ := max (|B| + |L * r|) 1
  have hMv_pos : 0 < M_v := lt_max_of_lt_right zero_lt_one
  have hv_bdd : ∀ g, |v g| ≤ M_v := fun g ↦ by
    dsimp only [v]
    have h1 : |u g - L * r| ≤ |u g| + |L * r| := abs_sub _ _
    have h2 : |u g| ≤ |B| := (hbdd g).trans (le_abs_self B)
    exact (by linarith : |u g - L * r| ≤ |B| + |L * r|).trans (le_max_left _ _)
  have hgeom_le : ∀ k : ℕ, (1 - r) * (∑ i ∈ Finset.range k, r ^ i) ≤ 1 := by
    intro k
    have hid : (1 - r) * (∑ i ∈ Finset.range k, r ^ i) = 1 - r ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    rw [hid]
    have hrk : 0 ≤ r ^ k := pow_nonneg hr_pos.le k
    linarith
  have hv_iter : ∀ {N₀ : ℕ} {δ : ℝ}, 0 ≤ δ → (∀ n ≥ N₀, |w n| ≤ δ) →
      ∀ k : ℕ, |v (N₀ + k)| ≤ r ^ k * M_v + δ * (∑ i ∈ Finset.range k, r ^ i) := by
    intro N₀ δ hδ0 hw_le k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      exact hv_bdd N₀
    | succ k ih =>
      have hv_step : v (N₀ + k + 1) = w (N₀ + k) - r * v (N₀ + k) := by
        dsimp only [w]
        ring
      have htri : |v (N₀ + k + 1)| ≤ |w (N₀ + k)| + r * |v (N₀ + k)| := by
        rw [hv_step]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos hr_pos]
      have hw_k : |w (N₀ + k)| ≤ δ := hw_le (N₀ + k) (Nat.le_add_right N₀ k)
      have hsum_succ : 1 + r * (∑ i ∈ Finset.range k, r ^ i) =
          ∑ i ∈ Finset.range (k + 1), r ^ i := by
        rw [Finset.sum_range_succ' (r ^ ·) k, pow_zero, Finset.mul_sum]
        have hc : ∑ i ∈ Finset.range k, r * r ^ i = ∑ i ∈ Finset.range k, r ^ (i + 1) :=
          Finset.sum_congr rfl fun i _ ↦ (pow_succ' r i).symm
        rw [hc, add_comm]
      calc
        |v (N₀ + (k + 1))| = |v (N₀ + k + 1)| := by rw [Nat.add_assoc]
        _ ≤ δ + r * (r ^ k * M_v + δ * (∑ i ∈ Finset.range k, r ^ i)) :=
          htri.trans (add_le_add hw_k (mul_le_mul_of_nonneg_left ih hr_pos.le))
        _ = r ^ (k + 1) * M_v + δ * (1 + r * (∑ i ∈ Finset.range k, r ^ i)) := by
          rw [pow_succ']
          ring
        _ = r ^ (k + 1) * M_v + δ * (∑ i ∈ Finset.range (k + 1), r ^ i) := by rw [hsum_succ]
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ := (ε / 3) * (1 - r)
    have hδ : 0 < δ := mul_pos (by positivity) h1mr
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hw_lim) δ hδ
    have hrk_lim : Filter.Tendsto (fun k : ℕ ↦ r ^ k * M_v) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).mul_const M_v
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hrk_lim) (ε / 3) (by positivity)
    refine ⟨N₀ + K, fun n hn ↦ ?_⟩
    let k := n - N₀
    have hn_eq : N₀ + k = n := by omega
    have hk_ge : K ≤ k := by omega
    have hw_le : ∀ m ≥ N₀, |w m| ≤ δ := fun m hm ↦ by
      have hd := hN₀ m hm
      rw [Real.dist_eq, sub_zero] at hd
      exact hd.le
    have hiter := hv_iter hδ.le hw_le k
    rw [hn_eq] at hiter
    have hrk_lt : r ^ k * M_v < ε / 3 := by
      have hd := hK k hk_ge
      rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (pow_pos hr_pos k) hMv_pos)] at hd
      exact hd
    have hsum_le : δ * (∑ i ∈ Finset.range k, r ^ i) ≤ ε / 3 := by
      dsimp only [δ]
      calc
        (ε / 3) * (1 - r) * (∑ i ∈ Finset.range k, r ^ i)
            = (ε / 3) * ((1 - r) * (∑ i ∈ Finset.range k, r ^ i)) := by ring
        _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left (hgeom_le k) (by positivity)
        _ = ε / 3 := mul_one _
    rw [Real.dist_eq, sub_zero]
    linarith
  have hu_lim := hv_lim.add_const (L * r)
  rw [zero_add] at hu_lim
  exact hu_lim.congr fun g ↦ by
    dsimp only [v]
    ring

private theorem effectivityCount_div_goldenRatio_pow_bdd :
    ∃ B : ℝ, ∀ j g : ℕ, |(numericalEffectivityCount g j : ℝ) / Real.goldenRatio ^ g| ≤ B := by
  obtain ⟨G₀, hG₀⟩ :=
    (Metric.tendsto_atTop.mp tendsto_genusCount_div_goldenRatio_pow) 1 zero_lt_one
  let prefMax : ℝ := ∑ g ∈ Finset.range G₀,
    (numericalSemigroupGenusCount g : ℝ) / Real.goldenRatio ^ g
  refine ⟨prefMax + (|zhaiLimitConstant| + 1), fun j g ↦ ?_⟩
  have hle_N : numericalEffectivityCount g j ≤ numericalSemigroupGenusCount g := by
    rw [numericalEffectivityCount_def, numericalSemigroupGenusCount_def]
    exact Set.ncard_le_ncard (Set.sep_subset _ _) (finite_numericalSemigroupsOfGenus g)
  have hnn : 0 ≤ (numericalEffectivityCount g j : ℝ) / Real.goldenRatio ^ g :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg Real.goldenRatio_pos.le g)
  rw [abs_of_nonneg hnn]
  have hdiv_le : (numericalEffectivityCount g j : ℝ) / Real.goldenRatio ^ g ≤
      (numericalSemigroupGenusCount g : ℝ) / Real.goldenRatio ^ g :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_N) (pow_nonneg Real.goldenRatio_pos.le g)
  refine hdiv_le.trans ?_
  have hpref_nn : 0 ≤ prefMax := Finset.sum_nonneg fun k _ ↦
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg Real.goldenRatio_pos.le k)
  by_cases hg : G₀ ≤ g
  · have hd := hG₀ g hg
    rw [Real.dist_eq] at hd
    have hlt := (abs_sub_lt_iff.mp hd).1
    have habs : zhaiLimitConstant ≤ |zhaiLimitConstant| := le_abs_self _
    linarith
  · have hmem : g ∈ Finset.range G₀ := Finset.mem_range.mpr (by omega)
    have hle_sum : (numericalSemigroupGenusCount g : ℝ) / Real.goldenRatio ^ g ≤ prefMax :=
      Finset.single_le_sum (fun k _ ↦
        div_nonneg (Nat.cast_nonneg _) (pow_nonneg Real.goldenRatio_pos.le k)) hmem
    have habs_nn : 0 ≤ |zhaiLimitConstant| := abs_nonneg _
    linarith

private theorem tendsto_effectivity_step_error (j : ℕ) :
    Filter.Tendsto
      (fun g : ℕ ↦
        ((numericalEffectivityCount (g + 1) j : ℝ) -
          ∑ h ∈ Finset.Icc (j + 1) (g + 1), (numericalEffectivityCount g h : ℝ)) /
          Real.goldenRatio ^ g)
      Filter.atTop (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun g ↦ ?_)
    tendsto_sum_effectivityStepExcess_div_goldenRatio_pow
  rw [sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos Real.goldenRatio_pos g)]
  exact div_le_div_of_nonneg_right (abs_effectivityCount_succ_sub_sum_le g j)
    (pow_nonneg Real.goldenRatio_pos.le g)

/-- **Pointwise effectivity limit**: for every `j : ℕ`, `t(g, j) / φ^g` converges to
`zhaiLimitConstant * φ^{-(j + 2)}` as `g → ∞`. -/
theorem tendsto_effectivityCount_div_goldenRatio_pow (j : ℕ) :
    Filter.Tendsto
      (fun g : ℕ ↦ (numericalEffectivityCount g j : ℝ) / Real.goldenRatio ^ g)
      Filter.atTop
      (nhds (zhaiLimitConstant * Real.goldenRatio ^ (-((j : ℤ) + 2)))) := by
  obtain ⟨B, hB⟩ := effectivityCount_div_goldenRatio_pow_bdd
  induction j with
  | zero =>
    have hrec_lim : Filter.Tendsto
        (fun g : ℕ ↦
          (numericalEffectivityCount (g + 1) 0 : ℝ) / Real.goldenRatio ^ (g + 1) +
            Real.goldenRatio⁻¹ * ((numericalEffectivityCount g 0 : ℝ) / Real.goldenRatio ^ g))
        Filter.atTop (nhds (zhaiLimitConstant * Real.goldenRatio⁻¹)) := by
      have hcomb := (tendsto_genusCount_div_goldenRatio_pow.add
        (tendsto_effectivity_step_error 0)).mul_const Real.goldenRatio⁻¹
      rw [add_zero] at hcomb
      refine hcomb.congr fun g ↦ ?_
      have hsum0 : (numericalEffectivityCount g 0 : ℝ) +
          ∑ h ∈ Finset.Icc 1 (g + 1), (numericalEffectivityCount g h : ℝ) =
          (numericalSemigroupGenusCount g : ℝ) := by
        rw [← Nat.cast_sum, ← Nat.cast_add, ← sum_numericalEffectivityCount g]
        congr 1
        have hrange : Finset.range (g + 2) = insert 0 (Finset.Icc 1 (g + 1)) := by
          ext h
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hrange, Finset.sum_insert (by simp)]
      have hφ_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
      have hφg_ne : Real.goldenRatio ^ g ≠ 0 := pow_ne_zero g hφ_ne
      rw [pow_succ, ← hsum0]
      field_simp
      ring
    have hres := tendsto_of_add_goldenRatio_inv_mul (hB 0) hrec_lim
    have hexp : (zhaiLimitConstant * Real.goldenRatio⁻¹) * Real.goldenRatio⁻¹ =
        zhaiLimitConstant * Real.goldenRatio ^ (-((0 : ℤ) + 2)) := by
      have hz2 : Real.goldenRatio ^ (-((0 : ℤ) + 2)) =
          Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ := by
        have h02 : -((0 : ℤ) + 2) = -((2 : ℕ) : ℤ) := by norm_num
        rw [h02, zpow_neg, zpow_natCast, ← inv_pow, sq]
      rw [hz2, mul_assoc]
    rwa [hexp] at hres
  | succ j ih =>
    have ih_shift : Filter.Tendsto
        (fun g : ℕ ↦ (numericalEffectivityCount (g + 1) j : ℝ) / Real.goldenRatio ^ (g + 1))
        Filter.atTop (nhds (zhaiLimitConstant * Real.goldenRatio ^ (-((j : ℤ) + 2)))) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr ih
    have hrec_lim : Filter.Tendsto
        (fun g : ℕ ↦
          (numericalEffectivityCount (g + 1) (j + 1) : ℝ) / Real.goldenRatio ^ (g + 1) +
            Real.goldenRatio⁻¹ *
              ((numericalEffectivityCount g (j + 1) : ℝ) / Real.goldenRatio ^ g))
        Filter.atTop (nhds (zhaiLimitConstant * Real.goldenRatio ^ (-((j : ℤ) + 2)))) := by
      have herr_diff := ((tendsto_effectivity_step_error (j + 1)).sub
        (tendsto_effectivity_step_error j)).mul_const Real.goldenRatio⁻¹
      rw [sub_zero, zero_mul] at herr_diff
      have hcomb := ih_shift.add herr_diff
      rw [add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop j] with g hgj
      have hsplit_icc : ∑ h ∈ Finset.Icc (j + 1) (g + 1), (numericalEffectivityCount g h : ℝ) =
          (numericalEffectivityCount g (j + 1) : ℝ) +
            ∑ h ∈ Finset.Icc (j + 2) (g + 1), (numericalEffectivityCount g h : ℝ) := by
        have hicc_eq :
            Finset.Icc (j + 1) (g + 1) = insert (j + 1) (Finset.Icc (j + 2) (g + 1)) := by
          ext h
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : j + 1 ∉ Finset.Icc (j + 2) (g + 1) := by
          rw [Finset.mem_Icc]
          omega
        rw [hicc_eq, Finset.sum_insert hnot]
      have hφ_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
      have hφg_ne : Real.goldenRatio ^ g ≠ 0 := pow_ne_zero g hφ_ne
      rw [pow_succ, hsplit_icc]
      field_simp
      ring
    have hres := tendsto_of_add_goldenRatio_inv_mul (hB (j + 1)) hrec_lim
    have hexp : (zhaiLimitConstant * Real.goldenRatio ^ (-((j : ℤ) + 2))) * Real.goldenRatio⁻¹ =
        zhaiLimitConstant * Real.goldenRatio ^ (-(((j + 1 : ℕ) : ℤ) + 2)) := by
      have hz : Real.goldenRatio ^ (-(((j + 1 : ℕ) : ℤ) + 2)) =
          Real.goldenRatio ^ (-((j : ℤ) + 2)) * Real.goldenRatio⁻¹ := by
        have heq : -(((j + 1 : ℕ) : ℤ) + 2) = (-((j : ℤ) + 2)) + (-1 : ℤ) := by
          push_cast
          ring
        rw [heq, zpow_add₀ Real.goldenRatio_ne_zero, zpow_neg_one]
      rw [hz, mul_assoc]
    rwa [hexp] at hres

private theorem tendsto_sum_finset_dist {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {l : α → ℝ}
    (h : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (l a))) :
    Filter.Tendsto (fun g ↦ ∑ a ∈ s, f a g) Filter.atTop (nhds (∑ a ∈ s, l a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- **O'Dorney's normalized `ℓ¹` effectivity distribution theorem**:
`φ^{-g} ∑_{h=0}^∞ |t(g, h) - zhaiLimitConstant * φ^{g - (h + 2)}| → 0` as `g → ∞`. -/
theorem odorney_effectivity_l1_tendsto :
    Filter.Tendsto
      (fun g : ℕ ↦
        (Real.goldenRatio ^ g)⁻¹ *
          ∑' h : ℕ,
            |(numericalEffectivityCount g h : ℝ) -
              zhaiLimitConstant * Real.goldenRatio ^ ((g : ℤ) - ((h : ℤ) + 2))|)
      Filter.atTop (nhds 0) := by
  set C := zhaiLimitConstant
  have hC_pos : 0 < C := zhaiLimitConstant_pos
  set r := Real.goldenRatio⁻¹
  have hr_pos : 0 < r := inv_pos.mpr Real.goldenRatio_pos
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have h1mr_eq : 1 - r = r ^ 2 := by
    have h := goldenRatio_inv_add_sq
    dsimp only [r]
    linarith
  let a : ℕ → ℕ → ℝ := fun g h ↦
    |(numericalEffectivityCount g h : ℝ) / Real.goldenRatio ^ g -
      C * Real.goldenRatio ^ (-((h : ℤ) + 2))|
  have hzpow_neg : ∀ h : ℕ, Real.goldenRatio ^ (-((h : ℤ) + 2)) = r ^ 2 * r ^ h := fun h ↦ by
    have hexp : -((h : ℤ) + 2) = -((h + 2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, pow_add, mul_comm]
  have ha_sum : ∀ g : ℕ, Summable (a g) := fun g ↦ by
    have hf₁ :
        Summable (fun h : ℕ ↦ (numericalEffectivityCount g h : ℝ) / Real.goldenRatio ^ g) := by
      refine summable_of_ne_finset_zero (s := Finset.range (g + 2)) fun h hh ↦ ?_
      rw [Finset.mem_range, not_lt] at hh
      rw [numericalEffectivityCount_eq_zero_of_gt (by omega : g + 1 < h), Nat.cast_zero, zero_div]
    have hf₂ : Summable (fun h : ℕ ↦ C * Real.goldenRatio ^ (-((h : ℤ) + 2))) := by
      have heq : (fun h : ℕ ↦ C * Real.goldenRatio ^ (-((h : ℤ) + 2))) =
          fun h : ℕ ↦ (C * r ^ 2) * r ^ h := by
        ext h
        rw [hzpow_neg h, mul_assoc]
      rw [heq]
      exact (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
    exact (hf₁.sub hf₂).abs
  have hgoal_eq : ∀ g : ℕ,
      (Real.goldenRatio ^ g)⁻¹ *
        ∑' h : ℕ,
          |(numericalEffectivityCount g h : ℝ) -
            C * Real.goldenRatio ^ ((g : ℤ) - ((h : ℤ) + 2))| =
      ∑' h : ℕ, a g h := fun g ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun h ↦ ?_
    have hφ_pos : 0 < Real.goldenRatio ^ g := pow_pos Real.goldenRatio_pos g
    have hzpow : Real.goldenRatio ^ ((g : ℤ) - ((h : ℤ) + 2)) =
        Real.goldenRatio ^ g * Real.goldenRatio ^ (-((h : ℤ) + 2)) := by
      rw [sub_eq_add_neg, zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast]
    dsimp only [a]
    rw [hzpow, ← abs_of_pos (inv_pos.mpr hφ_pos), ← abs_mul]
    congr 1
    field_simp
  have htail_bound : ∀ {H g : ℕ}, 1 ≤ H →
      (∑' k : ℕ, a g (k + H)) ≤
        ((numericalSemigroupGenusCount (g + 1) : ℝ) / Real.goldenRatio ^ (g + 1)) *
          (Real.goldenRatio / (H : ℝ)) + C * r ^ H := by
    intro H g hH1
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
    let f₁ : ℕ → ℝ := fun k ↦ (numericalEffectivityCount g (k + H) : ℝ) / Real.goldenRatio ^ g
    let f₂ : ℕ → ℝ := fun k ↦ (C * r ^ 2 * r ^ H) * r ^ k
    have hf₁_sum : Summable f₁ := by
      refine summable_of_ne_finset_zero (s := Finset.range (g + 2)) fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      dsimp only [f₁]
      rw [numericalEffectivityCount_eq_zero_of_gt (by omega : g + 1 < k + H), Nat.cast_zero,
        zero_div]
    have hf₂_sum : Summable f₂ :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
    have ha_shift : Summable (fun k ↦ a g (k + H)) := (summable_nat_add_iff H).mpr (ha_sum g)
    have hpt : ∀ k : ℕ, a g (k + H) ≤ f₁ k + f₂ k := fun k ↦ by
      dsimp only [a, f₁, f₂]
      have hx_nn : 0 ≤ (numericalEffectivityCount g (k + H) : ℝ) / Real.goldenRatio ^ g :=
        div_nonneg (Nat.cast_nonneg _) (pow_nonneg Real.goldenRatio_pos.le g)
      have hy_eq : C * Real.goldenRatio ^ (-(((k + H : ℕ) : ℤ) + 2)) =
          (C * r ^ 2 * r ^ H) * r ^ k := by
        rw [hzpow_neg (k + H), pow_add]
        ring
      rw [hy_eq]
      have hy_nn : 0 ≤ (C * r ^ 2 * r ^ H) * r ^ k := by positivity
      calc
        |(numericalEffectivityCount g (k + H) : ℝ) / Real.goldenRatio ^ g -
            (C * r ^ 2 * r ^ H) * r ^ k|
            ≤ |(numericalEffectivityCount g (k + H) : ℝ) / Real.goldenRatio ^ g| +
              |(C * r ^ 2 * r ^ H) * r ^ k| := abs_sub _ _
        _ = (numericalEffectivityCount g (k + H) : ℝ) / Real.goldenRatio ^ g +
              (C * r ^ 2 * r ^ H) * r ^ k := by rw [abs_of_nonneg hx_nn, abs_of_nonneg hy_nn]
    have htsum_le : (∑' k, a g (k + H)) ≤ (∑' k, f₁ k) + (∑' k, f₂ k) := by
      have hdiff : 0 ≤ ∑' k, ((f₁ k + f₂ k) - a g (k + H)) :=
        tsum_nonneg fun k ↦ sub_nonneg.mpr (hpt k)
      rw [(hf₁_sum.add hf₂_sum).tsum_sub ha_shift, hf₁_sum.tsum_add hf₂_sum] at hdiff
      linarith
    have hf₁_le : (∑' k, f₁ k) ≤
        ((numericalSemigroupGenusCount (g + 1) : ℝ) / Real.goldenRatio ^ (g + 1)) *
          (Real.goldenRatio / (H : ℝ)) := by
      have htsum_f1 : (∑' k, f₁ k) = ∑ k ∈ Finset.range (g + 2), f₁ k := by
        refine tsum_eq_sum (s := Finset.range (g + 2)) fun k hk ↦ ?_
        rw [Finset.mem_range, not_lt] at hk
        dsimp only [f₁]
        rw [numericalEffectivityCount_eq_zero_of_gt (by omega : g + 1 < k + H), Nat.cast_zero,
          zero_div]
      have hmarkov_nat : H * (∑ k ∈ Finset.range (g + 2), numericalEffectivityCount g (k + H)) ≤
          numericalSemigroupGenusCount (g + 1) := by
        rw [← sum_mul_numericalEffectivityCount g, Finset.mul_sum]
        let S_in := (Finset.range (g + 2)).filter (fun k ↦ k + H < g + 2)
        have hzero_out : ∑ k ∈ Finset.range (g + 2), H * numericalEffectivityCount g (k + H) =
            ∑ k ∈ S_in, H * numericalEffectivityCount g (k + H) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
          have hnot' : ¬ k + H < g + 2 := fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hk, hlt⟩)
          have hgt : g + 1 < k + H := by omega
          rw [numericalEffectivityCount_eq_zero_of_gt hgt, mul_zero]
        rw [hzero_out]
        refine Finset.sum_le_sum_of_injOn (· + H)
          (fun a _ b _ h ↦ Nat.add_right_cancel h)
          (Finset.image_subset_iff.mpr fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          (fun k _ ↦ Nat.mul_le_mul_right _ (by omega : H ≤ k + H))
          (fun _ _ _ ↦ Nat.zero_le _)
      have hmarkov_real : (H : ℝ) *
          (∑ k ∈ Finset.range (g + 2), (numericalEffectivityCount g (k + H) : ℝ)) ≤
          (numericalSemigroupGenusCount (g + 1) : ℝ) := by
        exact_mod_cast hmarkov_nat
      rw [htsum_f1]
      dsimp only [f₁]
      have hsum_div : ∑ k ∈ Finset.range (g + 2),
          (numericalEffectivityCount g (k + H) : ℝ) / Real.goldenRatio ^ g =
          (∑ k ∈ Finset.range (g + 2), (numericalEffectivityCount g (k + H) : ℝ)) /
            Real.goldenRatio ^ g := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
      rw [hsum_div, pow_succ]
      have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
      have hφg_pos : 0 < Real.goldenRatio ^ g := pow_pos hφ_pos g
      have hφ_ne : Real.goldenRatio ≠ 0 := hφ_pos.ne'
      have hφg_ne : Real.goldenRatio ^ g ≠ 0 := hφg_pos.ne'
      have hH_ne : (H : ℝ) ≠ 0 := hH_pos.ne'
      rw [div_le_iff₀ hφg_pos]
      have hrhs_eq :
          ((numericalSemigroupGenusCount (g + 1) : ℝ) / (Real.goldenRatio ^ g * Real.goldenRatio)) *
            (Real.goldenRatio / (H : ℝ)) * Real.goldenRatio ^ g =
          (numericalSemigroupGenusCount (g + 1) : ℝ) / (H : ℝ) := by
        field_simp
      rw [hrhs_eq, le_div_iff₀ hH_pos]
      linarith
    have hf₂_eq : (∑' k, f₂ k) = C * r ^ H := by
      dsimp only [f₂]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1, h1mr_eq]
      have hr_ne : r ≠ 0 := hr_pos.ne'
      field_simp
    linarith
  simp_rw [hgoal_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `H ≥ 1` so both tail terms are `< ε / 3`.
  let H₁ : ℕ := Nat.ceil (((C + 1) * Real.goldenRatio) / (ε / 3)) + 1
  have h2_lim : Filter.Tendsto (fun H : ℕ ↦ C * r ^ (H + 1)) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).const_mul C
    rw [mul_zero] at h
    exact (Filter.tendsto_add_atTop_iff_nat 1).mpr h
  obtain ⟨H₂, hH₂⟩ := (Metric.tendsto_atTop.mp h2_lim) (ε / 3) (by positivity)
  let H := max H₁ H₂ + 1
  have hH1 : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have htail1_lt : ((C + 1) * Real.goldenRatio) / (H : ℝ) < ε / 3 := by
    have hceil : ((C + 1) * Real.goldenRatio) / (ε / 3) ≤ (Nat.ceil
        (((C + 1) * Real.goldenRatio) / (ε / 3)) : ℝ) := Nat.le_ceil _
    have hH_gt : (Nat.ceil (((C + 1) * Real.goldenRatio) / (ε / 3)) : ℝ) < (H : ℝ) := by
      have hnat : Nat.ceil (((C + 1) * Real.goldenRatio) / (ε / 3)) < H := by
        have hle : H₁ ≤ max H₁ H₂ := le_max_left _ _
        dsimp only [H₁, H] at hle ⊢
        omega
      exact_mod_cast hnat
    have hlt_H : ((C + 1) * Real.goldenRatio) / (ε / 3) < (H : ℝ) := hceil.trans_lt hH_gt
    rw [div_lt_iff₀ hH_pos]
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 3)).mp hlt_H
    linarith
  have htail2_lt : C * r ^ H < ε / 3 := by
    have hd := hH₂ (max H₁ H₂) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
    exact hd
  -- Finite head `∑ h ∈ Finset.range H, a g h → 0` as `g → ∞`.
  have hhead_lim : Filter.Tendsto (fun g : ℕ ↦ ∑ h ∈ Finset.range H, a g h)
      Filter.atTop (nhds 0) := by
    have hpt_lim : ∀ h ∈ Finset.range H, Filter.Tendsto (fun g ↦ a g h) Filter.atTop (nhds 0) := by
      intro h _
      have hsub := (tendsto_effectivityCount_div_goldenRatio_pow h).sub_const
        (C * Real.goldenRatio ^ (-((h : ℤ) + 2)))
      rw [sub_self] at hsub
      simpa only [abs_zero] using hsub.abs
    simpa using tendsto_sum_finset_dist (Finset.range H) hpt_lim
  have hN_succ : Filter.Tendsto
      (fun g : ℕ ↦ (numericalSemigroupGenusCount (g + 1) : ℝ) / Real.goldenRatio ^ (g + 1))
      Filter.atTop (nhds C) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr tendsto_genusCount_div_goldenRatio_pow
  obtain ⟨G₁, hG₁⟩ := (Metric.tendsto_atTop.mp hhead_lim) (ε / 3) (by positivity)
  obtain ⟨G₂, hG₂⟩ := (Metric.tendsto_atTop.mp hN_succ) 1 zero_lt_one
  refine ⟨max G₁ G₂, fun g hg ↦ ?_⟩
  have hhead_lt : ∑ h ∈ Finset.range H, a g h < ε / 3 := by
    have hd := hG₁ g ((le_max_left G₁ G₂).trans hg)
    have hnn : 0 ≤ ∑ h ∈ Finset.range H, a g h := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd
  have hN_le : (numericalSemigroupGenusCount (g + 1) : ℝ) / Real.goldenRatio ^ (g + 1) ≤ C + 1 := by
    have hd := hG₂ g ((le_max_right G₁ G₂).trans hg)
    rw [Real.dist_eq] at hd
    linarith [(abs_sub_lt_iff.mp hd).1]
  have hsplit := ((ha_sum g).sum_add_tsum_nat_add H).symm
  have htb := htail_bound hH1 (g := g)
  have hmul_le : ((numericalSemigroupGenusCount (g + 1) : ℝ) / Real.goldenRatio ^ (g + 1)) *
      (Real.goldenRatio / (H : ℝ)) ≤ ((C + 1) * Real.goldenRatio) / (H : ℝ) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hN_le (div_nonneg Real.goldenRatio_pos.le hH_pos.le)
  have htsum_nn : 0 ≤ ∑' h : ℕ, a g h := tsum_nonneg fun _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htsum_nn, hsplit]
  linarith

end EffectivityDistribution

end PaperLib.AddSubmonoid
