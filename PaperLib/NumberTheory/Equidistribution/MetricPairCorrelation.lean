module

public import PaperLib.NumberTheory.Equidistribution.SmoothPairCorrelation
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Smooth Test-Function Sufficiency and Metric Variance Criteria for Pair Correlation

This module establishes the smooth approximation, subsequence interpolation, and metric `L²`
variance criteria for Poissonian pair correlation:

- Smooth majorant and minorant sandwiching (`Real.pairCorrelationCount_le_smoothPairCorrelation`,
  `Real.smoothPairCorrelation_le_pairCorrelationCount`,
  `Real.smoothPairCorrelation_indicator_Icc_eq`) and existence of smooth even compactly supported
  majorant and minorant cutoffs (`Real.exists_smooth_even_majorant`,
  `Real.exists_smooth_even_minorant`).
- Marklof's continuous compactly supported test-function characterization
  (`Real.tendsto_smoothPairCorrelation_of_hasPoissonianPairCorrelation`,
  `Real.hasPoissonianPairCorrelation_iff_tendsto_smooth_all`), subsequence interpolation along
  monotone unbounded window sequences satisfying `u (j + 1) / u j → 1`
  (`Real.hasPoissonianPairCorrelation_tfae`,
  `Real.hasPoissonianPairCorrelation_of_cutoff_family_subseq`,
  `Real.hasPoissonianPairCorrelation_of_tendsto_rat_subseq`,
  `Real.hasPoissonianPairCorrelation_of_tendsto_smooth_subseq`,
  `Real.hasPoissonianPairCorrelation_of_tendsto_smooth`).
- Localized and global metric `L²`-variance criteria on compact positive intervals `[a₀, b₀] ⊂
  (0, ∞)` under power-logarithmic bounds `C * N ^ (-δ) * (log (2 * N)) ^ p`
  (`Real.ae_hasPoissonianPairCorrelation_Icc_of_mean_square_rpow`,
  `Real.isMetricPoissonian_of_mean_square_rpow`).

## Main declarations

- `Real.pairCorrelationCount_le_smoothPairCorrelation`,
  `Real.smoothPairCorrelation_le_pairCorrelationCount`,
  `Real.smoothPairCorrelation_indicator_Icc_eq`, `Real.exists_smooth_even_majorant`,
  `Real.exists_smooth_even_minorant`: smooth sandwich bounds, indicator equality, and even cutoff
  existence.
- `Real.tendsto_smoothPairCorrelation_of_hasPoissonianPairCorrelation`,
  `Real.hasPoissonianPairCorrelation_iff_tendsto_smooth_all`,
  `Real.hasPoissonianPairCorrelation_tfae`,
  `Real.hasPoissonianPairCorrelation_of_cutoff_family_subseq`,
  `Real.hasPoissonianPairCorrelation_of_tendsto_rat_subseq`,
  `Real.hasPoissonianPairCorrelation_of_tendsto_smooth_subseq`,
  `Real.hasPoissonianPairCorrelation_of_tendsto_smooth`: Marklof's test-function equivalence and
  subsequence interpolation for Poissonian pair correlation.
- `Real.ae_hasPoissonianPairCorrelation_Icc_of_mean_square_rpow`,
  `Real.isMetricPoissonian_of_mean_square_rpow`: localized and global metric `L²`-variance criteria.

## References

* Bo Tan, Zhen Zhang, Qing-Long Zhou, *Metric Poissonian Pair Correlation Property Part 1: The
  Case \(n+\log n\)*, arXiv:2610.22836 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ContDiff

namespace Real

private lemma hasSum_telescope_inv_nat_add {M : ℕ} (hM : 1 ≤ M) :
    HasSum (fun k : ℕ ↦ 1 / ((k + M : ℕ) : ℝ) - 1 / ((k + 1 + M : ℕ) : ℝ))
      (1 / (M : ℝ)) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ 1 / ((k + M : ℕ) : ℝ) - 1 / ((k + 1 + M : ℕ) : ℝ) := by
    intro k
    have hkM_pos : (0 : ℝ) < ((k + M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : ((k + M : ℕ) : ℝ) ≤ ((k + 1 + M : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hkM_pos hle)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have htel : ∀ L : ℕ,
      (∑ k ∈ Finset.range L, (1 / ((k + M : ℕ) : ℝ) - 1 / ((k + 1 + M : ℕ) : ℝ))) =
        1 / (M : ℝ) - 1 / ((L + M : ℕ) : ℝ) := by
    intro L
    simpa only [Nat.zero_add] using
      Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k + M : ℕ) : ℝ)) L
  simp_rw [htel]
  have hzero : Filter.Tendsto (fun L : ℕ ↦ 1 / ((L + M : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat M)
  simpa only [sub_zero] using tendsto_const_nhds.sub hzero


/-! ### Smooth majorant and minorant sandwiching -/

/-- Smooth majorant inequality: if `g` is compactly supported, nonnegative, and `≥ 1` on `[-s, s]`,
then `pairCorrelationCount a N s ≤ smoothPairCorrelation a g N` for every `N : ℕ`. -/
theorem pairCorrelationCount_le_smoothPairCorrelation (a : ℕ → ℝ) {g : ℝ → ℝ}
    (hg_supp : HasCompactSupport g) (N : ℕ) {s : ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_one : ∀ x ∈ Set.Icc (-s) s, 1 ≤ g x) :
    pairCorrelationCount a N s ≤ smoothPairCorrelation a g N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [pairCorrelationCount_def, smoothPairCorrelation_def]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have hsub : pairCorrelationPairs a N s ⊆
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2 := by
      intro p hp
      rw [mem_pairCorrelationPairs] at hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩, hp.2.2.2.2.1⟩
    calc ((pairCorrelationPairs a N s).card : ℝ)
        = ∑ _p ∈ pairCorrelationPairs a N s, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ pairCorrelationPairs a N s,
            ∑' ℓ : ℤ, g ((N : ℝ) * (a p.2 - a p.1 + (ℓ : ℝ))) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [mem_pairCorrelationPairs] at hp
          obtain ⟨m, hm⟩ := exists_int_distInt_eq (a p.2 - a p.1)
          have hmem : (N : ℝ) * (a p.2 - a p.1 + ((-m : ℤ) : ℝ)) ∈ Set.Icc (-s) s := by
            rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos hN_pos, Int.cast_neg, ← sub_eq_add_neg,
              ← hm]
            exact (le_div_iff₀' hN_pos).mp hp.2.2.2.2.2
          exact (hg_one _ hmem).trans
            ((summable_periodized_dilate hg_supp hN (a p.2 - a p.1)).le_tsum (-m)
              fun ℓ _ ↦ hg_nonneg _)
      _ ≤ ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 ≠ p.2),
            ∑' ℓ : ℤ, g ((N : ℝ) * (a p.2 - a p.1 + (ℓ : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ tsum_nonneg fun _ ↦ hg_nonneg _

/-- Smooth minorant inequality: if `0 ≤ s`, `2 * s < N`, `g ≤ 1`, and `support g ⊆ [-s, s]`,
then `smoothPairCorrelation a g N ≤ pairCorrelationCount a N s`. -/
theorem smoothPairCorrelation_le_pairCorrelationCount (a : ℕ → ℝ) {g : ℝ → ℝ}
    {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (hsN : 2 * s < (N : ℝ))
    (hg_le_one : ∀ x, g x ≤ 1) (hg_supp : Function.support g ⊆ Set.Icc (-s) s) :
    smoothPairCorrelation a g N ≤ pairCorrelationCount a N s := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  rw [smoothPairCorrelation_def, pairCorrelationCount_def]
  refine div_le_div_of_nonneg_right ?_ hN_pos.le
  let O := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2
  have hterm : ∀ p ∈ O,
      (∑' ℓ : ℤ, g ((N : ℝ) * (a p.2 - a p.1 + (ℓ : ℝ)))) ≤
        if p ∈ pairCorrelationPairs a N s then (1 : ℝ) else 0 := by
    intro p hp
    by_cases hex : ∃ ℓ₀ : ℤ, g ((N : ℝ) * (a p.2 - a p.1 + (ℓ₀ : ℝ))) ≠ 0
    · obtain ⟨ℓ₀, hℓ₀⟩ := hex
      have hmem_Icc : (N : ℝ) * (a p.2 - a p.1 + (ℓ₀ : ℝ)) ∈ Set.Icc (-s) s :=
        hg_supp (Function.mem_support.mpr hℓ₀)
      have habs_le : |a p.2 - a p.1 + (ℓ₀ : ℝ)| ≤ s / (N : ℝ) := by
        rw [le_div_iff₀' hN_pos, ← abs_of_pos hN_pos, ← abs_mul, abs_le]
        exact hmem_Icc
      have hsingle : ∀ ℓ : ℤ, ℓ ≠ ℓ₀ → g ((N : ℝ) * (a p.2 - a p.1 + (ℓ : ℝ))) = 0 := by
        intro ℓ hℓ_ne
        by_contra hne0
        have hmem2 : (N : ℝ) * (a p.2 - a p.1 + (ℓ : ℝ)) ∈ Set.Icc (-s) s :=
          hg_supp (Function.mem_support.mpr hne0)
        have habs_le2 : |a p.2 - a p.1 + (ℓ : ℝ)| ≤ s / (N : ℝ) := by
          rw [le_div_iff₀' hN_pos, ← abs_of_pos hN_pos, ← abs_mul, abs_le]
          exact hmem2
        have hdiff_int : (1 : ℝ) ≤ |(ℓ : ℝ) - (ℓ₀ : ℝ)| := by
          have : (1 : ℤ) ≤ |ℓ - ℓ₀| := Int.one_le_abs (sub_ne_zero.mpr hℓ_ne)
          exact_mod_cast this
        have htri : |(ℓ : ℝ) - (ℓ₀ : ℝ)| ≤
            |a p.2 - a p.1 + (ℓ : ℝ)| + |a p.2 - a p.1 + (ℓ₀ : ℝ)| := by
          simpa only [add_sub_add_left_eq_sub] using
            abs_sub (a p.2 - a p.1 + (ℓ : ℝ)) (a p.2 - a p.1 + (ℓ₀ : ℝ))
        have h2s : (1 : ℝ) ≤ (2 * s) / (N : ℝ) :=
          calc (1 : ℝ) ≤ |(ℓ : ℝ) - (ℓ₀ : ℝ)| := hdiff_int
            _ ≤ |a p.2 - a p.1 + (ℓ : ℝ)| + |a p.2 - a p.1 + (ℓ₀ : ℝ)| := htri
            _ ≤ s / (N : ℝ) + s / (N : ℝ) := add_le_add habs_le2 habs_le
            _ = (2 * s) / (N : ℝ) := by ring
        have := (le_div_iff₀ hN_pos).mp h2s
        linarith
      have hp_mem : p ∈ pairCorrelationPairs a N s := by
        simp only [O, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        rw [mem_pairCorrelationPairs]
        refine ⟨hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.1.2.2, hp.2, ?_⟩
        calc distInt (a p.2 - a p.1)
            ≤ |a p.2 - a p.1 - ((-ℓ₀ : ℤ) : ℝ)| := distInt_le_abs_sub_int _ (-ℓ₀)
          _ = |a p.2 - a p.1 + (ℓ₀ : ℝ)| := by push_cast; ring_nf
          _ ≤ s / (N : ℝ) := habs_le
      rw [tsum_eq_single ℓ₀ hsingle]
      simp only [hp_mem, ↓reduceIte]
      exact hg_le_one _
    · push Not at hex
      simp only [hex, tsum_zero]
      split_ifs <;> norm_num
  calc (∑ p ∈ O, ∑' ℓ : ℤ, g ((N : ℝ) * (a p.2 - a p.1 + (ℓ : ℝ))))
      ≤ ∑ p ∈ O, if p ∈ pairCorrelationPairs a N s then (1 : ℝ) else 0 :=
        Finset.sum_le_sum hterm
    _ = ((O.filter fun p ↦ p ∈ pairCorrelationPairs a N s).card : ℝ) := by
        rw [← Finset.sum_filter]
        simp
    _ = ((pairCorrelationPairs a N s).card : ℝ) := by
        congr 2
        ext p
        simp only [O, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          mem_pairCorrelationPairs]
        tauto

/-- Sharp indicator identity: for every `s ≥ 0` and `2 * s < N`,
`R_N(1_{[-s, s]}; a) = R_N(s; a)`. -/
theorem smoothPairCorrelation_indicator_Icc_eq (a : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s)
    {N : ℕ} (hsN : 2 * s < (N : ℝ)) :
    smoothPairCorrelation a ((Set.Icc (-s) s).indicator fun _ ↦ (1 : ℝ)) N =
      pairCorrelationCount a N s := by
  refine le_antisymm ?_ ?_
  · exact smoothPairCorrelation_le_pairCorrelationCount a hs hsN
      (fun x ↦ by by_cases hx : x ∈ Set.Icc (-s) s <;> simp [hx])
      Set.support_indicator_subset
  · have hsupp : HasCompactSupport ((Set.Icc (-s) s).indicator fun _ ↦ (1 : ℝ)) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc Set.support_indicator_subset
    exact pairCorrelationCount_le_smoothPairCorrelation a hsupp N
      (Set.indicator_nonneg fun _ _ ↦ zero_le_one) fun _ hx ↦ by rw [Set.indicator_of_mem hx]

private lemma exists_smooth_even_cutoff_Icc_Ioo {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    ∃ g : ℝ → ℝ,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ Function.Even g ∧
        (∀ u, 0 ≤ g u) ∧ (∀ u, g u ≤ 1) ∧
        (∀ u ∈ Set.Icc (-r) r, g u = 1) ∧
        Function.support g ⊆ Set.Ioo (-R) R ∧
        2 * r ≤ ∫ u : ℝ, g u ∧ (∫ u : ℝ, g u) ≤ 2 * R := by
  have hKU : Set.Icc (-r) r ⊆ Set.Ioo (-R) R := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨ψ, hψ_smooth, hψ_range, hψ_one, _, hψ_tsupp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hKU
  let g : ℝ → ℝ := fun u ↦ (ψ u + ψ (-u)) / 2
  have hψ_mem : ∀ u, ψ u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦ hψ_range (Set.mem_range_self u)
  have hg_smooth : ContDiff ℝ ∞ g :=
    (hψ_smooth.add (hψ_smooth.comp contDiff_neg)).div_const 2
  have hg_even : Function.Even g := fun u ↦ by dsimp [g]; rw [neg_neg, add_comm]
  have hg_nonneg : ∀ u, 0 ≤ g u := fun u ↦ by
    dsimp [g]; linarith [(hψ_mem u).1, (hψ_mem (-u)).1]
  have hg_le_one : ∀ u, g u ≤ 1 := fun u ↦ by
    dsimp [g]; linarith [(hψ_mem u).2, (hψ_mem (-u)).2]
  have hg_one : ∀ u ∈ Set.Icc (-r) r, g u = 1 := fun u hu ↦ by
    have hu_neg : -u ∈ Set.Icc (-r) r := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1 : ψ u = 1 := interior_subset (hψ_one hu)
    have h2 : ψ (-u) = 1 := interior_subset (hψ_one hu_neg)
    dsimp [g]
    linarith
  have hg_supp_Ioo : Function.support g ⊆ Set.Ioo (-R) R := by
    intro u hu
    rw [Function.mem_support] at hu
    by_contra huR
    have hψu : ψ u = 0 := by
      by_contra hne
      exact huR (hψ_tsupp (subset_tsupport ψ (Function.mem_support.mpr hne)))
    have hψnu : ψ (-u) = 0 := by
      by_contra hne
      have hmem : -u ∈ Set.Ioo (-R) R :=
        hψ_tsupp (subset_tsupport ψ (Function.mem_support.mpr hne))
      exact huR ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    exact hu (by dsimp [g]; simp [hψu, hψnu])
  have hg_cpt : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      (hg_supp_Ioo.trans Set.Ioo_subset_Icc_self)
  have hg_int : MeasureTheory.Integrable g :=
    hg_smooth.continuous.integrable_of_hasCompactSupport hg_cpt
  have hint_lo : 2 * r ≤ ∫ u : ℝ, g u := by
    have hind_int : MeasureTheory.Integrable ((Set.Icc (-r) r).indicator fun _ ↦ (1 : ℝ)) :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        (MeasureTheory.integrableOn_const (by simp))
    calc 2 * r
        = ∫ u : ℝ, (Set.Icc (-r) r).indicator (fun _ ↦ (1 : ℝ)) u := by
            rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc,
              Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one]
            ring
      _ ≤ ∫ u : ℝ, g u := by
          refine MeasureTheory.integral_mono hind_int hg_int fun u ↦ ?_
          by_cases hu : u ∈ Set.Icc (-r) r
          · rw [Set.indicator_of_mem hu, hg_one u hu]
          · rw [Set.indicator_of_notMem hu]
            exact hg_nonneg u
  have hint_hi : (∫ u : ℝ, g u) ≤ 2 * R := by
    have hind_int : MeasureTheory.Integrable ((Set.Icc (-R) R).indicator fun _ ↦ (1 : ℝ)) :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
        (MeasureTheory.integrableOn_const (by simp))
    calc (∫ u : ℝ, g u)
        ≤ ∫ u : ℝ, (Set.Icc (-R) R).indicator (fun _ ↦ (1 : ℝ)) u := by
          refine MeasureTheory.integral_mono hg_int hind_int fun u ↦ ?_
          by_cases hu : u ∈ Set.Icc (-R) R
          · rw [Set.indicator_of_mem hu]
            exact hg_le_one u
          · rw [Set.indicator_of_notMem hu]
            have hzero : g u = 0 := Function.notMem_support.mp fun hs ↦
              hu (Set.Ioo_subset_Icc_self (hg_supp_Ioo hs))
            rw [hzero]
      _ = 2 * R := by
          rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc,
            Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one]
          ring
  exact ⟨g, hg_smooth, hg_cpt, hg_even, hg_nonneg, hg_le_one, hg_one, hg_supp_Ioo, hint_lo,
    hint_hi⟩

/-- Existence of a smooth compactly supported even majorant `g⁺` of `[-r, r]` taking values in
`[0, 1]`, equal to `1` on `[-r, r]`, supported in `(-(r + ε / 2), r + ε / 2)`, and satisfying
`2 * r ≤ ∫ g⁺ ≤ 2 * r + ε`. -/
theorem exists_smooth_even_majorant {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ Function.Even g ∧
        (∀ u, 0 ≤ g u) ∧ (∀ u, g u ≤ 1) ∧
        (∀ u ∈ Set.Icc (-r) r, g u = 1) ∧
        Function.support g ⊆ Set.Ioo (-(r + ε / 2)) (r + ε / 2) ∧
        2 * r ≤ ∫ u : ℝ, g u ∧ (∫ u : ℝ, g u) ≤ 2 * r + ε := by
  obtain ⟨g, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_smooth_even_cutoff_Icc_Ioo hr (by linarith : r < r + ε / 2)
  exact ⟨g, h1, h2, h3, h4, h5, h6, h7, h8, h9.trans_eq (by ring)⟩

/-- Existence of a smooth compactly supported even minorant `g⁻` for `0 < r` and `0 < ε`,
supported inside `(-r, r)`, taking values in `[0, 1]`, equal to `1` on `[-(r - ε), r - ε]`, and
satisfying `2 * r - ε ≤ ∫ g⁻ ≤ 2 * r`. -/
theorem exists_smooth_even_minorant {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ Function.Even g ∧
        (∀ u, 0 ≤ g u) ∧ (∀ u, g u ≤ 1) ∧
        (∀ u ∈ Set.Icc (-(r - ε)) (r - ε), g u = 1) ∧
        Function.support g ⊆ Set.Ioo (-r) r ∧
        2 * r - ε ≤ ∫ u : ℝ, g u ∧ (∫ u : ℝ, g u) ≤ 2 * r := by
  let ε' : ℝ := min (r / 2) (ε / 2)
  have hε'_pos : 0 < ε' := lt_min (by linarith) (by linarith)
  have hr_sub_nn : 0 ≤ r - ε' := by dsimp [ε']; linarith [min_le_left (r / 2) (ε / 2)]
  obtain ⟨g, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_smooth_even_cutoff_Icc_Ioo hr_sub_nn (by linarith : r - ε' < r)
  have hε'_le : ε' ≤ ε / 2 := min_le_right (r / 2) (ε / 2)
  refine ⟨g, h1, h2, h3, h4, h5, fun u hu ↦ h6 u ?_, h7, ?_, h9⟩
  · exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · linarith

/-! ### Subsequence interpolation and smooth test-function sufficiency -/

/-- Subsequence interpolation at positive rational scales: if `u : ℕ → ℕ` is monotone, tends to
`∞`, and satisfies `u (j + 1) / u j → 1`, then convergence `R_{u j}(q; a) → 2 q` for every
`q ∈ ℚ_{> 0}` implies `HasPoissonianPairCorrelation a`. -/
theorem hasPoissonianPairCorrelation_of_tendsto_rat_subseq {a : ℕ → ℝ} {u : ℕ → ℕ}
    (hu_mono : Monotone u) (hu_top : Filter.Tendsto u Filter.atTop Filter.atTop)
    (hu_ratio : Filter.Tendsto (fun j : ℕ ↦ (u (j + 1) : ℝ) / (u j : ℝ))
      Filter.atTop (nhds 1))
    (hrat : ∀ q : ℚ, 0 < q →
      Filter.Tendsto (fun j : ℕ ↦ pairCorrelationCount a (u j) (q : ℝ))
        Filter.atTop (nhds (2 * (q : ℝ)))) :
    HasPoissonianPairCorrelation a := by
  classical
  have hbracket : ∀ J N : ℕ, u J ≤ N → ∃ j : ℕ, J ≤ j ∧ u j ≤ N ∧ N < u (j + 1) := by
    intro J N hJN
    have hex : ∃ m : ℕ, N < u m := by
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hu_top.eventually_gt_atTop N)
      exact ⟨K, hK K le_rfl⟩
    let m : ℕ := Nat.find hex
    have hm_spec : N < u m := Nat.find_spec hex
    have hJm : J < m := by
      by_contra! hmJ
      have := hu_mono hmJ
      omega
    refine ⟨m - 1, by omega, ?_, ?_⟩
    · have hmin := Nat.find_min hex (show m - 1 < m by omega)
      omega
    · rwa [Nat.sub_add_cancel (by omega)]
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp (hu_top.eventually_ge_atTop 1)
  have hu_inv : Filter.Tendsto (fun j : ℕ ↦ (u j : ℝ) / (u (j + 1) : ℝ))
      Filter.atTop (nhds 1) := by
    simpa only [inv_div, inv_one] using hu_ratio.inv₀ one_ne_zero
  rw [hasPoissonianPairCorrelation_iff_rat_pos]
  intro q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge b 0 with hb0 | hb0
    · exact Filter.Eventually.of_forall fun N ↦
        hb0.trans_le (pairCorrelationCount_nonneg a N (q : ℝ))
    · obtain ⟨q₁, hbq₁, hq₁q⟩ := exists_rat_btwn (show b / 2 < (q : ℝ) by linarith)
      have hq₁_pos : 0 < q₁ := Rat.cast_pos.mp (lt_of_le_of_lt (by positivity) hbq₁)
      have hq₁_posR : (0 : ℝ) < (q₁ : ℝ) := Rat.cast_pos.mpr hq₁_pos
      have hratio_gt : (1 : ℝ) < (q : ℝ) / (q₁ : ℝ) := (one_lt_div hq₁_posR).mpr hq₁q
      have hev_rat := (tendsto_order.mp hu_ratio).2 ((q : ℝ) / (q₁ : ℝ)) hratio_gt
      have hprod_lim : Filter.Tendsto
          (fun j : ℕ ↦ ((u j : ℝ) / (u (j + 1) : ℝ)) * pairCorrelationCount a (u j) (q₁ : ℝ))
          Filter.atTop (nhds (1 * (2 * (q₁ : ℝ)))) :=
        hu_inv.mul (hrat q₁ hq₁_pos)
      have hev_prod := (tendsto_order.mp hprod_lim).1 b (by linarith)
      obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp (hev_rat.and hev_prod)
      let J := max J₀ J₁
      refine Filter.eventually_atTop.mpr ⟨u J, fun N hN ↦ ?_⟩
      obtain ⟨j, hjJ, hujN, hNuj1⟩ := hbracket J N hN
      have hjJ₀ : J₀ ≤ j := (le_max_left J₀ J₁).trans hjJ
      have hjJ₁ : J₁ ≤ j := (le_max_right J₀ J₁).trans hjJ
      have huj1 : 1 ≤ u j := hJ₀ j hjJ₀
      have huj_pos : (0 : ℝ) < (u j : ℝ) := Nat.cast_pos.mpr huj1
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (huj1.trans hujN)
      obtain ⟨hr_lt, hb_lt⟩ := hJ₁ j hjJ₁
      have hN_le_uj1 : (N : ℝ) ≤ (u (j + 1) : ℝ) := by exact_mod_cast hNuj1.le
      have hthresh : (q₁ : ℝ) / (u j : ℝ) ≤ (q : ℝ) / (N : ℝ) := by
        rw [div_le_div_iff₀ huj_pos hN_pos]
        have h1 : (u (j + 1) : ℝ) * (q₁ : ℝ) < (q : ℝ) * (u j : ℝ) := by
          have := (div_lt_div_iff₀ huj_pos hq₁_posR).mp hr_lt
          linarith
        nlinarith
      have hmul_le := mul_pairCorrelationCount_mono a huj1 hujN hthresh
      have hdiv_le : ((u j : ℝ) / (u (j + 1) : ℝ)) * pairCorrelationCount a (u j) (q₁ : ℝ) ≤
          pairCorrelationCount a N (q : ℝ) :=
        calc ((u j : ℝ) / (u (j + 1) : ℝ)) * pairCorrelationCount a (u j) (q₁ : ℝ)
            ≤ ((u j : ℝ) / (N : ℝ)) * pairCorrelationCount a (u j) (q₁ : ℝ) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left huj_pos.le hN_pos hN_le_uj1)
                (pairCorrelationCount_nonneg _ _ _)
          _ = ((u j : ℝ) * pairCorrelationCount a (u j) (q₁ : ℝ)) / (N : ℝ) := by ring
          _ ≤ ((N : ℝ) * pairCorrelationCount a N (q : ℝ)) / (N : ℝ) :=
              div_le_div_of_nonneg_right hmul_le hN_pos.le
          _ = pairCorrelationCount a N (q : ℝ) := mul_div_cancel_left₀ _ hN_pos.ne'
      exact hb_lt.trans_le hdiv_le
  · obtain ⟨q₂, hqq₂, hq₂b⟩ := exists_rat_btwn (show (q : ℝ) < b / 2 by linarith)
    have hq₂_pos : 0 < q₂ := hq.trans ((Rat.cast_lt (K := ℝ)).mp hqq₂)
    have hratio_gt : (1 : ℝ) < (q₂ : ℝ) / (q : ℝ) := (one_lt_div hq_pos).mpr hqq₂
    have hev_rat := (tendsto_order.mp hu_ratio).2 ((q₂ : ℝ) / (q : ℝ)) hratio_gt
    have hprod_lim : Filter.Tendsto
        (fun j : ℕ ↦ ((u (j + 1) : ℝ) / (u j : ℝ)) *
          pairCorrelationCount a (u (j + 1)) (q₂ : ℝ))
        Filter.atTop (nhds (1 * (2 * (q₂ : ℝ)))) :=
      hu_ratio.mul ((hrat q₂ hq₂_pos).comp (Filter.tendsto_add_atTop_nat 1))
    have hev_prod := (tendsto_order.mp hprod_lim).2 b (by linarith)
    obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp (hev_rat.and hev_prod)
    let J := max J₀ J₁
    refine Filter.eventually_atTop.mpr ⟨u J, fun N hN ↦ ?_⟩
    obtain ⟨j, hjJ, hujN, hNuj1⟩ := hbracket J N hN
    have hjJ₀ : J₀ ≤ j := (le_max_left J₀ J₁).trans hjJ
    have hjJ₁ : J₁ ≤ j := (le_max_right J₀ J₁).trans hjJ
    have huj1 : 1 ≤ u j := hJ₀ j hjJ₀
    have huj_pos : (0 : ℝ) < (u j : ℝ) := Nat.cast_pos.mpr huj1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (huj1.trans hujN)
    have huj1_pos : (0 : ℝ) < (u (j + 1) : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hr_lt, hb_gt⟩ := hJ₁ j hjJ₁
    have huj_le_N : (u j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hujN
    have hthresh : (q : ℝ) / (N : ℝ) ≤ (q₂ : ℝ) / (u (j + 1) : ℝ) := by
      rw [div_le_div_iff₀ hN_pos huj1_pos]
      have h1 : (u (j + 1) : ℝ) * (q : ℝ) < (q₂ : ℝ) * (u j : ℝ) := by
        have := (div_lt_div_iff₀ huj_pos hq_pos).mp hr_lt
        linarith
      nlinarith [Rat.cast_pos (K := ℝ) |>.mpr hq₂_pos]
    have hmul_le := mul_pairCorrelationCount_mono a (huj1.trans hujN) hNuj1.le hthresh
    have hdiv_le : pairCorrelationCount a N (q : ℝ) ≤
        ((u (j + 1) : ℝ) / (u j : ℝ)) * pairCorrelationCount a (u (j + 1)) (q₂ : ℝ) :=
      calc pairCorrelationCount a N (q : ℝ)
          = ((N : ℝ) * pairCorrelationCount a N (q : ℝ)) / (N : ℝ) :=
            (mul_div_cancel_left₀ _ hN_pos.ne').symm
        _ ≤ ((u (j + 1) : ℝ) * pairCorrelationCount a (u (j + 1)) (q₂ : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hmul_le hN_pos.le
        _ = ((u (j + 1) : ℝ) / (N : ℝ)) * pairCorrelationCount a (u (j + 1)) (q₂ : ℝ) := by ring
        _ ≤ ((u (j + 1) : ℝ) / (u j : ℝ)) * pairCorrelationCount a (u (j + 1)) (q₂ : ℝ) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left huj1_pos.le huj_pos huj_le_N)
              (pairCorrelationCount_nonneg _ _ _)
    exact hdiv_le.trans_lt hb_gt

private abbrev CutoffIdx : Type := {q : ℚ // 0 < q} × {k : ℕ // 1 ≤ k}

private noncomputable def smoothCutoffMajorant (idx : CutoffIdx) : ℝ → ℝ :=
  Classical.choose (exists_smooth_even_majorant
    (r := (idx.1.val : ℝ)) (ε := 1 / (idx.2.val : ℝ))
    (Rat.cast_nonneg.mpr idx.1.property.le)
    (by have : (0 : ℝ) < (idx.2.val : ℝ) := Nat.cast_pos.mpr idx.2.property; positivity))

private lemma smoothCutoffMajorant_spec (idx : CutoffIdx) :
    ContDiff ℝ ∞ (smoothCutoffMajorant idx) ∧
      HasCompactSupport (smoothCutoffMajorant idx) ∧
      Function.Even (smoothCutoffMajorant idx) ∧
      (∀ u, 0 ≤ smoothCutoffMajorant idx u) ∧
      (∀ u ∈ Set.Icc (-(idx.1.val : ℝ)) (idx.1.val : ℝ), 1 ≤ smoothCutoffMajorant idx u) ∧
      (∫ u : ℝ, smoothCutoffMajorant idx u) ≤ 2 * (idx.1.val : ℝ) + 1 / (idx.2.val : ℝ) := by
  have h := Classical.choose_spec (exists_smooth_even_majorant
    (r := (idx.1.val : ℝ)) (ε := 1 / (idx.2.val : ℝ))
    (Rat.cast_nonneg.mpr idx.1.property.le)
    (by have : (0 : ℝ) < (idx.2.val : ℝ) := Nat.cast_pos.mpr idx.2.property; positivity))
  rcases h with ⟨h1, h2, h3, h4, -, h6, -, -, h9⟩
  exact ⟨h1, h2, h3, h4, fun u hu ↦ (h6 u hu).ge, h9⟩

private noncomputable def smoothCutoffMinorant (idx : CutoffIdx) : ℝ → ℝ :=
  Classical.choose (exists_smooth_even_minorant
    (r := (idx.1.val : ℝ)) (ε := 1 / (idx.2.val : ℝ))
    (Rat.cast_pos.mpr idx.1.property)
    (by have : (0 : ℝ) < (idx.2.val : ℝ) := Nat.cast_pos.mpr idx.2.property; positivity))

private lemma smoothCutoffMinorant_spec (idx : CutoffIdx) :
    ContDiff ℝ ∞ (smoothCutoffMinorant idx) ∧
      HasCompactSupport (smoothCutoffMinorant idx) ∧
      Function.Even (smoothCutoffMinorant idx) ∧
      (∀ u, 0 ≤ smoothCutoffMinorant idx u) ∧
      (∀ u, smoothCutoffMinorant idx u ≤ 1) ∧
      Function.support (smoothCutoffMinorant idx) ⊆ Set.Ioo (-(idx.1.val : ℝ)) (idx.1.val : ℝ) ∧
      2 * (idx.1.val : ℝ) - 1 / (idx.2.val : ℝ) ≤ ∫ u : ℝ, smoothCutoffMinorant idx u := by
  have h := Classical.choose_spec (exists_smooth_even_minorant
    (r := (idx.1.val : ℝ)) (ε := 1 / (idx.2.val : ℝ))
    (Rat.cast_pos.mpr idx.1.property)
    (by have : (0 : ℝ) < (idx.2.val : ℝ) := Nat.cast_pos.mpr idx.2.property; positivity))
  rcases h with ⟨h1, h2, h3, h4, h5, -, h7, h8, -⟩
  exact ⟨h1, h2, h3, h4, h5, h7, h8⟩

/-- Countable-family subsequence interpolation: if for every `(q, k) ∈ ℚ_{> 0} × ℕ_{≥ 1}` one fixes
a single pair of compactly supported majorant and minorant functions `gMaj q k`, `gMin q k` at scale
`q` and integral tolerance `1 / k`, then convergence `R_{u j}(gMaj q k; a) → ∫ gMaj q k` and
`R_{u j}(gMin q k; a) → ∫ gMin q k` along a monotone unbounded sequence `u` satisfying
`u (j + 1) / u j → 1` already implies `HasPoissonianPairCorrelation a`. -/
theorem hasPoissonianPairCorrelation_of_cutoff_family_subseq {a : ℕ → ℝ} {u : ℕ → ℕ}
    (hu_mono : Monotone u) (hu_top : Filter.Tendsto u Filter.atTop Filter.atTop)
    (hu_ratio : Filter.Tendsto (fun j : ℕ ↦ (u (j + 1) : ℝ) / (u j : ℝ))
      Filter.atTop (nhds 1))
    (gMaj gMin : ℚ → ℕ → ℝ → ℝ)
    (hmaj_spec : ∀ q : ℚ, 0 < q → ∀ k : ℕ, 1 ≤ k →
      HasCompactSupport (gMaj q k) ∧ (∀ x, 0 ≤ gMaj q k x) ∧
        (∀ x ∈ Set.Icc (-(q : ℝ)) (q : ℝ), 1 ≤ gMaj q k x) ∧
        (∫ x : ℝ, gMaj q k x) ≤ 2 * (q : ℝ) + 1 / (k : ℝ))
    (hmin_spec : ∀ q : ℚ, 0 < q → ∀ k : ℕ, 1 ≤ k →
      (∀ x, gMin q k x ≤ 1) ∧
        Function.support (gMin q k) ⊆ Set.Icc (-(q : ℝ)) (q : ℝ) ∧
        2 * (q : ℝ) - 1 / (k : ℝ) ≤ ∫ x : ℝ, gMin q k x)
    (hmaj : ∀ q : ℚ, 0 < q → ∀ k : ℕ, 1 ≤ k →
      Filter.Tendsto (fun j : ℕ ↦ smoothPairCorrelation a (gMaj q k) (u j))
        Filter.atTop (nhds (∫ x : ℝ, gMaj q k x)))
    (hmin : ∀ q : ℚ, 0 < q → ∀ k : ℕ, 1 ≤ k →
      Filter.Tendsto (fun j : ℕ ↦ smoothPairCorrelation a (gMin q k) (u j))
        Filter.atTop (nhds (∫ x : ℝ, gMin q k x))) :
    HasPoissonianPairCorrelation a := by
  refine hasPoissonianPairCorrelation_of_tendsto_rat_subseq hu_mono hu_top hu_ratio fun q hq ↦ ?_
  have hq_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < 2 * (q : ℝ) - b by linarith)
    obtain ⟨hg_le1, hg_supp, hg_int⟩ := hmin_spec q hq (k + 1) (by omega)
    have hb_lt_int : b < ∫ x : ℝ, gMin q (k + 1) x := by
      have hg_int' : 2 * (q : ℝ) - 1 / ((k : ℝ) + 1) ≤ ∫ x : ℝ, gMin q (k + 1) x := by
        simpa only [Nat.cast_add, Nat.cast_one] using hg_int
      linarith
    have hev_lim := (tendsto_order.mp (hmin q hq (k + 1) (by omega))).1 b hb_lt_int
    have hev_2q : ∀ᶠ j : ℕ in Filter.atTop, 2 * (q : ℝ) < (u j : ℝ) := by
      obtain ⟨M, hM⟩ := exists_nat_gt (2 * (q : ℝ))
      exact (hu_top.eventually_ge_atTop M).mono fun j hj ↦
        hM.trans_le (by exact_mod_cast hj)
    refine (hev_lim.and hev_2q).mono fun j ⟨hj_lim, hj_2q⟩ ↦ hj_lim.trans_le ?_
    exact smoothPairCorrelation_le_pairCorrelationCount a hq_pos.le hj_2q hg_le1 hg_supp
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < b - 2 * (q : ℝ) by linarith)
    obtain ⟨hg_cpt, hg_nonneg, hg_one, hg_int⟩ := hmaj_spec q hq (k + 1) (by omega)
    have hint_lt_b : (∫ x : ℝ, gMaj q (k + 1) x) < b := by
      have hg_int' : (∫ x : ℝ, gMaj q (k + 1) x) ≤ 2 * (q : ℝ) + 1 / ((k : ℝ) + 1) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hg_int
      linarith
    have hev_lim := (tendsto_order.mp (hmaj q hq (k + 1) (by omega))).2 b hint_lt_b
    exact hev_lim.mono fun j hj_lim ↦
      (pairCorrelationCount_le_smoothPairCorrelation a hg_cpt (u j) hg_nonneg
        hg_one).trans_lt hj_lim

private lemma hasPoissonianPairCorrelation_of_countable_cutoffs_subseq {a : ℕ → ℝ} {u : ℕ → ℕ}
    (hu_mono : Monotone u) (hu_top : Filter.Tendsto u Filter.atTop Filter.atTop)
    (hu_ratio : Filter.Tendsto (fun j : ℕ ↦ (u (j + 1) : ℝ) / (u j : ℝ))
      Filter.atTop (nhds 1))
    (hmaj : ∀ idx : CutoffIdx,
      Filter.Tendsto (fun j : ℕ ↦ smoothPairCorrelation a (smoothCutoffMajorant idx) (u j))
        Filter.atTop (nhds (∫ x : ℝ, smoothCutoffMajorant idx x)))
    (hmin : ∀ idx : CutoffIdx,
      Filter.Tendsto (fun j : ℕ ↦ smoothPairCorrelation a (smoothCutoffMinorant idx) (u j))
        Filter.atTop (nhds (∫ x : ℝ, smoothCutoffMinorant idx x))) :
    HasPoissonianPairCorrelation a := by
  refine hasPoissonianPairCorrelation_of_cutoff_family_subseq hu_mono hu_top hu_ratio
    (fun q k ↦ if h : 0 < q ∧ 1 ≤ k then smoothCutoffMajorant (⟨q, h.1⟩, ⟨k, h.2⟩) else 0)
    (fun q k ↦ if h : 0 < q ∧ 1 ≤ k then smoothCutoffMinorant (⟨q, h.1⟩, ⟨k, h.2⟩) else 0)
    (fun q hq k hk ↦ ?_) (fun q hq k hk ↦ ?_) (fun q hq k hk ↦ ?_) (fun q hq k hk ↦ ?_)
  · rw [dite_eq_left_of_eq_true (eq_true ⟨hq, hk⟩)]
    obtain ⟨-, h2, -, h4, h5, h6⟩ := smoothCutoffMajorant_spec (⟨q, hq⟩, ⟨k, hk⟩)
    exact ⟨h2, h4, h5, h6⟩
  · rw [dite_eq_left_of_eq_true (eq_true ⟨hq, hk⟩)]
    obtain ⟨-, -, -, -, h5, h6, h7⟩ := smoothCutoffMinorant_spec (⟨q, hq⟩, ⟨k, hk⟩)
    exact ⟨h5, h6.trans Set.Ioo_subset_Icc_self, h7⟩
  · rw [dite_eq_left_of_eq_true (eq_true ⟨hq, hk⟩)]
    exact hmaj (⟨q, hq⟩, ⟨k, hk⟩)
  · rw [dite_eq_left_of_eq_true (eq_true ⟨hq, hk⟩)]
    exact hmin (⟨q, hq⟩, ⟨k, hk⟩)

/-- Smooth test-function sufficiency with subsequence interpolation: if `u : ℕ → ℕ` is monotone,
unbounded, and satisfies `u (j + 1) / u j → 1`, and if `R_{u j}(g; a) → ∫ g` for every real-valued
even smooth compactly supported test function `g`, then `HasPoissonianPairCorrelation a`. -/
theorem hasPoissonianPairCorrelation_of_tendsto_smooth_subseq {a : ℕ → ℝ} {u : ℕ → ℕ}
    (hu_mono : Monotone u) (hu_top : Filter.Tendsto u Filter.atTop Filter.atTop)
    (hu_ratio : Filter.Tendsto (fun j : ℕ ↦ (u (j + 1) : ℝ) / (u j : ℝ))
      Filter.atTop (nhds 1))
    (hsmooth : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → Function.Even g →
      Filter.Tendsto (fun j : ℕ ↦ smoothPairCorrelation a g (u j))
        Filter.atTop (nhds (∫ x : ℝ, g x))) :
    HasPoissonianPairCorrelation a := by
  refine hasPoissonianPairCorrelation_of_countable_cutoffs_subseq hu_mono hu_top hu_ratio
    (fun idx ↦ ?_) (fun idx ↦ ?_)
  · obtain ⟨h1, h2, h3, -⟩ := smoothCutoffMajorant_spec idx
    exact hsmooth _ h1 h2 h3
  · obtain ⟨h1, h2, h3, -⟩ := smoothCutoffMinorant_spec idx
    exact hsmooth _ h1 h2 h3

/-- Marklof's smooth test-function sufficiency criterion: if `R_N(g; a) → ∫ g` as `N → ∞` for
every real-valued even smooth compactly supported test function `g`, then
`HasPoissonianPairCorrelation a`. -/
theorem hasPoissonianPairCorrelation_of_tendsto_smooth {a : ℕ → ℝ}
    (hsmooth : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → Function.Even g →
      Filter.Tendsto (fun N : ℕ ↦ smoothPairCorrelation a g N)
        Filter.atTop (nhds (∫ x : ℝ, g x))) :
    HasPoissonianPairCorrelation a := by
  have hu_mono : Monotone (fun j : ℕ ↦ j + 1) := fun _ _ h ↦ Nat.add_le_add_right h 1
  have hu_top : Filter.Tendsto (fun j : ℕ ↦ j + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_add_atTop_nat 1
  have hu_ratio : Filter.Tendsto
      (fun j : ℕ ↦ (((j + 1 + 1 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
    have heq : (fun j : ℕ ↦ (((j + 1 + 1 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ))) =
        fun j : ℕ ↦ 1 + 1 / (((j + 1 : ℕ) : ℝ)) := by
      funext j
      have hj_ne : (((j + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
    rw [heq]
    have h0 : Filter.Tendsto (fun j : ℕ ↦ 1 / (((j + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  exact hasPoissonianPairCorrelation_of_tendsto_smooth_subseq hu_mono hu_top hu_ratio
    fun g hg_sm hg_sp hg_ev ↦ (hsmooth g hg_sm hg_sp hg_ev).comp hu_top

private lemma tendsto_smoothPairCorrelation_indicator_Icc {a : ℕ → ℝ}
    (ha : HasPoissonianPairCorrelation a) {s : ℝ} (hs : 0 ≤ s) :
    Filter.Tendsto
      (fun N : ℕ ↦ smoothPairCorrelation a ((Set.Icc (-s) s).indicator fun _ ↦ (1 : ℝ)) N)
      Filter.atTop (nhds (2 * s)) := by
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 2 * s < (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * s)
  exact (ha s hs).congr' (hev.mono fun N hN ↦
    (smoothPairCorrelation_indicator_Icc_eq a hs hN).symm)

private lemma exists_interval_bounds_of_uniform {g : ℝ → ℝ} (hg : Continuous g) {a b K δ η : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbK : b ≤ K) (hba : b - a < δ)
    (huc : ∀ x ∈ Set.Icc (-K) K, ∀ y ∈ Set.Icc (-K) K, |x - y| < δ → |g x - g y| < η) :
    ∃ m_lo m_hi : ℝ,
      (∀ x ∈ Set.Icc a b, m_lo ≤ g x ∧ g x ≤ m_hi) ∧ 0 ≤ m_hi - m_lo ∧ m_hi - m_lo < η := by
  obtain ⟨x_min, hx_min, hmin⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_isMinOn (Set.nonempty_Icc.mpr hab) hg.continuousOn
  obtain ⟨x_max, hx_max, hmax⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_isMaxOn (Set.nonempty_Icc.mpr hab) hg.continuousOn
  refine ⟨g x_min, g x_max, fun x hx ↦ ⟨hmin hx, hmax hx⟩, ?_, ?_⟩
  · have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    exact sub_nonneg.mpr ((hmin ha_mem).trans (hmax ha_mem))
  · have hx_min_K : x_min ∈ Set.Icc (-K) K :=
      ⟨by linarith [hx_min.1, hx_min.2], hx_min.2.trans hbK⟩
    have hx_max_K : x_max ∈ Set.Icc (-K) K :=
      ⟨by linarith [hx_max.1, hx_max.2], hx_max.2.trans hbK⟩
    have hdist : |x_max - x_min| < δ := by
      rw [abs_lt]
      exact ⟨by linarith [hx_min.2, hx_max.1], by linarith [hx_min.1, hx_max.2]⟩
    exact (le_abs_self _).trans_lt (huc x_max hx_max_K x_min hx_min_K hdist)

private lemma hasCompactSupport_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, HasCompactSupport (f i)) :
    HasCompactSupport (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HasCompactSupport.zero]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_smoothPairCorrelation_of_hasPoissonianPairCorrelation_even {a : ℕ → ℝ}
    (ha : HasPoissonianPairCorrelation a) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hg_even : Function.Even g) :
    Filter.Tendsto (fun N : ℕ ↦ smoothPairCorrelation a g N)
      Filter.atTop (nhds (∫ u : ℝ, g u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK_pos, hg_K_zero⟩ : ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, K ≤ |u| → g u = 0 := by
    obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max R 0 + 1, by linarith [le_max_right R 0], fun u hu ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
    have hle : |u| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    linarith [le_max_left R 0]
  have huc : UniformContinuousOn g (Set.Icc (-K) K) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (6 * K)) (by positivity)
  have huc_bd : ∀ x ∈ Set.Icc (-K) K, ∀ y ∈ Set.Icc (-K) K,
      |x - y| < δ → |g x - g y| < ε / (6 * K) := fun x hx y hy hxy ↦ by
    simpa only [Real.dist_eq] using hδ x hx y hy (by simpa only [Real.dist_eq] using hxy)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (K / δ)
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKM_lt : K / (M : ℝ) < δ := by
    have h1 : K / δ < (M : ℝ) := hM₀.trans (by dsimp [M]; push_cast; linarith)
    rw [div_lt_iff₀ hM_pos]
    exact ((div_lt_iff₀ hδ_pos).mp h1).trans_eq (mul_comm _ _)
  let t : ℕ → ℝ := fun r ↦ (r : ℝ) * (K / (M : ℝ))
  have ht_nonneg : ∀ r : ℕ, 0 ≤ t r := fun r ↦ by dsimp [t]; positivity
  have ht_mono : Monotone t := fun r₁ r₂ hr ↦ by
    dsimp [t]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity)
  have ht_M : t M = K := by dsimp [t]; field_simp
  have ht_le_K : ∀ r ≤ M, t r ≤ K := fun r hr ↦ (ht_mono hr).trans_eq ht_M
  let I_ind : ℝ → ℝ → ℝ := fun r ↦ (Set.Icc (-r) r).indicator fun _ ↦ (1 : ℝ)
  have hI_cpt : ∀ r : ℝ, HasCompactSupport (I_ind r) := fun r ↦
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc Set.support_indicator_subset
  have hI_int : ∀ r : ℝ, MeasureTheory.Integrable (I_ind r) := fun r ↦
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
      (MeasureTheory.integrableOn_const (by simp))
  have hI_integral : ∀ r : ℝ, 0 ≤ r → (∫ u : ℝ, I_ind r u) = 2 * r := fun r hr ↦ by
    dsimp only [I_ind]
    rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one]
    ring
  let shell : ℕ → ℝ → ℝ := fun r ↦
    match r with
    | 0 => I_ind 0
    | k + 1 => I_ind (t (k + 1)) - I_ind (t k)
  have hshell_cpt : ∀ r : ℕ, HasCompactSupport (shell r) := fun r ↦ by
    cases r with
    | zero => exact hI_cpt 0
    | succ k => exact (hI_cpt _).sub (hI_cpt _)
  have hshell_int : ∀ r : ℕ, MeasureTheory.Integrable (shell r) := fun r ↦ by
    cases r with
    | zero => exact hI_int 0
    | succ k => exact (hI_int _).sub (hI_int _)
  have hshell_integral : ∀ r : ℕ, (∫ u : ℝ, shell r u) =
      if r = 0 then 0 else 2 * (K / (M : ℝ)) := fun r ↦ by
    cases r with
    | zero =>
      simp only [shell, ↓reduceIte]
      simpa only [mul_zero] using hI_integral 0 le_rfl
    | succ k =>
      simp only [shell, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      change (∫ u : ℝ, I_ind (t (k + 1)) u - I_ind (t k) u) = _
      rw [MeasureTheory.integral_sub (hI_int _) (hI_int _),
        hI_integral _ (ht_nonneg _), hI_integral _ (ht_nonneg _)]
      dsimp only [t]
      push_cast
      ring
  have hshell_tendsto : ∀ r : ℕ,
      Filter.Tendsto (fun N : ℕ ↦ smoothPairCorrelation a (shell r) N)
        Filter.atTop (nhds (∫ u : ℝ, shell r u)) := fun r ↦ by
    cases r with
    | zero =>
      rw [hshell_integral 0]
      simp only [↓reduceIte]
      simpa only [mul_zero] using tendsto_smoothPairCorrelation_indicator_Icc ha le_rfl
    | succ k =>
      have hsub_fn : (fun N : ℕ ↦ smoothPairCorrelation a (shell (k + 1)) N) =
          fun N : ℕ ↦ smoothPairCorrelation a (I_ind (t (k + 1))) N -
            smoothPairCorrelation a (I_ind (t k)) N := funext fun N ↦
        smoothPairCorrelation_sub a (hI_cpt _) (hI_cpt _) N
      rw [hsub_fn, hshell_integral (k + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hdiff : 2 * t (k + 1) - 2 * t k = 2 * (K / (M : ℝ)) := by
        dsimp only [t]; push_cast; ring
      rw [← hdiff]
      exact (tendsto_smoothPairCorrelation_indicator_Icc ha (ht_nonneg (k + 1))).sub
        (tendsto_smoothPairCorrelation_indicator_Icc ha (ht_nonneg k))
  have hm_bounds : ∀ r : ℕ, 1 ≤ r ∧ r ≤ M →
      ∃ m_lo m_hi : ℝ,
        (∀ x ∈ Set.Icc (t (r - 1)) (t r), m_lo ≤ g x ∧ g x ≤ m_hi) ∧
          0 ≤ m_hi - m_lo ∧ m_hi - m_lo < ε / (6 * K) := fun r hr ↦
    exists_interval_bounds_of_uniform hg_cont (ht_nonneg (r - 1))
      (ht_mono (Nat.pred_le r)) (ht_le_K r hr.2)
      (by
        have hstep : t r - t (r - 1) = K / (M : ℝ) := by
          cases r with
          | zero => omega
          | succ k => dsimp only [t]; push_cast; ring
        linarith)
      huc_bd
  let m_pair : ℕ → ℝ × ℝ := fun r ↦
    if hr : 1 ≤ r ∧ r ≤ M then
      (Classical.choose (hm_bounds r hr),
        Classical.choose (Classical.choose_spec (hm_bounds r hr)))
    else (g 0, g 0)
  have hm_pair_spec : ∀ r, 1 ≤ r → r ≤ M →
      (∀ x ∈ Set.Icc (t (r - 1)) (t r), (m_pair r).1 ≤ g x ∧ g x ≤ (m_pair r).2) ∧
        0 ≤ (m_pair r).2 - (m_pair r).1 ∧ (m_pair r).2 - (m_pair r).1 < ε / (6 * K) := by
    intro r hr1 hrM
    dsimp only [m_pair]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hr1, hrM⟩)]
    exact Classical.choose_spec (Classical.choose_spec (hm_bounds r ⟨hr1, hrM⟩))
  let ψ_plus : ℝ → ℝ := ∑ r ∈ Finset.range (M + 1), (m_pair r).2 • shell r
  let ψ_minus : ℝ → ℝ := ∑ r ∈ Finset.range (M + 1), (m_pair r).1 • shell r
  have hψp_cpt : HasCompactSupport ψ_plus :=
    hasCompactSupport_finset_sum _ _ fun r _ ↦ (hshell_cpt r).smul_left
  have hψm_cpt : HasCompactSupport ψ_minus :=
    hasCompactSupport_finset_sum _ _ fun r _ ↦ (hshell_cpt r).smul_left
  have hI_ind_apply : ∀ (r : ℝ) (u : ℝ), I_ind r u = if |u| ≤ r then 1 else 0 := fun r u ↦ by
    simp only [I_ind, Set.indicator_apply, Set.mem_Icc, abs_le]
  have hshell_zero_apply : ∀ u : ℝ, shell 0 u = if |u| = 0 then 1 else 0 := fun u ↦ by
    change I_ind 0 u = _
    rw [hI_ind_apply]
    simp only [abs_nonpos_iff, abs_eq_zero]
  have hshell_succ_apply : ∀ (k : ℕ) (u : ℝ),
      shell (k + 1) u = if t k < |u| ∧ |u| ≤ t (k + 1) then 1 else 0 := fun k u ↦ by
    change I_ind (t (k + 1)) u - I_ind (t k) u = _
    rw [hI_ind_apply (t (k + 1)) u, hI_ind_apply (t k) u]
    by_cases h1 : |u| ≤ t k
    · have h2 : |u| ≤ t (k + 1) := h1.trans (ht_mono (Nat.le_succ k))
      simp [h1, h2]
    · have h1' : t k < |u| := lt_of_not_ge h1
      by_cases h2 : |u| ≤ t (k + 1)
      · simp [h1, h1', h2]
      · simp [h1, h2]
  have hsandwich : ∀ u : ℝ, ψ_minus u ≤ g u ∧ g u ≤ ψ_plus u := by
    intro u
    have hg_abs : g |u| = g u := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_nonpos hu, hg_even u]
    rcases lt_trichotomy |u| 0 with hu_neg | hu_zero | hu_pos
    · exact absurd hu_neg (not_lt_of_ge (abs_nonneg u))
    · have hu_eq0 : u = 0 := abs_eq_zero.mp hu_zero
      have hsum_eq : ∀ c : ℕ → ℝ,
          (∑ r ∈ Finset.range (M + 1), c r • shell r) u = c 0 := fun c ↦ by
        rw [Finset.sum_apply]
        refine (Finset.sum_eq_single 0 (fun r _ hr0 ↦ ?_) (by simp)).trans ?_
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          have h0 : ¬(t k < |u| ∧ |u| ≤ t (k + 1)) := by
            rw [hu_zero]; exact fun h ↦ not_lt_of_ge (ht_nonneg k) h.1
          simp [hshell_succ_apply, h0]
        · simp [hshell_zero_apply, hu_zero]
      have hm0_p : (m_pair 0).2 = g 0 := by dsimp only [m_pair]; simp
      have hm0_m : (m_pair 0).1 = g 0 := by dsimp only [m_pair]; simp
      dsimp only [ψ_minus, ψ_plus]
      rw [hsum_eq, hsum_eq, hm0_p, hm0_m, hu_eq0]
      exact ⟨le_rfl, le_rfl⟩
    · by_cases huK : |u| ≤ K
      · let S := (Finset.range (M + 1)).filter fun r ↦ |u| ≤ t r
        have hM_mem : M ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self M), huK.trans_eq ht_M.symm⟩
        let r₀ := S.min' ⟨M, hM_mem⟩
        have hr₀_mem : r₀ ∈ S := S.min'_mem ⟨M, hM_mem⟩
        have hr₀_le_M : r₀ ≤ M :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1)
        have hu_le_r₀ : |u| ≤ t r₀ := (Finset.mem_filter.mp hr₀_mem).2
        have hr₀_pos : 1 ≤ r₀ := by
          by_contra! hr₀0
          have hr₀_eq : r₀ = 0 := by omega
          have htu : |u| ≤ 0 := by simpa only [hr₀_eq, t, Nat.cast_zero, zero_mul] using hu_le_r₀
          linarith
        have hu_gt_prev : t (r₀ - 1) < |u| := by
          by_contra! hle
          have hmem_prev : r₀ - 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hle⟩
          have := S.min'_le (r₀ - 1) hmem_prev
          omega
        have hshell_r₀ : shell r₀ u = 1 := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r₀ ≠ 0)
          rw [hk, hshell_succ_apply]
          have hk_eq : k = r₀ - 1 := by omega
          have hcond : t k < |u| ∧ |u| ≤ t (k + 1) :=
            ⟨hk_eq ▸ hu_gt_prev, by change |u| ≤ t k.succ; rw [← hk]; exact hu_le_r₀⟩
          simp only [hcond, and_self, ↓reduceIte]
        have hshell_ne : ∀ r ∈ Finset.range (M + 1), r ≠ r₀ → shell r u = 0 := by
          intro r _ hr_ne
          cases r with
          | zero =>
            simp [hshell_zero_apply, hu_pos.ne']
          | succ j =>
            rw [hshell_succ_apply]
            rcases lt_or_gt_of_ne hr_ne with hlt | hgt
            · have hnot : j + 1 ∉ S := fun hm ↦ absurd (S.min'_le _ hm) (not_le_of_gt hlt)
              rw [Finset.mem_filter, Finset.mem_range, not_and] at hnot
              have : ¬(|u| ≤ t (j + 1)) := hnot (by omega)
              simp [this]
            · have hj_ge : r₀ ≤ j := by omega
              have hle : |u| ≤ t j := hu_le_r₀.trans (ht_mono hj_ge)
              simp [not_lt_of_ge hle]
        have hsum_eq : ∀ c : ℕ → ℝ,
            (∑ r ∈ Finset.range (M + 1), c r • shell r) u = c r₀ := fun c ↦ by
          rw [Finset.sum_apply]
          refine (Finset.sum_eq_single r₀ (fun r hr hne ↦ by simp [hshell_ne r hr hne])
            (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr₀_le_M)) hnot)).trans ?_
          simp [hshell_r₀]
        dsimp only [ψ_minus, ψ_plus]
        rw [hsum_eq, hsum_eq, ← hg_abs]
        exact (hm_pair_spec r₀ hr₀_pos hr₀_le_M).1 |u| ⟨hu_gt_prev.le, hu_le_r₀⟩
      · have huK_lt : K < |u| := lt_of_not_ge huK
        have hsum_zero : ∀ c : ℕ → ℝ,
            (∑ r ∈ Finset.range (M + 1), c r • shell r) u = 0 := fun c ↦ by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          cases r with
          | zero => simp [hshell_zero_apply, hu_pos.ne']
          | succ k =>
            have hle_K : t (k + 1) ≤ K := ht_le_K (k + 1) hrM
            have hnot : ¬(|u| ≤ t (k + 1)) := by linarith
            simp [hshell_succ_apply, hnot]
        dsimp only [ψ_minus, ψ_plus]
        rw [hsum_zero, hsum_zero, hg_K_zero u huK_lt.le]
        exact ⟨le_rfl, le_rfl⟩
  have hψp_tendsto : Filter.Tendsto (fun N : ℕ ↦ smoothPairCorrelation a ψ_plus N)
      Filter.atTop (nhds (∫ u : ℝ, ψ_plus u)) := by
    have hfun : (fun N : ℕ ↦ smoothPairCorrelation a ψ_plus N) =
        fun N : ℕ ↦ ∑ r ∈ Finset.range (M + 1), (m_pair r).2 *
          smoothPairCorrelation a (shell r) N := funext fun N ↦ by
      dsimp only [ψ_plus]
      rw [smoothPairCorrelation_finset_sum a (Finset.range (M + 1))
        (fun r ↦ (m_pair r).2 • shell r) (fun r _ ↦ (hshell_cpt r).smul_left) N]
      exact Finset.sum_congr rfl fun r _ ↦ smoothPairCorrelation_smul a _ _ N
    have hint : (∫ u : ℝ, ψ_plus u) = ∑ r ∈ Finset.range (M + 1), (m_pair r).2 *
        ∫ u : ℝ, shell r u := by
      dsimp only [ψ_plus]
      simp_rw [Finset.sum_apply]
      rw [MeasureTheory.integral_finsetSum _ fun r _ ↦ (hshell_int r).smul _]
      exact Finset.sum_congr rfl fun r _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, MeasureTheory.integral_const_mul]
    rw [hfun, hint]
    exact tendsto_finsetSum _ fun r _ ↦ tendsto_const_nhds.mul (hshell_tendsto r)
  have hψm_tendsto : Filter.Tendsto (fun N : ℕ ↦ smoothPairCorrelation a ψ_minus N)
      Filter.atTop (nhds (∫ u : ℝ, ψ_minus u)) := by
    have hfun : (fun N : ℕ ↦ smoothPairCorrelation a ψ_minus N) =
        fun N : ℕ ↦ ∑ r ∈ Finset.range (M + 1), (m_pair r).1 *
          smoothPairCorrelation a (shell r) N := funext fun N ↦ by
      dsimp only [ψ_minus]
      rw [smoothPairCorrelation_finset_sum a (Finset.range (M + 1))
        (fun r ↦ (m_pair r).1 • shell r) (fun r _ ↦ (hshell_cpt r).smul_left) N]
      exact Finset.sum_congr rfl fun r _ ↦ smoothPairCorrelation_smul a _ _ N
    have hint : (∫ u : ℝ, ψ_minus u) = ∑ r ∈ Finset.range (M + 1), (m_pair r).1 *
        ∫ u : ℝ, shell r u := by
      dsimp only [ψ_minus]
      simp_rw [Finset.sum_apply]
      rw [MeasureTheory.integral_finsetSum _ fun r _ ↦ (hshell_int r).smul _]
      exact Finset.sum_congr rfl fun r _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, MeasureTheory.integral_const_mul]
    rw [hfun, hint]
    exact tendsto_finsetSum _ fun r _ ↦ tendsto_const_nhds.mul (hshell_tendsto r)
  have hψp_int : MeasureTheory.Integrable ψ_plus := by
    change MeasureTheory.Integrable
      (fun u ↦ (∑ r ∈ Finset.range (M + 1), (m_pair r).2 • shell r) u)
    simp_rw [Finset.sum_apply]
    exact MeasureTheory.integrable_finsetSum _ fun r _ ↦ (hshell_int r).smul _
  have hψm_int : MeasureTheory.Integrable ψ_minus := by
    change MeasureTheory.Integrable
      (fun u ↦ (∑ r ∈ Finset.range (M + 1), (m_pair r).1 • shell r) u)
    simp_rw [Finset.sum_apply]
    exact MeasureTheory.integrable_finsetSum _ fun r _ ↦ (hshell_int r).smul _
  have hg_int : MeasureTheory.Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hint_diff : (∫ u : ℝ, ψ_plus u) - ∫ u : ℝ, ψ_minus u ≤ ε / 3 := by
    have hsub : (∫ u : ℝ, ψ_plus u) - ∫ u : ℝ, ψ_minus u =
        ∑ r ∈ Finset.range (M + 1), ((m_pair r).2 - (m_pair r).1) * ∫ u : ℝ, shell r u := by
      dsimp only [ψ_plus, ψ_minus]
      simp_rw [Finset.sum_apply]
      rw [MeasureTheory.integral_finsetSum _ fun r _ ↦ (hshell_int r).smul _,
        MeasureTheory.integral_finsetSum _ fun r _ ↦ (hshell_int r).smul _,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, MeasureTheory.integral_const_mul]
      ring
    rw [hsub, Finset.sum_range_succ']
    have h0 : ((m_pair 0).2 - (m_pair 0).1) * ∫ u : ℝ, shell 0 u = 0 := by
      simp only [hshell_integral 0, ↓reduceIte, mul_zero]
    rw [h0, add_zero]
    calc ∑ k ∈ Finset.range M, ((m_pair (k + 1)).2 - (m_pair (k + 1)).1) *
            ∫ u : ℝ, shell (k + 1) u
        ≤ ∑ _k ∈ Finset.range M, (ε / (6 * K)) * (2 * (K / (M : ℝ))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hkne : k + 1 ≠ 0 := Nat.succ_ne_zero k
          simp only [hshell_integral (k + 1), hkne, ↓reduceIte]
          have hbd := (hm_pair_spec (k + 1) (by omega) hk).2
          exact mul_le_mul_of_nonneg_right hbd.2.le (by positivity)
      _ = (M : ℝ) * ((ε / (6 * K)) * (2 * (K / (M : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ε / 3 := by field_simp; ring
  have hint_m_le : ∫ u : ℝ, ψ_minus u ≤ ∫ u : ℝ, g u :=
    MeasureTheory.integral_mono hψm_int hg_int fun u ↦ (hsandwich u).1
  have hint_le_p : ∫ u : ℝ, g u ≤ ∫ u : ℝ, ψ_plus u :=
    MeasureTheory.integral_mono hg_int hψp_int fun u ↦ (hsandwich u).2
  have hev_p := (Metric.tendsto_atTop.mp hψp_tendsto) (ε / 3) (by positivity)
  have hev_m := (Metric.tendsto_atTop.mp hψm_tendsto) (ε / 3) (by positivity)
  obtain ⟨Np, hNp⟩ := hev_p
  obtain ⟨Nm, hNm⟩ := hev_m
  refine ⟨max Np Nm, fun N hN ↦ ?_⟩
  have hp_dist : |smoothPairCorrelation a ψ_plus N - ∫ u : ℝ, ψ_plus u| < ε / 3 :=
    by simpa only [Real.dist_eq] using hNp N ((le_max_left Np Nm).trans hN)
  have hm_dist : |smoothPairCorrelation a ψ_minus N - ∫ u : ℝ, ψ_minus u| < ε / 3 :=
    by simpa only [Real.dist_eq] using hNm N ((le_max_right Np Nm).trans hN)
  have hRm_le : smoothPairCorrelation a ψ_minus N ≤ smoothPairCorrelation a g N :=
    smoothPairCorrelation_mono a hψm_cpt hg_supp (fun u ↦ (hsandwich u).1) N
  have hR_le_p : smoothPairCorrelation a g N ≤ smoothPairCorrelation a ψ_plus N :=
    smoothPairCorrelation_mono a hg_supp hψp_cpt (fun u ↦ (hsandwich u).2) N
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [abs_lt.mp hp_dist, abs_lt.mp hm_dist]

/-- Marklof's necessary condition: if `a` has Poissonian pair correlation, then
`R_N(g; a) → ∫ u, g u` as `N → ∞` for every compactly supported continuous function
`g : ℝ → ℝ`. -/
theorem tendsto_smoothPairCorrelation_of_hasPoissonianPairCorrelation {a : ℕ → ℝ}
    (ha : HasPoissonianPairCorrelation a) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Filter.Tendsto (fun N : ℕ ↦ smoothPairCorrelation a g N)
      Filter.atTop (nhds (∫ u : ℝ, g u)) := by
  let g_even : ℝ → ℝ := (2 : ℝ)⁻¹ • (g + fun u ↦ g (-u))
  let g_odd : ℝ → ℝ := (2 : ℝ)⁻¹ • (g - fun u ↦ g (-u))
  have hg_neg_cpt : HasCompactSupport (fun u ↦ g (-u)) :=
    hg_supp.comp_homeomorph (Homeomorph.neg ℝ)
  have hg_even_cont : Continuous g_even :=
    (hg_cont.add (hg_cont.comp continuous_neg)).const_smul (2 : ℝ)⁻¹
  have hg_even_cpt : HasCompactSupport g_even :=
    (hg_supp.add hg_neg_cpt).smul_left
  have hg_odd_cpt : HasCompactSupport g_odd :=
    (hg_supp.sub hg_neg_cpt).smul_left
  have hg_even_fn : Function.Even g_even := fun u ↦ by simp [g_even, add_comm]
  have hg_odd_fn : Function.Odd g_odd := fun u ↦ by simp [g_odd]; ring
  have hg_eq : g = g_even + g_odd := funext fun u ↦ by simp [g_even, g_odd]; ring
  have hspc_eq : (fun N : ℕ ↦ smoothPairCorrelation a g N) =
      fun N : ℕ ↦ smoothPairCorrelation a g_even N := funext fun N ↦ by
    rw [hg_eq, smoothPairCorrelation_add a hg_even_cpt hg_odd_cpt N,
      smoothPairCorrelation_eq_zero_of_odd a hg_odd_fn N, add_zero]
  have hint_eq : ∫ u : ℝ, g u = ∫ u : ℝ, g_even u := by
    have hneg_int : ∫ u : ℝ, g (-u) = ∫ u : ℝ, g u :=
      MeasureTheory.integral_neg_eq_self g MeasureTheory.volume
    have hg_int : MeasureTheory.Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
    have hg_neg_int : MeasureTheory.Integrable (fun u : ℝ ↦ g (-u)) := hg_int.comp_neg
    have hadd : ∫ u : ℝ, g u + g (-u) = 2 * ∫ u : ℝ, g u := by
      rw [MeasureTheory.integral_add hg_int hg_neg_int, hneg_int]
      ring
    dsimp only [g_even]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, MeasureTheory.integral_const_mul]
    rw [hadd]
    ring
  rw [hspc_eq, hint_eq]
  exact tendsto_smoothPairCorrelation_of_hasPoissonianPairCorrelation_even ha hg_even_cont
    hg_even_cpt hg_even_fn

/-- Marklof's smooth test-function equivalence: `a` has Poissonian pair correlation if and only if
`R_N(g; a) → ∫ g` for every compactly supported continuous test function `g : ℝ → ℝ`. -/
theorem hasPoissonianPairCorrelation_iff_tendsto_smooth_all (a : ℕ → ℝ) :
    HasPoissonianPairCorrelation a ↔
      ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
        Filter.Tendsto (fun N : ℕ ↦ smoothPairCorrelation a g N)
          Filter.atTop (nhds (∫ u : ℝ, g u)) :=
  ⟨fun ha _ hg_cont hg_supp ↦
      tendsto_smoothPairCorrelation_of_hasPoissonianPairCorrelation ha hg_cont hg_supp,
    fun h ↦ hasPoissonianPairCorrelation_of_tendsto_smooth fun g hg_sm hg_sp _ ↦
      h g hg_sm.continuous hg_sp⟩

/-- Four-way equivalence for subsequence interpolation and smooth test-function characterizations
of Poissonian pair correlation along any monotone unbounded window sequence `u : ℕ → ℕ`
satisfying `u (j + 1) / u j → 1`. -/
theorem hasPoissonianPairCorrelation_tfae {a : ℕ → ℝ} {u : ℕ → ℕ}
    (hu_mono : Monotone u) (hu_top : Filter.Tendsto u Filter.atTop Filter.atTop)
    (hu_ratio : Filter.Tendsto (fun j : ℕ ↦ (u (j + 1) : ℝ) / (u j : ℝ))
      Filter.atTop (nhds 1)) :
    [ HasPoissonianPairCorrelation a,
      (∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
        Filter.Tendsto (fun N : ℕ ↦ smoothPairCorrelation a g N)
          Filter.atTop (nhds (∫ x : ℝ, g x))),
      (∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → Function.Even g →
        Filter.Tendsto (fun j : ℕ ↦ smoothPairCorrelation a g (u j))
          Filter.atTop (nhds (∫ x : ℝ, g x))),
      (∀ q : ℚ, 0 < q →
        Filter.Tendsto (fun j : ℕ ↦ pairCorrelationCount a (u j) (q : ℝ))
          Filter.atTop (nhds (2 * (q : ℝ))))
    ].TFAE := by
  tfae_have 1 → 2 := fun ha _ hg_cont hg_supp ↦
    tendsto_smoothPairCorrelation_of_hasPoissonianPairCorrelation ha hg_cont hg_supp
  tfae_have 2 → 3 := fun h g hg_sm hg_sp _ ↦
    (h g hg_sm.continuous hg_sp).comp hu_top
  tfae_have 3 → 1 := hasPoissonianPairCorrelation_of_tendsto_smooth_subseq hu_mono hu_top hu_ratio
  tfae_have 1 → 4 := fun ha q hq ↦
    (ha (q : ℝ) (Rat.cast_nonneg.mpr hq.le)).comp hu_top
  tfae_have 4 → 1 := hasPoissonianPairCorrelation_of_tendsto_rat_subseq hu_mono hu_top hu_ratio
  tfae_finish

/-! ### Metric `L²`-variance criterion on compact positive intervals -/

private lemma summable_pow_rpow_log_pow {m : ℕ} {δ p : ℝ} (hmδ : 3 < (m : ℝ) * δ) (hp : 0 ≤ p) :
    Summable fun j : ℕ ↦
      (((j + 2 : ℕ) ^ m : ℕ) : ℝ) ^ (-δ) *
        Real.log (2 * (((j + 2 : ℕ) ^ m : ℕ) : ℝ)) ^ p := by
  obtain ⟨L, hL⟩ := exists_nat_gt ((m : ℝ) * p)
  have hL_pos_nat : 1 ≤ L := by
    have hm_nonneg : 0 ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg m) hp
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp (hm_nonneg.trans_lt hL))
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos_nat
  let A : ℝ := (L : ℝ) ^ p * (2 : ℝ) ^ (p / (L : ℝ))
  have hA_nonneg : 0 ≤ A := by positivity
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
    (((hasSum_telescope_inv_nat_add le_rfl).summable).mul_left A)
  · have hN_ge1 : (1 : ℝ) ≤ (((j + 2 : ℕ) ^ m : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow m (j + 2) (by omega)
    have hlog_nn : 0 ≤ Real.log (2 * (((j + 2 : ℕ) ^ m : ℕ) : ℝ)) :=
      Real.log_nonneg (by linarith)
    positivity
  · let x : ℝ := (j + 2 : ℕ)
    have hx_ge2 : (2 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (by omega : 2 ≤ j + 2)
    have hx_ge1 : (1 : ℝ) ≤ x := by linarith
    have hx_pos : (0 : ℝ) < x := by linarith
    have hN_eq : (((j + 2 : ℕ) ^ m : ℕ) : ℝ) = x ^ (m : ℝ) := by
      dsimp [x]; rw [Nat.cast_pow, Real.rpow_natCast]
    have h2N_pos : 0 < 2 * x ^ (m : ℝ) := by positivity
    have hlog_le : Real.log (2 * x ^ (m : ℝ)) ≤ (L : ℝ) * (2 * x ^ (m : ℝ)) ^ (1 / (L : ℝ)) := by
      have h1 : Real.log ((2 * x ^ (m : ℝ)) ^ (1 / (L : ℝ))) =
          (1 / (L : ℝ)) * Real.log (2 * x ^ (m : ℝ)) :=
        Real.log_rpow h2N_pos (1 / (L : ℝ))
      have h2 : Real.log ((2 * x ^ (m : ℝ)) ^ (1 / (L : ℝ))) ≤
          (2 * x ^ (m : ℝ)) ^ (1 / (L : ℝ)) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2N_pos _)).trans (by linarith)
      have := mul_le_mul_of_nonneg_left h2 hL_pos.le
      rwa [h1, ← mul_assoc, mul_one_div_cancel hL_pos.ne', one_mul] at this
    have hlog_nn : 0 ≤ Real.log (2 * x ^ (m : ℝ)) := by
      have : (1 : ℝ) ≤ x ^ (m : ℝ) := Real.one_le_rpow hx_ge1 (Nat.cast_nonneg m)
      exact Real.log_nonneg (by linarith)
    have hlog_p_le : Real.log (2 * x ^ (m : ℝ)) ^ p ≤ A * x := by
      calc Real.log (2 * x ^ (m : ℝ)) ^ p
          ≤ ((L : ℝ) * (2 * x ^ (m : ℝ)) ^ (1 / (L : ℝ))) ^ p :=
            Real.rpow_le_rpow hlog_nn hlog_le hp
        _ = (L : ℝ) ^ p * ((2 * x ^ (m : ℝ)) ^ (1 / (L : ℝ))) ^ p :=
            Real.mul_rpow hL_pos.le (by positivity)
        _ = (L : ℝ) ^ p * (2 * x ^ (m : ℝ)) ^ ((1 / (L : ℝ)) * p) := by
            rw [← Real.rpow_mul h2N_pos.le]
        _ = (L : ℝ) ^ p * ((2 : ℝ) ^ (p / (L : ℝ)) *
              (x ^ (m : ℝ)) ^ (p / (L : ℝ))) := by
            rw [one_div_mul_eq_div, Real.mul_rpow zero_le_two (by positivity)]
        _ = A * x ^ ((m : ℝ) * p / (L : ℝ)) := by
            rw [← Real.rpow_mul hx_pos.le, mul_div_assoc']
            dsimp [A]
            ring
        _ ≤ A * x ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx_ge1 ((div_le_one hL_pos).mpr hL.le))
              hA_nonneg
        _ = A * x := by rw [Real.rpow_one]
    have hrpow_le : (x ^ (m : ℝ)) ^ (-δ) ≤ x ^ (-3 : ℝ) := by
      rw [← Real.rpow_mul hx_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
    have hprod_le : (x ^ (m : ℝ)) ^ (-δ) * x ≤
        1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 1 + 1 : ℕ) : ℝ) := by
      have h1 : (x ^ (m : ℝ)) ^ (-δ) * x ≤ 1 / (x ^ 2) :=
        calc (x ^ (m : ℝ)) ^ (-δ) * x
            ≤ x ^ (-3 : ℝ) * x ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right hrpow_le hx_pos.le
          _ = x ^ ((-3 : ℝ) + 1) := (Real.rpow_add hx_pos (-3) 1).symm
          _ = 1 / (x ^ 2) := by
              rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le,
                Real.rpow_natCast, one_div]
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hx_eq_j2 : ((j + 1 + 1 : ℕ) : ℝ) = x := rfl
      have hsub : 1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 1 + 1 : ℕ) : ℝ) =
          1 / (((j + 1 : ℕ) : ℝ) * x) := by
        rw [hx_eq_j2]
        have hdiff : x - ((j + 1 : ℕ) : ℝ) = 1 := by dsimp [x]; push_cast; ring
        field_simp
        exact hdiff
      rw [hsub]
      refine h1.trans (one_div_le_one_div_of_le (mul_pos hj1_pos hx_pos) ?_)
      rw [sq]
      refine mul_le_mul_of_nonneg_right ?_ hx_pos.le
      dsimp [x]
      exact_mod_cast (by omega : j + 1 ≤ j + 2)
    rw [hN_eq]
    calc (x ^ (m : ℝ)) ^ (-δ) * Real.log (2 * x ^ (m : ℝ)) ^ p
        ≤ (x ^ (m : ℝ)) ^ (-δ) * (A * x) :=
          mul_le_mul_of_nonneg_left hlog_p_le (by positivity)
      _ = A * ((x ^ (m : ℝ)) ^ (-δ) * x) := by ring
      _ ≤ A * (1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 1 + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_le hA_nonneg

/-- Localized metric `L²`-variance criterion on a compact interval `[a₀, b₀]`: if every
real-valued even smooth compactly supported test function `g` satisfies a mean-square bound
`C * N ^ (-δ) * (log (2 * N)) ^ p` (`δ > 0`, `p ≥ 0`) on `[a₀, b₀]`, then `n ↦ α * a n` has
Poissonian pair correlation for Lebesgue almost every `α ∈ [a₀, b₀]`. -/
theorem ae_hasPoissonianPairCorrelation_Icc_of_mean_square_rpow {a : ℕ → ℝ} {a₀ b₀ δ p : ℝ}
    (hδ : 0 < δ) (hp : 0 ≤ p)
    (hvar : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → Function.Even g →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
        ∫ α in Set.Icc a₀ b₀,
          |smoothPairCorrelation (fun n ↦ α * a n) g N - (∫ u : ℝ, g u)| ^ 2 ≤
          C * ((N : ℝ) ^ (-δ) * Real.log (2 * (N : ℝ)) ^ p)) :
    ∀ᵐ α : ℝ ∂(MeasureTheory.volume.restrict (Set.Icc a₀ b₀)),
      HasPoissonianPairCorrelation (fun n ↦ α * a n) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / δ)
  have hm1 : 1 ≤ m :=
    Nat.succ_le_of_lt (Nat.cast_pos.mp ((div_pos (by norm_num) hδ).trans hm))
  have hmδ : 3 < (m : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).mp hm
    linarith
  let u : ℕ → ℕ := fun j ↦ (j + 2) ^ m
  have hu_mono : Monotone u := fun _ _ hij ↦ Nat.pow_le_pow_left (Nat.add_le_add_right hij 2) m
  have hu_ge2 : ∀ j : ℕ, 2 ≤ u j := fun j ↦
    calc 2 ≤ j + 2 := by omega
      _ = (j + 2) ^ 1 := (pow_one _).symm
      _ ≤ (j + 2) ^ m := Nat.pow_le_pow_right (by omega) hm1
  have hu_top : Filter.Tendsto u Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun j ↦ ?_) (Filter.tendsto_add_atTop_nat 2)
    calc j + 2 = (j + 2) ^ 1 := (pow_one _).symm
      _ ≤ (j + 2) ^ m := Nat.pow_le_pow_right (by omega) hm1
  have hu_ratio : Filter.Tendsto (fun j : ℕ ↦ (u (j + 1) : ℝ) / (u j : ℝ))
      Filter.atTop (nhds 1) := by
    have heq : (fun j : ℕ ↦ (u (j + 1) : ℝ) / (u j : ℝ)) =
        fun j : ℕ ↦ (1 + 1 / ((j + 2 : ℕ) : ℝ)) ^ m := by
      funext j
      dsimp only [u]
      rw [Nat.cast_pow, Nat.cast_pow, ← div_pow]
      congr 1
      have hj2_ne : ((j + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
      ring
    rw [heq]
    have h0 : Filter.Tendsto (fun j : ℕ ↦ 1 / ((j + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 2)
    simpa only [add_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow m
  let μ := MeasureTheory.volume.restrict (Set.Icc a₀ b₀)
  have hae_single : ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → Function.Even g →
      ∀ᵐ α : ℝ ∂μ,
        Filter.Tendsto (fun j : ℕ ↦ smoothPairCorrelation (fun n ↦ α * a n) g (u j))
          Filter.atTop (nhds (∫ x : ℝ, g x)) := by
    intro g hg_sm hg_sp hg_ev
    obtain ⟨C, hC0, hC⟩ := hvar g hg_sm hg_sp hg_ev
    let c : ℝ := ∫ x : ℝ, g x
    let F : ℕ → ℝ → ℝ := fun j α ↦
      |smoothPairCorrelation (fun n ↦ α * a n) g (u j) - c| ^ 2
    let w : ℕ → ℝ := fun j ↦
      ((u j : ℝ) ^ (-δ) * Real.log (2 * (u j : ℝ)) ^ p)
    have hw_sum : Summable (fun j : ℕ ↦ C * w j) :=
      (summable_pow_rpow_log_pow hmδ hp).mul_left C
    have hw_nn : ∀ j : ℕ, 0 ≤ C * w j := fun j ↦ by
      have hu_ge1 : (1 : ℝ) ≤ (u j : ℝ) :=
        Nat.one_le_cast.mpr ((by norm_num : 1 ≤ 2).trans (hu_ge2 j))
      have hlog_nn : 0 ≤ Real.log (2 * (u j : ℝ)) := Real.log_nonneg (by linarith)
      dsimp only [w]
      positivity
    have hF_cont : ∀ j : ℕ, Continuous (F j) := fun j ↦
      (((continuous_smoothPairCorrelation_dilate a hg_sp hg_sm.continuous (u j)).sub
        continuous_const).abs.pow 2)
    have hF_int : ∀ j : ℕ, MeasureTheory.Integrable (F j) μ := fun j ↦
      integrableOn_sq_smoothPairCorrelation_dilate_sub a hg_sp hg_sm.continuous (u j) c a₀ b₀
    have hlint_le : ∀ j : ℕ,
        ∫⁻ α, ENNReal.ofReal (F j α) ∂μ ≤ ENNReal.ofReal (C * w j) := fun j ↦ by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hF_int j)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hC (u j) (hu_ge2 j))
    have htsum_lt_top :
        ∫⁻ α, (∑' j : ℕ, ENNReal.ofReal (F j α)) ∂μ < ⊤ := by
      rw [MeasureTheory.lintegral_tsum
        fun j ↦ (hF_cont j).measurable.ennreal_ofReal.aemeasurable]
      calc (∑' j : ℕ, ∫⁻ α, ENNReal.ofReal (F j α) ∂μ)
          ≤ ∑' j : ℕ, ENNReal.ofReal (C * w j) := by gcongr; exact hlint_le _
        _ = ENNReal.ofReal (∑' j : ℕ, C * w j) :=
            (ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ α : ℝ ∂μ, (∑' j : ℕ, ENNReal.ofReal (F j α)) < ⊤ :=
      MeasureTheory.ae_lt_top
        (Measurable.tsum fun j ↦ (hF_cont j).measurable.ennreal_ofReal)
        htsum_lt_top.ne
    refine hae_fin.mono fun α hα ↦ ?_
    have hsum_real : Summable fun j : ℕ ↦ F j α := by
      have htoReal := ENNReal.summable_toReal hα.ne
      have hcongr : (fun j : ℕ ↦ (ENNReal.ofReal (F j α)).toReal) = fun j : ℕ ↦ F j α :=
        funext fun j ↦ ENNReal.toReal_ofReal (sq_nonneg _)
      rwa [hcongr] at htoReal
    have hsq_zero : Filter.Tendsto (fun j : ℕ ↦ F j α) Filter.atTop (nhds 0) :=
      hsum_real.tendsto_atTop_zero
    have habs_zero : Filter.Tendsto
        (fun j : ℕ ↦ |smoothPairCorrelation (fun n ↦ α * a n) g (u j) - c|)
        Filter.atTop (nhds 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
      simpa only [Function.comp_def, F, Real.sqrt_sq (abs_nonneg _), Real.sqrt_zero] using hsqrt
    rwa [tendsto_iff_norm_sub_tendsto_zero]
  have hmaj_ae : ∀ᵐ α : ℝ ∂μ, ∀ idx : CutoffIdx,
      Filter.Tendsto
        (fun j : ℕ ↦ smoothPairCorrelation (fun n ↦ α * a n) (smoothCutoffMajorant idx) (u j))
        Filter.atTop (nhds (∫ x : ℝ, smoothCutoffMajorant idx x)) := by
    rw [MeasureTheory.ae_all_iff]
    intro idx
    obtain ⟨h1, h2, h3, -⟩ := smoothCutoffMajorant_spec idx
    exact hae_single _ h1 h2 h3
  have hmin_ae : ∀ᵐ α : ℝ ∂μ, ∀ idx : CutoffIdx,
      Filter.Tendsto
        (fun j : ℕ ↦ smoothPairCorrelation (fun n ↦ α * a n) (smoothCutoffMinorant idx) (u j))
        Filter.atTop (nhds (∫ x : ℝ, smoothCutoffMinorant idx x)) := by
    rw [MeasureTheory.ae_all_iff]
    intro idx
    obtain ⟨h1, h2, h3, -⟩ := smoothCutoffMinorant_spec idx
    exact hae_single _ h1 h2 h3
  exact (hmaj_ae.and hmin_ae).mono fun α ⟨hmaj, hmin⟩ ↦
    hasPoissonianPairCorrelation_of_countable_cutoffs_subseq hu_mono hu_top hu_ratio hmaj hmin

/-- Global metric `L²`-variance criterion: if on every compact interval `[a₀, b₀] ⊂ (0, ∞)` and
for every real-valued even smooth compactly supported `g`, the `L²`-variance of
`R_N(g; α a) - ∫ g` is bounded by `C * N ^ (-δ) * (log (2 * N)) ^ p` (`δ > 0`, `p ≥ 0`), then `a`
is metric Poissonian. -/
theorem isMetricPoissonian_of_mean_square_rpow {a : ℕ → ℝ} {δ p : ℝ}
    (hδ : 0 < δ) (hp : 0 ≤ p)
    (hvar : ∀ (a₀ b₀ : ℝ), 0 < a₀ → a₀ < b₀ →
      ∀ (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g → Function.Even g →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
          ∫ α in Set.Icc a₀ b₀,
            |smoothPairCorrelation (fun n ↦ α * a n) g N - (∫ u : ℝ, g u)| ^ 2 ≤
            C * ((N : ℝ) ^ (-δ) * Real.log (2 * (N : ℝ)) ^ p)) :
    IsMetricPoissonian a :=
  isMetricPoissonian_of_ae_Icc fun a₀ b₀ ha₀ hab ↦
    ae_hasPoissonianPairCorrelation_Icc_of_mean_square_rpow hδ hp (hvar a₀ b₀ ha₀ hab)

end Real
