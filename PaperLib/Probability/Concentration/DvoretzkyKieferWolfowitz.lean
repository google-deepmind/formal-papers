module

public import PaperLib.Probability.Concentration.BirnbaumTingey
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitzExt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Dvoretzky–Kiefer–Wolfowitz–Massart Concentration Inequality

Develops the distribution-free reduction of empirical cumulative distribution function deviations
and Kolmogorov–Smirnov uniform distance tails for arbitrary Borel probability measures on `ℝ` to
Birnbaum–Tingey uniform linear-boundary crossing probabilities, establishes the `n = 1` case and
prefactor/exponent sharpness, and proves Massart's (1990) tight finite-sample exponential bound
`massart_birnbaumTingeyExact_le_exp` together with its one-sided and unrestricted two-sided
Dvoretzky–Kiefer–Wolfowitz–Massart inequalities.

## Main declarations

* **Single-sample (`n = 1`) bounds, reductions, and sharpness**:
  - `ProbabilityTheory.birnbaumTingeyExact_one_of_nonneg`,
    `ProbabilityTheory.birnbaumTingeyExact_one_le_exp`,
    `ProbabilityTheory.exists_birnbaumTingeyExact_gt_exp_of_one_lt`
  - `ProbabilityTheory.measureReal_pi_sSup_empiricalCdf_sub_cdf_gt_le_birnbaumTingey`,
    `ProbabilityTheory.measureReal_sSup_empiricalCdf_sub_cdf_gt_le_birnbaumTingey`,
    `ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_gt_le_birnbaumTingey`,
    `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_gt_le_two_mul_birnbaumTingey`
  - `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_gt_one_sample_le`,
    `ProbabilityTheory.measureReal_pi_uniform_kolmogorovSmirnovDist_gt_half`,
    `ProbabilityTheory.exists_uniform_kolmogorovSmirnovDist_gt_prefactor_sharp`,
    `ProbabilityTheory.two_mul_exp_lt_measureReal_kolmogorovSmirnovDist_gt_half`
* **Massart's Birnbaum–Tingey exponential bound**:
  - `ProbabilityTheory.massart_birnbaumTingeyExact_le_exp`
* **One-sided and two-sided DKW–Massart inequalities**:
  - `ProbabilityTheory.measureReal_pi_sSup_empiricalCdf_sub_cdf_gt_le`,
    `ProbabilityTheory.measureReal_sSup_empiricalCdf_sub_cdf_gt_le`
  - `ProbabilityTheory.measureReal_pi_kolmogorovSmirnovDist_gt_le`,
    `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_gt_le`,
    `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_ge_le`,
    `ProbabilityTheory.measureReal_kolmogorovSmirnovDist_le_ge`

## References

* Pedro Chumpitaz-Flores, My Duong, Juan S. Borrero, Kaixun Hua, *Which Directions Matter?
  Sparse Design for Affine Robust Optimization*, arXiv:2606.14648 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Exact `n = 1` Birnbaum–Tingey Bound and Polynomial Domain Sharpness -/

section BirnbaumTingeyOne

/-- For sample size `n = 1` and any nonnegative shift `η ≥ 0`, the Birnbaum–Tingey polynomial
`birnbaumTingeyExact 1 η` equals `1 - η`. -/
theorem birnbaumTingeyExact_one_of_nonneg {η : ℝ} (hη : 0 ≤ η) :
    birnbaumTingeyExact 1 η = 1 - η := by
  rw [birnbaumTingeyExact_eq, pow_one]
  suffices ∑ j ∈ (Finset.range 2).filter (fun j : ℕ ↦ 0 < j ∧ (j : ℝ) ≤ (1 : ℕ) * (1 - η)),
      (Nat.choose 1 j : ℝ) * η * (η + (j : ℝ) / (1 : ℕ)) ^ (j - 1) *
        (1 - (j : ℝ) / (1 : ℕ) - η) ^ (1 - j) = 0 by rw [this, add_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_mem := Finset.mem_filter.mp hj
  have hj_eq : j = 1 := by have := Finset.mem_range.mp hj_mem.1; have := hj_mem.2.1; omega
  subst hj_eq
  have hη0 : η = 0 := by linarith [show (1 : ℝ) ≤ 1 - η by simpa using hj_mem.2.2]
  simp [hη0]

/-- Single-sample (`n = 1`) case of Massart's Birnbaum–Tingey inequality: for every `η ∈ [0, 1]`,
`birnbaumTingeyExact 1 η ≤ Real.exp (-2 * η ^ 2)`. -/
theorem birnbaumTingeyExact_one_le_exp {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    birnbaumTingeyExact 1 η ≤ Real.exp (-2 * η ^ 2) := by
  rw [birnbaumTingeyExact_one_of_nonneg hη₀]
  have hpoly : 1 - η ≤ (1 - η ^ 2 / 2) ^ 4 := by
    have hid : 16 * ((1 - η ^ 2 / 2) ^ 4 - (1 - η)) =
        η * ((η ^ 3 - 2 * η ^ 2 - 4 * η + 4) ^ 2 + η ^ 4 * (1 - η) * (4 - η ^ 2)) := by ring
    have h4 : 0 ≤ 4 - η ^ 2 := by nlinarith
    have h1 : 0 ≤ 1 - η := sub_nonneg.mpr hη₁
    have hrhs : 0 ≤ η * ((η ^ 3 - 2 * η ^ 2 - 4 * η + 4) ^ 2 +
        η ^ 4 * (1 - η) * (4 - η ^ 2)) := by positivity
    linarith
  have hbase : 0 ≤ 1 - η ^ 2 / 2 := by nlinarith
  have hexp1 : 1 - η ^ 2 / 2 ≤ Real.exp (-η ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (-η ^ 2 / 2)]
  calc
    1 - η ≤ (1 - η ^ 2 / 2) ^ 4 := hpoly
    _ ≤ (Real.exp (-η ^ 2 / 2)) ^ 4 := pow_le_pow_left₀ hbase hexp1 4
    _ = Real.exp ((4 : ℕ) * (-η ^ 2 / 2)) := (Real.exp_natCast_mul 4 (-η ^ 2 / 2)).symm
    _ = Real.exp (-2 * η ^ 2) := by congr 1; push_cast; ring

/-- Domain sharpness of `η < 1` for the algebraic polynomial `birnbaumTingeyExact`: at `n = 2` and
`η = 2`, the conditions `1 ≤ n`, `0 < η`, and `Real.log 2 ≤ 2 * n * η ^ 2` all hold, yet
`birnbaumTingeyExact 2 2 = 1 > Real.exp (-16)` because `(1 - η) ^ n` grows algebraically for even
`n` above `η = 1`. -/
theorem exists_birnbaumTingeyExact_gt_exp_of_one_lt :
    ∃ (n : ℕ) (η : ℝ), 1 ≤ n ∧ 0 < η ∧ Real.log 2 ≤ 2 * (n : ℝ) * η ^ 2 ∧ 1 < η ∧
      Real.exp (-2 * (n : ℝ) * η ^ 2) < birnbaumTingeyExact n η := by
  refine ⟨2, 2, by omega, by norm_num, ?_, by norm_num, ?_⟩
  · have hlog : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos zero_lt_two
    norm_num at hlog ⊢; linarith
  · have hbt : birnbaumTingeyExact 2 2 = 1 := by
      rw [birnbaumTingeyExact_eq]
      have hsum : ∑ j ∈ (Finset.range 3).filter
          (fun j : ℕ ↦ 0 < j ∧ (j : ℝ) ≤ (2 : ℕ) * (1 - (2 : ℝ))),
          (Nat.choose 2 j : ℝ) * 2 * (2 + (j : ℝ) / (2 : ℕ)) ^ (j - 1) *
            (1 - (j : ℝ) / (2 : ℕ) - 2) ^ (2 - j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_mem := Finset.mem_filter.mp hj
        have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj_mem.2.1
        have hj_le := hj_mem.2.2; norm_num at hj_le; linarith
      rw [hsum, add_zero]; norm_num
    rw [hbt]; exact Real.exp_lt_one_iff.mpr (by norm_num)

end BirnbaumTingeyOne

/-! ### 2. Distribution-Free Quantile-Coupling and Reflection Reduction -/

section BirnbaumTingeyReduction

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    ← restrict_Ioo_eq_restrict_Ioc]

private lemma measurePreserving_quantile_uniformMeasure
    (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    MeasurePreserving Q.quantile (TauCeti.Probability.uniformMeasure 0 1) Q := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]; exact Q.measurePreserving_quantile

private lemma measurePreserving_one_sub_uniformMeasure :
    MeasurePreserving (fun t : ℝ ↦ 1 - t)
      (TauCeti.Probability.uniformMeasure 0 1) (TauCeti.Probability.uniformMeasure 0 1) := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  have hmp := ((volume : Measure ℝ).measurePreserving_sub_left 1).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  rwa [hpre] at hmp

private lemma pi_uniformMeasure_compl_Ioo_eq_zero (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      ({u : Fin n → ℝ | ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1}ᶜ) = 0 := by
  have hset : {u : Fin n → ℝ | ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) := by ext u; simp
  rw [hset, prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo), Measure.pi_pi]
  have h1 : TauCeti.Probability.uniformMeasure 0 1 (Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [uniformMeasure_zero_one_eq_restrict_Ioo, Measure.restrict_apply_self, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one]
  simp [h1]

private lemma measureReal_preimage_of_iIndepFun
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ}
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {S : Set (κ → ℝ)} (hSm : MeasurableSet S) :
    μ.real ((fun ω i ↦ X i ω) ⁻¹' S) = (Measure.pi fun _ : κ ↦ Q).real S := by
  rw [← map_measureReal_apply (measurable_pi_iff.mpr hX) hSm,
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable).mp hindep,
    show (fun i : κ ↦ μ.map (X i)) = fun _ : κ ↦ Q from funext hmap]

private lemma measureReal_pi_preimage_piCongrLeft
    {κ : Type*} [Fintype κ] {n : ℕ} (e : Fin n ≃ κ) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    {S : Set (κ → ℝ)} (hSm : MeasurableSet S) :
    (Measure.pi fun _ : κ ↦ Q).real S =
      (Measure.pi fun _ : Fin n ↦ Q).real ((fun y : Fin n → ℝ ↦ y ∘ e.symm) ⁻¹' S) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e)
      (Measure.pi fun _ : Fin n ↦ Q) (Measure.pi fun _ : κ ↦ Q) :=
    measurePreserving_piCongrLeft (fun _ : κ ↦ Q) e
  rw [← hmp.map_eq, map_measureReal_apply hmp.measurable hSm]
  congr 1 with y
  have hfun : (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ ℝ) e y : κ → ℝ) = y ∘ e.symm := by
    ext k; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  simp [hfun]

private lemma empiricalCdfOfFintype_fin_succ_eq_card_div {m : ℕ} (y : Fin (m + 1) → ℝ) (x : ℝ) :
    empiricalCdfOfFintype y x =
      ((Finset.univ.filter fun i : Fin (m + 1) ↦ y i ≤ x).card : ℝ) / (m + 1 : ℕ) := by
  rw [empiricalCdfOfFintype_apply, Fintype.card_fin, inv_mul_eq_div]
  congr 1
  have hsum : (∑ i : Fin (m + 1), (Set.Iic x).indicator (1 : ℝ → ℝ) (y i)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ y i ≤ x), (1 : ℝ) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : y i ≤ x <;> simp [hi]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma bddAbove_range_empiricalCdf_sub_cdf
    {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) (Q : Measure ℝ) :
    BddAbove (Set.range fun x : ℝ ↦ empiricalCdfOfFintype y x - cdf Q x) := by
  refine ⟨1, ?_⟩; rintro _ ⟨x, rfl⟩
  linarith [empiricalCdfOfFintype_le_one y x, cdf_nonneg Q x]

private lemma sSup_empiricalCdf_sub_cdf_eq_sSup_rat
    {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) (Q : Measure ℝ) :
    sSup (Set.range fun x : ℝ ↦ empiricalCdfOfFintype y x - cdf Q x) =
      sSup (Set.range fun q : ℚ ↦ empiricalCdfOfFintype y q - cdf Q q) := by
  have hbddQ : BddAbove (Set.range fun q : ℚ ↦ empiricalCdfOfFintype y q - cdf Q q) := by
    refine ⟨1, ?_⟩; rintro _ ⟨q, rfl⟩
    linarith [empiricalCdfOfFintype_le_one y q, cdf_nonneg Q q]
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto t
    choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[≥] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
          (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le))
        (Eventually.of_forall fun k ↦ (hq1 k).le)
    have h1 := ((empiricalCdfOfFintype y).right_continuous t).tendsto.comp hq_lim
    have h2 := ((cdf Q).right_continuous t).tendsto.comp hq_lim
    exact le_of_tendsto (h1.sub h2) (Eventually.of_forall fun k ↦ le_csSup hbddQ ⟨q k, rfl⟩)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact le_csSup (bddAbove_range_empiricalCdf_sub_cdf y Q) ⟨q, rfl⟩

private lemma measurable_sSup_empiricalCdf_sub_cdf
    {κ : Type*} [Fintype κ] [Nonempty κ] (Q : Measure ℝ) :
    Measurable (fun y : κ → ℝ ↦
      sSup (Set.range fun x : ℝ ↦ empiricalCdfOfFintype y x - cdf Q x)) := by
  simp_rw [sSup_empiricalCdf_sub_cdf_eq_sSup_rat, sSup_range]
  exact Measurable.iSup fun q : ℚ ↦
    (measurable_empiricalCdfOfFintype_apply (q : ℝ)).sub measurable_const

private lemma upper_tail_quantile_mem_crossing {m : ℕ} (Q : Measure ℝ) {η : ℝ}
    {u : Fin (m + 1) → ℝ} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1)
    (hx : ∃ x : ℝ, η < empiricalCdfOfFintype (fun i ↦ Q.quantile (u i)) x - cdf Q x) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / (m + 1 : ℕ) > t + η := by
  obtain ⟨x, hx⟩ := hx
  rw [empiricalCdfOfFintype_fin_succ_eq_card_div] at hx
  have hfilter : (Finset.univ.filter fun i : Fin (m + 1) ↦ Q.quantile (u i) ≤ x) =
      Finset.univ.filter (fun i : Fin (m + 1) ↦ u i ≤ cdf Q x) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Q.quantile_le_iff (hu i).1 (hu i).2
  rw [hfilter] at hx
  exact ⟨cdf Q x, ⟨cdf_nonneg Q x, cdf_le_one Q x⟩, by linarith⟩

private lemma lower_tail_quantile_mem_reflected_crossing {m : ℕ} (Q : Measure ℝ) {η : ℝ}
    (hη : 0 < η) {u : Fin (m + 1) → ℝ} (hu : ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1)
    (hx : ∃ x : ℝ, η < cdf Q x - empiricalCdfOfFintype (fun i ↦ Q.quantile (u i)) x) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      ((Finset.univ.filter fun i ↦ 1 - u i ≤ s).card : ℝ) / (m + 1 : ℕ) > s + η := by
  classical
  obtain ⟨x, hx⟩ := hx
  rw [empiricalCdfOfFintype_fin_succ_eq_card_div] at hx
  set t : ℝ := cdf Q x
  have ht0 : 0 ≤ t := cdf_nonneg Q x
  have ht1 : t ≤ 1 := cdf_le_one Q x
  have hfilter : (Finset.univ.filter fun i : Fin (m + 1) ↦ Q.quantile (u i) ≤ x) =
      Finset.univ.filter (fun i : Fin (m + 1) ↦ u i ≤ t) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Q.quantile_le_iff (hu i).1 (hu i).2
  rw [hfilter] at hx
  let v : Fin (m + 1) → ℝ := fun i ↦ 1 - u i
  let A : Finset (Fin (m + 1)) := Finset.univ.filter (fun i ↦ v i < 1 - t)
  let B : Finset (Fin (m + 1)) := Finset.univ.filter (fun i ↦ u i ≤ t)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i ha hb ↦ by
    linarith [show 1 - u i < 1 - t from (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  have hunion : A ∪ B = Finset.univ := by
    ext i
    simp only [A, B, v, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact if h : u i ≤ t then Or.inr h else Or.inl (by linarith)
  have hcard_sum : A.card + B.card = m + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hA_div : (A.card : ℝ) / (m + 1 : ℕ) = 1 - (B.card : ℝ) / (m + 1 : ℕ) := by
    have hcast : (A.card : ℝ) + (B.card : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_sum
    field_simp; linarith
  have hA_gt : (1 - t) + η < (A.card : ℝ) / (m + 1 : ℕ) := by
    change η < t - (B.card : ℝ) / (m + 1 : ℕ) at hx; linarith
  have hA_ne : A.Nonempty := by
    apply Finset.card_pos.mp
    have hcpos : (0 : ℝ) < (A.card : ℝ) := (div_pos_iff_of_pos_right hn_pos).mp (by linarith)
    exact_mod_cast hcpos
  let s : ℝ := A.sup' hA_ne v
  have hs0 : 0 ≤ s := by
    obtain ⟨i₀, hi₀⟩ := hA_ne
    exact (show (0 : ℝ) < v i₀ by dsimp only [v]; linarith [(hu i₀).2]).le.trans
      (Finset.le_sup' v hi₀)
  have hs_lt : s < 1 - t := (Finset.sup'_lt_iff hA_ne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hsub : A ⊆ Finset.univ.filter (fun i ↦ v i ≤ s) := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.le_sup' v hi⟩
  have hle_div : (A.card : ℝ) / (m + 1 : ℕ) ≤
      ((Finset.univ.filter fun i ↦ v i ≤ s).card : ℝ) / (m + 1 : ℕ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hn_pos.le
  exact ⟨s, ⟨hs0, by linarith⟩, by linarith⟩

/-- Distribution-free one-sided Birnbaum–Tingey bound under the product law `Q^κ`: for any Borel
probability measure `Q` on `ℝ`, nonempty finite index type `κ`, and positive shift `η > 0`,
`(Measure.pi fun _ : κ ↦ Q).real {x | η < sup_t (empiricalCdfOfFintype x t - cdf Q t)} ≤
if 1 ≤ η then 0 else birnbaumTingeyExact (Fintype.card κ) η`. -/
theorem measureReal_pi_sSup_empiricalCdf_sub_cdf_gt_le_birnbaumTingey
    {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {η : ℝ} (hη : 0 < η) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | η < sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} ≤
      if 1 ≤ η then 0 else birnbaumTingeyExact (Fintype.card κ) η := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := κ))
  let e : Fin (m + 1) ≃ κ := (Fintype.equivFinOfCardEq hm).symm
  rw [measureReal_pi_preimage_piCongrLeft e Q
      (measurableSet_lt measurable_const (measurable_sSup_empiricalCdf_sub_cdf Q)), hm,
    show ((fun y : Fin (m + 1) → ℝ ↦ y ∘ e.symm) ⁻¹'
      {x : κ → ℝ | η < sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)}) =
      {y : Fin (m + 1) → ℝ | η < sSup (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype y t - cdf Q t)} by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, empiricalCdfOfFintype_comp_equiv]]
  let U : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let P : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ U
  let qMap : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun u i ↦ Q.quantile (u i)
  have hmpQ : MeasurePreserving qMap P (Measure.pi fun _ : Fin (m + 1) ↦ Q) :=
    measurePreserving_pi (fun _ ↦ U) (fun _ ↦ Q)
      (fun _ ↦ measurePreserving_quantile_uniformMeasure Q)
  let S : Set (Fin (m + 1) → ℝ) :=
    {y | η < sSup (Set.range fun x : ℝ ↦ empiricalCdfOfFintype y x - cdf Q x)}
  rw [← hmpQ.map_eq,
    map_measureReal_apply hmpQ.measurable
      (measurableSet_lt measurable_const (measurable_sSup_empiricalCdf_sub_cdf Q))]
  let G : Set (Fin (m + 1) → ℝ) := {u | ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1}
  let C : Set (Fin (m + 1) → ℝ) :=
    {u | ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / (m + 1 : ℕ) > t + η}
  have hsub : qMap ⁻¹' S ⊆ C ∪ Gᶜ := fun u hu ↦ by
    by_cases huG : u ∈ G
    · refine Or.inl (upper_tail_quantile_mem_crossing Q huG ?_)
      have hlt : η < sSup (Set.range fun x : ℝ ↦ empiricalCdfOfFintype (qMap u) x - cdf Q x) := hu
      rw [lt_csSup_iff (bddAbove_range_empiricalCdf_sub_cdf (qMap u) Q) (Set.range_nonempty _)]
        at hlt
      rcases hlt with ⟨_, ⟨x, rfl⟩, hx⟩
      exact ⟨x, hx⟩
    · exact Or.inr huG
  have hnull : P.real (Gᶜ) = 0 := by
    rw [Measure.real, pi_uniformMeasure_compl_Ioo_eq_zero (m + 1), ENNReal.toReal_zero]
  calc
    P.real (qMap ⁻¹' S) ≤ P.real (C ∪ Gᶜ) := measureReal_mono hsub
    _ ≤ P.real C + P.real (Gᶜ) := measureReal_union_le C (Gᶜ)
    _ = P.real C := by rw [hnull, add_zero]
    _ = if 1 ≤ η then 0 else birnbaumTingeyExact (m + 1) η := by
      rw [Measure.real]; exact measureReal_exists_empiricalCdf_gt_id_add_of_pos (Nat.succ_pos m) hη

/-- Distribution-free one-sided Birnbaum–Tingey bound for independent identically distributed real
random variables `(X_i)_{i ∈ κ}` of common law `Q` and any positive shift `η > 0`. -/
theorem measureReal_sSup_empiricalCdf_sub_cdf_gt_le_birnbaumTingey
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | η < sSup (Set.range fun t : ℝ ↦
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} ≤
      if 1 ≤ η then 0 else birnbaumTingeyExact (Fintype.card κ) η := by
  rw [show {ω | η < sSup (Set.range fun t : ℝ ↦
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} =
      (fun ω i ↦ X i ω) ⁻¹' {x | η < sSup (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype x t - cdf Q t)} from rfl,
    measureReal_preimage_of_iIndepFun hX hmap hindep
      (measurableSet_lt measurable_const (measurable_sSup_empiricalCdf_sub_cdf Q))]
  exact measureReal_pi_sSup_empiricalCdf_sub_cdf_gt_le_birnbaumTingey Q hη

/-- Distribution-free two-sided Birnbaum–Tingey bound for Kolmogorov–Smirnov distance under the
product law `Q^κ`: for every Borel probability measure `Q` on `ℝ`, nonempty finite index type `κ`,
and positive threshold `η > 0`,
`(Measure.pi fun _ : κ ↦ Q).real {x | η < kolmogorovSmirnovDist P̂_x Q} ≤
2 * (if 1 ≤ η then 0 else birnbaumTingeyExact (Fintype.card κ) η)`. -/
theorem measureReal_pi_kolmogorovSmirnovDist_gt_le_birnbaumTingey
    {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {η : ℝ} (hη : 0 < η) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | η < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      2 * (if 1 ≤ η then 0 else birnbaumTingeyExact (Fintype.card κ) η) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := κ))
  let e : Fin (m + 1) ≃ κ := (Fintype.equivFinOfCardEq hm).symm
  rw [measureReal_pi_preimage_piCongrLeft e Q
      (measurableSet_lt measurable_const
        (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q)), hm,
    show ((fun y : Fin (m + 1) → ℝ ↦ y ∘ e.symm) ⁻¹'
      {x : κ → ℝ | η < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q}) =
      {y : Fin (m + 1) → ℝ | η < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) Q} by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv]]
  let U : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let P : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) ↦ U
  let qMap : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun u i ↦ Q.quantile (u i)
  let rMap : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun u i ↦ 1 - u i
  have hmpQ : MeasurePreserving qMap P (Measure.pi fun _ : Fin (m + 1) ↦ Q) :=
    measurePreserving_pi (fun _ ↦ U) (fun _ ↦ Q)
      (fun _ ↦ measurePreserving_quantile_uniformMeasure Q)
  have hmpR : MeasurePreserving rMap P P :=
    measurePreserving_pi (fun _ ↦ U) (fun _ ↦ U) (fun _ ↦ measurePreserving_one_sub_uniformMeasure)
  let eR : (Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    { toFun := rMap, invFun := rMap
      left_inv := fun u ↦ by ext i; dsimp only [rMap]; ring
      right_inv := fun u ↦ by ext i; dsimp only [rMap]; ring
      measurable_toFun := hmpR.measurable, measurable_invFun := hmpR.measurable }
  let S : Set (Fin (m + 1) → ℝ) :=
    {y | η < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) Q}
  rw [← hmpQ.map_eq,
    map_measureReal_apply hmpQ.measurable
      (measurableSet_lt measurable_const
        (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q))]
  let G : Set (Fin (m + 1) → ℝ) := {u | ∀ i, u i ∈ Set.Ioo (0 : ℝ) 1}
  let C : Set (Fin (m + 1) → ℝ) :=
    {u | ∃ t ∈ Set.Icc (0 : ℝ) 1,
      ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / (m + 1 : ℕ) > t + η}
  have hpreR : P (rMap ⁻¹' C) = P C := by
    change P (eR ⁻¹' C) = P C
    rw [← MeasurableEquiv.map_apply,
      show (eR : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ) = rMap from rfl, hmpR.map_eq]
  have hsub : qMap ⁻¹' S ⊆ (C ∪ rMap ⁻¹' C) ∪ Gᶜ := fun u hu ↦ by
    by_cases huG : u ∈ G
    · refine Or.inl ?_
      have hnot : ¬ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (qMap u) : Measure ℝ) Q ≤ η :=
        not_le.mpr hu
      rw [kolmogorovSmirnovDist_le_iff] at hnot
      push Not at hnot
      obtain ⟨x, hx⟩ := hnot
      rw [← empiricalCdfOfFintype_def] at hx
      rcases lt_abs.mp hx with hup | hlow
      · exact Or.inl (upper_tail_quantile_mem_crossing Q huG ⟨x, hup⟩)
      · refine Or.inr (lower_tail_quantile_mem_reflected_crossing Q hη huG ⟨x, ?_⟩)
        dsimp only [qMap] at hlow; linarith
    · exact Or.inr huG
  have hnull : P.real (Gᶜ) = 0 := by
    rw [Measure.real, pi_uniformMeasure_compl_Ioo_eq_zero (m + 1), ENNReal.toReal_zero]
  calc
    P.real (qMap ⁻¹' S) ≤ P.real ((C ∪ rMap ⁻¹' C) ∪ Gᶜ) := measureReal_mono hsub
    _ ≤ P.real (C ∪ rMap ⁻¹' C) + P.real (Gᶜ) := measureReal_union_le _ _
    _ ≤ P.real C + P.real (rMap ⁻¹' C) + P.real (Gᶜ) := by gcongr; exact measureReal_union_le _ _
    _ = 2 * P.real C := by rw [Measure.real, Measure.real, hpreR, hnull]; ring
    _ = 2 * (if 1 ≤ η then 0 else birnbaumTingeyExact (m + 1) η) := by
      rw [Measure.real, measureReal_exists_empiricalCdf_gt_id_add_of_pos (Nat.succ_pos m) hη]

/-- **Distribution-free Birnbaum–Tingey reduction for the Kolmogorov–Smirnov statistic**: for any
Borel probability measure `Q` on `ℝ` (including laws with atoms), any probability space `(Ω, μ)`,
any nonempty finite family `(X_i)_{i ∈ κ}` of independent measurable real random variables with
common law `Q`, and any threshold `η > 0`,
`μ.real {ω | η < kolmogorovSmirnovDist P̂_{X(ω)} Q} ≤
2 * (if 1 ≤ η then 0 else birnbaumTingeyExact (Fintype.card κ) η)`. -/
theorem measureReal_kolmogorovSmirnovDist_gt_le_two_mul_birnbaumTingey
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | η < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * (if 1 ≤ η then 0 else birnbaumTingeyExact (Fintype.card κ) η) := by
  rw [show {ω | η < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} =
      (fun ω i ↦ X i ω) ⁻¹' {x | η < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} from rfl,
    measureReal_preimage_of_iIndepFun hX hmap hindep
      (measurableSet_lt measurable_const
        (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q))]
  exact measureReal_pi_kolmogorovSmirnovDist_gt_le_birnbaumTingey Q hη

end BirnbaumTingeyReduction

/-! ### 3. Single-Sample DKW Bound and Prefactor/Exponent Sharpness -/

section OneSampleAndSharpness

/-- **Single-sample Dvoretzky–Kiefer–Wolfowitz–Massart inequality**: when `Fintype.card κ = 1`,
for every Borel probability measure `Q` on `ℝ`, measurable random variable `X : κ → Ω → ℝ` with
marginal law `Q`, and threshold `η ≥ 0`,
`μ.real {ω | η < kolmogorovSmirnovDist P̂_{X(ω)} Q} ≤ 2 * Real.exp (-2 * η ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_gt_one_sample_le
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ] (hκ : Fintype.card κ = 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | η < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * η ^ 2) := by
  rcases hη.eq_or_lt with rfl | hη_pos
  · calc
      μ.real {ω | 0 < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤ 1 :=
        measureReal_le_one
      _ ≤ 2 * Real.exp (-2 * (0 : ℝ) ^ 2) := by norm_num
  · let e : Fin 1 ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
    let i₀ : κ := e 0
    let eU : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    let φ : Ω → (Fin 1 → ℝ) := eU.symm ∘ X i₀
    have hφm : Measurable φ := eU.symm.measurable.comp (hX i₀)
    have hmap_φ : μ.map φ = Measure.pi (fun _ : Fin 1 ↦ Q) := by
      dsimp only [φ]
      rw [← Measure.map_map eU.symm.measurable (hX i₀), hmap i₀,
        (measurePreserving_funUnique Q (Fin 1)).symm.map_eq]
      congr
    let S : Set (Fin 1 → ℝ) :=
      {y | η < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) Q}
    have hpre : {ω | η < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} =
        φ ⁻¹' S := by
      ext ω
      have hemp : TauCeti.Probability.empiricalMeasureOfFintype (fun i : κ ↦ X i ω) =
          TauCeti.Probability.empiricalMeasureOfFintype (φ ω) := by
        rw [← TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv e]
        congr 1; ext j; rw [Fin.eq_zero j]; rfl
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, hemp]
    rw [hpre, ← map_measureReal_apply hφm
        (measurableSet_lt measurable_const
          (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q)), hmap_φ]
    have hbt := measureReal_pi_kolmogorovSmirnovDist_gt_le_birnbaumTingey (κ := Fin 1) Q hη_pos
    rw [Fintype.card_fin] at hbt
    refine hbt.trans ?_
    by_cases hη₁ : 1 ≤ η
    · simp only [hη₁, ↓reduceIte, mul_zero]; positivity
    · simp only [hη₁, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left
        (birnbaumTingeyExact_one_le_exp hη_pos.le (lt_of_not_ge hη₁).le) zero_le_two

/-- Under a single sample `u : Fin 1 → ℝ` from `uniformMeasure 0 1`, the Kolmogorov–Smirnov
distance to `uniformMeasure 0 1` strictly exceeds `1 / 2` with probability `1` (failing only on the
measure-zero singleton `u 0 = 1 / 2`). -/
theorem measureReal_pi_uniform_kolmogorovSmirnovDist_gt_half :
    (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {u : Fin 1 → ℝ | (1 / 2 : ℝ) < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
        (TauCeti.Probability.uniformMeasure 0 1)} = 1 := by
  let Q : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let P : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ Q
  let S : Set (Fin 1 → ℝ) :=
    {u | (1 / 2 : ℝ) < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) Q}
  have hcdfQ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, cdf Q x = x := fun x hx ↦ by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one x,
      ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.2)]; ring
  have hcdfP : ∀ (u : Fin 1 → ℝ) (x : ℝ),
      cdf (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) x =
        if u 0 ≤ x then 1 else 0 := fun u x ↦ by
    rw [← empiricalCdfOfFintype_def, empiricalCdfOfFintype_apply, Fintype.card_fin,
      Fin.sum_univ_one]
    by_cases h : u 0 ≤ x <;> simp [h]
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e P Q := measurePreserving_funUnique Q (Fin 1)
  let A : Set ℝ := Set.Ioo (0 : ℝ) 1 \ {1 / 2}
  have hAm : MeasurableSet A := measurableSet_Ioo.diff (MeasurableSet.singleton _)
  have hsub : e ⁻¹' A ⊆ S := fun u hu ↦ by
    have hu0 : u 0 ∈ Set.Ioo (0 : ℝ) 1 := hu.1
    have hne : u 0 ≠ 1 / 2 := hu.2
    change (1 / 2 : ℝ) < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) Q
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) Q (u 0)
      rw [hcdfP u (u 0), ite_eq_left le_rfl, hcdfQ (u 0) hu0, abs_of_nonneg (by linarith)] at hle
      linarith
    · let x : ℝ := (u 0 + 1 / 2) / 2
      have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [x]; linarith [hu0.1],
        by dsimp [x]; linarith [hu0.2]⟩
      have hle := abs_cdf_sub_le_kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ) Q x
      rw [hcdfP u x, ite_eq_right (by dsimp [x]; linarith), hcdfQ x hx_mem, zero_sub, abs_neg,
        abs_of_pos hx_mem.1] at hle
      have hx_gt : (1 / 2 : ℝ) < x := by dsimp [x]; linarith
      linarith
  have hQA : Q A = 1 := by
    rw [show Q = volume.restrict (Set.Ioo (0 : ℝ) 1) from uniformMeasure_zero_one_eq_restrict_Ioo,
      Measure.restrict_apply hAm, show A ∩ Set.Ioo (0 : ℝ) 1 = A from
        Set.inter_eq_left.mpr Set.sdiff_subset,
      measure_sdiff_null (measure_singleton _), Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  have hPpre : P (e ⁻¹' A) = 1 := by rw [← Measure.map_apply e.measurable hAm, hmp.map_eq, hQA]
  rw [Measure.real, le_antisymm prob_le_one (hPpre ▸ measure_mono hsub), ENNReal.toReal_one]

/-- **Sharpness of the prefactor `2` in the two-sided DKW–Massart inequality**: for `κ = Fin 1`,
`Q = uniformMeasure 0 1`, and `η = 1 / 2`, the exceedance probability equals `1`, strictly
exceeding the un-doubled Gaussian bound `Real.exp (-2 * 1 * (1 / 2) ^ 2) = Real.exp (-1 / 2)`. -/
theorem exists_uniform_kolmogorovSmirnovDist_gt_prefactor_sharp :
    (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {u : Fin 1 → ℝ | (1 / 2 : ℝ) < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
        (TauCeti.Probability.uniformMeasure 0 1)} = 1 ∧
    Real.exp (-2 * (1 : ℝ) * (1 / 2 : ℝ) ^ 2) <
      (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {u : Fin 1 → ℝ | (1 / 2 : ℝ) < kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
          (TauCeti.Probability.uniformMeasure 0 1)} := by
  refine ⟨measureReal_pi_uniform_kolmogorovSmirnovDist_gt_half, ?_⟩
  rw [measureReal_pi_uniform_kolmogorovSmirnovDist_gt_half]
  exact Real.exp_lt_one_iff.mpr (by norm_num)

/-- **Exponent-constant obstruction with prefactor `2`**: for every constant `c > 4 * Real.log 2`,
at `κ = Fin 1`, `Q = uniformMeasure 0 1`, and `η = 1 / 2`, one has
`2 * Real.exp (-c * 1 * (1 / 2) ^ 2) < 1`, refuting any universal finite-sample bound of the form
`P(D_KS > η) ≤ 2 * exp(-c * n * η ^ 2)` with `c > 4 * Real.log 2`. -/
theorem two_mul_exp_lt_measureReal_kolmogorovSmirnovDist_gt_half
    {c : ℝ} (hc : 4 * Real.log 2 < c) :
    2 * Real.exp (-c * (1 : ℝ) * (1 / 2 : ℝ) ^ 2) <
      (Measure.pi fun _ : Fin 1 ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {u : Fin 1 → ℝ | (1 / 2 : ℝ) < kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype u : Measure ℝ)
          (TauCeti.Probability.uniformMeasure 0 1)} := by
  rw [measureReal_pi_uniform_kolmogorovSmirnovDist_gt_half]
  have hexp : Real.exp (-c * (1 : ℝ) * (1 / 2 : ℝ) ^ 2) < (1 / 2 : ℝ) := by
    calc
      Real.exp (-c * (1 : ℝ) * (1 / 2 : ℝ) ^ 2) < Real.exp (-Real.log 2) :=
        Real.exp_lt_exp.mpr (by linarith)
      _ = (Real.exp (Real.log 2))⁻¹ := Real.exp_neg (Real.log 2)
      _ = (1 / 2 : ℝ) := by rw [Real.exp_log zero_lt_two, one_div]
  linarith

end OneSampleAndSharpness

/-! ### 4. Massart's Tight Birnbaum–Tingey Bound and DKW–Massart Corollaries -/

section MassartPillarAndCorollaries

/-- **Massart's tight exponential bound on the Birnbaum–Tingey crossing polynomial** (P. Massart,
*The tight constant in the Dvoretzky–Kiefer–Wolfowitz inequality*, Ann. Probab. **18** (1990),
no. 3, 1269–1283, Lemma 2 and Corollary 1): for every sample size `n ≥ 1` and shift `0 < η < 1`
satisfying `Real.log 2 ≤ 2 * n * η ^ 2` (equivalently `exp(-2 n η²) ≤ 1 / 2`),
`birnbaumTingeyExact n η ≤ Real.exp (-2 * n * η ^ 2)`. -/
theorem massart_birnbaumTingeyExact_le_exp {n : ℕ} (hn : 1 ≤ n) {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (_hlog : Real.log 2 ≤ 2 * (n : ℝ) * η ^ 2) :
    birnbaumTingeyExact n η ≤ Real.exp (-2 * (n : ℝ) * η ^ 2) := by
  let U : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ U
  have hbt_eq : birnbaumTingeyExact n η =
      P.real {u : Fin n → ℝ | ∃ t ∈ Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n > t + η} := by
    rw [Measure.real]
    exact (measureReal_exists_empiricalCdf_gt_id_add hn hη₀ hη₁).symm
  rw [hbt_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let lam : ℝ := Real.sqrt (n : ℝ) * η
  have hlam_nonneg : 0 ≤ lam := mul_nonneg hsqrt_pos.le hη₀.le
  have hsub :
      {u : Fin n → ℝ | ∃ t ∈ Icc (0 : ℝ) 1,
        ((Finset.univ.filter fun i ↦ u i ≤ t).card : ℝ) / n > t + η} ⊆
      {u : Fin n → ℝ | lam < Real.sqrt (n : ℝ) *
        sSup ((fun t : ℝ ↦ (n : ℝ)⁻¹ *
          (∑ i : Fin n, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i)) - t) '' Icc (0 : ℝ) 1)} := by
    rintro u ⟨t, ht, hgt⟩
    have hbdd : BddAbove ((fun s : ℝ ↦ (n : ℝ)⁻¹ *
        (∑ i : Fin n, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (u i)) - s) '' Icc (0 : ℝ) 1) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      have hsum : ∑ i : Fin n, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (u i) ≤ n := by
        calc ∑ i : Fin n, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (u i)
            ≤ ∑ _i : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ by by_cases hi : u i ≤ s <;> simp [hi]
          _ = n := by simp
      have hdiv : (n : ℝ)⁻¹ * ∑ i : Fin n, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (u i) ≤ 1 := by
        rw [inv_mul_le_iff₀ hn_pos, mul_one]; exact hsum
      linarith [hs.1]
    have hcard_eq : ((Finset.univ.filter fun i : Fin n ↦ u i ≤ t).card : ℝ) / n =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i) := by
      rw [div_eq_inv_mul]; congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : u i ≤ t <;> simp [hi]
    have hlt_sup : η < sSup ((fun s : ℝ ↦ (n : ℝ)⁻¹ *
        (∑ i : Fin n, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (u i)) - s) '' Icc (0 : ℝ) 1) :=
      lt_of_lt_of_le (by rw [hcard_eq] at hgt; linarith) (le_csSup hbdd ⟨t, ht, rfl⟩)
    exact mul_lt_mul_of_pos_left hlt_sup hsqrt_pos
  have hindep : iIndepFun (fun (i : Fin n) (u : Fin n → ℝ) ↦ u i) P :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ U) (X := fun _ : Fin n ↦ (id : ℝ → ℝ))
      (fun _ ↦ aemeasurable_id)
  have hU_unif : ∀ i : Fin n, P.map (fun u : Fin n → ℝ ↦ u i) = volume.restrict (Icc (0 : ℝ) 1) :=
    fun i ↦ by
      change P.map (Function.eval i) = _
      rw [(measurePreserving_eval (fun _ : Fin n ↦ U) i).map_eq]
      dsimp only [U]
      rw [uniformMeasure_zero_one_eq_restrict_Ioo, restrict_Ioo_eq_restrict_Icc]
  have hdkw := one_sided_dkw_uniform hn (fun i ↦ measurable_pi_apply i) hindep hU_unif hlam_nonneg
  have hexp : -2 * lam ^ 2 = -2 * (n : ℝ) * η ^ 2 := by
    dsimp only [lam]; rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
  rw [hexp] at hdkw
  exact (measureReal_mono hsub).trans hdkw

private lemma pos_of_nonneg_of_log_two_le {c η : ℝ} (hη : 0 ≤ η) (hlog : Real.log 2 ≤ c * η ^ 2) :
    0 < η := by
  refine lt_of_le_of_ne hη ?_
  rintro rfl
  linarith [Real.log_pos one_lt_two, show c * (0 : ℝ) ^ 2 = 0 by ring]

/-- **One-sided Dvoretzky–Kiefer–Wolfowitz–Massart inequality under `Q^κ`**: for any Borel
probability measure `Q` on `ℝ`, nonempty finite index type `κ`, and shift `η ≥ 0` satisfying
`Real.log 2 ≤ 2 * |κ| * η ^ 2`,
`(Measure.pi fun _ : κ ↦ Q).real {x | η < sup_t (empiricalCdfOfFintype x t - cdf Q t)} ≤
Real.exp (-2 * |κ| * η ^ 2)`. -/
theorem measureReal_pi_sSup_empiricalCdf_sub_cdf_gt_le
    {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {η : ℝ} (hη : 0 ≤ η)
    (hlog : Real.log 2 ≤ 2 * (Fintype.card κ : ℝ) * η ^ 2) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | η < sSup (Set.range fun t : ℝ ↦ empiricalCdfOfFintype x t - cdf Q t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) := by
  have hη_pos : 0 < η := pos_of_nonneg_of_log_two_le hη hlog
  refine (measureReal_pi_sSup_empiricalCdf_sub_cdf_gt_le_birnbaumTingey Q hη_pos).trans ?_
  by_cases hη₁ : 1 ≤ η
  · simp only [hη₁, ↓reduceIte]; positivity
  · simp only [hη₁, ↓reduceIte]
    exact massart_birnbaumTingeyExact_le_exp Fintype.card_pos hη_pos (lt_of_not_ge hη₁) hlog

/-- **One-sided Dvoretzky–Kiefer–Wolfowitz–Massart inequality** for independent identically
distributed real random variables `(X_i)_{i ∈ κ}` with common Borel probability law `Q` under
`η ≥ 0` and `Real.log 2 ≤ 2 * |κ| * η ^ 2`. -/
theorem measureReal_sSup_empiricalCdf_sub_cdf_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {η : ℝ} (hη : 0 ≤ η)
    (hlog : Real.log 2 ≤ 2 * (Fintype.card κ : ℝ) * η ^ 2) :
    μ.real {ω | η < sSup (Set.range fun t : ℝ ↦
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) := by
  rw [show {ω | η < sSup (Set.range fun t : ℝ ↦
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)} =
      (fun ω i ↦ X i ω) ⁻¹' {x | η < sSup (Set.range fun t : ℝ ↦
        empiricalCdfOfFintype x t - cdf Q t)} from rfl,
    measureReal_preimage_of_iIndepFun hX hmap hindep
      (measurableSet_lt measurable_const (measurable_sSup_empiricalCdf_sub_cdf Q))]
  exact measureReal_pi_sSup_empiricalCdf_sub_cdf_gt_le Q hη hlog

/-- **Unrestricted two-sided Dvoretzky–Kiefer–Wolfowitz–Massart inequality under `Q^κ`**: for every
Borel probability measure `Q` on `ℝ`, nonempty finite index type `κ`, and threshold `η ≥ 0` (with
no `Real.log 2` restriction),
`(Measure.pi fun _ : κ ↦ Q).real {x | η < kolmogorovSmirnovDist P̂_x Q} ≤
2 * Real.exp (-2 * |κ| * η ^ 2)`. -/
theorem measureReal_pi_kolmogorovSmirnovDist_gt_le
    {κ : Type*} [Fintype κ] [Nonempty κ]
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi fun _ : κ ↦ Q).real
      {x : κ → ℝ | η < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) := by
  by_cases hlog : Real.log 2 ≤ 2 * (Fintype.card κ : ℝ) * η ^ 2
  · have hη_pos : 0 < η := pos_of_nonneg_of_log_two_le hη hlog
    refine (measureReal_pi_kolmogorovSmirnovDist_gt_le_birnbaumTingey Q hη_pos).trans ?_
    by_cases hη₁ : 1 ≤ η
    · simp only [hη₁, ↓reduceIte, mul_zero]; positivity
    · simp only [hη₁, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left
        (massart_birnbaumTingeyExact_le_exp Fintype.card_pos hη_pos (lt_of_not_ge hη₁) hlog)
        zero_le_two
  · have hexp : (1 / 2 : ℝ) < Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) := by
      calc
        (1 / 2 : ℝ) = (Real.exp (Real.log 2))⁻¹ := by rw [Real.exp_log zero_lt_two, one_div]
        _ = Real.exp (-Real.log 2) := (Real.exp_neg (Real.log 2)).symm
        _ < Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith [measureReal_le_one (μ := Measure.pi fun _ : κ ↦ Q)
      (s := {x : κ → ℝ | η < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q})]

/-- **Dvoretzky–Kiefer–Wolfowitz–Massart inequality** (Massart 1990, Corollary 1): for any Borel
probability measure `Q` on `ℝ`, any probability space `(Ω, μ)`, any nonempty finite family
`(X_i)_{i ∈ κ}` of independent measurable real random variables with common law `Q`, and every
threshold `η ≥ 0`,
`μ.real {ω | η < kolmogorovSmirnovDist P̂_{X(ω)} Q} ≤ 2 * Real.exp (-2 * |κ| * η ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_gt_le
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | η < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) := by
  rw [show {ω | η < kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} =
      (fun ω i ↦ X i ω) ⁻¹' {x | η < kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) Q} from rfl,
    measureReal_preimage_of_iIndepFun hX hmap hindep
      (measurableSet_lt measurable_const
        (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q))]
  exact measureReal_pi_kolmogorovSmirnovDist_gt_le Q hη

/-- **Non-strict (`≥`) Dvoretzky–Kiefer–Wolfowitz–Massart inequality**: for any Borel probability
measure `Q` on `ℝ`, independent identically distributed measurable real random variables
`(X_i)_{i ∈ κ}` of common law `Q`, and every threshold `η ≥ 0`,
`μ.real {ω | η ≤ kolmogorovSmirnovDist P̂_{X(ω)} Q} ≤ 2 * Real.exp (-2 * |κ| * η ^ 2)`. -/
theorem measureReal_kolmogorovSmirnovDist_ge_le
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | η ≤ kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) := by
  rcases hη.eq_or_lt with rfl | hη_pos
  · calc
      μ.real {ω | 0 ≤ kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤ 1 :=
        measureReal_le_one
      _ ≤ 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * (0 : ℝ) ^ 2) := by norm_num
  · let ηSeq : ℕ → ℝ := fun k ↦ (1 - 1 / ((k : ℝ) + 2)) * η
    have hseq_nonneg : ∀ k : ℕ, 0 ≤ ηSeq k := fun k ↦ by
      dsimp [ηSeq]
      exact mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))) hη_pos.le
    have hseq_lt : ∀ k : ℕ, ηSeq k < η := fun k ↦ by
      dsimp [ηSeq]; have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      nlinarith
    have hstep : ∀ k : ℕ,
        μ.real {ω | η ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ≤
          2 * Real.exp (-2 * (Fintype.card κ : ℝ) * (ηSeq k) ^ 2) := fun k ↦ by
      have hsub : {ω | η ≤ kolmogorovSmirnovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} ⊆
          {ω | ηSeq k < kolmogorovSmirnovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q} :=
        fun ω hω ↦ (hseq_lt k).trans_le hω
      exact (measureReal_mono hsub).trans
        (measureReal_kolmogorovSmirnovDist_gt_le hX hmap hindep (hseq_nonneg k))
    have htend_inv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        dsimp only [Function.comp_apply]; push_cast; ring
    have htend_η : Tendsto ηSeq atTop (𝓝 η) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_inv).mul_const η
      simpa only [ηSeq, sub_zero, one_mul] using h
    have hcont : Continuous (fun t : ℝ ↦ 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2)) := by
      fun_prop
    exact ge_of_tendsto ((hcont.tendsto η).comp htend_η) (Eventually.of_forall hstep)

/-- **Uniform Kolmogorov–Smirnov confidence band** via the DKW–Massart inequality: for every Borel
probability measure `Q` on `ℝ`, independent identically distributed measurable real random variables
`(X_i)_{i ∈ κ}` of common law `Q`, and every radius `η ≥ 0`,
`1 - 2 * Real.exp (-2 * |κ| * η ^ 2) ≤ μ.real {ω | kolmogorovSmirnovDist P̂_{X(ω)} Q ≤ η}`. -/
theorem measureReal_kolmogorovSmirnovDist_le_ge
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [Nonempty κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : κ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q)
    (hindep : iIndepFun X μ) {η : ℝ} (hη : 0 ≤ η) :
    1 - 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) ≤
      μ.real {ω | kolmogorovSmirnovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q ≤ η} := by
  let S : Set Ω := {ω | η < kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const
    ((measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype Q).comp
      (measurable_pi_iff.mpr hX))
  have hcompl : {ω | kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) Q ≤ η} = Sᶜ := by
    ext ω; simp [S]
  rw [hcompl, probReal_compl_eq_one_sub hSm]
  linarith [measureReal_kolmogorovSmirnovDist_gt_le hX hmap hindep hη]

end MassartPillarAndCorollaries

end ProbabilityTheory
