module

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.TimeSeries.SMixing

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Independence.Integration

/-!
# Time-Series Empirical CDF and Fourth-Moment Strip Bounds under $S$-Mixing

This module formalizes `ProbabilityTheory.tsEmpiricalCdf`, its bridge to
`ProbabilityTheory.empiricalCdfOfFintype` and `ProbabilityTheory.kolmogorovCdfDist`, uniform
strip-indicator $L^1(\mu)$ approximation bounds, and the Berkes–Hörmann–Schauer fourth-moment
strip bounds under two-sided strict stationarity, $\theta$-Hölder marginal CDFs, and polynomial
$S$-mixing rates $\gamma_m = m^{-A / \theta}$, $\delta_m = O(m^{-A})$ with $A > 4$.

## Main declarations

- `ProbabilityTheory.tsEmpiricalCdf`, `ProbabilityTheory.tsEmpiricalCdf_def`,
  `ProbabilityTheory.tsEmpiricalCdf_apply`, `ProbabilityTheory.isCdf_tsEmpiricalCdf`,
  `ProbabilityTheory.tsEmpiricalCdf_eq_empiricalCdfOfFintype`,
  `ProbabilityTheory.measurable_kolmogorovCdfDist_tsEmpiricalCdf`,
  `ProbabilityTheory.tsEmpiricalCdf_sub_eq_avg_indicator_Ioc`.
- `ProbabilityTheory.exists_strip_indicator_l1_bound_of_isSMixingFamily`.
- `ProbabilityTheory.exists_fourth_moment_tsEmpiricalCdf_strip_bound_quarter`,
  `ProbabilityTheory.exists_fourth_moment_tsEmpiricalCdf_strip_bound`.

## References

* Nadezhda Gribkova, Mengqi Wang, Ričardas Zitikis, *Fundamentals of non-parametric statistical
  inference for integrated quantiles*, arXiv:2501.17722 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section TsEmpiricalCdf

/-- Time-series empirical cumulative distribution function of $X_1(\omega), \dots, X_n(\omega)$. -/
noncomputable def tsEmpiricalCdf {Ω : Type*} (X : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) (x : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), (Set.Iic x).indicator (1 : ℝ → ℝ) (X t ω)

/-- Definitional equality for `ProbabilityTheory.tsEmpiricalCdf`. -/
lemma tsEmpiricalCdf_def {Ω : Type*} (X : ℤ → Ω → ℝ) (n : ℕ) :
    tsEmpiricalCdf X n = fun ω x ↦
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), (Set.Iic x).indicator (1 : ℝ → ℝ) (X t ω) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.tsEmpiricalCdf`. -/
@[simp, grind =]
lemma tsEmpiricalCdf_apply {Ω : Type*} (X : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) (x : ℝ) :
    tsEmpiricalCdf X n ω x =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), (Set.Iic x).indicator (1 : ℝ → ℝ) (X t ω) :=
  rfl

/-- For `n ≥ 1`, `tsEmpiricalCdf X n ω` agrees with `empiricalCdfOfFintype` on
`i ↦ X (i.1 + 1) ω`. -/
theorem tsEmpiricalCdf_eq_empiricalCdfOfFintype {Ω : Type*} (X : ℤ → Ω → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) :
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    tsEmpiricalCdf X n ω = empiricalCdfOfFintype (fun i : Fin n ↦ X ((i.val : ℤ) + 1) ω) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  funext x; rw [tsEmpiricalCdf_apply, empiricalCdfOfFintype_apply, Fintype.card_fin]; congr 1; symm
  refine Finset.sum_bij (fun (i : Fin n) _ ↦ (i.val : ℤ) + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun t ht ↦ ⟨⟨(t - 1).toNat, by rw [Finset.mem_Icc] at ht; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_Icc] at ht; simp; omega⟩) (fun _ _ ↦ rfl)

/-- For `n ≥ 1`, `tsEmpiricalCdf X n ω` is a cumulative distribution function (`IsCdf`). -/
theorem isCdf_tsEmpiricalCdf {Ω : Type*} (X : ℤ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    IsCdf (tsEmpiricalCdf X n ω) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [tsEmpiricalCdf_eq_empiricalCdfOfFintype X hn ω, empiricalCdfOfFintype_def]; exact isCdf_cdf _

/-- Measurability of `ω ↦ kolmogorovCdfDist (tsEmpiricalCdf X n ω) (cdf ν)` for `n ≥ 1`. -/
theorem measurable_kolmogorovCdfDist_tsEmpiricalCdf {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} (hmeas : ∀ t : ℤ, Measurable (X t)) {n : ℕ} (hn : 1 ≤ n) (ν : Measure ℝ) :
    Measurable (fun ω ↦ kolmogorovCdfDist (tsEmpiricalCdf X n ω) (cdf ν)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have heq : (fun ω ↦ kolmogorovCdfDist (tsEmpiricalCdf X n ω) (cdf ν)) =
      (fun x : Fin n → ℝ ↦
        kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ν) ∘
      (fun ω (i : Fin n) ↦ X ((i.val : ℤ) + 1) ω) := by
    funext ω; simp only [Function.comp_apply, tsEmpiricalCdf_eq_empiricalCdfOfFintype X hn ω,
      empiricalCdfOfFintype_def, kolmogorovCdfDist_cdf]
  rw [heq]; exact (measurable_kolmogorovSmirnovDist_empiricalMeasureOfFintype ν).comp
    (measurable_pi_iff.mpr fun i ↦ hmeas ((i.val : ℤ) + 1))

/-- For `a ≤ b`, `tsEmpiricalCdf X n ω b - tsEmpiricalCdf X n ω a` averages strip indicators. -/
lemma tsEmpiricalCdf_sub_eq_avg_indicator_Ioc {Ω : Type*} (X : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω)
    {a b : ℝ} (hab : a ≤ b) :
    tsEmpiricalCdf X n ω b - tsEmpiricalCdf X n ω a =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) n, (Set.Ioc a b).indicator (1 : ℝ → ℝ) (X t ω) := by
  rw [tsEmpiricalCdf_apply, tsEmpiricalCdf_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h1 : X t ω ≤ a
  · simp [Set.indicator, h1, h1.trans hab]
  · by_cases h2 : X t ω ≤ b <;> simp [Set.indicator, h1, h2]

end TsEmpiricalCdf

section StripL1

private lemma bdd_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℝ} (C : ℝ) (hZ : Measurable Z) (hb : ∀ ω, |Z ω| ≤ C) : Integrable Z μ :=
  (integrable_const C).mono' hZ.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)

private lemma exists_const_le_of_isBigO_rpow_neg {δ : ℕ → ℝ} {A : ℝ}
    (hδ_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ δ m) (hδ_bigO : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → δ m ≤ C * (m : ℝ) ^ (-A) := by
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp hδ_bigO; obtain ⟨N, hN⟩ := eventually_atTop.mp hK
  let C : ℝ := max K 0 + ∑ m ∈ Finset.Ico 1 (N + 1), δ m * (m : ℝ) ^ A
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico 1 (N + 1), δ m * (m : ℝ) ^ A :=
    Finset.sum_nonneg fun m hm ↦ mul_nonneg (hδ_nn m (Finset.mem_Ico.mp hm).1)
      (Real.rpow_nonneg (Nat.cast_nonneg m) A)
  refine ⟨C, add_nonneg (le_max_right K 0) hsum_nn, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  by_cases hmN : N ≤ m
  · have h1 := hN m hmN
    rw [Real.norm_of_nonneg (hδ_nn m hm), Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left K 0).trans
      (le_add_of_nonneg_right hsum_nn)) (Real.rpow_nonneg hm_pos.le (-A)))
  · have hge := Finset.single_le_sum (fun k hk ↦ mul_nonneg (hδ_nn k (Finset.mem_Ico.mp hk).1)
      (Real.rpow_nonneg (Nat.cast_nonneg k) A))
      (Finset.mem_Ico.mpr ⟨hm, by omega⟩ : m ∈ Finset.Ico 1 (N + 1))
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [le_max_right K 0] : δ m * (m : ℝ) ^ A ≤ C) (Real.rpow_nonneg hm_pos.le (-A))
    rwa [mul_assoc, ← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul

private lemma integral_indicator_Ioc_eq_cdf_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y) {a b : ℝ} (hab : a ≤ b) :
    ∫ ω, (Set.Ioc a b).indicator (1 : ℝ → ℝ) (Y ω) ∂μ = cdf (μ.map Y) b - cdf (μ.map Y) a := by
  have _hQ : IsProbabilityMeasure (μ.map Y) := ⟨by rw [Measure.map_apply hY .univ]; simp⟩
  have hpre : (fun ω ↦ (Set.Ioc a b).indicator (1 : ℝ → ℝ) (Y ω)) =
      (Y ⁻¹' Set.Ioc a b).indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h : Y ω ∈ Set.Ioc a b <;> simp [h]
  rw [hpre, integral_indicator_one (hY measurableSet_Ioc),
    ← map_measureReal_apply hY measurableSet_Ioc, Measure.measureReal_Ioc_eq_cdf_sub _ hab]

/-- Uniform strip-indicator $L^1(\mu)$ approximation bound under `IsSMixingFamily`. -/
theorem exists_strip_indicator_l1_bound_of_isSMixingFamily {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {Υ : ℕ → ℤ → Ω → ℝ}
    {δ : ℕ → ℝ} {θ c A : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hstat : IsIntStationary X μ)
    (hholder : ∀ x y : ℝ, |cdf (μ.map (X 0)) x - cdf (μ.map (X 0)) y| ≤ c * |x - y| ^ θ)
    (hmix : IsSMixingFamily X μ Υ (fun m : ℕ ↦ (m : ℝ) ^ (-A / θ)) δ)
    (hδ_bigO : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (a b : ℝ), a < b → ∀ m : ℕ, 1 ≤ m → ∀ t : ℤ,
      ∫ ω, |((Set.Ioc a b).indicator (1 : ℝ → ℝ) (X t ω) -
              (cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a)) -
            ((Set.Ioc a b).indicator (1 : ℝ → ℝ) (Υ m t ω) -
              ∫ ω', (Set.Ioc a b).indicator (1 : ℝ → ℝ) (Υ m t ω') ∂μ)| ∂μ ≤
        C₁ * (m : ℝ) ^ (-A) := by
  obtain ⟨Cδ, hCδ_nn, hCδ⟩ := exists_const_le_of_isBigO_rpow_neg (fun _ ↦ hmix.delta_nonneg) hδ_bigO
  let C₁ : ℝ := 2 * (Cδ + 2 * c * (2 : ℝ) ^ θ)
  refine ⟨C₁, by positivity, fun a b hab m hm t ↦ ?_⟩
  let Q : Measure ℝ := μ.map (X 0)
  have _hQ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (hmix.measurable_process 0) .univ]; simp⟩
  have hmap_t : μ.map (X t) = Q := (hstat.identDistrib_coord t).map_eq
  let I (ω : Ω) : ℝ := (Set.Ioc a b).indicator (1 : ℝ → ℝ) (X t ω)
  let I' (ω : Ω) : ℝ := (Set.Ioc a b).indicator (1 : ℝ → ℝ) (Υ m t ω)
  have hI_m : Measurable I :=
    (measurable_const.indicator measurableSet_Ioc).comp (hmix.measurable_process t)
  have hI'_m : Measurable I' :=
    (measurable_const.indicator measurableSet_Ioc).comp (hmix.measurable_approx hm t)
  have hI_int : Integrable I μ :=
    bdd_int 1 hI_m fun ω ↦ by by_cases h : X t ω ∈ Set.Ioc a b <;> simp [I, h]
  have hI'_int : Integrable I' μ :=
    bdd_int 1 hI'_m fun ω ↦ by by_cases h : Υ m t ω ∈ Set.Ioc a b <;> simp [I', h]
  have hI_mean : ∫ ω, I ω ∂μ = cdf Q b - cdf Q a := by
    simpa [I, hmap_t] using
      integral_indicator_Ioc_eq_cdf_sub (μ := μ) (hmix.measurable_process t) hab.le
  have htri : ∫ ω, |(I ω - (cdf Q b - cdf Q a)) - (I' ω - ∫ ω', I' ω' ∂μ)| ∂μ ≤
      2 * ∫ ω, |I ω - I' ω| ∂μ := by
    let c₀ : ℝ := (cdf Q b - cdf Q a) - ∫ ω', I' ω' ∂μ
    have hmean_diff : |c₀| ≤ ∫ ω, |I ω - I' ω| ∂μ := by
      dsimp only [c₀]; rw [← hI_mean, ← integral_sub hI_int hI'_int]
      exact abs_integral_le_integral_abs
    have hdiff_abs : Integrable (fun ω ↦ |I ω - I' ω|) μ :=
      bdd_int 2 (continuous_abs.measurable.comp (hI_m.sub hI'_m)) fun ω ↦ by
        rw [abs_of_nonneg (abs_nonneg _)]
        by_cases h1 : X t ω ∈ Set.Ioc a b <;> by_cases h2 : Υ m t ω ∈ Set.Ioc a b <;>
          simp [I, I', h1, h2]
    have h1 : ∫ ω, |(I ω - (cdf Q b - cdf Q a)) - (I' ω - ∫ ω', I' ω' ∂μ)| ∂μ ≤
        ∫ ω, (|I ω - I' ω| + |c₀|) ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hdiff_abs.fun_add (integrable_const |c₀|)) (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [show (I ω - (cdf Q b - cdf Q a)) - (I' ω - ∫ ω', I' ω' ∂μ) =
            (I ω - I' ω) - c₀ by dsimp only [c₀]; ring]; exact abs_sub _ _)
    rw [integral_add hdiff_abs (integrable_const |c₀|), integral_const, probReal_univ (μ := μ),
      smul_eq_mul, one_mul] at h1; linarith
  let γm : ℝ := (m : ℝ) ^ (-A / θ)
  have hγm_pos : 0 < γm := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  let E₁ : Set Ω := {ω | γm ≤ |X t ω - Υ m t ω|}
  let E₂ : Set Ω := X t ⁻¹' Set.Ioc (a - γm) (a + γm)
  let E₃ : Set Ω := X t ⁻¹' Set.Ioc (b - γm) (b + γm)
  have hE_meas : MeasurableSet ((E₁ ∪ E₂) ∪ E₃) :=
    ((measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((hmix.measurable_process t).sub (hmix.measurable_approx hm t)))).union
      (hmix.measurable_process t measurableSet_Ioc)).union
      (hmix.measurable_process t measurableSet_Ioc)
  have hpt_ind (ω : Ω) : |I ω - I' ω| ≤ (E₁ ∪ E₂ ∪ E₃).indicator (1 : Ω → ℝ) ω := by
    by_cases hmem : ω ∈ E₁ ∪ E₂ ∪ E₃
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      by_cases h1 : X t ω ∈ Set.Ioc a b <;> by_cases h2 : Υ m t ω ∈ Set.Ioc a b <;>
        simp [I, I', h1, h2]
    · rw [Set.indicator_of_notMem hmem]
      have hdist := abs_lt.mp (lt_of_not_ge fun (h : γm ≤ |X t ω - Υ m t ω|) ↦
        hmem (Or.inl (Or.inl h)))
      have hnot2 : X t ω ∉ Set.Ioc (a - γm) (a + γm) := fun h ↦ hmem (Or.inl (Or.inr h))
      have hnot3 : X t ω ∉ Set.Ioc (b - γm) (b + γm) := fun h ↦ hmem (Or.inr h)
      have hsame : X t ω ∈ Set.Ioc a b ↔ Υ m t ω ∈ Set.Ioc a b := by
        constructor <;> rintro ⟨h1, h2⟩ <;> exact
          ⟨by contrapose! hnot2; exact ⟨by linarith, by linarith⟩,
           by contrapose! hnot3; exact ⟨by linarith, by linarith⟩⟩
      by_cases h1 : X t ω ∈ Set.Ioc a b <;>
        [simp [I, I', h1, hsame.mp h1]; simp [I, I', h1, mt hsame.mpr h1]]
  have hI_diff_le : ∫ ω, |I ω - I' ω| ∂μ ≤ μ.real E₁ + μ.real E₂ + μ.real E₃ := by
    have h1 : ∫ ω, |I ω - I' ω| ∂μ ≤ ∫ ω, (E₁ ∪ E₂ ∪ E₃).indicator (1 : Ω → ℝ) ω ∂μ :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        ((integrable_const (μ := μ) (1 : ℝ)).indicator hE_meas) (Eventually.of_forall hpt_ind)
    rw [integral_indicator_one hE_meas] at h1
    linarith [measureReal_union_le (μ := μ) (E₁ ∪ E₂) E₃, measureReal_union_le (μ := μ) E₁ E₂]
  have hE₁_le : μ.real E₁ ≤ Cδ * (m : ℝ) ^ (-A) :=
    (hmix.measureReal_sub_ge_le hm t).trans (hCδ m hm)
  have hstrip (u : ℝ) :
      μ.real (X t ⁻¹' Set.Ioc (u - γm) (u + γm)) ≤ c * (2 : ℝ) ^ θ * (m : ℝ) ^ (-A) := by
    rw [← map_measureReal_apply (hmix.measurable_process t) measurableSet_Ioc, hmap_t,
      Measure.measureReal_Ioc_eq_cdf_sub Q (by linarith)]
    have h1 := (le_of_eq (abs_of_nonneg (sub_nonneg.mpr
      (monotone_cdf Q (by linarith)))).symm).trans (hholder (u + γm) (u - γm))
    rw [show (u + γm) - (u - γm) = 2 * γm by ring, abs_of_pos (by positivity),
      Real.mul_rpow zero_le_two hγm_pos.le, ← Real.rpow_mul (Nat.cast_nonneg m),
      div_mul_cancel₀ (-A) hθ.ne'] at h1; linarith
  exact htri.trans (by simp only [C₁]; linarith [hstrip a, hstrip b])

end StripL1

section FourthMomentStripBound

private lemma rpow_neg_le_sub_of_gt_one {α : ℝ} (hα : 1 < α) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) ^ (-α) ≤ ((k : ℝ) ^ (1 - α) - ((k : ℝ) + 1) ^ (1 - α)) / (α - 1) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ x ^ (1 - α) / (1 - α))
    (fun x ↦ x ^ (-α)) (by linarith : (k : ℝ) < (k : ℝ) + 1)
    ((ContinuousOn.rpow_const (continuousOn_id (s := Set.Icc (k : ℝ) ((k : ℝ) + 1)))
      fun x hx ↦ Or.inl (hkpos.trans_le hx.1).ne').div_const _)
    (fun x hx ↦ by
      convert (Real.hasDerivAt_rpow_const (p := 1 - α)
        (Or.inl (hkpos.trans hx.1).ne')).div_const (1 - α) using 1
      rw [show 1 - α - 1 = -α by ring]; field_simp [show 1 - α ≠ 0 by linarith])
  have hcpos : 0 < c := hkpos.trans hc.1
  calc ((k : ℝ) + 1) ^ (-α) ≤ c ^ (-α) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hcpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hcpos α)
          (Real.rpow_le_rpow hcpos.le hc.2.le (by linarith))
    _ = (((k : ℝ) + 1) ^ (1 - α) - (k : ℝ) ^ (1 - α)) / (1 - α) := by
        simpa [show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, sub_div] using hslope
    _ = ((k : ℝ) ^ (1 - α) - ((k : ℝ) + 1) ^ (1 - α)) / (α - 1) := by
        rw [div_eq_div_iff (by linarith : 1 - α ≠ 0) (by linarith : α - 1 ≠ 0)]; ring

private lemma sum_Ioc_rpow_neg_le {α : ℝ} (hα : 1 < α) {D N : ℕ} (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Ioc D N, (d : ℝ) ^ (-α) ≤ (D : ℝ) ^ (1 - α) / (α - 1) := by
  by_cases hDN : D ≤ N
  · have haux (k : ℕ) : ∑ j ∈ Finset.range k, (((D + j : ℕ) : ℝ) + 1) ^ (-α) ≤
        ((D : ℝ) ^ (1 - α) - ((D + k : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ,
          show ((D + (k + 1) : ℕ) : ℝ) = ((D + k : ℕ) : ℝ) + 1 by push_cast; ring]
        exact (add_le_add ih (rpow_neg_le_sub_of_gt_one hα (by omega))).trans_eq (by ring)
    have hbij : ∑ d ∈ Finset.Ioc D N, (d : ℝ) ^ (-α) =
        ∑ j ∈ Finset.range (N - D), (((D + j : ℕ) : ℝ) + 1) ^ (-α) := by
      symm; refine Finset.sum_bij (fun j _ ↦ D + j + 1)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ioc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun d hd ↦ ⟨d - D - 1, Finset.mem_range.mpr (by rw [Finset.mem_Ioc] at hd; omega),
          by rw [Finset.mem_Ioc] at hd; omega⟩) (fun _ _ ↦ by push_cast; rfl)
    rw [hbij]; exact (haux (N - D)).trans (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by linarith))
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg D) _) (by linarith)

private lemma sum_poly_min_rpow_le {A M K : ℝ} {r : ℕ} (hrA : (r : ℝ) + 1 < A)
    (hM : 0 ≤ M) (hK : 0 ≤ K) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (N : ℕ) :
    ∑ d ∈ Finset.range (N + 1), ((d : ℝ) + 1) ^ r *
        min (M * p) (if 3 ≤ d then K * (d : ℝ) ^ (-A) else M * p) ≤
      (M * (4 : ℝ) ^ (r + 1) + K * (2 : ℝ) ^ A / (A - ((r : ℝ) + 1))) *
        p ^ (1 - ((r : ℝ) + 1) / A) := by
  have hA0 : 0 < A := by linarith [Nat.cast_nonneg (α := ℝ) r]
  let D : ℕ := max 2 (Nat.floor (p ^ (-1 / A)))
  have hD_ge1 : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
  have hp_inv_ge1 : (1 : ℝ) ≤ p ^ (-1 / A) := by
    rw [show -1 / A = -(1 / A) by ring, Real.rpow_neg hp0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp0 _)).mpr
      (Real.rpow_le_one hp0.le hp1 (by positivity))
  have hD_le : (D : ℝ) ≤ 2 * p ^ (-1 / A) := by
    rcases le_total (2 : ℕ) (Nat.floor (p ^ (-1 / A))) with h | h
    · rw [show D = Nat.floor (p ^ (-1 / A)) from max_eq_right h]
      linarith [Nat.floor_le (Real.rpow_nonneg hp0.le (-1 / A))]
    · rw [show D = 2 from max_eq_left h]; push_cast; linarith
  have hD_ge : p ^ (-1 / A) / 2 ≤ (D : ℝ) := by
    linarith [Nat.lt_floor_add_one (p ^ (-1 / A)),
      show (Nat.floor (p ^ (-1 / A)) : ℝ) ≤ D from Nat.cast_le.mpr (le_max_right 2 _),
      show (2 : ℝ) ≤ D from Nat.cast_le.mpr (le_max_left 2 _)]
  let f (d : ℕ) : ℝ :=
    ((d : ℝ) + 1) ^ r * min (M * p) (if 3 ≤ d then K * (d : ℝ) ^ (-A) else M * p)
  have hf_nn (d : ℕ) : 0 ≤ f d := mul_nonneg (pow_nonneg (by positivity) _)
    (le_min (mul_nonneg hM hp0.le) (by split_ifs <;> positivity))
  have hpart : ∑ d ∈ Finset.range (N + 1), f d ≤
      (∑ d ∈ Finset.range (D + 1), ((d : ℝ) + 1) ^ r * (M * p)) +
      ∑ d ∈ Finset.Ioc D N, ((d : ℝ) + 1) ^ r * (K * (d : ℝ) ^ (-A)) := by
    have heq : ∑ d ∈ Finset.range (N + 1), f d =
        (∑ d ∈ Finset.range (min (D + 1) (N + 1)), f d) + ∑ d ∈ Finset.Ioc D N, f d := by
      by_cases hDN : D ≤ N
      · rw [min_eq_left (by omega : D + 1 ≤ N + 1),
          show Finset.Ioc D N = Finset.Ico (D + 1) (N + 1) by ext; simp,
          Finset.sum_range_add_sum_Ico f (by omega)]
      · rw [min_eq_right (by omega : N + 1 ≤ D + 1), Finset.Ioc_eq_empty (by omega),
          Finset.sum_empty, add_zero]
    rw [heq]; refine add_le_add
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (min_le_left _ _))
        fun d _ _ ↦ hf_nn d).trans (Finset.sum_le_sum fun d _ ↦
        mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg (by positivity) _)))
      (Finset.sum_le_sum fun d hd ↦ ?_)
    have hd3 : 3 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
    exact mul_le_mul_of_nonneg_left (by simpa only [hd3, ↓reduceIte] using min_le_right (M * p) _)
      (pow_nonneg (by positivity) _)
  have hhead : ∑ d ∈ Finset.range (D + 1), ((d : ℝ) + 1) ^ r * (M * p) ≤
      M * (4 : ℝ) ^ (r + 1) * p ^ (1 - ((r : ℝ) + 1) / A) := by
    have hle1 : ∑ d ∈ Finset.range (D + 1), ((d : ℝ) + 1) ^ r * (M * p) ≤
        ∑ _d ∈ Finset.range (D + 1), ((D : ℝ) + 1) ^ r * (M * p) :=
      Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by have : (d : ℝ) ≤ D := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
            linarith) r) (mul_nonneg hM hp0.le)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hle1
    have hD1_eq : ((D : ℝ) + 1) * (((D : ℝ) + 1) ^ r * (M * p)) =
        ((D : ℝ) + 1) ^ (r + 1) * (M * p) := by rw [pow_succ']; ring
    have hD1_le : (D : ℝ) + 1 ≤ 4 * p ^ (-1 / A) := by linarith
    refine (hle1.trans_eq hD1_eq).trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hD1_le (r + 1)) (mul_nonneg hM hp0.le)).trans_eq ?_)
    rw [mul_pow, show (4 : ℝ) ^ (r + 1) * (p ^ (-1 / A)) ^ (r + 1) * (M * p) =
      M * (4 : ℝ) ^ (r + 1) * ((p ^ (-1 / A)) ^ (r + 1) * p) by ring]
    congr 1; rw [← Real.rpow_natCast (p ^ (-1 / A)) (r + 1), ← Real.rpow_mul hp0.le,
      ← Real.rpow_add_one hp0.ne']; congr 1; push_cast; ring
  have htail : ∑ d ∈ Finset.Ioc D N, ((d : ℝ) + 1) ^ r * (K * (d : ℝ) ^ (-A)) ≤
      K * (2 : ℝ) ^ A / (A - ((r : ℝ) + 1)) * p ^ (1 - ((r : ℝ) + 1) / A) := by
    have hterm (d : ℕ) (hd : d ∈ Finset.Ioc D N) : ((d : ℝ) + 1) ^ r * (K * (d : ℝ) ^ (-A)) ≤
        K * (2 : ℝ) ^ r * (d : ℝ) ^ (-(A - (r : ℝ))) := by
      have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (by have := (Finset.mem_Ioc.mp hd).1; omega)
      have hd_pos : (0 : ℝ) < d := by linarith
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by linarith : (d : ℝ) + 1 ≤ 2 * d) r) (mul_nonneg hK (Real.rpow_nonneg hd_pos.le _))
        ).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (d : ℝ) r,
        show (2 : ℝ) ^ r * (d : ℝ) ^ (r : ℝ) * (K * (d : ℝ) ^ (-A)) =
          K * (2 : ℝ) ^ r * ((d : ℝ) ^ (r : ℝ) * (d : ℝ) ^ (-A)) by ring,
        ← Real.rpow_add hd_pos]; congr 2; ring
    have hD_pow : (D : ℝ) ^ (1 - (A - (r : ℝ))) ≤
        (2 : ℝ) ^ (A - ((r : ℝ) + 1)) * p ^ (1 - ((r : ℝ) + 1) / A) := by
      rw [show 1 - (A - (r : ℝ)) = -(A - ((r : ℝ) + 1)) by ring, Real.rpow_neg (Nat.cast_nonneg D)]
      refine (inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hD_ge (by linarith))).trans_eq ?_
      rw [Real.div_rpow (Real.rpow_nonneg hp0.le _) zero_le_two, inv_div, ← Real.rpow_mul hp0.le,
        div_eq_mul_inv, mul_comm, ← Real.rpow_neg hp0.le, mul_comm]
      congr 2; rw [show -(-1 / A * (A - ((r : ℝ) + 1))) = (A - ((r : ℝ) + 1)) / A by ring,
        sub_div, div_self hA0.ne']
    have h2_pow : (2 : ℝ) ^ r * (2 : ℝ) ^ (A - ((r : ℝ) + 1)) ≤ (2 : ℝ) ^ A := by
      rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_add zero_lt_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    calc ∑ d ∈ Finset.Ioc D N, ((d : ℝ) + 1) ^ r * (K * (d : ℝ) ^ (-A))
        ≤ K * (2 : ℝ) ^ r * ((D : ℝ) ^ (1 - (A - (r : ℝ))) / (A - (r : ℝ) - 1)) := by
          refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_Ioc_rpow_neg_le (by linarith) hD_ge1) (by positivity)
      _ ≤ K * ((2 : ℝ) ^ r * (2 : ℝ) ^ (A - ((r : ℝ) + 1))) / (A - ((r : ℝ) + 1)) *
            p ^ (1 - ((r : ℝ) + 1) / A) := by
          rw [show A - (r : ℝ) - 1 = A - ((r : ℝ) + 1) by ring]
          exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD_pow (by linarith))
            (by positivity)).trans_eq (by ring)
      _ ≤ K * (2 : ℝ) ^ A / (A - ((r : ℝ) + 1)) * p ^ (1 - ((r : ℝ) + 1) / A) := by gcongr
  linarith

private lemma abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hy (abs_nonneg x)).trans (by linarith)

private lemma abs_mul_sub_mul_le {a b a' b' : ℝ} (hb : |b| ≤ 1) (ha' : |a'| ≤ 1) :
    |a * b - a' * b'| ≤ |a - a'| + |b - b'| := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans (by simp)
  · exact (mul_le_mul_of_nonneg_right ha' (abs_nonneg _)).trans (by simp)

private lemma abs_fin_prod_le_one :
    ∀ {k : ℕ} {w : Fin k → ℝ}, (∀ i, |w i| ≤ 1) → |∏ i : Fin k, w i| ≤ 1
  | 0, _, _ => by simp
  | _ + 1, w, hw => by
    rw [Fin.prod_univ_succ]; exact abs_mul_le_one (hw 0) (abs_fin_prod_le_one fun i ↦ hw i.succ)

private lemma abs_fin_prod_sub_le : ∀ {k : ℕ} {w w' : Fin k → ℝ},
    (∀ i, |w i| ≤ 1) → (∀ i, |w' i| ≤ 1) →
    |(∏ i : Fin k, w i) - ∏ i : Fin k, w' i| ≤ ∑ i, |w i - w' i|
  | 0, _, _, _, _ => by simp
  | _ + 1, w, w', hw, hw' => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    refine (abs_mul_sub_mul_le (abs_fin_prod_le_one fun i ↦ hw i.succ) (hw' 0)).trans ?_
    gcongr; exact abs_fin_prod_sub_le (fun i ↦ hw i.succ) (fun i ↦ hw' i.succ)

private def orderedQuads (S : Finset ℤ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 ↦ S).filter fun v ↦ v 0 ≤ v 1 ∧ v 1 ≤ v 2 ∧ v 2 ≤ v 3

private lemma mem_orderedQuads {S : Finset ℤ} {v : Fin 4 → ℤ} :
    v ∈ orderedQuads S ↔ (∀ i, v i ∈ S) ∧ Monotone v := by
  simp only [orderedQuads, Finset.mem_filter, Fintype.mem_piFinset]
  refine and_congr_right fun _ ↦ ⟨?_, fun hm ↦ ⟨hm (by decide), hm (by decide), hm (by decide)⟩⟩
  rintro ⟨h01, h12, h23⟩ i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> omega

private lemma abs_integral_pow_four_sum_le_ordered {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Finset ℤ} {W : ℤ → Ω → ℝ}
    (hW_meas : ∀ t, Measurable (W t)) (hW_bdd : ∀ t ω, |W t ω| ≤ 1) :
    ∫ ω, (∑ t ∈ S, W t ω) ^ 4 ∂μ ≤
      24 * ∑ v ∈ orderedQuads S, |∫ ω, (∏ i : Fin 4, W (v i) ω) ∂μ| := by
  let U : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 ↦ S
  have hint (u : Fin 4 → ℤ) : Integrable (fun ω ↦ ∏ i : Fin 4, W (u i) ω) μ :=
    bdd_int 1 (Finset.measurable_prod Finset.univ fun i _ ↦ hW_meas (u i)) fun ω ↦
      abs_fin_prod_le_one fun i ↦ hW_bdd (u i) ω
  let G (u : Fin 4 → ℤ) : ℝ := |∫ ω, (∏ i : Fin 4, W (u i) ω) ∂μ|
  have hG_symm (v : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)) : G (v ∘ σ) = G v :=
    congrArg abs <| integral_congr_ae <| Eventually.of_forall fun _ ↦
      Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  let Φ (p : Equiv.Perm (Fin 4) × (Fin 4 → ℤ)) : Fin 4 → ℤ := p.2 ∘ p.1
  have hsub : U ⊆ (Finset.univ ×ˢ orderedQuads S).image Φ := fun u hu ↦
    Finset.mem_image.mpr ⟨((Tuple.sort u)⁻¹, u ∘ Tuple.sort u),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_orderedQuads.mpr
        ⟨fun i ↦ Fintype.mem_piFinset.mp hu (Tuple.sort u i), Tuple.monotone_sort u⟩⟩,
      by ext i; simp [Φ]⟩
  calc ∫ ω, (∑ t ∈ S, W t ω) ^ 4 ∂μ
      = ∑ u ∈ U, ∫ ω, (∏ i : Fin 4, W (u i) ω) ∂μ := by
        simp_rw [Finset.sum_pow' S (fun t ↦ W t _) 4]; exact integral_finsetSum U fun u _ ↦ hint u
    _ ≤ ∑ p ∈ Finset.univ ×ˢ orderedQuads S, G (Φ p) :=
        ((Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _)).trans
          (Finset.sum_image_le_of_nonneg fun _ _ ↦ abs_nonneg _)
    _ = 24 * ∑ v ∈ orderedQuads S, G v := by
        rw [Finset.sum_product,
          show (∑ σ : Equiv.Perm (Fin 4), ∑ v ∈ orderedQuads S, G (Φ (σ, v))) =
            ∑ _σ : Equiv.Perm (Fin 4), ∑ v ∈ orderedQuads S, G v from
              Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun v _ ↦ hG_symm v σ,
          Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          show (Nat.factorial 4 : ℝ) = 24 by norm_num]

private lemma abs_cov_fin_blocks_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {Υ : ℕ → ℤ → Ω → ℝ} {γ δ : ℕ → ℝ}
    (hmix : IsSMixingFamily X μ Υ γ δ) {a b C₁ A : ℝ} (hC₁ : 0 ≤ C₁) (hA : 0 < A)
    {W : ℤ → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hW_bdd : ∀ t ω, |W t ω| ≤ 1)
    (hl1 : ∀ m : ℕ, 1 ≤ m → ∀ t : ℤ,
      ∫ ω, |W t ω - ((Set.Ioc a b).indicator (1 : ℝ → ℝ) (Υ m t ω) -
        ∫ ω', (Set.Ioc a b).indicator (1 : ℝ → ℝ) (Υ m t ω') ∂μ)| ∂μ ≤ C₁ * (m : ℝ) ^ (-A))
    {a₁ b₁ a₂ b₂ : ℤ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) (hd3 : 3 ≤ (a₂ - b₁).toNat)
    (k₁ k₂ : ℕ) (hk : k₁ + k₂ ≤ 4) (idx₁ : Fin k₁ → ℤ) (idx₂ : Fin k₂ → ℤ)
    (h₁ : ∀ i, idx₁ i ∈ Set.Icc a₁ b₁) (h₂ : ∀ i, idx₂ i ∈ Set.Icc a₂ b₂) :
    |∫ ω, (∏ i : Fin k₁, W (idx₁ i) ω) * (∏ i : Fin k₂, W (idx₂ i) ω) ∂μ -
        (∫ ω, (∏ i : Fin k₁, W (idx₁ i) ω) ∂μ) * (∫ ω, (∏ i : Fin k₂, W (idx₂ i) ω) ∂μ)| ≤
      8 * C₁ * (4 : ℝ) ^ A * (((a₂ - b₁).toNat : ℕ) : ℝ) ^ (-A) := by
  let d : ℕ := (a₂ - b₁).toNat; let m : ℕ := (d - 1) / 2
  have hm1 : 1 ≤ m := by omega
  have hsep : ((m + m : ℕ) : ℕ∞) < intSetDist (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
    rw [intSetDist_Icc_of_lt ha₁ ha₂ (by omega : b₁ < a₂), show (a₂ - b₁).natAbs = d by omega]
    exact_mod_cast (by omega : m + m < d)
  let W' (t : ℤ) (ω : Ω) : ℝ := (Set.Ioc a b).indicator (1 : ℝ → ℝ) (Υ m t ω) -
    ∫ ω', (Set.Ioc a b).indicator (1 : ℝ → ℝ) (Υ m t ω') ∂μ
  have hW'_m (t : ℤ) : Measurable (W' t) :=
    ((measurable_const.indicator measurableSet_Ioc).comp (hmix.measurable_approx hm1 t)).sub
      measurable_const
  have hW'_b (t : ℤ) (ω : Ω) : |W' t ω| ≤ 1 := by
    have hpt : (Set.Ioc a b).indicator (1 : ℝ → ℝ) (Υ m t ω) ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases h : Υ m t ω ∈ Set.Ioc a b <;> simp [h]
    have hexp : ∫ ω', (Set.Ioc a b).indicator (1 : ℝ → ℝ) (Υ m t ω') ∂μ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨integral_nonneg fun ω' ↦ by by_cases h : Υ m t ω' ∈ Set.Ioc a b <;> simp [h],
        (integral_mono_of_nonneg
          (Eventually.of_forall fun ω' ↦ by by_cases h : Υ m t ω' ∈ Set.Ioc a b <;> simp [h])
          (integrable_const 1) (Eventually.of_forall fun ω' ↦ by
            by_cases h : Υ m t ω' ∈ Set.Ioc a b <;> simp [h])).trans (by simp)⟩
    exact abs_sub_le_iff.mpr ⟨by linarith [hpt.2, hexp.1], by linarith [hexp.2, hpt.1]⟩
  have hint_diff {U V : Ω → ℝ} (hU : Measurable U) (hV : Measurable V)
      (hbU : ∀ ω, |U ω| ≤ 1) (hbV : ∀ ω, |V ω| ≤ 1) : Integrable (fun ω ↦ |U ω - V ω|) μ :=
    bdd_int 2 (continuous_abs.measurable.comp (hU.sub hV)) fun ω ↦ by
      rw [abs_of_nonneg (abs_nonneg _)]; exact (abs_sub _ _).trans (by linarith [hbU ω, hbV ω])
  let P (Z : ℤ → Ω → ℝ) {k : ℕ} (idx : Fin k → ℤ) (ω : Ω) := ∏ i : Fin k, Z (idx i) ω
  have hPm {Z : ℤ → Ω → ℝ} (hZm : ∀ t, Measurable (Z t)) {k : ℕ} (idx : Fin k → ℤ) :
      Measurable (P Z idx) := Finset.measurable_prod Finset.univ fun i _ ↦ hZm (idx i)
  have hPb {Z : ℤ → Ω → ℝ} (hZb : ∀ t ω, |Z t ω| ≤ 1) {k : ℕ} (idx : Fin k → ℤ) (ω : Ω) :
      |P Z idx ω| ≤ 1 := abs_fin_prod_le_one fun i ↦ hZb _ ω
  have hg_m {a₀ b₀ : ℤ} {k : ℕ} (idx : Fin k → ℤ) (hi : ∀ i, idx i ∈ Set.Icc a₀ b₀) :
      Measurable (fun z : Set.Icc a₀ b₀ → ℝ ↦ ∏ i : Fin k,
        ((Set.Ioc a b).indicator (1 : ℝ → ℝ) (z ⟨idx i, hi i⟩) -
          ∫ ω', (Set.Ioc a b).indicator (1 : ℝ → ℝ) (Υ m (idx i) ω') ∂μ)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      ((measurable_const.indicator measurableSet_Ioc).comp
        (measurable_pi_apply (⟨idx i, hi i⟩ : Set.Icc a₀ b₀))).sub measurable_const
  have hcov0 : ∫ ω, P W' idx₁ ω * P W' idx₂ ω ∂μ =
      (∫ ω, P W' idx₁ ω ∂μ) * ∫ ω, P W' idx₂ ω ∂μ :=
    ((hmix.indepFun_pair (isIntInterval_Icc a₁ b₁) (isIntInterval_Icc a₂ b₂) hm1 hm1 hsep).comp
      (hg_m idx₁ h₁) (hg_m idx₂ h₂)).integral_fun_mul_eq_mul_integral
      (hPm hW'_m idx₁).aestronglyMeasurable (hPm hW'_m idx₂).aestronglyMeasurable
  let B_m : ℝ := C₁ * (m : ℝ) ^ (-A)
  have hBm_nn : 0 ≤ B_m := mul_nonneg hC₁ (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hfin_diff {k : ℕ} (idx : Fin k → ℤ) : ∫ ω, |P W idx ω - P W' idx ω| ∂μ ≤ (k : ℝ) * B_m := by
    have hint_i (i : Fin k) :=
      hint_diff (hW_meas (idx i)) (hW'_m (idx i)) (hW_bdd (idx i)) (hW'_b (idx i))
    have hle := integral_mono_of_nonneg (g := fun ω ↦ ∑ i : Fin k, |W (idx i) ω - W' (idx i) ω|)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
      (Eventually.of_forall fun ω ↦ abs_fin_prod_sub_le (fun i ↦ hW_bdd _ ω) (fun i ↦ hW'_b _ ω))
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i] at hle
    exact hle.trans ((Finset.sum_le_sum fun i _ ↦ hl1 m hm1 (idx i)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  let E := (k₁ : ℝ) * B_m + (k₂ : ℝ) * B_m
  have hprod : |∫ ω, P W idx₁ ω * P W idx₂ ω ∂μ - ∫ ω, P W' idx₁ ω * P W' idx₂ ω ∂μ| ≤ E := by
    rw [← integral_sub (bdd_int 1 (Z := fun ω ↦ P W idx₁ ω * P W idx₂ ω)
        ((hPm hW_meas idx₁).mul (hPm hW_meas idx₂)) fun ω ↦
          abs_mul_le_one (hPb hW_bdd idx₁ ω) (hPb hW_bdd idx₂ ω))
      (bdd_int 1 (Z := fun ω ↦ P W' idx₁ ω * P W' idx₂ ω)
        ((hPm hW'_m idx₁).mul (hPm hW'_m idx₂)) fun ω ↦
          abs_mul_le_one (hPb hW'_b idx₁ ω) (hPb hW'_b idx₂ ω))]
    have hi1 := hint_diff (hPm hW_meas idx₁) (hPm hW'_m idx₁) (hPb hW_bdd idx₁) (hPb hW'_b idx₁)
    have hi2 := hint_diff (hPm hW_meas idx₂) (hPm hW'_m idx₂) (hPb hW_bdd idx₂) (hPb hW'_b idx₂)
    have hle := integral_mono_of_nonneg
      (g := fun ω ↦ |P W idx₁ ω - P W' idx₁ ω| + |P W idx₂ ω - P W' idx₂ ω|)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (hi1.fun_add hi2)
      (Eventually.of_forall fun ω ↦ abs_mul_sub_mul_le (hPb hW_bdd idx₂ ω) (hPb hW'_b idx₁ ω))
    rw [integral_add hi1 hi2] at hle
    exact abs_integral_le_integral_abs.trans
      (hle.trans (add_le_add (hfin_diff idx₁) (hfin_diff idx₂)))
  have hm_bdd {Z : Ω → ℝ} (hb : ∀ ω, |Z ω| ≤ 1) : |∫ ω, Z ω ∂μ| ≤ 1 :=
    abs_integral_le_integral_abs.trans <|
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const 1)
        (Eventually.of_forall hb)).trans (by simp)
  have hmean : |(∫ ω, P W idx₁ ω ∂μ) * (∫ ω, P W idx₂ ω ∂μ) -
      (∫ ω, P W' idx₁ ω ∂μ) * (∫ ω, P W' idx₂ ω ∂μ)| ≤ E := by
    refine (abs_mul_sub_mul_le (hm_bdd (hPb hW_bdd idx₂)) (hm_bdd (hPb hW'_b idx₁))).trans
      (add_le_add ?_ ?_)
    · rw [← integral_sub (bdd_int 1 (hPm hW_meas idx₁) (hPb hW_bdd idx₁))
        (bdd_int 1 (hPm hW'_m idx₁) (hPb hW'_b idx₁))]
      exact abs_integral_le_integral_abs.trans (hfin_diff idx₁)
    · rw [← integral_sub (bdd_int 1 (hPm hW_meas idx₂) (hPb hW_bdd idx₂))
        (bdd_int 1 (hPm hW'_m idx₂) (hPb hW'_b idx₂))]
      exact abs_integral_le_integral_abs.trans (hfin_diff idx₂)
  have hcov_m : |∫ ω, P W idx₁ ω * P W idx₂ ω ∂μ -
      (∫ ω, P W idx₁ ω ∂μ) * (∫ ω, P W idx₂ ω ∂μ)| ≤ 8 * B_m := by
    have hk' : (k₁ : ℝ) + (k₂ : ℝ) ≤ 4 := by exact_mod_cast hk
    have h8 : 2 * E ≤ 8 * B_m := by
      rw [show 2 * E = 2 * ((k₁ : ℝ) + (k₂ : ℝ)) * B_m by dsimp only [E]; ring]
      exact mul_le_mul_of_nonneg_right (by linarith) hBm_nn
    rw [show ∫ ω, P W idx₁ ω * P W idx₂ ω ∂μ - (∫ ω, P W idx₁ ω ∂μ) * (∫ ω, P W idx₂ ω ∂μ) =
        (∫ ω, P W idx₁ ω * P W idx₂ ω ∂μ - ∫ ω, P W' idx₁ ω * P W' idx₂ ω ∂μ) -
        ((∫ ω, P W idx₁ ω ∂μ) * (∫ ω, P W idx₂ ω ∂μ) -
          (∫ ω, P W' idx₁ ω ∂μ) * (∫ ω, P W' idx₂ ω ∂μ)) by rw [hcov0]; ring]
    exact (abs_sub _ _).trans (by linarith)
  have hm_rpow : (m : ℝ) ^ (-A) ≤ (4 : ℝ) ^ A * (d : ℝ) ^ (-A) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hd4 : (d : ℝ) / 4 ≤ m := by
      have : (d : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : d ≤ 4 * m)
      linarith
    rw [Real.rpow_neg hm_pos.le, Real.rpow_neg hd_pos.le]
    refine (inv_anti₀ (Real.rpow_pos_of_pos (by positivity) A)
      (Real.rpow_le_rpow (by positivity) hd4 hA.le)).trans_eq ?_
    rw [Real.div_rpow hd_pos.le (by positivity), inv_div, div_eq_mul_inv]
  exact hcov_m.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm_rpow hC₁) (by positivity)).trans_eq (by ring))

private lemma sum_finset_gap_quad_le {α : Type*} {n : ℕ} {f : ℕ → ℝ} (hf : ∀ d, 0 ≤ f d)
    (M' : Finset α) (g : α → ℕ) (φ : α → ℕ × ℕ × ℕ)
    (hinj : ∀ u ∈ M', ∀ v ∈ M', g u = g v → φ u = φ v → u = v)
    (hmem : ∀ v ∈ M', g v < n ∧ (φ v).1 < n ∧ (φ v).2.1 ≤ g v ∧ (φ v).2.2 ≤ g v) :
    ∑ v ∈ M', f (g v) ≤ (n : ℝ) * ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ 2 * f d := by
  let B : Finset (Σ _ : ℕ, ℕ × ℕ × ℕ) := (Finset.range n).sigma fun d ↦
    Finset.range n ×ˢ Finset.range (d + 1) ×ˢ Finset.range (d + 1)
  let ψ (v : α) : Σ _ : ℕ, ℕ × ℕ × ℕ := ⟨g v, φ v⟩
  have hinj' : Set.InjOn ψ M' := fun u hu v hv h ↦ by
    have h1 := Sigma.mk.inj_iff.mp h; exact hinj u hu v hv h1.1 (heq_iff_eq.mp h1.2)
  have hB : ∀ v ∈ M', ψ v ∈ B := fun v hv ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hmem v hv
    simp only [B, ψ, Finset.mem_sigma, Finset.mem_product, Finset.mem_range]; omega
  refine ((Finset.sum_image (f := fun q : Σ _ : ℕ, ℕ × ℕ × ℕ ↦ f q.1) hinj').symm.le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hB) fun q _ _ ↦
      hf q.1)).trans_eq ?_
  rw [Finset.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  dsimp only; rw [Finset.sum_const, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, nsmul_eq_mul]; push_cast; ring

private lemma sum_orderedPairs_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : ℤ → Ω → ℝ) {A Kcov p : ℝ} {n : ℕ}
    (hA : 1 < A) (hKcov : 0 ≤ Kcov) (hp0 : 0 < p) (hp1 : p ≤ 1) (hn : 1 ≤ n)
    (hW_meas : ∀ t, Measurable (W t)) (hW_bdd : ∀ t ω, |W t ω| ≤ 1)
    (hW_l1 : ∀ t, ∫ ω, |W t ω| ∂μ ≤ 2 * p)
    (hcov11 : ∀ s t : ℤ, 3 ≤ (t - s).toNat →
      |∫ ω, W s ω * W t ω ∂μ| ≤ Kcov * (((t - s).toNat : ℕ) : ℝ) ^ (-A)) :
    ∑ q ∈ (Finset.Icc (1 : ℤ) (n : ℤ) ×ˢ Finset.Icc (1 : ℤ) (n : ℤ)).filter
        (fun q ↦ q.1 ≤ q.2), |∫ ω, W q.1 ω * W q.2 ω ∂μ| ≤
      (n : ℝ) * (8 + Kcov * (2 : ℝ) ^ A / (A - 1)) * p ^ (1 - 1 / A) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let P₂ := (Finset.Icc (1 : ℤ) (n : ℤ) ×ˢ Finset.Icc (1 : ℤ) (n : ℤ)).filter fun q ↦ q.1 ≤ q.2
  let fpair (d : ℕ) : ℝ := min (2 * p) (if 3 ≤ d then Kcov * (d : ℝ) ^ (-A) else 2 * p)
  have hfpair_nn (d : ℕ) : 0 ≤ fpair d := le_min (by positivity) (by split_ifs <;> positivity)
  have hpt : ∀ q ∈ P₂, |∫ ω, W q.1 ω * W q.2 ω ∂μ| ≤ fpair (q.2 - q.1).toNat := fun q _ ↦ by
    have h2p : |∫ ω, W q.1 ω * W q.2 ω ∂μ| ≤ 2 * p :=
      abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (g := fun ω ↦ |W q.1 ω|)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (bdd_int 1 (Z := fun ω ↦ |W q.1 ω|) (continuous_abs.measurable.comp (hW_meas q.1))
          fun ω ↦ by rw [abs_of_nonneg (abs_nonneg _)]; exact hW_bdd q.1 ω)
        (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left (hW_bdd q.2 ω) (abs_nonneg _)).trans (by simp))).trans
        (hW_l1 q.1))
    refine le_min h2p ?_; split_ifs with hd3; exacts [hcov11 q.1 q.2 hd3, h2p]
  let φP (q : ℤ × ℤ) : ℕ × ℕ := ((q.2 - q.1).toNat, (q.1 - 1).toNat)
  have hinjP : Set.InjOn φP P₂ := fun q₁ hq₁ q₂ hq₂ h ↦ by
    obtain ⟨m₁, o₁⟩ := Finset.mem_filter.mp hq₁; obtain ⟨m₂, o₂⟩ := Finset.mem_filter.mp hq₂
    simp only [Finset.mem_product, Finset.mem_Icc] at m₁ m₂
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    dsimp only [φP] at h1 h2; exact Prod.ext (by omega) (by omega)
  have hmemP : ∀ q ∈ P₂, φP q ∈ Finset.range n ×ˢ Finset.range n := fun q hq ↦ by
    obtain ⟨m, o⟩ := Finset.mem_filter.mp hq
    simp only [Finset.mem_product, Finset.mem_Icc] at m
    simp only [φP, Finset.mem_product, Finset.mem_range]; omega
  calc ∑ q ∈ P₂, |∫ ω, W q.1 ω * W q.2 ω ∂μ|
      ≤ ∑ r ∈ Finset.range n ×ˢ Finset.range n, fpair r.1 :=
        (Finset.sum_le_sum hpt).trans
          ((Finset.sum_image (f := fun r : ℕ × ℕ ↦ fpair r.1) hinjP).symm.le.trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmemP)
              fun r _ _ ↦ hfpair_nn r.1))
    _ = (n : ℝ) * ∑ d ∈ Finset.range ((n - 1) + 1), ((d : ℝ) + 1) ^ 0 * fpair d := by
        rw [show (n - 1) + 1 = n by omega, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        dsimp only; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_zero, one_mul]
    _ ≤ (n : ℝ) * (8 + Kcov * (2 : ℝ) ^ A / (A - 1)) * p ^ (1 - 1 / A) := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left
          ((sum_poly_min_rpow_le (A := A) (M := 2) (K := Kcov) (r := 0)
            (by norm_num; linarith) (by norm_num) hKcov hp0 hp1 (n - 1)).trans_eq ?_) hn_pos.le
        rw [show (2 : ℝ) * (4 : ℝ) ^ (0 + 1) = 8 by norm_num,
          show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num]

private lemma sum_orderedQuads_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℤ → Ω → ℝ} {A Kcov p : ℝ} {n : ℕ}
    (hA : 4 < A) (hKcov : 0 ≤ Kcov) (hp0 : 0 < p) (hp1 : p ≤ 1) (hn : 1 ≤ n)
    (hW_meas : ∀ t, Measurable (W t)) (hW_bdd : ∀ t ω, |W t ω| ≤ 1)
    (hW_mean : ∀ t, ∫ ω, W t ω ∂μ = 0) (hW_l1 : ∀ t, ∫ ω, |W t ω| ∂μ ≤ 2 * p)
    (hcov : ∀ {a₁ b₁ a₂ b₂ : ℤ}, a₁ ≤ b₁ → a₂ ≤ b₂ → 3 ≤ (a₂ - b₁).toNat →
      ∀ (k₁ k₂ : ℕ), k₁ + k₂ ≤ 4 → ∀ (idx₁ : Fin k₁ → ℤ) (idx₂ : Fin k₂ → ℤ),
      (∀ i, idx₁ i ∈ Set.Icc a₁ b₁) → (∀ i, idx₂ i ∈ Set.Icc a₂ b₂) →
      |∫ ω, (∏ i, W (idx₁ i) ω) * (∏ i, W (idx₂ i) ω) ∂μ -
        (∫ ω, ∏ i, W (idx₁ i) ω ∂μ) * (∫ ω, ∏ i, W (idx₂ i) ω ∂μ)| ≤
          Kcov * (((a₂ - b₁).toNat : ℕ) : ℝ) ^ (-A)) :
    ∑ v ∈ orderedQuads (Finset.Icc (1 : ℤ) (n : ℤ)),
        |∫ ω, (∏ i : Fin 4, W (v i) ω) ∂μ| ≤
      3 * ((n : ℝ) * (256 + Kcov * (2 : ℝ) ^ A / (A - 3)) * p ^ (1 - 3 / A)) +
        ((n : ℝ) * (8 + Kcov * (2 : ℝ) ^ A / (A - 1)) * p ^ (1 - 1 / A)) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let S : Finset ℤ := Finset.Icc (1 : ℤ) (n : ℤ)
  have htriv_fin {k : ℕ} (t₀ : ℤ) (idx : Fin k → ℤ) :
      |∫ ω, W t₀ ω * (∏ i : Fin k, W (idx i) ω) ∂μ| ≤ 2 * p :=
    abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (g := fun ω ↦ |W t₀ ω|)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (bdd_int 1 (Z := fun ω ↦ |W t₀ ω|) (continuous_abs.measurable.comp (hW_meas t₀)) fun ω ↦ by
        rw [abs_of_nonneg (abs_nonneg _)]; exact hW_bdd t₀ ω)
      (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_fin_prod_le_one fun i ↦ hW_bdd _ ω)
          (abs_nonneg _)).trans (by simp))).trans (hW_l1 t₀))
  let fquad (d : ℕ) : ℝ := min (4 * p) (if 3 ≤ d then Kcov * (d : ℝ) ^ (-A) else 4 * p)
  have hfquad_nn (d : ℕ) : 0 ≤ fquad d := le_min (by positivity) (by split_ifs <;> positivity)
  have hsum_fquad : (n : ℝ) * ∑ d ∈ Finset.range n, ((d : ℝ) + 1) ^ 2 * fquad d ≤
      (n : ℝ) * (256 + Kcov * (2 : ℝ) ^ A / (A - 3)) * p ^ (1 - 3 / A) := by
    rw [show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((sum_poly_min_rpow_le (A := A) (M := 4) (K := Kcov) (r := 2)
      (by norm_num; linarith) (by norm_num) hKcov hp0 hp1 (n - 1)).trans_eq ?_) hn_pos.le
    rw [show (4 : ℝ) * (4 : ℝ) ^ (2 + 1) = 256 by norm_num,
      show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]
  let G (v : Fin 4 → ℤ) : ℝ := |∫ ω, (∏ i : Fin 4, W (v i) ω) ∂μ|
  have hG_2p (v : Fin 4 → ℤ) : G v ≤ 2 * p := by
    simpa only [G, Fin.prod_univ_succ] using htriv_fin (v 0) (fun i : Fin 3 ↦ v i.succ)
  have hG_triv (v : Fin 4 → ℤ) : G v ≤ 4 * p := by linarith [hG_2p v]
  let k₀ (v : Fin 4 → ℤ) : ℕ := (v 0 - 1).toNat
  let g₁ (v : Fin 4 → ℤ) : ℕ := (v 1 - v 0).toNat
  let g₂ (v : Fin 4 → ℤ) : ℕ := (v 2 - v 1).toNat
  let g₃ (v : Fin 4 → ℤ) : ℕ := (v 3 - v 2).toNat
  have hv_ord {v : Fin 4 → ℤ} (hv : v ∈ orderedQuads S) :
      1 ≤ v 0 ∧ v 0 ≤ v 1 ∧ v 1 ≤ v 2 ∧ v 2 ≤ v 3 ∧ v 3 ≤ (n : ℤ) := by
    obtain ⟨hS, hm⟩ := mem_orderedQuads.mp hv
    exact ⟨(Finset.mem_Icc.mp (hS 0)).1, hm (by decide), hm (by decide), hm (by decide),
      (Finset.mem_Icc.mp (hS 3)).2⟩
  have hrec {u v : Fin 4 → ℤ} (hu : u ∈ orderedQuads S) (hv : v ∈ orderedQuads S)
      (hk : k₀ u = k₀ v) (h1 : g₁ u = g₁ v) (h2 : g₂ u = g₂ v) (h3 : g₃ u = g₃ v) : u = v := by
    have o₁ := hv_ord hu; have o₂ := hv_ord hv; dsimp only [k₀, g₁, g₂, g₃] at hk h1 h2 h3
    funext i; fin_cases i <;> simp <;> omega
  let M₁ := (orderedQuads S).filter fun v ↦ max (g₁ v) (g₂ v) ≤ g₃ v
  let M₂ := (orderedQuads S).filter fun v ↦ max (g₂ v) (g₃ v) ≤ g₁ v
  let M₃ := (orderedQuads S).filter fun v ↦ max (g₁ v) (g₃ v) ≤ g₂ v
  have hM₁_le : ∑ v ∈ M₁, G v ≤
      (n : ℝ) * (256 + Kcov * (2 : ℝ) ^ A / (A - 3)) * p ^ (1 - 3 / A) := by
    refine (Finset.sum_le_sum fun v hv ↦ (?_ : G v ≤ fquad (g₃ v))).trans
      ((sum_finset_gap_quad_le hfquad_nn M₁ g₃ (fun v ↦ (k₀ v, g₁ v, g₂ v))
        (fun u hu v hv hg hφ ↦ hrec (Finset.filter_subset _ _ hu) (Finset.filter_subset _ _ hv)
          (congrArg Prod.fst hφ) (congrArg (Prod.fst ∘ Prod.snd) hφ)
          (congrArg (Prod.snd ∘ Prod.snd) hφ) hg)
        (fun v hv ↦ by
          obtain ⟨hvM, hmax⟩ := Finset.mem_filter.mp hv; have o := hv_ord hvM
          dsimp only [k₀, g₁, g₂, g₃] at hmax ⊢; omega)).trans hsum_fquad)
    have hm := (mem_orderedQuads.mp (Finset.mem_filter.mp hv).1).2
    have o := hv_ord (Finset.mem_filter.mp hv).1
    refine le_min (hG_triv v) ?_; split_ifs with hd3
    · have hc := hcov (a₁ := v 0) (b₁ := v 2) (a₂ := v 3) (b₂ := v 3) (by omega) le_rfl hd3
        3 1 (by omega) (fun i : Fin 3 ↦ v i.castSucc) (fun _ : Fin 1 ↦ v 3)
        (fun i ↦ ⟨hm (Fin.zero_le _),
          hm (Fin.le_iff_val_le_val.mpr (by have := i.isLt; simp; omega))⟩)
        (fun _ ↦ ⟨le_rfl, le_rfl⟩)
      simp only [Fin.prod_univ_one, hW_mean (v 3), mul_zero, sub_zero] at hc
      exact (le_of_eq (congrArg abs (integral_congr_ae (Eventually.of_forall fun ω ↦
        Fin.prod_univ_castSucc fun i : Fin 4 ↦ W (v i) ω)))).trans hc
    · exact hG_triv v
  have hM₂_le : ∑ v ∈ M₂, G v ≤
      (n : ℝ) * (256 + Kcov * (2 : ℝ) ^ A / (A - 3)) * p ^ (1 - 3 / A) := by
    refine (Finset.sum_le_sum fun v hv ↦ (?_ : G v ≤ fquad (g₁ v))).trans
      ((sum_finset_gap_quad_le hfquad_nn M₂ g₁ (fun v ↦ (k₀ v, g₂ v, g₃ v))
        (fun u hu v hv hg hφ ↦ hrec (Finset.filter_subset _ _ hu) (Finset.filter_subset _ _ hv)
          (congrArg Prod.fst hφ) hg (congrArg (Prod.fst ∘ Prod.snd) hφ)
          (congrArg (Prod.snd ∘ Prod.snd) hφ))
        (fun v hv ↦ by
          obtain ⟨hvM, hmax⟩ := Finset.mem_filter.mp hv; have o := hv_ord hvM
          dsimp only [k₀, g₁, g₂, g₃] at hmax ⊢; omega)).trans hsum_fquad)
    have hm := (mem_orderedQuads.mp (Finset.mem_filter.mp hv).1).2
    have o := hv_ord (Finset.mem_filter.mp hv).1
    refine le_min (hG_triv v) ?_; split_ifs with hd3
    · have hc := hcov (a₁ := v 0) (b₁ := v 0) (a₂ := v 1) (b₂ := v 3) le_rfl (by omega) hd3
        1 3 (by omega) (fun _ : Fin 1 ↦ v 0) (fun i : Fin 3 ↦ v i.succ) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
        (fun i ↦ ⟨hm (Fin.le_iff_val_le_val.mpr (by simp)),
          hm (Fin.le_iff_val_le_val.mpr (by have := i.isLt; simp))⟩)
      simp only [Fin.prod_univ_one, hW_mean (v 0), zero_mul, sub_zero] at hc
      exact (le_of_eq (congrArg abs (integral_congr_ae (Eventually.of_forall fun ω ↦
        Fin.prod_univ_succ fun i : Fin 4 ↦ W (v i) ω)))).trans hc
    · exact hG_triv v
  have hP₂_sum := sum_orderedPairs_moment_le (μ := μ) W (by linarith : 1 < A) hKcov hp0 hp1 hn
    hW_meas hW_bdd hW_l1 fun s t hd3 ↦ by
      simpa [Fin.prod_univ_one, hW_mean s] using
        hcov le_rfl le_rfl hd3 1 1 (by omega) (fun _ : Fin 1 ↦ s) (fun _ : Fin 1 ↦ t)
          (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩)
  have hG_pair_prod (v : Fin 4 → ℤ) :
      G v = |∫ ω, (W (v 0) ω * W (v 1) ω) * (W (v 2) ω * W (v 3) ω) ∂μ| :=
    congrArg abs (integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Fin.prod_univ_four]; ring))
  have hM₃_le : ∑ v ∈ M₃, G v ≤
      (n : ℝ) * (256 + Kcov * (2 : ℝ) ^ A / (A - 3)) * p ^ (1 - 3 / A) +
        ((n : ℝ) * (8 + Kcov * (2 : ℝ) ^ A / (A - 1)) * p ^ (1 - 1 / A)) ^ 2 := by
    let covM (v : Fin 4 → ℤ) : ℝ :=
      |∫ ω, (W (v 0) ω * W (v 1) ω) * (W (v 2) ω * W (v 3) ω) ∂μ -
        (∫ ω, W (v 0) ω * W (v 1) ω ∂μ) * (∫ ω, W (v 2) ω * W (v 3) ω ∂μ)|
    let prdM (v : Fin 4 → ℤ) : ℝ :=
      |∫ ω, W (v 0) ω * W (v 1) ω ∂μ| * |∫ ω, W (v 2) ω * W (v 3) ω ∂μ|
    have hsplit_v : ∀ v ∈ M₃, G v ≤ covM v + prdM v := fun v _ ↦ by
      rw [hG_pair_prod v]
      have htri_v := abs_add_le
        (∫ ω, (W (v 0) ω * W (v 1) ω) * (W (v 2) ω * W (v 3) ω) ∂μ -
          (∫ ω, W (v 0) ω * W (v 1) ω ∂μ) * (∫ ω, W (v 2) ω * W (v 3) ω ∂μ))
        ((∫ ω, W (v 0) ω * W (v 1) ω ∂μ) * (∫ ω, W (v 2) ω * W (v 3) ω ∂μ))
      rwa [sub_add_cancel, abs_mul] at htri_v
    have hcovM_le : ∑ v ∈ M₃, covM v ≤
        (n : ℝ) * (256 + Kcov * (2 : ℝ) ^ A / (A - 3)) * p ^ (1 - 3 / A) := by
      refine (Finset.sum_le_sum fun v hv ↦ (?_ : covM v ≤ fquad (g₂ v))).trans
        ((sum_finset_gap_quad_le hfquad_nn M₃ g₂ (fun v ↦ (k₀ v, g₁ v, g₃ v))
          (fun u hu v hv hg hφ ↦ hrec (Finset.filter_subset _ _ hu) (Finset.filter_subset _ _ hv)
            (congrArg Prod.fst hφ) (congrArg (Prod.fst ∘ Prod.snd) hφ) hg
            (congrArg (Prod.snd ∘ Prod.snd) hφ))
          (fun v hv ↦ by
            obtain ⟨hvM, hmax⟩ := Finset.mem_filter.mp hv; have o := hv_ord hvM
            dsimp only [k₀, g₁, g₂, g₃] at hmax ⊢; omega)).trans hsum_fquad)
      have o := hv_ord (Finset.mem_filter.mp hv).1
      have h4p : covM v ≤ 4 * p := by
        have hp1' : |∫ ω, W (v 0) ω * W (v 1) ω ∂μ| ≤ 2 * p := by
          simpa [Fin.prod_univ_one] using htriv_fin (v 0) (fun _ : Fin 1 ↦ v 1)
        have hp2' : |∫ ω, W (v 2) ω * W (v 3) ω ∂μ| ≤ 1 :=
          abs_integral_le_integral_abs.trans <|
            (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const 1) (Eventually.of_forall fun ω ↦
                abs_mul_le_one (hW_bdd _ ω) (hW_bdd _ ω))).trans (by simp)
        have hpq := (le_of_eq (hG_pair_prod v).symm).trans (hG_2p v)
        dsimp only [covM]; refine (abs_sub _ _).trans ?_; rw [abs_mul]
        linarith [(mul_le_mul_of_nonneg_left hp2' (abs_nonneg _)).trans (by simpa using hp1')]
      refine le_min h4p ?_; split_ifs with hd3
      · simpa [covM, Fin.prod_univ_two] using hcov o.2.1 o.2.2.2.1 hd3 2 2 (by omega)
          (fun i : Fin 2 ↦ if i = 0 then v 0 else v 1) (fun i : Fin 2 ↦ if i = 0 then v 2 else v 3)
          (fun i ↦ by split_ifs <;> exact ⟨by omega, by omega⟩)
          (fun i ↦ by split_ifs <;> exact ⟨by omega, by omega⟩)
      · exact h4p
    let P₂ : Finset (ℤ × ℤ) := (S ×ˢ S).filter fun q ↦ q.1 ≤ q.2
    let ψ (v : Fin 4 → ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := ((v 0, v 1), (v 2, v 3))
    have hinjψ : Set.InjOn ψ M₃ := fun u _ v _ h ↦ by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      funext i; fin_cases i
      exacts [congrArg Prod.fst h1, congrArg Prod.snd h1, congrArg Prod.fst h2,
        congrArg Prod.snd h2]
    have hmemψ : ∀ v ∈ M₃, ψ v ∈ P₂ ×ˢ P₂ := fun v hv ↦ by
      obtain ⟨hS, _⟩ := mem_orderedQuads.mp (Finset.mem_filter.mp hv).1
      have o := hv_ord (Finset.mem_filter.mp hv).1
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS 0, hS 1⟩,
        o.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS 2, hS 3⟩, o.2.2.2.1⟩⟩
    have hprdM_le : ∑ v ∈ M₃, prdM v ≤
        ((n : ℝ) * (8 + Kcov * (2 : ℝ) ^ A / (A - 1)) * p ^ (1 - 1 / A)) ^ 2 := by
      let fp (q : (ℤ × ℤ) × (ℤ × ℤ)) : ℝ :=
        |∫ ω, W q.1.1 ω * W q.1.2 ω ∂μ| * |∫ ω, W q.2.1 ω * W q.2.2 ω ∂μ|
      calc ∑ v ∈ M₃, prdM v = ∑ q ∈ M₃.image ψ, fp q := (Finset.sum_image (f := fp) hinjψ).symm
        _ ≤ ∑ q ∈ P₂ ×ˢ P₂, fp q := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmemψ) fun _ _ _ ↦ by positivity
        _ = (∑ q ∈ P₂, |∫ ω, W q.1 ω * W q.2 ω ∂μ|) ^ 2 := by
            rw [Finset.sum_product]; dsimp only [fp]; rw [← Finset.sum_mul_sum, ← sq]
        _ ≤ ((n : ℝ) * (8 + Kcov * (2 : ℝ) ^ A / (A - 1)) * p ^ (1 - 1 / A)) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hP₂_sum 2
    exact (Finset.sum_le_sum hsplit_v).trans
      (Finset.sum_add_distrib.le.trans (add_le_add hcovM_le hprdM_le))
  have hsum_cover : ∑ v ∈ orderedQuads S, G v ≤
      ∑ v ∈ M₁, G v + ∑ v ∈ M₂, G v + ∑ v ∈ M₃, G v := by
    refine (Finset.sum_le_sum fun v _ ↦ (?_ : G v ≤
      (if max (g₁ v) (g₂ v) ≤ g₃ v then G v else 0) +
      (if max (g₂ v) (g₃ v) ≤ g₁ v then G v else 0) +
      (if max (g₁ v) (g₃ v) ≤ g₂ v then G v else 0))).trans ?_
    · have hnn : 0 ≤ G v := abs_nonneg _
      rcases (by omega : max (g₁ v) (g₂ v) ≤ g₃ v ∨ max (g₂ v) (g₃ v) ≤ g₁ v ∨
        max (g₁ v) (g₃ v) ≤ g₂ v) with h | h | h <;> split_ifs <;> linarith
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, ← Finset.sum_filter]
  linarith only [hsum_cover, hM₁_le, hM₂_le, hM₃_le]

/-- Uniform fourth-moment strip bound under Berkes–Hörmann–Schauer $S$-mixing ($A > 4$) at
population strip mass $(4 n)^{-1} \le F(b) - F(a)$. -/
theorem exists_fourth_moment_tsEmpiricalCdf_strip_bound_quarter {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    {δ : ℕ → ℝ} {θ c A : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hA : 4 < A) (hstat : IsIntStationary X μ)
    (hholder : ∀ x y : ℝ, |cdf (μ.map (X 0)) x - cdf (μ.map (X 0)) y| ≤ c * |x - y| ^ θ)
    (hmix : IsSMixingWith X μ (fun m : ℕ ↦ (m : ℝ) ^ (-A / θ)) δ)
    (hδ_bigO : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (a b : ℝ),
      (4 * (n : ℝ))⁻¹ ≤ cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a →
      ∫ ω, (√(n : ℝ) * ((tsEmpiricalCdf X n ω b - tsEmpiricalCdf X n ω a) -
          (cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a))) ^ 4 ∂μ ≤
        C₄ * (cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a) ^ (2 - 3 / A) := by
  obtain ⟨Υ, hfam⟩ := hmix
  obtain ⟨C₁, hC₁, hl1⟩ :=
    exists_strip_indicator_l1_bound_of_isSMixingFamily hθ hc hstat hholder hfam hδ_bigO
  have hA0 : 0 < A := by linarith
  let Kcov : ℝ := 8 * C₁ * (4 : ℝ) ^ A
  have hKcov : 0 ≤ Kcov := by positivity
  let Cquad : ℝ := 256 + Kcov * (2 : ℝ) ^ A / (A - 3)
  let Cpair : ℝ := 8 + Kcov * (2 : ℝ) ^ A / (A - 1)
  have hCquad : 0 ≤ Cquad := add_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
  refine ⟨24 * (12 * Cquad + Cpair ^ 2), by positivity, fun n hn a b hp_lb ↦ ?_⟩
  let Q : Measure ℝ := μ.map (X 0)
  have _hQ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (hfam.measurable_process 0) .univ]; simp⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let p : ℝ := cdf Q b - cdf Q a
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp_lb
  have hab : a < b := by by_contra hle; push Not at hle; linarith [monotone_cdf Q hle]
  have hp1 : p ≤ 1 := by linarith [cdf_le_one Q b, cdf_nonneg Q a]
  let S : Finset ℤ := Finset.Icc (1 : ℤ) (n : ℤ)
  let W (t : ℤ) (ω : Ω) : ℝ := (Set.Ioc a b).indicator (1 : ℝ → ℝ) (X t ω) - p
  have hW_meas (t : ℤ) : Measurable (W t) :=
    ((measurable_const.indicator measurableSet_Ioc).comp (hfam.measurable_process t)).sub
      measurable_const
  have hW_bdd (t : ℤ) (ω : Ω) : |W t ω| ≤ 1 := by
    dsimp only [W]; by_cases h : X t ω ∈ Set.Ioc a b <;>
      exact abs_sub_le_iff.mpr (by simp [h]; constructor <;> linarith)
  have hI_int (t : ℤ) : Integrable (fun ω ↦ (Set.Ioc a b).indicator (1 : ℝ → ℝ) (X t ω)) μ :=
    bdd_int 1 ((measurable_const.indicator measurableSet_Ioc).comp (hfam.measurable_process t))
      fun ω ↦ by by_cases h : X t ω ∈ Set.Ioc a b <;> simp [h]
  have hI_mean (t : ℤ) : ∫ ω, (Set.Ioc a b).indicator (1 : ℝ → ℝ) (X t ω) ∂μ = p := by
    simpa [p, Q, (hstat.identDistrib_coord t).map_eq] using
      integral_indicator_Ioc_eq_cdf_sub (μ := μ) (hfam.measurable_process t) hab.le
  have hW_mean (t : ℤ) : ∫ ω, W t ω ∂μ = 0 := by
    dsimp only [W]; rw [integral_sub (hI_int t) (integrable_const p), hI_mean t]; simp
  have hW_l1 (t : ℤ) : ∫ ω, |W t ω| ∂μ ≤ 2 * p := by
    have h1 := integral_mono_of_nonneg (f := fun ω ↦ |W t ω|)
      (g := fun ω ↦ (Set.Ioc a b).indicator (1 : ℝ → ℝ) (X t ω) + p)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ((hI_int t).fun_add (integrable_const p))
      (Eventually.of_forall fun ω ↦ by
        dsimp only [W]; by_cases h : X t ω ∈ Set.Ioc a b
        · rw [Set.indicator_of_mem h, Pi.one_apply, abs_of_nonneg (sub_nonneg.mpr hp1)]; linarith
        · rw [Set.indicator_of_notMem h, zero_sub, abs_neg, abs_of_nonneg hp0.le]; linarith)
    rw [integral_add (hI_int t) (integrable_const p), hI_mean t, integral_const,
      probReal_univ (μ := μ), smul_eq_mul, one_mul] at h1; linarith
  have hM_tot := sum_orderedQuads_moment_le hA hKcov hp0 hp1 hn hW_meas hW_bdd hW_mean hW_l1
    fun ha₁ ha₂ hd3 k₁ k₂ hk idx₁ idx₂ h₁ h₂ ↦
      abs_cov_fin_blocks_le hfam hC₁ hA0 hW_meas hW_bdd (hl1 a b hab) ha₁ ha₂ hd3 k₁ k₂ hk idx₁ idx₂
        h₁ h₂
  have hrewrite (ω : Ω) :
      (√(n : ℝ) * ((tsEmpiricalCdf X n ω b - tsEmpiricalCdf X n ω a) - p)) ^ 4 =
        ((n : ℝ) ^ 2)⁻¹ * (∑ t ∈ S, W t ω) ^ 4 := by
    rw [tsEmpiricalCdf_sub_eq_avg_indicator_Ioc X n ω hab.le]
    have hcard : (S.card : ℝ) = n := by simp [S]
    have hsum_eq : (n : ℝ)⁻¹ * ∑ t ∈ S, (Set.Ioc a b).indicator (1 : ℝ → ℝ) (X t ω) - p =
        (n : ℝ)⁻¹ * ∑ t ∈ S, W t ω := by
      simp only [W, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp [hn_pos.ne']
    rw [hsum_eq, mul_pow, mul_pow, show (√(n : ℝ)) ^ 4 = (n : ℝ) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hn_pos.le]]; field_simp [hn_pos.ne']
  have hn_inv_le : (n : ℝ)⁻¹ ≤ 4 * p := by
    have h1 := mul_le_mul_of_nonneg_left hp_lb (by norm_num : (0 : ℝ) ≤ 4)
    rwa [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_mul] at h1
  have hp_quad_term : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * Cquad * p ^ (1 - 3 / A)) ≤
      4 * Cquad * p ^ (2 - 3 / A) := by
    calc ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * Cquad * p ^ (1 - 3 / A))
        = (n : ℝ)⁻¹ * Cquad * p ^ (1 - 3 / A) := by field_simp [hn_pos.ne']
      _ ≤ (4 * p) * Cquad * p ^ (1 - 3 / A) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn_inv_le hCquad)
            (Real.rpow_nonneg hp0.le _)
      _ = 4 * Cquad * p ^ (2 - 3 / A) := by
          rw [show (4 * p) * Cquad * p ^ (1 - 3 / A) =
            4 * Cquad * (p ^ (1 : ℝ) * p ^ (1 - 3 / A)) by rw [Real.rpow_one]; ring,
            ← Real.rpow_add hp0]; congr 2; ring
  have hp_pair_term : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * Cpair * p ^ (1 - 1 / A)) ^ 2 ≤
      Cpair ^ 2 * p ^ (2 - 3 / A) := by
    calc ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * Cpair * p ^ (1 - 1 / A)) ^ 2
        = Cpair ^ 2 * p ^ (2 - 2 / A) := by
          rw [show ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * Cpair * p ^ (1 - 1 / A)) ^ 2 =
            Cpair ^ 2 * (p ^ (1 - 1 / A)) ^ 2 by field_simp [hn_pos.ne']]
          congr 1; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp0.le]; congr 1; push_cast; ring
      _ ≤ Cpair ^ 2 * p ^ (2 - 3 / A) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (by
            have : 2 / A ≤ 3 / A := div_le_div_of_nonneg_right (by norm_num) hA0.le; linarith))
            (sq_nonneg _)
  calc ∫ ω, (√(n : ℝ) * ((tsEmpiricalCdf X n ω b - tsEmpiricalCdf X n ω a) - p)) ^ 4 ∂μ
      = ((n : ℝ) ^ 2)⁻¹ * ∫ ω, (∑ t ∈ S, W t ω) ^ 4 ∂μ := by
        simp_rw [hrewrite]; exact integral_const_mul _ _
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * (24 * ∑ v ∈ orderedQuads S, |∫ ω, (∏ i : Fin 4, W (v i) ω) ∂μ|) :=
        mul_le_mul_of_nonneg_left (abs_integral_pow_four_sum_le_ordered hW_meas hW_bdd)
          (by positivity)
    _ ≤ ((n : ℝ) ^ 2)⁻¹ * (24 * (3 * ((n : ℝ) * Cquad * p ^ (1 - 3 / A)) +
          ((n : ℝ) * Cpair * p ^ (1 - 1 / A)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_tot (by positivity))
          (by positivity)
    _ = 24 * (3 * (((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * Cquad * p ^ (1 - 3 / A))) +
          ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * Cpair * p ^ (1 - 1 / A)) ^ 2) := by ring
    _ ≤ 24 * (12 * Cquad + Cpair ^ 2) * p ^ (2 - 3 / A) := by
        linarith only [hp_quad_term, hp_pair_term]

/-- Uniform fourth-moment strip bound under Berkes–Hörmann–Schauer $S$-mixing ($A > 4$). -/
theorem exists_fourth_moment_tsEmpiricalCdf_strip_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ}
    {δ : ℕ → ℝ} {θ c A : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hA : 4 < A) (hstat : IsIntStationary X μ)
    (hholder : ∀ x y : ℝ, |cdf (μ.map (X 0)) x - cdf (μ.map (X 0)) y| ≤ c * |x - y| ^ θ)
    (hmix : IsSMixingWith X μ (fun m : ℕ ↦ (m : ℝ) ^ (-A / θ)) δ)
    (hδ_bigO : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (a b : ℝ),
      (2 * (n : ℝ))⁻¹ ≤ cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a →
      ∫ ω, (√(n : ℝ) * ((tsEmpiricalCdf X n ω b - tsEmpiricalCdf X n ω a) -
          (cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a))) ^ 4 ∂μ ≤
        C₄ * (cdf (μ.map (X 0)) b - cdf (μ.map (X 0)) a) ^ (2 - 3 / A) := by
  obtain ⟨C₄, hC₄, hquarter⟩ := exists_fourth_moment_tsEmpiricalCdf_strip_bound_quarter
    hθ hc hA hstat hholder hmix hδ_bigO
  refine ⟨C₄, hC₄, fun n hn a b hp ↦ hquarter n hn a b (le_trans ?_ hp)⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact inv_anti₀ (by positivity) (by linarith)

end FourthMomentStripBound

end ProbabilityTheory
