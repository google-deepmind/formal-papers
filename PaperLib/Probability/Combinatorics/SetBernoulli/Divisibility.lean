module

public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic

/-!
# Relative Convergence in Probability and Divisibility Indicators on `setBernoulli`

This module develops three reusable components for probabilistic number theory and combinatorial
probability on Mathlib's set-Bernoulli measure `setBer(u, p)`:

1. **Relative convergence in probability (`TendstoRelInProbability`)**: the filter-general
   predicate that `(μ i).real {ω | ε * |Y i ω| ≤ |X i ω - Y i ω|} → 0` for every `ε > 0`, together
   with almost-everywhere congruence, additive perturbation transfer, Chebyshev relative
   concentration from first and second moments, deterministic Dirac specialization, and nontrivial
   positive and negative witnesses on `ℤ`.
2. **Divisibility hitting indicators on `setBer((Finset.Icc 1 n : Set ℕ), p)`**: the finite set
   `multiplesInIcc n r` of multiples of `r` in `{1, ..., n}`, the bounded measurable indicator
   `hasMultipleInIccIndicator n r` (and its ambient counterpart `hasMultipleIndicator r`), exact
   expectation, product expectation, covariance formulas, the sharp covariance upper bound
   `p * n / lcm(r, s)`, and weighted indicator-sum expectation and variance bounds.
3. **Uniform `p = 1 / 2` powerset bridge and diagonalization**: exact identification of `setBer`
   event probabilities at `p = 1 / 2` with normalized powerset cardinalities, transfer from
   relative convergence in probability to `o(2^n)` bad-subset counts, and diagonalization into a
   single `o(2^n)` exceptional family `E n ⊆ (Finset.Icc 1 n).powerset`.

## Main declarations

- `ProbabilityTheory.TendstoRelInProbability`,
  `ProbabilityTheory.tendstoRelInProbability_def`,
  `ProbabilityTheory.tendstoRelInProbability_iff`,
  `ProbabilityTheory.TendstoRelInProbability.congr_ae`,
  `ProbabilityTheory.TendstoRelInProbability.of_abs_sub_le`,
  `ProbabilityTheory.TendstoRelInProbability.of_variance_div_sq`,
  `ProbabilityTheory.tendstoRelInProbability_dirac_iff`,
  `ProbabilityTheory.exists_tendstoRelInProbability_int`,
  `ProbabilityTheory.exists_not_tendstoRelInProbability_int`: relative convergence in probability.
- `ProbabilityTheory.multiplesInIcc`, `ProbabilityTheory.multiplesInIcc_def`,
  `ProbabilityTheory.mem_multiplesInIcc`, `ProbabilityTheory.multiplesInIcc_zero_left`,
  `ProbabilityTheory.multiplesInIcc_zero_right`, `ProbabilityTheory.multiplesInIcc_subset_Icc`,
  `ProbabilityTheory.card_multiplesInIcc`, `ProbabilityTheory.multiplesInIcc_inter`,
  `ProbabilityTheory.card_multiplesInIcc_union`: multiples of `r` in `{1, ..., n}`.
- `ProbabilityTheory.hasMultipleInIccIndicator`, `ProbabilityTheory.hasMultipleInIccIndicator_def`,
  `ProbabilityTheory.hasMultipleInIccIndicator_eq_ite`,
  `ProbabilityTheory.hasMultipleInIccIndicator_nonneg`,
  `ProbabilityTheory.hasMultipleInIccIndicator_le_one`,
  `ProbabilityTheory.measurable_hasMultipleInIccIndicator`,
  `ProbabilityTheory.memLp_hasMultipleInIccIndicator`,
  `ProbabilityTheory.integrable_hasMultipleInIccIndicator`,
  `ProbabilityTheory.hasMultipleIndicator`, `ProbabilityTheory.hasMultipleIndicator_def`,
  `ProbabilityTheory.hasMultipleIndicator_eq_of_subset`,
  `ProbabilityTheory.hasMultipleIndicator_ae_eq_hasMultipleInIccIndicator`,
  `ProbabilityTheory.integral_hasMultipleInIccIndicator`,
  `ProbabilityTheory.integral_hasMultipleInIccIndicator_mul`,
  `ProbabilityTheory.covariance_hasMultipleInIccIndicator`,
  `ProbabilityTheory.covariance_hasMultipleInIccIndicator_le`,
  `ProbabilityTheory.integral_sum_mul_hasMultipleInIccIndicator`,
  `ProbabilityTheory.variance_sum_mul_hasMultipleInIccIndicator_eq`,
  `ProbabilityTheory.variance_sum_mul_hasMultipleInIccIndicator_le`: divisibility hitting
  indicators, moments, covariances, and weighted-sum variance bounds on `setBernoulli`.
- `ProbabilityTheory.setBernoulli_Icc_half_real_filter`,
  `ProbabilityTheory.isLittleO_card_powerset_filter_of_tendstoRelInProbability`,
  `ProbabilityTheory.exists_powerset_exceptions_of_isLittleO`: uniform `p = 1 / 2` powerset bridge
  and exceptional-set diagonalization.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped Asymptotics ENNReal Finset

/-! ### 1. Relative convergence in probability -/

section RelativeConvergence

variable {ι Ω : Type*} [MeasurableSpace Ω]

/-- Relative convergence in probability: `X i` approximates `Y i` with arbitrarily small relative
error in probability along the filter `l` with respect to the measures `μ i`. -/
def TendstoRelInProbability (l : Filter ι) (μ : ι → Measure Ω) (X Y : ι → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun i ↦ (μ i).real {ω | ε * |Y i ω| ≤ |X i ω - Y i ω|}) l (nhds 0)

/-- Definitional equation for `TendstoRelInProbability`. -/
theorem tendstoRelInProbability_def (l : Filter ι) (μ : ι → Measure Ω) (X Y : ι → Ω → ℝ) :
    TendstoRelInProbability l μ X Y =
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun i ↦ (μ i).real {ω | ε * |Y i ω| ≤ |X i ω - Y i ω|}) l (nhds 0) :=
  rfl

/-- Characterization of `TendstoRelInProbability` in terms of relative tail probabilities. -/
theorem tendstoRelInProbability_iff {l : Filter ι} {μ : ι → Measure Ω} {X Y : ι → Ω → ℝ} :
    TendstoRelInProbability l μ X Y ↔
      ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun i ↦ (μ i).real {ω | ε * |Y i ω| ≤ |X i ω - Y i ω|}) l (nhds 0) :=
  Iff.rfl

/-- Relative convergence in probability is preserved under eventually almost-everywhere equality of
both sequences. -/
theorem TendstoRelInProbability.congr_ae {l : Filter ι} {μ : ι → Measure Ω}
    {X X' Y Y' : ι → Ω → ℝ} (h : TendstoRelInProbability l μ X Y)
    (hX : ∀ᶠ i in l, X i =ᵐ[μ i] X' i) (hY : ∀ᶠ i in l, Y i =ᵐ[μ i] Y' i) :
    TendstoRelInProbability l μ X' Y' := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [hX, hY] with i hXi hYi
  rw [measureReal_def, measureReal_def]
  congr 1
  refine measure_congr ?_
  filter_upwards [hXi, hYi] with ω hXω hYω
  simp [hXω, hYω]

/-- Additive perturbation transfer for relative convergence in probability toward a deterministic
eventually positive scale `y i`. -/
theorem TendstoRelInProbability.of_abs_sub_le {l : Filter ι} {μ : ι → Measure Ω}
    [∀ i, IsFiniteMeasure (μ i)] {X X' : ι → Ω → ℝ} {y E : ι → ℝ}
    (h' : TendstoRelInProbability l μ X' (fun i _ ↦ y i)) (hy : ∀ᶠ i in l, 0 < y i)
    (hE : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, |X i ω - X' i ω| ≤ E i)
    (hE_lim : Filter.Tendsto (fun i ↦ E i / y i) l (nhds 0)) :
    TendstoRelInProbability l μ X (fun i _ ↦ y i) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsmall : ∀ᶠ i in l, E i / y i < ε / 2 :=
    (Metric.tendsto_nhds.mp hE_lim (ε / 2) hε2).mono fun i hi ↦ by
      rw [Real.dist_eq, sub_zero] at hi
      exact lt_of_le_of_lt (le_abs_self _) hi
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (h' (ε / 2) hε2)
  filter_upwards [hy, hE, hsmall] with i hyi hEi hsi
  have hE_lt : E i < (ε / 2) * y i := (div_lt_iff₀ hyi).mp hsi
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top (μ i) _) (measure_mono_ae ?_)
  filter_upwards [hEi] with ω hω hmem
  simp only [abs_of_pos hyi] at hmem ⊢
  have htri : |X i ω - y i| ≤ |X i ω - X' i ω| + |X' i ω - y i| := by
    have hsplit : X i ω - y i = (X i ω - X' i ω) + (X' i ω - y i) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  linarith

/-- Chebyshev relative concentration: if `E[X i] / y i → 1` and `Var(X i) / (y i)^2 → 0` for an
eventually positive scale `y i`, then `X i` converges relatively in probability to `y i`. -/
theorem TendstoRelInProbability.of_variance_div_sq {l : Filter ι} {μ : ι → Measure Ω}
    [∀ i, IsFiniteMeasure (μ i)] {X : ι → Ω → ℝ} {y : ι → ℝ}
    (hy : ∀ᶠ i in l, 0 < y i) (hLp : ∀ᶠ i in l, MemLp (X i) 2 (μ i))
    (hmean : Filter.Tendsto (fun i ↦ (∫ ω, X i ω ∂μ i) / y i) l (nhds 1))
    (hvar : Filter.Tendsto (fun i ↦ variance (X i) (μ i) / (y i) ^ 2) l (nhds 0)) :
    TendstoRelInProbability l μ X (fun i _ ↦ y i) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hclose : ∀ᶠ i in l, |(∫ ω, X i ω ∂μ i) / y i - 1| < ε / 2 :=
    (Metric.tendsto_nhds.mp hmean (ε / 2) hε2).mono fun i hi ↦ by
      simpa [Real.dist_eq] using hi
  have hbound_lim :
      Filter.Tendsto (fun i ↦ (4 / ε ^ 2) * (variance (X i) (μ i) / (y i) ^ 2)) l (nhds 0) := by
    simpa using hvar.const_mul (4 / ε ^ 2)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound_lim
  filter_upwards [hy, hLp, hclose] with i hyi hLpi hci
  have hmean_err : |(∫ ω, X i ω ∂μ i) - y i| < (ε / 2) * y i := by
    have hrew : (∫ ω, X i ω ∂μ i) / y i - 1 = ((∫ ω, X i ω ∂μ i) - y i) / y i := by
      field_simp [hyi.ne']
    rw [hrew, abs_div, abs_of_pos hyi, div_lt_iff₀ hyi] at hci
    exact hci
  have hsub : {ω | ε * |y i| ≤ |X i ω - y i|} ⊆
      {ω | (ε / 2) * y i ≤ |X i ω - ∫ x, X i x ∂μ i|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, abs_of_pos hyi] at hω ⊢
    have htri : |X i ω - y i| ≤ |X i ω - ∫ x, X i x ∂μ i| + |(∫ x, X i x ∂μ i) - y i| := by
      have hsplit : X i ω - y i = (X i ω - ∫ x, X i x ∂μ i) + ((∫ x, X i x ∂μ i) - y i) := by
        ring
      rw [hsplit]
      exact abs_add_le _ _
    linarith
  have hc_pos : 0 < (ε / 2) * y i := mul_pos hε2 hyi
  have hcheb := meas_ge_le_variance_div_sq hLpi hc_pos
  have hmono : (μ i).real {ω | ε * |y i| ≤ |X i ω - y i|} ≤
      (μ i).real {ω | (ε / 2) * y i ≤ |X i ω - ∫ x, X i x ∂μ i|} :=
    measureReal_mono hsub (measure_ne_top (μ i) _)
  have hcheb_real : (μ i).real {ω | (ε / 2) * y i ≤ |X i ω - ∫ x, X i x ∂μ i|} ≤
      variance (X i) (μ i) / ((ε / 2) * y i) ^ 2 := by
    rw [measureReal_def]
    calc ((μ i) {ω | (ε / 2) * y i ≤ |X i ω - ∫ x, X i x ∂μ i|}).toReal
        ≤ (ENNReal.ofReal (variance (X i) (μ i) / ((ε / 2) * y i) ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = variance (X i) (μ i) / ((ε / 2) * y i) ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
  have halg : variance (X i) (μ i) / ((ε / 2) * y i) ^ 2 =
      (4 / ε ^ 2) * (variance (X i) (μ i) / (y i) ^ 2) := by
    field_simp [hε.ne', hyi.ne']
    ring
  exact hmono.trans (hcheb_real.trans_eq halg)

/-- Deterministic specialization of `TendstoRelInProbability` to Dirac point masses: relative
convergence in probability to an eventually positive deterministic scale `y i` is equivalent to
`X i (a i) / y i → 1`. -/
theorem tendstoRelInProbability_dirac_iff [MeasurableSingletonClass Ω] {l : Filter ι}
    {a : ι → Ω} {X : ι → Ω → ℝ} {y : ι → ℝ} (hy : ∀ᶠ i in l, 0 < y i) :
    TendstoRelInProbability l (fun i ↦ Measure.dirac (a i)) X (fun i _ ↦ y i) ↔
      Filter.Tendsto (fun i ↦ X i (a i) / y i) l (nhds 1) := by
  have hreal (ε : ℝ) (i : ι) :
      (Measure.dirac (a i)).real {ω | ε * |y i| ≤ |X i ω - y i|} =
        if ε * |y i| ≤ |X i (a i) - y i| then 1 else 0 := by
    rw [measureReal_def, Measure.dirac_apply (a i)]
    by_cases hmem : ε * |y i| ≤ |X i (a i) - y i|
    · simp [Set.indicator_of_mem, hmem]
    · simp [Set.indicator_of_notMem, hmem]
  rw [tendstoRelInProbability_iff, Metric.tendsto_nhds]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · have hlt : ∀ᶠ i in l,
        (Measure.dirac (a i)).real {ω | ε * |y i| ≤ |X i ω - y i|} < 1 / 2 :=
      (h ε hε).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hy, hlt] with i hyi hlti
    rw [hreal] at hlti
    have hnot : ¬ (ε * |y i| ≤ |X i (a i) - y i|) := by
      intro hge
      simp [hge] at hlti
      norm_num at hlti
    have hlt_abs : |X i (a i) - y i| < ε * y i := by
      simpa [abs_of_pos hyi] using not_le.mp hnot
    rw [Real.dist_eq]
    have hrew : X i (a i) / y i - 1 = (X i (a i) - y i) / y i := by field_simp [hyi.ne']
    rw [hrew, abs_div, abs_of_pos hyi, div_lt_iff₀ hyi]
    exact hlt_abs
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hy, h ε hε] with i hyi hdist
    rw [Real.dist_eq] at hdist
    have hrew : X i (a i) / y i - 1 = (X i (a i) - y i) / y i := by field_simp [hyi.ne']
    rw [hrew, abs_div, abs_of_pos hyi, div_lt_iff₀ hyi] at hdist
    simp [abs_of_pos hyi, not_le.mpr hdist]

/-- Positive `[Nontrivial]` witness for `TendstoRelInProbability` on `ℤ` with `Measure.dirac 0`. -/
theorem exists_tendstoRelInProbability_int :
    ∃ (X Y : ℕ → ℤ → ℝ),
      TendstoRelInProbability Filter.atTop (fun _ ↦ Measure.dirac (0 : ℤ)) X Y := by
  refine ⟨fun n _ ↦ (n : ℝ) + 2, fun n _ ↦ (n : ℝ) + 1, ?_⟩
  rw [tendstoRelInProbability_dirac_iff (Filter.Eventually.of_forall fun n ↦ by positivity)]
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h1
  refine h1.congr fun n ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [hpos.ne']
  ring

/-- Negative `[Nontrivial]` witness refuting `TendstoRelInProbability` on `ℤ` with
`Measure.dirac 0`. -/
theorem exists_not_tendstoRelInProbability_int :
    ∃ (X Y : ℕ → ℤ → ℝ),
      ¬ TendstoRelInProbability Filter.atTop (fun _ ↦ Measure.dirac (0 : ℤ)) X Y := by
  refine ⟨fun n _ ↦ 2 * ((n : ℝ) + 1), fun n _ ↦ (n : ℝ) + 1, ?_⟩
  rw [tendstoRelInProbability_dirac_iff (Filter.Eventually.of_forall fun n ↦ by positivity)]
  intro hlim
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ (2 : ℝ)) Filter.atTop (nhds 1) := by
    refine hlim.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hpos.ne']
  have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hconst
  norm_num at h21

end RelativeConvergence

/-! ### 2. Multiples in `{1, ..., n}` and divisibility hitting indicators on `setBernoulli` -/

section DivisibilityIndicators

/-- The finite set of multiples of `r` lying in `{1, ..., n}`. -/
def multiplesInIcc (n r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (r ∣ ·)

/-- Definitional equation for `multiplesInIcc`. -/
theorem multiplesInIcc_def (n r : ℕ) :
    multiplesInIcc n r = (Finset.Icc 1 n).filter (r ∣ ·) :=
  rfl

/-- Membership characterization for `multiplesInIcc`. -/
@[simp, grind =]
theorem mem_multiplesInIcc {n r m : ℕ} :
    m ∈ multiplesInIcc n r ↔ 1 ≤ m ∧ m ≤ n ∧ r ∣ m := by
  simp [multiplesInIcc, and_assoc]

/-- There are no multiples of `r` in `{1, ..., 0}`. -/
@[simp]
theorem multiplesInIcc_zero_left (r : ℕ) : multiplesInIcc 0 r = ∅ := by
  ext m
  simp only [mem_multiplesInIcc, Finset.notMem_empty, iff_false]
  omega

/-- There are no multiples of `0` in `{1, ..., n}`. -/
@[simp]
theorem multiplesInIcc_zero_right (n : ℕ) : multiplesInIcc n 0 = ∅ := by
  ext m
  simp only [mem_multiplesInIcc, zero_dvd_iff, Finset.notMem_empty, iff_false]
  omega

/-- Every multiple of `r` in `{1, ..., n}` lies in `Finset.Icc 1 n`. -/
theorem multiplesInIcc_subset_Icc (n r : ℕ) : multiplesInIcc n r ⊆ Finset.Icc 1 n :=
  Finset.filter_subset _ _

/-- For `1 ≤ r`, the number of multiples of `r` in `{1, ..., n}` equals `n / r`. -/
theorem card_multiplesInIcc (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (multiplesInIcc n r).card = n / r := by
  have hr0 : r ≠ 0 := by omega
  have heq : multiplesInIcc n r = (Finset.Icc 1 (n / r)).image (r * ·) := by
    ext m
    simp only [mem_multiplesInIcc, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨hm1, hmn, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have hk : k = 0 := by omega
        subst hk
        omega
      · exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by simpa [mul_comm] using hmn)
    · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
      refine ⟨?_, ?_, dvd_mul_right r k⟩
      · exact Nat.mul_pos (by omega) (by omega)
      · exact (Nat.mul_le_mul_left r hkn).trans (Nat.mul_div_le n r)
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hr0), Nat.card_Icc,
    Nat.add_sub_cancel]

/-- The intersection of multiples of `r` and multiples of `s` in `{1, ..., n}` is the set of
multiples of `Nat.lcm r s` in `{1, ..., n}`. -/
@[simp]
theorem multiplesInIcc_inter (n r s : ℕ) :
    multiplesInIcc n r ∩ multiplesInIcc n s = multiplesInIcc n (Nat.lcm r s) := by
  ext m
  simp only [Finset.mem_inter, mem_multiplesInIcc, Nat.lcm_dvd_iff]
  tauto

/-- Inclusion-exclusion cardinality of the union of multiples of `r` and `s` in `{1, ..., n}`. -/
theorem card_multiplesInIcc_union (n : ℕ) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (multiplesInIcc n r ∪ multiplesInIcc n s).card = n / r + n / s - n / Nat.lcm r s := by
  have hlcm : 1 ≤ Nat.lcm r s := Nat.lcm_pos hr hs
  have hadd := Finset.card_union_add_card_inter (multiplesInIcc n r) (multiplesInIcc n s)
  rw [multiplesInIcc_inter, card_multiplesInIcc n hr, card_multiplesInIcc n hs,
    card_multiplesInIcc n hlcm] at hadd
  omega

/-- Indicator of the event that a set `S : Set ℕ` contains at least one multiple of `r` in
`{1, ..., n}`. -/
noncomputable def hasMultipleInIccIndicator (n r : ℕ) (S : Set ℕ) : ℝ :=
  Set.indicator {S : Set ℕ | ¬ Disjoint (multiplesInIcc n r : Set ℕ) S} 1 S

/-- Definitional equation for `hasMultipleInIccIndicator`. -/
theorem hasMultipleInIccIndicator_def (n r : ℕ) (S : Set ℕ) :
    hasMultipleInIccIndicator n r S =
      Set.indicator {S : Set ℕ | ¬ Disjoint (multiplesInIcc n r : Set ℕ) S} 1 S :=
  rfl

/-- Explicit `if`-expression form of `hasMultipleInIccIndicator`. -/
theorem hasMultipleInIccIndicator_eq_ite (n r : ℕ) (S : Set ℕ) :
    hasMultipleInIccIndicator n r S =
      by classical exact if ¬ Disjoint (multiplesInIcc n r : Set ℕ) S then 1 else 0 := by
  classical
  simp [hasMultipleInIccIndicator, Set.indicator_apply]

@[simp]
theorem hasMultipleInIccIndicator_of_not_disjoint {n r : ℕ} {S : Set ℕ}
    (h : ¬ Disjoint (multiplesInIcc n r : Set ℕ) S) :
    hasMultipleInIccIndicator n r S = 1 := by
  simp [hasMultipleInIccIndicator, h]

@[simp]
theorem hasMultipleInIccIndicator_of_disjoint {n r : ℕ} {S : Set ℕ}
    (h : Disjoint (multiplesInIcc n r : Set ℕ) S) :
    hasMultipleInIccIndicator n r S = 0 := by
  simp [hasMultipleInIccIndicator, h]

/-- `hasMultipleInIccIndicator n r S` is nonnegative. -/
theorem hasMultipleInIccIndicator_nonneg (n r : ℕ) (S : Set ℕ) :
    0 ≤ hasMultipleInIccIndicator n r S :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) S

/-- `hasMultipleInIccIndicator n r S` is at most `1`. -/
theorem hasMultipleInIccIndicator_le_one (n r : ℕ) (S : Set ℕ) :
    hasMultipleInIccIndicator n r S ≤ 1 := by
  by_cases h : Disjoint (multiplesInIcc n r : Set ℕ) S
  · simp [h]
  · simp [h]

/-- `hasMultipleInIccIndicator n r` is measurable on `Set ℕ`. -/
@[fun_prop]
theorem measurable_hasMultipleInIccIndicator (n r : ℕ) :
    Measurable (hasMultipleInIccIndicator n r) := by
  have hm : MeasurableSet {S : Set ℕ | ¬ Disjoint (multiplesInIcc n r : Set ℕ) S} :=
    (measurableSet_disjoint_finset (multiplesInIcc n r)).compl
  exact measurable_const.indicator hm

/-- `hasMultipleInIccIndicator n r` belongs to `L^q(μ)` for every finite measure `μ` and exponent
`q : ℝ≥0∞`. -/
theorem memLp_hasMultipleInIccIndicator (n r : ℕ) (μ : Measure (Set ℕ)) [IsFiniteMeasure μ]
    (q : ℝ≥0∞) :
    MemLp (hasMultipleInIccIndicator n r) q μ :=
  (memLp_const (1 : ℝ)).indicator
    (measurableSet_disjoint_finset (multiplesInIcc n r)).compl.nullMeasurableSet

/-- `hasMultipleInIccIndicator n r` is integrable with respect to every finite measure `μ`. -/
theorem integrable_hasMultipleInIccIndicator (n r : ℕ) (μ : Measure (Set ℕ)) [IsFiniteMeasure μ] :
    Integrable (hasMultipleInIccIndicator n r) μ :=
  (integrable_const (1 : ℝ)).indicator (measurableSet_disjoint_finset (multiplesInIcc n r)).compl

/-- Ambient indicator of the event that a set `S : Set ℕ` contains some multiple of `r`. -/
noncomputable def hasMultipleIndicator (r : ℕ) (S : Set ℕ) : ℝ :=
  Set.indicator {S : Set ℕ | ∃ a ∈ S, r ∣ a} 1 S

/-- Definitional equation for `hasMultipleIndicator`. -/
theorem hasMultipleIndicator_def (r : ℕ) (S : Set ℕ) :
    hasMultipleIndicator r S = Set.indicator {S : Set ℕ | ∃ a ∈ S, r ∣ a} 1 S :=
  rfl

@[simp]
theorem hasMultipleIndicator_of_exists {r : ℕ} {S : Set ℕ} (h : ∃ a ∈ S, r ∣ a) :
    hasMultipleIndicator r S = 1 := by
  simp [hasMultipleIndicator, h]

@[simp]
theorem hasMultipleIndicator_of_not_exists {r : ℕ} {S : Set ℕ} (h : ¬ ∃ a ∈ S, r ∣ a) :
    hasMultipleIndicator r S = 0 := by
  simp [hasMultipleIndicator, h]

/-- On subsets `S ⊆ Finset.Icc 1 n`, the ambient indicator `hasMultipleIndicator r` coincides with
`hasMultipleInIccIndicator n r`. -/
theorem hasMultipleIndicator_eq_of_subset {n r : ℕ} {S : Set ℕ}
    (hS : S ⊆ (Finset.Icc 1 n : Set ℕ)) :
    hasMultipleIndicator r S = hasMultipleInIccIndicator n r S := by
  have hiff : (∃ a ∈ S, r ∣ a) ↔ ¬ Disjoint (multiplesInIcc n r : Set ℕ) S := by
    rw [Set.not_disjoint_iff]
    constructor
    · rintro ⟨a, haS, hra⟩
      have haIcc : a ∈ Finset.Icc 1 n := hS haS
      rw [Finset.mem_Icc] at haIcc
      exact ⟨a, by simp [haIcc.1, haIcc.2, hra], haS⟩
    · rintro ⟨a, haM, haS⟩
      rw [Finset.mem_coe, mem_multiplesInIcc] at haM
      exact ⟨a, haS, haM.2.2⟩
  by_cases h : ∃ a ∈ S, r ∣ a
  · rw [hasMultipleIndicator_of_exists h, hasMultipleInIccIndicator_of_not_disjoint (hiff.mp h)]
  · rw [hasMultipleIndicator_of_not_exists h,
      hasMultipleInIccIndicator_of_disjoint (not_not.mp (mt hiff.mpr h))]

/-- Almost-everywhere equality between `hasMultipleIndicator r` and `hasMultipleInIccIndicator n r`
under `setBer((Finset.Icc 1 n : Set ℕ), p)`. -/
theorem hasMultipleIndicator_ae_eq_hasMultipleInIccIndicator (n r : ℕ) (p : unitInterval) :
    hasMultipleIndicator r =ᵐ[setBer((Finset.Icc 1 n : Set ℕ), p)]
      hasMultipleInIccIndicator n r := by
  filter_upwards [setBernoulli_ae_subset (u := (Finset.Icc 1 n : Set ℕ)) (p := p)] with S hS
  exact hasMultipleIndicator_eq_of_subset hS

/-- Exact expectation of `hasMultipleInIccIndicator n r` under `setBer(Icc 1 n, p)`. -/
theorem integral_hasMultipleInIccIndicator (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (p : unitInterval) :
    ∫ S, hasMultipleInIccIndicator n r S ∂setBer((Finset.Icc 1 n : Set ℕ), p) =
      1 - (1 - (p : ℝ)) ^ (n / r) := by
  have hm : MeasurableSet {S : Set ℕ | Disjoint (multiplesInIcc n r : Set ℕ) S} :=
    measurableSet_disjoint_finset (multiplesInIcc n r)
  have hcompl : {S : Set ℕ | ¬ Disjoint (multiplesInIcc n r : Set ℕ) S} =
      {S : Set ℕ | Disjoint (multiplesInIcc n r : Set ℕ) S}ᶜ := rfl
  simp_rw [hasMultipleInIccIndicator_def]
  rw [hcompl, integral_indicator_one hm.compl, probReal_compl_eq_one_sub hm,
    setBernoulli_real_disjoint_finset p (Finset.coe_subset.mpr (multiplesInIcc_subset_Icc n r)),
    card_multiplesInIcc n hr]

/-- Exact second-moment product expectation of `hasMultipleInIccIndicator n r` and
`hasMultipleInIccIndicator n s` under `setBer(Icc 1 n, p)`. -/
theorem integral_hasMultipleInIccIndicator_mul (n : ℕ) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (p : unitInterval) :
    ∫ S, hasMultipleInIccIndicator n r S * hasMultipleInIccIndicator n s S
        ∂setBer((Finset.Icc 1 n : Set ℕ), p) =
      1 - (1 - (p : ℝ)) ^ (n / r) - (1 - (p : ℝ)) ^ (n / s) +
        (1 - (p : ℝ)) ^ (n / r + n / s - n / Nat.lcm r s) := by
  let μ := setBer((Finset.Icc 1 n : Set ℕ), p)
  let Dr : Set (Set ℕ) := {S | Disjoint (multiplesInIcc n r : Set ℕ) S}
  let Ds : Set (Set ℕ) := {S | Disjoint (multiplesInIcc n s : Set ℕ) S}
  let Du : Set (Set ℕ) := {S | Disjoint ((multiplesInIcc n r ∪ multiplesInIcc n s : Finset ℕ) :
    Set ℕ) S}
  have hDu_eq : Du = Dr ∩ Ds := by
    ext S
    simp [Du, Dr, Ds, Finset.coe_union]
  have hmDr : MeasurableSet Dr := measurableSet_disjoint_finset _
  have hmDs : MeasurableSet Ds := measurableSet_disjoint_finset _
  have hmDu : MeasurableSet Du := measurableSet_disjoint_finset _
  have hpt : (fun S ↦ hasMultipleInIccIndicator n r S * hasMultipleInIccIndicator n s S) =
      fun S ↦ ((1 : ℝ) - Dr.indicator 1 S - Ds.indicator 1 S) + Du.indicator 1 S := by
    ext S
    rw [hDu_eq]
    by_cases h1 : Disjoint (multiplesInIcc n r : Set ℕ) S <;>
      by_cases h2 : Disjoint (multiplesInIcc n s : Set ℕ) S <;>
      simp [Dr, Ds, h1, h2]
  have hi1 : Integrable (fun _ : Set ℕ ↦ (1 : ℝ)) μ := integrable_const 1
  have hir : Integrable (fun S : Set ℕ ↦ Dr.indicator (1 : Set ℕ → ℝ) S) μ :=
    (integrable_const 1).indicator hmDr
  have his : Integrable (fun S : Set ℕ ↦ Ds.indicator (1 : Set ℕ → ℝ) S) μ :=
    (integrable_const 1).indicator hmDs
  have hiu : Integrable (fun S : Set ℕ ↦ Du.indicator (1 : Set ℕ → ℝ) S) μ :=
    (integrable_const 1).indicator hmDu
  have hi12 : Integrable (fun S : Set ℕ ↦ (1 : ℝ) - Dr.indicator 1 S) μ := hi1.sub hir
  have hi123 : Integrable (fun S : Set ℕ ↦ (1 : ℝ) - Dr.indicator 1 S - Ds.indicator 1 S) μ :=
    hi12.sub his
  change ∫ S, hasMultipleInIccIndicator n r S * hasMultipleInIccIndicator n s S ∂μ = _
  rw [hpt, integral_add hi123 hiu, integral_sub hi12 his, integral_sub hi1 hir,
    integral_const, probReal_univ, one_smul,
    integral_indicator_one hmDr, integral_indicator_one hmDs, integral_indicator_one hmDu]
  have hsub_u : ((multiplesInIcc n r ∪ multiplesInIcc n s : Finset ℕ) : Set ℕ) ⊆
      (Finset.Icc 1 n : Set ℕ) :=
    Finset.coe_subset.mpr (Finset.union_subset (multiplesInIcc_subset_Icc n r)
      (multiplesInIcc_subset_Icc n s))
  rw [setBernoulli_real_disjoint_finset p (Finset.coe_subset.mpr (multiplesInIcc_subset_Icc n r)),
    setBernoulli_real_disjoint_finset p (Finset.coe_subset.mpr (multiplesInIcc_subset_Icc n s)),
    setBernoulli_real_disjoint_finset p hsub_u,
    card_multiplesInIcc n hr, card_multiplesInIcc n hs, card_multiplesInIcc_union n hr hs]

/-- Exact covariance of `hasMultipleInIccIndicator n r` and `hasMultipleInIccIndicator n s` under
`setBer(Icc 1 n, p)`. -/
theorem covariance_hasMultipleInIccIndicator (n : ℕ) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (p : unitInterval) :
    cov[hasMultipleInIccIndicator n r, hasMultipleInIccIndicator n s;
        setBer((Finset.Icc 1 n : Set ℕ), p)] =
      (1 - (p : ℝ)) ^ (n / r + n / s - n / Nat.lcm r s) *
        (1 - (1 - (p : ℝ)) ^ (n / Nat.lcm r s)) := by
  let μ := setBer((Finset.Icc 1 n : Set ℕ), p)
  rw [covariance_eq_sub (memLp_hasMultipleInIccIndicator n r μ 2)
    (memLp_hasMultipleInIccIndicator n s μ 2)]
  change (∫ S, hasMultipleInIccIndicator n r S * hasMultipleInIccIndicator n s S ∂μ) -
      (∫ S, hasMultipleInIccIndicator n r S ∂μ) * (∫ S, hasMultipleInIccIndicator n s S ∂μ) = _
  rw [integral_hasMultipleInIccIndicator_mul n hr hs p,
    integral_hasMultipleInIccIndicator n hr p,
    integral_hasMultipleInIccIndicator n hs p]
  have hle_r : r ≤ Nat.lcm r s := Nat.le_of_dvd (Nat.lcm_pos hr hs) (Nat.dvd_lcm_left r s)
  have hle_div : n / Nat.lcm r s ≤ n / r := Nat.div_le_div_left hle_r (by omega)
  have hexp : n / r + n / s - n / Nat.lcm r s + n / Nat.lcm r s = n / r + n / s :=
    Nat.sub_add_cancel (hle_div.trans (Nat.le_add_right _ _))
  have hpow : (1 - (p : ℝ)) ^ (n / r + n / s - n / Nat.lcm r s) *
      (1 - (p : ℝ)) ^ (n / Nat.lcm r s) =
      (1 - (p : ℝ)) ^ (n / r) * (1 - (p : ℝ)) ^ (n / s) := by
    rw [← pow_add, hexp, pow_add]
  linarith

/-- Sharp upper bound on the covariance of `hasMultipleInIccIndicator n r` and
`hasMultipleInIccIndicator n s` under `setBer(Icc 1 n, p)`. -/
theorem covariance_hasMultipleInIccIndicator_le (n : ℕ) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (p : unitInterval) :
    cov[hasMultipleInIccIndicator n r, hasMultipleInIccIndicator n s;
        setBer((Finset.Icc 1 n : Set ℕ), p)] ≤
      (p : ℝ) * (n : ℝ) / (Nat.lcm r s : ℝ) := by
  rw [covariance_hasMultipleInIccIndicator n hr hs p]
  have hp0 : 0 ≤ (p : ℝ) := p.property.1
  have hp1 : (p : ℝ) ≤ 1 := p.property.2
  have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1
  have hq1 : 1 - (p : ℝ) ≤ 1 := by linarith
  have hpow_le_one : (1 - (p : ℝ)) ^ (n / r + n / s - n / Nat.lcm r s) ≤ 1 :=
    pow_le_one₀ hq0 hq1
  have h1sub_nn : 0 ≤ 1 - (1 - (p : ℝ)) ^ (n / Nat.lcm r s) :=
    sub_nonneg.mpr (pow_le_one₀ hq0 hq1)
  have hstep1 : (1 - (p : ℝ)) ^ (n / r + n / s - n / Nat.lcm r s) *
      (1 - (1 - (p : ℝ)) ^ (n / Nat.lcm r s)) ≤
      1 - (1 - (p : ℝ)) ^ (n / Nat.lcm r s) := by
    simpa using mul_le_mul_of_nonneg_right hpow_le_one h1sub_nn
  have hbern : 1 + (n / Nat.lcm r s : ℕ) * (-(p : ℝ)) ≤ (1 + (-(p : ℝ))) ^ (n / Nat.lcm r s) :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(p : ℝ)) (n / Nat.lcm r s)
  have hstep2 : 1 - (1 - (p : ℝ)) ^ (n / Nat.lcm r s) ≤ (p : ℝ) * ((n / Nat.lcm r s : ℕ) : ℝ) := by
    have hbern' : 1 - ((n / Nat.lcm r s : ℕ) : ℝ) * (p : ℝ) ≤
        (1 - (p : ℝ)) ^ (n / Nat.lcm r s) := by
      simpa [sub_eq_add_neg, mul_neg] using hbern
    linarith
  have hdiv : ((n / Nat.lcm r s : ℕ) : ℝ) ≤ (n : ℝ) / (Nat.lcm r s : ℝ) := Nat.cast_div_le
  have hstep3 : (p : ℝ) * ((n / Nat.lcm r s : ℕ) : ℝ) ≤ (p : ℝ) * (n : ℝ) / (Nat.lcm r s : ℝ) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv hp0
  exact hstep1.trans (hstep2.trans hstep3)

/-- Expectation of a weighted sum of divisibility hitting indicators on `setBer(Icc 1 n, p)`. -/
theorem integral_sum_mul_hasMultipleInIccIndicator (n : ℕ) (p : unitInterval) (w : ℕ → ℝ) :
    ∫ S, (∑ r ∈ Finset.Icc 1 n, w r * hasMultipleInIccIndicator n r S)
        ∂setBer((Finset.Icc 1 n : Set ℕ), p) =
      ∑ r ∈ Finset.Icc 1 n, w r * (1 - (1 - (p : ℝ)) ^ (n / r)) := by
  rw [integral_finsetSum _ fun r _ ↦
    (integrable_hasMultipleInIccIndicator n r _).const_mul (w r)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [integral_const_mul, integral_hasMultipleInIccIndicator n (Finset.mem_Icc.mp hr).1 p]

/-- Exact covariance-sum expansion for the variance of a weighted sum of divisibility hitting
indicators on `setBer(Icc 1 n, p)`. -/
theorem variance_sum_mul_hasMultipleInIccIndicator_eq (n : ℕ) (p : unitInterval) (w : ℕ → ℝ) :
    variance (fun S ↦ ∑ r ∈ Finset.Icc 1 n, w r * hasMultipleInIccIndicator n r S)
        setBer((Finset.Icc 1 n : Set ℕ), p) =
      ∑ r ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        w r * w s * cov[hasMultipleInIccIndicator n r, hasMultipleInIccIndicator n s;
          setBer((Finset.Icc 1 n : Set ℕ), p)] := by
  let μ := setBer((Finset.Icc 1 n : Set ℕ), p)
  rw [variance_fun_sum' (μ := μ) (s := Finset.Icc 1 n)
    (X := fun r S ↦ w r * hasMultipleInIccIndicator n r S)
    (fun r _ ↦ (memLp_hasMultipleInIccIndicator n r μ 2).const_mul (w r))]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]

/-- Variance upper bound for a nonnegatively weighted sum of divisibility hitting indicators on
`setBer(Icc 1 n, p)`. -/
theorem variance_sum_mul_hasMultipleInIccIndicator_le (n : ℕ) (p : unitInterval) {w : ℕ → ℝ}
    (hw : ∀ r ∈ Finset.Icc 1 n, 0 ≤ w r) :
    variance (fun S ↦ ∑ r ∈ Finset.Icc 1 n, w r * hasMultipleInIccIndicator n r S)
        setBer((Finset.Icc 1 n : Set ℕ), p) ≤
      (p : ℝ) * (n : ℝ) * ∑ r ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        w r * w s / (Nat.lcm r s : ℝ) := by
  rw [variance_sum_mul_hasMultipleInIccIndicator_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hcov := covariance_hasMultipleInIccIndicator_le n
    (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hs).1 p
  have hle := mul_le_mul_of_nonneg_left hcov (mul_nonneg (hw r hr) (hw s hs))
  refine hle.trans_eq ?_
  ring

end DivisibilityIndicators

/-! ### 3. Uniform `p = 1 / 2` powerset bridge and diagonalization -/

section UniformPowersetBridge

/-- At `p = 1 / 2`, the `setBer(Icc 1 n, 1 / 2)` probability of a property `P` of the restricted
finite subset `(Finset.Icc 1 n).filter (· ∈ S)` equals the fraction of subsets in
`(Finset.Icc 1 n).powerset` satisfying `P`. -/
theorem setBernoulli_Icc_half_real_filter (n : ℕ) (P : Finset ℕ → Prop) [DecidablePred P] :
    (setBer((Finset.Icc 1 n : Set ℕ), ⟨1 / 2, by norm_num, by norm_num⟩)).real
        {S : Set ℕ | P (by classical exact (Finset.Icc 1 n).filter (· ∈ S))} =
      (((Finset.Icc 1 n).powerset.filter P).card : ℝ) / (2 : ℝ) ^ n := by
  classical
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let u : Set ℕ := (Finset.Icc 1 n : Set ℕ)
  let E : Set (Set ℕ) := {S : Set ℕ | P ((Finset.Icc 1 n).filter (· ∈ S))}
  have hsub_eq : {S ∈ E | S ⊆ u} =
      ⋃ A ∈ (Finset.Icc 1 n).powerset.filter P, ({(A : Set ℕ)} : Set (Set ℕ)) := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      Set.mem_singleton_iff, E, u]
    constructor
    · rintro ⟨hP, hSu⟩
      refine ⟨(Finset.Icc 1 n).filter (· ∈ S), ⟨Finset.filter_subset _ _, hP⟩, ?_⟩
      ext x
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun hx ↦ ⟨hSu hx, hx⟩, fun hx ↦ hx.2⟩
    · rintro ⟨A, ⟨hAIcc, hPA⟩, rfl⟩
      refine ⟨?_, Finset.coe_subset.mpr hAIcc⟩
      convert hPA using 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_coe]
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hAIcc hx, hx⟩⟩
  have hmeas_eq : (setBer(u, p)).real E =
      (setBer(u, p)).real
        (⋃ A ∈ (Finset.Icc 1 n).powerset.filter P, ({(A : Set ℕ)} : Set (Set ℕ))) := by
    rw [measureReal_def, measureReal_def, setBernoulli_apply_eq_apply_subsets u p E, hsub_eq]
  have hdisj : Set.PairwiseDisjoint (↑((Finset.Icc 1 n).powerset.filter P) : Set (Finset ℕ))
      (fun A : Finset ℕ ↦ ({(A : Set ℕ)} : Set (Set ℕ))) := by
    intro A _ B _ hAB
    simp only [Function.onFun, Set.disjoint_singleton]
    exact fun h ↦ hAB (Finset.coe_injective h)
  rw [show (setBer((Finset.Icc 1 n : Set ℕ), ⟨1 / 2, by norm_num, by norm_num⟩)).real
        {S : Set ℕ | P ((Finset.Icc 1 n).filter (· ∈ S))} = (setBer(u, p)).real E from rfl,
    hmeas_eq, measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
  have hsingle : ∀ A ∈ (Finset.Icc 1 n).powerset.filter P,
      (setBer(u, p)).real {(A : Set ℕ)} = 1 / (2 : ℝ) ^ n := by
    intro A hA
    have hAIcc : A ⊆ Finset.Icc 1 n := (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)
    have hA_sub : (A : Set ℕ) ⊆ u := Finset.coe_subset.mpr hAIcc
    have hu_fin : u.Finite := Finset.finite_toSet _
    rw [setBernoulli_real_singleton p hA_sub hu_fin, Set.ncard_sdiff' hA_sub hu_fin,
      Set.ncard_coe_finset, Set.ncard_coe_finset]
    have hcard_le : A.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hAIcc
    have hp_val : (p : ℝ) = 1 / 2 := rfl
    have h1p_val : (1 - (p : ℝ)) = 1 / 2 := by rw [hp_val]; norm_num
    rw [hp_val, h1p_val, ← pow_add, Nat.add_sub_of_le hcard_le, Nat.card_Icc]
    have hn : n + 1 - 1 = n := by omega
    rw [hn, one_div_pow]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Relative convergence in probability under `setBer(Icc 1 n, 1 / 2)` implies that for every
`ε > 0`, the number of subsets `A ⊆ {1, ..., n}` with `|g n A - y n| ≥ ε * |y n|` is `o(2^n)`. -/
theorem isLittleO_card_powerset_filter_of_tendstoRelInProbability
    {g : ℕ → Finset ℕ → ℝ} {y : ℕ → ℝ}
    (h : TendstoRelInProbability Filter.atTop
      (fun n ↦ setBer((Finset.Icc 1 n : Set ℕ), ⟨1 / 2, by norm_num, by norm_num⟩))
      (fun n S ↦ g n (by classical exact (Finset.Icc 1 n).filter (· ∈ S)))
      (fun n _ ↦ y n))
    {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ (((Finset.Icc 1 n).powerset.filter
      fun A ↦ ε * |y n| ≤ |g n A - y n|).card : ℝ)) =o[Filter.atTop]
        (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  refine (Asymptotics.isLittleO_iff_tendsto'
    (Filter.Eventually.of_forall fun n h2 ↦ absurd h2 (by positivity))).mpr ?_
  refine (h ε hε).congr fun n ↦ ?_
  exact setBernoulli_Icc_half_real_filter n (fun A ↦ ε * |y n| ≤ |g n A - y n|)

/-- Diagonalization of `o(2^n)` relative-error exception families: if for every `ε > 0` the number
of `A ⊆ {1, ..., n}` with `|g n A - y n| ≥ ε * |y n|` is `o(2^n)`, then there exists a single
exceptional family `E n ⊆ (Finset.Icc 1 n).powerset` of size `o(2^n)` outside which `g n A`
converges uniformly in relative error to `y n`. -/
theorem exists_powerset_exceptions_of_isLittleO {g : ℕ → Finset ℕ → ℝ} {y : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ (((Finset.Icc 1 n).powerset.filter
        fun A ↦ ε * |y n| ≤ |g n A - y n|).card : ℝ)) =o[Filter.atTop]
          (fun n : ℕ ↦ (2 : ℝ) ^ n)) :
    ∃ E : ℕ → Finset (Finset ℕ),
      (∀ n, E n ⊆ (Finset.Icc 1 n).powerset) ∧
      (fun n : ℕ ↦ ((E n).card : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (2 : ℝ) ^ n) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
        ∀ A ∈ (Finset.Icc 1 n).powerset \ E n, |g n A - y n| < ε * |y n|) := by
  classical
  let B : ℕ → ℕ → Finset (Finset ℕ) := fun k n ↦
    (Finset.Icc 1 n).powerset.filter fun A ↦ (1 / ((k : ℝ) + 1)) * |y n| ≤ |g n A - y n|
  have hM : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M, ((B k n).card : ℝ) ≤ (1 / ((k : ℝ) + 1)) * (2 : ℝ) ^ n := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hbound := (Asymptotics.isLittleO_iff.mp (h _ hk) hk)
    rw [Filter.eventually_atTop] at hbound
    obtain ⟨M, hM⟩ := hbound
    refine ⟨M, fun n hn ↦ ?_⟩
    have hle := hM n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at hle
    exact hle
  choose M₀ hM₀ using hM
  let N : ℕ → ℕ := Nat.rec (M₀ 0) (fun k prev ↦ max (prev + 1) (M₀ (k + 1)))
  have hN_step : ∀ k, N k < N (k + 1) := fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ hN_step
  have hN_ge_M₀ : ∀ k, M₀ k ≤ N k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hN_ge_id : ∀ k, k ≤ N k := hN_strict.id_le
  have hexists_gt : ∀ n, ∃ m, n < N m := fun n ↦
    ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hN_ge_id (n + 1))⟩
  let idx : ℕ → ℕ := fun n ↦ @Nat.find (fun m ↦ n < N m) (fun m ↦ Nat.decLt n (N m)) (hexists_gt n)
  let E : ℕ → Finset (Finset ℕ) := fun n ↦
    match idx n with
    | 0 => ∅
    | k + 1 => B k n
  have hidx_spec : ∀ {K n : ℕ}, N K ≤ n → ∃ k, K ≤ k ∧ idx n = k + 1 ∧ N k ≤ n := by
    intro K n hn
    have hlt : n < N (idx n) :=
      @Nat.find_spec (fun m ↦ n < N m) (fun m ↦ Nat.decLt n (N m)) (hexists_gt n)
    have hK_lt : K < idx n := hN_strict.lt_iff_lt.mp (lt_of_le_of_lt hn hlt)
    obtain ⟨k, hk⟩ : ∃ k, idx n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hNk_le : N k ≤ n := by
      by_contra hgt
      have hmin := @Nat.find_min (fun m ↦ n < N m) (fun m ↦ Nat.decLt n (N m)) (hexists_gt n) k
        (show k < idx n by omega)
      exact hmin (not_le.mp hgt)
    exact ⟨k, by omega, hk, hNk_le⟩
  refine ⟨E, ?_, ?_, ?_⟩
  · intro n
    dsimp only [E]
    cases idx n with
    | zero => exact Finset.empty_subset _
    | succ k => exact Finset.filter_subset _ _
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hc
    rw [Filter.eventually_atTop]
    refine ⟨N K, fun n hn ↦ ?_⟩
    obtain ⟨k, hKk, hidx, hNkn⟩ := hidx_spec hn
    have hE_eq : E n = B k n := by simp [E, hidx]
    rw [hE_eq, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hcard := hM₀ k n ((hN_ge_M₀ k).trans hNkn)
    have hinv : (1 : ℝ) / ((k : ℝ) + 1) ≤ c := by
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hKk 1)
      exact h1.trans hK.le
    exact hcard.trans (mul_le_mul_of_nonneg_right hinv (by positivity))
  · intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    rw [Filter.eventually_atTop]
    refine ⟨N K, fun n hn A hA ↦ ?_⟩
    obtain ⟨k, hKk, hidx, _⟩ := hidx_spec hn
    have hE_eq : E n = B k n := by simp [E, hidx]
    rw [hE_eq, Finset.mem_sdiff] at hA
    have hnot : ¬ ((1 / ((k : ℝ) + 1)) * |y n| ≤ |g n A - y n|) := by
      intro hge
      exact hA.2 (Finset.mem_filter.mpr ⟨hA.1, hge⟩)
    have hlt := not_le.mp hnot
    have hinv : (1 : ℝ) / ((k : ℝ) + 1) ≤ ε := by
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hKk 1)
      exact h1.trans hK.le
    exact hlt.trans_le (mul_le_mul_of_nonneg_right hinv (abs_nonneg _))

end UniformPowersetBridge

end ProbabilityTheory
