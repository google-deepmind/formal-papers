module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Dynamics.IntervalMap.GaussMap.Distortion
public import PaperLib.Dynamics.IntervalMap.GaussMap.HirstDimension

/-!
# Gauss Lyapunov Exponents and Cylinder Log-Sum Bounds

Defines the Gauss Lyapunov exponent
$\chi(\mu) = \int_{\mathbb{I}} (-2 \log x)\,d\mu(x) \in [0, \infty]$ of a Borel measure
$\mu$ on $\mathbb{R}$, identifies it with $\int_{\mathbb{I}} \log |T'(x)|\,d\mu(x)$,
establishes finiteness and integrability of `x ↦ Real.log |deriv gaussMap x|` for measures
supported on finitely many `1`-cylinders in $\mathbb{I} = (0, 1) \setminus \mathbb{Q}$, and proves
the two-sided cylinder log-sum bounds
$$
  2 \sum_{k \in B_0} \mu(I(k)) \log k \le \chi(\mu) \le 2 \sum_{k \in B_0} \mu(I(k)) \log(k + 1).
$$

## Main declarations

- `gaussLyapunovExponent`, `gaussLyapunovExponent_def`,
  `gaussLyapunovExponent_eq_lintegral_log_abs_deriv`.
- `gaussLyapunovExponent_lt_top`, `two_mul_sum_log_le_gaussLyapunovExponent`,
  `gaussLyapunovExponent_le_two_mul_sum_log_add_one`, `integrable_log_abs_deriv_gaussMap`.

## References

* Hiroki Takahasi, *Hausdorff dimension of sets with restricted, slowly growing partial
  quotients*, arXiv:2111.02694 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology GenContFract
open scoped ENNReal MeasureTheory NNReal Topology

namespace PaperLib.GenContFract

section LyapunovExponent

/-- The Gauss Lyapunov exponent $\chi(\mu) = \int_{\mathbb{I}} (-2 \log x)\,d\mu(x) \in [0, \infty]$
of a measure $\mu$ on $\mathbb{R}$. -/
noncomputable def gaussLyapunovExponent (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x in irrationalUnitInterval, ENNReal.ofReal (-2 * Real.log x) ∂μ

/-- Definitional unfolding of `gaussLyapunovExponent`. -/
theorem gaussLyapunovExponent_def (μ : Measure ℝ) :
    gaussLyapunovExponent μ =
      ∫⁻ x in irrationalUnitInterval, ENNReal.ofReal (-2 * Real.log x) ∂μ := by rfl

/-- Identification of `gaussLyapunovExponent μ` with
`∫⁻ x in irrationalUnitInterval, ENNReal.ofReal (Real.log |deriv gaussMap x|) ∂μ`. -/
theorem gaussLyapunovExponent_eq_lintegral_log_abs_deriv (μ : Measure ℝ) :
    gaussLyapunovExponent μ =
      ∫⁻ x in irrationalUnitInterval, ENNReal.ofReal (Real.log |deriv gaussMap x|) ∂μ := by
  refine setLIntegral_congr_fun measurableSet_irrationalUnitInterval fun x hx ↦ ?_
  obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp hx
  rw [log_abs_deriv_gaussMap_of_irrational hx01 hxirr]

private lemma neg_two_mul_log_bounds_on_cylinder_one {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) :
    2 * Real.log (k : ℝ) ≤ -2 * Real.log x ∧ -2 * Real.log x ≤ 2 * Real.log ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp hx.2
  have hx_open : x ∈ openCylinder (fun _ ↦ k) 1 := by
    rw [mem_openCylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr (fun _ _ _ ↦ hk)]
    exact (mem_cylinder_iff_of_irrational (Ioo_subset_Ico_self hx01) hxirr
      (fun _ _ _ ↦ hk)).mp hx.1
  rw [openCylinder_def, cylinderLeft_of_odd _ odd_one, cylinderRight_of_odd _ odd_one] at hx_open
  simp only [cfNumSeqInt_one, cfNumZeroPrev_one, cfDenSeq_one, cfDenPrev_one,
    Int.cast_zero, Nat.cast_one, add_zero, mem_Ioo] at hx_open
  have hlog1 : -Real.log ((k : ℝ) + 1) < Real.log x := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (inv_pos.mpr hk1_pos) (by simpa [one_div] using hx_open.1)
  have hlog2 : Real.log x < -Real.log (k : ℝ) := by
    rw [← Real.log_inv]
    exact Real.log_lt_log hx01.1 (by simpa [one_div] using hx_open.2)
  exact ⟨by linarith, by linarith⟩

/-- Finiteness `gaussLyapunovExponent μ < ⊤` for a probability measure supported on finitely many
`1`-cylinders in `irrationalUnitInterval`. -/
theorem gaussLyapunovExponent_lt_top {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) = 1) :
    gaussLyapunovExponent μ < ⊤ := by
  let C : ℕ → Set ℝ := fun k ↦ cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval
  have hC_meas : ∀ k, MeasurableSet (C k) := fun k ↦
    (measurableSet_cylinder _ 1).inter measurableSet_irrationalUnitInterval
  have hU_meas : MeasurableSet (⋃ k ∈ B₀, C k) :=
    Finset.measurableSet_biUnion B₀ fun k _ ↦ hC_meas k
  have hsub : (⋃ k ∈ B₀, C k) ⊆ irrationalUnitInterval :=
    Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  have hirr_one : μ irrationalUnitInterval = 1 :=
    le_antisymm prob_le_one (hsupp ▸ measure_mono hsub)
  have hU_compl : μ (irrationalUnitInterval \ ⋃ k ∈ B₀, C k) = 0 := by
    rw [measure_sdiff hsub hU_meas.nullMeasurableSet (measure_ne_top μ _),
      hirr_one, hsupp, tsub_self]
  rw [gaussLyapunovExponent_def, (Set.union_sdiff_cancel hsub).symm,
    lintegral_union (measurableSet_irrationalUnitInterval.diff hU_meas) disjoint_sdiff_self_right,
    setLIntegral_measure_zero _ _ hU_compl, add_zero]
  let M : ℝ := 2 * Real.log ((B₀.sup id : ℕ) + 1)
  have hM : ∀ x ∈ ⋃ k ∈ B₀, C k, ENNReal.ofReal (-2 * Real.log x) ≤ ENNReal.ofReal M := by
    intro x hx
    obtain ⟨k, hkB, hxC⟩ := Set.mem_iUnion₂.mp hx
    have hle_sup : (k : ℝ) + 1 ≤ (B₀.sup id : ℕ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Finset.le_sup (f := id) hkB) 1
    exact ENNReal.ofReal_le_ofReal ((neg_two_mul_log_bounds_on_cylinder_one (hB₀ k hkB) hxC).2.trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hle_sup) zero_le_two))
  calc (∫⁻ x in ⋃ k ∈ B₀, C k, ENNReal.ofReal (-2 * Real.log x) ∂μ)
      ≤ ∫⁻ _ in ⋃ k ∈ B₀, C k, ENNReal.ofReal M ∂μ := setLIntegral_mono' hU_meas hM
    _ = ENNReal.ofReal M * μ (⋃ k ∈ B₀, C k) := setLIntegral_const _ _
    _ = ENNReal.ofReal M := by rw [hsupp, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Lower cylinder-sum bound on `gaussLyapunovExponent`: if `μ` is a probability measure supported
on `⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval` with `1 ≤ k` for all `k ∈ B₀`,
then `2 * ∑ k ∈ B₀, μ.real (cylinder (fun _ ↦ k) 1) * Real.log k ≤
(gaussLyapunovExponent μ).toReal`. -/
theorem two_mul_sum_log_le_gaussLyapunovExponent {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) = 1) :
    2 * ∑ k ∈ B₀, μ.real (cylinder (fun _ ↦ k) 1) * Real.log (k : ℝ) ≤
      (gaussLyapunovExponent μ).toReal := by
  let C : ℕ → Set ℝ := fun k ↦ cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval
  have hC_meas : ∀ k, MeasurableSet (C k) := fun k ↦
    (measurableSet_cylinder _ 1).inter measurableSet_irrationalUnitInterval
  have hC_disj : (B₀ : Set ℕ).PairwiseDisjoint C := fun i hi j hj hij ↦
    (disjoint_cylinder_of_exists_ne (fun _ _ _ ↦ hB₀ i hi) (fun _ _ _ ↦ hB₀ j hj)
      ⟨1, le_rfl, le_rfl, hij⟩).mono Set.inter_subset_left Set.inter_subset_left
  have hsub : (⋃ k ∈ B₀, C k) ⊆ irrationalUnitInterval :=
    Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  have hirr_one : μ irrationalUnitInterval = 1 :=
    le_antisymm prob_le_one (hsupp ▸ measure_mono hsub)
  have hsum_pieces : (∑ k ∈ B₀, ∫⁻ x in C k, ENNReal.ofReal (-2 * Real.log x) ∂μ) ≤
      gaussLyapunovExponent μ := by
    rw [← lintegral_biUnion_finset hC_disj (fun k _ ↦ hC_meas k)]
    exact lintegral_mono_set hsub
  have hterm : ∀ k ∈ B₀,
      ENNReal.ofReal (2 * (μ.real (cylinder (fun _ ↦ k) 1) * Real.log (k : ℝ))) ≤
        ∫⁻ x in C k, ENNReal.ofReal (-2 * Real.log x) ∂μ := by
    intro k hk
    have hk1 : 1 ≤ k := hB₀ k hk
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hlog_nn : 0 ≤ 2 * Real.log (k : ℝ) := mul_nonneg zero_le_two (Real.log_nonneg hk_ge1)
    have hlow : (∫⁻ _ in C k, ENNReal.ofReal (2 * Real.log (k : ℝ)) ∂μ) ≤
        ∫⁻ x in C k, ENNReal.ofReal (-2 * Real.log x) ∂μ :=
      setLIntegral_mono' (hC_meas k) fun x hx ↦
        ENNReal.ofReal_le_ofReal (neg_two_mul_log_bounds_on_cylinder_one hk1 hx).1
    rw [setLIntegral_const] at hlow
    have hmeas_eq : μ (C k) = μ (cylinder (fun _ ↦ k) 1) := by
      have hdiff_null : μ (cylinder (fun _ ↦ k) 1 \ C k) = 0 :=
        measure_mono_null
          (fun _ hx ↦ by
            simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff, C] at hx ⊢
            tauto)
          ((prob_compl_eq_zero_iff measurableSet_irrationalUnitInterval).mpr hirr_one)
      refine le_antisymm (measure_mono Set.inter_subset_left) ?_
      calc μ (cylinder (fun _ ↦ k) 1)
          ≤ μ (C k ∪ (cylinder (fun _ ↦ k) 1 \ C k)) :=
            measure_mono fun x hx ↦ by
              by_cases hirr : x ∈ irrationalUnitInterval
              · exact Or.inl ⟨hx, hirr⟩
              · exact Or.inr ⟨hx, fun hC ↦ hirr hC.2⟩
        _ ≤ μ (C k) + μ (cylinder (fun _ ↦ k) 1 \ C k) := measure_union_le _ _
        _ = μ (C k) := by rw [hdiff_null, add_zero]
    rw [hmeas_eq, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
      ← ENNReal.ofReal_mul hlog_nn] at hlow
    rw [Measure.real]; convert hlow using 2; ring
  have hsum_nn : ∀ k ∈ B₀, 0 ≤ 2 * (μ.real (cylinder (fun _ ↦ k) 1) * Real.log (k : ℝ)) := by
    intro k hk
    exact mul_nonneg zero_le_two
      (mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by exact_mod_cast hB₀ k hk)))
  have htot := (Finset.sum_le_sum hterm).trans hsum_pieces
  rw [← ENNReal.ofReal_sum_of_nonneg hsum_nn] at htot
  have hreal := ENNReal.toReal_mono (gaussLyapunovExponent_lt_top hB₀ hsupp).ne htot
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg hsum_nn)] at hreal
  simpa [Finset.mul_sum] using hreal

/-- Upper cylinder-sum bound on `gaussLyapunovExponent`: if `μ` is a probability measure supported
on `⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval` with `1 ≤ k` for all `k ∈ B₀`,
then `(gaussLyapunovExponent μ).toReal ≤
2 * ∑ k ∈ B₀, μ.real (cylinder (fun _ ↦ k) 1) * Real.log (k + 1)`. -/
theorem gaussLyapunovExponent_le_two_mul_sum_log_add_one {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) = 1) :
    (gaussLyapunovExponent μ).toReal ≤
      2 * ∑ k ∈ B₀, μ.real (cylinder (fun _ ↦ k) 1) * Real.log ((k : ℝ) + 1) := by
  let C : ℕ → Set ℝ := fun k ↦ cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval
  have hC_meas : ∀ k, MeasurableSet (C k) := fun k ↦
    (measurableSet_cylinder _ 1).inter measurableSet_irrationalUnitInterval
  have hU_meas : MeasurableSet (⋃ k ∈ B₀, C k) :=
    Finset.measurableSet_biUnion B₀ fun k _ ↦ hC_meas k
  have hC_disj : (B₀ : Set ℕ).PairwiseDisjoint C := fun i hi j hj hij ↦
    (disjoint_cylinder_of_exists_ne (fun _ _ _ ↦ hB₀ i hi) (fun _ _ _ ↦ hB₀ j hj)
      ⟨1, le_rfl, le_rfl, hij⟩).mono Set.inter_subset_left Set.inter_subset_left
  have hsub : (⋃ k ∈ B₀, C k) ⊆ irrationalUnitInterval :=
    Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  have hirr_one : μ irrationalUnitInterval = 1 :=
    le_antisymm prob_le_one (hsupp ▸ measure_mono hsub)
  have hU_compl : μ (irrationalUnitInterval \ ⋃ k ∈ B₀, C k) = 0 := by
    rw [measure_sdiff hsub hU_meas.nullMeasurableSet (measure_ne_top μ _),
      hirr_one, hsupp, tsub_self]
  have hdecomp : gaussLyapunovExponent μ =
      ∑ k ∈ B₀, ∫⁻ x in C k, ENNReal.ofReal (-2 * Real.log x) ∂μ := by
    rw [gaussLyapunovExponent_def, (Set.union_sdiff_cancel hsub).symm,
      lintegral_union (measurableSet_irrationalUnitInterval.diff hU_meas) disjoint_sdiff_self_right,
      setLIntegral_measure_zero _ _ hU_compl, add_zero,
      lintegral_biUnion_finset hC_disj (fun k _ ↦ hC_meas k)]
  have hterm : ∀ k ∈ B₀,
      (∫⁻ x in C k, ENNReal.ofReal (-2 * Real.log x) ∂μ) ≤
        ENNReal.ofReal (2 * (μ.real (cylinder (fun _ ↦ k) 1) * Real.log ((k : ℝ) + 1))) := by
    intro k hk
    have hlog_nn : 0 ≤ 2 * Real.log ((k : ℝ) + 1) :=
      mul_nonneg zero_le_two (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have hhi : (∫⁻ x in C k, ENNReal.ofReal (-2 * Real.log x) ∂μ) ≤
        ∫⁻ _ in C k, ENNReal.ofReal (2 * Real.log ((k : ℝ) + 1)) ∂μ :=
      setLIntegral_mono' (hC_meas k) fun x hx ↦
        ENNReal.ofReal_le_ofReal (neg_two_mul_log_bounds_on_cylinder_one (hB₀ k hk) hx).2
    rw [setLIntegral_const] at hhi
    calc (∫⁻ x in C k, ENNReal.ofReal (-2 * Real.log x) ∂μ)
        ≤ ENNReal.ofReal (2 * Real.log ((k : ℝ) + 1)) * μ (C k) := hhi
      _ ≤ ENNReal.ofReal (2 * Real.log ((k : ℝ) + 1)) * μ (cylinder (fun _ ↦ k) 1) :=
          mul_le_mul_right (measure_mono Set.inter_subset_left) _
      _ = ENNReal.ofReal (2 * (μ.real (cylinder (fun _ ↦ k) 1) * Real.log ((k : ℝ) + 1))) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ (cylinder (fun _ ↦ k) 1)),
            ← ENNReal.ofReal_mul hlog_nn, Measure.real]
          congr 1; ring
  have hsum_nn : ∀ k ∈ B₀,
      0 ≤ 2 * (μ.real (cylinder (fun _ ↦ k) 1) * Real.log ((k : ℝ) + 1)) := fun k _ ↦
    mul_nonneg zero_le_two (mul_nonneg ENNReal.toReal_nonneg
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])))
  have htot : gaussLyapunovExponent μ ≤ ENNReal.ofReal
      (∑ k ∈ B₀, 2 * (μ.real (cylinder (fun _ ↦ k) 1) * Real.log ((k : ℝ) + 1))) := by
    rw [hdecomp, ENNReal.ofReal_sum_of_nonneg hsum_nn]
    exact Finset.sum_le_sum hterm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg hsum_nn)] at hreal
  simpa [Finset.mul_sum] using hreal

/-- Integrability of `x ↦ Real.log |deriv gaussMap x|` and identification of its integral with
`(gaussLyapunovExponent μ).toReal` when `μ` is supported on finitely many `1`-cylinders in
`irrationalUnitInterval`. -/
theorem integrable_log_abs_deriv_gaussMap {B₀ : Finset ℕ} (hB₀ : ∀ k ∈ B₀, 1 ≤ k)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) = 1) :
    Integrable (fun x : ℝ ↦ Real.log |deriv gaussMap x|) μ ∧
      (∫ (x : ℝ), Real.log (|deriv gaussMap x|) ∂μ) = (gaussLyapunovExponent μ).toReal := by
  have hsub : (⋃ k ∈ B₀, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) ⊆
      irrationalUnitInterval := Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right
  have hirr_ae : ∀ᵐ x ∂μ, x ∈ irrationalUnitInterval :=
    (mem_ae_iff_prob_eq_one measurableSet_irrationalUnitInterval).mpr
      (le_antisymm prob_le_one (hsupp ▸ measure_mono hsub))
  have hae_eq : (fun x : ℝ ↦ Real.log |deriv gaussMap x|) =ᵐ[μ] fun x : ℝ ↦ -2 * Real.log x := by
    filter_upwards [hirr_ae] with x hx
    obtain ⟨hx01, hxirr⟩ := mem_irrationalUnitInterval_iff.mp hx
    exact log_abs_deriv_gaussMap_of_irrational hx01 hxirr
  have hae_nonneg : ∀ᵐ x ∂μ, 0 ≤ -2 * Real.log x := by
    filter_upwards [hirr_ae] with x hx
    obtain ⟨hx01, _⟩ := mem_irrationalUnitInterval_iff.mp hx
    have hneg : Real.log x < 0 := Real.log_neg hx01.1 hx01.2
    linarith
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ -2 * Real.log x) μ :=
    (measurable_const.mul Real.measurable_log).aestronglyMeasurable
  have hrestrict : μ.restrict irrationalUnitInterval = μ :=
    Measure.restrict_eq_self_of_ae_mem hirr_ae
  have hlint_eq : (∫⁻ x : ℝ, ‖-2 * Real.log x‖ₑ ∂μ) = gaussLyapunovExponent μ := by
    rw [gaussLyapunovExponent_def, hrestrict]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_nonneg] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
  have hint_log : Integrable (fun x : ℝ ↦ -2 * Real.log x) μ :=
    ⟨hmeas, by rw [HasFiniteIntegral, hlint_eq]; exact gaussLyapunovExponent_lt_top hB₀ hsupp⟩
  refine ⟨hint_log.congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq, integral_eq_lintegral_of_nonneg_ae hae_nonneg hmeas,
    gaussLyapunovExponent_def, hrestrict]

/-- Non-vacuity witness: the Dirac mass at the golden ratio `[0; 1, 1, …]` has finite positive
Gauss Lyapunov exponent in `[0, 2 * Real.log 2]`. -/
private theorem gauss_lyapunov_dirac_witness :
    let x₀ : ℝ := infEvalInt 0 (fun _ ↦ 1)
    let μ : Measure ℝ := Measure.dirac x₀
    IsProbabilityMeasure μ ∧
      gaussLyapunovExponent μ < ⊤ ∧
      0 ≤ (gaussLyapunovExponent μ).toReal ∧
      (gaussLyapunovExponent μ).toReal ≤ 2 * Real.log 2 := by
  dsimp only
  let x₀ : ℝ := infEvalInt 0 (fun _ ↦ 1)
  let μ : Measure ℝ := Measure.dirac x₀
  have hx₀_irr : x₀ ∈ irrationalUnitInterval :=
    infEvalInt_zero_mem_irrationalUnitInterval fun _ _ ↦ le_rfl
  have hx₀_cyl : x₀ ∈ cylinder (fun _ ↦ 1) 1 :=
    infEvalInt_zero_mem_cylinder (fun _ _ ↦ le_rfl) 1
  have hsupp : μ (⋃ k ∈ ({1} : Finset ℕ), cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) = 1 := by
    have hx₀_mem : x₀ ∈ ⋃ k ∈ ({1} : Finset ℕ), cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval :=
      Set.mem_iUnion₂.mpr ⟨1, Finset.mem_singleton_self 1, hx₀_cyl, hx₀_irr⟩
    exact Measure.dirac_apply_of_mem hx₀_mem
  have hB₀ : ∀ k ∈ ({1} : Finset ℕ), 1 ≤ k := by simp
  refine ⟨inferInstance, gaussLyapunovExponent_lt_top hB₀ hsupp, ENNReal.toReal_nonneg, ?_⟩
  have hhi := gaussLyapunovExponent_le_two_mul_sum_log_add_one hB₀ hsupp
  have hcyl : μ.real (cylinder (fun _ ↦ 1) 1) = 1 := by
    rw [Measure.real, Measure.dirac_apply_of_mem hx₀_cyl, ENNReal.toReal_one]
  simpa [hcyl, one_add_one_eq_two] using hhi

end LyapunovExponent

end PaperLib.GenContFract
