module

public import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Logarithmic Gauge Functions, Similarity Scaling, and Logarithmic Hausdorff Dimension

Gauge $\delta$-contents `gaugeHausdorffContent`, Carathéodory right-limit representation and local
germ congruence at $0^+$ for `gaugeHausdorffMeasure`, closure-based Borel mass distribution
principles in extended and bounded metric diameter forms, infinite-ratio gauge comparison,
countable nullity and Cantor–Bendixson continuum cardinality lower bounds, similarity scaling for
monotone gauges, the logarithmic gauge family `logGauge`, and logarithmic Hausdorff dimension
`logHausdorffDim` together with positive and negative benchmarks on $\mathbb{R}$.

## Main declarations

- `gaugeHausdorffContent`, `gaugeHausdorffContent_empty`, `gaugeHausdorffContent_mono`,
  `gaugeHausdorffContent_antitone`, `gaugeHausdorffMeasure_eq_iSup_gaugeHausdorffContent`,
  `tendsto_gaugeHausdorffContent_nhdsGT_zero`, `gaugeHausdorffMeasure_congr_nhdsGT_zero`
- `le_gaugeHausdorffMeasure_of_forall_measurableSet_ediam_le`,
  `inv_le_gaugeHausdorffMeasure_of_forall_measurableSet_diam_le`,
  `gaugeHausdorffMeasure_pos_of_forall_measurableSet_diam_le`
- `gaugeHausdorffMeasure_eq_top_of_tendsto_div_zero`,
  `gaugeHausdorffMeasure_eq_top_of_tendsto_div_atTop`,
  `gaugeHausdorffMeasure_singleton_eq_zero`,
  `instNullSingletonClassGaugeHausdorffMeasure`,
  `gaugeHausdorffMeasure_countable_eq_zero`,
  `not_countable_of_gaugeHausdorffMeasure_pos`,
  `cardinal_eq_continuum_of_isClosed_subset_of_gaugeHausdorffMeasure_pos`
- `gaugeHausdorffMeasure_image_eq_scale_of_dist_eq_mul`,
  `gaugeHausdorffMeasure_image_of_dist_eq_mul`,
  `gaugeHausdorffMeasure_image_eq_of_dist_eq_mul`,
  `gaugeHausdorffMeasure_image_of_isometry`
- `logGauge`, `logGauge_zero`, `logGauge_of_nonpos`, `logGauge_of_lt_exp_neg_one`,
  `logGauge_one_of_lt_exp_neg_one`, `logGauge_of_exp_neg_one_le`, `logGauge_exp_neg_one`,
  `logGauge_nonneg`, `logGauge_pos`, `tendsto_logGauge_zero`, `continuous_logGauge`,
  `monotone_logGauge`, `isDimensionFunction_logGauge`, `tendsto_logGauge_mul_div_one`,
  `isDoublingDimensionFunction_logGauge`, `logGauge_anti_exponent`,
  `tendsto_logGauge_div_zero_of_lt`, `tendsto_rpow_div_logGauge_zero`
- `logHausdorffDim`, `logHausdorffDim_empty`, `logHausdorffDim_of_subsingleton`,
  `logHausdorffDim_singleton`, `logHausdorffDim_countable`, `logHausdorffDim_mono`,
  `logHausdorffDim_iUnion`, `logHausdorffDim_union`, `logHausdorffDim_le_ofReal_of_eq_zero`,
  `ofReal_le_logHausdorffDim_of_ne_zero`, `one_le_logHausdorffDim_of_ne_zero`,
  `gaugeHausdorffMeasure_logGauge_eq_zero_of_lt`,
  `gaugeHausdorffMeasure_logGauge_eq_top_of_lt`,
  `gaugeHausdorffMeasure_logGauge_eq_top_of_lt_logHausdorffDim`,
  `logHausdorffDim_le_ofReal_of_ne_top`,
  `gaugeHausdorffMeasure_logGauge_eq_zero_of_logHausdorffDim_lt`,
  `logHausdorffDim_le_iff`, `eq_logHausdorffDim_of_forall_lt_gt`,
  `logHausdorffDim_eq_ofReal_of_pos_of_lt_top`,
  `dimH_eq_zero_of_logHausdorffDim_lt_top`,
  `gaugeHausdorffMeasure_logGauge_image_eq_of_dist_eq_mul`,
  `logHausdorffDim_image_eq_of_dist_eq_mul`, `logHausdorffDim_image_of_isometry`,
  `gaugeHausdorffMeasure_logGauge_eq_top_of_hausdorffMeasure_pos`,
  `logHausdorffDim_eq_top_of_hausdorffMeasure_pos`,
  `logHausdorffDim_Icc_zero_one`, `logHausdorffDim_range_natCast`,
  `logHausdorffDim_range_ratCast`

## References

* Dzmitry Badziahin, Volodymyr Pavlenkov, Evgeniy Zorin, *Positive Logarithmic Hausdorff
  Measures of Exceptional Sets for the $p$-adic and $t$-adic Littlewood Conjectures*,
  arXiv:2608.22078 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Cardinal ENNReal MeasureTheory NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Gauge $\delta$-Content, Carathéodory Limit, and Local Congruence -/

section GaugeContent

/-- The *gauge $\delta$-content* $\mathcal{H}^f_\delta(E)$ of a subset $E$ of an extended metric
space $X$, defined as the infimum of $\sum_{n=0}^\infty w_f(\mathrm{diam}(t_n))$ over all countable
covers $E \subseteq \bigcup_n t_n$ with $\mathrm{diam}(t_n) \le \max(\delta, 0)$. -/
noncomputable def gaugeHausdorffContent {X : Type*} [EMetricSpace X] (f : ℝ → ℝ) (δ : ℝ)
    (E : Set X) : ℝ≥0∞ :=
  ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal δ),
    ∑' n, gaugeWeight f (Metric.ediam (t n))

/-- Definitional unfolding of `PaperLib.MeasureTheory.gaugeHausdorffContent`. -/
theorem gaugeHausdorffContent_def {X : Type*} [EMetricSpace X] (f : ℝ → ℝ) (δ : ℝ) (E : Set X) :
    gaugeHausdorffContent f δ E =
      ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal δ),
        ∑' n, gaugeWeight f (Metric.ediam (t n)) := by
  rfl

@[simp, grind =]
theorem gaugeHausdorffContent_empty {X : Type*} [EMetricSpace X] (f : ℝ → ℝ) (δ : ℝ) :
    gaugeHausdorffContent f δ (∅ : Set X) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [gaugeHausdorffContent_def]
  refine iInf₂_le_of_le (fun _ ↦ ∅) (empty_subset _) (iInf_le_of_le (fun _ ↦ ?_) ?_)
  · simp
  · simp

/-- Set-inclusion monotonicity of `PaperLib.MeasureTheory.gaugeHausdorffContent`. -/
theorem gaugeHausdorffContent_mono {X : Type*} [EMetricSpace X] (f : ℝ → ℝ) (δ : ℝ)
    {E₁ E₂ : Set X} (hE : E₁ ⊆ E₂) :
    gaugeHausdorffContent f δ E₁ ≤ gaugeHausdorffContent f δ E₂ := by
  rw [gaugeHausdorffContent_def, gaugeHausdorffContent_def]
  exact iInf₂_mono' fun t ht ↦ ⟨t, hE.trans ht, le_rfl⟩

/-- Scale antitonicity of `PaperLib.MeasureTheory.gaugeHausdorffContent` on $(0, \infty)$. -/
theorem gaugeHausdorffContent_antitone {X : Type*} [EMetricSpace X] (f : ℝ → ℝ) (E : Set X) :
    AntitoneOn (fun δ : ℝ ↦ gaugeHausdorffContent f δ E) (Set.Ioi 0) := by
  intro δ₁ _ δ₂ _ hδ
  dsimp only
  rw [gaugeHausdorffContent_def, gaugeHausdorffContent_def]
  exact iInf₂_mono fun t _ ↦ iInf_mono' fun ht ↦
    ⟨fun n ↦ (ht n).trans (ENNReal.ofReal_le_ofReal hδ), le_rfl⟩

private lemma iSup_nonempty_gaugeWeight_ediam {X : Type*} [EMetricSpace X] (f : ℝ → ℝ)
    (A : Set X) :
    (⨆ _ : A.Nonempty, gaugeWeight f (Metric.ediam A)) = gaugeWeight f (Metric.ediam A) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · simp [hne]

/-- The gauge Hausdorff measure $\mathcal{H}^f(E)$ equals the supremum of the $\delta$-contents
$\mathcal{H}^f_\delta(E)$ over all $\delta > 0$. -/
theorem gaugeHausdorffMeasure_eq_iSup_gaugeHausdorffContent {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : ℝ → ℝ) (E : Set X) :
    gaugeHausdorffMeasure f E = ⨆ (δ : ℝ) (_ : 0 < δ), gaugeHausdorffContent f δ E := by
  rw [gaugeHausdorffMeasure_apply]
  simp_rw [iSup_nonempty_gaugeWeight_ediam]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (iSup₂_le fun δ hδ ↦ ?_)
  · by_cases hr_top : r = ⊤
    · refine le_iSup₂_of_le 1 zero_lt_one ?_
      rw [gaugeHausdorffContent_def]
      exact iInf₂_mono fun t _ ↦ iInf_mono' fun ht ↦
        ⟨fun n ↦ (ht n).trans (hr_top ▸ le_top), le_rfl⟩
    · refine le_iSup₂_of_le r.toReal (ENNReal.toReal_pos hr.ne' hr_top) ?_
      rw [gaugeHausdorffContent_def, ENNReal.ofReal_toReal hr_top]
  · refine le_iSup₂_of_le (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ) ?_
    rw [gaugeHausdorffContent_def]

/-- Right-hand Carathéodory limit: $\mathcal{H}^f_\delta(E) \to \mathcal{H}^f(E)$ as
$\delta \to 0^+$. -/
theorem tendsto_gaugeHausdorffContent_nhdsGT_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : ℝ → ℝ) (E : Set X) :
    Filter.Tendsto (fun δ : ℝ ↦ gaugeHausdorffContent f δ E) (𝓝[>] 0)
      (𝓝 (gaugeHausdorffMeasure f E)) := by
  have hsup : sSup ((fun δ : ℝ ↦ gaugeHausdorffContent f δ E) '' Set.Ioi 0) =
      gaugeHausdorffMeasure f E := by
    rw [sSup_image, gaugeHausdorffMeasure_eq_iSup_gaugeHausdorffContent]
    rfl
  rw [← hsup]
  exact (gaugeHausdorffContent_antitone f E).tendsto_nhdsGT (OrderTop.bddAbove _)

/-- Local germ congruence at $0^+$: if two gauges $f$ and $g$ agree eventually on $(0, \infty)$ near
$0$, then $\mathcal{H}^f = \mathcal{H}^g$. -/
theorem gaugeHausdorffMeasure_congr_nhdsGT_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {f g : ℝ → ℝ} (hfg : f =ᶠ[𝓝[>] 0] g) :
    (gaugeHausdorffMeasure f : Measure X) = gaugeHausdorffMeasure g := by
  obtain ⟨δ₀, hδ₀, hδ_eq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hfg
  ext E
  have hev : (fun δ : ℝ ↦ gaugeHausdorffContent f δ E) =ᶠ[𝓝[>] 0]
      (fun δ : ℝ ↦ gaugeHausdorffContent g δ E) := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    simp only [gaugeHausdorffContent_def]
    refine iInf_congr fun t ↦ iInf_congr fun _ ↦ iInf_congr fun ht ↦ tsum_congr fun n ↦ ?_
    by_cases hed0 : Metric.ediam (t n) = 0
    · simp [hed0]
    · have hed_lt : Metric.ediam (t n) < ENNReal.ofReal δ₀ :=
        (ht n).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ₀).mpr hδ.2)
      have hed_top : Metric.ediam (t n) ≠ ⊤ := (hed_lt.trans ENNReal.ofReal_lt_top).ne
      have hmem : (Metric.ediam (t n)).toReal ∈ Set.Ioo 0 δ₀ :=
        ⟨ENNReal.toReal_pos hed0 hed_top,
          ((ENNReal.toReal_lt_toReal hed_top ENNReal.ofReal_ne_top).mpr hed_lt).trans_eq
            (ENNReal.toReal_ofReal hδ₀.le)⟩
      rw [gaugeWeight_eq_ofReal f hed0 hed_top, gaugeWeight_eq_ofReal g hed0 hed_top,
        hδ_eq hmem]
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_gaugeHausdorffContent_nhdsGT_zero f E)
    (tendsto_gaugeHausdorffContent_nhdsGT_zero g E) hev

end GaugeContent

/-! ### Borel-Set Mass Distribution Principle -/

section BorelMassDistribution

/-- **Borel-set mass distribution principle (extended diameter form)**: if $c > 0$, $r_0 > 0$, and
$\mu(U) \le c\,w_f(\mathrm{diam}(U))$ for every Borel set $U$ with $\mathrm{diam}(U) \le r_0$, then
$\mu(E) \le c\,\mathcal{H}^f(E)$ for every subset $E \subseteq X$. -/
theorem le_gaugeHausdorffMeasure_of_forall_measurableSet_ediam_le {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : ℝ → ℝ} {μ : Measure X} {c r₀ : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀) {E : Set X}
    (hU : ∀ U : Set X, MeasurableSet U → Metric.ediam U ≤ ENNReal.ofReal r₀ →
      μ U ≤ ENNReal.ofReal c * gaugeWeight f (Metric.ediam U)) :
    μ E ≤ ENNReal.ofReal c * gaugeHausdorffMeasure f E := by
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [gaugeHausdorffMeasure_eq_iSup_gaugeHausdorffContent]
  refine le_trans ?_
    (mul_le_mul_of_nonneg_left (le_iSup₂ (f := fun δ _ ↦ gaugeHausdorffContent f δ E) r₀ hr₀)
      zero_le)
  rw [gaugeHausdorffContent_def,
    ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
  refine le_iInf fun t ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hst ↦ ?_
  rw [ENNReal.mul_iInf_of_ne hc_ne0 ENNReal.ofReal_ne_top]
  refine le_iInf fun ht ↦ ?_
  have hcov : E ⊆ ⋃ n, closure (t n) :=
    hst.trans (iUnion_mono fun n ↦ subset_closure)
  have hpiece : ∀ n, μ (closure (t n)) ≤
      ENNReal.ofReal c * gaugeWeight f (Metric.ediam (t n)) := fun n ↦ by
    have hed : Metric.ediam (closure (t n)) ≤ ENNReal.ofReal r₀ := by
      rw [Metric.ediam_closure]; exact ht n
    simpa [Metric.ediam_closure] using hU (closure (t n)) measurableSet_closure hed
  calc μ E ≤ μ (⋃ n, closure (t n)) := measure_mono hcov
    _ ≤ ∑' n, μ (closure (t n)) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal c * gaugeWeight f (Metric.ediam (t n)) := tsum_le_tsum hpiece
    _ = ENNReal.ofReal c * ∑' n, gaugeWeight f (Metric.ediam (t n)) := ENNReal.tsum_mul_left

/-- **Probability mass distribution principle (`Metric.diam` form)**: on a Borel metric space, if
$f(0) = 0$, $\mu$ is a probability measure with $\mu(E^{\mathrm{c}}) = 0$, $c > 0$, $r_0 > 0$, and
$\mu(U) \le c\,f(\mathrm{diam}(U))$ for every bounded Borel set $U$ with $\mathrm{diam}(U) \le r_0$,
then $c^{-1} \le \mathcal{H}^f(E)$. -/
theorem inv_le_gaugeHausdorffMeasure_of_forall_measurableSet_diam_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {μ : Measure X} [IsProbabilityMeasure μ] {E : Set X} (hsupp : μ Eᶜ = 0)
    {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hU : ∀ U : Set X, MeasurableSet U → Bornology.IsBounded U → Metric.diam U ≤ r₀ →
      μ U ≤ ENNReal.ofReal (c * f (Metric.diam U))) :
    ENNReal.ofReal c⁻¹ ≤ gaugeHausdorffMeasure f E := by
  have hle : μ E ≤ ENNReal.ofReal c * gaugeHausdorffMeasure f E := by
    refine le_gaugeHausdorffMeasure_of_forall_measurableSet_ediam_le hc hr₀ fun U hUm hed ↦ ?_
    have hed_top : Metric.ediam U ≠ ⊤ := (hed.trans_lt ENNReal.ofReal_lt_top).ne
    have hbdd : Bornology.IsBounded U := Metric.isBounded_iff_ediam_ne_top.mpr hed_top
    have hdiam : Metric.diam U ≤ r₀ := ENNReal.toReal_le_of_le_ofReal hr₀.le hed
    have hbound := hU U hUm hbdd hdiam
    by_cases hed0 : Metric.ediam U = 0
    · have hdiam0 : Metric.diam U = 0 := by simp [Metric.diam, hed0]
      simpa [hdiam0, hf0, hed0] using hbound
    · rw [gaugeWeight_eq_ofReal f hed0 hed_top, ← ENNReal.ofReal_mul hc.le]
      exact hbound
  have hprob : (1 : ℝ≥0∞) ≤ μ E := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ (E ∪ Eᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ E + μ Eᶜ := measure_union_le E Eᶜ
      _ = μ E := by rw [hsupp, add_zero]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal c * gaugeHausdorffMeasure f E := hprob.trans hle
  have hmul : ENNReal.ofReal c⁻¹ * 1 ≤
      ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * gaugeHausdorffMeasure f E) :=
    mul_le_mul_of_nonneg_left h1 zero_le
  have hinv_mul : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
    rw [ENNReal.ofReal_inv_of_pos hc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
  rwa [mul_one, ← mul_assoc, hinv_mul, one_mul] at hmul

/-- Positive gauge Hausdorff measure corollary of
`PaperLib.MeasureTheory.inv_le_gaugeHausdorffMeasure_of_forall_measurableSet_diam_le`. -/
theorem gaugeHausdorffMeasure_pos_of_forall_measurableSet_diam_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : ℝ → ℝ} (hf0 : f 0 = 0)
    {μ : Measure X} [IsProbabilityMeasure μ] {E : Set X} (hsupp : μ Eᶜ = 0)
    {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hU : ∀ U : Set X, MeasurableSet U → Bornology.IsBounded U → Metric.diam U ≤ r₀ →
      μ U ≤ ENNReal.ofReal (c * f (Metric.diam U))) :
    0 < gaugeHausdorffMeasure f E :=
  (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)).trans_le
    (inv_le_gaugeHausdorffMeasure_of_forall_measurableSet_diam_le hf0 hsupp hc hr₀ hU)

end BorelMassDistribution

/-! ### Infinite-Ratio Comparison, Countable Nullity, Continuum Cardinality, and Scaling -/

section ComparisonCardinalityScaling

/-- If $f(r) > 0$ for small $r > 0$, $g(r)/f(r) \to 0$ as $r \to 0^+$, and $\mathcal{H}^g(E) > 0$,
then $\mathcal{H}^f(E) = \infty$. -/
theorem gaugeHausdorffMeasure_eq_top_of_tendsto_div_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f g : ℝ → ℝ}
    (hf : ∀ᶠ r in 𝓝[>] 0, 0 < f r)
    (htend : Filter.Tendsto (fun r : ℝ ↦ g r / f r) (𝓝[>] 0) (𝓝 0))
    {E : Set X} (hE : 0 < gaugeHausdorffMeasure g E) :
    gaugeHausdorffMeasure f E = ⊤ := by
  by_contra hne
  exact hE.ne'
    (gaugeHausdorffMeasure_eq_zero_of_tendsto_div_zero hf htend (lt_top_iff_ne_top.mpr hne))

/-- If $g(r) > 0$ for small $r > 0$, $f(r)/g(r) \to +\infty$ as $r \to 0^+$, and
$\mathcal{H}^g(E) > 0$, then $\mathcal{H}^f(E) = \infty$. -/
theorem gaugeHausdorffMeasure_eq_top_of_tendsto_div_atTop {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f g : ℝ → ℝ}
    (hg : ∀ᶠ r in 𝓝[>] 0, 0 < g r)
    (htend : Filter.Tendsto (fun r : ℝ ↦ f r / g r) (𝓝[>] 0) Filter.atTop)
    {E : Set X} (hE : 0 < gaugeHausdorffMeasure g E) :
    gaugeHausdorffMeasure f E = ⊤ := by
  have hf : ∀ᶠ r in 𝓝[>] 0, 0 < f r := by
    filter_upwards [hg, htend.eventually (Filter.eventually_gt_atTop 0)] with r hgr hdiv
    exact (div_pos_iff_of_pos_right hgr).mp hdiv
  have htend0 : Filter.Tendsto (fun r : ℝ ↦ g r / f r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp htend
  exact gaugeHausdorffMeasure_eq_top_of_tendsto_div_zero hf htend0 hE

/-- Every singleton has gauge Hausdorff measure zero for any gauge $f : \mathbb{R} \to \mathbb{R}$.
-/
theorem gaugeHausdorffMeasure_singleton_eq_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : ℝ → ℝ) (x : X) :
    gaugeHausdorffMeasure f ({x} : Set X) = 0 := by
  rw [← nonpos_iff_eq_zero, gaugeHausdorffMeasure_eq_iSup_gaugeHausdorffContent]
  refine iSup₂_le fun δ _ ↦ ?_
  rw [gaugeHausdorffContent_def]
  refine iInf₂_le_of_le (fun _ ↦ {x}) (subset_iUnion (fun _ : ℕ ↦ ({x} : Set X)) 0)
    (iInf_le_of_le (fun _ ↦ ?_) ?_)
  · simp
  · simp

/-- `MeasureTheory.gaugeHausdorffMeasure f` assigns measure zero to all singletons. -/
instance instNullSingletonClassGaugeHausdorffMeasure {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (f : ℝ → ℝ) :
    NullSingletonClass (gaugeHausdorffMeasure f : Measure X) :=
  ⟨gaugeHausdorffMeasure_singleton_eq_zero f⟩

/-- Every countable subset has gauge Hausdorff measure zero. -/
theorem gaugeHausdorffMeasure_countable_eq_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (f : ℝ → ℝ) {E : Set X} (hE : E.Countable) :
    gaugeHausdorffMeasure f E = 0 :=
  hE.measure_zero (gaugeHausdorffMeasure f)

/-- Every set of strictly positive gauge Hausdorff measure is uncountable. -/
theorem not_countable_of_gaugeHausdorffMeasure_pos {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : ℝ → ℝ} {E : Set X} (hE : 0 < gaugeHausdorffMeasure f E) :
    ¬ E.Countable :=
  fun hcnt ↦ hE.ne' (gaugeHausdorffMeasure_countable_eq_zero f hcnt)

/-- **Continuum cardinality from closed subsets of positive gauge measure**: in a Polish metric
space $X$ with $|X| \le \mathfrak{c}$, if $K \subseteq E$, $K$ is closed, and
$\mathcal{H}^f(K) > 0$, then $|E| = \mathfrak{c}$. -/
theorem cardinal_eq_continuum_of_isClosed_subset_of_gaugeHausdorffMeasure_pos.{u} {X : Type u}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (hcard : Cardinal.mk X ≤ Cardinal.continuum) {f : ℝ → ℝ} {K E : Set X}
    (hKE : K ⊆ E) (hK : IsClosed K) (hpos : 0 < gaugeHausdorffMeasure f K) :
    Cardinal.mk E = Cardinal.continuum := by
  have hunc : ¬ K.Countable := not_countable_of_gaugeHausdorffMeasure_pos hpos
  obtain ⟨φ, hφ_range, -, hφ_inj⟩ := hK.exists_nat_bool_injection_of_not_countable hunc
  have hinj : Function.Injective (fun b : ℕ → Bool ↦
      (⟨φ b, hKE (hφ_range (Set.mem_range_self b))⟩ : E)) :=
    fun b₁ b₂ h ↦ hφ_inj (congrArg Subtype.val h)
  have hle_upper : Cardinal.mk E ≤ Cardinal.continuum :=
    (Cardinal.mk_le_of_injective Subtype.val_injective).trans hcard
  have hle_lower : Cardinal.continuum ≤ Cardinal.mk E := by
    have hlift : Cardinal.lift.{u, 0} (Cardinal.mk (ℕ → Bool)) ≤
        Cardinal.lift.{0, u} (Cardinal.mk E) :=
      Cardinal.lift_mk_le'.mpr ⟨⟨_, hinj⟩⟩
    rwa [← Cardinal.power_def Bool ℕ, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.two_power_aleph0, Cardinal.lift_continuum.{u, 0}, Cardinal.lift_uzero] at hlift
  exact le_antisymm hle_upper hle_lower

private lemma ediam_image_of_dist_eq_mul {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {S : X → Y} {lam : ℝ} (hlam : 0 < lam)
    (hdist : ∀ x₁ x₂, dist (S x₁) (S x₂) = lam * dist x₁ x₂) (A : Set X) :
    Metric.ediam (S '' A) = ENNReal.ofReal lam * Metric.ediam A := by
  have hedist : ∀ x₁ x₂ : X, edist (S x₁) (S x₂) = ENNReal.ofReal lam * edist x₁ x₂ :=
    fun x₁ x₂ ↦ by rw [edist_dist, edist_dist, hdist, ENNReal.ofReal_mul hlam.le]
  simp only [Metric.ediam, iSup_image, hedist, ENNReal.mul_iSup]

private lemma gaugeWeight_mul_ofReal_eq {f : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {d : ℝ≥0∞} (hd_top : d ≠ ⊤) :
    gaugeWeight f (ENNReal.ofReal lam * d) = gaugeWeight (fun r ↦ f (lam * r)) d := by
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hmul0 : ENNReal.ofReal lam * d ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr hlam).ne' hd0
    have hmul_top : ENNReal.ofReal lam * d ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd_top
    rw [gaugeWeight_eq_ofReal f hmul0 hmul_top, gaugeWeight_eq_ofReal _ hd0 hd_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]

/-- **Exact similarity scaling of gauge Hausdorff measure**: if $S : X \to Y$ satisfies
$d(S(x_1), S(x_2)) = \lambda\,d(x_1, x_2)$ with $\lambda > 0$ and $f$ is monotone on $(0, \infty)$,
then $\mathcal{H}^f(S(E)) = \mathcal{H}^{r \mapsto f(\lambda r)}(E)$. -/
theorem gaugeHausdorffMeasure_image_eq_scale_of_dist_eq_mul {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : X → Y} {lam : ℝ} (hlam : 0 < lam)
    (hdist : ∀ x₁ x₂, dist (S x₁) (S x₂) = lam * dist x₁ x₂)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ioi 0)) (E : Set X) :
    gaugeHausdorffMeasure f (S '' E) = gaugeHausdorffMeasure (fun r ↦ f (lam * r)) E := by
  have hcont_eq : ∀ δ : ℝ, 0 < δ →
      gaugeHausdorffContent f (lam * δ) (S '' E) =
        gaugeHausdorffContent (fun r ↦ f (lam * r)) δ E := fun δ _ ↦ by
    refine le_antisymm ?_ ?_
    · rw [gaugeHausdorffContent_def, gaugeHausdorffContent_def]
      refine le_iInf₂ fun t hst ↦ le_iInf fun ht ↦ ?_
      refine iInf₂_le_of_le (fun n ↦ S '' (t n)) ?_ (iInf_le_of_le (fun n ↦ ?_) ?_)
      · rw [← Set.image_iUnion]; exact Set.image_mono hst
      · rw [ediam_image_of_dist_eq_mul hlam hdist, ENNReal.ofReal_mul hlam.le]
        exact mul_le_mul_of_nonneg_left (ht n) zero_le
      · refine le_of_eq (tsum_congr fun n ↦ ?_)
        rw [ediam_image_of_dist_eq_mul hlam hdist,
          gaugeWeight_mul_ofReal_eq hlam ((ht n).trans_lt ENNReal.ofReal_lt_top).ne]
    · rw [gaugeHausdorffContent_def, gaugeHausdorffContent_def]
      refine le_iInf₂ fun u hsu ↦ le_iInf fun hu ↦ ?_
      have ht_ediam : ∀ n, Metric.ediam (S ⁻¹' (u n)) ≤ ENNReal.ofReal δ := fun n ↦ by
        have hle : ENNReal.ofReal lam * Metric.ediam (S ⁻¹' (u n)) ≤
            ENNReal.ofReal lam * ENNReal.ofReal δ := by
          calc ENNReal.ofReal lam * Metric.ediam (S ⁻¹' (u n))
              = Metric.ediam (S '' (S ⁻¹' (u n))) :=
                (ediam_image_of_dist_eq_mul hlam hdist _).symm
            _ ≤ Metric.ediam (u n) := Metric.ediam_mono (Set.image_preimage_subset S (u n))
            _ ≤ ENNReal.ofReal (lam * δ) := hu n
            _ = ENNReal.ofReal lam * ENNReal.ofReal δ := ENNReal.ofReal_mul hlam.le
        have hinv := mul_le_mul_of_nonneg_left hle (zero_le : 0 ≤ (ENNReal.ofReal lam)⁻¹)
        have hcancel : (ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal lam = 1 :=
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hlam).ne' ENNReal.ofReal_ne_top
        rwa [← mul_assoc, hcancel, one_mul, ← mul_assoc, hcancel, one_mul] at hinv
      refine iInf₂_le_of_le (fun n ↦ S ⁻¹' (u n)) ?_ (iInf_le_of_le ht_ediam ?_)
      · intro x hx
        rcases Set.mem_iUnion.mp (hsu (Set.mem_image_of_mem S hx)) with ⟨n, hxn⟩
        exact Set.mem_iUnion.mpr ⟨n, hxn⟩
      · refine tsum_le_tsum fun n ↦ ?_
        rw [← gaugeWeight_mul_ofReal_eq hlam ((ht_ediam n).trans_lt ENNReal.ofReal_lt_top).ne,
          ← ediam_image_of_dist_eq_mul hlam hdist]
        exact gaugeWeight_mono hf_mono (Metric.ediam_mono (Set.image_preimage_subset S (u n)))
  have hmul_tend : Filter.Tendsto (fun δ : ℝ ↦ lam * δ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Filter.Tendsto (fun δ : ℝ ↦ lam * δ) (𝓝 0) (𝓝 (lam * 0)) :=
        continuousAt_const.mul continuousAt_id
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using mul_pos hlam hδ
  have htend_lhs : Filter.Tendsto (fun δ : ℝ ↦ gaugeHausdorffContent f (lam * δ) (S '' E))
      (𝓝[>] 0) (𝓝 (gaugeHausdorffMeasure f (S '' E))) :=
    (tendsto_gaugeHausdorffContent_nhdsGT_zero f (S '' E)).comp hmul_tend
  have htend_rhs : Filter.Tendsto
      (fun δ : ℝ ↦ gaugeHausdorffContent (fun r ↦ f (lam * r)) δ E)
      (𝓝[>] 0) (𝓝 (gaugeHausdorffMeasure (fun r ↦ f (lam * r)) E)) :=
    tendsto_gaugeHausdorffContent_nhdsGT_zero _ E
  refine tendsto_nhds_unique_of_eventuallyEq htend_lhs htend_rhs ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ using hcont_eq δ hδ

/-- **Asymptotic similarity scaling of gauge Hausdorff measure**: if $S : X \to Y$ satisfies
$d(S(x_1), S(x_2)) = \lambda\,d(x_1, x_2)$ with $\lambda > 0$, $f$ is monotone and eventually
positive near $0^+$, and $f(\lambda r)/f(r) \to L > 0$ as $r \to 0^+$, then
$\mathcal{H}^f(S(E)) = L\,\mathcal{H}^f(E)$. -/
theorem gaugeHausdorffMeasure_image_of_dist_eq_mul {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : X → Y} {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L)
    (hdist : ∀ x₁ x₂, dist (S x₁) (S x₂) = lam * dist x₁ x₂)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ioi 0))
    (hf_pos : ∀ᶠ r in 𝓝[>] 0, 0 < f r)
    (htend : Filter.Tendsto (fun r : ℝ ↦ f (lam * r) / f r) (𝓝[>] 0) (𝓝 L)) (E : Set X) :
    gaugeHausdorffMeasure f (S '' E) = ENNReal.ofReal L * gaugeHausdorffMeasure f E := by
  rw [gaugeHausdorffMeasure_image_eq_scale_of_dist_eq_mul hlam hdist hf_mono E,
    gaugeHausdorffMeasure_eq_smul_of_tendsto_div hL hf_pos htend,
    smul_apply, smul_eq_mul]

/-- **Scale-invariant similarity invariance ($L = 1$)**: if $S : X \to Y$ is a similarity of ratio
$\lambda > 0$ and $f(\lambda r)/f(r) \to 1$ as $r \to 0^+$ for $f$ monotone and eventually positive
near $0^+$, then $\mathcal{H}^f(S(E)) = \mathcal{H}^f(E)$. -/
theorem gaugeHausdorffMeasure_image_eq_of_dist_eq_mul {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : X → Y} {lam : ℝ} (hlam : 0 < lam)
    (hdist : ∀ x₁ x₂, dist (S x₁) (S x₂) = lam * dist x₁ x₂)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ioi 0))
    (hf_pos : ∀ᶠ r in 𝓝[>] 0, 0 < f r)
    (htend : Filter.Tendsto (fun r : ℝ ↦ f (lam * r) / f r) (𝓝[>] 0) (𝓝 1)) (E : Set X) :
    gaugeHausdorffMeasure f (S '' E) = gaugeHausdorffMeasure f E := by
  simpa using gaugeHausdorffMeasure_image_of_dist_eq_mul hlam zero_lt_one hdist hf_mono hf_pos
    htend E

/-- **Isometric invariance of gauge Hausdorff measure**: if $g : X \to Y$ is an isometry between
Borel extended metric spaces and $f$ is monotone on $(0, \infty)$, then
$\mathcal{H}^f(g(E)) = \mathcal{H}^f(E)$. -/
theorem gaugeHausdorffMeasure_image_of_isometry {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ioi 0)) {g : X → Y} (hg : Isometry g) (E : Set X) :
    gaugeHausdorffMeasure f (g '' E) = gaugeHausdorffMeasure f E := by
  rw [gaugeHausdorffMeasure_apply, gaugeHausdorffMeasure_apply]
  refine le_antisymm (iSup₂_mono fun r _ ↦ ?_) (iSup₂_mono fun r _ ↦ ?_)
  · refine le_iInf₂ fun t hEt ↦ le_iInf fun htr ↦ ?_
    have hcov : g '' E ⊆ ⋃ n, g '' t n := (Set.image_mono hEt).trans_eq Set.image_iUnion
    have hdiam : ∀ n, Metric.ediam (g '' t n) ≤ r := fun n ↦ (hg.ediam_image (t n)).trans_le (htr n)
    refine iInf₂_le_of_le (fun n ↦ g '' t n) hcov (iInf_le_of_le hdiam ?_)
    refine le_of_eq (congrArg tsum (funext fun n ↦ ?_))
    simp [Set.image_nonempty, hg.ediam_image]
  · refine le_iInf₂ fun u hEu ↦ le_iInf fun hur ↦ ?_
    have hcov : E ⊆ ⋃ n, g ⁻¹' u n := by
      rw [← Set.preimage_iUnion, ← Set.image_subset_iff]; exact hEu
    have hdiam_le : ∀ n, Metric.ediam (g ⁻¹' u n) ≤ Metric.ediam (u n) := fun n ↦ by
      rw [← hg.ediam_image (g ⁻¹' u n)]
      exact Metric.ediam_mono (Set.image_preimage_subset g (u n))
    refine iInf₂_le_of_le (fun n ↦ g ⁻¹' u n) hcov
      (iInf_le_of_le (fun n ↦ (hdiam_le n).trans (hur n)) ?_)
    exact tsum_le_tsum fun n ↦ iSup_le fun ⟨x, hx⟩ ↦
      le_iSup_of_le ⟨g x, hx⟩ (gaugeWeight_mono hf (hdiam_le n))

end ComparisonCardinalityScaling

/-! ### Logarithmic Gauge Function `logGauge` -/

section LogGauge

/-- The *logarithmic gauge function* $h_s : \mathbb{R} \to \mathbb{R}$ of exponent $s \in
\mathbb{R}$: equals $0$ for $r \le 0$, $(\log(1/r))^{-s}$ for $0 < r < e^{-1}$, and $1$ for
$r \ge e^{-1}$. -/
noncomputable def logGauge (s : ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if r < Real.exp (-1) then (Real.log (1 / r)) ^ (-s) else 1

/-- Definitional unfolding of `PaperLib.MeasureTheory.logGauge`. -/
theorem logGauge_def (s r : ℝ) :
    logGauge s r =
      if r ≤ 0 then 0 else if r < Real.exp (-1) then (Real.log (1 / r)) ^ (-s) else 1 := by
  rfl

@[simp, grind =]
theorem logGauge_zero (s : ℝ) : logGauge s 0 = 0 := by
  simp [logGauge_def]

/-- `logGauge s r` vanishes for all $r \le 0$. -/
theorem logGauge_of_nonpos {s r : ℝ} (hr : r ≤ 0) : logGauge s r = 0 := by
  simp [logGauge_def, hr]

private lemma logGauge_eq_rpow_of_lt_exp_neg_one {s r : ℝ} (hr0 : 0 < r)
    (hr1 : r < Real.exp (-1)) :
    logGauge s r = (Real.log (1 / r)) ^ (-s) := by
  rw [logGauge_def, ite_eq_right hr0.not_ge, ite_eq_left hr1]

private lemma one_lt_log_one_div_of_lt_exp_neg_one {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < Real.exp (-1)) : 1 < Real.log (1 / r) := by
  have hexp_lt : Real.exp 1 < 1 / r := by
    rw [lt_div_iff₀ hr0]
    have hmul := mul_lt_mul_of_pos_left hr1 (Real.exp_pos 1)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp_lt

/-- On $(0, e^{-1})$, `logGauge s r` equals $1 / (\log(1/r))^s$. -/
theorem logGauge_of_lt_exp_neg_one {s r : ℝ} (hr0 : 0 < r) (hr1 : r < Real.exp (-1)) :
    logGauge s r = 1 / (Real.log (1 / r)) ^ s := by
  have hlog_pos : 0 < Real.log (1 / r) := zero_lt_one.trans
    (one_lt_log_one_div_of_lt_exp_neg_one hr0 hr1)
  rw [logGauge_eq_rpow_of_lt_exp_neg_one hr0 hr1, Real.rpow_neg hlog_pos.le, inv_eq_one_div]

/-- On $(0, e^{-1})$, `logGauge 1 r` equals $1 / \log(1/r)$. -/
theorem logGauge_one_of_lt_exp_neg_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < Real.exp (-1)) :
    logGauge 1 r = 1 / Real.log (1 / r) := by
  rw [logGauge_of_lt_exp_neg_one hr0 hr1, Real.rpow_one]

/-- On $[e^{-1}, \infty)$, `logGauge s r` equals $1$. -/
theorem logGauge_of_exp_neg_one_le {s r : ℝ} (hr : Real.exp (-1) ≤ r) :
    logGauge s r = 1 := by
  have hr_pos : 0 < r := (Real.exp_pos (-1)).trans_le hr
  rw [logGauge_def, ite_eq_right hr_pos.not_ge, ite_eq_right hr.not_gt]

/-- At the threshold $r = e^{-1}$, `logGauge s (e^{-1}) = 1`. -/
@[simp, grind =]
theorem logGauge_exp_neg_one (s : ℝ) : logGauge s (Real.exp (-1)) = 1 :=
  logGauge_of_exp_neg_one_le le_rfl

private lemma tendsto_log_one_div_nhdsGT_zero :
    Filter.Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (𝓝[>] 0) Filter.atTop := by
  simpa only [Function.comp_def, one_div] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- `logGauge s r` is nonnegative for all $s, r \in \mathbb{R}$. -/
theorem logGauge_nonneg (s r : ℝ) : 0 ≤ logGauge s r := by
  by_cases hr0 : r ≤ 0
  · simp [logGauge_of_nonpos hr0]
  · push Not at hr0
    by_cases hr1 : r < Real.exp (-1)
    · rw [logGauge_eq_rpow_of_lt_exp_neg_one hr0 hr1]
      exact Real.rpow_nonneg
        (zero_lt_one.trans (one_lt_log_one_div_of_lt_exp_neg_one hr0 hr1)).le _
    · push Not at hr1
      rw [logGauge_of_exp_neg_one_le hr1]
      exact zero_le_one

/-- `logGauge s r` is strictly positive for all $s \in \mathbb{R}$ and $r > 0$. -/
theorem logGauge_pos {s r : ℝ} (hr : 0 < r) : 0 < logGauge s r := by
  by_cases hr1 : r < Real.exp (-1)
  · rw [logGauge_eq_rpow_of_lt_exp_neg_one hr hr1]
    exact Real.rpow_pos_of_pos
      (zero_lt_one.trans (one_lt_log_one_div_of_lt_exp_neg_one hr hr1)) _
  · push Not at hr1
    rw [logGauge_of_exp_neg_one_le hr1]
    exact zero_lt_one

/-- For $s > 0$, `logGauge s` is continuous on $\mathbb{R}$. -/
theorem continuous_logGauge {s : ℝ} (hs : 0 < s) : Continuous (logGauge s) := by
  let ϕ : ℝ → ℝ := fun r ↦ (Real.log (1 / r)) ^ (-s)
  have hϕ_cont : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt ϕ r := fun r hr ↦ by
    have h1_lt : 1 < 1 / r := (one_lt_div hr.1).mpr hr.2
    have hlog_pos : 0 < Real.log (1 / r) := Real.log_pos h1_lt
    have hdiv : ContinuousAt (fun x : ℝ ↦ 1 / x) r :=
      continuousAt_const.div continuousAt_id hr.1.ne'
    exact (hdiv.log (one_div_ne_zero hr.1.ne')).rpow_const (Or.inl hlog_pos.ne')
  have he_mem : Real.exp (-1) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos (-1), by
      simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)⟩
  have hϕ_e : ϕ (Real.exp (-1)) = 1 := by
    have hdiv : 1 / Real.exp (-1) = Real.exp 1 := by
      rw [one_div, ← Real.exp_neg, neg_neg]
    dsimp only [ϕ]
    rw [hdiv, Real.log_exp, Real.one_rpow]
  have htend0 : Filter.Tendsto ϕ (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp tendsto_log_one_div_nhdsGT_zero
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr ?_
    filter_upwards [Iio_mem_nhds hx0] with r hr
    exact (logGauge_of_nonpos hr.le).symm
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, ?_⟩
    · refine continuousWithinAt_const.congr
        (fun r hr ↦ logGauge_of_nonpos hr) (logGauge_zero s)
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, logGauge_zero]
      refine htend0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with r hr
      exact (logGauge_eq_rpow_of_lt_exp_neg_one hr.1 hr.2).symm
  · rcases lt_trichotomy x (Real.exp (-1)) with hxe | rfl | hxe
    · refine (hϕ_cont x ⟨hx0, hxe.trans he_mem.2⟩).congr ?_
      filter_upwards [Ioo_mem_nhds hx0 hxe] with r hr
      exact (logGauge_eq_rpow_of_lt_exp_neg_one hr.1 hr.2).symm
    · rw [continuousAt_iff_continuous_left_right]
      refine ⟨?_, ?_⟩
      · rw [← continuousWithinAt_Iio_iff_Iic]
        have hgoal_eq : logGauge s (Real.exp (-1)) = ϕ (Real.exp (-1)) := by
          rw [logGauge_of_exp_neg_one_le le_rfl, hϕ_e]
        rw [ContinuousWithinAt, hgoal_eq]
        refine (hϕ_cont _ he_mem).continuousWithinAt.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (Real.exp_pos (-1))] with r hr
        exact (logGauge_eq_rpow_of_lt_exp_neg_one hr.1 hr.2).symm
      · refine continuousWithinAt_const.congr
          (fun r hr ↦ logGauge_of_exp_neg_one_le hr)
          (logGauge_of_exp_neg_one_le le_rfl)
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x).congr ?_
      filter_upwards [Ioi_mem_nhds hxe] with r hr
      exact (logGauge_of_exp_neg_one_le hr.le).symm

/-- For $s > 0$, `logGauge s` is monotone on $\mathbb{R}$. -/
theorem monotone_logGauge {s : ℝ} (hs : 0 < s) : Monotone (logGauge s) := by
  intro r₁ r₂ hr
  by_cases hr₁ : r₁ ≤ 0
  · rw [logGauge_of_nonpos hr₁]; exact logGauge_nonneg s r₂
  · push Not at hr₁
    have hr₂ : 0 < r₂ := hr₁.trans_le hr
    by_cases hr₂_lt : r₂ < Real.exp (-1)
    · have hr₁_lt : r₁ < Real.exp (-1) := hr.trans_lt hr₂_lt
      have hlog₂ : 1 < Real.log (1 / r₂) := one_lt_log_one_div_of_lt_exp_neg_one hr₂ hr₂_lt
      have hlog_le : Real.log (1 / r₂) ≤ Real.log (1 / r₁) :=
        Real.log_le_log (one_div_pos.mpr hr₂) (one_div_le_one_div_of_le hr₁ hr)
      rw [logGauge_of_lt_exp_neg_one hr₁ hr₁_lt, logGauge_of_lt_exp_neg_one hr₂ hr₂_lt]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans hlog₂) s)
        (Real.rpow_le_rpow (zero_lt_one.trans hlog₂).le hlog_le hs.le)
    · push Not at hr₂_lt
      rw [logGauge_of_exp_neg_one_le hr₂_lt]
      by_cases hr₁_lt : r₁ < Real.exp (-1)
      · have hlog₁ : 1 < Real.log (1 / r₁) := one_lt_log_one_div_of_lt_exp_neg_one hr₁ hr₁_lt
        rw [logGauge_of_lt_exp_neg_one hr₁ hr₁_lt]
        exact (div_le_one (Real.rpow_pos_of_pos (zero_lt_one.trans hlog₁) s)).mpr
          (Real.one_lt_rpow hlog₁ hs).le
      · push Not at hr₁_lt
        rw [logGauge_of_exp_neg_one_le hr₁_lt]

/-- Every logarithmic gauge `logGauge s` with $s > 0$ is a dimension function. -/
theorem isDimensionFunction_logGauge {s : ℝ} (hs : 0 < s) :
    IsDimensionFunction (logGauge s) := by
  rw [isDimensionFunction_iff]
  refine ⟨(monotone_logGauge hs).monotoneOn _, (continuous_logGauge hs).continuousOn,
    fun _ hr ↦ logGauge_pos hr, ?_⟩
  simpa [logGauge_zero] using ((continuous_logGauge hs).tendsto 0).mono_left nhdsWithin_le_nhds

/-- For $s > 0$, `logGauge s r` tends to $0$ as $r \to 0^+$. -/
theorem tendsto_logGauge_zero {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (logGauge s) (𝓝[>] 0) (𝓝 0) :=
  (isDimensionFunction_logGauge hs).tendsto_zero

/-- **Slow variation of `logGauge`**: for every $s \in \mathbb{R}$ and $\lambda > 0$,
$\lim_{r \to 0^+} h_s(\lambda r)/h_s(r) = 1$. -/
theorem tendsto_logGauge_mul_div_one (s : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun r : ℝ ↦ logGauge s (lam * r) / logGauge s r) (𝓝[>] 0) (𝓝 1) := by
  let r₀ : ℝ := min (Real.exp (-1)) (Real.exp (-1) / lam)
  have hr₀ : 0 < r₀ := lt_min (Real.exp_pos (-1)) (div_pos (Real.exp_pos (-1)) hlam)
  have hratio : Filter.Tendsto (fun r : ℝ ↦ 1 - Real.log lam / Real.log (1 / r))
      (𝓝[>] 0) (𝓝 1) := by
    have h0 : Filter.Tendsto (fun r : ℝ ↦ 1 - Real.log lam / Real.log (1 / r))
        (𝓝[>] 0) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_log_one_div_nhdsGT_zero)
    rwa [sub_zero] at h0
  have hrpow : Filter.Tendsto (fun r : ℝ ↦ (1 - Real.log lam / Real.log (1 / r)) ^ (-s))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 := hratio.rpow_const (p := -s) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h1
  refine hrpow.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hr_lt : r < Real.exp (-1) := hr.2.trans_le (min_le_left _ _)
  have hlamr_pos : 0 < lam * r := mul_pos hlam hr.1
  have hlamr_lt : lam * r < Real.exp (-1) := by
    have hlt : r < Real.exp (-1) / lam := hr.2.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ hlam, mul_comm] at hlt
  have hlog_r_pos : 0 < Real.log (1 / r) :=
    zero_lt_one.trans (one_lt_log_one_div_of_lt_exp_neg_one hr.1 hr_lt)
  have hlog_lamr_pos : 0 < Real.log (1 / (lam * r)) :=
    zero_lt_one.trans (one_lt_log_one_div_of_lt_exp_neg_one hlamr_pos hlamr_lt)
  have hlog_sub : Real.log (1 / (lam * r)) = Real.log (1 / r) - Real.log lam := by
    have hdiv : 1 / (lam * r) = (1 / r) / lam := by ring
    rw [hdiv, Real.log_div (one_div_ne_zero hr.1.ne') hlam.ne']
  have hquot : 1 - Real.log lam / Real.log (1 / r) =
      Real.log (1 / (lam * r)) / Real.log (1 / r) := by
    rw [hlog_sub, sub_div, div_self hlog_r_pos.ne']
  rw [hquot, Real.div_rpow hlog_lamr_pos.le hlog_r_pos.le,
    logGauge_eq_rpow_of_lt_exp_neg_one hlamr_pos hlamr_lt,
    logGauge_eq_rpow_of_lt_exp_neg_one hr.1 hr_lt]

/-- Every logarithmic gauge `logGauge s` with $s > 0$ is a doubling dimension function. -/
theorem isDoublingDimensionFunction_logGauge {s : ℝ} (hs : 0 < s) :
    IsDoublingDimensionFunction (logGauge s) := by
  rw [isDoublingDimensionFunction_iff]
  refine ⟨isDimensionFunction_logGauge hs, 2, one_lt_two, ?_⟩
  have hev : ∀ᶠ r in 𝓝[>] 0, logGauge s (2 * r) / logGauge s r < 2 :=
    (tendsto_logGauge_mul_div_one s zero_lt_two).eventually (gt_mem_nhds one_lt_two)
  obtain ⟨δ, hδ, hδ_lt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨δ / 2, half_pos hδ, fun r hr0 hr_le ↦ ?_⟩
  have hmem : r ∈ Set.Ioo 0 δ := ⟨hr0, hr_le.trans_lt (half_lt_self hδ)⟩
  exact ((div_lt_iff₀ (logGauge_pos hr0)).mp (hδ_lt hmem)).le

/-- Exponent antitonicity: if $s_1 \le s_2$, then `logGauge s₂ r ≤ logGauge s₁ r` for all $r$. -/
theorem logGauge_anti_exponent {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (r : ℝ) :
    logGauge s₂ r ≤ logGauge s₁ r := by
  by_cases hr0 : r ≤ 0
  · simp [logGauge_of_nonpos hr0]
  · push Not at hr0
    by_cases hr1 : r < Real.exp (-1)
    · rw [logGauge_eq_rpow_of_lt_exp_neg_one hr0 hr1,
        logGauge_eq_rpow_of_lt_exp_neg_one hr0 hr1]
      exact Real.rpow_le_rpow_of_exponent_le
        (one_lt_log_one_div_of_lt_exp_neg_one hr0 hr1).le (neg_le_neg hs)
    · push Not at hr1
      rw [logGauge_of_exp_neg_one_le hr1, logGauge_of_exp_neg_one_le hr1]

/-- Asymptotic separation of logarithmic gauges: if $s_1 < s_2$, then
$\lim_{r \to 0^+} h_{s_2}(r)/h_{s_1}(r) = 0$. -/
theorem tendsto_logGauge_div_zero_of_lt {s₁ s₂ : ℝ} (hs : s₁ < s₂) :
    Filter.Tendsto (fun r : ℝ ↦ logGauge s₂ r / logGauge s₁ r) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Filter.Tendsto (fun r : ℝ ↦ (Real.log (1 / r)) ^ (-(s₂ - s₁)))
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp tendsto_log_one_div_nhdsGT_zero
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with r hr
  have hlog_pos : 0 < Real.log (1 / r) :=
    zero_lt_one.trans (one_lt_log_one_div_of_lt_exp_neg_one hr.1 hr.2)
  rw [logGauge_eq_rpow_of_lt_exp_neg_one hr.1 hr.2,
    logGauge_eq_rpow_of_lt_exp_neg_one hr.1 hr.2,
    ← Real.rpow_sub hlog_pos]
  congr 1; ring

/-- Sub-polynomial decay of power gauges relative to `logGauge`: for every $\alpha > 0$ and
$s \in \mathbb{R}$, $\lim_{r \to 0^+} r^\alpha / h_s(r) = 0$. -/
theorem tendsto_rpow_div_logGauge_zero {α : ℝ} (hα : 0 < α) (s : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ r ^ α / logGauge s r) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Filter.Tendsto
      (fun r : ℝ ↦ (Real.log (1 / r)) ^ s * Real.exp (-α * Real.log (1 / r))) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s α hα).comp tendsto_log_one_div_nhdsGT_zero
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with r hr
  have hlog_pos : 0 < Real.log (1 / r) :=
    zero_lt_one.trans (one_lt_log_one_div_of_lt_exp_neg_one hr.1 hr.2)
  have hexp : Real.exp (-α * Real.log (1 / r)) = r ^ α := by
    have hlog_inv : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
    rw [hlog_inv, Real.rpow_def_of_pos hr.1]
    congr 1; ring
  rw [hexp, logGauge_eq_rpow_of_lt_exp_neg_one hr.1 hr.2, Real.rpow_neg hlog_pos.le,
    div_inv_eq_mul, mul_comm]

end LogGauge

/-! ### Logarithmic Hausdorff Dimension `logHausdorffDim` -/

section LogHausdorffDim

/-- The *logarithmic Hausdorff dimension* $\dim_{\log}(E) \in [0, \infty]$ of a subset $E$ of a
Borel extended metric space $X$, defined as the infimum of all $s > 0$ for which
$\mathcal{H}^{h_s}(E) = 0$ (with $\inf \emptyset = \infty$). -/
noncomputable def logHausdorffDim {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Set X) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ gaugeHausdorffMeasure (logGauge s) E = 0 ∧
    d = ENNReal.ofReal s}

/-- Definitional unfolding of `PaperLib.MeasureTheory.logHausdorffDim`. -/
theorem logHausdorffDim_def {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Set X) :
    logHausdorffDim E =
      sInf {d : ℝ≥0∞ | ∃ s : ℝ, 0 < s ∧ gaugeHausdorffMeasure (logGauge s) E = 0 ∧
        d = ENNReal.ofReal s} := by
  rfl

/-- If $s > 0$ and $\mathcal{H}^{h_s}(E) = 0$, then $\dim_{\log}(E) \le s$. -/
theorem logHausdorffDim_le_ofReal_of_eq_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : ℝ} (hs : 0 < s) {E : Set X}
    (hE : gaugeHausdorffMeasure (logGauge s) E = 0) :
    logHausdorffDim E ≤ ENNReal.ofReal s := by
  rw [logHausdorffDim_def]
  exact sInf_le ⟨s, hs, hE, rfl⟩

/-- Every countable set has logarithmic Hausdorff dimension $0$. -/
theorem logHausdorffDim_countable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Set X} (hE : E.Countable) :
    logHausdorffDim E = 0 := by
  refine le_antisymm ?_ zero_le
  have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦
    logHausdorffDim_le_ofReal_of_eq_zero (inv_pos.mpr (by positivity))
      (gaugeHausdorffMeasure_countable_eq_zero _ hE))

@[simp, grind =]
theorem logHausdorffDim_empty {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    logHausdorffDim (∅ : Set X) = 0 :=
  logHausdorffDim_countable Set.countable_empty

/-- Every subsingleton subset of a Borel extended metric space has logarithmic Hausdorff dimension
$0$. -/
theorem logHausdorffDim_of_subsingleton {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set X} (hE : E.Subsingleton) :
    logHausdorffDim E = 0 :=
  logHausdorffDim_countable hE.countable

/-- Every singleton has logarithmic Hausdorff dimension $0$. -/
@[simp, grind =]
theorem logHausdorffDim_singleton {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x : X) :
    logHausdorffDim ({x} : Set X) = 0 :=
  logHausdorffDim_of_subsingleton subsingleton_singleton

/-- Set-inclusion monotonicity of `PaperLib.MeasureTheory.logHausdorffDim`. -/
@[gcongr, mono]
theorem logHausdorffDim_mono {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E₁ E₂ : Set X} (hE : E₁ ⊆ E₂) :
    logHausdorffDim E₁ ≤ logHausdorffDim E₂ := by
  rw [logHausdorffDim_def, logHausdorffDim_def]
  exact sInf_le_sInf fun _ ⟨s, hs, hnull, hd⟩ ↦ ⟨s, hs, measure_mono_null hE hnull, hd⟩

/-- If $s \in \mathbb{R}$ and $\mathcal{H}^{h_s}(E) \ne 0$, then $\max(s, 0) \le \dim_{\log}(E)$. -/
theorem ofReal_le_logHausdorffDim_of_ne_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : ℝ} {E : Set X}
    (hE : gaugeHausdorffMeasure (logGauge s) E ≠ 0) :
    ENNReal.ofReal s ≤ logHausdorffDim E := by
  rw [logHausdorffDim_def]
  refine le_sInf ?_
  rintro _ ⟨t, _, hnull, rfl⟩
  by_contra hlt
  have hts : t < s := lt_of_not_ge fun hle ↦ hlt (ENNReal.ofReal_le_ofReal hle)
  have hle_meas := Measure.le_iff'.mp
    (gaugeHausdorffMeasure_le_smul_of_eventually_le (X := X) zero_lt_one
      (Eventually.of_forall fun r ↦ by
        simpa using logGauge_anti_exponent hts.le r)) E
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_one, one_mul, hnull, nonpos_iff_eq_zero]
    at hle_meas
  exact hE hle_meas

/-- Specialization of `PaperLib.MeasureTheory.ofReal_le_logHausdorffDim_of_ne_zero` at $s = 1$:
if $\mathcal{H}^{h_1}(E) \ne 0$, then $1 \le \dim_{\log}(E)$. -/
theorem one_le_logHausdorffDim_of_ne_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set X} (hE : gaugeHausdorffMeasure (logGauge 1) E ≠ 0) :
    1 ≤ logHausdorffDim E := by
  simpa using ofReal_le_logHausdorffDim_of_ne_zero hE

/-- Critical exponent transition to $0$: if $0 < s_1 < s_2$ and $\mathcal{H}^{h_{s_1}}(E) < \infty$,
then $\mathcal{H}^{h_{s_2}}(E) = 0$. -/
theorem gaugeHausdorffMeasure_logGauge_eq_zero_of_lt {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂) {E : Set X}
    (hE : gaugeHausdorffMeasure (logGauge s₁) E < ⊤) :
    gaugeHausdorffMeasure (logGauge s₂) E = 0 := by
  refine gaugeHausdorffMeasure_eq_zero_of_tendsto_div_zero ?_
    (tendsto_logGauge_div_zero_of_lt hs) hE
  filter_upwards [self_mem_nhdsWithin] with r hr using (isDimensionFunction_logGauge hs₁).pos hr

/-- Critical exponent transition to $\infty$: if $0 < s_1 < s_2$ and
$\mathcal{H}^{h_{s_2}}(E) > 0$, then $\mathcal{H}^{h_{s_1}}(E) = \infty$. -/
theorem gaugeHausdorffMeasure_logGauge_eq_top_of_lt {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂) {E : Set X}
    (hE : 0 < gaugeHausdorffMeasure (logGauge s₂) E) :
    gaugeHausdorffMeasure (logGauge s₁) E = ⊤ := by
  refine gaugeHausdorffMeasure_eq_top_of_tendsto_div_zero ?_
    (tendsto_logGauge_div_zero_of_lt hs) hE
  filter_upwards [self_mem_nhdsWithin] with r hr using (isDimensionFunction_logGauge hs₁).pos hr

/-- If $0 < s < \dim_{\log}(E)$, then $\mathcal{H}^{h_s}(E) = \infty$. -/
theorem gaugeHausdorffMeasure_logGauge_eq_top_of_lt_logHausdorffDim {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 < s) {E : Set X}
    (hlt : ENNReal.ofReal s < logHausdorffDim E) :
    gaugeHausdorffMeasure (logGauge s) E = ⊤ := by
  by_contra hne
  have hlt_top : gaugeHausdorffMeasure (logGauge s) E < ⊤ := lt_top_iff_ne_top.mpr hne
  have hle : logHausdorffDim E ≤ ENNReal.ofReal s := by
    have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (s + ((n : ℝ) + 1)⁻¹))
        atTop (𝓝 (ENNReal.ofReal s)) := by
      have hreal : Filter.Tendsto (fun n : ℕ ↦ s + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (s + 0)) :=
        tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at hreal
      exact ENNReal.tendsto_ofReal hreal
    refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have hsn : s < s + ((n : ℝ) + 1)⁻¹ := lt_add_of_pos_right s (inv_pos.mpr (by positivity))
    exact logHausdorffDim_le_ofReal_of_eq_zero (hs.trans hsn)
      (gaugeHausdorffMeasure_logGauge_eq_zero_of_lt hs hsn hlt_top)
  exact hlt.not_ge hle

/-- If $s > 0$ and $\mathcal{H}^{h_s}(E) \ne \infty$, then $\dim_{\log}(E) \le s$. -/
theorem logHausdorffDim_le_ofReal_of_ne_top {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : ℝ} (hs : 0 < s) {E : Set X}
    (hE : gaugeHausdorffMeasure (logGauge s) E ≠ ⊤) :
    logHausdorffDim E ≤ ENNReal.ofReal s :=
  le_of_not_gt fun hlt ↦ hE (gaugeHausdorffMeasure_logGauge_eq_top_of_lt_logHausdorffDim hs hlt)

/-- If $\dim_{\log}(E) < s$, then $\mathcal{H}^{h_s}(E) = 0$. -/
theorem gaugeHausdorffMeasure_logGauge_eq_zero_of_logHausdorffDim_lt {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} {E : Set X}
    (hlt : logHausdorffDim E < ENNReal.ofReal s) :
    gaugeHausdorffMeasure (logGauge s) E = 0 := by
  by_contra hne
  exact hlt.not_ge (ofReal_le_logHausdorffDim_of_ne_zero hne)

/-- Upper-bound characterization: $\dim_{\log}(E) \le d$ if and only if
$\mathcal{H}^{h_s}(E) = 0$ for every $s \in \mathbb{R}$ with $d < s$. -/
theorem logHausdorffDim_le_iff {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {E : Set X} {d : ℝ≥0∞} :
    logHausdorffDim E ≤ d ↔
      ∀ s : ℝ, d < ENNReal.ofReal s → gaugeHausdorffMeasure (logGauge s) E = 0 := by
  refine ⟨fun hle s hds ↦
    gaugeHausdorffMeasure_logGauge_eq_zero_of_logHausdorffDim_lt (hle.trans_lt hds), fun h ↦ ?_⟩
  by_contra! hlt
  obtain ⟨x, hdx, hx_lt⟩ := exists_between hlt
  have hx_ne_top : x ≠ ⊤ := (hx_lt.trans_le le_top).ne
  have hx_pos : 0 < x.toReal := ENNReal.toReal_pos (zero_le.trans_lt hdx).ne' hx_ne_top
  have hx_eq : ENNReal.ofReal x.toReal = x := ENNReal.ofReal_toReal hx_ne_top
  have htop : gaugeHausdorffMeasure (logGauge x.toReal) E = ⊤ :=
    gaugeHausdorffMeasure_logGauge_eq_top_of_lt_logHausdorffDim hx_pos (hx_eq.symm ▸ hx_lt)
  have hzero : gaugeHausdorffMeasure (logGauge x.toReal) E = 0 := h x.toReal (hx_eq.symm ▸ hdx)
  exact ENNReal.top_ne_zero (htop.symm.trans hzero)

/-- Uniqueness of the critical logarithmic Hausdorff exponent: if $\mathcal{H}^{h_s}(E) = \infty$
for all $0 < s < d$ and $\mathcal{H}^{h_s}(E) = 0$ for all $s > d$, then
$\dim_{\log}(E) = d$. -/
theorem eq_logHausdorffDim_of_forall_lt_gt {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set X} {d : ℝ≥0∞}
    (hlt : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < d → gaugeHausdorffMeasure (logGauge s) E = ⊤)
    (hgt : ∀ s : ℝ, d < ENNReal.ofReal s → gaugeHausdorffMeasure (logGauge s) E = 0) :
    logHausdorffDim E = d := by
  refine le_antisymm (logHausdorffDim_le_iff.mpr hgt) ?_
  by_contra! hlt_d
  obtain ⟨x, hsx, hxd⟩ := exists_between hlt_d
  have hx_ne_top : x ≠ ⊤ := (hxd.trans_le le_top).ne
  have hx_pos : 0 < x.toReal := ENNReal.toReal_pos (zero_le.trans_lt hsx).ne' hx_ne_top
  have hx_eq : ENNReal.ofReal x.toReal = x := ENNReal.ofReal_toReal hx_ne_top
  have htop : gaugeHausdorffMeasure (logGauge x.toReal) E = ⊤ :=
    hlt x.toReal hx_pos (hx_eq.symm ▸ hxd)
  have hzero : gaugeHausdorffMeasure (logGauge x.toReal) E = 0 :=
    gaugeHausdorffMeasure_logGauge_eq_zero_of_logHausdorffDim_lt (hx_eq.symm ▸ hsx)
  exact ENNReal.top_ne_zero (htop.symm.trans hzero)

/-- Countable union stability of logarithmic Hausdorff dimension. -/
@[simp, grind =]
theorem logHausdorffDim_iUnion {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Sort*} [Countable ι] (E : ι → Set X) :
    logHausdorffDim (⋃ i, E i) = ⨆ i, logHausdorffDim (E i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ logHausdorffDim_mono (subset_iUnion E i))
  rw [logHausdorffDim_le_iff]
  intro s hs
  exact measure_iUnion_null fun i ↦
    gaugeHausdorffMeasure_logGauge_eq_zero_of_logHausdorffDim_lt
      ((le_iSup (fun j ↦ logHausdorffDim (E j)) i).trans_lt hs)

/-- Binary union stability of logarithmic Hausdorff dimension:
$\dim_{\log}(E_1 \cup E_2) = \max(\dim_{\log}(E_1), \dim_{\log}(E_2))$. -/
@[simp, grind =]
theorem logHausdorffDim_union {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (E₁ E₂ : Set X) :
    logHausdorffDim (E₁ ∪ E₂) = max (logHausdorffDim E₁) (logHausdorffDim E₂) := by
  rw [union_eq_iUnion, logHausdorffDim_iUnion, iSup_bool_eq, cond, cond]

/-- **Exact critical-value characterization**: if $s > 0$ and $0 < \mathcal{H}^{h_s}(E) < \infty$,
then $\dim_{\log}(E) = s$. -/
theorem logHausdorffDim_eq_ofReal_of_pos_of_lt_top {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {s : ℝ} (hs : 0 < s) {E : Set X}
    (hpos : 0 < gaugeHausdorffMeasure (logGauge s) E)
    (hlt : gaugeHausdorffMeasure (logGauge s) E < ⊤) :
    logHausdorffDim E = ENNReal.ofReal s := by
  refine le_antisymm ?_ (ofReal_le_logHausdorffDim_of_ne_zero hpos.ne')
  have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (s + ((n : ℝ) + 1)⁻¹))
      atTop (𝓝 (ENNReal.ofReal s)) := by
    have hreal : Filter.Tendsto (fun n : ℕ ↦ s + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (s + 0)) :=
      tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at hreal
    exact ENNReal.tendsto_ofReal hreal
  refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  have hsn_gt : s < s + ((n : ℝ) + 1)⁻¹ :=
    lt_add_of_pos_right s (inv_pos.mpr (by positivity))
  exact logHausdorffDim_le_ofReal_of_eq_zero (hs.trans hsn_gt)
    (gaugeHausdorffMeasure_logGauge_eq_zero_of_lt hs hsn_gt hlt)

/-- Any set of finite logarithmic Hausdorff dimension has classical Hausdorff dimension $0$. -/
theorem dimH_eq_zero_of_logHausdorffDim_lt_top {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set X} (h : logHausdorffDim E < ⊤) :
    dimH E = 0 := by
  obtain ⟨y, hEy, hy_top⟩ := exists_between h
  have hy_pos : 0 < y.toReal := ENNReal.toReal_pos (zero_le.trans_lt hEy).ne' hy_top.ne
  have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy_top.ne
  have hm_lt : gaugeHausdorffMeasure (logGauge y.toReal) E < ⊤ := by
    rw [gaugeHausdorffMeasure_logGauge_eq_zero_of_logHausdorffDim_lt (hy_eq.symm ▸ hEy)]
    exact ENNReal.zero_lt_top
  have hg_pos : ∀ᶠ r in 𝓝[>] 0, 0 < logGauge y.toReal r := by
    filter_upwards [self_mem_nhdsWithin] with r hr using
      (isDimensionFunction_logGauge hy_pos).pos hr
  by_contra hne
  obtain ⟨x, hx0, hxd⟩ := exists_between (pos_iff_ne_zero.mpr hne)
  have hx_ne_top : x ≠ ⊤ := (hxd.trans_le le_top).ne
  let d : ℝ≥0 := x.toNNReal
  have hd_eq : (d : ℝ≥0∞) = x := ENNReal.coe_toNNReal hx_ne_top
  have hd_pos : 0 < (d : ℝ) :=
    NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (hd_eq.symm ▸ hx0))
  have hμ0 : μH[(d : ℝ)] E = 0 := by
    rw [← gaugeHausdorffMeasure_rpow hd_pos]
    exact gaugeHausdorffMeasure_eq_zero_of_tendsto_div_zero hg_pos
      (tendsto_rpow_div_logGauge_zero hd_pos y.toReal) hm_lt
  exact (hd_eq ▸ hxd).not_ge
    (dimH_le_of_hausdorffMeasure_ne_top (hμ0.trans_ne ENNReal.zero_ne_top))

/-- **Similarity invariance of logarithmic Hausdorff measure**: every similarity $S : X \to Y$ of
ratio $\lambda > 0$ preserves $\mathcal{H}^{h_s}$ for every $s > 0$. -/
theorem gaugeHausdorffMeasure_logGauge_image_eq_of_dist_eq_mul {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : X → Y} {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hdist : ∀ x₁ x₂, dist (S x₁) (S x₂) = lam * dist x₁ x₂) (E : Set X) :
    gaugeHausdorffMeasure (logGauge s) (S '' E) = gaugeHausdorffMeasure (logGauge s) E := by
  have hdim := isDimensionFunction_logGauge hs
  refine gaugeHausdorffMeasure_image_eq_of_dist_eq_mul hlam hdist hdim.monotoneOn ?_
    (tendsto_logGauge_mul_div_one s hlam) E
  filter_upwards [self_mem_nhdsWithin] with r hr using hdim.pos hr

/-- **Similarity invariance of logarithmic Hausdorff dimension**: every similarity $S : X \to Y$ of
ratio $\lambda > 0$ preserves $\dim_{\log}$. -/
theorem logHausdorffDim_image_eq_of_dist_eq_mul {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : X → Y} {lam : ℝ} (hlam : 0 < lam)
    (hdist : ∀ x₁ x₂, dist (S x₁) (S x₂) = lam * dist x₁ x₂) (E : Set X) :
    logHausdorffDim (S '' E) = logHausdorffDim E := by
  rw [logHausdorffDim_def, logHausdorffDim_def]
  congr 1; ext d; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun s ↦ and_congr_right fun hs ↦ and_congr_left fun _ ↦ ?_
  rw [gaugeHausdorffMeasure_logGauge_image_eq_of_dist_eq_mul hlam hs hdist E]

/-- **Isometric invariance of logarithmic Hausdorff dimension**: every isometry $g : X \to Y$
between Borel extended metric spaces preserves $\dim_{\log}$. -/
theorem logHausdorffDim_image_of_isometry {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {g : X → Y} (hg : Isometry g) (E : Set X) :
    logHausdorffDim (g '' E) = logHausdorffDim E := by
  rw [logHausdorffDim_def, logHausdorffDim_def]
  congr 1; ext d; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun s ↦ and_congr_right fun hs ↦ and_congr_left fun _ ↦ ?_
  rw [gaugeHausdorffMeasure_image_of_isometry ((monotone_logGauge hs).monotoneOn _) hg E]

/-- Any set of positive $\alpha$-dimensional Hausdorff measure ($\alpha > 0$) has infinite
logarithmic Hausdorff measure $\mathcal{H}^{h_s}(E) = \infty$ for every $s > 0$. -/
theorem gaugeHausdorffMeasure_logGauge_eq_top_of_hausdorffMeasure_pos {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {α s : ℝ} (hα : 0 < α) (hs : 0 < s) {E : Set X}
    (hE : 0 < μH[α] E) :
    gaugeHausdorffMeasure (logGauge s) E = ⊤ := by
  rw [← gaugeHausdorffMeasure_rpow hα] at hE
  refine gaugeHausdorffMeasure_eq_top_of_tendsto_div_zero ?_
    (tendsto_rpow_div_logGauge_zero hα s) hE
  filter_upwards [self_mem_nhdsWithin] with r hr using (isDimensionFunction_logGauge hs).pos hr

/-- Any set of positive $\alpha$-dimensional Hausdorff measure ($\alpha > 0$) has infinite
logarithmic Hausdorff dimension $\dim_{\log}(E) = \infty$. -/
theorem logHausdorffDim_eq_top_of_hausdorffMeasure_pos {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {α : ℝ} (hα : 0 < α) {E : Set X}
    (hE : 0 < μH[α] E) :
    logHausdorffDim E = ⊤ := by
  rw [logHausdorffDim_def, eq_top_iff, le_sInf_iff]
  rintro _ ⟨s, hs, hnull, -⟩
  rw [gaugeHausdorffMeasure_logGauge_eq_top_of_hausdorffMeasure_pos hα hs hE] at hnull
  exact absurd hnull ENNReal.top_ne_zero

/-- Concrete positive benchmark on $\mathbb{R}$: the unit interval $[0, 1]$ has infinite logarithmic
Hausdorff dimension $\dim_{\log}([0, 1]) = \infty$. -/
theorem logHausdorffDim_Icc_zero_one :
    logHausdorffDim (Set.Icc (0 : ℝ) 1) = ⊤ := by
  refine logHausdorffDim_eq_top_of_hausdorffMeasure_pos (α := 1) zero_lt_one ?_
  rw [← gaugeHausdorffMeasure_rpow zero_lt_one]
  have hid : (fun r : ℝ ↦ r ^ (1 : ℝ)) = id := by funext r; simp
  rw [hid, gaugeHausdorffMeasure_id_Icc]
  exact zero_lt_one

/-- Concrete negative benchmark on $\mathbb{R}$: the image of $\mathbb{N}$ in $\mathbb{R}$ has
logarithmic Hausdorff dimension $\dim_{\log}(\mathbb{N}) = 0$. -/
theorem logHausdorffDim_range_natCast :
    logHausdorffDim (Set.range (Nat.cast : ℕ → ℝ)) = 0 :=
  logHausdorffDim_countable (Set.countable_range _)

/-- Concrete negative benchmark on $\mathbb{R}$: the set of rational numbers $\mathbb{Q} \subseteq
\mathbb{R}$ has logarithmic Hausdorff dimension $\dim_{\log}(\mathbb{Q}) = 0$. -/
theorem logHausdorffDim_range_ratCast :
    logHausdorffDim (Set.range ((↑) : ℚ → ℝ)) = 0 :=
  logHausdorffDim_countable (Set.countable_range _)

end LogHausdorffDim

end PaperLib.MeasureTheory
