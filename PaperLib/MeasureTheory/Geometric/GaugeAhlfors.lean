module

public import PaperLib.MeasureTheory.Covering.LocalDoublingDensity
public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
public import PaperLib.MeasureTheory.Geometric.GaugeHausdorff

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Gauge-Ahlfors Regularity, Transformed Balls, and Gauge-Hausdorff Bridges

General-gauge Ahlfors regularity (`MeasureTheory.IsGaugeAhlforsRegularUpTo`), antitone-ratio
doubling inheritance (`MeasureTheory.IsDoublingDimensionFunction.of_antitoneOn_div`), right-inverse
identities for general dimension functions
(`MeasureTheory.apply_gaugeInv_eq_of_isDimensionFunction`),
transformed radii and balls (`MeasureTheory.transformedRadius`, `MeasureTheory.transformedBall`),
bridges from power-law `IsAhlforsRegularUpTo`, to `IsLocallyDoublingOn`, and to
`gaugeHausdorffMeasure` (lower mass-distribution bound, null-set transfer, and infinite
$\mathcal{H}^f$-measure on balls when $f(r)/g(r) \to \infty$), together with witnesses on
$\mathbb{R}$.

## Main declarations

- `MeasureTheory.IsDoublingDimensionFunction.of_antitoneOn_div`,
  `MeasureTheory.apply_gaugeInv_eq_of_isDimensionFunction`
- `MeasureTheory.transformedRadius`, `MeasureTheory.transformedRadius_def`,
  `MeasureTheory.transformedRadius_nonneg`, `MeasureTheory.transformedRadius_rpow`,
  `MeasureTheory.tendsto_transformedRadius_zero`
- `MeasureTheory.transformedBall`, `MeasureTheory.transformedBall_def`,
  `MeasureTheory.transformedBall_rpow`
- `MeasureTheory.IsGaugeAhlforsRegularUpTo`, `MeasureTheory.isGaugeAhlforsRegularUpTo_def`,
  `MeasureTheory.isGaugeAhlforsRegularUpTo_iff`,
  `MeasureTheory.IsAhlforsRegularUpTo.isGaugeAhlforsRegularUpTo`,
  `MeasureTheory.IsGaugeAhlforsRegularUpTo.isLocallyDoublingOn`,
  `MeasureTheory.IsGaugeAhlforsRegularUpTo.measure_singleton_eq_zero`,
  `MeasureTheory.IsGaugeAhlforsRegularUpTo.measure_le_gaugeHausdorffMeasure`,
  `MeasureTheory.IsGaugeAhlforsRegularUpTo.gaugeHausdorffMeasure_eq_zero_of_measure_eq_zero`,
  `MeasureTheory.IsGaugeAhlforsRegularUpTo.gaugeHausdorffMeasure_inter_ball_eq_top`
- `MeasureTheory.isGaugeAhlforsRegularUpTo_volume_Icc`,
  `MeasureTheory.not_isGaugeAhlforsRegularUpTo_zero`
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Antitone Ratios, Generalized Inverses, and Transformed Balls -/

section GaugeRatioAndTransform

/-- If $f$ is a dimension function, $g$ is a doubling dimension function, and $r \mapsto f(r)/g(r)$
is antitone on $(0, \infty)$, then $f$ is also a doubling dimension function. -/
theorem IsDoublingDimensionFunction.of_antitoneOn_div {f g : ℝ → ℝ}
    (hf : IsDimensionFunction f) (hg : IsDoublingDimensionFunction g)
    (hanti : AntitoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0)) :
    IsDoublingDimensionFunction f := by
  obtain ⟨hg_dim, c, hc, r₀, hr₀, hdoub⟩ := hg
  refine ⟨hf, c, hc, r₀, hr₀, fun r hr hr0 ↦ ?_⟩
  have h2r : 0 < 2 * r := by positivity
  have hdiv : f (2 * r) / g (2 * r) ≤ f r / g r := hanti hr h2r (by linarith)
  have hfr : f (2 * r) ≤ (f r / g r) * g (2 * r) :=
    (div_le_iff₀ (hg_dim.pos h2r)).mp hdiv
  have hmul : (f r / g r) * g (2 * r) ≤ (f r / g r) * (c * g r) :=
    mul_le_mul_of_nonneg_left (hdoub r hr hr0) (div_nonneg (hf.pos hr).le (hg_dim.pos hr).le)
  have hgr : g r ≠ 0 := (hg_dim.pos hr).ne'
  calc f (2 * r) ≤ (f r / g r) * (c * g r) := hfr.trans hmul
    _ = c * f r := by field_simp [hgr]

/-- Right-inverse identity `g (gaugeInv g y) = y` for any dimension function $g$ (without requiring
strict monotonicity) whenever $0 < y < g(r_1)$ for some $r_1 > 0$. -/
theorem apply_gaugeInv_eq_of_isDimensionFunction {g : ℝ → ℝ} (hg : IsDimensionFunction g)
    {r₁ y : ℝ} (hr₁ : 0 < r₁) (hy0 : 0 < y) (hyr₁ : y < g r₁) : g (gaugeInv g y) = y := by
  let S : Set ℝ := {t : ℝ | 0 < t ∧ g t ≤ y}
  have hs_pos : 0 < gaugeInv g y := gaugeInv_pos hg.monotoneOn hg.tendsto_zero hr₁ hy0 hyr₁
  have hS_bdd : BddAbove S := ⟨r₁, fun t ht ↦ by
    by_contra hlt
    exact (hyr₁.trans_le (hg.monotoneOn hr₁ ht.1 (not_le.mp hlt).le)).not_ge ht.2⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨t₀, ht₀_pos, hgt₀⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0)
      (hg.tendsto_zero.eventually (gt_mem_nhds hy0))).exists
    exact ⟨t₀, ht₀_pos, hgt₀.le⟩
  have hcont : ContinuousAt g (gaugeInv g y) :=
    hg.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hs_pos)
  refine le_antisymm ?_ ?_
  · have hmem_cl : gaugeInv g y ∈ closure S := csSup_mem_closure hS_ne hS_bdd
    have hgt_cl : g (gaugeInv g y) ∈ closure (g '' S) := mem_closure_image hcont hmem_cl
    have hsub : closure (g '' S) ⊆ Set.Iic y :=
      isClosed_Iic.closure_subset_iff.mpr (by rintro _ ⟨t, ht, rfl⟩; exact ht.2)
    exact hsub hgt_cl
  · have htend_arg : Filter.Tendsto (fun n : ℕ ↦ gaugeInv g y + ((n : ℝ) + 1)⁻¹)
        Filter.atTop (𝓝 (gaugeInv g y + 0)) :=
      tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at htend_arg
    refine ge_of_tendsto (hcont.tendsto.comp htend_arg) (Eventually.of_forall fun n ↦ ?_)
    have hgt : gaugeInv g y < gaugeInv g y + ((n : ℝ) + 1)⁻¹ :=
      lt_add_of_pos_right _ (by positivity)
    by_contra hlt
    push Not at hlt
    exact hgt.not_ge (le_csSup hS_bdd ⟨hs_pos.trans hgt, hlt.le⟩)

/-- The *transformed radius* $r^f := g^{-1}(f(r))$ associated to gauges $g, f$ and radius $r$. -/
noncomputable def transformedRadius (g f : ℝ → ℝ) (r : ℝ) : ℝ := gaugeInv g (f r)

/-- Definitional unfolding of `MeasureTheory.transformedRadius`. -/
theorem transformedRadius_def (g f : ℝ → ℝ) (r : ℝ) :
    transformedRadius g f r = gaugeInv g (f r) := rfl

/-- The transformed radius is always nonnegative. -/
theorem transformedRadius_nonneg (g f : ℝ → ℝ) (r : ℝ) : 0 ≤ transformedRadius g f r :=
  gaugeInv_nonneg g (f r)

/-- Closed form of `transformedRadius` when $g(r) = r^\gamma$ ($\gamma > 0$). -/
theorem transformedRadius_rpow {γ : ℝ} (hγ : 0 < γ) (f : ℝ → ℝ) {r : ℝ} (hfr : 0 < f r) :
    transformedRadius (fun t : ℝ ↦ t ^ γ) f r = (f r) ^ (1 / γ) :=
  gaugeInv_rpow hγ hfr

/-- If $f$ and $g$ are dimension functions and $r_i \to 0^+$ with $r_i > 0$, then the transformed
radii $g^{-1}(f(r_i))$ tend to $0^+$. -/
theorem tendsto_transformedRadius_zero {g f : ℝ → ℝ} (hg : IsDimensionFunction g)
    (hf : IsDimensionFunction f) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun i ↦ transformedRadius g f (r i)) Filter.atTop (𝓝[>] 0) := by
  have hr_gt : Filter.Tendsto r Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_tend
      (Eventually.of_forall hr)
  have hfr_gt : Filter.Tendsto (fun i ↦ f (r i)) Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hf.tendsto_zero.comp hr_gt)
      (Eventually.of_forall fun i ↦ hf.pos (hr i))
  exact (tendsto_gaugeInv_zero hg.monotoneOn (fun t ht ↦ hg.pos ht) hg.tendsto_zero).comp hfr_gt

/-- The *transformed open ball* $B^f(x, r) := B(x, g^{-1}(f(r)))$. -/
noncomputable def transformedBall {X : Type*} [PseudoMetricSpace X] (g f : ℝ → ℝ) (x : X)
    (r : ℝ) : Set X :=
  Metric.ball x (transformedRadius g f r)

/-- Definitional unfolding of `MeasureTheory.transformedBall`. -/
theorem transformedBall_def {X : Type*} [PseudoMetricSpace X] (g f : ℝ → ℝ) (x : X) (r : ℝ) :
    transformedBall g f x r = Metric.ball x (transformedRadius g f r) := rfl

/-- Closed form of `transformedBall` when $g(t) = t^\gamma$ ($\gamma > 0$). -/
theorem transformedBall_rpow {X : Type*} [PseudoMetricSpace X] {γ : ℝ} (hγ : 0 < γ)
    (f : ℝ → ℝ) (x : X) {r : ℝ} (hfr : 0 < f r) :
    transformedBall (fun t : ℝ ↦ t ^ γ) f x r = Metric.ball x ((f r) ^ (1 / γ)) := by
  rw [transformedBall_def, transformedRadius_rpow hγ f hfr]

end GaugeRatioAndTransform

/-! ### Gauge-Ahlfors Regular Measures and Bridges -/

section GaugeAhlforsRegular

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure $\mu$ on $X$ is *gauge-Ahlfors $(g, c_1, c_2)$-regular on $K \subseteq X$ up to
scale $r_0 > 0$* if $c_1, c_2, r_0 > 0$, $\mu(K^c) = 0$, and
$c_1 g(r) \le \mu(\overline{B}(x, r)) \le c_2 g(r)$ for all $x \in K$ and $0 < r \le r_0$. -/
def IsGaugeAhlforsRegularUpTo (μ : Measure X) (g : ℝ → ℝ) (c₁ c₂ r₀ : ℝ) (K : Set X) : Prop :=
  0 < c₁ ∧ 0 < c₂ ∧ 0 < r₀ ∧ μ Kᶜ = 0 ∧
    ∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ENNReal.ofReal (c₁ * g r) ≤ μ (Metric.closedBall x r) ∧
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * g r)

/-- Definitional unfolding of `MeasureTheory.IsGaugeAhlforsRegularUpTo`. -/
theorem isGaugeAhlforsRegularUpTo_def (μ : Measure X) (g : ℝ → ℝ) (c₁ c₂ r₀ : ℝ) (K : Set X) :
    IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K =
      (0 < c₁ ∧ 0 < c₂ ∧ 0 < r₀ ∧ μ Kᶜ = 0 ∧
        ∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
          ENNReal.ofReal (c₁ * g r) ≤ μ (Metric.closedBall x r) ∧
            μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * g r)) := rfl

/-- Characterization of `MeasureTheory.IsGaugeAhlforsRegularUpTo` by its defining conditions. -/
@[simp, grind =]
theorem isGaugeAhlforsRegularUpTo_iff {μ : Measure X} {g : ℝ → ℝ} {c₁ c₂ r₀ : ℝ} {K : Set X} :
    IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K ↔
      0 < c₁ ∧ 0 < c₂ ∧ 0 < r₀ ∧ μ Kᶜ = 0 ∧
        ∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
          ENNReal.ofReal (c₁ * g r) ≤ μ (Metric.closedBall x r) ∧
            μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * g r) := Iff.rfl

variable {μ : Measure X} {g : ℝ → ℝ} {c₁ c₂ r₀ : ℝ} {K : Set X}

/-- Strict positivity $c_1 > 0$ of the lower gauge-Ahlfors constant. -/
theorem IsGaugeAhlforsRegularUpTo.c₁_pos (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K) :
    0 < c₁ := h.1

/-- Strict positivity $c_2 > 0$ of the upper gauge-Ahlfors constant. -/
theorem IsGaugeAhlforsRegularUpTo.c₂_pos (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K) :
    0 < c₂ := h.2.1

/-- Strict positivity $r_0 > 0$ of the gauge-Ahlfors scale horizon. -/
theorem IsGaugeAhlforsRegularUpTo.r₀_pos (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K) :
    0 < r₀ := h.2.2.1

/-- Support nullity $\mu(K^c) = 0$. -/
theorem IsGaugeAhlforsRegularUpTo.measure_compl (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K) :
    μ Kᶜ = 0 := h.2.2.2.1

/-- Lower closed-ball bound $c_1 g(r) \le \mu(\overline{B}(x, r))$. -/
theorem IsGaugeAhlforsRegularUpTo.le_measure_closedBall
    (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K) {x : X} (hx : x ∈ K) {r : ℝ} (hr : 0 < r)
    (hr0 : r ≤ r₀) : ENNReal.ofReal (c₁ * g r) ≤ μ (Metric.closedBall x r) :=
  (h.2.2.2.2 x hx r hr hr0).1

/-- Upper closed-ball bound $\mu(\overline{B}(x, r)) \le c_2 g(r)$. -/
theorem IsGaugeAhlforsRegularUpTo.measure_closedBall_le
    (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K) {x : X} (hx : x ∈ K) {r : ℝ} (hr : 0 < r)
    (hr0 : r ≤ r₀) : μ (Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * g r) :=
  (h.2.2.2.2 x hx r hr hr0).2

/-- Intersecting with $K$ does not change $\mu$-measure when $\mu(K^c) = 0$. -/
theorem IsGaugeAhlforsRegularUpTo.measure_inter_eq
    (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K) (A : Set X) : μ (K ∩ A) = μ A := by
  refine le_antisymm (measure_mono inter_subset_right) ?_
  have hsub : A ⊆ (K ∩ A) ∪ Kᶜ := fun y hy ↦ by
    by_cases hyK : y ∈ K
    · exact Or.inl ⟨hyK, hy⟩
    · exact Or.inr hyK
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h.measure_compl, add_zero]))

/-- Every power-law Ahlfors regular measure supported on $K$ (`μ Kᶜ = 0`) is gauge-Ahlfors regular
for $g(r) = r^s$ at every positive finite scale $r_0$ with $\mathrm{ofReal}(r_0) < R_0$. -/
theorem IsAhlforsRegularUpTo.isGaugeAhlforsRegularUpTo {s : ℝ} {R₀ : ℝ≥0∞}
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K) (hK : μ Kᶜ = 0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀R : ENNReal.ofReal r₀ < R₀) :
    IsGaugeAhlforsRegularUpTo μ (fun r : ℝ ↦ r ^ s) c₁ c₂ r₀ K := by
  have hinter : ∀ A : Set X, μ (K ∩ A) = μ A := fun A ↦ by
    refine le_antisymm (measure_mono inter_subset_right) ?_
    have hsub : A ⊆ (K ∩ A) ∪ Kᶜ := fun y hy ↦ by
      by_cases hyK : y ∈ K
      · exact Or.inl ⟨hyK, hy⟩
      · exact Or.inr hyK
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hK, add_zero]))
  refine ⟨h.c₁_pos, h.c₂_pos, hr₀, hK, fun x hx r hr hrle ↦ ?_⟩
  have hrR : ENNReal.ofReal r < R₀ := (ENNReal.ofReal_le_ofReal hrle).trans_lt hr₀R
  rw [← hinter (Metric.closedBall x r)]
  exact ⟨h.le_measure_inter_closedBall hx hr hrR, h.measure_inter_closedBall_le hx hr hrR⟩

/-- Any gauge-Ahlfors regular measure with a doubling dimension function $g$ is locally doubling on
$K$. -/
theorem IsGaugeAhlforsRegularUpTo.isLocallyDoublingOn
    (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K) (hg : IsDoublingDimensionFunction g) :
    IsLocallyDoublingOn μ K := by
  obtain ⟨C₄, hC₄, r₁, hr₁, hscale⟩ := hg.scale_le (k := 4) (by norm_num)
  have hC_pos : 0 < C₄ * c₂ / c₁ := div_pos (mul_pos hC₄ h.c₂_pos) h.c₁_pos
  refine ⟨C₄ * c₂ / c₁, hC_pos, fun x hx ↦
    ⟨min (r₀ / 2) (2 * r₁), lt_min (half_pos h.r₀_pos) (by positivity), fun r hr hle ↦ ?_⟩⟩
  have h2r_le : 2 * r ≤ r₀ := by linarith [hle.trans (min_le_left _ _)]
  have hhalf_le_r₁ : r / 2 ≤ r₁ := by linarith [hle.trans (min_le_right _ _)]
  have hup : μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal (c₂ * g (2 * r)) :=
    (measure_mono Metric.ball_subset_closedBall).trans
      (h.measure_closedBall_le hx (by positivity) h2r_le)
  have hlow : ENNReal.ofReal (c₁ * g (r / 2)) ≤ μ (Metric.ball x r) :=
    (h.le_measure_closedBall hx (half_pos hr) (by linarith)).trans
      (measure_mono (Metric.closedBall_subset_ball (by linarith)))
  have hgr : g (2 * r) ≤ C₄ * g (r / 2) := by
    simpa [show (4 : ℝ) * (r / 2) = 2 * r by ring] using hscale (r / 2) (half_pos hr) hhalf_le_r₁
  have halg : c₂ * (C₄ * g (r / 2)) = (C₄ * c₂ / c₁) * (c₁ * g (r / 2)) := by
    have hc₁ := h.c₁_pos.ne'; field_simp [hc₁]
  calc μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal (c₂ * g (2 * r)) := hup
    _ ≤ ENNReal.ofReal (c₂ * (C₄ * g (r / 2))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgr h.c₂_pos.le)
    _ = ENNReal.ofReal (C₄ * c₂ / c₁) * ENNReal.ofReal (c₁ * g (r / 2)) := by
        rw [halg, ENNReal.ofReal_mul hC_pos.le]
    _ ≤ ENNReal.ofReal (C₄ * c₂ / c₁) * μ (Metric.ball x r) := by gcongr

/-- If $g$ is a dimension function and $\mu$ is gauge-Ahlfors regular on $K$, then $\mu(\{x\}) = 0$
for every $x \in K$. -/
theorem IsGaugeAhlforsRegularUpTo.measure_singleton_eq_zero
    (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K) (hg : IsDimensionFunction g)
    {x : X} (hx : x ∈ K) : μ {x} = 0 := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c₂ * g (r₀ / (n + 2 : ℝ))))
      Filter.atTop (𝓝 0) := by
    have harg : Filter.Tendsto (fun n : ℕ ↦ r₀ / (n + 2 : ℝ)) Filter.atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ div_pos h.r₀_pos (by positivity))
    simpa [mul_zero] using ENNReal.tendsto_ofReal
      ((hg.tendsto_zero.comp harg).const_mul c₂)
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ ?_) zero_le
  have hrn_pos : 0 < r₀ / (n + 2 : ℝ) := div_pos h.r₀_pos (by positivity)
  have hrn_le : r₀ / (n + 2 : ℝ) ≤ r₀ := div_le_self h.r₀_pos.le (by linarith)
  exact (measure_mono (singleton_subset_iff.mpr (mem_closedBall_self hrn_pos.le))).trans
    (h.measure_closedBall_le hx hrn_pos hrn_le)

end GaugeAhlforsRegular

section GaugeAhlforsHausdorff

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {g : ℝ → ℝ} {c₁ c₂ r₀ : ℝ} {K : Set X}

/-- Lower gauge-Hausdorff bound: $\mu(A) \le c_2\,\mathcal{H}^g(A)$ for every $A \subseteq K$. -/
theorem IsGaugeAhlforsRegularUpTo.measure_le_gaugeHausdorffMeasure
    (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K) (hg : IsDimensionFunction g)
    {A : Set X} (hAK : A ⊆ K) :
    μ A ≤ ENNReal.ofReal c₂ * gaugeHausdorffMeasure g A := by
  refine le_gaugeHausdorffMeasure_of_measure_closedBall_le h.c₂_pos h.r₀_pos
    (fun x hxA ↦ le_antisymm
      ((measure_mono inter_subset_right).trans_eq (h.measure_singleton_eq_zero hg (hAK hxA)))
      zero_le)
    fun x hxA r hr hr0 ↦ ?_
  rw [← ENNReal.ofReal_mul h.c₂_pos.le]
  exact (measure_mono inter_subset_right).trans (h.measure_closedBall_le (hAK hxA) hr hr0)

private lemma gaugeHausdorffMeasure_le_of_isOpen_aux
    (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K) (hg : IsDimensionFunction g)
    {C₁₀ r₁₀ : ℝ} (hC₁₀ : 0 < C₁₀) (hr₁₀ : 0 < r₁₀)
    (hscale : ∀ r : ℝ, 0 < r → r ≤ r₁₀ → g (10 * r) ≤ C₁₀ * g r)
    {A U : Set X} (hAK : A ⊆ K) (hU : IsOpen U) (hAU : A ⊆ U) :
    gaugeHausdorffMeasure g A ≤ ENNReal.ofReal (C₁₀ / c₁) * μ U := by
  classical
  have hK_pos : 0 < C₁₀ / c₁ := div_pos hC₁₀ h.c₁_pos
  by_cases hfin : μ U = ⊤
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne']; exact le_top
  rw [gaugeHausdorffMeasure_apply]
  refine iSup₂_le fun δ hδ ↦ ?_
  obtain ⟨ρ, -, hρ_pos_e, hρ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hρ_pos : 0 < ρ := ENNReal.ofReal_pos.mp hρ_pos_e
  let r_max : ℝ := min (ρ / 10) (min r₀ r₁₀)
  have hrmax_pos : 0 < r_max := lt_min (by positivity) (lt_min h.r₀_pos hr₁₀)
  have hex_rad : ∀ x : X, ∃ r : ℝ, (x ∈ A → 0 < r ∧ r ≤ r_max ∧ Metric.closedBall x r ⊆ U) := by
    intro x; by_cases hxA : x ∈ A
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x (hAU hxA)
      exact ⟨min (ε / 2) r_max, fun _ ↦ ⟨lt_min (half_pos hε) hrmax_pos, min_le_right _ _,
        (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))).trans hball⟩⟩
    · exact ⟨0, fun h_abs ↦ False.elim (hxA h_abs)⟩
  choose r_fn hr_fn using hex_rad
  obtain ⟨u, huA, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall A (fun a ↦ a) r_fn r_max
      (fun x hx ↦ (hr_fn x hx).2.1) 5 (by norm_num)
  have hr_pos : ∀ b ∈ u, 0 < r_fn b := fun b hb ↦ (hr_fn b (huA hb)).1
  have hr_r0 : ∀ b ∈ u, r_fn b ≤ r₀ := fun b hb ↦
    ((hr_fn b (huA hb)).2.1).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_r10 : ∀ b ∈ u, r_fn b ≤ r₁₀ := fun b hb ↦
    ((hr_fn b (huA hb)).2.1).trans ((min_le_right _ _).trans (min_le_right _ _))
  have htsum_le : ∑' b : u, ENNReal.ofReal (c₁ * g (r_fn b)) ≤ μ U := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
    let F' : Finset X := F.map ⟨Subtype.val, Subtype.val_injective⟩
    have hF'u : (F' : Set X) ⊆ u := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨y, -, rfl⟩; exact y.property
    calc ∑ b ∈ F, ENNReal.ofReal (c₁ * g (r_fn b))
        ≤ ∑ b ∈ F, μ (Metric.closedBall (b : X) (r_fn b)) :=
          Finset.sum_le_sum fun b _ ↦ h.le_measure_closedBall (hAK (huA b.property))
              (hr_pos b b.property)
            (hr_r0 b b.property)
      _ = ∑ x ∈ F', μ (Metric.closedBall x (r_fn x)) := by
          rw [Finset.sum_map]; rfl
      _ = μ (⋃ x ∈ F', Metric.closedBall x (r_fn x)) :=
          (measure_biUnion_finset (hu_disj.subset hF'u) fun _ _ ↦ measurableSet_closedBall).symm
      _ ≤ μ U := measure_mono (iUnion₂_subset fun x hx ↦ (hr_fn x (huA (hF'u hx))).2.2)
  have hu_cnt : Countable u := by
    have hsupp_cnt :=
      Summable.countable_support_ennreal (htsum_le.trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
    have hsupp_univ : (Function.support fun b : u ↦ ENNReal.ofReal (c₁ * g (r_fn b))) = univ :=
      eq_univ_iff_forall.mpr fun b ↦
        (ENNReal.ofReal_pos.mpr (mul_pos h.c₁_pos (hg.pos (hr_pos b b.property)))).ne'
    exact countable_univ_iff.mp (hsupp_univ ▸ hsupp_cnt)
  have : Encodable u := Encodable.ofCountable u
  let t : ℕ → Set X := fun n ↦ match Encodable.decode₂ u n with
    | some b => Metric.closedBall (b : X) (5 * r_fn b)
    | none => ∅
  have hst : A ⊆ ⋃ n, t n := fun a ha ↦ by
    obtain ⟨b, hbu, hab⟩ := hu_cov a ha
    refine mem_iUnion.mpr ⟨Encodable.encode (⟨b, hbu⟩ : u), ?_⟩
    simp only [t, Encodable.decode₂_encode]
    exact hab (mem_closedBall_self (hr_fn a ha).1.le)
  have hed_le : ∀ b : u, Metric.ediam (Metric.closedBall (b : X) (5 * r_fn b)) ≤
      ENNReal.ofReal (10 * r_fn b) := fun b ↦ Metric.ediam_le fun y hy z hz ↦ by
    rw [edist_dist]; rw [mem_closedBall] at hy hz
    have htri := dist_triangle y (b : X) z; rw [dist_comm (b : X) z] at htri
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have ht_δ : ∀ n, Metric.ediam (t n) ≤ δ := fun n ↦ by
    dsimp only [t]; split
    · next b _ =>
      have h10 : 10 * r_fn b ≤ ρ := by
        linarith [((hr_fn b (huA b.property)).2.1).trans (min_le_left _ _)]
      exact (hed_le b).trans ((ENNReal.ofReal_le_ofReal h10).trans hρ_lt.le)
    · simp
  refine iInf₂_le_of_le t hst (iInf_le_of_le ht_δ ?_)
  let w : ℕ → ℝ≥0∞ := fun n ↦ ⨆ _ : (t n).Nonempty, gaugeWeight g (Metric.ediam (t n))
  have hsupp : Function.support w ⊆ Set.range (Encodable.encode : u → ℕ) := fun n hn ↦ by
    rw [Function.mem_support] at hn; dsimp only [w, t] at hn
    cases hdec : Encodable.decode₂ u n with
    | none => simp [hdec] at hn
    | some b => exact ⟨b, Encodable.decode₂_eq_some.mp hdec⟩
  rw [← Encodable.encode_injective.tsum_eq hsupp]
  have hterm : ∀ b : u, w (Encodable.encode b) ≤
      ENNReal.ofReal (C₁₀ / c₁) * ENNReal.ofReal (c₁ * g (r_fn b)) := fun b ↦ by
    dsimp only [w]
    rw [show t (Encodable.encode b) = Metric.closedBall (b : X) (5 * r_fn b) by simp [t]]
    refine iSup_le fun _ ↦ ?_
    have h10_pos : 0 < 10 * r_fn b := by linarith [hr_pos b b.property]
    have hgw := (gaugeWeight_mono hg.monotoneOn (hed_le b)).trans_eq
      (gaugeWeight_ofReal_pos g h10_pos)
    have hsc := hscale (r_fn b) (hr_pos b b.property) (hr_r10 b b.property)
    have halg : C₁₀ * g (r_fn b) = (C₁₀ / c₁) * (c₁ * g (r_fn b)) := by
      have hc₁ := h.c₁_pos.ne'; field_simp [hc₁]
    exact hgw.trans ((ENNReal.ofReal_le_ofReal hsc).trans_eq
      (by rw [halg, ENNReal.ofReal_mul hK_pos.le]))
  exact (tsum_le_tsum hterm).trans (ENNReal.tsum_mul_left.trans_le
    (mul_le_mul_of_nonneg_left htsum_le zero_le))

/-- On a separable metric space, every subset $A \subseteq K$ of $\mu$-measure zero has
$\mathcal{H}^g(A) = 0$ whenever $\mu$ is gauge-Ahlfors regular on $K$ for a doubling dimension
function $g$. -/
theorem IsGaugeAhlforsRegularUpTo.gaugeHausdorffMeasure_eq_zero_of_measure_eq_zero
    [SeparableSpace X] (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K)
    (hg : IsDoublingDimensionFunction g) {A : Set X} (hAK : A ⊆ K) (hA : μ A = 0) :
    gaugeHausdorffMeasure g A = 0 := by
  obtain ⟨C₁₀, hC₁₀, r₁₀, hr₁₀, hscale⟩ := hg.scale_le (k := 10) (by norm_num)
  have hK_pos : 0 < C₁₀ / c₁ := div_pos hC₁₀ h.c₁_pos
  have hK_ne0 : ENNReal.ofReal (C₁₀ / c₁) ≠ 0 := (ENNReal.ofReal_pos.mpr hK_pos).ne'
  obtain ⟨s, hs_cnt, hs_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : K ↦ Metric.ball (x : X) r₀)
      (fun _ ↦ Metric.isOpen_ball)
  have hA_sub : A ⊆ ⋃ x ∈ s, A ∩ Metric.ball (x : X) r₀ := fun y hyA ↦ by
    have hy_in : y ∈ ⋃ x : K, Metric.ball (x : X) r₀ :=
      mem_iUnion.mpr ⟨⟨y, hAK hyA⟩, Metric.mem_ball_self h.r₀_pos⟩
    rw [← hs_eq] at hy_in
    rcases mem_iUnion₂.mp hy_in with ⟨x, hxs, hyx⟩
    exact mem_iUnion₂.mpr ⟨x, hxs, hyA, hyx⟩
  have hpiece : ∀ x : K, gaugeHausdorffMeasure g (A ∩ Metric.ball (x : X) r₀) = 0 := fun x ↦ by
    let μx : Measure X := μ.restrict (Metric.ball (x : X) r₀)
    have hfin_ball : μ (Metric.ball (x : X) r₀) < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt
        ((h.measure_closedBall_le x.property h.r₀_pos le_rfl).trans_lt ENNReal.ofReal_lt_top)
    have : IsFiniteMeasure μx := ⟨by rw [Measure.restrict_apply_univ]; exact hfin_ball⟩
    have hμx_zero : μx (A ∩ Metric.ball (x : X) r₀) = 0 := by
      have hle : μx (A ∩ Metric.ball (x : X) r₀) ≤ μ A := by
        rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
        exact measure_mono (inter_subset_left.trans inter_subset_left)
      exact le_antisymm (hle.trans_eq hA) zero_le
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / ENNReal.ofReal (C₁₀ / c₁)
    have hδ_ne0 : δ ≠ 0 := by
      simp [δ, ENNReal.div_eq_zero_iff, hε.ne', ENNReal.ofReal_ne_top]
    obtain ⟨V, hAV, hV_open, hμV⟩ :=
      (A ∩ Metric.ball (x : X) r₀).exists_isOpen_lt_add (measure_ne_top μx _) hδ_ne0
    rw [hμx_zero, zero_add] at hμV
    let U : Set X := V ∩ Metric.ball (x : X) r₀
    have hU_open : IsOpen U := hV_open.inter Metric.isOpen_ball
    have hAU : A ∩ Metric.ball (x : X) r₀ ⊆ U := subset_inter hAV inter_subset_right
    have hμU_le : μ U ≤ δ := by
      have hEq : μ U = μx V := (Measure.restrict_apply hV_open.measurableSet).symm
      exact hEq.trans_le hμV.le
    calc gaugeHausdorffMeasure g (A ∩ Metric.ball (x : X) r₀)
        ≤ ENNReal.ofReal (C₁₀ / c₁) * μ U :=
          gaugeHausdorffMeasure_le_of_isOpen_aux h hg.isDimensionFunction hC₁₀ hr₁₀ hscale
            (inter_subset_left.trans hAK) hU_open hAU
      _ ≤ ENNReal.ofReal (C₁₀ / c₁) * δ := by gcongr
      _ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel hK_ne0 ENNReal.ofReal_ne_top
      _ ≤ 0 + (ε : ℝ≥0∞) := by simp
  refine le_antisymm ((measure_mono hA_sub).trans ?_) zero_le
  exact (measure_biUnion_null_iff hs_cnt).mpr (fun x _ ↦ hpiece x) |>.le

/-- If $\mu$ is gauge-Ahlfors regular on $K$ for a dimension function $g$, and $f$ is a gauge with
$f(r)/g(r) \to \infty$ as $r \to 0^+$, then $\mathcal{H}^f(B(z, \rho) \cap K) = \infty$ for every
$z \in K$ and $\rho > 0$. -/
theorem IsGaugeAhlforsRegularUpTo.gaugeHausdorffMeasure_inter_ball_eq_top
    (h : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K) (hg : IsDimensionFunction g)
    {f : ℝ → ℝ} (hdiv : Filter.Tendsto (fun r : ℝ ↦ f r / g r) (𝓝[>] 0) Filter.atTop)
    {z : X} (hz : z ∈ K) {ρ : ℝ} (hρ : 0 < ρ) :
    gaugeHausdorffMeasure f (Metric.ball z ρ ∩ K) = ⊤ := by
  have hpos_ball : 0 < μ (Metric.ball z ρ ∩ K) := by
    let r₁ : ℝ := min (ρ / 2) r₀
    have hr₁ : 0 < r₁ := lt_min (half_pos hρ) h.r₀_pos
    have hlow : ENNReal.ofReal (c₁ * g r₁) ≤ μ (Metric.closedBall z r₁) :=
      h.le_measure_closedBall hz hr₁ (min_le_right _ _)
    have hsub : K ∩ Metric.closedBall z r₁ ⊆ Metric.ball z ρ ∩ K := fun y ⟨hyK, hyb⟩ ↦
      ⟨Metric.closedBall_subset_ball (by linarith [min_le_left (ρ / 2) r₀]) hyb, hyK⟩
    rw [← h.measure_inter_eq] at hlow
    exact (ENNReal.ofReal_pos.mpr (mul_pos h.c₁_pos (hg.pos hr₁))).trans_le
      (hlow.trans (measure_mono hsub))
  have hge : ∀ M : ℝ, 0 < M →
      ENNReal.ofReal M * μ (Metric.ball z ρ ∩ K) ≤
        gaugeHausdorffMeasure f (Metric.ball z ρ ∩ K) := fun M hM ↦ by
    obtain ⟨δ, hδ, hδ_ge⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hdiv.eventually (Filter.eventually_ge_atTop (c₂ * M)))
    let r₁ : ℝ := min (δ / 2) r₀
    have hr₁ : 0 < r₁ := lt_min (half_pos hδ) h.r₀_pos
    have hmdp : μ (Metric.ball z ρ ∩ K) ≤
        ENNReal.ofReal M⁻¹ * gaugeHausdorffMeasure f (Metric.ball z ρ ∩ K) := by
      refine le_gaugeHausdorffMeasure_of_measure_closedBall_le (inv_pos.mpr hM) hr₁
        (fun x hx ↦ le_antisymm
          ((measure_mono inter_subset_right).trans_eq (h.measure_singleton_eq_zero hg hx.2))
          zero_le)
        fun x hx r hr hrle ↦ ?_
      have hr_lt : r < δ := by linarith [hrle.trans (min_le_left (δ / 2) r₀)]
      have hratio : c₂ * M ≤ f r / g r := hδ_ge ⟨hr, hr_lt⟩
      have hmul : c₂ * g r ≤ M⁻¹ * f r := by
        have h1 : c₂ * M * g r ≤ f r := (le_div_iff₀ (hg.pos hr)).mp hratio
        have hM_ne : M ≠ 0 := hM.ne'
        calc c₂ * g r = M⁻¹ * (c₂ * M * g r) := by field_simp [hM_ne]
          _ ≤ M⁻¹ * f r := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM.le)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le)]
      exact (measure_mono inter_subset_right).trans
        ((h.measure_closedBall_le hx.2 hr (hrle.trans (min_le_right _ _))).trans
          (ENNReal.ofReal_le_ofReal hmul))
    calc ENNReal.ofReal M * μ (Metric.ball z ρ ∩ K)
        ≤ ENNReal.ofReal M * (ENNReal.ofReal M⁻¹ *
            gaugeHausdorffMeasure f (Metric.ball z ρ ∩ K)) := by gcongr
      _ = gaugeHausdorffMeasure f (Metric.ball z ρ ∩ K) := by
          rw [← mul_assoc, ENNReal.ofReal_inv_of_pos hM,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top, one_mul]
  by_contra hne_top
  let b : ℝ := (gaugeHausdorffMeasure f (Metric.ball z ρ ∩ K)).toReal
  by_cases hμ_top : μ (Metric.ball z ρ ∩ K) = ⊤
  · have h1 := hge 1 zero_lt_one
    rw [hμ_top, ENNReal.ofReal_one, one_mul] at h1
    exact hne_top (top_unique h1)
  have hμ_pos : 0 < (μ (Metric.ball z ρ ∩ K)).toReal :=
    ENNReal.toReal_pos hpos_ball.ne' hμ_top
  let M : ℝ := (b + 1) / (μ (Metric.ball z ρ ∩ K)).toReal
  have hM : 0 < M := div_pos (by linarith [ENNReal.toReal_nonneg (a := gaugeHausdorffMeasure f
    (Metric.ball z ρ ∩ K))]) hμ_pos
  have hle := hge M hM
  rw [← ENNReal.ofReal_toReal hμ_top, ← ENNReal.ofReal_toReal hne_top,
    ← ENNReal.ofReal_mul hM.le] at hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  have hmul_eq : M * (μ (Metric.ball z ρ ∩ K)).toReal = b + 1 :=
    div_mul_cancel₀ (b + 1) hμ_pos.ne'
  linarith

end GaugeAhlforsHausdorff

/-! ### Witnesses on `ℝ` -/

section Witnesses

/-- Lebesgue measure restricted to $[0, 1]$ is gauge-Ahlfors regular on $[0, 1]$ for the identity
gauge $r \mapsto r$ with constants $(1, 2)$ up to scale $1$. -/
theorem isGaugeAhlforsRegularUpTo_volume_Icc :
    IsGaugeAhlforsRegularUpTo ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (fun r : ℝ ↦ r) 1 2 1 (Set.Icc (0 : ℝ) 1) := by
  refine ⟨zero_lt_one, zero_lt_two, zero_lt_one, ?_, fun x hx r hr hr1 ↦ ⟨?_, ?_⟩⟩
  · rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  · rw [one_mul, Measure.restrict_apply measurableSet_closedBall]
    by_cases h1 : 0 ≤ x - r
    · have hsub : Set.Icc (x - r) x ⊆ Metric.closedBall x r ∩ Set.Icc 0 1 := fun y ⟨hy1, hy2⟩ ↦
        ⟨Metric.mem_closedBall.mpr (by rw [Real.dist_eq, abs_le]; constructor <;> linarith),
          by linarith, by linarith [hx.2]⟩
      have hvol : volume (Set.Icc (x - r) x) = ENNReal.ofReal r := by rw [Real.volume_Icc]; ring_nf
      exact hvol ▸ measure_mono hsub
    · by_cases h2 : x + r ≤ 1
      · have hsub : Set.Icc x (x + r) ⊆ Metric.closedBall x r ∩ Set.Icc 0 1 := fun y ⟨hy1, hy2⟩ ↦
          ⟨Metric.mem_closedBall.mpr (by rw [Real.dist_eq, abs_le]; constructor <;> linarith),
            by linarith [hx.1], by linarith⟩
        have hvol : volume (Set.Icc x (x + r)) = ENNReal.ofReal r := by
          rw [Real.volume_Icc]; ring_nf
        exact hvol ▸ measure_mono hsub
      · have hsub : Set.Icc (0 : ℝ) 1 ⊆ Metric.closedBall x r ∩ Set.Icc 0 1 := fun y hy ↦
          ⟨Metric.mem_closedBall.mpr (by rw [Real.dist_eq, abs_le]; constructor <;>
            linarith [hy.1, hy.2]), hy⟩
        calc ENNReal.ofReal r ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hr1
          _ = volume (Set.Icc (0 : ℝ) 1) := by rw [Real.volume_Icc]; norm_num
          _ ≤ volume (Metric.closedBall x r ∩ Set.Icc 0 1) := measure_mono hsub
  · rw [Measure.restrict_apply measurableSet_closedBall]
    exact (measure_mono inter_subset_left).trans (by rw [Real.volume_closedBall])

/-- The zero measure is not gauge-Ahlfors regular on any nonempty set for any positive gauge. -/
theorem not_isGaugeAhlforsRegularUpTo_zero {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {g : ℝ → ℝ} (hg : ∀ r : ℝ, 0 < r → 0 < g r) {c₁ c₂ r₀ : ℝ} {K : Set X} (hK : K.Nonempty) :
    ¬ IsGaugeAhlforsRegularUpTo (0 : Measure X) g c₁ c₂ r₀ K := by
  intro h
  obtain ⟨x, hx⟩ := hK
  have hlow := h.le_measure_closedBall hx h.r₀_pos le_rfl
  simp at hlow
  linarith [mul_pos h.c₁_pos (hg r₀ h.r₀_pos)]

end Witnesses

end MeasureTheory
