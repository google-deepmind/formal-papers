module

public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Gauge Functions, Generalized Hausdorff Measures, and Generalized Inverses

Dimension (gauge) functions, doubling gauge functions, Carathéodory--Hausdorff measures
$\mathcal{H}^f$ weighted by an arbitrary gauge $f : \mathbb{R} \to \mathbb{R}$ via
`Measure.mkMetric`, asymptotic comparison and monotone-ratio dichotomy, the mass distribution
principle (in general and closed-ball form), covering nullity for $\limsup$ sets, generalized
inverses `gaugeInv`, and nontrivial witnesses on $\mathbb{R}$.

## Main declarations

- `IsDimensionFunction`, `IsDoublingDimensionFunction`, `isDimensionFunction_rpow`,
  `isDoublingDimensionFunction_rpow`, `IsDoublingDimensionFunction.scale_le`
- `gaugeWeight`, `gaugeHausdorffMeasure`, `gaugeHausdorffMeasure_apply`,
  `gaugeHausdorffMeasure_rpow`, `gaugeHausdorffMeasure_le_smul_of_eventually_le`,
  `gaugeHausdorffMeasure_eq_zero_of_tendsto_div_zero`,
  `gaugeHausdorffMeasure_eq_smul_of_tendsto_div`,
  `gaugeHausdorffMeasure_eq_zero_or_smul_of_monotoneOn_div`,
  `gaugeHausdorffMeasure_eq_zero_of_measure_eq_zero_of_monotoneOn_div`,
  `gaugeHausdorffMeasure_eq_of_diff_eq_zero_of_monotoneOn_div`,
  `gaugeHausdorffMeasure_eq_zero_of_summable_of_monotoneOn_div`,
  `gaugeHausdorffMeasure_eq_of_not_summable_of_monotoneOn_div`,
  `gaugeHausdorffMeasure_eq_zero_of_monotoneOn_div_rpow`
- `le_gaugeHausdorffMeasure_of_measure_le`,
  `le_gaugeHausdorffMeasure_of_measure_closedBall_le`,
  `gaugeHausdorffMeasure_limsup_eq_zero_of_tsum_ne_top`,
  `gaugeHausdorffMeasure_limsup_eq_zero_of_summable`,
  `gaugeHausdorffMeasure_limsup_seq_eq_zero_of_summable`
- `gaugeInv`, `gaugeInv_nonneg`, `gaugeInv_pos`, `gaugeInv_mono`, `gaugeInv_apply_eq`,
  `apply_gaugeInv_eq`, `gaugeInv_rpow`, `tendsto_gaugeInv_zero`
- `isDimensionFunction_exp_neg_inv`, `gaugeHausdorffMeasure_id_Icc`,
  `not_isDimensionFunction_const_one`, `not_isDoublingDimensionFunction_exp_neg_inv`
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Dimension Functions and Doubling Dimension Functions -/

section DimensionFunctions

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is a *dimension (gauge) function* if it is monotone,
continuous, and strictly positive on $(0, \infty)$, with $\lim_{r \to 0^+} f(r) = 0$. The
definition depends only on the values of $f$ on $(0, \infty)$. -/
def IsDimensionFunction (f : ℝ → ℝ) : Prop :=
  MonotoneOn f (Set.Ioi 0) ∧ ContinuousOn f (Set.Ioi 0) ∧
    (∀ r : ℝ, 0 < r → 0 < f r) ∧ Filter.Tendsto f (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `MeasureTheory.IsDimensionFunction`. -/
theorem isDimensionFunction_def (f : ℝ → ℝ) :
    IsDimensionFunction f = (MonotoneOn f (Set.Ioi 0) ∧ ContinuousOn f (Set.Ioi 0) ∧
      (∀ r : ℝ, 0 < r → 0 < f r) ∧ Filter.Tendsto f (𝓝[>] 0) (𝓝 0)) := rfl

@[simp, grind =]
theorem isDimensionFunction_iff {f : ℝ → ℝ} :
    IsDimensionFunction f ↔ MonotoneOn f (Set.Ioi 0) ∧ ContinuousOn f (Set.Ioi 0) ∧
      (∀ r : ℝ, 0 < r → 0 < f r) ∧ Filter.Tendsto f (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- A dimension function is monotone on $(0, \infty)$. -/
theorem IsDimensionFunction.monotoneOn {f : ℝ → ℝ} (hf : IsDimensionFunction f) :
    MonotoneOn f (Set.Ioi 0) := hf.1

/-- A dimension function is continuous on $(0, \infty)$. -/
theorem IsDimensionFunction.continuousOn {f : ℝ → ℝ} (hf : IsDimensionFunction f) :
    ContinuousOn f (Set.Ioi 0) := hf.2.1

/-- A dimension function is strictly positive on $(0, \infty)$. -/
theorem IsDimensionFunction.pos {f : ℝ → ℝ} (hf : IsDimensionFunction f) {r : ℝ} (hr : 0 < r) :
    0 < f r := hf.2.2.1 r hr

/-- A dimension function tends to $0$ from the right at $0$. -/
theorem IsDimensionFunction.tendsto_zero {f : ℝ → ℝ} (hf : IsDimensionFunction f) :
    Filter.Tendsto f (𝓝[>] 0) (𝓝 0) := hf.2.2.2

/-- Every power gauge $r \mapsto r^s$ with $s > 0$ is a dimension function. -/
theorem isDimensionFunction_rpow {s : ℝ} (hs : 0 < s) :
    IsDimensionFunction (fun r : ℝ ↦ r ^ s) := by
  refine ⟨fun a ha _ _ hab ↦ Real.rpow_le_rpow ha.le hab hs.le,
    fun r hr ↦ (Real.continuousAt_rpow_const r s (Or.inl hr.ne')).continuousWithinAt,
    fun r hr ↦ Real.rpow_pos_of_pos hr s, ?_⟩
  simpa [Real.zero_rpow hs.ne'] using
    ((Real.continuous_rpow_const hs.le).tendsto 0).mono_left nhdsWithin_le_nhds

/-- A dimension function $f : \mathbb{R} \to \mathbb{R}$ is *doubling* if there exist $c > 1$ and
$r_0 > 0$ such that $f(2r) \le c\,f(r)$ for all $0 < r \le r_0$. -/
def IsDoublingDimensionFunction (f : ℝ → ℝ) : Prop :=
  IsDimensionFunction f ∧ ∃ c : ℝ, 1 < c ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → f (2 * r) ≤ c * f r

/-- Definitional unfolding of `MeasureTheory.IsDoublingDimensionFunction`. -/
theorem isDoublingDimensionFunction_def (f : ℝ → ℝ) :
    IsDoublingDimensionFunction f = (IsDimensionFunction f ∧ ∃ c : ℝ, 1 < c ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → f (2 * r) ≤ c * f r) := rfl

@[simp, grind =]
theorem isDoublingDimensionFunction_iff {f : ℝ → ℝ} :
    IsDoublingDimensionFunction f ↔ IsDimensionFunction f ∧ ∃ c : ℝ, 1 < c ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ → f (2 * r) ≤ c * f r := Iff.rfl

/-- Every doubling dimension function is a dimension function. -/
theorem IsDoublingDimensionFunction.isDimensionFunction {f : ℝ → ℝ}
    (hf : IsDoublingDimensionFunction f) : IsDimensionFunction f := hf.1

/-- Every power gauge $r \mapsto r^s$ with $s > 0$ is a doubling dimension function. -/
theorem isDoublingDimensionFunction_rpow {s : ℝ} (hs : 0 < s) :
    IsDoublingDimensionFunction (fun r : ℝ ↦ r ^ s) :=
  ⟨isDimensionFunction_rpow hs, 2 ^ s, Real.one_lt_rpow one_lt_two hs, 1, zero_lt_one,
    fun r hr _ ↦ by dsimp only; rw [Real.mul_rpow zero_le_two hr.le]⟩

private lemma doubling_two_pow_mul_le {f : ℝ → ℝ} {c r₀ : ℝ} (hc : 1 < c)
    (hd : ∀ r : ℝ, 0 < r → r ≤ r₀ → f (2 * r) ≤ c * f r) :
    ∀ m : ℕ, ∀ r : ℝ, 0 < r → (2 : ℝ) ^ m * r ≤ r₀ → f ((2 : ℝ) ^ m * r) ≤ c ^ m * f r := by
  intro m; induction m with
  | zero => intro r _ _; simp
  | succ m ih =>
    intro r hr hmr
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hmr_prev : (2 : ℝ) ^ m * r ≤ r₀ :=
      (mul_le_mul_of_nonneg_right (by rw [pow_succ]; linarith) hr.le).trans hmr
    calc
      f ((2 : ℝ) ^ (m + 1) * r) = f (2 * ((2 : ℝ) ^ m * r)) := by ring_nf
      _ ≤ c * f ((2 : ℝ) ^ m * r) := hd _ (mul_pos hpow_pos hr) hmr_prev
      _ ≤ c * (c ^ m * f r) :=
        mul_le_mul_of_nonneg_left (ih r hr hmr_prev) (zero_lt_one.trans hc).le
      _ = c ^ (m + 1) * f r := by ring

/-- A doubling dimension function satisfies a multiplicative scaling bound $f(k r) \le C\,f(r)$
for every $k > 0$ and all sufficiently small $r > 0$. -/
theorem IsDoublingDimensionFunction.scale_le {f : ℝ → ℝ} (hf : IsDoublingDimensionFunction f)
    {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ → f (k * r) ≤ C * f r := by
  obtain ⟨hdim, c, hc, r₀, hr₀, hdoub⟩ := hf
  obtain ⟨m, hm⟩ := exists_nat_gt k
  have hk_le : k ≤ (2 : ℝ) ^ m := hm.le.trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine ⟨c ^ m, pow_pos (zero_lt_one.trans hc) m, r₀ / (2 : ℝ) ^ m, div_pos hr₀ h2m_pos,
    fun r hr hr1 ↦ ?_⟩
  have hmr : (2 : ℝ) ^ m * r ≤ r₀ := by
    have := mul_le_mul_of_nonneg_left hr1 h2m_pos.le
    rwa [mul_div_cancel₀ _ h2m_pos.ne'] at this
  exact (hdim.monotoneOn (mul_pos hk hr) (mul_pos h2m_pos hr)
    (mul_le_mul_of_nonneg_right hk_le hr.le)).trans (doubling_two_pow_mul_le hc hdoub m r hr hmr)

end DimensionFunctions

/-! ### Gauge Weights and Generalized Hausdorff Measures -/

section GaugeHausdorff

/-- Extended nonnegative weight induced by a real gauge $f : \mathbb{R} \to \mathbb{R}$: sends $0$
to $0$, $\infty$ to $\infty$, and finite positive $d \in (0, \infty)$ to
$\mathrm{ofReal}(f(\mathrm{toReal}\,d))$. -/
noncomputable def gaugeWeight (f : ℝ → ℝ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  if d = 0 then 0 else if d = ⊤ then ⊤ else ENNReal.ofReal (f d.toReal)

/-- Definitional unfolding of `MeasureTheory.gaugeWeight`. -/
theorem gaugeWeight_def (f : ℝ → ℝ) (d : ℝ≥0∞) :
    gaugeWeight f d = if d = 0 then 0 else if d = ⊤ then ⊤ else ENNReal.ofReal (f d.toReal) := rfl

@[simp, grind =]
theorem gaugeWeight_zero (f : ℝ → ℝ) : gaugeWeight f 0 = 0 := by simp [gaugeWeight_def]

@[simp, grind =]
theorem gaugeWeight_top (f : ℝ → ℝ) : gaugeWeight f ⊤ = ⊤ := by simp [gaugeWeight_def]

@[simp]
theorem gaugeWeight_ofReal_pos (f : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    gaugeWeight f (ENNReal.ofReal r) = ENNReal.ofReal (f r) := by
  simp [gaugeWeight_def, (ENNReal.ofReal_pos.mpr hr).ne', ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le]

/-- Evaluation of `MeasureTheory.gaugeWeight` at any nonzero finite $d \in (0, \infty)$. -/
theorem gaugeWeight_eq_ofReal (f : ℝ → ℝ) {d : ℝ≥0∞} (hd0 : d ≠ 0) (hdtop : d ≠ ⊤) :
    gaugeWeight f d = ENNReal.ofReal (f d.toReal) := by simp [gaugeWeight_def, hd0, hdtop]

/-- If $f$ is monotone on $(0, \infty)$, then `gaugeWeight f` is monotone on $[0, \infty]$. -/
theorem gaugeWeight_mono {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ioi 0)) :
    Monotone (gaugeWeight f) := by
  intro a b hab
  by_cases ha0 : a = 0; · simp [ha0]
  by_cases hbtop : b = ⊤; · simp [hbtop]
  have hatop : a ≠ ⊤ := (hab.trans_lt (lt_top_iff_ne_top.mpr hbtop)).ne
  have hb0 : b ≠ 0 := fun h ↦ ha0 (le_antisymm (hab.trans_eq h) zero_le)
  rw [gaugeWeight_eq_ofReal f ha0 hatop, gaugeWeight_eq_ofReal f hb0 hbtop]
  exact ENNReal.ofReal_le_ofReal <|
    hf (ENNReal.toReal_pos ha0 hatop) (ENNReal.toReal_pos hb0 hbtop) (ENNReal.toReal_mono hbtop hab)

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The *gauge Hausdorff measure* $\mathcal{H}^f$ on a Borel extended metric space $X$, defined
via Carathéodory's metric measure construction `Measure.mkMetric (gaugeWeight f)`. -/
noncomputable def gaugeHausdorffMeasure (f : ℝ → ℝ) : Measure X :=
  Measure.mkMetric (gaugeWeight f)

/-- Definitional unfolding of `MeasureTheory.gaugeHausdorffMeasure`. -/
theorem gaugeHausdorffMeasure_def (f : ℝ → ℝ) :
    (gaugeHausdorffMeasure f : Measure X) = Measure.mkMetric (gaugeWeight f) := rfl

/-- Explicit Carathéodory covering formula for `MeasureTheory.gaugeHausdorffMeasure`. -/
theorem gaugeHausdorffMeasure_apply (f : ℝ → ℝ) (s : Set X) :
    gaugeHausdorffMeasure f s =
      ⨆ (r : ℝ≥0∞) (_ : 0 < r),
        ⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
          ∑' n, ⨆ _ : (t n).Nonempty, gaugeWeight f (Metric.ediam (t n)) :=
  Measure.mkMetric_apply (gaugeWeight f) s

/-- For $s > 0$, the gauge Hausdorff measure associated to $r \mapsto r^s$ coincides identically
with Mathlib's $s$-dimensional Hausdorff measure $\mu_{\mathrm{H}}^s$. -/
theorem gaugeHausdorffMeasure_rpow {s : ℝ} (hs : 0 < s) :
    (gaugeHausdorffMeasure (fun r : ℝ ↦ r ^ s) : Measure X) = μH[s] := by
  have hwt : gaugeWeight (fun r : ℝ ↦ r ^ s) = fun d : ℝ≥0∞ ↦ d ^ s := by
    funext d
    by_cases hd0 : d = 0; · simp [hd0, ENNReal.zero_rpow_of_pos hs]
    by_cases hdtop : d = ⊤; · simp [hdtop, ENNReal.top_rpow_of_pos hs]
    rw [gaugeWeight_eq_ofReal _ hd0 hdtop,
      ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hd0 hdtop), ENNReal.ofReal_toReal hdtop]
  rw [gaugeHausdorffMeasure_def, hwt]; rfl

/-- Local asymptotic dominance $f(r) \le c\,g(r)$ as $r \to 0^+$ with $c > 0$ implies
$\mathcal{H}^f \le c\,\mathcal{H}^g$. -/
theorem gaugeHausdorffMeasure_le_smul_of_eventually_le {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ r in 𝓝[>] 0, f r ≤ c * g r) :
    (gaugeHausdorffMeasure f : Measure X) ≤ ENNReal.ofReal c • gaugeHausdorffMeasure g := by
  obtain ⟨δ, hδ, hδ_le⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hle
  refine Measure.mkMetric_mono_smul ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hc).ne' ?_
  filter_upwards [Ico_mem_nhdsGE (ENNReal.ofReal_pos.mpr hδ)] with d hd
  by_cases hd0 : d = 0; · simp [hd0]
  have hdtop : d ≠ ⊤ := (hd.2.trans ENNReal.ofReal_lt_top).ne
  have hd_lt : d.toReal < δ :=
    ((ENNReal.toReal_lt_toReal hdtop ENNReal.ofReal_ne_top).mpr hd.2).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  rw [gaugeWeight_eq_ofReal f hd0 hdtop, Pi.smul_apply, smul_eq_mul,
    gaugeWeight_eq_ofReal g hd0 hdtop, ← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_le_ofReal (hδ_le ⟨ENNReal.toReal_pos hd0 hdtop, hd_lt⟩)

/-- If $f(r)/g(r) \to 0$ as $r \to 0^+$ (with $g(r) > 0$ for small $r > 0$), then every set of
finite $\mathcal{H}^g$-measure has $\mathcal{H}^f$-measure zero. -/
theorem gaugeHausdorffMeasure_eq_zero_of_tendsto_div_zero {f g : ℝ → ℝ}
    (hg : ∀ᶠ r in 𝓝[>] 0, 0 < g r)
    (htend : Filter.Tendsto (fun r : ℝ ↦ f r / g r) (𝓝[>] 0) (𝓝 0))
    {s : Set X} (hs : gaugeHausdorffMeasure g s < ⊤) :
    gaugeHausdorffMeasure f s = 0 := by
  by_contra hne
  obtain ⟨c, hc_pos, hc_lt⟩ := ENNReal.exists_nnreal_pos_mul_lt hs.ne hne
  have hle : ∀ᶠ r in 𝓝[>] 0, f r ≤ (c : ℝ) * g r := by
    filter_upwards [htend.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hc_pos)), hg] with r hr hgr
    exact ((div_lt_iff₀ hgr).mp hr).le
  have hbound := Measure.le_iff'.mp
    (gaugeHausdorffMeasure_le_smul_of_eventually_le (X := X) (NNReal.coe_pos.mpr hc_pos) hle) s
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_coe_nnreal] at hbound
  exact hc_lt.not_ge hbound

/-- If $f(r)/g(r) \to L > 0$ as $r \to 0^+$ (with $g(r) > 0$ for small $r > 0$), then
$\mathcal{H}^f = L\,\mathcal{H}^g$. -/
theorem gaugeHausdorffMeasure_eq_smul_of_tendsto_div {f g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hg : ∀ᶠ r in 𝓝[>] 0, 0 < g r)
    (htend : Filter.Tendsto (fun r : ℝ ↦ f r / g r) (𝓝[>] 0) (𝓝 L)) :
    (gaugeHausdorffMeasure f : Measure X) = ENNReal.ofReal L • gaugeHausdorffMeasure g := by
  have hL_ne0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.mpr hL).ne'
  have hupper : ∀ c : ℝ, L < c → ∀ s : Set X,
      gaugeHausdorffMeasure f s ≤ ENNReal.ofReal c * gaugeHausdorffMeasure g s := fun c hc s ↦ by
    have hle : ∀ᶠ r in 𝓝[>] 0, f r ≤ c * g r := by
      filter_upwards [htend.eventually (gt_mem_nhds hc), hg] with r hr hgr
      exact ((div_lt_iff₀ hgr).mp hr).le
    exact Measure.le_iff'.mp
      (gaugeHausdorffMeasure_le_smul_of_eventually_le (X := X) (hL.trans hc) hle) s
  have hlower : ∀ c : ℝ, 0 < c → c < L → ∀ s : Set X,
      ENNReal.ofReal c * gaugeHausdorffMeasure g s ≤ gaugeHausdorffMeasure f s :=
      fun c hc hcL s ↦ by
    have hle : ∀ᶠ r in 𝓝[>] 0, g r ≤ c⁻¹ * f r := by
      filter_upwards [htend.eventually (lt_mem_nhds hcL), hg] with r hr hgr
      have hcg : c * g r ≤ f r := ((lt_div_iff₀ hgr).mp hr).le
      calc g r = c⁻¹ * (c * g r) := by field_simp
        _ ≤ c⁻¹ * f r := mul_le_mul_of_nonneg_left hcg (inv_nonneg.mpr hc.le)
    have hgb := Measure.le_iff'.mp
      (gaugeHausdorffMeasure_le_smul_of_eventually_le (X := X) (inv_pos.mpr hc) hle) s
    rw [smul_apply, smul_eq_mul] at hgb
    have hmul : ENNReal.ofReal c * gaugeHausdorffMeasure g s ≤
        ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * gaugeHausdorffMeasure f s) := by gcongr
    rwa [← mul_assoc, ENNReal.ofReal_inv_of_pos hc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_mul] at hmul
  refine le_antisymm (Measure.le_iff'.mpr fun s ↦ ?_) (Measure.le_iff'.mpr fun s ↦ ?_)
  · by_cases hgs : gaugeHausdorffMeasure g s = ⊤; · simp [hgs, hL_ne0]
    have h1 : Filter.Tendsto (fun n : ℕ ↦ L + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (L + 0)) :=
      tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at h1
    exact ge_of_tendsto (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hgs))
      (Eventually.of_forall fun n ↦ hupper _ (lt_add_of_pos_right L (by positivity)) s)
  · by_cases hgs : gaugeHausdorffMeasure g s = ⊤
    · have htop := hlower (L / 2) (half_pos hL) (half_lt_self hL) s
      rw [hgs, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (half_pos hL)).ne'] at htop
      exact le_top.trans htop
    have h1 : Filter.Tendsto (fun n : ℕ ↦ L * (1 - ((n : ℝ) + 2)⁻¹)) atTop (𝓝 (L * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    rw [sub_zero, mul_one] at h1
    exact le_of_tendsto (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hgs))
      (Eventually.of_forall fun n ↦ by
        have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
        exact hlower _ (mul_pos hL (sub_pos.mpr hinv_lt)) (by nlinarith) s)

private lemma exists_tendsto_div_of_monotoneOn {f g : ℝ → ℝ}
    (hf : IsDimensionFunction f) (hg : IsDimensionFunction g)
    (hmono : MonotoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0)) :
    ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (fun r : ℝ ↦ f r / g r) (𝓝[>] 0) (𝓝 L) := by
  let h : ℝ → ℝ := fun r ↦ f r / g r
  have hne : (h '' Set.Ioi 0).Nonempty := ⟨h 1, 1, zero_lt_one, rfl⟩
  have hbdd : BddBelow (h '' Set.Ioi 0) :=
    ⟨0, by rintro _ ⟨r, hr, rfl⟩; exact div_nonneg (hf.pos hr).le (hg.pos hr).le⟩
  refine ⟨sInf (h '' Set.Ioi 0),
    le_csInf hne fun _ ⟨r, hr, hEq⟩ ↦ hEq ▸ div_nonneg (hf.pos hr).le (hg.pos hr).le,
    tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ha.trans_le (csInf_le hbdd ⟨r, hr, rfl⟩)
  · obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_lt⟩ := (csInf_lt_iff hbdd hne).mp hb
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact (hmono hr.1 hr₀ hr.2.le).trans_lt hr₀_lt

/-- **Monotone-ratio dichotomy**: if $f, g$ are dimension functions and $r \mapsto f(r)/g(r)$ is
monotone on $(0, \infty)$, then $L := \lim_{r \to 0^+} f(r)/g(r) \in [0, \infty)$ exists;
moreover, if $L = 0$ then $\mathcal{H}^f(s) = 0$ whenever $\mathcal{H}^g(s) < \infty$, whereas if
$L > 0$ then $\mathcal{H}^f = L\,\mathcal{H}^g$. -/
theorem gaugeHausdorffMeasure_eq_zero_or_smul_of_monotoneOn_div {f g : ℝ → ℝ}
    (hf : IsDimensionFunction f) (hg : IsDimensionFunction g)
    (hmono : MonotoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0)) :
    ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (fun r : ℝ ↦ f r / g r) (𝓝[>] 0) (𝓝 L) ∧
      (L = 0 → ∀ s : Set X, gaugeHausdorffMeasure g s < ⊤ → gaugeHausdorffMeasure f s = 0) ∧
      (0 < L → (gaugeHausdorffMeasure f : Measure X) =
        ENNReal.ofReal L • gaugeHausdorffMeasure g) := by
  obtain ⟨L, hL_nn, hL_tend⟩ := exists_tendsto_div_of_monotoneOn hf hg hmono
  have hg_pos : ∀ᶠ r in 𝓝[>] 0, 0 < g r := by
    filter_upwards [self_mem_nhdsWithin] with r hr using hg.pos hr
  exact ⟨L, hL_nn, hL_tend,
    fun hL0 s hs ↦ gaugeHausdorffMeasure_eq_zero_of_tendsto_div_zero hg_pos (hL0 ▸ hL_tend) hs,
    fun hLpos ↦ gaugeHausdorffMeasure_eq_smul_of_tendsto_div hLpos hg_pos hL_tend⟩

/-- **Monotone-ratio null-set transfer**: if $f, g$ are dimension functions with
$r \mapsto f(r)/g(r)$ monotone on $(0, \infty)$, then every $\mathcal{H}^g$-null set is also
$\mathcal{H}^f$-null. -/
theorem gaugeHausdorffMeasure_eq_zero_of_measure_eq_zero_of_monotoneOn_div {f g : ℝ → ℝ}
    (hf : IsDimensionFunction f) (hg : IsDimensionFunction g)
    (hmono : MonotoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0))
    {s : Set X} (hs : gaugeHausdorffMeasure g s = 0) :
    gaugeHausdorffMeasure f s = 0 := by
  obtain ⟨L, hL_nn, -, hL0, hLpos⟩ :=
    gaugeHausdorffMeasure_eq_zero_or_smul_of_monotoneOn_div (X := X) hf hg hmono
  rcases hL_nn.eq_or_lt with hL | hL
  · exact hL0 hL.symm s (by simp [hs])
  · rw [hLpos hL, smul_apply, smul_eq_mul, hs, mul_zero]

/-- **Monotone-ratio full-measure transfer**: if $f, g$ are dimension functions with
$r \mapsto f(r)/g(r)$ monotone on $(0, \infty)$, $W \subseteq K$, and
$\mathcal{H}^g(K \setminus W) = 0$, then $\mathcal{H}^f(W) = \mathcal{H}^f(K)$. -/
theorem gaugeHausdorffMeasure_eq_of_diff_eq_zero_of_monotoneOn_div {f g : ℝ → ℝ}
    (hf : IsDimensionFunction f) (hg : IsDimensionFunction g)
    (hmono : MonotoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0))
    {W K : Set X} (hWK : W ⊆ K) (hdiff : gaugeHausdorffMeasure g (K \ W) = 0) :
    gaugeHausdorffMeasure f W = gaugeHausdorffMeasure f K := by
  have hzero : gaugeHausdorffMeasure f (K \ W) = 0 :=
    gaugeHausdorffMeasure_eq_zero_of_measure_eq_zero_of_monotoneOn_div hf hg hmono hdiff
  refine le_antisymm (measure_mono hWK) ?_
  calc gaugeHausdorffMeasure f K
      = gaugeHausdorffMeasure f (W ∪ (K \ W)) := by rw [Set.union_sdiff_cancel hWK]
    _ ≤ gaugeHausdorffMeasure f W + gaugeHausdorffMeasure f (K \ W) := measure_union_le W (K \ W)
    _ = gaugeHausdorffMeasure f W := by rw [hzero, add_zero]

/-- **Monotone-ratio convergent-series null transfer**: if $f, g$ are dimension functions with
$r \mapsto f(r)/g(r)$ monotone on $(0, \infty)$, $\mathcal{H}^g(W) < \infty$, $a_i \ge 0$ and
$r_i > 0$ for all $i$, summability of $\sum_i a_i g(r_i)$ implies $\mathcal{H}^g(W) = 0$, and
$\sum_i a_i f(r_i)$ converges, then $\mathcal{H}^f(W) = 0$. -/
theorem gaugeHausdorffMeasure_eq_zero_of_summable_of_monotoneOn_div {ι : Type*} {f g : ℝ → ℝ}
    (hf : IsDimensionFunction f) (hg : IsDimensionFunction g)
    (hmono : MonotoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0))
    {W : Set X} (hW : gaugeHausdorffMeasure g W < ⊤)
    {a r : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 < r i)
    (hnull : Summable (fun i ↦ a i * g (r i)) → gaugeHausdorffMeasure g W = 0)
    (hsum : Summable (fun i ↦ a i * f (r i))) :
    gaugeHausdorffMeasure f W = 0 := by
  obtain ⟨L, hL_nn, hL_tend, hL0, hLpos⟩ :=
    gaugeHausdorffMeasure_eq_zero_or_smul_of_monotoneOn_div (X := X) hf hg hmono
  rcases hL_nn.eq_or_lt with hL | hL
  · exact hL0 hL.symm W hW
  · have hL_le : ∀ t : ℝ, 0 < t → L ≤ f t / g t := fun t ht ↦
      le_of_tendsto hL_tend <| by
        filter_upwards [Ioo_mem_nhdsGT ht] with u hu
        exact hmono hu.1 ht hu.2.le
    have hsum_g : Summable (fun i ↦ a i * g (r i)) := by
      refine Summable.of_nonneg_of_le
        (fun i ↦ mul_nonneg (ha i) (hg.pos (hr i)).le)
        (fun i ↦ ?_) (hsum.mul_left L⁻¹)
      have hLg : L * g (r i) ≤ f (r i) := (le_div_iff₀ (hg.pos (hr i))).mp (hL_le (r i) (hr i))
      calc a i * g (r i) = L⁻¹ * (a i * (L * g (r i))) := by field_simp
        _ ≤ L⁻¹ * (a i * f (r i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLg (ha i)) (inv_nonneg.mpr hL.le)
    rw [hLpos hL, smul_apply, smul_eq_mul, hnull hsum_g, mul_zero]

/-- **Monotone-ratio divergent-series full-measure transfer**: if $f, g$ are dimension functions
with $r \mapsto f(r)/g(r)$ monotone on $(0, \infty)$, $W \subseteq K$, $a_i \ge 0$ and
$r_i \in (0, R]$ for all $i$, divergence of $\sum_i a_i g(r_i)$ implies
$\mathcal{H}^g(K \setminus W) = 0$, and $\sum_i a_i f(r_i)$ diverges, then
$\mathcal{H}^f(W) = \mathcal{H}^f(K)$. -/
theorem gaugeHausdorffMeasure_eq_of_not_summable_of_monotoneOn_div {ι : Type*} {f g : ℝ → ℝ}
    (hf : IsDimensionFunction f) (hg : IsDimensionFunction g)
    (hmono : MonotoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0))
    {W K : Set X} (hWK : W ⊆ K) {R : ℝ}
    {a r : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, r i ∈ Set.Ioc 0 R)
    (hfull : ¬ Summable (fun i ↦ a i * g (r i)) → gaugeHausdorffMeasure g (K \ W) = 0)
    (hnsum : ¬ Summable (fun i ↦ a i * f (r i))) :
    gaugeHausdorffMeasure f W = gaugeHausdorffMeasure f K := by
  have hne : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    exact hnsum Summable.of_finite
  obtain ⟨i₀⟩ := hne
  have hR : 0 < R := (hr i₀).1.trans_le (hr i₀).2
  have hnsum_g : ¬ Summable (fun i ↦ a i * g (r i)) := fun hsum_g ↦ hnsum <| by
    refine Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (ha i) (hf.pos (hr i).1).le)
      (fun i ↦ ?_) (hsum_g.mul_left (f R / g R))
    have hfr : f (r i) ≤ (f R / g R) * g (r i) :=
      (div_le_iff₀ (hg.pos (hr i).1)).mp (hmono (hr i).1 hR (hr i).2)
    calc a i * f (r i) ≤ a i * ((f R / g R) * g (r i)) :=
          mul_le_mul_of_nonneg_left hfr (ha i)
      _ = (f R / g R) * (a i * g (r i)) := by ring
  exact gaugeHausdorffMeasure_eq_of_diff_eq_zero_of_monotoneOn_div hf hg hmono hWK (hfull hnsum_g)

/-- **Power-gauge monotone-ratio null-set transfer**: if $f$ is a dimension function, $s > 0$,
and $r \mapsto f(r)/r^s$ is monotone on $(0, \infty)$, then every $\mu_{\mathrm{H}}^s$-null set is
also $\mathcal{H}^f$-null. -/
theorem gaugeHausdorffMeasure_eq_zero_of_monotoneOn_div_rpow {f : ℝ → ℝ} {s : ℝ}
    (hf : IsDimensionFunction f) (hs : 0 < s)
    (hmono : MonotoneOn (fun r : ℝ ↦ f r / r ^ s) (Set.Ioi 0))
    {E : Set X} (hE : μH[s] E = 0) :
    gaugeHausdorffMeasure f E = 0 :=
  gaugeHausdorffMeasure_eq_zero_of_measure_eq_zero_of_monotoneOn_div hf
    (isDimensionFunction_rpow hs) hmono (by rwa [gaugeHausdorffMeasure_rpow hs])

end GaugeHausdorff

/-! ### Mass Distribution Principle and Covering Nullity -/

section MassDistributionAndNullity

/-- **Mass distribution principle for gauge Hausdorff measure**: if a measure $\mu$ on a Borel
extended metric space has no atoms on $s$ and satisfies, for some $c > 0$ and $r_0 > 0$,
$\mu(s \cap U) \le c\,w_f(\mathrm{diam}(U))$ (where $w_f$ is `gaugeWeight f`) for all sets $U$
with $0 < \mathrm{diam}(U) \le r_0$, then $\mu(s) \le c\,\mathcal{H}^f(s)$. -/
theorem le_gaugeHausdorffMeasure_of_measure_le {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : ℝ → ℝ} {μ : Measure X} {c r₀ : ℝ} {s : Set X}
    (hc : 0 < c) (hr₀ : 0 < r₀) (hatom : ∀ x ∈ s, μ (s ∩ {x}) = 0)
    (hU : ∀ U : Set X, 0 < Metric.ediam U → Metric.ediam U ≤ ENNReal.ofReal r₀ →
      μ (s ∩ U) ≤ ENNReal.ofReal c * gaugeWeight f (Metric.ediam U)) :
    μ s ≤ ENNReal.ofReal c * gaugeHausdorffMeasure f s := by
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc_ne0) (Or.inl ENNReal.ofReal_ne_top),
    gaugeHausdorffMeasure_apply]
  refine le_trans ?_ (le_iSup₂ (ENNReal.ofReal r₀) (ENNReal.ofReal_pos.mpr hr₀))
  refine le_iInf₂ fun t hst ↦ le_iInf fun ht ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hc_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  have hpiece : ∀ n, μ (s ∩ t n) ≤
      ENNReal.ofReal c * ⨆ _ : (t n).Nonempty, gaugeWeight f (Metric.ediam (t n)) := fun n ↦ by
    rcases (s ∩ t n).eq_empty_or_nonempty with hemp | ⟨x, hxs, hxt⟩; · simp [hemp]
    have htn_ne : (t n).Nonempty := ⟨x, hxt⟩
    simp only [htn_ne, iSup_pos]
    rcases (zero_le : (0 : ℝ≥0∞) ≤ Metric.ediam (t n)).eq_or_lt with hed0 | hed_pos
    · have hsub : s ∩ t n ⊆ s ∩ {x} := fun z ⟨hzs, hzt⟩ ↦ ⟨hzs, mem_singleton_iff.mpr <|
        edist_eq_zero.mp (le_antisymm ((edist_le_ediam_of_mem hzt hxt).trans_eq hed0.symm) zero_le)⟩
      exact ((measure_mono hsub).trans_eq (hatom x hxs)).trans zero_le
    · exact hU (t n) hed_pos (ht n)
  have hcov : s ⊆ ⋃ n, s ∩ t n := fun z hz ↦ by
    rcases mem_iUnion.mp (hst hz) with ⟨n, hzn⟩; exact mem_iUnion.mpr ⟨n, hz, hzn⟩
  calc μ s ≤ μ (⋃ n, s ∩ t n) := measure_mono hcov
    _ ≤ ∑' n, μ (s ∩ t n) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal c * ⨆ _ : (t n).Nonempty, gaugeWeight f (Metric.ediam (t n)) :=
      tsum_le_tsum hpiece
    _ = ENNReal.ofReal c * ∑' n, ⨆ _ : (t n).Nonempty, gaugeWeight f (Metric.ediam (t n)) :=
      ENNReal.tsum_mul_left

/-- **Closed-ball mass distribution principle**: on a Borel metric space, if $c > 0$, $r_0 > 0$,
$\mu(s \cap \{x\}) = 0$ for all $x \in s$, and $\mu(s \cap \overline{B}(x, r)) \le c\,f(r)$ for
all $x \in s$ and $0 < r \le r_0$, then $\mu(s) \le c\,\mathcal{H}^f(s)$. -/
theorem le_gaugeHausdorffMeasure_of_measure_closedBall_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : ℝ → ℝ} {μ : Measure X} {c r₀ : ℝ} {s : Set X}
    (hc : 0 < c) (hr₀ : 0 < r₀) (hatom : ∀ x ∈ s, μ (s ∩ {x}) = 0)
    (hball : ∀ x ∈ s, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      μ (s ∩ Metric.closedBall x r) ≤ ENNReal.ofReal c * ENNReal.ofReal (f r)) :
    μ s ≤ ENNReal.ofReal c * gaugeHausdorffMeasure f s := by
  refine le_gaugeHausdorffMeasure_of_measure_le hc hr₀ hatom fun U hed_pos hed_le ↦ ?_
  rcases (s ∩ U).eq_empty_or_nonempty with hemp | ⟨x, hxs, hxU⟩; · simp [hemp]
  have hed_top : Metric.ediam U ≠ ⊤ := (hed_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hsub : s ∩ U ⊆ s ∩ Metric.closedBall x (Metric.ediam U).toReal := fun z ⟨hzs, hzU⟩ ↦
    ⟨hzs, mem_closedBall.mpr <|
      dist_edist z x ▸ ENNReal.toReal_mono hed_top (edist_le_ediam_of_mem hzU hxU)⟩
  rw [gaugeWeight_eq_ofReal f hed_pos.ne' hed_top]
  exact (measure_mono hsub).trans (hball x hxs _ (ENNReal.toReal_pos hed_pos.ne' hed_top)
    (ENNReal.toReal_le_of_le_ofReal hr₀.le hed_le))

private lemma tendsto_tsum_nat_add_zero {a : ℕ → ℝ≥0∞} (ha : ∑' n, a n ≠ ⊤) :
    Filter.Tendsto (fun N : ℕ ↦ ∑' k : ℕ, a (k + N)) atTop (𝓝 0) := by
  have heq : ∀ N : ℕ, (∑' k : ℕ, a (k + N)) = ∑' b : {n : ℕ // n ∉ Finset.range N}, a b :=
    fun N ↦
      let e : ℕ ≃ {n : ℕ // n ∉ Finset.range N} :=
        { toFun := fun k ↦ ⟨k + N, by simp⟩
          invFun := fun b ↦ b.val - N
          left_inv := fun k ↦ Nat.add_sub_cancel k N
          right_inv := fun b ↦ Subtype.ext (Nat.sub_add_cancel (by simpa using b.property)) }
      e.tsum_eq (fun b ↦ a b.val)
  simp_rw [heq]
  exact (ENNReal.tendsto_tsum_compl_atTop_zero ha).comp
    (tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup id + 1, fun N hN n hn ↦
      Finset.mem_range.mpr ((Finset.le_sup (f := id) hn).trans_lt (Nat.lt_of_succ_le hN))⟩)

/-- **Covering nullity criterion ($\mathbb{R}_{\ge 0}^\infty$ sum)**: for any gauge $f$ that is
monotone and strictly positive on $(0, \infty)$ and any sequence of finite families of sets
$\{U_{n, i}\}_{i \in I_n}$ with $\mathrm{diam}(U_{n, i}) \le r_{n, i}$ and
$\sum_n \sum_{i \in I_n} f(r_{n, i}) < \infty$, the $\limsup$ set has $\mathcal{H}^f$-measure
zero. -/
theorem gaugeHausdorffMeasure_limsup_eq_zero_of_tsum_ne_top {X ι : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ioi 0)) (hf_pos : ∀ t : ℝ, 0 < t → 0 < f t)
    (I : ℕ → Finset ι) (U : ℕ → ι → Set X) (r : ℕ → ι → ℝ)
    (hr_pos : ∀ n, ∀ i ∈ I n, 0 < r n i)
    (hdiam : ∀ n, ∀ i ∈ I n, Metric.ediam (U n i) ≤ ENNReal.ofReal (r n i))
    (hsum : (∑' n : ℕ, ∑ i ∈ I n, ENNReal.ofReal (f (r n i))) ≠ ⊤) :
    gaugeHausdorffMeasure f (Filter.limsup (fun n ↦ ⋃ i ∈ I n, U n i) Filter.atTop) = 0 := by
  let S : Set X := Filter.limsup (fun n ↦ ⋃ i ∈ I n, U n i) Filter.atTop
  let a : ℕ → ℝ≥0∞ := fun n ↦ ∑ i ∈ I n, ENNReal.ofReal (f (r n i))
  let ιN : ℕ → Type _ := fun N ↦ Σ k : ℕ, {i : ι // i ∈ I (k + N)}
  let cov : ∀ N : ℕ, ιN N → Set X := fun N p ↦ U (p.1 + N) p.2.val
  let rad : ℕ → ℝ≥0∞ := fun N ↦ ⨆ p : ιN N, ENNReal.ofReal (r (p.1 + N) p.2.val)
  have htail : Filter.Tendsto (fun N : ℕ ↦ ∑' k : ℕ, a (k + N)) atTop (𝓝 0) :=
    tendsto_tsum_nat_add_zero hsum
  have hrad_tend : Filter.Tendsto rad atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ ↦ ?_
    obtain ⟨ε, -, hε_pos_e, hε_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
    have hε_pos : 0 < ε := ENNReal.ofReal_pos.mp hε_pos_e
    filter_upwards [htail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (hf_pos ε hε_pos)))]
      with N hN
    refine (iSup_le fun p ↦ ?_).trans hε_lt.le
    by_contra hnot
    have hlt_r : ε < r (p.1 + N) p.2.val :=
      lt_of_not_ge fun hle ↦ hnot (ENNReal.ofReal_le_ofReal hle)
    have hfp : ENNReal.ofReal (f ε) ≤ ENNReal.ofReal (f (r (p.1 + N) p.2.val)) :=
      ENNReal.ofReal_le_ofReal (hf_mono hε_pos (hr_pos _ _ p.2.property) hlt_r.le)
    have hle_a : ENNReal.ofReal (f (r (p.1 + N) p.2.val)) ≤ a (p.1 + N) :=
      Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (f (r (p.1 + N) i)))
        (fun _ _ ↦ zero_le) p.2.property
    exact ((hfp.trans hle_a).trans (le_tsum (fun k : ℕ ↦ a (k + N)) p.1)).not_gt hN
  have hcov : ∀ N : ℕ, S ⊆ ⋃ p : ιN N, cov N p := fun N x hx ↦ by
    dsimp only [S] at hx; rw [Filter.limsup_eq_iInf_iSup_of_nat] at hx
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hx
    obtain ⟨n, hn, i, hi, hxi⟩ := hx N
    refine mem_iUnion.mpr ⟨⟨n - N, ⟨i, by rwa [Nat.sub_add_cancel hn]⟩⟩, ?_⟩
    simpa [cov, Nat.sub_add_cancel hn] using hxi
  have hle_mk := Measure.mkMetric_le_liminf_tsum (X := X) S rad hrad_tend cov
    (Eventually.of_forall fun N p ↦ (hdiam _ _ p.2.property).trans
      (le_iSup (fun q : ιN N ↦ ENNReal.ofReal (r (q.1 + N) q.2.val)) p))
    (Eventually.of_forall hcov) (gaugeWeight f)
  have hsum_le : ∀ N : ℕ, ∑' p : ιN N, gaugeWeight f (Metric.ediam (cov N p)) ≤
      ∑' k : ℕ, a (k + N) := fun N ↦ by
    calc ∑' p : ιN N, gaugeWeight f (Metric.ediam (cov N p))
        ≤ ∑' p : ιN N, ENNReal.ofReal (f (r (p.1 + N) p.2.val)) := tsum_le_tsum fun p ↦
          (gaugeWeight_mono hf_mono (hdiam _ _ p.2.property)).trans_eq
            (gaugeWeight_ofReal_pos f (hr_pos _ _ p.2.property))
      _ = ∑' k : ℕ, ∑' i : {i : ι // i ∈ I (k + N)}, ENNReal.ofReal (f (r (k + N) i.val)) :=
          tsum_sigma' _
      _ = ∑' k : ℕ, a (k + N) := by
          congr 1; funext k
          rw [tsum_fintype,
            Finset.sum_coe_sort (I (k + N)) (fun i ↦ ENNReal.ofReal (f (r (k + N) i)))]
  refine le_antisymm ?_ zero_le
  calc gaugeHausdorffMeasure f S
      ≤ Filter.liminf (fun N ↦ ∑' p : ιN N, gaugeWeight f (Metric.ediam (cov N p))) atTop := hle_mk
    _ ≤ Filter.liminf (fun N ↦ ∑' k : ℕ, a (k + N)) atTop :=
        liminf_le_liminf (Eventually.of_forall hsum_le) (by isBoundedDefault) (by isBoundedDefault)
    _ = 0 := htail.liminf_eq

/-- **Covering nullity criterion (`Summable` form)**: if $f$ is monotone and strictly positive on
$(0, \infty)$, $\mathrm{diam}(U_{n, i}) \le r_{n, i}$ with $r_{n, i} > 0$, and
$\sum_n \sum_{i \in I_n} f(r_{n, i}) < \infty$, then $\mathcal{H}^f(\limsup_n \bigcup_{i \in I_n}
U_{n, i}) = 0$. -/
theorem gaugeHausdorffMeasure_limsup_eq_zero_of_summable {X ι : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ioi 0)) (hf_pos : ∀ t : ℝ, 0 < t → 0 < f t)
    (I : ℕ → Finset ι) (U : ℕ → ι → Set X) (r : ℕ → ι → ℝ)
    (hr_pos : ∀ n, ∀ i ∈ I n, 0 < r n i)
    (hdiam : ∀ n, ∀ i ∈ I n, Metric.ediam (U n i) ≤ ENNReal.ofReal (r n i))
    (hsum : Summable (fun n : ℕ ↦ ∑ i ∈ I n, f (r n i))) :
    gaugeHausdorffMeasure f (Filter.limsup (fun n ↦ ⋃ i ∈ I n, U n i) Filter.atTop) = 0 := by
  refine gaugeHausdorffMeasure_limsup_eq_zero_of_tsum_ne_top hf_mono hf_pos I U r hr_pos hdiam ?_
  have hnonneg : ∀ n, 0 ≤ ∑ i ∈ I n, f (r n i) := fun n ↦
    Finset.sum_nonneg fun i hi ↦ (hf_pos _ (hr_pos n i hi)).le
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ (hf_pos _ (hr_pos _ i hi)).le)]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]; exact ENNReal.ofReal_ne_top

/-- **Single-sequence covering nullity criterion**: if $f$ is monotone and strictly positive on
$(0, \infty)$, $\mathrm{diam}(U_n) \le r_n$ with $r_n > 0$, and $\sum_n f(r_n) < \infty$, then
$\mathcal{H}^f(\limsup_n U_n) = 0$. -/
theorem gaugeHausdorffMeasure_limsup_seq_eq_zero_of_summable {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ioi 0)) (hf_pos : ∀ t : ℝ, 0 < t → 0 < f t)
    (U : ℕ → Set X) (r : ℕ → ℝ) (hr_pos : ∀ n, 0 < r n)
    (hdiam : ∀ n, Metric.ediam (U n) ≤ ENNReal.ofReal (r n))
    (hsum : Summable (fun n : ℕ ↦ f (r n))) :
    gaugeHausdorffMeasure f (Filter.limsup U Filter.atTop) = 0 := by
  simpa [Set.iUnion_const] using gaugeHausdorffMeasure_limsup_eq_zero_of_summable hf_mono hf_pos
    (fun _ ↦ ({()} : Finset Unit)) (fun n _ ↦ U n) (fun n _ ↦ r n)
    (fun n _ _ ↦ hr_pos n) (fun n _ _ ↦ hdiam n) (by simpa using hsum)

end MassDistributionAndNullity

/-! ### Generalized Inverse of a Gauge Function -/

section GaugeInverse

/-- The *generalized inverse* of a gauge $g : \mathbb{R} \to \mathbb{R}$ at $y \in \mathbb{R}$,
defined by $g^{-1}(y) := \sup \{t > 0 : g(t) \le y\}$. -/
noncomputable def gaugeInv (g : ℝ → ℝ) (y : ℝ) : ℝ := sSup {t : ℝ | 0 < t ∧ g t ≤ y}

/-- Definitional unfolding of `MeasureTheory.gaugeInv`. -/
theorem gaugeInv_def (g : ℝ → ℝ) (y : ℝ) : gaugeInv g y = sSup {t : ℝ | 0 < t ∧ g t ≤ y} := rfl

/-- The generalized inverse `gaugeInv g y` is always nonnegative. -/
theorem gaugeInv_nonneg (g : ℝ → ℝ) (y : ℝ) : 0 ≤ gaugeInv g y :=
  Real.sSup_nonneg fun _ ht ↦ ht.1.le

private lemma gaugeInv_bddAbove_of_lt {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioi 0))
    {r₁ y : ℝ} (hr₁ : 0 < r₁) (hy : y < g r₁) :
    r₁ ∈ upperBounds {t : ℝ | 0 < t ∧ g t ≤ y} := fun _ ht ↦ by
  by_contra hlt; exact (hy.trans_le (hg hr₁ ht.1 (not_le.mp hlt).le)).not_ge ht.2

/-- Upper bound `gaugeInv g y ≤ r₁` whenever $g$ is monotone on $(0, \infty)$ and $y < g(r_1)$. -/
theorem gaugeInv_le_of_lt {g : ℝ → ℝ} (hg : MonotoneOn g (Set.Ioi 0))
    {r₁ y : ℝ} (hr₁ : 0 < r₁) (hy : y < g r₁) : gaugeInv g y ≤ r₁ := by
  rcases Set.eq_empty_or_nonempty {t : ℝ | 0 < t ∧ g t ≤ y} with hemp | hne
  · rw [gaugeInv_def, hemp, Real.sSup_empty]; exact hr₁.le
  · exact csSup_le hne (gaugeInv_bddAbove_of_lt hg hr₁ hy)

/-- Strict positivity `0 < gaugeInv g y` when $g$ is monotone on $(0, \infty)$ with
$\lim_{t \to 0^+} g(t) = 0$ and $0 < y < g(r_1)$ for some $r_1 > 0$. -/
theorem gaugeInv_pos {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hg_tend : Filter.Tendsto g (𝓝[>] 0) (𝓝 0))
    {r₁ y : ℝ} (hr₁ : 0 < r₁) (hy0 : 0 < y) (hyr₁ : y < g r₁) : 0 < gaugeInv g y := by
  obtain ⟨t₀, ht₀_pos, hgt₀⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0)
    (hg_tend.eventually (gt_mem_nhds hy0))).exists
  exact ht₀_pos.trans_le
    (le_csSup ⟨r₁, gaugeInv_bddAbove_of_lt hg_mono hr₁ hyr₁⟩ ⟨ht₀_pos, hgt₀.le⟩)

/-- Monotonicity of `gaugeInv g` below $g(r_1)$ for any $g$ monotone on $(0, \infty)$. -/
theorem gaugeInv_mono {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ioi 0))
    {r₁ y₁ y₂ : ℝ} (hr₁ : 0 < r₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ < g r₁) :
    gaugeInv g y₁ ≤ gaugeInv g y₂ := by
  rcases Set.eq_empty_or_nonempty {t : ℝ | 0 < t ∧ g t ≤ y₁} with hemp | hne
  · rw [gaugeInv_def, hemp, Real.sSup_empty]; exact gaugeInv_nonneg g y₂
  · exact csSup_le_csSup ⟨r₁, gaugeInv_bddAbove_of_lt hg_mono hr₁ hy₂⟩ hne
      fun _ ht ↦ ⟨ht.1, ht.2.trans hy⟩

/-- Left-inverse identity `gaugeInv g (g t) = t` for $t > 0$ whenever $g$ is strictly monotone on
$(0, \infty)$. -/
theorem gaugeInv_apply_eq {g : ℝ → ℝ} (hg_strict : StrictMonoOn g (Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) : gaugeInv g (g t) = t := by
  refine IsGreatest.csSup_eq ⟨⟨ht, le_rfl⟩, fun _ hu ↦ ?_⟩
  by_contra hlt; exact (hg_strict ht hu.1 (not_le.mp hlt)).not_ge hu.2

/-- Right-inverse identity `g (gaugeInv g y) = y` whenever $g$ is continuous and strictly monotone
on $(0, \infty)$ with $\lim_{t \to 0^+} g(t) = 0$ and $0 < y < g(r_1)$ for some $r_1 > 0$. -/
theorem apply_gaugeInv_eq {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_strict : StrictMonoOn g (Set.Ioi 0)) (hg_tend : Filter.Tendsto g (𝓝[>] 0) (𝓝 0))
    {r₁ y : ℝ} (hr₁ : 0 < r₁) (hy0 : 0 < y) (hyr₁ : y < g r₁) : g (gaugeInv g y) = y := by
  obtain ⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, hgt₀⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hr₁) (hg_tend.eventually (gt_mem_nhds hy0))).exists
  obtain ⟨t₁, ht₁_mem, hgt₁⟩ := intermediate_value_Icc ht₀_lt.le
    (hg_cont.mono fun _ hx ↦ ht₀_pos.trans_le hx.1) ⟨hgt₀.le, hyr₁.le⟩
  rw [← hgt₁, gaugeInv_apply_eq hg_strict (ht₀_pos.trans_le ht₁_mem.1)]

/-- Explicit closed form of `gaugeInv` for power gauges $r \mapsto r^\gamma$ ($\gamma > 0$). -/
theorem gaugeInv_rpow {γ y : ℝ} (hγ : 0 < γ) (hy : 0 < y) :
    gaugeInv (fun r : ℝ ↦ r ^ γ) y = y ^ (1 / γ) := by
  have hstrict : StrictMonoOn (fun r : ℝ ↦ r ^ γ) (Set.Ioi 0) :=
    fun _ ha _ _ hab ↦ Real.rpow_lt_rpow ha.le hab hγ
  have hpow : (y ^ (1 / γ)) ^ γ = y := by
    rw [← Real.rpow_mul hy.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
  conv_lhs => rw [← hpow]
  exact gaugeInv_apply_eq hstrict (Real.rpow_pos_of_pos hy (1 / γ))

/-- Right-limit continuity at $0^+$: if $g$ is monotone and strictly positive on $(0, \infty)$ with
$\lim_{t \to 0^+} g(t) = 0$, then `gaugeInv g y` tends to $0^+$ as $y \to 0^+$. -/
theorem tendsto_gaugeInv_zero {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hg_pos : ∀ r : ℝ, 0 < r → 0 < g r) (hg_tend : Filter.Tendsto g (𝓝[>] 0) (𝓝 0)) :
    Filter.Tendsto (gaugeInv g) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (hg_pos (ε / 2) (half_pos hε))] with y hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gaugeInv_nonneg g y)]
    exact (gaugeInv_le_of_lt hg_mono (half_pos hε) hy.2).trans_lt (half_lt_self hε)
  · filter_upwards [Ioo_mem_nhdsGT (hg_pos 1 zero_lt_one)] with y hy
    exact gaugeInv_pos hg_mono hg_tend zero_lt_one hy.1 hy.2

end GaugeInverse

/-! ### Nontrivial Witnesses on `ℝ` -/

section Witnesses

/-- The rapidly decaying gauge $r \mapsto \exp(-1/r)$ is a dimension function. -/
theorem isDimensionFunction_exp_neg_inv :
    IsDimensionFunction (fun r : ℝ ↦ Real.exp (-(1 / r))) := by
  refine ⟨fun a ha _ _ hab ↦ Real.exp_le_exp.mpr (neg_le_neg (one_div_le_one_div_of_le ha hab)),
    Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.div continuousOn_id fun _ (hx : 0 < _) ↦ hx.ne').neg),
    fun _ _ ↦ Real.exp_pos _, ?_⟩
  have hinv : Filter.Tendsto (fun r : ℝ ↦ -(1 / r)) (𝓝[>] 0) atBot := by
    simp_rw [one_div]; exact tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero
  exact Real.tendsto_exp_atBot.comp hinv

/-- On $\mathbb{R}$, the identity gauge Hausdorff measure assigns mass $1$ to $[0, 1]$. -/
theorem gaugeHausdorffMeasure_id_Icc :
    gaugeHausdorffMeasure (id : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
  have hid : (gaugeHausdorffMeasure (id : ℝ → ℝ) : Measure ℝ) = μH[1] := by
    have hfun : (id : ℝ → ℝ) = fun r : ℝ ↦ r ^ (1 : ℝ) := by funext r; simp
    rw [hfun, gaugeHausdorffMeasure_rpow zero_lt_one]
  rw [hid, hausdorffMeasure_real, Real.volume_Icc]; norm_num

/-- The constant gauge $r \mapsto 1$ is not a dimension function. -/
theorem not_isDimensionFunction_const_one :
    ¬ IsDimensionFunction (fun _ : ℝ ↦ (1 : ℝ)) := fun h ↦ by
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h.tendsto_zero tendsto_const_nhds
  norm_num at h01

/-- The dimension function $r \mapsto \exp(-1/r)$ is not a doubling dimension function. -/
theorem not_isDoublingDimensionFunction_exp_neg_inv :
    ¬ IsDoublingDimensionFunction (fun r : ℝ ↦ Real.exp (-(1 / r))) := by
  rintro ⟨_, c, hc, r₀, hr₀, hdoub⟩
  have hc_pos : 0 < c := zero_lt_one.trans hc
  let r : ℝ := min r₀ (1 / (2 * c))
  have hr_pos : 0 < r := lt_min hr₀ (by positivity)
  have hc_le : c ≤ 1 / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left (min_le_right r₀ (1 / (2 * c)))
      (by positivity : (0 : ℝ) ≤ 2 * c)
    rw [mul_one_div_cancel (by positivity)] at hmul; linarith
  have hmul := mul_le_mul_of_nonneg_right (hdoub r hr_pos (min_le_left _ _))
    (Real.exp_pos (1 / r)).le
  have hlhs : Real.exp (-(1 / (2 * r))) * Real.exp (1 / r) = Real.exp (1 / (2 * r)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hrhs : c * Real.exp (-(1 / r)) * Real.exp (1 / r) = c := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith [Real.add_one_le_exp (1 / (2 * r))]

end Witnesses
end MeasureTheory
