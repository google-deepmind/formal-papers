module

public import PaperLib.Analysis.TimeScales.Integral
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Right-Dense Continuous Functions and Bochner Integrability on Time Scales

Foundational development of right-dense continuous (`rd`-continuous) functions on an arbitrary time
scale `𝕋 : TimeScale`, interval and nonnegative sub-time-scales, bounded `rd`-continuous function
spaces, and Bochner $\Delta$- and $\nabla$-integrability for arbitrary Banach-valued (and normed
abelian group-valued) `rd`-continuous functions:

1. **Sub-time-scales & local jump limits**: `TimeScale.restrictIcc` (`[a, b]_𝕋`), `TimeScale.nonneg`
   (`\mathbb{T}_0^+`), interval jump inequalities `sigma_le_of_mem_Ico` / `le_rho_of_mem_Ioc`, and
   right- and left-dense graininess decay `mu_tendsto_zero_of_isRightDense` and
   `mu_tendsto_zero_of_isLeftDense`.
2. **Right-dense continuity (`IsRdContinuous`)**: definition via continuity at right-dense points
   and existence of left limits at left-dense points, closure under continuous post-composition,
   sums, scalar multiples, graininess `isRdContinuous_mu`, and Lipschitz nonlinear substitutions.
3. **Compactness & Bochner integrability**: boundedness of `rd`-continuous functions on compact
   time-scale intervals `𝕋.Icc a b`, uniform finite-partition simple-function approximation giving
   `StronglyMeasurable` without separability hypotheses on `Y`, and Bochner `IntegrableOn` with
   respect to both `𝕋.deltaMeasure` and `𝕋.nablaMeasure`.
4. **Bounded `rd`-continuous functions (`BoundedRdContinuous`)**: normed vector space and Banach
   space completeness under the supremum norm.

## Main declarations

`TimeScale.restrictIcc`, `TimeScale.nonneg`, `TimeScale.mu_tendsto_zero_of_isRightDense`,
`TimeScale.mu_tendsto_zero_of_isLeftDense`, `TimeScale.IsRdContinuous`,
`TimeScale.isRdContinuous_mu`, `TimeScale.IsRdContinuous.exists_bound_on_Icc`,
`TimeScale.IsRdContinuous.stronglyMeasurable_indicator_Icc`,
`TimeScale.IsRdContinuous.integrableOn_deltaMeasure_Ico`,
`TimeScale.IsRdContinuous.integrableOn_nablaMeasure_Ioc`,
`TimeScale.BoundedRdContinuous`.

## References

* Abdul Awal Hadi Ahmed, Bipan Hazarika, *On Abstract Nonlinear Integro-Dynamic Equations in
  Time Scale*, arXiv:2404.11616 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace TimeScale

/-! ### 1. Sub-Time-Scales and Local Jump Properties -/

section SubTimeScales

/-- Restrict a time scale `𝕋` to a closed interval `[a, b]` containing at least one point of `𝕋`.
-/
@[expose] def restrictIcc (𝕋 : TimeScale) (a b : ℝ) (hne : (𝕋.Icc a b).Nonempty) : TimeScale where
  carrier := 𝕋.Icc a b
  nonempty' := hne
  isClosed' := 𝕋.isClosed_Icc a b

/-- Definitional expansion of `TimeScale.restrictIcc`. -/
theorem restrictIcc_def (𝕋 : TimeScale) (a b : ℝ) (hne : (𝕋.Icc a b).Nonempty) :
    (𝕋.restrictIcc a b hne : Set ℝ) = 𝕋.Icc a b := rfl

@[simp]
theorem mem_restrictIcc {𝕋 : TimeScale} {a b : ℝ} {hne : (𝕋.Icc a b).Nonempty} {t : ℝ} :
    t ∈ 𝕋.restrictIcc a b hne ↔ a ≤ t ∧ t ≤ b ∧ t ∈ 𝕋 :=
  mem_Icc

/-- Restrict a time scale `𝕋` to `[0, ∞)` when `𝕋 ∩ Set.Ici 0` is nonempty. -/
@[expose] def nonneg (𝕋 : TimeScale) (hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty) : TimeScale where
  carrier := (𝕋 : Set ℝ) ∩ Set.Ici 0
  nonempty' := hne
  isClosed' := 𝕋.isClosed.inter isClosed_Ici

/-- Definitional expansion of `TimeScale.nonneg`. -/
theorem nonneg_def (𝕋 : TimeScale) (hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty) :
    (𝕋.nonneg hne : Set ℝ) = (𝕋 : Set ℝ) ∩ Set.Ici 0 := rfl

@[simp]
theorem mem_nonneg {𝕋 : TimeScale} {hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty} {t : ℝ} :
    t ∈ 𝕋.nonneg hne ↔ t ∈ 𝕋 ∧ 0 ≤ t := by
  rw [← SetLike.mem_coe, nonneg_def]
  rfl

/-- For any `t ∈ 𝕋.Ico a b` with `b ∈ 𝕋`, the forward jump satisfies `𝕋.sigma t ≤ b`. -/
theorem sigma_le_of_mem_Ico {𝕋 : TimeScale} {a b t : ℝ} (hb : b ∈ 𝕋) (ht : t ∈ 𝕋.Ico a b) :
    𝕋.sigma t ≤ b :=
  sigma_le_of_mem_of_lt hb (mem_Ico.mp ht).2.1

/-- For any `t ∈ 𝕋.Ico a b` with `b ∈ 𝕋`, `𝕋.sigma t ∈ 𝕋.Icc a b`. -/
theorem sigma_mem_Icc_of_mem_Ico {𝕋 : TimeScale} {a b t : ℝ} (hb : b ∈ 𝕋) (ht : t ∈ 𝕋.Ico a b) :
    𝕋.sigma t ∈ 𝕋.Icc a b := by
  have ht' := mem_Ico.mp ht
  exact mem_Icc.mpr ⟨ht'.1.trans (𝕋.le_sigma t), sigma_le_of_mem_of_lt hb ht'.2.1,
    sigma_mem ht'.2.2⟩

/-- For any `t ∈ 𝕋.Ioc a b` with `a ∈ 𝕋`, the backward jump satisfies `a ≤ 𝕋.rho t`. -/
theorem le_rho_of_mem_Ioc {𝕋 : TimeScale} {a b t : ℝ} (ha : a ∈ 𝕋) (ht : t ∈ 𝕋.Ioc a b) :
    a ≤ 𝕋.rho t :=
  le_rho_of_mem_of_lt ha (mem_Ioc.mp ht).1

/-- Any point right-dense in `𝕋.restrictIcc a b hne` is right-dense in `𝕋` and satisfies `t < b`.
-/
theorem isRightDense_of_restrictIcc {𝕋 : TimeScale} {a b : ℝ} {hne : (𝕋.Icc a b).Nonempty}
    {t : ℝ} (ht : (𝕋.restrictIcc a b hne).IsRightDense t) :
    𝕋.IsRightDense t ∧ a ≤ t ∧ t < b := by
  have htrd := ht
  obtain ⟨ht_mem, ⟨s, hs, hts⟩, hsig⟩ := ht
  rw [mem_restrictIcc] at ht_mem hs
  have htb : t < b := hts.trans_le hs.2.1
  refine ⟨⟨ht_mem.2.2, ⟨s, hs.2.2, hts⟩, le_antisymm ?_ (𝕋.le_sigma t)⟩, ht_mem.1, htb⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨u, hu, htu, huε⟩ := (isRightDense_iff_forall_exists.mp htrd).2
    (min ε (b - t)) (lt_min hε (sub_pos.mpr htb))
  rw [mem_restrictIcc] at hu
  exact (sigma_le_of_mem_of_lt hu.2.2 htu).trans_lt
    (huε.trans_le (by linarith [min_le_left ε (b - t)]))

/-- Any point left-dense in `𝕋.restrictIcc a b hne` is left-dense in `𝕋` and satisfies `a < t`. -/
theorem isLeftDense_of_restrictIcc {𝕋 : TimeScale} {a b : ℝ} {hne : (𝕋.Icc a b).Nonempty}
    {t : ℝ} (ht : (𝕋.restrictIcc a b hne).IsLeftDense t) :
    𝕋.IsLeftDense t ∧ a < t ∧ t ≤ b := by
  have htld := ht
  obtain ⟨ht_mem, ⟨s, hs, hst⟩, hrho⟩ := ht
  rw [mem_restrictIcc] at ht_mem hs
  have hat : a < t := hs.1.trans_lt hst
  refine ⟨⟨ht_mem.2.2, ⟨s, hs.2.2, hst⟩, le_antisymm (𝕋.rho_le t) ?_⟩, hat, ht_mem.2.1⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨u, hu, hεu, hut⟩ := (isLeftDense_iff_forall_exists.mp htld).2
    (min ε (t - a)) (lt_min hε (sub_pos.mpr hat))
  rw [mem_restrictIcc] at hu
  linarith [le_rho_of_mem_of_lt hu.2.2 hut, min_le_left ε (t - a)]

/-- At any right-dense point `t` of `𝕋`, the graininess `𝕋.mu s` tends to `0` as `s → t` within `𝕋`.
-/
theorem mu_tendsto_zero_of_isRightDense {𝕋 : TimeScale} {t : ℝ} (ht : 𝕋.IsRightDense t) :
    Tendsto 𝕋.mu (nhdsWithin t (𝕋 : Set ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨u, hu, htu, hut⟩ := (isRightDense_iff_forall_exists.mp ht).2 (ε / 2) (half_pos hε)
  refine ⟨min (ε / 2) (u - t), lt_min (half_pos hε) (sub_pos.mpr htu), fun s hs hst ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (𝕋.mu_nonneg s)]
  rw [Real.dist_eq] at hst
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have hsig : 𝕋.sigma s ≤ t := sigma_le_of_mem_of_lt ht.1 hlt
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hst
    have hlt_eps : t - s < ε / 2 := hst.trans_le (min_le_left _ _)
    rw [mu_def]
    linarith
  · rw [ht.mu_eq_zero]
    exact hε
  · have hsu : s < u := by
      rw [abs_of_pos (sub_pos.mpr hgt)] at hst
      linarith [hst.trans_le (min_le_right (ε / 2) (u - t))]
    have hsig : 𝕋.sigma s ≤ u := sigma_le_of_mem_of_lt hu hsu
    rw [mu_def]
    linarith

/-- At any left-dense point `t` of `𝕋`, the graininess `𝕋.mu s` tends to `0` from the left within
`𝕋`. -/
theorem mu_tendsto_zero_of_isLeftDense {𝕋 : TimeScale} {t : ℝ} (ht : 𝕋.IsLeftDense t) :
    Tendsto 𝕋.mu (nhdsWithin t ((𝕋 : Set ℝ) ∩ Set.Iio t)) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε, hε, fun s hs hst ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (𝕋.mu_nonneg s), mu_def]
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub] at hst
  linarith [sigma_le_of_mem_of_lt ht.1 hs.2]

/-- On `𝕋.Ico a c ∪ 𝕋.Ico c b` with `a ≤ c ≤ b`, the sets are disjoint and cover `𝕋.Ico a b`. -/
theorem Ico_union_Ico_eq {𝕋 : TimeScale} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    𝕋.Ico a c ∪ 𝕋.Ico c b = 𝕋.Ico a b := by
  ext t
  simp only [mem_union, mem_Ico]
  constructor
  · rintro (⟨hat, htc, ht⟩ | ⟨hct, htb, ht⟩)
    · exact ⟨hat, htc.trans_le hcb, ht⟩
    · exact ⟨hac.trans hct, htb, ht⟩
  · rintro ⟨hat, htb, ht⟩
    rcases lt_or_ge t c with htc | hct
    · exact Or.inl ⟨hat, htc, ht⟩
    · exact Or.inr ⟨hct, htb, ht⟩

/-- `𝕋.Ico a c` and `𝕋.Ico c b` are disjoint. -/
theorem Ico_disjoint_Ico (𝕋 : TimeScale) (a c b : ℝ) : Disjoint (𝕋.Ico a c) (𝕋.Ico c b) := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  exact not_le_of_gt (mem_Ico.mp ht1).2.1 (mem_Ico.mp ht2).1

end SubTimeScales

/-! ### 2. Right-Dense Continuity (`IsRdContinuous`) -/

section RdContinuous

/-- A function `f : ℝ → Y` is *`rd`-continuous* on `𝕋` if it is continuous within `𝕋` at every
right-dense point of `𝕋` and admits a left-sided limit along `𝕋` at every left-dense point of `𝕋`.
-/
@[expose] def IsRdContinuous (𝕋 : TimeScale) {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) :
    Prop :=
  (∀ t, 𝕋.IsRightDense t → ContinuousWithinAt f (𝕋 : Set ℝ) t) ∧
    (∀ t, 𝕋.IsLeftDense t → ∃ l : Y, Tendsto f (nhdsWithin t ((𝕋 : Set ℝ) ∩ Set.Iio t)) (𝓝 l))

/-- Definitional expansion of `TimeScale.IsRdContinuous`. -/
theorem isRdContinuous_def (𝕋 : TimeScale) {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) :
    𝕋.IsRdContinuous f =
      ((∀ t, 𝕋.IsRightDense t → ContinuousWithinAt f (𝕋 : Set ℝ) t) ∧
        (∀ t, 𝕋.IsLeftDense t →
          ∃ l : Y, Tendsto f (nhdsWithin t ((𝕋 : Set ℝ) ∩ Set.Iio t)) (𝓝 l))) :=
  rfl

/-- Characterization of `TimeScale.IsRdContinuous`. -/
@[simp, grind =]
theorem isRdContinuous_iff {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y} :
    𝕋.IsRdContinuous f ↔
      (∀ t, 𝕋.IsRightDense t → ContinuousWithinAt f (𝕋 : Set ℝ) t) ∧
        (∀ t, 𝕋.IsLeftDense t →
          ∃ l : Y, Tendsto f (nhdsWithin t ((𝕋 : Set ℝ) ∩ Set.Iio t)) (𝓝 l)) :=
  Iff.rfl

theorem IsRdContinuous.continuousWithinAt_of_isRightDense {𝕋 : TimeScale} {Y : Type*}
    [TopologicalSpace Y] {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) {t : ℝ}
    (ht : 𝕋.IsRightDense t) : ContinuousWithinAt f (𝕋 : Set ℝ) t :=
  hf.1 t ht

theorem IsRdContinuous.exists_tendsto_left_of_isLeftDense {𝕋 : TimeScale} {Y : Type*}
    [TopologicalSpace Y] {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) {t : ℝ}
    (ht : 𝕋.IsLeftDense t) :
    ∃ l : Y, Tendsto f (nhdsWithin t ((𝕋 : Set ℝ) ∩ Set.Iio t)) (𝓝 l) :=
  hf.2 t ht

/-- Every function continuous on `𝕋` is `rd`-continuous on `𝕋`. -/
theorem continuousOn_isRdContinuous {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y]
    {f : ℝ → Y} (hf : ContinuousOn f (𝕋 : Set ℝ)) : 𝕋.IsRdContinuous f := by
  refine ⟨fun t ht ↦ hf t ht.1, fun t ht ↦ ⟨f t, ?_⟩⟩
  exact (hf t ht.1).mono_left (nhdsWithin_mono t Set.inter_subset_left)

/-- The forward graininess function `𝕋.mu` is `rd`-continuous on any time scale `𝕋`. -/
theorem isRdContinuous_mu (𝕋 : TimeScale) : 𝕋.IsRdContinuous 𝕋.mu := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ⟨0, mu_tendsto_zero_of_isLeftDense ht⟩⟩
  rw [ContinuousWithinAt, ht.mu_eq_zero]
  exact mu_tendsto_zero_of_isRightDense ht

/-- Constant functions are `rd`-continuous on any time scale. -/
theorem isRdContinuous_const (𝕋 : TimeScale) {Y : Type*} [TopologicalSpace Y] (c : Y) :
    𝕋.IsRdContinuous (fun _ ↦ c) :=
  continuousOn_isRdContinuous continuousOn_const

/-- Continuous post-composition preserves `rd`-continuity. -/
theorem IsRdContinuous.comp_continuous {𝕋 : TimeScale} {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) {g : Y → Z} (hg : Continuous g) :
    𝕋.IsRdContinuous (fun s ↦ g (f s)) := by
  refine ⟨fun t ht ↦ (hg.continuousAt.comp_continuousWithinAt (hf.1 t ht)), fun t ht ↦ ?_⟩
  obtain ⟨l, hl⟩ := hf.2 t ht
  exact ⟨g l, (hg.continuousAt.tendsto).comp hl⟩

/-- Restriction of an `rd`-continuous function to `[a, b]_𝕋` is `rd`-continuous on
`𝕋.restrictIcc`. -/
theorem IsRdContinuous.restrictIcc {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y]
    {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) {a b : ℝ} (hne : (𝕋.Icc a b).Nonempty) :
    (𝕋.restrictIcc a b hne).IsRdContinuous f := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨ht_rd, -, -⟩ := isRightDense_of_restrictIcc ht
    exact (hf.1 t ht_rd).mono (fun _ hx ↦ hx.2)
  · obtain ⟨ht_ld, -, -⟩ := isLeftDense_of_restrictIcc ht
    obtain ⟨l, hl⟩ := hf.2 t ht_ld
    refine ⟨l, hl.mono_left (nhdsWithin_mono t ?_)⟩
    intro x hx
    exact ⟨hx.1.2, hx.2⟩

/-- Pointwise addition of `rd`-continuous functions is `rd`-continuous. -/
theorem IsRdContinuous.add {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y] [Add Y]
    [ContinuousAdd Y] {f g : ℝ → Y} (hf : 𝕋.IsRdContinuous f) (hg : 𝕋.IsRdContinuous g) :
    𝕋.IsRdContinuous (fun s ↦ f s + g s) := by
  refine ⟨fun t ht ↦ (hf.1 t ht).add (hg.1 t ht), fun t ht ↦ ?_⟩
  obtain ⟨lf, hlf⟩ := hf.2 t ht
  obtain ⟨lg, hlg⟩ := hg.2 t ht
  exact ⟨lf + lg, hlf.add hlg⟩

/-- Pointwise negation of an `rd`-continuous function is `rd`-continuous. -/
theorem IsRdContinuous.neg {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y] [Neg Y]
    [ContinuousNeg Y] {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) :
    𝕋.IsRdContinuous (fun s ↦ -f s) :=
  hf.comp_continuous continuous_neg

/-- Pointwise subtraction of `rd`-continuous functions is `rd`-continuous. -/
theorem IsRdContinuous.sub {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y] [Sub Y]
    [ContinuousSub Y] {f g : ℝ → Y} (hf : 𝕋.IsRdContinuous f) (hg : 𝕋.IsRdContinuous g) :
    𝕋.IsRdContinuous (fun s ↦ f s - g s) := by
  refine ⟨fun t ht ↦ (hf.1 t ht).sub (hg.1 t ht), fun t ht ↦ ?_⟩
  obtain ⟨lf, hlf⟩ := hf.2 t ht
  obtain ⟨lg, hlg⟩ := hg.2 t ht
  exact ⟨lf - lg, hlf.sub hlg⟩

/-- Scalar multiplication of `rd`-continuous functions is `rd`-continuous. -/
theorem IsRdContinuous.smul {𝕋 : TimeScale} {R Y : Type*} [TopologicalSpace R]
    [TopologicalSpace Y] [SMul R Y] [ContinuousSMul R Y] {c : ℝ → R} {f : ℝ → Y}
    (hc : 𝕋.IsRdContinuous c) (hf : 𝕋.IsRdContinuous f) :
    𝕋.IsRdContinuous (fun s ↦ c s • f s) := by
  refine ⟨fun t ht ↦ (hc.1 t ht).smul (hf.1 t ht), fun t ht ↦ ?_⟩
  obtain ⟨lc, hlc⟩ := hc.2 t ht
  obtain ⟨lf, hlf⟩ := hf.2 t ht
  exact ⟨lc • lf, hlc.smul hlf⟩

/-- Constant scalar multiplication of an `rd`-continuous function is `rd`-continuous. -/
theorem IsRdContinuous.const_smul {𝕋 : TimeScale} {R Y : Type*} [TopologicalSpace Y]
    [SMul R Y] [ContinuousConstSMul R Y] (c : R) {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) :
    𝕋.IsRdContinuous (fun s ↦ c • f s) :=
  hf.comp_continuous (continuous_const_smul c)

/-- Pointwise multiplication of `rd`-continuous functions is `rd`-continuous. -/
theorem IsRdContinuous.mul {𝕋 : TimeScale} {Y : Type*} [TopologicalSpace Y] [Mul Y]
    [ContinuousMul Y] {f g : ℝ → Y} (hf : 𝕋.IsRdContinuous f) (hg : 𝕋.IsRdContinuous g) :
    𝕋.IsRdContinuous (fun s ↦ f s * g s) := by
  refine ⟨fun t ht ↦ (hf.1 t ht).mul (hg.1 t ht), fun t ht ↦ ?_⟩
  obtain ⟨lf, hlf⟩ := hf.2 t ht
  obtain ⟨lg, hlg⟩ := hg.2 t ht
  exact ⟨lf * lg, hlf.mul hlg⟩

/-- Pointwise division of real-valued `rd`-continuous functions away from zero is `rd`-continuous.
-/
theorem IsRdContinuous.div {𝕋 : TimeScale} {f g : ℝ → ℝ}
    (hf : 𝕋.IsRdContinuous f) (hg : 𝕋.IsRdContinuous g)
    (hg0 : ∀ t ∈ 𝕋, g t ≠ 0)
    (hlim0 : ∀ t, 𝕋.IsLeftDense t → ∃ l ≠ 0,
      Tendsto g (nhdsWithin t ((𝕋 : Set ℝ) ∩ Set.Iio t)) (𝓝 l)) :
    𝕋.IsRdContinuous (fun s ↦ f s / g s) := by
  refine ⟨fun t ht ↦ (hf.1 t ht).div (hg.1 t ht) (hg0 t ht.1), fun t ht ↦ ?_⟩
  obtain ⟨lf, hlf⟩ := hf.2 t ht
  obtain ⟨lg, hlg0, hlg⟩ := hlim0 t ht
  exact ⟨lf / lg, hlf.div hlg hlg0⟩

/-- Pointwise norm of an `rd`-continuous function is `rd`-continuous. -/
theorem IsRdContinuous.norm {𝕋 : TimeScale} {Y : Type*} [SeminormedAddCommGroup Y]
    {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) : 𝕋.IsRdContinuous (fun s ↦ ‖f s‖) :=
  hf.comp_continuous continuous_norm

/-- Substitution of an `rd`-continuous function `y : ℝ → Y` into a time-varying Lipschitz map
`F : ℝ → Y → Z` whose fibers `s ↦ F s u` are `rd`-continuous preserves `rd`-continuity. -/
theorem IsRdContinuous.comp_lipschitz {𝕋 : TimeScale} {Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {F : ℝ → Y → Z} {L : ℝ → ℝ}
    (hF_rd : ∀ u : Y, 𝕋.IsRdContinuous (fun s ↦ F s u))
    (hF_lip : ∀ s ∈ 𝕋, ∀ u v : Y, dist (F s u) (F s v) ≤ L s * dist u v)
    (hL_bdd : ∀ t ∈ 𝕋, ∃ C > 0, ∃ δ > 0, ∀ s ∈ 𝕋, |s - t| < δ → L s ≤ C)
    {y : ℝ → Y} (hy : 𝕋.IsRdContinuous y) :
    𝕋.IsRdContinuous (fun s ↦ F s (y s)) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨C, hC, δL, hδL, hLC⟩ := hL_bdd t ht.1
    have hF_cont := Metric.continuousWithinAt_iff.mp ((hF_rd (y t)).1 t ht) (ε / 2) (half_pos hε)
    have hy_cont := Metric.continuousWithinAt_iff.mp (hy.1 t ht) (ε / (2 * C))
      (div_pos hε (by positivity))
    obtain ⟨δ1, hδ1, h1⟩ := hF_cont
    obtain ⟨δ2, hδ2, h2⟩ := hy_cont
    refine ⟨min δL (min δ1 δ2), lt_min hδL (lt_min hδ1 hδ2), fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist
    have hL_le := hLC s hs (lt_of_lt_of_le hdist (min_le_left _ _))
    have hF1 := h1 hs (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _)))
    have hy2 := h2 hs (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))
    calc dist (F s (y s)) (F t (y t))
        ≤ dist (F s (y s)) (F s (y t)) + dist (F s (y t)) (F t (y t)) := dist_triangle _ _ _
      _ ≤ L s * dist (y s) (y t) + dist (F s (y t)) (F t (y t)) :=
          add_le_add (hF_lip s hs (y s) (y t)) le_rfl
      _ ≤ C * dist (y s) (y t) + dist (F s (y t)) (F t (y t)) :=
          add_le_add (mul_le_mul_of_nonneg_right hL_le dist_nonneg) le_rfl
      _ < C * (ε / (2 * C)) + ε / 2 :=
          add_lt_add (mul_lt_mul_of_pos_left hy2 hC) hF1
      _ = ε := by field_simp; ring
  · obtain ⟨yL, hyL⟩ := hy.2 t ht
    obtain ⟨FL, hFL⟩ := (hF_rd yL).2 t ht
    refine ⟨FL, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨C, hC, δL, hδL, hLC⟩ := hL_bdd t ht.1
    obtain ⟨δ1, hδ1, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hFL (ε / 2) (half_pos hε)
    obtain ⟨δ2, hδ2, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp hyL (ε / (2 * C))
      (div_pos hε (by positivity))
    refine ⟨min δL (min δ1 δ2), lt_min hδL (lt_min hδ1 hδ2), fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist
    have hL_le := hLC s hs.1 (lt_of_lt_of_le hdist (min_le_left _ _))
    have hF1 := h1 hs (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _)))
    have hy2 := h2 hs (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))
    calc dist (F s (y s)) FL
        ≤ dist (F s (y s)) (F s yL) + dist (F s yL) FL := dist_triangle _ _ _
      _ ≤ L s * dist (y s) yL + dist (F s yL) FL :=
          add_le_add (hF_lip s hs.1 (y s) yL) le_rfl
      _ ≤ C * dist (y s) yL + dist (F s yL) FL :=
          add_le_add (mul_le_mul_of_nonneg_right hL_le dist_nonneg) le_rfl
      _ < C * (ε / (2 * C)) + ε / 2 :=
          add_lt_add (mul_lt_mul_of_pos_left hy2 hC) hF1
      _ = ε := by field_simp; ring

end RdContinuous

/-! ### 3. Compactness Bounds and Bochner Integrability -/

section Integrability

private lemma exists_local_left_right_oscillation {𝕋 : TimeScale} {Y : Type*}
    [PseudoMetricSpace Y] {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f)
    {a b : ℝ} (ha : a ∈ 𝕋) (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (ht : t ∈ 𝕋.Icc a b) :
    ∃ (δ : ℝ) (l : Y), 0 < δ ∧
      (∀ s ∈ 𝕋.Icc a b, t < s → s < t + δ → dist (f s) (f t) < ε) ∧
      (∀ s ∈ 𝕋.Icc a b, t - δ < s → s < t → dist (f s) l < ε) := by
  have hne : (𝕋.Icc a b).Nonempty := ⟨a, mem_Icc.mpr ⟨le_rfl, hab, ha⟩⟩
  let 𝕊 := 𝕋.restrictIcc a b hne
  have hfS : 𝕊.IsRdContinuous f := hf.restrictIcc hne
  have htS : t ∈ 𝕊 := (mem_restrictIcc).mpr (mem_Icc.mp ht)
  obtain ⟨δr, hδr, hr⟩ : ∃ δr > 0,
      ∀ s ∈ 𝕋.Icc a b, t < s → s < t + δr → dist (f s) (f t) < ε := by
    by_cases hrd : 𝕊.IsRightDense t
    · obtain ⟨δr, hδr, hr⟩ := Metric.continuousWithinAt_iff.mp (hfS.1 t hrd) ε hε
      refine ⟨δr, hδr, fun s hs hts hstd ↦ hr hs ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
      linarith
    · by_cases hrs : t < 𝕊.sigma t
      · refine ⟨𝕊.mu t, sub_pos.mpr hrs, fun s hs hts hstd ↦ ?_⟩
        exact absurd (mem_restrictIcc.mpr (mem_Icc.mp hs))
          (𝕊.notMem_of_lt_lt_sigma hts (by rw [mu_def] at hstd; linarith))
      · have hmax : ∀ s ∈ 𝕊, s ≤ t := fun s hs ↦ by
          by_contra! hts
          exact hrs (lt_of_le_of_ne (𝕊.le_sigma t) fun hsig ↦ hrd ⟨htS, ⟨s, hs, hts⟩, hsig.symm⟩)
        exact ⟨1, zero_lt_one, fun s hs hts _ ↦
          absurd (hmax s (mem_restrictIcc.mpr (mem_Icc.mp hs))) (not_le_of_gt hts)⟩
  obtain ⟨δl, l, hδl, hl⟩ : ∃ (δl : ℝ) (l : Y), 0 < δl ∧
      ∀ s ∈ 𝕋.Icc a b, t - δl < s → s < t → dist (f s) l < ε := by
    by_cases hld : 𝕊.IsLeftDense t
    · obtain ⟨l, hl⟩ := hfS.2 t hld
      obtain ⟨δl, hδl, hl'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl ε hε
      refine ⟨δl, l, hδl, fun s hs hdst hst ↦ hl' ⟨hs, hst⟩ ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hst), neg_sub]
      linarith
    · by_cases hls : 𝕊.rho t < t
      · exact ⟨𝕊.nu t, f t, sub_pos.mpr hls, fun s hs hdst hst ↦
          absurd (mem_restrictIcc.mpr (mem_Icc.mp hs))
            (𝕊.notMem_of_rho_lt_lt (by rw [nu_def] at hdst; linarith) hst)⟩
      · have hmin : ∀ s ∈ 𝕊, t ≤ s := fun s hs ↦ by
          by_contra! hst
          exact hls (lt_of_le_of_ne (𝕊.rho_le t) fun hrho ↦ hld ⟨htS, ⟨s, hs, hst⟩, hrho⟩)
        exact ⟨1, f t, zero_lt_one, fun s hs _ hst ↦
          absurd (hmin s (mem_restrictIcc.mpr (mem_Icc.mp hs))) (not_le_of_gt hst)⟩
  exact ⟨min δr δl, l, lt_min hδr hδl,
    fun s hs hts hstd ↦ hr s hs hts (by linarith [min_le_left δr δl]),
    fun s hs hdst hst ↦ hl s hs (by linarith [min_le_right δr δl]) hst⟩

/-- Every `rd`-continuous function into a metric space has a bounded image on any compact
time-scale interval `𝕋.Icc a b` (`a, b ∈ 𝕋`). -/
theorem IsRdContinuous.isBounded_image_Icc {𝕋 : TimeScale} {Y : Type*} [PseudoMetricSpace Y]
    {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) {a b : ℝ} (ha : a ∈ 𝕋) (_hb : b ∈ 𝕋) :
    Bornology.IsBounded (f '' 𝕋.Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · have hemp : 𝕋.Icc a b = ∅ := by
      ext t; simp only [mem_Icc, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, -⟩; linarith
    simp [hemp]
  classical
  have hcov : ∀ t : ℝ, ∃ δ > 0, ∃ B : ℝ, ∀ ht : t ∈ 𝕋.Icc a b,
      ∀ s ∈ 𝕋.Icc a b, dist s t < δ → dist (f s) (f t) ≤ B := by
    intro t
    by_cases ht : t ∈ 𝕋.Icc a b
    · obtain ⟨δ, l, hδ, hr, hl⟩ :=
        exists_local_left_right_oscillation hf ha hab zero_lt_one t ht
      refine ⟨δ, hδ, 1 + dist l (f t), fun _ s hs hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist
      rcases lt_trichotomy s t with hst | rfl | hts
      · rw [abs_of_neg (sub_neg.mpr hst), neg_sub] at hdist
        have hlt := hl s hs (by linarith) hst
        exact (dist_triangle _ l _).trans (by linarith)
      · rw [dist_self]
        positivity
      · rw [abs_of_pos (sub_pos.mpr hts)] at hdist
        exact (hr s hs hts (by linarith)).le.trans (by linarith [dist_nonneg (x := l) (y := f t)])
    · exact ⟨1, zero_lt_one, 0, fun ht' ↦ absurd ht' ht⟩
  choose δ hδ B hB using hcov
  let U : ℝ → Set ℝ := fun t ↦ if t ∈ 𝕋.Icc a b then Metric.ball t (δ t) else (𝕋.Icc a b)ᶜ
  have hU : ∀ t ∈ 𝕋.Icc a b, U t ∈ 𝓝 t := fun t ht ↦ by
    simp only [U, ht, ↓reduceIte]
    exact Metric.ball_mem_nhds t (hδ t)
  obtain ⟨F, -, hF⟩ := (𝕋.isCompact_Icc a b).elim_nhds_subcover U hU
  rcases F.eq_empty_or_nonempty with hFemp | hFne
  · rw [hFemp] at hF
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.subset_empty_iff] at hF
    rw [hF, Set.image_empty]
    exact Bornology.isBounded_empty
  let t0 := hFne.choose
  let R : ℝ := Finset.sup' F hFne (fun t ↦ dist (f t) (f t0) + B t)
  refine (Metric.isBounded_iff_subset_closedBall (f t0)).mpr ⟨R, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s ∈ ⋃ t ∈ F, U t := hF hs
  simp only [Set.mem_iUnion, exists_prop] at hs'
  obtain ⟨t, htF, hst⟩ := hs'
  rw [Metric.mem_closedBall]
  by_cases ht_mem : t ∈ 𝕋.Icc a b
  · simp only [U, ht_mem, ↓reduceIte, Metric.mem_ball] at hst
    have h1 := hB t ht_mem s hs hst
    calc dist (f s) (f t0) ≤ dist (f s) (f t) + dist (f t) (f t0) := dist_triangle _ _ _
      _ ≤ B t + dist (f t) (f t0) := add_le_add h1 le_rfl
      _ = dist (f t) (f t0) + B t := add_comm _ _
      _ ≤ R := Finset.le_sup' (fun u ↦ dist (f u) (f t0) + B u) htF
  · simp only [U, ht_mem, ↓reduceIte, Set.mem_compl_iff] at hst
    exact absurd hs hst

/-- Every `rd`-continuous function into a normed group is norm-bounded on `𝕋.Icc a b` for
`a, b ∈ 𝕋`. -/
theorem IsRdContinuous.exists_bound_on_Icc {𝕋 : TimeScale} {Y : Type*} [SeminormedAddCommGroup Y]
    {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    ∃ C : ℝ, ∀ t ∈ 𝕋.Icc a b, ‖f t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hf.isBounded_image_Icc ha hb).subset_closedBall (0 : Y)
  exact ⟨C, fun t ht ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨t, ht, rfl⟩⟩

private noncomputable def rdApproxStep {Y : Type*} [Zero Y] (L : List (ℝ × ℝ × Y × Y)) :
    SimpleFunc ℝ Y :=
  match L with
  | [] => SimpleFunc.const ℝ 0
  | (t, δ, yL, yR) :: rest =>
    SimpleFunc.piecewise (Set.Ico t (t + δ)) _root_.measurableSet_Ico (SimpleFunc.const ℝ yR)
      (SimpleFunc.piecewise (Set.Ioo (t - δ) t) _root_.measurableSet_Ioo (SimpleFunc.const ℝ yL)
        (rdApproxStep rest))

private lemma rdApproxStep_norm_sub_lt {Y : Type*} [SeminormedAddCommGroup Y] {f : ℝ → Y}
    {S : Set ℝ} {ε : ℝ} (L : List (ℝ × ℝ × Y × Y))
    (hL : ∀ p ∈ L, 0 < p.2.1 ∧
      (∀ s ∈ S, p.1 ≤ s → s < p.1 + p.2.1 → ‖f s - p.2.2.2‖ < ε) ∧
      (∀ s ∈ S, p.1 - p.2.1 < s → s < p.1 → ‖f s - p.2.2.1‖ < ε))
    {s : ℝ} (hs : s ∈ S) (hcov : ∃ p ∈ L, s ∈ Set.Ioo (p.1 - p.2.1) (p.1 + p.2.1)) :
    ‖f s - rdApproxStep L s‖ < ε := by
  induction L with
  | nil =>
    rcases hcov with ⟨_, hmem, _⟩
    simp at hmem
  | cons p rest ih =>
    rcases p with ⟨t, δ, yL, yR⟩
    have hp := hL (t, δ, yL, yR) List.mem_cons_self
    have hrest : ∀ q ∈ rest, _ := fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    dsimp only [rdApproxStep]
    by_cases h1 : s ∈ Set.Ico t (t + δ)
    · simp only [SimpleFunc.piecewise_apply, h1, ↓reduceIte, SimpleFunc.const_apply]
      exact hp.2.1 s hs h1.1 h1.2
    · simp only [SimpleFunc.piecewise_apply, h1, ↓reduceIte]
      by_cases h2 : s ∈ Set.Ioo (t - δ) t
      · simp only [h2, ↓reduceIte, SimpleFunc.const_apply]
        exact hp.2.2 s hs h2.1 h2.2
      · simp only [h2, ↓reduceIte]
        rcases hcov with ⟨q, hq_mem, hq_ball⟩
        rcases List.mem_cons.mp hq_mem with rfl | hq_rest
        · exact absurd hq_ball fun ⟨hlt1, hlt2⟩ ↦ by
            rcases lt_or_ge s t with hst | hts
            · exact h2 ⟨hlt1, hst⟩
            · exact h1 ⟨hts, hlt2⟩
        · exact ih hrest ⟨q, hq_rest, hq_ball⟩

/-- On any compact interval `𝕋.Icc a b` (`a, b ∈ 𝕋`), the indicator of an `rd`-continuous function
is strongly measurable (with no separability assumption on `Y`). -/
theorem IsRdContinuous.stronglyMeasurable_indicator_Icc {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) {a b : ℝ}
    (ha : a ∈ 𝕋) (_hb : b ∈ 𝕋) :
    StronglyMeasurable (Set.indicator (𝕋.Icc a b) f) := by
  classical
  rcases lt_or_ge b a with hba | hab
  · have hemp : 𝕋.Icc a b = ∅ := by
      ext t; simp only [mem_Icc, mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, -⟩; linarith
    rw [hemp, Set.indicator_empty]
    exact stronglyMeasurable_const
  have happrox : ∀ n : ℕ, ∃ g : SimpleFunc ℝ Y,
      (∀ s ∈ 𝕋.Icc a b, ‖f s - g s‖ < 1 / ((n : ℝ) + 1)) ∧
      (∀ s ∉ 𝕋.Icc a b, g s = 0) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hpt : ∀ t : ℝ, ∃ δ > 0, ∃ yL yR : Y, t ∈ 𝕋.Icc a b →
        (∀ s ∈ 𝕋.Icc a b, t ≤ s → s < t + δ → ‖f s - yR‖ < 1 / ((n : ℝ) + 1)) ∧
        (∀ s ∈ 𝕋.Icc a b, t - δ < s → s < t → ‖f s - yL‖ < 1 / ((n : ℝ) + 1)) := by
      intro t
      by_cases ht : t ∈ 𝕋.Icc a b
      · obtain ⟨δ, l, hδ, hr, hl⟩ := exists_local_left_right_oscillation hf ha hab hε t ht
        refine ⟨δ, hδ, l, f t, fun _ ↦ ⟨fun s hs hts hstd ↦ ?_, fun s hs hdst hst ↦ ?_⟩⟩
        · rcases eq_or_lt_of_le hts with rfl | hlt
          · simpa using hε
          · simpa [dist_eq_norm] using hr s hs hlt hstd
        · simpa [dist_eq_norm] using hl s hs hdst hst
      · exact ⟨1, zero_lt_one, 0, 0, fun h ↦ absurd h ht⟩
    choose δ hδ yL yR hspec using hpt
    let U : ℝ → Set ℝ := fun t ↦ if t ∈ 𝕋.Icc a b then Set.Ioo (t - δ t) (t + δ t)
      else (𝕋.Icc a b)ᶜ
    have hU : ∀ t ∈ 𝕋.Icc a b, U t ∈ 𝓝 t := fun t ht ↦ by
      simp only [U, ht, ↓reduceIte]
      exact Ioo_mem_nhds (sub_lt_self t (hδ t)) (lt_add_of_pos_right t (hδ t))
    obtain ⟨F, -, hF⟩ := (𝕋.isCompact_Icc a b).elim_nhds_subcover U hU
    let L : List (ℝ × ℝ × Y × Y) :=
      (F.filter (· ∈ 𝕋.Icc a b)).toList.map fun t ↦ (t, δ t, yL t, yR t)
    refine ⟨SimpleFunc.piecewise (𝕋.Icc a b) (𝕋.measurableSet_Icc a b)
      (rdApproxStep L) (SimpleFunc.const ℝ 0), fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · simp only [SimpleFunc.piecewise_apply, hs, ↓reduceIte]
      refine rdApproxStep_norm_sub_lt L (fun p hp ↦ ?_) hs ?_
      · simp only [L, List.mem_map, Finset.mem_toList, Finset.mem_filter] at hp
        obtain ⟨t, ⟨_, ht⟩, rfl⟩ := hp
        exact ⟨hδ t, (hspec t ht).1, (hspec t ht).2⟩
      · have hs' := hF hs
        simp only [Set.mem_iUnion, exists_prop] at hs'
        obtain ⟨t, htF, hst⟩ := hs'
        by_cases ht : t ∈ 𝕋.Icc a b
        · simp only [U, ht, ↓reduceIte] at hst
          refine ⟨(t, δ t, yL t, yR t), ?_, hst⟩
          simp only [L, List.mem_map, Finset.mem_toList, Finset.mem_filter]
          exact ⟨t, ⟨htF, ht⟩, rfl⟩
        · simp only [U, ht, ↓reduceIte, Set.mem_compl_iff] at hst
          exact absurd hs hst
    · simp only [SimpleFunc.piecewise_apply, hs, ↓reduceIte, SimpleFunc.const_apply]
  choose gs hgs_in hgs_out using happrox
  refine ⟨gs, fun x ↦ ?_⟩
  by_cases hx : x ∈ 𝕋.Icc a b
  · rw [Set.indicator_of_mem hx, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine (hgs_in n x hx).trans ((one_div_le_one_div_of_le (by positivity) ?_).trans_lt hN)
    exact_mod_cast Nat.add_le_add_right hn 1
  · rw [Set.indicator_of_notMem hx]
    refine tendsto_const_nhds.congr fun n ↦ (hgs_out n x hx).symm

/-- Every `rd`-continuous function into a normed group is Bochner $\Delta$-integrable on
`𝕋.Ico a b` whenever `a, b ∈ 𝕋`. -/
theorem IsRdContinuous.integrableOn_deltaMeasure_Ico {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) {a b : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    IntegrableOn f (𝕋.Ico a b) 𝕋.deltaMeasure := by
  have hfin : IsFiniteMeasure (𝕋.deltaMeasure.restrict (𝕋.Ico a b)) :=
    isFiniteMeasure_deltaMeasure_restrict_Ico ha hb
  obtain ⟨C, hC⟩ := hf.exists_bound_on_Icc ha hb
  have hsm : StronglyMeasurable (Set.indicator (𝕋.Icc a b) f) :=
    hf.stronglyMeasurable_indicator_Icc ha hb
  have hae : AEStronglyMeasurable f (𝕋.deltaMeasure.restrict (𝕋.Ico a b)) := by
    refine hsm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico a b)] with x hx
    exact Set.indicator_of_mem (mem_Icc.mpr ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.1.le,
      (mem_Ico.mp hx).2.2⟩) f
  refine Integrable.of_bound hae C ?_
  filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ico a b)] with x hx
  exact hC x (mem_Icc.mpr ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.1.le, (mem_Ico.mp hx).2.2⟩)

/-- Every `rd`-continuous function into a normed group is Bochner $\nabla$-integrable on
`𝕋.Ioc a b` whenever `a, b ∈ 𝕋`. -/
theorem IsRdContinuous.integrableOn_nablaMeasure_Ioc {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) {a b : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    IntegrableOn f (𝕋.Ioc a b) 𝕋.nablaMeasure := by
  have hfin : IsFiniteMeasure (𝕋.nablaMeasure.restrict (𝕋.Ioc a b)) :=
    isFiniteMeasure_nablaMeasure_restrict_Ioc ha hb
  obtain ⟨C, hC⟩ := hf.exists_bound_on_Icc ha hb
  have hsm : StronglyMeasurable (Set.indicator (𝕋.Icc a b) f) :=
    hf.stronglyMeasurable_indicator_Icc ha hb
  have hae : AEStronglyMeasurable f (𝕋.nablaMeasure.restrict (𝕋.Ioc a b)) := by
    refine hsm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ioc a b)] with x hx
    exact Set.indicator_of_mem (mem_Icc.mpr ⟨(mem_Ioc.mp hx).1.le, (mem_Ioc.mp hx).2.1,
      (mem_Ioc.mp hx).2.2⟩) f
  refine Integrable.of_bound hae C ?_
  filter_upwards [ae_restrict_mem (𝕋.measurableSet_Ioc a b)] with x hx
  exact hC x (mem_Icc.mpr ⟨(mem_Ioc.mp hx).1.le, (mem_Ioc.mp hx).2.1, (mem_Ioc.mp hx).2.2⟩)

/-- Every function continuous on `𝕋` into a normed group is Bochner $\Delta$-integrable on
`𝕋.Ico a b` whenever `a, b ∈ 𝕋`. -/
theorem continuousOn_integrableOn_deltaMeasure_Ico {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] {f : ℝ → Y} (hf : ContinuousOn f (𝕋 : Set ℝ)) {a b : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    IntegrableOn f (𝕋.Ico a b) 𝕋.deltaMeasure :=
  (continuousOn_isRdContinuous hf).integrableOn_deltaMeasure_Ico ha hb

/-- Norm bound for the Bochner $\Delta$-integral over `𝕋.Ico a b` with `a, b ∈ 𝕋` and `a ≤ b`. -/
theorem norm_integral_deltaMeasure_Ico_le_of_le {𝕋 : TimeScale} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y} {a b C : ℝ}
    (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b) (hC : ∀ t ∈ 𝕋.Ico a b, ‖f t‖ ≤ C) :
    ‖∫ t in 𝕋.Ico a b, f t ∂𝕋.deltaMeasure‖ ≤ C * (b - a) := by
  have hlt : 𝕋.deltaMeasure (𝕋.Ico a b) < ∞ := by
    rw [deltaMeasure_Ico_eq ha hb]
    exact ENNReal.ofReal_lt_top
  calc ‖∫ t in 𝕋.Ico a b, f t ∂𝕋.deltaMeasure‖
      ≤ C * 𝕋.deltaMeasure.real (𝕋.Ico a b) :=
        norm_setIntegral_le_of_norm_le_const hlt hC
    _ = C * (b - a) := by
        rw [Measure.real_def, deltaMeasure_Ico_eq ha hb,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Interval additivity of the Bochner $\Delta$-integral over `𝕋.Ico a b`. -/
theorem setIntegral_deltaMeasure_Ico_add {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℝ → Y} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : IntegrableOn f (𝕋.Ico a c) 𝕋.deltaMeasure)
    (h2 : IntegrableOn f (𝕋.Ico c b) 𝕋.deltaMeasure) :
    (∫ t in 𝕋.Ico a c, f t ∂𝕋.deltaMeasure) + (∫ t in 𝕋.Ico c b, f t ∂𝕋.deltaMeasure) =
      ∫ t in 𝕋.Ico a b, f t ∂𝕋.deltaMeasure := by
  rw [← Ico_union_Ico_eq hac hcb, setIntegral_union (𝕋.Ico_disjoint_Ico a c b)
    (𝕋.measurableSet_Ico c b) h1 h2]

end Integrability

/-! ### 4. Bounded Right-Dense Continuous Function Space (`BoundedRdContinuous`) -/

section BoundedRdContinuous

/-- A function `f : 𝕋 → Y` extended to `ℝ` by `0` outside `𝕋`. -/
@[expose] noncomputable def extendZero (𝕋 : TimeScale) {Y : Type*} [Zero Y] (f : 𝕋 → Y)
    (t : ℝ) : Y :=
  by classical exact if ht : t ∈ 𝕋 then f ⟨t, ht⟩ else 0

/-- Definitional expansion of `TimeScale.extendZero`. -/
theorem extendZero_def (𝕋 : TimeScale) {Y : Type*} [Zero Y] (f : 𝕋 → Y) (t : ℝ) :
    𝕋.extendZero f t = (by classical exact if ht : t ∈ 𝕋 then f ⟨t, ht⟩ else 0) :=
  rfl

theorem extendZero_coe (𝕋 : TimeScale) {Y : Type*} [Zero Y] (f : 𝕋 → Y) (t : 𝕋) :
    𝕋.extendZero f t = f t := by
  classical exact dite_eq_left t.property

@[simp]
theorem extendZero_of_mem (𝕋 : TimeScale) {Y : Type*} [Zero Y] (f : 𝕋 → Y) {t : ℝ} (ht : t ∈ 𝕋) :
    𝕋.extendZero f t = f ⟨t, ht⟩ := by
  classical exact dite_eq_left ht

@[simp]
theorem extendZero_of_notMem (𝕋 : TimeScale) {Y : Type*} [Zero Y] (f : 𝕋 → Y) {t : ℝ}
    (ht : t ∉ 𝕋) : 𝕋.extendZero f t = 0 := by
  classical exact dite_eq_right ht

/-- The space `BC_rd(𝕋, Y)` of bounded `rd`-continuous functions from a time scale `𝕋` into a
normed group `Y`, equipped with the uniform supremum norm. -/
structure BoundedRdContinuous (𝕋 : TimeScale) (Y : Type*) [NormedAddCommGroup Y] where
  /-- The underlying function `𝕋 → Y`. -/
  toFun : 𝕋 → Y
  /-- Right-dense continuity on `𝕋`. -/
  isRdContinuous' : 𝕋.IsRdContinuous (𝕋.extendZero toFun)
  /-- Uniform norm bound on `𝕋`. -/
  bounded' : ∃ C : ℝ, ∀ t : 𝕋, ‖toFun t‖ ≤ C

namespace BoundedRdContinuous

variable {𝕋 : TimeScale} {Y : Type*} [NormedAddCommGroup Y]

instance instFunLike : FunLike (BoundedRdContinuous 𝕋 Y) 𝕋 Y where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : BoundedRdContinuous 𝕋 Y} (h : ∀ t : 𝕋, f t = g t) : f = g :=
  DFunLike.ext f g h

theorem isRdContinuous (f : BoundedRdContinuous 𝕋 Y) :
    𝕋.IsRdContinuous (𝕋.extendZero f) :=
  f.isRdContinuous'

theorem bounded (f : BoundedRdContinuous 𝕋 Y) : ∃ C : ℝ, ∀ t : 𝕋, ‖f t‖ ≤ C :=
  f.bounded'

private lemma extendZero_zero : 𝕋.extendZero (0 : 𝕋 → Y) = (0 : ℝ → Y) := by
  ext t; by_cases ht : t ∈ 𝕋 <;> simp [ht]

private lemma extendZero_add (f g : 𝕋 → Y) :
    𝕋.extendZero (f + g) = fun t ↦ 𝕋.extendZero f t + 𝕋.extendZero g t := by
  ext t; by_cases ht : t ∈ 𝕋 <;> simp [ht]

private lemma extendZero_neg (f : 𝕋 → Y) :
    𝕋.extendZero (-f) = fun t ↦ -𝕋.extendZero f t := by
  ext t; by_cases ht : t ∈ 𝕋 <;> simp [ht]

private lemma extendZero_sub (f g : 𝕋 → Y) :
    𝕋.extendZero (f - g) = fun t ↦ 𝕋.extendZero f t - 𝕋.extendZero g t := by
  ext t; by_cases ht : t ∈ 𝕋 <;> simp [ht]

private lemma extendZero_smul {R : Type*} [Zero R] [SMulWithZero R Y] (c : R) (f : 𝕋 → Y) :
    𝕋.extendZero (c • f) = fun t ↦ c • 𝕋.extendZero f t := by
  ext t; by_cases ht : t ∈ 𝕋 <;> simp [ht]

private lemma extendZero_nsmul (n : ℕ) (f : 𝕋 → Y) :
    𝕋.extendZero (n • f) = fun t ↦ n • 𝕋.extendZero f t := by
  ext t; by_cases ht : t ∈ 𝕋 <;> simp [ht]

private lemma extendZero_zsmul (n : ℤ) (f : 𝕋 → Y) :
    𝕋.extendZero (n • f) = fun t ↦ n • 𝕋.extendZero f t := by
  ext t; by_cases ht : t ∈ 𝕋 <;> simp [ht]

private lemma isRdContinuous_nsmul (n : ℕ) {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) :
    𝕋.IsRdContinuous (fun t ↦ n • f t) := by
  induction n with
  | zero => simpa using isRdContinuous_const 𝕋 (0 : Y)
  | succ k ih => simpa [succ_nsmul] using ih.add hf

private lemma isRdContinuous_zsmul (n : ℤ) {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) :
    𝕋.IsRdContinuous (fun t ↦ n • f t) := by
  cases n with
  | ofNat k => simpa using isRdContinuous_nsmul k hf
  | negSucc k => simpa [negSucc_zsmul] using (isRdContinuous_nsmul (k + 1) hf).neg

instance instZero : Zero (BoundedRdContinuous 𝕋 Y) where
  zero := ⟨0, by rw [extendZero_zero]; exact isRdContinuous_const 𝕋 0,
    ⟨0, fun _ ↦ by simp⟩⟩

theorem coe_zero : ((0 : BoundedRdContinuous 𝕋 Y) : 𝕋 → Y) = 0 := rfl

@[simp]
theorem zero_apply (t : 𝕋) : (0 : BoundedRdContinuous 𝕋 Y) t = 0 := rfl

instance instAdd : Add (BoundedRdContinuous 𝕋 Y) where
  add f g :=
    { toFun := f + g
      isRdContinuous' := by rw [extendZero_add]; exact f.isRdContinuous.add g.isRdContinuous
      bounded' := by
        obtain ⟨Cf, hCf⟩ := f.bounded
        obtain ⟨Cg, hCg⟩ := g.bounded
        exact ⟨Cf + Cg, fun t ↦ (norm_add_le _ _).trans (add_le_add (hCf t) (hCg t))⟩ }

theorem coe_add (f g : BoundedRdContinuous 𝕋 Y) :
    ((f + g : BoundedRdContinuous 𝕋 Y) : 𝕋 → Y) = f + g := rfl

@[simp]
theorem add_apply (f g : BoundedRdContinuous 𝕋 Y) (t : 𝕋) : (f + g) t = f t + g t := rfl

instance instNeg : Neg (BoundedRdContinuous 𝕋 Y) where
  neg f :=
    { toFun := -f
      isRdContinuous' := by rw [extendZero_neg]; exact f.isRdContinuous.neg
      bounded' := by
        obtain ⟨Cf, hCf⟩ := f.bounded
        exact ⟨Cf, fun t ↦ by simpa using hCf t⟩ }

theorem coe_neg (f : BoundedRdContinuous 𝕋 Y) :
    ((-f : BoundedRdContinuous 𝕋 Y) : 𝕋 → Y) = -f := rfl

@[simp]
theorem neg_apply (f : BoundedRdContinuous 𝕋 Y) (t : 𝕋) : (-f) t = -f t := rfl

instance instSub : Sub (BoundedRdContinuous 𝕋 Y) where
  sub f g :=
    { toFun := f - g
      isRdContinuous' := by rw [extendZero_sub]; exact f.isRdContinuous.sub g.isRdContinuous
      bounded' := by
        obtain ⟨Cf, hCf⟩ := f.bounded
        obtain ⟨Cg, hCg⟩ := g.bounded
        exact ⟨Cf + Cg, fun t ↦ (norm_sub_le _ _).trans (add_le_add (hCf t) (hCg t))⟩ }

theorem coe_sub (f g : BoundedRdContinuous 𝕋 Y) :
    ((f - g : BoundedRdContinuous 𝕋 Y) : 𝕋 → Y) = f - g := rfl

@[simp]
theorem sub_apply (f g : BoundedRdContinuous 𝕋 Y) (t : 𝕋) : (f - g) t = f t - g t := rfl

instance instNSMul : SMul ℕ (BoundedRdContinuous 𝕋 Y) where
  smul n f :=
    { toFun := n • (f : 𝕋 → Y)
      isRdContinuous' := by rw [extendZero_nsmul]; exact isRdContinuous_nsmul n f.isRdContinuous
      bounded' := by
        obtain ⟨Cf, hCf⟩ := f.bounded
        refine ⟨n * Cf, fun t ↦ ?_⟩
        calc ‖(n • (f : 𝕋 → Y)) t‖ = ‖n • f t‖ := rfl
          _ ≤ (n : ℝ) * ‖f t‖ := norm_nsmul_le
          _ ≤ (n : ℝ) * Cf := mul_le_mul_of_nonneg_left (hCf t) (Nat.cast_nonneg n) }

instance instZSMul : SMul ℤ (BoundedRdContinuous 𝕋 Y) where
  smul n f :=
    { toFun := n • (f : 𝕋 → Y)
      isRdContinuous' := by rw [extendZero_zsmul]; exact isRdContinuous_zsmul n f.isRdContinuous
      bounded' := by
        obtain ⟨Cf, hCf⟩ := f.bounded
        refine ⟨‖n‖ * Cf, fun t ↦ ?_⟩
        calc ‖(n • (f : 𝕋 → Y)) t‖ = ‖n • f t‖ := rfl
          _ ≤ ‖n‖ * ‖f t‖ := norm_zsmul_le n (f t)
          _ ≤ ‖n‖ * Cf := mul_le_mul_of_nonneg_left (hCf t) (norm_nonneg n) }

instance instAddCommGroup : AddCommGroup (BoundedRdContinuous 𝕋 Y) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The uniform supremum norm on `BoundedRdContinuous 𝕋 Y`. -/
noncomputable instance instNorm : Norm (BoundedRdContinuous 𝕋 Y) where
  norm f := sSup (Set.range fun t : 𝕋 ↦ ‖f t‖)

theorem norm_def (f : BoundedRdContinuous 𝕋 Y) :
    ‖f‖ = sSup (Set.range fun t : 𝕋 ↦ ‖f t‖) := rfl

theorem bddAbove_range_norm (f : BoundedRdContinuous 𝕋 Y) :
    BddAbove (Set.range fun t : 𝕋 ↦ ‖f t‖) := by
  obtain ⟨C, hC⟩ := f.bounded
  exact ⟨C, by rintro _ ⟨t, rfl⟩; exact hC t⟩

theorem norm_apply_le_norm (f : BoundedRdContinuous 𝕋 Y) (t : 𝕋) : ‖f t‖ ≤ ‖f‖ :=
  le_csSup (bddAbove_range_norm f) ⟨t, rfl⟩

theorem norm_le_of_forall_apply_le {f : BoundedRdContinuous 𝕋 Y} {C : ℝ}
    (hf : ∀ t : 𝕋, ‖f t‖ ≤ C) : ‖f‖ ≤ C :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hf t)

theorem norm_nonneg' (f : BoundedRdContinuous 𝕋 Y) : 0 ≤ ‖f‖ := by
  obtain ⟨t⟩ := 𝕋.nonempty_type
  exact (norm_nonneg (f t)).trans (norm_apply_le_norm f t)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BoundedRdContinuous 𝕋 Y) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        refine le_antisymm (norm_le_of_forall_apply_le fun _ ↦ by simp) (norm_nonneg' 0)
      add_le' := fun f g ↦ norm_le_of_forall_apply_le fun t ↦
        (norm_add_le (f t) (g t)).trans
          (add_le_add (norm_apply_le_norm f t) (norm_apply_le_norm g t))
      neg' := fun f ↦ by
        simp only [norm_def]
        congr 1; ext t; simp
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        ext t
        have hle : ‖f t‖ ≤ 0 := hf ▸ norm_apply_le_norm f t
        exact norm_le_zero_iff.mp hle }

theorem dist_eq_norm' (f g : BoundedRdContinuous 𝕋 Y) : dist f g = ‖f - g‖ :=
  dist_eq_norm f g

theorem norm_apply_sub_le_dist (f g : BoundedRdContinuous 𝕋 Y) (t : 𝕋) :
    ‖f t - g t‖ ≤ dist f g := by
  rw [dist_eq_norm']
  exact norm_apply_le_norm (f - g) t

section NormedSpace

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 Y]

instance instSMul : SMul 𝕜 (BoundedRdContinuous 𝕋 Y) where
  smul c f :=
    { toFun := c • (f : 𝕋 → Y)
      isRdContinuous' := by
        rw [extendZero_smul]
        exact f.isRdContinuous.const_smul c
      bounded' := by
        obtain ⟨Cf, hCf⟩ := f.bounded
        refine ⟨‖c‖ * Cf, fun t ↦ ?_⟩
        calc ‖c • f t‖ = ‖c‖ * ‖f t‖ := norm_smul c (f t)
          _ ≤ ‖c‖ * Cf := mul_le_mul_of_nonneg_left (hCf t) (norm_nonneg c) }

theorem coe_smul (c : 𝕜) (f : BoundedRdContinuous 𝕋 Y) :
    ((c • f : BoundedRdContinuous 𝕋 Y) : 𝕋 → Y) = c • (f : 𝕋 → Y) := rfl

@[simp]
theorem smul_apply (c : 𝕜) (f : BoundedRdContinuous 𝕋 Y) (t : 𝕋) : (c • f) t = c • f t := rfl

instance instModule : Module 𝕜 (BoundedRdContinuous 𝕋 Y) :=
  DFunLike.coe_injective.module 𝕜
    { toFun := fun f ↦ (f : 𝕋 → Y)
      map_zero' := coe_zero
      map_add' := coe_add }
    coe_smul

instance instNormedSpace : NormedSpace 𝕜 (BoundedRdContinuous 𝕋 Y) where
  norm_smul_le c f := norm_le_of_forall_apply_le fun t ↦ by
    rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_norm f t) (norm_nonneg c)

end NormedSpace

/-- When `Y` is complete, `BoundedRdContinuous 𝕋 Y` is a Banach space (`CompleteSpace`). -/
instance instCompleteSpace [CompleteSpace Y] : CompleteSpace (BoundedRdContinuous 𝕋 Y) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ t : 𝕋, CauchySeq (fun n ↦ u n t) := fun t ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    exact (dist_eq_norm ((u m) t) ((u n) t) ▸ norm_apply_sub_le_dist (u m) (u n) t).trans_lt
      (hN m hm n hn)
  choose f hf using fun t ↦ cauchySeq_tendsto_of_complete (hpt t)
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t : 𝕋, dist (u n t) (f t) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn t ↦ ?_⟩
    have hlim : Tendsto (fun m ↦ dist (u n t) (u m t)) atTop (𝓝 (dist (u n t) (f t))) :=
      tendsto_const_nhds.dist (hf t)
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    exact (dist_eq_norm ((u n) t) ((u m) t) ▸ norm_apply_sub_le_dist (u n) (u m) t).trans
      (hN n hn m hm).le
  have hbdd : ∃ C : ℝ, ∀ t : 𝕋, ‖f t‖ ≤ C := by
    obtain ⟨N, hN⟩ := hunif 1 zero_lt_one
    obtain ⟨CN, hCN⟩ := (u N).bounded
    refine ⟨CN + 1, fun t ↦ ?_⟩
    have hd : ‖f t - u N t‖ ≤ 1 := by simpa [dist_comm, dist_eq_norm] using hN N le_rfl t
    calc ‖f t‖ = ‖(f t - u N t) + u N t‖ := by simp
      _ ≤ ‖f t - u N t‖ + ‖u N t‖ := norm_add_le _ _
      _ ≤ 1 + CN := add_le_add hd (hCN t)
      _ = CN + 1 := add_comm 1 CN
  have hrd : 𝕋.IsRdContinuous (𝕋.extendZero f) := by
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
      have hcont := Metric.continuousWithinAt_iff.mp ((u N).isRdContinuous.1 t ht) (ε / 3)
        (by positivity)
      obtain ⟨δ, hδ, hδ_bound⟩ := hcont
      refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
      have h1 : dist (𝕋.extendZero f s) (𝕋.extendZero (u N) s) ≤ ε / 3 := by
        rw [extendZero_of_mem _ _ hs, extendZero_of_mem _ _ hs, dist_comm]
        exact hN N le_rfl ⟨s, hs⟩
      have h2 : dist (𝕋.extendZero (u N) s) (𝕋.extendZero (u N) t) < ε / 3 := hδ_bound hs hst
      have h3 : dist (𝕋.extendZero (u N) t) (𝕋.extendZero f t) ≤ ε / 3 := by
        rw [extendZero_of_mem _ _ ht.1, extendZero_of_mem _ _ ht.1]
        exact hN N le_rfl ⟨t, ht.1⟩
      calc dist (𝕋.extendZero f s) (𝕋.extendZero f t)
          ≤ dist (𝕋.extendZero f s) (𝕋.extendZero (u N) s) +
              dist (𝕋.extendZero (u N) s) (𝕋.extendZero f t) := dist_triangle _ _ _
        _ ≤ dist (𝕋.extendZero f s) (𝕋.extendZero (u N) s) +
              (dist (𝕋.extendZero (u N) s) (𝕋.extendZero (u N) t) +
                dist (𝕋.extendZero (u N) t) (𝕋.extendZero f t)) :=
              add_le_add le_rfl (dist_triangle _ _ _)
        _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add_of_le_of_lt h1 (add_lt_add_of_lt_of_le h2 h3)
        _ = ε := by ring
    · have hcauchy : CauchySeq (fun n ↦ Classical.choose ((u n).isRdContinuous.2 t ht)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        let lm := Classical.choose ((u m).isRdContinuous.2 t ht)
        let ln := Classical.choose ((u n).isRdContinuous.2 t ht)
        have hlm := Classical.choose_spec ((u m).isRdContinuous.2 t ht)
        have hln := Classical.choose_spec ((u n).isRdContinuous.2 t ht)
        obtain ⟨δ1, hδ1, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlm (ε / 6) (by positivity)
        obtain ⟨δ2, hδ2, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp hln (ε / 6) (by positivity)
        obtain ⟨s, hs, hst_lo, hst_hi⟩ :=
          (isLeftDense_iff_forall_exists.mp ht).2 (min δ1 δ2) (lt_min hδ1 hδ2)
        have hs' : s ∈ (𝕋 : Set ℝ) ∩ Set.Iio t := ⟨hs, hst_hi⟩
        have hs_dist : dist s t < min δ1 δ2 := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hst_hi), neg_sub]
          linarith
        have d1 : dist lm (𝕋.extendZero (u m) s) < ε / 6 := by
          rw [dist_comm]
          exact h1 hs' (lt_of_lt_of_le hs_dist (min_le_left _ _))
        have d2 : dist (𝕋.extendZero (u n) s) ln < ε / 6 :=
          h2 hs' (lt_of_lt_of_le hs_dist (min_le_right _ _))
        have d3 : dist (𝕋.extendZero (u m) s) (𝕋.extendZero (u n) s) ≤ 2 * (ε / 3) := by
          rw [extendZero_of_mem _ _ hs, extendZero_of_mem _ _ hs]
          exact ((dist_triangle _ (f ⟨s, hs⟩) _).trans
            (add_le_add (hN m hm ⟨s, hs⟩)
              (dist_comm (f ⟨s, hs⟩) (u n ⟨s, hs⟩) ▸ hN n hn ⟨s, hs⟩))).trans_eq (by ring)
        calc dist lm ln
            ≤ dist lm (𝕋.extendZero (u m) s) + dist (𝕋.extendZero (u m) s) ln :=
              dist_triangle _ _ _
          _ ≤ dist lm (𝕋.extendZero (u m) s) +
                (dist (𝕋.extendZero (u m) s) (𝕋.extendZero (u n) s) +
                  dist (𝕋.extendZero (u n) s) ln) :=
              add_le_add le_rfl (dist_triangle _ _ _)
          _ < ε / 6 + (2 * (ε / 3) + ε / 6) :=
              add_lt_add d1 (add_lt_add_of_le_of_lt d3 d2)
          _ = ε := by ring
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
      refine ⟨l, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N1, hN1⟩ := hunif (ε / 3) (by positivity)
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hl (ε / 3) (by positivity)
      let N := max N1 N2
      have hlN := Classical.choose_spec ((u N).isRdContinuous.2 t ht)
      obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlN (ε / 3) (by positivity)
      refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
      have d1 : dist (𝕋.extendZero f s) (𝕋.extendZero (u N) s) ≤ ε / 3 := by
        rw [extendZero_of_mem _ _ hs.1, extendZero_of_mem _ _ hs.1, dist_comm]
        exact hN1 N (le_max_left _ _) ⟨s, hs.1⟩
      have d2 : dist (𝕋.extendZero (u N) s) (Classical.choose ((u N).isRdContinuous.2 t ht)) <
          ε / 3 := hδ_bound hs hdist
      have d3 : dist (Classical.choose ((u N).isRdContinuous.2 t ht)) l < ε / 3 :=
        hN2 N (le_max_right _ _)
      calc dist (𝕋.extendZero f s) l
          ≤ dist (𝕋.extendZero f s) (𝕋.extendZero (u N) s) +
              dist (𝕋.extendZero (u N) s) l := dist_triangle _ _ _
        _ ≤ dist (𝕋.extendZero f s) (𝕋.extendZero (u N) s) +
              (dist (𝕋.extendZero (u N) s) (Classical.choose ((u N).isRdContinuous.2 t ht)) +
                dist (Classical.choose ((u N).isRdContinuous.2 t ht)) l) :=
              add_le_add le_rfl (dist_triangle _ _ _)
        _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add_of_le_of_lt d1 (add_lt_add d2 d3)
        _ = ε := by ring
  let limit : BoundedRdContinuous 𝕋 Y := ⟨f, hrd, hbdd⟩
  refine ⟨limit, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm']
  refine (norm_le_of_forall_apply_le fun t ↦ ?_).trans_lt (half_lt_self hε)
  rw [sub_apply]
  exact (dist_eq_norm ((u n) t) (limit t) ▸ (hN n hn t : dist ((u n) t) (f t) ≤ ε / 2))

end BoundedRdContinuous

end BoundedRdContinuous

end TimeScale
