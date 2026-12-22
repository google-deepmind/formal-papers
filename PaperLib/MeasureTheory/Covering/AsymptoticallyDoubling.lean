module

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import PaperLib.MeasureTheory.Covering.LocalDoublingDensity
public import PaperLib.MeasureTheory.Covering.ScaleLoci
public import PaperLib.MeasureTheory.Geometric.MetricDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Covering.HausdorffDensity

/-!
# Asymptotically Doubling Measures, Closed Decompositions, and Lebesgue Density

Builds on `MeasureTheory.IsAsymptoticallyDoubling` from
`PaperLib.MeasureTheory.Geometric.MetricDensity` and the semicontinuity / Borel scale-locus
theory in `PaperLib.MeasureTheory.Covering.ScaleLoci` to establish:

- Unconditional pointwise characterization of `limsup μ(closedBall x (2*r)) / μ(closedBall x r) < ⊤`
  and the locally-finite conull-support bridge to `IsAsymptoticallyDoubling`.
- Bridges from `IsDoublingMeasureWith`, `IsDoublingMeasure`, `IsUnifLocDoublingMeasure`,
  `IsLocallyDoublingOn`, `IsAhlforsRegularUpTo`, `IsUnifLocAhlforsRegularOn`, pointwise
  `s`-density along `(2r)^s`, and finite Hausdorff-measure restrictions `μH[s].restrict E`.
- Automatic separability of `μ.support` for Borel measures finite on closed balls, and the
  monotone countable closed locally doubling decomposition `doublingDecomposition`.
- Quantitative local covering number bounds (`≤ M^4`, `≤ M^{4k}`, `≤ M^{4 ⌈-log₂ ε⌉₊}`).
- Closed-ball Lebesgue density theorem for arbitrary (possibly non-measurable) sets `S ⊆ X`
  (without separability or inner-regularity hypotheses on `X`), dual zero-density and indicator
  forms, necessity of conull support, and separating concrete witnesses on `ℝ`.

## Main declarations

- **Characterizations and bridges**: `MeasureTheory.limsup_closedBall_div_lt_top_iff`,
  `MeasureTheory.isAsymptoticallyDoubling_iff_ae_exists`,
  `MeasureTheory.IsAsymptoticallyDoubling.measure_compl_support`,
  `MeasureTheory.isAsymptoticallyDoubling_iff_ae_limsup_closedBall_div_lt_top`,
  `MeasureTheory.isAsymptoticallyDoubling_zero`, `MeasureTheory.IsAsymptoticallyDoubling.smul`,
  `MeasureTheory.IsDoublingMeasureWith.isAsymptoticallyDoubling`,
  `MeasureTheory.IsDoublingMeasure.isAsymptoticallyDoubling`,
  `MeasureTheory.IsUnifLocDoublingMeasure.isAsymptoticallyDoubling`,
  `MeasureTheory.IsLocallyDoublingOn.isAsymptoticallyDoubling`,
  `MeasureTheory.IsAhlforsRegularUpTo.isAsymptoticallyDoubling`,
  `MeasureTheory.IsUnifLocAhlforsRegularOn.isAsymptoticallyDoubling`,
  `MeasureTheory.isAsymptoticallyDoubling_of_ae_density_bounds`,
  `MeasureTheory.ae_limsup_hausdorffMeasure_restrict_closedBall_div_le_one`,
  `MeasureTheory.isAsymptoticallyDoubling_hausdorffMeasure_restrict`.
- **Support and decomposition**: `MeasureTheory.separableSpace_support_of_finite_closedBall`,
  `MeasureTheory.doublingDecomposition` (`_def`, `mem_`, `isClosed_`, `monotone_`,
  `measure_closedBall_bounds_of_mem_`, `measure_support_diff_iUnion_`, `measure_compl_iUnion_`).
- **Covering bounds**: `MeasureTheory.one_le_of_local_doubling_on`,
  `MeasureTheory.exists_finset_cover_closedBall_half`,
  `MeasureTheory.exists_finset_cover_closedBall_two_pow`,
  `MeasureTheory.exists_finset_cover_closedBall_mul`.
- **Lebesgue density and witnesses**: `MeasureTheory.ae_tendsto_closedBall_density`,
  `MeasureTheory.ae_tendsto_closedBall_density_restrict`,
  `MeasureTheory.ae_tendsto_closedBall_density_zero`,
  `MeasureTheory.ae_tendsto_closedBall_density_indicator`,
  `MeasureTheory.ae_tendsto_closedBall_density_of_separableSpace`,
  `MeasureTheory.ae_tendsto_closedBall_density_of_innerRegular`,
  `MeasureTheory.measure_compl_support_eq_zero_of_ae_tendsto_closedBall_div`,
  `MeasureTheory.isAsymptoticallyDoubling_volume_real`,
  `MeasureTheory.ae_tendsto_closedBall_density_volume_real`,
  `MeasureTheory.isAsymptoticallyDoubling_dirac`,
  `MeasureTheory.factorialAtomicMeasureReal` (`_def`, `isFiniteMeasure_`,
  `isAsymptoticallyDoubling_`, `not_isLocallyDoublingOn_`, `not_isUnifLocDoublingMeasure_`,
  `not_isDoublingMeasure_`),
  `MeasureTheory.exists_isAsymptoticallyDoubling_not_locallyDoubling_real`.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Pointwise Characterizations and Bridges -/

section CharacterizationsAndBridges

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma ofReal_two_mul_rpow_ne {r s : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (2 * r) ^ s ≠ 0 ∧ ENNReal.ofReal (2 * r) ^ s ≠ ⊤ :=
  have h2r : 0 < ENNReal.ofReal (2 * r) := ENNReal.ofReal_pos.mpr (by linarith)
  ⟨(ENNReal.rpow_pos h2r ENNReal.ofReal_ne_top).ne',
    ENNReal.rpow_ne_top_of_ne_zero h2r.ne' ENNReal.ofReal_ne_top⟩

private lemma measure_le_mul_of_div_le_of_one_le {a b : ℝ≥0∞} {M : ℝ≥0} (hM : 1 ≤ M)
    (h : a / b ≤ (M : ℝ≥0∞)) : a ≤ (M : ℝ≥0∞) * b := by
  rcases eq_or_ne b 0 with rfl | hb0
  · by_contra ha
    have ha0 : a ≠ 0 := fun h0 ↦ ha (by simp [h0])
    rw [ENNReal.div_zero ha0] at h; exact not_lt_of_ge h ENNReal.coe_lt_top
  rcases eq_or_ne b ⊤ with rfl | hbtop
  · simp [ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le hM).ne')]
  exact (ENNReal.div_le_iff hb0 hbtop).mp h

/-- Pointwise small-scale equivalence between finiteness of the asymptotic closed-ball doubling
ratio at `x` and existence of local doubling parameters `(M, R)`. -/
theorem limsup_closedBall_div_lt_top_iff (μ : Measure X) (x : X) :
    Filter.limsup (fun r : ℝ ↦ μ (closedBall x (2 * r)) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) < ⊤ ↔
      ∃ (M : ℝ≥0) (R : ℝ), 0 < R ∧ ∀ r ∈ Ioo (0 : ℝ) R,
        μ (closedBall x (2 * r)) ≤ (M : ℝ≥0∞) * μ (closedBall x r) := by
  constructor
  · intro hlt
    let L := Filter.limsup (fun r : ℝ ↦ μ (closedBall x (2 * r)) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ))
    let M : ℝ≥0 := max 1 (L.toNNReal + 1)
    have hLM : L < (M : ℝ≥0∞) := lt_of_lt_of_le (by
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal hlt.ne, ENNReal.coe_one]
      exact ENNReal.lt_add_right hlt.ne one_ne_zero) (ENNReal.coe_le_coe.mpr (le_max_right _ _))
    dsimp only [L] at hLM; rw [Filter.limsup_eq] at hLM
    obtain ⟨a, ha, haM⟩ := sInf_lt_iff.mp hLM
    obtain ⟨R, hR, hIoo⟩ :=
      (mem_nhdsGT_iff_exists_Ioo_subset' zero_lt_one).mp (ha.mono fun _ hr ↦ hr.trans haM.le)
    exact ⟨M, R, hR, fun r hr ↦ measure_le_mul_of_div_le_of_one_le (le_max_left _ _) (hIoo hr)⟩
  · rintro ⟨M, R, hR, hbound⟩
    have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        μ (closedBall x (2 * r)) / μ (closedBall x r) ≤ (M : ℝ≥0∞) := by
      filter_upwards [Ioo_mem_nhdsGT hR] with r hr using ENNReal.div_le_of_le_mul (hbound r hr)
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt ENNReal.coe_lt_top

/-- Almost-everywhere closed-ball local-parameter characterization of `IsAsymptoticallyDoubling`. -/
theorem isAsymptoticallyDoubling_iff_ae_exists {μ : Measure X} :
    IsAsymptoticallyDoubling μ ↔
      ∀ᵐ x ∂μ, (∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < μ (closedBall x r) ∧ μ (closedBall x r) < ⊤) ∧
        ∃ (M : ℝ≥0) (R : ℝ), 0 < R ∧ ∀ r ∈ Ioo (0 : ℝ) R,
          μ (closedBall x (2 * r)) ≤ (M : ℝ≥0∞) * μ (closedBall x r) := by
  rw [isAsymptoticallyDoubling_iff_closedBall]
  exact eventually_congr <| Eventually.of_forall fun x ↦
    and_congr_right fun _ ↦ limsup_closedBall_div_lt_top_iff μ x

/-- Every asymptotically doubling measure has conull topological support: `μ μ.supportᶜ = 0`. -/
theorem IsAsymptoticallyDoubling.measure_compl_support {μ : Measure X}
    (hμ : IsAsymptoticallyDoubling μ) : μ μ.supportᶜ = 0 := by
  rw [← mem_ae_iff]; filter_upwards [hμ] with x ⟨hpos, _⟩
  rw [Measure.mem_support_iff_forall]; intro U hU
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp isOpen_interior x (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨r, hr_pos, hr_Ioo⟩ := (hpos.and (Ioo_mem_nhdsGT hδ)).exists
  exact hr_pos.1.trans_le (measure_mono ((ball_subset_ball hr_Ioo.2.le).trans
    (hδU.trans interior_subset)))

/-- **Locally finite conull-support bridge**: for any locally finite measure with `μ μ.supportᶜ = 0`
(for example, whenever `X` is separable), `IsAsymptoticallyDoubling μ` is equivalent to the
unguarded closed-ball condition
`∀ᵐ x ∂μ, limsup (fun r ↦ μ (closedBall x (2 * r)) / μ (closedBall x r)) (𝓝[>] 0) < ⊤`. -/
theorem isAsymptoticallyDoubling_iff_ae_limsup_closedBall_div_lt_top {μ : Measure X}
    [IsLocallyFiniteMeasure μ] (hsupp : μ μ.supportᶜ = 0) :
    IsAsymptoticallyDoubling μ ↔
      ∀ᵐ x ∂μ, Filter.limsup
        (fun r : ℝ ↦ μ (closedBall x (2 * r)) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) < ⊤ := by
  rw [isAsymptoticallyDoubling_iff_closedBall]
  refine ⟨fun h ↦ h.mono fun _ hx ↦ hx.2, fun h ↦ ?_⟩
  filter_upwards [h, mem_ae_iff.mpr hsupp] with x hx_lim hx_supp
  refine ⟨?_, hx_lim⟩
  obtain ⟨U, hxU, hU_open, hU_fin⟩ := Measure.exists_isOpen_measure_lt_top μ x
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU_open x hxU
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r hr
  refine ⟨((Measure.mem_support_iff_forall x).mp hx_supp _
      (ball_mem_nhds x hr.1)).trans_le (measure_mono ball_subset_closedBall),
    (measure_mono ((closedBall_subset_ball (by linarith [hr.2])).trans hδU)).trans_lt hU_fin⟩

/-- Separable-space specialization of
`isAsymptoticallyDoubling_iff_ae_limsup_closedBall_div_lt_top`. -/
theorem isAsymptoticallyDoubling_iff_ae_limsup_closedBall_div_lt_top_of_separableSpace
    [SeparableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ] :
    IsAsymptoticallyDoubling μ ↔
      ∀ᵐ x ∂μ, Filter.limsup
        (fun r : ℝ ↦ μ (closedBall x (2 * r)) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) < ⊤ :=
  isAsymptoticallyDoubling_iff_ae_limsup_closedBall_div_lt_top Measure.measure_compl_support

/-- The zero measure on any pseudometric space is asymptotically doubling. -/
theorem isAsymptoticallyDoubling_zero : IsAsymptoticallyDoubling (0 : Measure X) := by
  simp [isAsymptoticallyDoubling_iff]

/-- Scalar stability of `IsAsymptoticallyDoubling` under `(c : ℝ≥0∞) • μ`. -/
theorem IsAsymptoticallyDoubling.smul {μ : Measure X} (hμ : IsAsymptoticallyDoubling μ)
    (c : ℝ≥0) : IsAsymptoticallyDoubling ((c : ℝ≥0∞) • μ) := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
  rw [isAsymptoticallyDoubling_iff_ae_exists, ae_iff] at hμ ⊢
  rw [smul_apply, smul_eq_mul, mul_eq_zero]
  refine Or.inr (measure_mono_null (t := {x | ¬ ((∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      0 < μ (closedBall x r) ∧ μ (closedBall x r) < ⊤) ∧
      ∃ (M : ℝ≥0) (R : ℝ), 0 < R ∧ ∀ r ∈ Ioo (0 : ℝ) R,
        μ (closedBall x (2 * r)) ≤ (M : ℝ≥0∞) * μ (closedBall x r))}) (fun x hx hgood ↦ ?_) hμ)
  obtain ⟨hpos, M, R, hR, hb⟩ := hgood
  refine hx ⟨hpos.mono fun r ⟨h1, h2⟩ ↦ ?_, M, R, hR, fun r hr ↦ ?_⟩
  · simp only [smul_apply, smul_eq_mul]
    exact ⟨ENNReal.mul_pos hc0 h1.ne', ENNReal.mul_lt_top ENNReal.coe_lt_top h2⟩
  · simp only [smul_apply, smul_eq_mul]
    exact (mul_le_mul_right (hb r hr) _).trans_eq (mul_left_comm _ _ _)

/-- Every locally finite globally doubling measure with conull support is asymptotically
doubling. -/
theorem IsDoublingMeasureWith.isAsymptoticallyDoubling {C : ℝ≥0} {μ : Measure X}
    [IsLocallyFiniteMeasure μ] (h : IsDoublingMeasureWith C μ) (hsupp : μ μ.supportᶜ = 0) :
    IsAsymptoticallyDoubling μ :=
  (isAsymptoticallyDoubling_iff_ae_limsup_closedBall_div_lt_top hsupp).mpr <|
    Eventually.of_forall fun x ↦
      (limsup_closedBall_div_lt_top_iff μ x).mpr ⟨C, 1, zero_lt_one, fun _ hr ↦ h x hr.1⟩

/-- Every locally finite globally doubling measure with conull support is asymptotically
doubling. -/
theorem IsDoublingMeasure.isAsymptoticallyDoubling (μ : Measure X) [IsDoublingMeasure μ]
    [IsLocallyFiniteMeasure μ] (hsupp : μ μ.supportᶜ = 0) : IsAsymptoticallyDoubling μ :=
  (isDoublingMeasureWith_doublingMeasureConstant μ).isAsymptoticallyDoubling hsupp

/-- Every locally finite uniformly locally doubling measure with conull support is asymptotically
doubling. -/
theorem IsUnifLocDoublingMeasure.isAsymptoticallyDoubling (μ : Measure X)
    [IsUnifLocDoublingMeasure μ] [IsLocallyFiniteMeasure μ] (hsupp : μ μ.supportᶜ = 0) :
    IsAsymptoticallyDoubling μ :=
  (isAsymptoticallyDoubling_iff_ae_limsup_closedBall_div_lt_top hsupp).mpr <|
    Eventually.of_forall fun x ↦ (limsup_closedBall_div_lt_top_iff μ x).mpr
      ⟨IsUnifLocDoublingMeasure.scalingConstantOf μ 2, IsUnifLocDoublingMeasure.scalingScaleOf μ 2,
        IsUnifLocDoublingMeasure.scalingScaleOf_pos μ 2, fun _ hr ↦
          IsUnifLocDoublingMeasure.measure_mul_le_scalingConstantOf_mul μ ⟨by norm_num, le_rfl⟩
            hr.2.le⟩

/-- Any locally finite measure with conull support that is locally doubling on a conull set `K`
(`μ Kᶜ = 0`) is asymptotically doubling. -/
theorem IsLocallyDoublingOn.isAsymptoticallyDoubling {μ : Measure X} [IsLocallyFiniteMeasure μ]
    {K : Set X} (h : IsLocallyDoublingOn μ K) (hK : μ Kᶜ = 0) (hsupp : μ μ.supportᶜ = 0) :
    IsAsymptoticallyDoubling μ := by
  rw [isAsymptoticallyDoubling_iff_ae_limsup_closedBall_div_lt_top hsupp]
  obtain ⟨C, hC, hdoub⟩ := h
  filter_upwards [mem_ae_iff.mpr hK] with x hx
  rw [limsup_closedBall_div_lt_top_iff]; obtain ⟨r₀, hr₀, hball⟩ := hdoub x hx
  refine ⟨Real.toNNReal (C ^ 2), r₀ / 2, half_pos hr₀, fun r hr ↦ ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (sq_nonneg C)]
  calc μ (closedBall x (2 * r)) ≤ ENNReal.ofReal C * μ (ball x (2 * r)) :=
        (measure_mono (closedBall_subset_ball (by linarith [hr.1]))).trans
          (hball (2 * r) (by linarith [hr.1]) (by linarith [hr.2]))
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal C * μ (closedBall x r)) :=
        mul_le_mul_right ((hball r hr.1 (by linarith [hr.2])).trans
          (mul_le_mul_right (measure_mono ball_subset_closedBall) _)) _
    _ = ENNReal.ofReal (C ^ 2) * μ (closedBall x r) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, sq]

/-- Any measure Ahlfors `(s, c₁, c₂)`-regular on conull `K` up to `R₀ > 0` is asymptotically
doubling (without extra local-finiteness or support hypotheses). -/
theorem IsAhlforsRegularUpTo.isAsymptoticallyDoubling {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    {K : Set X} (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K) (hK : μ Kᶜ = 0) :
    IsAsymptoticallyDoubling μ := by
  obtain ⟨R, -, hR_pos, hR_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp h.R₀_pos
  have hR : 0 < R := ENNReal.ofReal_pos.mp hR_pos
  have h_inter : ∀ A : Set X, μ (K ∩ A) = μ A := fun A ↦ by
    refine le_antisymm (measure_mono inter_subset_right) ?_
    have hsub : A ⊆ (K ∩ A) ∪ Kᶜ := fun y hy ↦ (em (y ∈ K)).elim (fun h ↦ Or.inl ⟨h, hy⟩) Or.inr
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hK, add_zero]))
  rw [isAsymptoticallyDoubling_iff_ae_exists]; filter_upwards [mem_ae_iff.mpr hK] with x hx
  have hbounds : ∀ r ∈ Ioo (0 : ℝ) R, ENNReal.ofReal (c₁ * r ^ s) ≤ μ (closedBall x r) ∧
      μ (closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ s) := fun r hr ↦ by
    rw [← h_inter]
    exact ⟨h.le_measure_inter_closedBall hx hr.1
        ((ENNReal.ofReal_le_ofReal hr.2.le).trans_lt hR_lt),
      h.measure_inter_closedBall_le hx hr.1 ((ENNReal.ofReal_le_ofReal hr.2.le).trans_lt hR_lt)⟩
  refine ⟨eventually_of_mem (Ioo_mem_nhdsGT hR) fun r hr ↦
    ⟨(ENNReal.ofReal_pos.mpr (mul_pos h.c₁_pos (Real.rpow_pos_of_pos hr.1 s))).trans_le
      (hbounds r hr).1, (hbounds r hr).2.trans_lt ENNReal.ofReal_lt_top⟩,
    Real.toNNReal (2 ^ s * c₂ / c₁), R / 2, half_pos hR, fun r hr ↦ ?_⟩
  have hM_nn : 0 ≤ 2 ^ s * c₂ / c₁ :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two s) h.c₂_pos.le) h.c₁_pos.le
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hM_nn]
  have halg : c₂ * (2 * r) ^ s = (2 ^ s * c₂ / c₁) * (c₁ * r ^ s) := by
    rw [Real.mul_rpow zero_le_two hr.1.le]; have hc₁ := h.c₁_pos.ne'; field_simp [hc₁]
  calc μ (closedBall x (2 * r)) ≤ ENNReal.ofReal (c₂ * (2 * r) ^ s) :=
        (hbounds (2 * r) ⟨by linarith [hr.1], by linarith [hr.2]⟩).2
    _ = ENNReal.ofReal (2 ^ s * c₂ / c₁) * ENNReal.ofReal (c₁ * r ^ s) := by
        rw [halg, ENNReal.ofReal_mul hM_nn]
    _ ≤ ENNReal.ofReal (2 ^ s * c₂ / c₁) * μ (closedBall x r) :=
        mul_le_mul_right (hbounds r ⟨hr.1, hr.2.trans (half_lt_self hR)⟩).1 _

/-- Any measure uniformly locally Ahlfors `s`-regular on conull `K` is asymptotically doubling. -/
theorem IsUnifLocAhlforsRegularOn.isAsymptoticallyDoubling {μ : Measure X} {s : ℝ} {K : Set X}
    (h : IsUnifLocAhlforsRegularOn μ s K) (hK : μ Kᶜ = 0) : IsAsymptoticallyDoubling μ := by
  obtain ⟨_, _, _, hreg⟩ := isUnifLocAhlforsRegularOn_iff.mp h
  exact hreg.isAsymptoticallyDoubling hK

/-- **Pointwise `s`-density bridge**: positive lower `s`-density and finite upper `s`-density
`μ`-a.e. along closed balls (normalized by `(2r)^s`) imply `IsAsymptoticallyDoubling μ`. -/
theorem isAsymptoticallyDoubling_of_ae_density_bounds {μ : Measure X} (s : ℝ)
    (hlow : ∀ᵐ x ∂μ, 0 < Filter.liminf
      (fun r : ℝ ↦ μ (closedBall x r) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] (0 : ℝ)))
    (hup : ∀ᵐ x ∂μ, Filter.limsup
      (fun r : ℝ ↦ μ (closedBall x r) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] (0 : ℝ)) < ⊤) :
    IsAsymptoticallyDoubling μ := by
  refine isAsymptoticallyDoubling_of_ae_density (α := s) ?_
  have h2s0 : ENNReal.ofReal 2 ^ s ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr zero_lt_two) ENNReal.ofReal_ne_top).ne'
  have h2stop : ENNReal.ofReal 2 ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr zero_lt_two).ne' ENNReal.ofReal_ne_top
  filter_upwards [hlow, hup] with x hx_low hx_up
  have hscale : (fun r : ℝ ↦ μ (closedBall x r) / ENNReal.ofReal r ^ s) =ᶠ[𝓝[>] (0 : ℝ)]
      fun r : ℝ ↦ ENNReal.ofReal 2 ^ s * (μ (closedBall x r) / ENNReal.ofReal (2 * r) ^ s) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [ENNReal.ofReal_mul zero_le_two,
      ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
        (ENNReal.ofReal_pos.mpr hr).ne',
      ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ h2s0 h2stop]
  rw [lowerBallDensity_eq_closedBall, upperBallDensity_eq_closedBall, liminf_congr hscale,
    limsup_congr hscale, ENNReal.liminf_const_mul_of_ne_top h2stop,
    ENNReal.limsup_const_mul_of_ne_top h2stop]
  exact ⟨ENNReal.mul_pos h2s0 hx_low.ne', ENNReal.mul_lt_top h2stop.lt_top hx_up⟩

/-- Upper `s`-density bound `≤ 1` a.e. for finite `s`-dimensional Hausdorff-measure restrictions. -/
theorem ae_limsup_hausdorffMeasure_restrict_closedBall_div_le_one
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s : ℝ} (hs : 0 ≤ s)
    {E : Set Y} (hE : μH[s] E < ⊤) :
    ∀ᵐ x ∂(μH[s].restrict E), Filter.limsup
      (fun r : ℝ ↦ (μH[s].restrict E) (closedBall x r) / ENNReal.ofReal (2 * r) ^ s)
      (𝓝[>] (0 : ℝ)) ≤ 1 := by
  let ν : Measure Y := μH[s].restrict E
  have : IsFiniteMeasure ν := ⟨by simpa [ν, Measure.restrict_apply_univ] using hE⟩
  let E' := toMeasurable μH[s] E; have hE'_lt : μH[s] E' < ⊤ := by rwa [measure_toMeasurable]
  have hν_compl : ν E'ᶜ = 0 := by
    rw [Measure.restrict_apply (measurableSet_toMeasurable μH[s] E).compl]
    have hdisj : E'ᶜ ∩ E = ∅ :=
      eq_empty_of_subset_empty fun _ h ↦ h.1 (subset_toMeasurable μH[s] E h.2)
    rw [hdisj, measure_empty]
  let A : ℕ → Set Y := fun n ↦ {x : Y | ENNReal.ofReal (1 + (n + 1 : ℝ)⁻¹) ≤
    Filter.limsup (fun r : ℝ ↦ ν (closedBall x r) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] (0 : ℝ))}
  have hA_null : ∀ n : ℕ, ν (A n) = 0 := fun n ↦ by
    let c : ℝ≥0∞ := ENNReal.ofReal (1 + (2 * (n : ℝ) + 2)⁻¹)
    have hc_gt : 1 < c := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by linarith [show (0 : ℝ) < (2 * (n : ℝ) + 2)⁻¹ by positivity])
    let B : Set Y := A n ∩ E'
    have hB_freq : ∀ x ∈ B, ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        c * ENNReal.ofReal (2 * r) ^ s ≤ ν (closedBall x r) := fun x hx ↦ by
      have h1 : c < ENNReal.ofReal (1 + (n + 1 : ℝ)⁻¹) := by
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
        rw [show 2 * (n : ℝ) + 2 = 2 * ((n : ℝ) + 1) by ring]
        linarith [inv_strictAnti₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)
          (by linarith : (n : ℝ) + 1 < 2 * ((n : ℝ) + 1))]
      have hfreq : ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
          c ≤ ν (closedBall x r) / ENNReal.ofReal (2 * r) ^ s := by
        by_contra hnot; rw [Filter.not_frequently] at hnot
        exact not_lt_of_ge (Filter.limsup_le_of_le (by isBoundedDefault)
          (hnot.mono fun _ h ↦ (lt_of_not_ge h).le)) (h1.trans_le hx.1)
      refine (hfreq.and_eventually self_mem_nhdsWithin).mono fun r ⟨hr, hrpos⟩ ↦ ?_
      obtain ⟨h0, htop⟩ := ofReal_two_mul_rpow_ne (s := s) hrpos
      exact (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop)).mp hr
    have _ := hs
    have hdom := Measure.mul_hausdorffMeasure_le_measure ν hB_freq
    have hν_le_H : ν B ≤ μH[s] B := Measure.restrict_le_self B
    have hH_zero : μH[s] B = 0 := by
      by_contra hB0
      have hlt := (ENNReal.mul_lt_mul_iff_left hB0
        ((measure_mono inter_subset_right).trans_lt hE'_lt).ne).mpr hc_gt
      rw [one_mul] at hlt; exact not_lt_of_ge (hdom.trans hν_le_H) hlt
    have hνB0 : ν B = 0 := le_antisymm (hν_le_H.trans_eq hH_zero) zero_le
    refine le_antisymm ((measure_mono fun x hx ↦
      (em (x ∈ E')).elim (fun hxE' ↦ Or.inl ⟨hx, hxE'⟩) Or.inr).trans
      ((measure_union_le B E'ᶜ).trans (by rw [hνB0, hν_compl, add_zero]))) zero_le
  have hae : ∀ᵐ x ∂ν, ∀ n : ℕ, x ∉ A n := by
    rw [ae_iff]; convert measure_iUnion_null hA_null using 2; ext x; simp
  filter_upwards [hae] with x hx
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_; by_contra hlt; push Not at hlt
  rcases eq_or_ne b ⊤ with rfl | hbtop; · exact not_top_lt hlt
  have hb_real : 1 < b.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono hbtop hb
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hb_real)
  refine hx n (le_of_lt (lt_trans ?_ hlt)); rw [← ENNReal.ofReal_toReal hbtop]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hb_real)).mpr
    (by simpa [one_div] using add_lt_of_lt_sub_left hn)

/-- Finite Hausdorff-measure restriction `μH[s].restrict E` with positive lower `s`-density a.e. is
asymptotically doubling. -/
theorem isAsymptoticallyDoubling_hausdorffMeasure_restrict
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s : ℝ} (hs : 0 ≤ s)
    {E : Set Y} (hE : μH[s] E < ⊤)
    (hlow : ∀ᵐ x ∂(μH[s].restrict E), 0 < Filter.liminf
      (fun r : ℝ ↦ (μH[s].restrict E) (closedBall x r) / ENNReal.ofReal (2 * r) ^ s)
      (𝓝[>] (0 : ℝ))) :
    IsAsymptoticallyDoubling (μH[s].restrict E) :=
  isAsymptoticallyDoubling_of_ae_density_bounds s hlow <|
    (ae_limsup_hausdorffMeasure_restrict_closedBall_div_le_one hs hE).mono fun _ h ↦
      h.trans_lt ENNReal.one_lt_top

end CharacterizationsAndBridges

/-! ### 2. Separability of the Support and Closed Decompositions -/

section SupportAndDecomposition

variable {X : Type*}

private lemma exists_maximal_pairwise (K : Set X) {R : X → X → Prop}
    (hRs : Std.Symm R) (hRir : Std.Irrefl R) :
    ∃ S ⊆ K, S.Pairwise R ∧ ∀ x ∈ K, ∃ y ∈ S, ¬ R x y := by
  obtain ⟨S, ⟨hSK, hSsep⟩, hmax⟩ := zorn_subset {S : Set X | S ⊆ K ∧ S.Pairwise R}
    fun C hCP hCchain ↦ ⟨⋃₀ C, ⟨sUnion_subset fun T hTC ↦ (hCP hTC).1, fun y hy z hz hyz ↦ by
      obtain ⟨T₁, hT₁C, hyT₁⟩ := mem_sUnion.mp hy; obtain ⟨T₂, hT₂C, hzT₂⟩ := mem_sUnion.mp hz
      rcases hCchain.total hT₁C hT₂C with h12 | h21
      · exact (hCP hT₂C).2 (h12 hyT₁) hzT₂ hyz
      · exact (hCP hT₁C).2 hyT₁ (h21 hzT₂) hyz⟩, fun _ hTC ↦ subset_sUnion_of_mem hTC⟩
  refine ⟨S, hSK, hSsep, fun x hx ↦ ?_⟩; by_contra! hfar
  have hxS : x ∈ S := hmax ⟨insert_subset hx hSK, hSsep.insert fun y hy _ ↦
    ⟨hfar y hy, hRs.symm _ _ (hfar y hy)⟩⟩ (subset_insert x S) (mem_insert x S)
  exact hRir.irrefl x (hfar x hxS)

variable [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Separability of the support**: if an opens-measurable measure `μ` on a pseudometric space `X`
is finite on all closed balls, then `μ.support` is separable. -/
theorem separableSpace_support_of_finite_closedBall [OpensMeasurableSpace X] (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) : SeparableSpace (↥μ.support) := by
  rcases μ.support.eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
  · have : IsEmpty (↥μ.support) := ⟨fun ⟨x, hx⟩ ↦ by rw [hemp] at hx; exact hx⟩
    exact ⟨⟨∅, countable_empty, fun x ↦ this.elim x⟩⟩
  have hex : ∀ p : ℕ × ℕ, ∃ S ⊆ μ.support ∩ closedBall x₀ ((p.1 : ℝ) + 1),
      S.Pairwise (fun y z ↦ ((p.2 : ℝ) + 1)⁻¹ ≤ dist y z) ∧
      ∀ x ∈ μ.support ∩ closedBall x₀ ((p.1 : ℝ) + 1), ∃ y ∈ S, dist x y < ((p.2 : ℝ) + 1)⁻¹ :=
    fun ⟨N, k⟩ ↦ by
      obtain ⟨S, hSK, hSsep, hSmax⟩ := exists_maximal_pairwise
        (μ.support ∩ closedBall x₀ ((N : ℝ) + 1)) (R := fun y z ↦ ((k : ℝ) + 1)⁻¹ ≤ dist y z)
        ⟨fun y z (h : ((k : ℝ) + 1)⁻¹ ≤ dist y z) ↦ by rwa [dist_comm]⟩
        ⟨fun x (h : ((k : ℝ) + 1)⁻¹ ≤ dist x x) ↦
          not_lt_of_ge (by rwa [dist_self] at h) (by positivity)⟩
      exact ⟨S, hSK, hSsep, fun x hx ↦ let ⟨y, hy, hnot⟩ := hSmax x hx; ⟨y, hy, lt_of_not_ge hnot⟩⟩
  choose S hSK hSsep hSdense using hex
  have hS_cnt : ∀ p : ℕ × ℕ, (S p).Countable := fun ⟨N, k⟩ ↦ by
    let ε : ℝ := ((k : ℝ) + 1)⁻¹; have hε : 0 < ε := by positivity
    have hdisj : Pairwise (Disjoint on fun y : S (N, k) ↦ ball (y : X) (ε / 2)) :=
      fun y z hyz ↦ disjoint_left.mpr fun w hwy hwz ↦ by
        rw [mem_ball] at hwy hwz; have hsep :=
            hSsep (N, k) y.property z.property (Subtype.coe_ne_coe.mpr hyz)
        have htri := dist_triangle (y : X) w (z : X); rw [dist_comm (y : X) w] at htri; linarith
    have hfin_u : μ (⋃ y : S (N, k), ball (y : X) (ε / 2)) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (iUnion_subset fun y z hz ↦ by
        rw [mem_ball] at hz; have hyx₀ := mem_closedBall.mp (hSK (N, k) y.property).2
        rw [mem_closedBall]; linarith [dist_triangle z (y : X) x₀]))
        (hfin x₀ ((N : ℝ) + 1 + ε))).ne
    have hcnt := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
      (fun _ ↦ isOpen_ball.measurableSet) hdisj hfin_u
    have hall : {y : S (N, k) | 0 < μ (ball (y : X) (ε / 2))} = univ :=
      eq_univ_of_forall fun y ↦ (Measure.mem_support_iff_forall (y : X)).mp
        (hSK (N, k) y.property).1 _ (ball_mem_nhds (y : X) (half_pos hε))
    rw [hall] at hcnt; exact Set.countable_coe_iff.mp (countable_univ_iff.mp hcnt)
  refine ⟨⟨(Subtype.val : ↥μ.support → X) ⁻¹' (⋃ p : ℕ × ℕ, S p),
    (countable_iUnion hS_cnt).preimage Subtype.coe_injective, ?_⟩⟩
  rw [dense_iff_closure_eq]
  refine eq_univ_iff_forall.mpr fun x ↦ Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (dist (x : X) x₀); obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨y, hyS, hxy⟩ := hSdense (N, k) (x : X) ⟨x.property, mem_closedBall.mpr (by linarith)⟩
  exact ⟨⟨y, (hSK (N, k) hyS).1⟩, mem_iUnion.mpr ⟨(N, k), hyS⟩,
    hxy.trans (by simpa [one_div] using hk)⟩

/-- The `m`-th closed locally doubling piece `μ.support ∩ localDoublingLocus μ (m+1) (m+1)⁻¹`. -/
noncomputable def doublingDecomposition (μ : Measure X) (m : ℕ) : Set X :=
  μ.support ∩ localDoublingLocus μ (m + 1 : ℕ) ((m : ℝ) + 1)⁻¹

/-- Definitional unfolding of `MeasureTheory.doublingDecomposition`. -/
theorem doublingDecomposition_def (μ : Measure X) (m : ℕ) :
    doublingDecomposition μ m = μ.support ∩ localDoublingLocus μ (m + 1 : ℕ) ((m : ℝ) + 1)⁻¹ := rfl

/-- Membership characterization for `MeasureTheory.doublingDecomposition`. -/
@[simp, grind =]
theorem mem_doublingDecomposition {μ : Measure X} {m : ℕ} {x : X} :
    x ∈ doublingDecomposition μ m ↔
      x ∈ μ.support ∧ ∀ r ∈ Ioo (0 : ℝ) ((m : ℝ) + 1)⁻¹,
        μ (closedBall x (2 * r)) ≤ ((m + 1 : ℕ) : ℝ≥0∞) * μ (closedBall x r) := Iff.rfl

/-- Each piece `doublingDecomposition μ m` is closed in `X`. -/
theorem isClosed_doublingDecomposition [OpensMeasurableSpace X] (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) (m : ℕ) :
    IsClosed (doublingDecomposition μ m) :=
  Measure.isClosed_support.inter
    (isClosed_localDoublingLocus μ hfin (fun _ _ ↦ measurableSet_closedBall) _ _)

/-- The sequence `doublingDecomposition μ` is monotone increasing in `m : ℕ`. -/
theorem monotone_doublingDecomposition (μ : Measure X) : Monotone (doublingDecomposition μ) := by
  intro m n hmn x ⟨hx_supp, hx_loc⟩; refine ⟨hx_supp, fun r hr ↦ ?_⟩
  have hrad : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
    inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr hmn) (1 : ℝ))
  have hconst : ((m + 1 : ℕ) : ℝ≥0∞) ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.add_le_add_right hmn 1
  exact (hx_loc r ⟨hr.1, hr.2.trans_le hrad⟩).trans (mul_le_mul_left hconst _)

/-- Positivity, uniform local doubling, and finiteness on `doublingDecomposition μ m`. -/
theorem measure_closedBall_bounds_of_mem_doublingDecomposition (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) {m : ℕ} {x : X}
    (hx : x ∈ doublingDecomposition μ m) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) ((m : ℝ) + 1)⁻¹) :
    0 < μ (closedBall x (2 * r)) ∧
      μ (closedBall x (2 * r)) ≤ ((m + 1 : ℕ) : ℝ≥0∞) * μ (closedBall x r) ∧
      μ (closedBall x r) < ⊤ :=
  ⟨((Measure.mem_support_iff_forall x).mp hx.1 _
    (ball_mem_nhds x (by linarith [hr.1]))).trans_le (measure_mono ball_subset_closedBall),
    hx.2 r hr, hfin x r⟩

/-- Exhaustion of `μ.support` up to a `μ`-null set by `⋃ m, doublingDecomposition μ m`. -/
theorem measure_support_diff_iUnion_doublingDecomposition {μ : Measure X}
    (hμ : IsAsymptoticallyDoubling μ) :
    μ (μ.support \ ⋃ m : ℕ, doublingDecomposition μ m) = 0 := by
  have hμ' : ∀ᵐ x ∂μ, ∃ (M : ℝ≥0) (R : ℝ), 0 < R ∧ ∀ r ∈ Ioo (0 : ℝ) R,
      μ (closedBall x (2 * r)) ≤ (M : ℝ≥0∞) * μ (closedBall x r) :=
    (isAsymptoticallyDoubling_iff_ae_exists.mp hμ).mono fun _ h ↦ h.2
  rw [ae_iff] at hμ'
  refine measure_mono_null (t := {x | ¬ ∃ (M : ℝ≥0) (R : ℝ), 0 < R ∧ ∀ r ∈ Ioo (0 : ℝ) R,
      μ (closedBall x (2 * r)) ≤ (M : ℝ≥0∞) * μ (closedBall x r)}) (fun x hx hmem ↦ ?_) hμ'
  obtain ⟨M, R, hR, hbound⟩ := hmem
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge M; obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt hR
  let m := max m₁ m₂; refine hx.2 (mem_iUnion.mpr ⟨m, hx.1, fun r hr ↦ ?_⟩)
  have hle : ((m : ℝ) + 1)⁻¹ ≤ ((m₂ : ℝ) + 1)⁻¹ :=
    inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr (le_max_right m₁ m₂)) (1 : ℝ))
  have hM_le : (M : ℝ≥0∞) ≤ ((m + 1 : ℕ) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr (hm₁.trans (by exact_mod_cast (le_max_left m₁ m₂).trans (Nat.le_succ m)))
  exact (hbound r ⟨hr.1, hr.2.trans (hle.trans_lt (by simpa [one_div] using hm₂))⟩).trans
    (mul_le_mul_left hM_le _)

/-- Full-space exhaustion up to a `μ`-null set for every asymptotically doubling measure. -/
theorem measure_compl_iUnion_doublingDecomposition {μ : Measure X}
    (hμ : IsAsymptoticallyDoubling μ) :
    μ (⋃ m : ℕ, doublingDecomposition μ m)ᶜ = 0 := by
  have hsub : (⋃ m : ℕ, doublingDecomposition μ m)ᶜ ⊆
      (μ.support \ ⋃ m : ℕ, doublingDecomposition μ m) ∪ μ.supportᶜ := fun x hx ↦
    (em (x ∈ μ.support)).elim (fun hxs ↦ Or.inl ⟨hxs, hx⟩) Or.inr
  exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (by rw [measure_support_diff_iUnion_doublingDecomposition hμ, hμ.measure_compl_support,
      add_zero]))) zero_le

end SupportAndDecomposition

/-! ### 3. Local Doubling Covering Number Bounds -/

section CoveringBounds

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Positivity and finiteness of local doubling on `Y` force `1 ≤ M`. -/
theorem one_le_of_local_doubling_on {μ : Measure X} {Y : Set X} {M : ℝ≥0} {R : ℝ} {x : X}
    (hx : x ∈ Y) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) R)
    (hY : ∀ y ∈ Y, ∀ t ∈ Ioo (0 : ℝ) R,
      0 < μ (closedBall y (2 * t)) ∧ μ (closedBall y (2 * t)) ≤ (M : ℝ≥0∞) * μ (closedBall y t) ∧
        μ (closedBall y t) < ⊤) : (1 : ℝ≥0) ≤ M := by
  obtain ⟨hpos, hle, hfin⟩ := hY x hx r hr
  have hpos_r : 0 < μ (closedBall x r) := by
    by_contra h0; rw [nonpos_iff_eq_zero.mp (le_of_not_gt h0), mul_zero] at hle
    exact not_lt_of_ge hle hpos
  have h1M : (1 : ℝ≥0∞) * μ (closedBall x r) ≤ (M : ℝ≥0∞) * μ (closedBall x r) := by
    rw [one_mul]; exact (measure_mono (closedBall_subset_closedBall (by linarith [hr.1]))).trans hle
  exact ENNReal.coe_le_coe.mp ((ENNReal.mul_le_mul_iff_left hpos_r.ne' hfin.ne).mp h1M)

/-- **Single dyadic covering step**: `closedBall x r ∩ Y` (`x ∈ Y`, `r ∈ (0, R)`) is covered by at
most `M ^ 4` closed balls of radius `r / 2` centered in `closedBall x r ∩ Y`. -/
theorem exists_finset_cover_closedBall_half {μ : Measure X}
    (hmeas : ∀ (y : X) (t : ℝ), MeasurableSet (closedBall y t))
    {Y : Set X} {M : ℝ≥0} {R : ℝ}
    (hY : ∀ y ∈ Y, ∀ t ∈ Ioo (0 : ℝ) R,
      0 < μ (closedBall y (2 * t)) ∧ μ (closedBall y (2 * t)) ≤ (M : ℝ≥0∞) * μ (closedBall y t) ∧
        μ (closedBall y t) < ⊤)
    {x : X} (hx : x ∈ Y) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) R) :
    ∃ S : Finset X, (S : Set X) ⊆ closedBall x r ∩ Y ∧ (S.card : ℝ) ≤ (M : ℝ) ^ 4 ∧
      closedBall x r ∩ Y ⊆ ⋃ y ∈ S, closedBall y (r / 2) := by
  classical
  obtain ⟨S₀, hS₀K, hS₀sep, hS₀max⟩ := exists_maximal_pairwise (closedBall x r ∩ Y)
    (R := fun y z ↦ r / 2 < dist y z)
    ⟨fun y z (h : r / 2 < dist y z) ↦ by rwa [dist_comm]⟩
    ⟨fun z (h : r / 2 < dist z z) ↦ not_le_of_gt (by rwa [dist_self] at h) (half_pos hr.1).le⟩
  have h_card : ∀ F : Finset X, (F : Set X) ⊆ S₀ → (F.card : ℝ) ≤ (M : ℝ) ^ 4 := fun F hFS₀ ↦ by
    have hdisj : (F : Set X).PairwiseDisjoint (fun y ↦ closedBall y (r / 4)) :=
      fun y hy z hz hyz ↦ disjoint_left.mpr fun w hwy hwz ↦ by
        rw [mem_closedBall] at hwy hwz; have hgt := hS₀sep (hFS₀ hy) (hFS₀ hz) hyz
        have htri := dist_triangle y w z; rw [dist_comm y w] at htri; linarith
    have hsub_2r : (⋃ y ∈ F, closedBall y (r / 4)) ⊆ closedBall x (2 * r) :=
      iUnion₂_subset fun y hy z hz ↦ by
        rw [mem_closedBall] at hz ⊢; have hyx := mem_closedBall.mp (hS₀K (hFS₀ hy)).1
        linarith [dist_triangle z y x, hr.1]
    have hvol_y : ∀ y ∈ F, μ (closedBall x (2 * r)) ≤ ((M : ℝ≥0∞) ^ 4) * μ (closedBall y (r / 4)) :=
      fun y hy ↦ by
      have hyY := (hS₀K (hFS₀ hy)).2; have hyx := mem_closedBall.mp (hS₀K (hFS₀ hy)).1
      have hsub_yx : closedBall x r ⊆ closedBall y (2 * r) := fun z hz ↦ by
        rw [mem_closedBall] at hz ⊢
        have htri := dist_triangle z x y; rw [dist_comm x y] at htri; linarith
      have h4 := (hY y hyY (r / 2) ⟨half_pos hr.1, (half_lt_self hr.1).trans hr.2⟩).2.1
      have h5 := (hY y hyY (r / 4)
        ⟨by linarith [hr.1], (by linarith [hr.1] : r / 4 < r).trans hr.2⟩).2.1
      rw [show 2 * (r / 2) = r by ring] at h4; rw [show 2 * (r / 4) = r / 2 by ring] at h5
      calc μ (closedBall x (2 * r)) ≤ (M : ℝ≥0∞) * μ (closedBall y (2 * r)) :=
            (hY x hx r hr).2.1.trans (mul_le_mul_right (measure_mono hsub_yx) _)
        _ ≤ (M : ℝ≥0∞) * ((M : ℝ≥0∞) * μ (closedBall y r)) := mul_le_mul_right (hY y hyY r hr).2.1 _
        _ ≤ (M : ℝ≥0∞) * ((M : ℝ≥0∞) * ((M : ℝ≥0∞) * ((M : ℝ≥0∞) * μ (closedBall y (r / 4))))) :=
            mul_le_mul_right (mul_le_mul_right (h4.trans (mul_le_mul_right h5 _)) _) _
        _ = (M : ℝ≥0∞) ^ 4 * μ (closedBall y (r / 4)) := by ring
    have hmul_le : (F.card : ℝ≥0∞) * μ (closedBall x (2 * r)) ≤
        ((M : ℝ≥0∞) ^ 4) * μ (closedBall x (2 * r)) :=
      calc (F.card : ℝ≥0∞) * μ (closedBall x (2 * r))
          = ∑ _y ∈ F, μ (closedBall x (2 * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ F, (M : ℝ≥0∞) ^ 4 * μ (closedBall y (r / 4)) := Finset.sum_le_sum hvol_y
        _ = (M : ℝ≥0∞) ^ 4 * μ (⋃ y ∈ F, closedBall y (r / 4)) := by
            rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun y _ ↦ hmeas y _]
        _ ≤ (M : ℝ≥0∞) ^ 4 * μ (closedBall x (2 * r)) := mul_le_mul_right (measure_mono hsub_2r) _
    have h2r_top : μ (closedBall x (2 * r)) < ⊤ :=
      (hY x hx r hr).2.1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hY x hx r hr).2.2)
    have hcard_enn := (ENNReal.mul_le_mul_iff_left (hY x hx r hr).1.ne' h2r_top.ne).mp hmul_le
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_pow, ENNReal.coe_le_coe] at hcard_enn
    exact_mod_cast hcard_enn
  have hS₀_fin : S₀.Finite := by
    by_contra hinf
    obtain ⟨F, hFS₀, hFcard⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (Nat.floor ((M : ℝ) ^ 4) + 1)
    exact not_lt_of_ge (h_card F hFS₀) (by rw [hFcard]; push_cast; exact Nat.lt_floor_add_one _)
  refine ⟨hS₀_fin.toFinset, (Set.Finite.coe_toFinset hS₀_fin).symm ▸ hS₀K, h_card _ (by simp),
    fun w hw ↦ ?_⟩
  obtain ⟨y, hy, hnot⟩ := hS₀max w hw
  exact mem_iUnion₂.mpr ⟨y, hS₀_fin.mem_toFinset.mpr hy, le_of_not_gt hnot⟩

/-- **Iterated dyadic covering bound**: `closedBall x r ∩ Y` (`x ∈ Y`, `r ∈ (0, R)`) is covered by
at most `M ^ (4 * k)` closed balls of radius `2⁻¹ ^ k * r` centered in `closedBall x r ∩ Y`. -/
theorem exists_finset_cover_closedBall_two_pow {μ : Measure X}
    (hmeas : ∀ (y : X) (t : ℝ), MeasurableSet (closedBall y t))
    {Y : Set X} {M : ℝ≥0} {R : ℝ}
    (hY : ∀ y ∈ Y, ∀ t ∈ Ioo (0 : ℝ) R,
      0 < μ (closedBall y (2 * t)) ∧ μ (closedBall y (2 * t)) ≤ (M : ℝ≥0∞) * μ (closedBall y t) ∧
        μ (closedBall y t) < ⊤)
    {x : X} (hx : x ∈ Y) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) R) (k : ℕ) :
    ∃ S : Finset X, (S : Set X) ⊆ closedBall x r ∩ Y ∧ (S.card : ℝ) ≤ (M : ℝ) ^ (4 * k) ∧
      closedBall x r ∩ Y ⊆ ⋃ y ∈ S, closedBall y ((2 : ℝ)⁻¹ ^ k * r) := by
  classical
  let Y' : Set X := closedBall x r ∩ Y
  have hY' : ∀ y ∈ Y', ∀ t ∈ Ioo (0 : ℝ) R,
      0 < μ (closedBall y (2 * t)) ∧ μ (closedBall y (2 * t)) ≤ (M : ℝ≥0∞) * μ (closedBall y t) ∧
        μ (closedBall y t) < ⊤ := fun y hy t ht ↦ hY y hy.2 t ht
  induction k with
  | zero => exact ⟨{x}, by simp [hx, hr.1.le], by simp, fun z hz ↦ by simpa using hz.1⟩
  | succ m ih =>
    obtain ⟨S, hSY', hScard, hScov⟩ := ih
    have hm_rad : (2 : ℝ)⁻¹ ^ m * r ∈ Ioo (0 : ℝ) R :=
      ⟨mul_pos (pow_pos (by positivity) m) hr.1,
        (mul_le_of_le_one_left hr.1.le (pow_le_one₀ (by positivity) (by norm_num))).trans_lt hr.2⟩
    choose T hTY' hTcard hTcov using fun y : S ↦
      exists_finset_cover_closedBall_half hmeas hY' (hSY' y.property) hm_rad
    refine ⟨S.attach.biUnion T, fun z hz ↦ ?_, ?_, fun z hz ↦ ?_⟩
    · rw [Finset.coe_biUnion, mem_iUnion₂] at hz; obtain ⟨y, _, hzT⟩ := hz; exact (hTY' y hzT).2
    · calc ((S.attach.biUnion T).card : ℝ)
          ≤ ∑ y ∈ S.attach, ((T y).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ (S.card : ℝ) * (M : ℝ) ^ 4 := by
            simpa using Finset.sum_le_sum fun y (_ : y ∈ S.attach) ↦ hTcard y
        _ ≤ (M : ℝ) ^ (4 * m) * (M : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hScard (by positivity)
        _ = (M : ℝ) ^ (4 * (m + 1)) := by rw [← pow_add]; ring_nf
    · obtain ⟨y, hyS, hyz⟩ := mem_iUnion₂.mp (hScov hz)
      obtain ⟨w, hwT, hzw⟩ := mem_iUnion₂.mp (hTcov ⟨y, hyS⟩ ⟨hyz, hz⟩)
      refine mem_iUnion₂.mpr ⟨w, Finset.mem_biUnion.mpr ⟨⟨y, hyS⟩, Finset.mem_attach _ _, hwT⟩, ?_⟩
      rwa [show (2 : ℝ)⁻¹ ^ (m + 1) * r = ((2 : ℝ)⁻¹ ^ m * r) / 2 by rw [pow_succ]; ring]

/-- **Arbitrary relative-scale covering bound**: for every `ε ∈ (0, 1]`, `closedBall x r ∩ Y`
(`x ∈ Y`, `r ∈ (0, R)`) is covered by at most `M ^ (4 * ⌈-log₂ ε⌉₊) ≤ M ^ (4 * (1 - log₂ ε))`
closed balls of radius `ε * r` centered in `closedBall x r ∩ Y`. -/
theorem exists_finset_cover_closedBall_mul {μ : Measure X}
    (hmeas : ∀ (y : X) (t : ℝ), MeasurableSet (closedBall y t))
    {Y : Set X} {M : ℝ≥0} {R : ℝ}
    (hY : ∀ y ∈ Y, ∀ t ∈ Ioo (0 : ℝ) R,
      0 < μ (closedBall y (2 * t)) ∧ μ (closedBall y (2 * t)) ≤ (M : ℝ≥0∞) * μ (closedBall y t) ∧
        μ (closedBall y t) < ⊤)
    {x : X} (hx : x ∈ Y) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) R)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ∃ S : Finset X, (S : Set X) ⊆ closedBall x r ∩ Y ∧
      (S.card : ℝ) ≤ (M : ℝ) ^ (4 * ⌈-Real.logb 2 ε⌉₊) ∧
      (M : ℝ) ^ (4 * ⌈-Real.logb 2 ε⌉₊) ≤ (M : ℝ) ^ (4 * (1 - Real.logb 2 ε)) ∧
      closedBall x r ∩ Y ⊆ ⋃ y ∈ S, closedBall y (ε * r) := by
  let k : ℕ := ⌈-Real.logb 2 ε⌉₊
  obtain ⟨S, hSY, hScard, hScov⟩ := exists_finset_cover_closedBall_two_pow hmeas hY hx hr k
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast one_le_of_local_doubling_on hx hr hY
  have hk_ge : -Real.logb 2 ε ≤ k := Nat.le_ceil _
  have hk_lt : (k : ℝ) < -Real.logb 2 ε + 1 :=
    Nat.ceil_lt_add_one (neg_nonneg.mpr (Real.logb_nonpos one_lt_two hε.1.le hε.2))
  have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ ε := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq
      (Real.rpow_logb zero_lt_two one_lt_two.ne' hε.1)
  have hcard_rpow : (M : ℝ) ^ (4 * k) ≤ (M : ℝ) ^ (4 * (1 - Real.logb 2 ε)) := by
    rw [← Real.rpow_natCast]; push_cast; exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  exact ⟨S, hSY, hScard, hcard_rpow, hScov.trans (iUnion₂_subset fun y hy z hz ↦
    mem_iUnion₂.mpr ⟨y, hy, closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right hpow_le hr.1.le) hz⟩)⟩

end CoveringBounds

/-! ### 4. Lebesgue Density Theorem -/

section LebesgueDensity

private lemma sigmaFinite_of_compl_support_null {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) (hsupp : μ μ.supportᶜ = 0) :
    SigmaFinite μ := by
  rcases μ.support.eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp (by simpa [hemp] using hsupp)
    subst hμ0; infer_instance
  refine ⟨⟨{
    set := fun n ↦ if n = 0 then μ.supportᶜ else closedBall x₀ n
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by split_ifs <;> [simp [hsupp]; exact hfin x₀ n]
    spanning := by
      ext y; simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hy : y ∈ μ.support
      · obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
        exact ⟨n + 1, by simp [mem_closedBall]; linarith⟩
      · exact ⟨0, by simp [hy]⟩ }⟩⟩

private lemma closedBall_density_compl_sub {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) {T : Set X}
    (hT : MeasurableSet T) {x : X} (hx_supp : x ∈ μ.support) {L : ℝ≥0∞}
    (hL : Filter.Tendsto (fun r : ℝ ↦ μ (Tᶜ ∩ closedBall x r) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Filter.Tendsto (fun r : ℝ ↦ μ (T ∩ closedBall x r) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - L)) := by
  refine (ENNReal.Tendsto.sub tendsto_const_nhds hL (Or.inl ENNReal.one_ne_top)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
  have hpos_r : μ (closedBall x r) ≠ 0 :=
    (((Measure.mem_support_iff_forall x).mp hx_supp _ (ball_mem_nhds x hr0)).trans_le
      (measure_mono ball_subset_closedBall)).ne'
  have hsum : μ (T ∩ closedBall x r) / μ (closedBall x r) +
      μ (Tᶜ ∩ closedBall x r) / μ (closedBall x r) = 1 := by
    rw [← ENNReal.add_div,
      show μ (T ∩ closedBall x r) + μ (Tᶜ ∩ closedBall x r) = μ (closedBall x r) by
        simpa [inter_comm, sdiff_eq_compl_inter] using measure_inter_add_sdiff (closedBall x r) hT,
      ENNReal.div_self hpos_r (hfin x r).ne]
  have hle1 : μ (Tᶜ ∩ closedBall x r) / μ (closedBall x r) ≤ 1 :=
    ENNReal.div_le_of_le_mul (by rw [one_mul]; exact measure_mono inter_subset_right)
  exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hle1) hsum).symm

private lemma ae_tendsto_closedBall_density_borel_separable {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    (hμ : IsAsymptoticallyDoubling μ) (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤)
    {T : Set X} (hT : MeasurableSet T) :
    ∀ᵐ x ∂μ, x ∈ T → Filter.Tendsto (fun r : ℝ ↦ μ (T ∩ closedBall x r) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  rcases isEmpty_or_nonempty X with hEmpty | hne; · exact Eventually.of_forall fun x ↦ hEmpty.elim x
  let x₀ : X := hne.some
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one, hfin x 1⟩⟩
  let T_N : ℕ → Set X := fun N ↦ T ∩ ball x₀ ((N : ℝ) + 1)
  have hT_N_meas : ∀ N, MeasurableSet (T_N N) := fun N ↦ hT.inter isOpen_ball.measurableSet
  have hT_N_fin : ∀ N, μ (T_N N) ≠ ⊤ := fun N ↦
    ((measure_mono (inter_subset_right.trans ball_subset_closedBall)).trans_lt (hfin x₀ _)).ne
  let E : ℕ → ℕ → ℕ → Set X := fun N m k ↦
    {x : X | x ∈ T_N N ∩ doublingDecomposition μ m ∧ ∃ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * μ (closedBall x r) ≤ μ ((T_N N)ᶜ ∩ closedBall x r)}
  have hE_null : ∀ N m k : ℕ, μ (E N m k) = 0 := fun N m k ↦ by
    have hk0 : ENNReal.ofReal ((k : ℝ) + 1)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hmul_zero : ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * μ (E N m k) = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le; rw [zero_add]
      obtain ⟨U, hTU, hU_open, hμU⟩ :=
        (T_N N).exists_isOpen_lt_add (hT_N_fin N) (ENNReal.coe_ne_zero.mpr hε.ne')
      have hU_sdiff : μ (U \ T_N N) ≤ ε :=
        (measure_sdiff_lt_of_lt_add (hT_N_meas N).nullMeasurableSet hTU (hT_N_fin N) hμU).le
      let C : ℝ≥0 := ((m + 1 : ℕ) ^ 2 : ℕ)
      let t : Set (X × ℝ) := {p : X × ℝ | 0 < p.2 ∧ closedBall p.1 p.2 ⊆ U ∧
        μ (closedBall p.1 (3 * p.2)) ≤ (C : ℝ≥0∞) * μ (closedBall p.1 p.2) ∧
        ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * μ (closedBall p.1 p.2) ≤
          μ ((T_N N)ᶜ ∩ closedBall p.1 p.2)}
      have hf : ∀ x ∈ E N m k, ∀ δ₀ > (0 : ℝ), ∃ p ∈ t, p.2 ≤ δ₀ ∧ p.1 = x :=
        fun x hx δ₀ hδ₀ ↦ by
        obtain ⟨η, hη, hηU⟩ := Metric.isOpen_iff.mp hU_open x (hTU hx.1.1)
        let r₀ : ℝ := min δ₀ (min (η / 2) (((m : ℝ) + 1)⁻¹ / 2))
        have hr₀ : 0 < r₀ := lt_min hδ₀ (lt_min (half_pos hη) (half_pos (by positivity)))
        obtain ⟨r, hfreq, hrIoo⟩ := (hx.2.and_eventually (Ioo_mem_nhdsGT hr₀)).exists
        have hrm_half : r < ((m : ℝ) + 1)⁻¹ / 2 :=
          hrIoo.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have h1 := hx.1.2.2 (2 * r) ⟨by linarith [hrIoo.1], by linarith⟩
        have h2 := hx.1.2.2 r ⟨hrIoo.1, by linarith [show 0 < ((m : ℝ) + 1)⁻¹ / 2 by positivity]⟩
        refine ⟨(x, r), ⟨hrIoo.1, (closedBall_subset_ball (lt_of_le_of_lt
          (hrIoo.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
          (half_lt_self hη))).trans hηU, ?_, hfreq⟩, hrIoo.2.le.trans (min_le_left _ _), rfl⟩
        calc μ (closedBall x (3 * r)) ≤ ((m + 1 : ℕ) : ℝ≥0∞) * μ (closedBall x (2 * r)) :=
              (measure_mono (closedBall_subset_closedBall (by linarith [hrIoo.1]))).trans h1
          _ ≤ (C : ℝ≥0∞) * μ (closedBall x r) := by
              simpa [C, sq, mul_assoc] using mul_le_mul_right h2 ((m + 1 : ℕ) : ℝ≥0∞)
      obtain ⟨u, hut, hu_cnt, hu_disj, hu_cov⟩ :=
        Vitali.exists_disjoint_covering_ae μ (E N m k) t (fun _ ↦ C) Prod.snd Prod.fst
          (fun p ↦ closedBall p.1 p.2) (fun _ _ ↦ Subset.rfl) (fun p hp ↦ hp.2.2.1)
          (fun p hp ↦ ⟨p.1, ball_subset_interior_closedBall (mem_ball_self hp.1)⟩)
          (fun _ _ ↦ isClosed_closedBall) hf
      have : Countable u := hu_cnt.to_subtype
      calc ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * μ (E N m k)
          ≤ ENNReal.ofReal ((k : ℝ) + 1)⁻¹ *
              (μ (E N m k \ ⋃ p ∈ u, closedBall p.1 p.2) + μ (⋃ p ∈ u, closedBall p.1 p.2)) := by
            gcongr; exact (measure_mono (subset_sdiff_union _ _)).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * ∑' p : u, μ (closedBall p.val.1 p.val.2) := by
            rw [hu_cov, zero_add]; gcongr; exact measure_biUnion_le μ hu_cnt _
        _ = ∑' p : u, ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * μ (closedBall p.val.1 p.val.2) :=
            ENNReal.tsum_mul_left.symm
        _ ≤ ∑' p : u, μ ((T_N N)ᶜ ∩ closedBall p.val.1 p.val.2) :=
            tsum_le_tsum fun p ↦ (hut p.property).2.2.2
        _ = μ (⋃ p ∈ u, (T_N N)ᶜ ∩ closedBall p.1 p.2) :=
            (measure_biUnion hu_cnt (hu_disj.mono fun _ ↦ inter_subset_right)
              fun _ _ ↦ (hT_N_meas N).compl.inter isClosed_closedBall.measurableSet).symm
        _ ≤ μ (U \ T_N N) :=
            measure_mono (iUnion₂_subset fun p hp _ hy ↦ ⟨(hut hp).2.1 hy.2, hy.1⟩)
        _ ≤ ε := hU_sdiff
    exact (mul_eq_zero.mp hmul_zero).resolve_left hk0
  have hae_notE : ∀ᵐ x ∂μ, x ∉ ⋃ p : ℕ × ℕ × ℕ, E p.1 p.2.1 p.2.2 := by
    rw [ae_iff]; convert measure_iUnion_null (fun p : ℕ × ℕ × ℕ ↦ hE_null p.1 p.2.1 p.2.2) using 2
    ext x; simp
  filter_upwards [mem_ae_iff.mpr (measure_compl_iUnion_doublingDecomposition hμ),
    hae_notE] with x hx1 hx2 hxT
  obtain ⟨m, hxm⟩ := mem_iUnion.mp hx1; obtain ⟨N, hN⟩ := exists_nat_gt (dist x x₀)
  have hxTN : x ∈ T_N N := ⟨hxT, mem_ball.mpr (by linarith)⟩
  have hx_compl_tend : Filter.Tendsto
      (fun r : ℝ ↦ μ (Tᶜ ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    have hnot : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        μ ((T_N N)ᶜ ∩ closedBall x r) < ENNReal.ofReal ((k : ℝ) + 1)⁻¹ * μ (closedBall x r) := by
      have h : x ∉ E N m k := fun hE ↦ hx2 (mem_iUnion.mpr ⟨(N, m, k), hE⟩)
      simpa only [E, mem_ofPred_eq, mem_inter_iff, hxTN, hxm, and_self, true_and,
        Filter.not_frequently, not_le] using h
    have hball_sub : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), closedBall x r ⊆ ball x₀ ((N : ℝ) + 1) :=
      (eventually_closedBall_subset (isOpen_ball.mem_nhds
        (mem_ball.mpr (by linarith)))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hnot, hball_sub] with r hkr hrball
    have hinter_eq : Tᶜ ∩ closedBall x r = (T_N N)ᶜ ∩ closedBall x r := by
      ext y; simp only [T_N, mem_inter_iff, mem_compl_iff]
      exact ⟨fun ⟨hyT, hyb⟩ ↦ ⟨fun hy ↦ hyT hy.1, hyb⟩,
        fun ⟨hyTN, hyb⟩ ↦ ⟨fun hyT ↦ hyTN ⟨hyT, hrball hyb⟩, hyb⟩⟩
    rw [hinter_eq]
    have hk1 : ENNReal.ofReal ((k : ℝ) + 1)⁻¹ = ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]; push_cast; rfl
    exact (ENNReal.div_le_of_le_mul hkr.le).trans
      (hk1 ▸ (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ k)).trans hk.le)
  simpa only [tsub_zero] using closedBall_density_compl_sub hfin hT hxm.1 hx_compl_tend

private lemma ae_tendsto_closedBall_density_borel {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : IsAsymptoticallyDoubling μ)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) {T : Set X} (hT : MeasurableSet T) :
    ∀ᵐ x ∂μ, x ∈ T → Filter.Tendsto (fun r : ℝ ↦ μ (T ∩ closedBall x r) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hsupp : μ μ.supportᶜ = 0 := hμ.measure_compl_support
  let Y : Set X := μ.support
  have hY_emb : MeasurableEmbedding (Subtype.val : Y → X) :=
    MeasurableEmbedding.subtypeVal Measure.isClosed_support.measurableSet
  let ν : Measure Y := μ.comap (Subtype.val : Y → X)
  have : SeparableSpace Y := separableSpace_support_of_finite_closedBall μ hfin
  have hμ_inter_Y : ∀ A : Set X, μ (A ∩ Y) = μ A := fun A ↦ by
    refine le_antisymm (measure_mono inter_subset_left) ?_
    have hsub : A ⊆ (A ∩ Y) ∪ Yᶜ := fun z hz ↦
      (em (z ∈ Y)).elim (fun hzY ↦ Or.inl ⟨hz, hzY⟩) Or.inr
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hsupp, add_zero]))
  have hν_pre : ∀ {A : Set X}, MeasurableSet A → ν ((Subtype.val : Y → X) ⁻¹' A) = μ A :=
    fun {A} hA ↦ by
      rw [Measure.comap_apply _ Subtype.coe_injective (fun _ hs ↦ hY_emb.measurableSet_image.mpr hs)
        μ (measurable_subtypeVal hA), Subtype.image_preimage_coe, inter_comm, hμ_inter_Y]
  have hν_ball : ∀ (y : Y) (r : ℝ), ν (closedBall y r) = μ (closedBall (y : X) r) := fun y r ↦ by
    have : closedBall y r = (Subtype.val : Y → X) ⁻¹' closedBall (y : X) r := by
      ext z; simp [mem_closedBall, Subtype.dist_eq]
    rw [this, hν_pre isClosed_closedBall.measurableSet]
  have hν_inter_ball : ∀ (y : Y) (r : ℝ),
      ν (((Subtype.val : Y → X) ⁻¹' T) ∩ closedBall y r) = μ (T ∩ closedBall (y : X) r) :=
    fun y r ↦ by
      have : ((Subtype.val : Y → X) ⁻¹' T) ∩ closedBall y r =
          (Subtype.val : Y → X) ⁻¹' (T ∩ closedBall (y : X) r) := by
        ext z; simp [mem_closedBall, Subtype.dist_eq]
      rw [this, hν_pre (hT.inter isClosed_closedBall.measurableSet)]
  have hν_ad : IsAsymptoticallyDoubling ν := by
    rw [isAsymptoticallyDoubling_iff_ae_exists] at hμ ⊢
    let B : Set X := {x : X | ¬ ((∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        0 < μ (closedBall x r) ∧ μ (closedBall x r) < ⊤) ∧
      ∃ (M : ℝ≥0) (R : ℝ), 0 < R ∧ ∀ r ∈ Ioo (0 : ℝ) R,
        μ (closedBall x (2 * r)) ≤ (M : ℝ≥0∞) * μ (closedBall x r))}
    have hνN_null : ν ((Subtype.val : Y → X) ⁻¹' toMeasurable μ B) = 0 := by
      rw [hν_pre (measurableSet_toMeasurable μ B), measure_toMeasurable, ae_iff.mp hμ]
    rw [ae_iff]
    refine measure_mono_null (t := (Subtype.val : Y → X) ⁻¹' toMeasurable μ B)
      (fun y hy ↦ ?_) hνN_null
    by_contra hyN
    have hyB : (y : X) ∉ B := fun h ↦ hyN (subset_toMeasurable μ B h)
    simp only [B, mem_ofPred_eq, not_not] at hyB; obtain ⟨hpos, M, R, hR, hbound⟩ := hyB
    exact hy ⟨hpos.mono fun r hr ↦ by simpa only [hν_ball] using hr,
      M, R, hR, fun r hr ↦ by simpa only [hν_ball] using hbound r hr⟩
  have hsep := ae_tendsto_closedBall_density_borel_separable hν_ad
    (fun y t ↦ by rw [hν_ball]; exact hfin (y : X) t) (measurable_subtypeVal hT)
  let B_Y : Set Y := {y : Y | y ∈ (Subtype.val : Y → X) ⁻¹' T ∧
    ¬ Filter.Tendsto (fun r : ℝ ↦ ν (((Subtype.val : Y → X) ⁻¹' T) ∩ closedBall y r) /
        ν (closedBall y r)) (𝓝[>] (0 : ℝ)) (𝓝 1)}
  have hB_X_null : μ (Subtype.val '' B_Y) = 0 :=
    Measure.measure_image_eq_zero_of_comap_eq_zero _ μ Subtype.coe_injective
      (fun _ hs ↦ (hY_emb.measurableSet_image.mpr hs).nullMeasurableSet)
      (by simpa [B_Y, ae_iff] using hsep)
  rw [ae_iff]
  refine measure_mono_null (t := (Subtype.val '' B_Y) ∪ Yᶜ) (fun x hx ↦ ?_)
    (measure_union_null hB_X_null hsupp)
  obtain ⟨hxT, hxnt⟩ := not_imp.mp hx
  exact (em (x ∈ Y)).elim (fun hxY ↦ Or.inl ⟨⟨x, hxY⟩, ⟨hxT, fun h_tend ↦ hxnt (by
    simpa only [hν_inter_ball, hν_ball] using h_tend)⟩, rfl⟩) Or.inr

/-- **Closed-ball Lebesgue density theorem for arbitrary sets**: if `μ` is an asymptotically
doubling Borel measure finite on closed balls, then for every subset `S : Set X` (not necessarily
measurable), `μ`-almost every `x ∈ S` is a closed-ball density-`1` point of `S`. -/
theorem ae_tendsto_closedBall_density {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} (hμ : IsAsymptoticallyDoubling μ)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) (S : Set X) :
    ∀ᵐ x ∂μ, x ∈ S → Filter.Tendsto (fun r : ℝ ↦ μ (S ∩ closedBall x r) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have : SigmaFinite μ := sigmaFinite_of_compl_support_null μ hfin hμ.measure_compl_support
  have h_inter_eq : ∀ (x : X) (r : ℝ),
      μ (S ∩ closedBall x r) = μ (toMeasurable μ S ∩ closedBall x r) := fun x r ↦
    (Measure.measure_toMeasurable_inter_of_sfinite isClosed_closedBall.measurableSet S).symm
  filter_upwards [ae_tendsto_closedBall_density_borel hμ hfin
    (measurableSet_toMeasurable μ S)] with x hx hxS
  simpa only [h_inter_eq] using hx (subset_toMeasurable μ S hxS)

/-- Restriction form of `ae_tendsto_closedBall_density` for arbitrary `S : Set X`. -/
theorem ae_tendsto_closedBall_density_restrict {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : IsAsymptoticallyDoubling μ)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) (S : Set X) :
    ∀ᵐ x ∂(μ.restrict S), Filter.Tendsto (fun r : ℝ ↦ μ (S ∩ closedBall x r) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have : SigmaFinite μ := sigmaFinite_of_compl_support_null μ hfin hμ.measure_compl_support
  have h_inter_eq : ∀ (x : X) (r : ℝ),
      μ (S ∩ closedBall x r) = μ (toMeasurable μ S ∩ closedBall x r) := fun x r ↦
    (Measure.measure_toMeasurable_inter_of_sfinite isClosed_closedBall.measurableSet S).symm
  have hae_T : ∀ᵐ x ∂(μ.restrict (toMeasurable μ S)),
      Filter.Tendsto (fun r : ℝ ↦ μ (S ∩ closedBall x r) / μ (closedBall x r))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [ae_restrict_iff' (measurableSet_toMeasurable μ S)]
    filter_upwards [ae_tendsto_closedBall_density_borel hμ hfin
      (measurableSet_toMeasurable μ S)] with x hx hxT
    simpa only [h_inter_eq] using hx hxT
  exact ae_mono (Measure.restrict_mono (subset_toMeasurable μ S) le_rfl) hae_T

/-- **Dual exterior zero-density theorem** for every `μ`-null-measurable subset `S : Set X`. -/
theorem ae_tendsto_closedBall_density_zero {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} (hμ : IsAsymptoticallyDoubling μ)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) {S : Set X} (hS : NullMeasurableSet S μ) :
    ∀ᵐ x ∂μ, x ∉ S → Filter.Tendsto (fun r : ℝ ↦ μ (S ∩ closedBall x r) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨T, -, hT_meas, hTS_ae⟩ := hS.exists_measurable_superset_ae_eq
  have h_inter_eq : ∀ (x : X) (r : ℝ), μ (S ∩ closedBall x r) = μ (T ∩ closedBall x r) :=
    fun x r ↦ measure_congr (hTS_ae.symm.inter EventuallyEqSet.rfl)
  filter_upwards [ae_tendsto_closedBall_density_borel hμ hfin hT_meas.compl, hTS_ae,
    mem_ae_iff.mpr hμ.measure_compl_support] with x hx_compl hx_eq hx_supp hxS
  simpa only [h_inter_eq, tsub_self] using
    closedBall_density_compl_sub hfin hT_meas hx_supp (hx_compl fun hxT ↦ hxS (hx_eq.mp hxT))

/-- **Indicator form of the closed-ball Lebesgue density theorem** for `μ`-null-measurable `S`. -/
theorem ae_tendsto_closedBall_density_indicator {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : IsAsymptoticallyDoubling μ)
    (hfin : ∀ (y : X) (t : ℝ), μ (closedBall y t) < ⊤) {S : Set X} (hS : NullMeasurableSet S μ) :
    ∀ᵐ x ∂μ, Filter.Tendsto (fun r : ℝ ↦ μ (S ∩ closedBall x r) / μ (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 (S.indicator (1 : X → ℝ≥0∞) x)) := by
  filter_upwards [ae_tendsto_closedBall_density hμ hfin S,
    ae_tendsto_closedBall_density_zero hμ hfin hS] with x hx_in hx_out
  by_cases hxS : x ∈ S
  · simpa [Set.indicator_of_mem hxS] using hx_in hxS
  · simpa [Set.indicator_of_notMem hxS] using hx_out hxS

/-- **Necessity of conull support**: if `μ (closedBall x r) / μ (closedBall x r) → 1` `μ`-a.e.,
then `μ μ.supportᶜ = 0`. -/
theorem measure_compl_support_eq_zero_of_ae_tendsto_closedBall_div {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
    (h : ∀ᵐ x ∂μ,
      Filter.Tendsto (fun r : ℝ ↦ μ (closedBall x r) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    μ μ.supportᶜ = 0 := by
  rw [← mem_ae_iff]; filter_upwards [h] with x hx
  rw [Measure.mem_support_iff_forall]; intro U hU
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp isOpen_interior x (mem_interior_iff_mem_nhds.mpr hU)
  obtain ⟨r, hr_ne0, hr_mem⟩ := ((hx.eventually_ne one_ne_zero).and (Ioo_mem_nhdsGT hδ)).exists
  have hpos_r : 0 < μ (closedBall x r) := by
    by_contra h0; simp [nonpos_iff_eq_zero.mp (le_of_not_gt h0)] at hr_ne0
  exact hpos_r.trans_le (measure_mono ((closedBall_subset_ball hr_mem.2).trans
    (hδU.trans interior_subset)))

end LebesgueDensity

/-! ### 5. Concrete Witnesses on `ℝ` -/

section Witnesses

/-- Closed-ball Lebesgue density theorem for arbitrary `S : Set ℝ` under `volume`. -/
theorem ae_tendsto_closedBall_density_volume_real (S : Set ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ S →
      Filter.Tendsto (fun r : ℝ ↦ (volume : Measure ℝ) (S ∩ closedBall x r) /
          (volume : Measure ℝ) (closedBall x r)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  ae_tendsto_closedBall_density isAsymptoticallyDoubling_real_volume
    (fun _ _ ↦ measure_closedBall_lt_top) S

/-- Every Dirac point mass `Measure.dirac x₀` on an opens-measurable pseudometric space is
asymptotically doubling. -/
theorem isAsymptoticallyDoubling_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x₀ : X) : IsAsymptoticallyDoubling (Measure.dirac x₀) := by
  rw [isAsymptoticallyDoubling_iff_ae_exists, ae_iff]
  have hset : {x : X | ¬ ((∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < Measure.dirac x₀ (closedBall x r) ∧
      Measure.dirac x₀ (closedBall x r) < ⊤) ∧
      ∃ (M : ℝ≥0) (R : ℝ), 0 < R ∧ ∀ r ∈ Ioo (0 : ℝ) R,
        Measure.dirac x₀ (closedBall x (2 * r)) ≤
          (M : ℝ≥0∞) * Measure.dirac x₀ (closedBall x r))} = {x : X | dist x₀ x ≠ 0} := by
    ext x; simp only [mem_ofPred_eq]; constructor
    · intro h hx0; refine h ⟨eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_,
        1, 1, zero_lt_one, fun r hr ↦ ?_⟩
      · rw [Measure.dirac_apply' _ isClosed_closedBall.measurableSet,
          Set.indicator_of_mem (mem_closedBall.mpr (by linarith [hr.le])), Pi.one_apply]
        exact ⟨zero_lt_one, ENNReal.one_lt_top⟩
      · rw [Measure.dirac_apply' _ isClosed_closedBall.measurableSet,
          Measure.dirac_apply' _ isClosed_closedBall.measurableSet,
          Set.indicator_of_mem (mem_closedBall.mpr (by linarith [hr.1])),
          Set.indicator_of_mem (mem_closedBall.mpr (by linarith [hr.1]))]; simp
    · intro hne ⟨hpos, _⟩
      have hd : 0 < dist x₀ x := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
      obtain ⟨r, hr_pos, hr_lt⟩ := (hpos.and (Ioo_mem_nhdsGT hd)).exists
      have hnot : x₀ ∉ closedBall x r := by rw [mem_closedBall, not_le]; exact hr_lt.2
      rw [Measure.dirac_apply' _ isClosed_closedBall.measurableSet,
        Set.indicator_of_notMem hnot] at hr_pos
      exact lt_irrefl 0 hr_pos.1
  have hopen : IsOpen {x : X | dist x₀ x ≠ 0} :=
    isOpen_ne.preimage (continuous_const.dist continuous_id)
  rw [hset, Measure.dirac_apply' _ hopen.measurableSet, Set.indicator_of_notMem (by simp)]

/-- The finite atomic Borel measure `∑_{n ≥ 0} (n!)⁻¹ • δ_{2⁻ⁿ}` on `ℝ`. -/
noncomputable def factorialAtomicMeasureReal : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal ((n.factorial : ℝ)⁻¹) • Measure.dirac ((2 : ℝ)⁻¹ ^ n)

/-- Definitional unfolding of `MeasureTheory.factorialAtomicMeasureReal`. -/
theorem factorialAtomicMeasureReal_def :
    factorialAtomicMeasureReal = Measure.sum fun n : ℕ ↦
      ENNReal.ofReal ((n.factorial : ℝ)⁻¹) • Measure.dirac ((2 : ℝ)⁻¹ ^ n) := rfl

/-- `factorialAtomicMeasureReal` is a finite Borel measure on `ℝ`. -/
theorem isFiniteMeasure_factorialAtomicMeasureReal :
    IsFiniteMeasure factorialAtomicMeasureReal := by
  refine ⟨?_⟩
  have hw_sum : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹) := by
    simpa using Real.summable_pow_div_factorial (1 : ℝ)
  rw [factorialAtomicMeasureReal_def, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hw_sum]
  exact ENNReal.ofReal_lt_top

/-- `factorialAtomicMeasureReal` is asymptotically doubling on `ℝ`. -/
theorem isAsymptoticallyDoubling_factorialAtomicMeasureReal :
    IsAsymptoticallyDoubling factorialAtomicMeasureReal := by
  have : IsFiniteMeasure factorialAtomicMeasureReal := isFiniteMeasure_factorialAtomicMeasureReal
  rw [isAsymptoticallyDoubling_iff_ae_limsup_closedBall_div_lt_top_of_separableSpace]
  let S : Set ℝ := Set.range fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n
  have hS_meas : MeasurableSet S := (Set.countable_range _).measurableSet
  have hS_compl : factorialAtomicMeasureReal Sᶜ = 0 := by
    rw [factorialAtomicMeasureReal_def, Measure.sum_apply _ hS_meas.compl, tsum_eq_zero_iff]
    intro n; have hnot : (2 : ℝ)⁻¹ ^ n ∉ Sᶜ := fun h ↦ h ⟨n, rfl⟩
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS_meas.compl,
      Set.indicator_of_notMem hnot, mul_zero]
  have hpow_sep : ∀ (n k : ℕ), k ≠ n →
      (2 : ℝ)⁻¹ ^ (n + 1) ≤ dist ((2 : ℝ)⁻¹ ^ k) ((2 : ℝ)⁻¹ ^ n) := fun n k hkn ↦ by
    rw [Real.dist_eq]
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · have h1 : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
      have h2 : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hhalf : (2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ (k + 1) := by
        rw [pow_succ]; ring
      linarith [le_abs_self ((2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ n)]
    · have h1 : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)
      have hhalf : (2 : ℝ)⁻¹ ^ n - (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ (n + 1) := by
        rw [pow_succ]; ring
      calc (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ n - (2 : ℝ)⁻¹ ^ k := by linarith
        _ ≤ |(2 : ℝ)⁻¹ ^ k - (2 : ℝ)⁻¹ ^ n| := by rw [abs_sub_comm]; exact le_abs_self _
  have hball_eq : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → t < (2 : ℝ)⁻¹ ^ (n + 1) →
      factorialAtomicMeasureReal (closedBall ((2 : ℝ)⁻¹ ^ n) t) =
        ENNReal.ofReal ((n.factorial : ℝ)⁻¹) := fun n {t} ht0 htlt ↦ by
    rw [factorialAtomicMeasureReal_def, Measure.sum_apply _ isClosed_closedBall.measurableSet]
    refine (tsum_eq_single n fun k hkn ↦ ?_).trans ?_
    · have hnot : (2 : ℝ)⁻¹ ^ k ∉ closedBall ((2 : ℝ)⁻¹ ^ n) t := by
        rw [mem_closedBall, not_le]; exact htlt.trans_le (hpow_sep n k hkn)
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ isClosed_closedBall.measurableSet,
        Set.indicator_of_notMem hnot, mul_zero]
    · rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ isClosed_closedBall.measurableSet,
        Set.indicator_of_mem (mem_closedBall_self ht0), Pi.one_apply, mul_one]
  filter_upwards [mem_ae_iff.mpr hS_compl] with x hx; obtain ⟨n, rfl⟩ := hx
  rw [limsup_closedBall_div_lt_top_iff]
  refine ⟨1, (2 : ℝ)⁻¹ ^ (n + 2), by positivity, fun r hr ↦ ?_⟩
  have h2r_lt : 2 * r < (2 : ℝ)⁻¹ ^ (n + 1) := by
    have := hr.2; rw [pow_succ' (2 : ℝ)⁻¹ (n + 1)] at this; linarith
  rw [hball_eq n (by linarith [hr.1]) h2r_lt, hball_eq n hr.1.le (by linarith [hr.1, h2r_lt]),
    ENNReal.coe_one, one_mul]

private lemma factorial_mul_two_pow_le (n k : ℕ) :
    (n + 1).factorial * 2 ^ k ≤ (n + 1 + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (n + 1).factorial * 2 ^ (k + 1) = 2 * ((n + 1).factorial * 2 ^ k) := by ring
      _ ≤ (n + 1 + k + 1) * (n + 1 + k).factorial := Nat.mul_le_mul (by omega) ih
      _ = (n + 1 + (k + 1)).factorial := by
          rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, Nat.factorial_succ]

private lemma factorialAtomicMeasureReal_zero_ball_bounds (n : ℕ) :
    ENNReal.ofReal ((n.factorial : ℝ)⁻¹) ≤
        factorialAtomicMeasureReal (ball (0 : ℝ) (2 * ((3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n))) ∧
      factorialAtomicMeasureReal (closedBall (0 : ℝ) ((3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n)) ≤
        ENNReal.ofReal (2 * ((n + 1).factorial : ℝ)⁻¹) := by
  let w : ℕ → ℝ := fun k ↦ (k.factorial : ℝ)⁻¹; let r : ℝ := (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n
  refine ⟨?_, ?_⟩
  · rw [factorialAtomicMeasureReal_def, Measure.sum_apply _ isOpen_ball.measurableSet]
    have hmem : (2 : ℝ)⁻¹ ^ n ∈ ball (0 : ℝ) (2 * r) := by
      rw [mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
      dsimp only [r]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity]
    have hterm : ENNReal.ofReal (w n) =
        (ENNReal.ofReal (w n) • Measure.dirac ((2 : ℝ)⁻¹ ^ n)) (ball (0 : ℝ) (2 * r)) := by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ isOpen_ball.measurableSet,
        Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    exact hterm.trans_le (le_tsum (f := fun k ↦
      (ENNReal.ofReal (w k) • Measure.dirac ((2 : ℝ)⁻¹ ^ k)) (ball (0 : ℝ) (2 * r))) n)
  · let g : ℕ → ℝ := fun k ↦ if k < n + 1 then 0 else w (n + 1) * (2 : ℝ)⁻¹ ^ (k - (n + 1))
    have hg_shift : (fun k ↦ g (k + (n + 1))) = fun k ↦ w (n + 1) * (2 : ℝ)⁻¹ ^ k := by
      ext k; dsimp only [g]; split_ifs with hlt <;> [omega; simp]
    have hg_hasSum : HasSum g (2 * w (n + 1)) := by
      have h0 : HasSum (fun k ↦ g (k + (n + 1))) (w (n + 1) * 2) := by
        rw [hg_shift]; simpa only [one_div] using hasSum_geometric_two.mul_left (w (n + 1))
      have hhead : ∑ i ∈ Finset.range (n + 1), g i = 0 := Finset.sum_eq_zero fun i hi ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h
      simpa [hhead, mul_comm] using h0.sum_range_add
    have hle : ∀ k : ℕ, (ENNReal.ofReal (w k) • Measure.dirac ((2 : ℝ)⁻¹ ^ k))
        (closedBall (0 : ℝ) r) ≤ ENNReal.ofReal (g k) := fun k ↦ by
      by_cases hk : k < n + 1
      · have hnotmem : (2 : ℝ)⁻¹ ^ k ∉ closedBall (0 : ℝ) r := by
          rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity), not_le]
          have hmono := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
            (Nat.lt_succ_iff.mp hk)
          dsimp only [r]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity]
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ isClosed_closedBall.measurableSet,
          Set.indicator_of_notMem hnotmem, mul_zero]; exact zero_le
      · have hfact : w k ≤ g k := by
          have hk_eq : n + 1 + (k - (n + 1)) = k := by omega
          have hcast : ((n + 1).factorial : ℝ) * (2 : ℝ) ^ (k - (n + 1)) ≤ (k.factorial : ℝ) := by
            exact_mod_cast hk_eq ▸ factorial_mul_two_pow_le n (k - (n + 1))
          simp only [g, hk, ↓reduceIte]
          simpa [w, inv_pow, mul_inv, mul_comm] using inv_anti₀ (by positivity) hcast
        have hdir : Measure.dirac ((2 : ℝ)⁻¹ ^ k) (closedBall (0 : ℝ) r) ≤ 1 :=
          (measure_mono (subset_univ _)).trans (by simp)
        simpa [smul_apply, smul_eq_mul] using (mul_le_mul_of_nonneg_left hdir zero_le).trans
          (by rw [mul_one]; exact ENNReal.ofReal_le_ofReal hfact)
    calc factorialAtomicMeasureReal (closedBall (0 : ℝ) r)
        = ∑' k : ℕ, (ENNReal.ofReal (w k) • Measure.dirac ((2 : ℝ)⁻¹ ^ k))
            (closedBall (0 : ℝ) r) := Measure.sum_apply _ isClosed_closedBall.measurableSet
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (g k) := tsum_le_tsum hle
      _ = ENNReal.ofReal (2 * w (n + 1)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp only [g]; split_ifs <;> positivity)
            hg_hasSum.summable, hg_hasSum.tsum_eq]

/-- `factorialAtomicMeasureReal` is not locally doubling on `Set.univ` (failing at `0`). -/
theorem not_isLocallyDoublingOn_factorialAtomicMeasureReal :
    ¬ IsLocallyDoublingOn factorialAtomicMeasureReal univ := by
  rintro ⟨C, hC, hdoub⟩; obtain ⟨r₀, hr₀, hball⟩ := hdoub 0 (mem_univ 0)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))).2 r₀ hr₀)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * C)
  let n : ℕ := max N₁ N₂; let r : ℝ := (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n
  have hr_le : r ≤ r₀ := by
    have hlt := hN₁ n (le_max_left _ _); have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    dsimp only [r]; linarith
  obtain ⟨hlow, hup⟩ := factorialAtomicMeasureReal_zero_ball_bounds n
  have hreal : (n.factorial : ℝ)⁻¹ ≤ C * (2 * ((n + 1).factorial : ℝ)⁻¹) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <|
      hlow.trans <| (hball r (by positivity) hr_le).trans <| by
        rw [ENNReal.ofReal_mul hC.le]
        exact mul_le_mul_right ((measure_mono ball_subset_closedBall).trans hup) _
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsucc_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have h1 : (n.factorial : ℝ)⁻¹ ≤ C * (2 * (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ))⁻¹) := by
    simpa [Nat.factorial_succ, Nat.cast_mul] using hreal
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hsucc_pos.le) hfact_pos.le
  field_simp [hfact_pos.ne', hsucc_pos.ne'] at h2
  have hN₂n : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  push_cast at h2; linarith

/-- `factorialAtomicMeasureReal` is not uniformly locally doubling. -/
theorem not_isUnifLocDoublingMeasure_factorialAtomicMeasureReal :
    ¬ IsUnifLocDoublingMeasure factorialAtomicMeasureReal := fun _ ↦
  not_isLocallyDoublingOn_factorialAtomicMeasureReal
    (IsUnifLocDoublingMeasure.isLocallyDoublingOn factorialAtomicMeasureReal univ)

/-- `factorialAtomicMeasureReal` is not globally doubling. -/
theorem not_isDoublingMeasure_factorialAtomicMeasureReal :
    ¬ IsDoublingMeasure factorialAtomicMeasureReal := fun _ ↦
  not_isUnifLocDoublingMeasure_factorialAtomicMeasureReal inferInstance

/-- Strict separation on `ℝ`: there exists a finite Borel measure on `ℝ` that is asymptotically
doubling, yet not locally doubling on `Set.univ`. -/
theorem exists_isAsymptoticallyDoubling_not_locallyDoubling_real :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ IsAsymptoticallyDoubling μ ∧
      ¬ IsLocallyDoublingOn μ univ :=
  ⟨factorialAtomicMeasureReal, isFiniteMeasure_factorialAtomicMeasureReal,
    isAsymptoticallyDoubling_factorialAtomicMeasureReal,
    not_isLocallyDoublingOn_factorialAtomicMeasureReal⟩

end Witnesses

end MeasureTheory
