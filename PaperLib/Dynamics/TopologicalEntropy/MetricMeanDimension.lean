module

public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import PaperLib.Dynamics.TopologicalEntropy.BowenCaratheodory

/-!
# Metric Mean Dimension, Coincidence Theorem, and Two-Sided Full Shifts

This module develops classical, Bowen–Pesin Carathéodory, and capacity metric mean dimensions in
`ℝ≥0∞` on pseudometric spaces, together with Gutman–Śpiewak's bounded-diameter Lebesgue-number
finite open-cover lemma, the coincidence theorem on compact forward-invariant subsets, bi-Lipschitz
conjugacy invariance, product subadditivity for both the $\ell^\infty$ max and $\ell^1$ sum product
metrics, and Shi's exact formula identifying the upper metric mean dimension of the two-sided full
shift `(ℤ → K, Dynamics.twoSidedShift K)` under the dyadically weighted metric
`Dynamics.shiftWeightedPseudoMetricSpace K` with `Metric.upperBoxDim (Set.univ : Set K)`.

## Main declarations

- `Dynamics.exists_finset_openCover_diam_le_lebesgue_ge`,
  `Dynamics.exists_finset_openCover_univ_diam_le_lebesgue_ge`: Gutman–Śpiewak finite open cover
  with bounded sets of diameter at most `ε` and Lebesgue number at least `ε / 4`.
- `Dynamics.scaleEntropySpan`, `Dynamics.scaleEntropySep`, `Dynamics.upperMetricMeanDim`,
  `Dynamics.lowerMetricMeanDim`, `Dynamics.bowenUpperMetricMeanDim`,
  `Dynamics.bowenLowerMetricMeanDim`, `Dynamics.upperCapMetricMeanDim`,
  `Dynamics.lowerCapMetricMeanDim`: scale entropies and classical, Bowen, and capacity upper and
  lower metric mean dimensions in `ℝ≥0∞`.
- `Dynamics.upperMetricMeanDim_eq_limsup_sep`, `Dynamics.lowerMetricMeanDim_eq_liminf_sep`,
  `Dynamics.upperMetricMeanDim_eq_zero_of_coverEntropy_lt_top`,
  `Dynamics.bowenUpperMetricMeanDim_eq_zero_of_coverEntropy_lt_top`: separated-set equivalences and
  vanishing under finite topological entropy.
- `Dynamics.bowenUpperMetricMeanDim_eq_upperCapMetricMeanDim`,
  `Dynamics.bowenLowerMetricMeanDim_eq_lowerCapMetricMeanDim`,
  `Dynamics.bowenUpperMetricMeanDim_eq_upperMetricMeanDim`,
  `Dynamics.bowenLowerMetricMeanDim_eq_lowerMetricMeanDim`,
  `Dynamics.bowenUpperMetricMeanDim_univ_eq_upperMetricMeanDim`,
  `Dynamics.bowenLowerMetricMeanDim_univ_eq_lowerMetricMeanDim`: coincidence of Bowen, capacity,
  and classical metric mean dimensions on compact forward-invariant subsets.
- `Dynamics.upperMetricMeanDim_biLipschitz_eq`, `Dynamics.lowerMetricMeanDim_biLipschitz_eq`,
  `Dynamics.bowenUpperMetricMeanDim_biLipschitz_eq`,
  `Dynamics.bowenLowerMetricMeanDim_biLipschitz_eq`: bi-Lipschitz conjugacy invariance.
- `Dynamics.upperMetricMeanDim_prod_le`, `Dynamics.upperMetricMeanDim_prod_sum_eq`,
  `Dynamics.upperMetricMeanDim_prod_sum_le`: Acevedo's product subadditivity under both the
  $\ell^\infty$ max and $\ell^1$ sum product metrics.
- `Dynamics.upperMetricMeanDim_twoSidedShift_weighted`,
  `Dynamics.upperMetricMeanDim_prod_twoSidedShift_weighted_sum`,
  `Dynamics.upperMetricMeanDim_prod_twoSidedShift_weighted_max`: Shi's full-shift formula and the
  product-of-shifts box-dimension identity.
- `Dynamics.upperMetricMeanDim_id_eq_zero`,
  `Dynamics.upperMetricMeanDim_twoSidedShift_bool_weighted_eq_zero`,
  `Dynamics.exists_compactSpace_upperMetricMeanDim_twoSidedShift_eq_one`,
  `Dynamics.exists_compactSpace_upperMetricMeanDim_prod_lt_add`: nontrivial zero, positive, and
  strict product subadditivity witnesses.
-/

@[expose] public section

namespace Dynamics

open Set Filter Topology Bornology ExpGrowth ENNReal
open scoped NNReal ENNReal

/-! ## Section 1: Small-Diameter Finite Open Covers with Linear Lebesgue Number -/

section LebesgueCover

variable {X : Type*} [PseudoMetricSpace X]

/-- **Gutman–Śpiewak small-diameter finite open cover**: for any totally bounded subset `Z ⊆ X`
and any `ε > 0`, there exists a finite open cover `𝒰` of `Z` whose members are all bounded of
diameter at most `ε` and such that every open `(ε / 4)`-ball centered in `Z` is contained in some
member of `𝒰`. -/
theorem exists_finset_openCover_diam_le_lebesgue_ge {Z : Set X} (hZ : TotallyBounded Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒰 : Finset (Set X), IsOpenCover Z (𝒰 : Set (Set X)) ∧
      (∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U ≤ ε) ∧
      (∀ x ∈ Z, ∃ U ∈ 𝒰, Metric.ball x (ε / 4) ⊆ U) := by
  classical
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hZ (ε / 4) (by positivity)
  let 𝒰 : Finset (Set X) := ht_fin.toFinset.image (fun c ↦ Metric.ball c (ε / 2))
  refine ⟨𝒰, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro U hU
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
    exact Metric.isOpen_ball
  · intro x hx
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht_cov hx)
    refine mem_sUnion.mpr ⟨Metric.ball c (ε / 2), Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (ht_fin.mem_toFinset.mpr hct)), Metric.mem_ball.mpr ?_⟩
    have hlt := Metric.mem_ball.mp hxc; linarith
  · intro U hU
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨Metric.isBounded_ball,
      (Metric.diam_ball (half_pos hε).le).trans (by ring_nf; exact le_rfl)⟩
  · intro x hx
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht_cov hx)
    refine ⟨Metric.ball c (ε / 2),
      Finset.mem_image_of_mem _ (ht_fin.mem_toFinset.mpr hct), fun y hy ↦ ?_⟩
    rw [Metric.mem_ball] at hxc hy ⊢; linarith [dist_triangle y x c]

/-- Specialization of `Dynamics.exists_finset_openCover_diam_le_lebesgue_ge` to a compact
pseudometric space `X` (`Z = Set.univ`). -/
theorem exists_finset_openCover_univ_diam_le_lebesgue_ge [CompactSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒰 : Finset (Set X), IsOpenCover Set.univ (𝒰 : Set (Set X)) ∧
      (∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U ≤ ε) ∧
      (∀ x : X, ∃ U ∈ 𝒰, Metric.ball x (ε / 4) ⊆ U) := by
  obtain ⟨𝒰, hcov, hdiam, hleb⟩ :=
    exists_finset_openCover_diam_le_lebesgue_ge (isCompact_univ (X := X)).totallyBounded hε
  exact ⟨𝒰, hcov, hdiam, fun x ↦ hleb x (mem_univ x)⟩

end LebesgueCover

/-! ## Section 2: Logarithmic Rescaling Helpers for `ℝ≥0∞` -/

section LogRescalingHelpers

private noncomputable def negLogENN (ε : ℝ) : ℝ≥0∞ := ENNReal.ofReal (-Real.log ε)

private lemma negLogENN_ne_zero {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : negLogENN ε ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (neg_pos.mpr (Real.log_neg h0 h1))).ne'

private lemma tendsto_mul_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [mul_zero] using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds,
     Eventually.mono self_mem_nhdsWithin fun _ hε ↦ mul_pos hc hε⟩

private lemma tendsto_negLog_div_negLog_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ negLogENN (c * ε) / negLogENN ε) (𝓝[>] 0) (𝓝 1) := by
  have hreal : Tendsto (fun ε : ℝ ↦ (-Real.log (c * ε)) / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun ε : ℝ ↦ (-Real.log c) / (-Real.log ε)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have h1 : Tendsto (fun ε : ℝ ↦ (1 : ℝ) + (-Real.log c) / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds (x := (1 : ℝ)).add h0
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hnlog : -Real.log ε ≠ 0 := neg_ne_zero.mpr (Real.log_neg hε.1 hε.2).ne
    rw [Real.log_mul hc.ne' hε.1.ne', neg_add, add_div, div_self hnlog, add_comm]
  have henn : Tendsto (ENNReal.ofReal ∘ fun ε : ℝ ↦ (-Real.log (c * ε)) / (-Real.log ε))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  refine henn.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact ENNReal.ofReal_div_of_pos (neg_pos.mpr (Real.log_neg hε.1 hε.2))

private lemma tendsto_negLog_inv_zero :
    Tendsto (fun ε : ℝ ↦ (negLogENN ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hreal : Tendsto (fun ε : ℝ ↦ (-Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have henn : Tendsto (ENNReal.ofReal ∘ fun ε : ℝ ↦ (-Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine henn.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact ENNReal.ofReal_inv_of_pos (neg_pos.mpr (Real.log_neg hε.1 hε.2))

private lemma limsup_div_negLog_comp_mul_le (H : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    limsup (fun ε : ℝ ↦ H (c * ε) / negLogENN ε) (𝓝[>] 0) ≤
      limsup (fun ε : ℝ ↦ H ε / negLogENN ε) (𝓝[>] 0) := by
  have hfac : (fun ε : ℝ ↦ H (c * ε) / negLogENN ε) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ H (c * ε) / negLogENN (c * ε)) *
      (fun ε : ℝ ↦ negLogENN (c * ε) / negLogENN ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (tendsto_mul_nhdsGT hc).eventually (Ioo_mem_nhdsGT zero_lt_one)] with ε _ hcε
    dsimp only [Pi.mul_apply]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← mul_assoc (negLogENN (c * ε))⁻¹,
      ENNReal.inv_mul_cancel (negLogENN_ne_zero hcε.1 hcε.2) ENNReal.ofReal_ne_top, one_mul]
  have hv_sup : limsup (fun ε : ℝ ↦ negLogENN (c * ε) / negLogENN ε) (𝓝[>] 0) = 1 :=
    (tendsto_negLog_div_negLog_mul hc).limsup_eq
  calc limsup (fun ε : ℝ ↦ H (c * ε) / negLogENN ε) (𝓝[>] 0)
      = limsup ((fun ε : ℝ ↦ H (c * ε) / negLogENN (c * ε)) *
          (fun ε : ℝ ↦ negLogENN (c * ε) / negLogENN ε)) (𝓝[>] 0) := limsup_congr hfac
    _ ≤ limsup (fun ε : ℝ ↦ H (c * ε) / negLogENN (c * ε)) (𝓝[>] 0) *
          limsup (fun ε : ℝ ↦ negLogENN (c * ε) / negLogENN ε) (𝓝[>] 0) :=
        ENNReal.limsup_mul_le'
          (Or.inr (by rw [hv_sup]; exact ENNReal.one_ne_top))
          (Or.inr (by rw [hv_sup]; exact one_ne_zero))
    _ = limsup (fun ε : ℝ ↦ H (c * ε) / negLogENN (c * ε)) (𝓝[>] 0) := by rw [hv_sup, mul_one]
    _ ≤ limsup (fun ε : ℝ ↦ H ε / negLogENN ε) (𝓝[>] 0) :=
        (tendsto_mul_nhdsGT hc).limsup_comp_le_limsup (u := fun ε : ℝ ↦ H ε / negLogENN ε)

private lemma limsup_div_negLog_comp_mul (H : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    limsup (fun ε : ℝ ↦ H (c * ε) / negLogENN ε) (𝓝[>] 0) =
      limsup (fun ε : ℝ ↦ H ε / negLogENN ε) (𝓝[>] 0) := by
  refine le_antisymm (limsup_div_negLog_comp_mul_le H hc) ?_
  have hinv : (fun ε : ℝ ↦ H ε / negLogENN ε) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ H (c * (c⁻¹ * ε)) / negLogENN ε) :=
    Eventually.mono self_mem_nhdsWithin fun _ _ ↦ by dsimp only; rw [mul_inv_cancel_left₀ hc.ne']
  exact (limsup_congr hinv).trans_le
    (limsup_div_negLog_comp_mul_le (fun δ ↦ H (c * δ)) (inv_pos.mpr hc))

private lemma liminf_div_negLog_comp_mul_ge (H : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    liminf (fun ε : ℝ ↦ H ε / negLogENN ε) (𝓝[>] 0) ≤
      liminf (fun ε : ℝ ↦ H (c * ε) / negLogENN ε) (𝓝[>] 0) := by
  have hfac : (fun ε : ℝ ↦ H (c * ε) / negLogENN ε) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ H (c * ε) / negLogENN (c * ε)) *
      (fun ε : ℝ ↦ negLogENN (c * ε) / negLogENN ε) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (tendsto_mul_nhdsGT hc).eventually (Ioo_mem_nhdsGT zero_lt_one)] with ε _ hcε
    dsimp only [Pi.mul_apply]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ← mul_assoc (negLogENN (c * ε))⁻¹,
      ENNReal.inv_mul_cancel (negLogENN_ne_zero hcε.1 hcε.2) ENNReal.ofReal_ne_top, one_mul]
  have hv_inf : liminf (fun ε : ℝ ↦ negLogENN (c * ε) / negLogENN ε) (𝓝[>] 0) = 1 :=
    (tendsto_negLog_div_negLog_mul hc).liminf_eq
  calc liminf (fun ε : ℝ ↦ H ε / negLogENN ε) (𝓝[>] 0)
      ≤ liminf (fun ε : ℝ ↦ H (c * ε) / negLogENN (c * ε)) (𝓝[>] 0) :=
        (tendsto_mul_nhdsGT hc).liminf_le_liminf_comp (u := fun ε : ℝ ↦ H ε / negLogENN ε)
    _ = liminf (fun ε : ℝ ↦ H (c * ε) / negLogENN (c * ε)) (𝓝[>] 0) *
          liminf (fun ε : ℝ ↦ negLogENN (c * ε) / negLogENN ε) (𝓝[>] 0) := by rw [hv_inf, mul_one]
    _ ≤ liminf ((fun ε : ℝ ↦ H (c * ε) / negLogENN (c * ε)) *
          (fun ε : ℝ ↦ negLogENN (c * ε) / negLogENN ε)) (𝓝[>] 0) := ENNReal.le_liminf_mul
    _ = liminf (fun ε : ℝ ↦ H (c * ε) / negLogENN ε) (𝓝[>] 0) := (liminf_congr hfac).symm

private lemma liminf_div_negLog_comp_mul (H : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    liminf (fun ε : ℝ ↦ H (c * ε) / negLogENN ε) (𝓝[>] 0) =
      liminf (fun ε : ℝ ↦ H ε / negLogENN ε) (𝓝[>] 0) := by
  refine le_antisymm ?_ (liminf_div_negLog_comp_mul_ge H hc)
  have hinv : (fun ε : ℝ ↦ H ε / negLogENN ε) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ H (c * (c⁻¹ * ε)) / negLogENN ε) :=
    Eventually.mono self_mem_nhdsWithin fun _ _ ↦ by dsimp only; rw [mul_inv_cancel_left₀ hc.ne']
  exact (liminf_div_negLog_comp_mul_ge (fun δ ↦ H (c * δ)) (inv_pos.mpr hc)).trans_eq
    (liminf_congr hinv).symm

private lemma limsup_add_le_ennreal {α : Type*} {l : Filter α} (u v : α → ℝ≥0∞) :
    limsup (fun x ↦ u x + v x) l ≤ limsup u l + limsup v l := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_top_or_lt_top (limsup u l) with hu_top | hu_fin
  · rw [hu_top, top_add] at hc; exact absurd hc (not_lt_of_ge le_top)
  rcases eq_top_or_lt_top (limsup v l) with hv_top | hv_fin
  · rw [hv_top, add_top] at hc; exact absurd hc (not_lt_of_ge le_top)
  rcases eq_top_or_lt_top c with rfl | hc_fin
  · exact le_top
  lift limsup u l to ℝ≥0 using hu_fin.ne with a ha
  lift limsup v l to ℝ≥0 using hv_fin.ne with b hb
  lift c to ℝ≥0 using hc_fin.ne with c' hc'
  have hlt : (a : ℝ) + b < c' := by
    have : ((a + b : ℝ≥0) : ℝ≥0∞) < (c' : ℝ≥0∞) := by simpa [ENNReal.coe_add] using hc
    exact_mod_cast ENNReal.coe_lt_coe.mp this
  let δ : ℝ≥0 := ⟨(c' - (a + b : ℝ)) / 2, by linarith⟩
  have hδ_pos : 0 < δ := by change (0 : ℝ) < (c' - (a + b : ℝ)) / 2; linarith
  have ha_lt : limsup u l < ((a + δ : ℝ≥0) : ℝ≥0∞) := by
    rw [← ha]; exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right a hδ_pos)
  have hb_lt : limsup v l < ((b + δ : ℝ≥0) : ℝ≥0∞) := by
    rw [← hb]; exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right b hδ_pos)
  have hsum_eq : ((a + δ : ℝ≥0) : ℝ≥0∞) + ((b + δ : ℝ≥0) : ℝ≥0∞) = (c' : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]; congr 1
    apply NNReal.coe_injective
    have hδr : (δ : ℝ) = ((c' : ℝ) - ((a : ℝ) + (b : ℝ))) / 2 := rfl
    push_cast; linarith
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_limsup_lt ha_lt, eventually_lt_of_limsup_lt hb_lt] with x hux hvx
  exact (add_le_add hux.le hvx.le).trans_eq hsum_eq

private lemma limsup_div_negLog_eq_zero_of_eventually_le {H : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hH : ∀ᶠ ε in 𝓝[>] (0 : ℝ), H ε ≤ C) :
    limsup (fun ε : ℝ ↦ H ε / negLogENN ε) (𝓝[>] 0) = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have hlim : Tendsto (fun ε : ℝ ↦ C * (negLogENN ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul tendsto_negLog_inv_zero (Or.inr hC)
  rw [← hlim.limsup_eq]
  exact limsup_le_limsup (hH.mono fun ε hε ↦ by rw [div_eq_mul_inv]; exact mul_le_mul_left hε _)

private lemma limsup_coe_ennreal_eq {α : Type*} {l : Filter α} [l.NeBot] (u : α → ℝ≥0∞) :
    limsup (fun x ↦ (u x : EReal)) l = ((limsup u l : ℝ≥0∞) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_top_or_lt_top y with rfl | hy_top
    · exact le_top
    have hy_eq : (y.toENNReal : EReal) = y :=
      EReal.coe_toENNReal ((EReal.coe_ennreal_nonneg _).trans hy.le)
    rw [← hy_eq, EReal.coe_ennreal_lt_coe_ennreal_iff] at hy
    exact limsup_le_of_le (by isBoundedDefault) ((eventually_lt_of_limsup_lt hy).mono fun x hx ↦
      hy_eq ▸ EReal.coe_ennreal_le_coe_ennreal_iff.mpr hx.le)
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_top_or_lt_top y with rfl | hy_top
    · exact le_top
    have h0_le : (0 : EReal) ≤ limsup (fun x ↦ (u x : EReal)) l := by
      rw [← limsup_const (f := l) (0 : EReal)]
      exact limsup_le_limsup (Eventually.of_forall fun x ↦ EReal.coe_ennreal_nonneg (u x))
    have hy_eq : (y.toENNReal : EReal) = y := EReal.coe_toENNReal (h0_le.trans hy.le)
    rw [← hy_eq, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact limsup_le_of_le (by isBoundedDefault) ((eventually_lt_of_limsup_lt hy).mono fun x hx ↦
      EReal.coe_ennreal_le_coe_ennreal_iff.mp (hy_eq.symm ▸ hx.le))

end LogRescalingHelpers

/-! ## Section 3: Classical, Bowen, and Capacity Metric Mean Dimensions -/

section MetricMeanDimensionDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Upper spanning scale entropy at scale `ε`:
`h_span(f, Z, ε) = (expGrowthSup (n ↦ r_n(f, Z, ε))).toENNReal ∈ ℝ≥0∞`. -/
noncomputable def scaleEntropySpan (f : X → X) (Z : Set X) (ε : ℝ) : ℝ≥0∞ :=
  (expGrowthSup fun n ↦ (metricSpanMincard f Z n ε : ℝ≥0∞)).toENNReal

theorem scaleEntropySpan_def (f : X → X) (Z : Set X) (ε : ℝ) :
    scaleEntropySpan f Z ε =
      (expGrowthSup fun n ↦ (metricSpanMincard f Z n ε : ℝ≥0∞)).toENNReal := rfl

/-- Upper separated scale entropy at scale `ε`:
`h_sep(f, Z, ε) = (expGrowthSup (n ↦ s_n(f, Z, ε))).toENNReal ∈ ℝ≥0∞`. -/
noncomputable def scaleEntropySep (f : X → X) (Z : Set X) (ε : ℝ) : ℝ≥0∞ :=
  (expGrowthSup fun n ↦ (metricSepMaxcard f Z n ε : ℝ≥0∞)).toENNReal

theorem scaleEntropySep_def (f : X → X) (Z : Set X) (ε : ℝ) :
    scaleEntropySep f Z ε =
      (expGrowthSup fun n ↦ (metricSepMaxcard f Z n ε : ℝ≥0∞)).toENNReal := rfl

/-- Classical upper metric mean dimension of `f` on `Z`:
`limsup_{ε → 0⁺} scaleEntropySpan f Z ε / (-log ε)` in `ℝ≥0∞`. -/
noncomputable def upperMetricMeanDim (f : X → X) (Z : Set X) : ℝ≥0∞ :=
  limsup (fun ε : ℝ ↦ scaleEntropySpan f Z ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0)

theorem upperMetricMeanDim_def (f : X → X) (Z : Set X) :
    upperMetricMeanDim f Z =
      limsup (fun ε : ℝ ↦ scaleEntropySpan f Z ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0) := rfl

/-- Classical lower metric mean dimension of `f` on `Z`:
`liminf_{ε → 0⁺} scaleEntropySpan f Z ε / (-log ε)` in `ℝ≥0∞`. -/
noncomputable def lowerMetricMeanDim (f : X → X) (Z : Set X) : ℝ≥0∞ :=
  liminf (fun ε : ℝ ↦ scaleEntropySpan f Z ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0)

theorem lowerMetricMeanDim_def (f : X → X) (Z : Set X) :
    lowerMetricMeanDim f Z =
      liminf (fun ε : ℝ ↦ scaleEntropySpan f Z ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0) := rfl

/-- Bowen upper metric mean dimension of `f` on `Z`:
`limsup_{ε → 0⁺} bowenCarathScaleEntropy f Z ε / (-log ε)` in `ℝ≥0∞`. -/
noncomputable def bowenUpperMetricMeanDim (f : X → X) (Z : Set X) : ℝ≥0∞ :=
  limsup (fun ε : ℝ ↦ bowenCarathScaleEntropy f Z ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0)

theorem bowenUpperMetricMeanDim_def (f : X → X) (Z : Set X) :
    bowenUpperMetricMeanDim f Z =
      limsup (fun ε : ℝ ↦ bowenCarathScaleEntropy f Z ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := rfl

/-- Bowen lower metric mean dimension of `f` on `Z`:
`liminf_{ε → 0⁺} bowenCarathScaleEntropy f Z ε / (-log ε)` in `ℝ≥0∞`. -/
noncomputable def bowenLowerMetricMeanDim (f : X → X) (Z : Set X) : ℝ≥0∞ :=
  liminf (fun ε : ℝ ↦ bowenCarathScaleEntropy f Z ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0)

theorem bowenLowerMetricMeanDim_def (f : X → X) (Z : Set X) :
    bowenLowerMetricMeanDim f Z =
      liminf (fun ε : ℝ ↦ bowenCarathScaleEntropy f Z ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := rfl

/-- Upper capacity metric mean dimension of `f` on `Z`:
`limsup_{ε → 0⁺} upperCapScaleEntropy f Z ε / (-log ε)` in `ℝ≥0∞`. -/
noncomputable def upperCapMetricMeanDim (f : X → X) (Z : Set X) : ℝ≥0∞ :=
  limsup (fun ε : ℝ ↦ upperCapScaleEntropy f Z ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0)

theorem upperCapMetricMeanDim_def (f : X → X) (Z : Set X) :
    upperCapMetricMeanDim f Z =
      limsup (fun ε : ℝ ↦ upperCapScaleEntropy f Z ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := rfl

/-- Lower capacity metric mean dimension of `f` on `Z`:
`liminf_{ε → 0⁺} lowerCapScaleEntropy f Z ε / (-log ε)` in `ℝ≥0∞`. -/
noncomputable def lowerCapMetricMeanDim (f : X → X) (Z : Set X) : ℝ≥0∞ :=
  liminf (fun ε : ℝ ↦ lowerCapScaleEntropy f Z ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0)

theorem lowerCapMetricMeanDim_def (f : X → X) (Z : Set X) :
    lowerCapMetricMeanDim f Z =
      liminf (fun ε : ℝ ↦ lowerCapScaleEntropy f Z ε / ENNReal.ofReal (-Real.log ε))
        (𝓝[>] 0) := rfl

/-! ### Basic Properties: Empty Set, Monotonicity, Capacity & Separated Equivalences -/

@[simp] theorem scaleEntropySpan_empty (f : X → X) (ε : ℝ) : scaleEntropySpan f ∅ ε = 0 := by
  have h0 : (fun n ↦ (metricSpanMincard f ∅ n ε : ℝ≥0∞)) = (0 : ℕ → ℝ≥0∞) := by
    funext n; simp [metricSpanMincard_eq_coverMincard]
  rw [scaleEntropySpan_def, h0, expGrowthSup_zero]; simp

@[simp] theorem scaleEntropySep_empty (f : X → X) (ε : ℝ) : scaleEntropySep f ∅ ε = 0 := by
  have h0 : (fun n ↦ (metricSepMaxcard f ∅ n ε : ℝ≥0∞)) = (0 : ℕ → ℝ≥0∞) := by
    funext n
    have hcard : metricSepMaxcard f ∅ n ε = 0 := by
      rw [metricSepMaxcard_def]; refine nonpos_iff_eq_zero.mp (iSup₂_le fun s hs ↦ ?_)
      rw [Finset.coe_eq_empty.mp (subset_empty_iff.mp hs.1)]; simp
    simp [hcard]
  rw [scaleEntropySep_def, h0, expGrowthSup_zero]; simp

@[simp] theorem upperCapScaleEntropy_empty (f : X → X) (ε : ℝ) :
    upperCapScaleEntropy f ∅ ε = 0 := by
  rw [upperCapScaleEntropy_def]; refine nonpos_iff_eq_zero.mp (iInf₂_le (0 : ℝ≥0) ?_)
  rw [upperCapMeasure_def]
  have h0 : (fun N ↦ capCarathPremeasure f ∅ ((0 : ℝ≥0) : ℝ) N ε) = fun _ ↦ 0 := by
    funext N; rw [capCarathPremeasure_eq_metricSpanMincard_mul]
    simp [metricSpanMincard_eq_coverMincard]
  rw [h0, limsup_const]

@[simp] theorem lowerCapScaleEntropy_empty (f : X → X) (ε : ℝ) :
    lowerCapScaleEntropy f ∅ ε = 0 :=
  nonpos_iff_eq_zero.mp <|
    (lowerCapScaleEntropy_le_upperCapScaleEntropy f ∅ ε).trans_eq (upperCapScaleEntropy_empty f ε)

@[simp] theorem upperMetricMeanDim_empty (f : X → X) : upperMetricMeanDim f ∅ = 0 := by
  simp [upperMetricMeanDim_def]

@[simp] theorem lowerMetricMeanDim_empty (f : X → X) : lowerMetricMeanDim f ∅ = 0 := by
  simp [lowerMetricMeanDim_def]

@[simp] theorem bowenUpperMetricMeanDim_empty (f : X → X) : bowenUpperMetricMeanDim f ∅ = 0 := by
  simp [bowenUpperMetricMeanDim_def]

@[simp] theorem bowenLowerMetricMeanDim_empty (f : X → X) : bowenLowerMetricMeanDim f ∅ = 0 := by
  simp [bowenLowerMetricMeanDim_def]

@[simp] theorem upperCapMetricMeanDim_empty (f : X → X) : upperCapMetricMeanDim f ∅ = 0 := by
  simp [upperCapMetricMeanDim_def]

@[simp] theorem lowerCapMetricMeanDim_empty (f : X → X) : lowerCapMetricMeanDim f ∅ = 0 := by
  simp [lowerCapMetricMeanDim_def]

/-- Subset monotonicity of `Dynamics.scaleEntropySpan`. -/
theorem scaleEntropySpan_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) (ε : ℝ) :
    scaleEntropySpan f Z₁ ε ≤ scaleEntropySpan f Z₂ ε := by
  refine EReal.toENNReal_le_toENNReal (expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono ?_)
  rw [metricSpanMincard_def, metricSpanMincard_def]
  exact iInf_mono fun _ ↦ iInf_mono' fun hs ↦ ⟨fun y hy ↦ hs y (hZ hy), le_rfl⟩

/-- Subset monotonicity of `Dynamics.scaleEntropySep`. -/
theorem scaleEntropySep_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) (ε : ℝ) :
    scaleEntropySep f Z₁ ε ≤ scaleEntropySep f Z₂ ε := by
  refine EReal.toENNReal_le_toENNReal (expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono ?_)
  rw [metricSepMaxcard_def, metricSepMaxcard_def]
  exact biSup_mono fun _ hs ↦ ⟨hs.1.trans hZ, hs.2⟩

/-- Antitonicity of `Dynamics.scaleEntropySpan` in the scale `ε`. -/
theorem scaleEntropySpan_anti_radius (f : X → X) (Z : Set X) :
    Antitone fun ε ↦ scaleEntropySpan f Z ε := fun _ _ hε ↦ by
  refine EReal.toENNReal_le_toENNReal (expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono ?_)
  rw [metricSpanMincard_def, metricSpanMincard_def]
  exact iInf_mono fun _ ↦ iInf_mono' fun hs ↦
    ⟨fun y hy ↦ let ⟨x, hx, hyx⟩ := hs y hy
      ⟨x, hx, fun k hk ↦ lt_of_lt_of_le (hyx k hk) hε⟩, le_rfl⟩

/-- Antitonicity of `Dynamics.scaleEntropySep` in the scale `ε`. -/
theorem scaleEntropySep_anti_radius (f : X → X) (Z : Set X) :
    Antitone fun ε ↦ scaleEntropySep f Z ε := fun _ _ hε ↦ by
  refine EReal.toENNReal_le_toENNReal (expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono ?_)
  rw [metricSepMaxcard_def, metricSepMaxcard_def]
  exact biSup_mono fun _ hs ↦ ⟨hs.1, fun x hx y hy hne ↦
    let ⟨k, hk, hd⟩ := hs.2 hx hy hne; ⟨k, hk, hε.trans hd⟩⟩

/-- Subset monotonicity of `Dynamics.upperMetricMeanDim`. -/
theorem upperMetricMeanDim_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) :
    upperMetricMeanDim f Z₁ ≤ upperMetricMeanDim f Z₂ :=
  limsup_le_limsup (Eventually.of_forall fun ε ↦
    ENNReal.div_le_div_right (scaleEntropySpan_mono_subset hZ ε) _)

/-- Subset monotonicity of `Dynamics.lowerMetricMeanDim`. -/
theorem lowerMetricMeanDim_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) :
    lowerMetricMeanDim f Z₁ ≤ lowerMetricMeanDim f Z₂ :=
  liminf_le_liminf (Eventually.of_forall fun ε ↦
    ENNReal.div_le_div_right (scaleEntropySpan_mono_subset hZ ε) _)

/-- Subset monotonicity of `Dynamics.bowenUpperMetricMeanDim`. -/
theorem bowenUpperMetricMeanDim_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) :
    bowenUpperMetricMeanDim f Z₁ ≤ bowenUpperMetricMeanDim f Z₂ :=
  limsup_le_limsup (Eventually.of_forall fun ε ↦
    ENNReal.div_le_div_right (bowenCarathScaleEntropy_mono_subset hZ ε) _)

/-- Subset monotonicity of `Dynamics.bowenLowerMetricMeanDim`. -/
theorem bowenLowerMetricMeanDim_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂) :
    bowenLowerMetricMeanDim f Z₁ ≤ bowenLowerMetricMeanDim f Z₂ :=
  liminf_le_liminf (Eventually.of_forall fun ε ↦
    ENNReal.div_le_div_right (bowenCarathScaleEntropy_mono_subset hZ ε) _)

/-- `lowerMetricMeanDim f Z ≤ upperMetricMeanDim f Z`. -/
theorem lowerMetricMeanDim_le_upperMetricMeanDim (f : X → X) (Z : Set X) :
    lowerMetricMeanDim f Z ≤ upperMetricMeanDim f Z := liminf_le_limsup

/-- `bowenLowerMetricMeanDim f Z ≤ bowenUpperMetricMeanDim f Z`. -/
theorem bowenLowerMetricMeanDim_le_bowenUpperMetricMeanDim (f : X → X) (Z : Set X) :
    bowenLowerMetricMeanDim f Z ≤ bowenUpperMetricMeanDim f Z := liminf_le_limsup

/-- `bowenUpperMetricMeanDim f Z ≤ upperCapMetricMeanDim f Z`. -/
theorem bowenUpperMetricMeanDim_le_upperCapMetricMeanDim (f : X → X) (Z : Set X) :
    bowenUpperMetricMeanDim f Z ≤ upperCapMetricMeanDim f Z :=
  limsup_le_limsup (Eventually.of_forall fun ε ↦
    ENNReal.div_le_div_right ((bowenCarathScaleEntropy_le_lowerCapScaleEntropy f Z ε).trans
      (lowerCapScaleEntropy_le_upperCapScaleEntropy f Z ε)) _)

/-- `bowenLowerMetricMeanDim f Z ≤ lowerCapMetricMeanDim f Z`. -/
theorem bowenLowerMetricMeanDim_le_lowerCapMetricMeanDim (f : X → X) (Z : Set X) :
    bowenLowerMetricMeanDim f Z ≤ lowerCapMetricMeanDim f Z :=
  liminf_le_liminf (Eventually.of_forall fun ε ↦
    ENNReal.div_le_div_right (bowenCarathScaleEntropy_le_lowerCapScaleEntropy f Z ε) _)

/-- On every subset `Z ⊆ X`, `upperCapScaleEntropy f Z ε = scaleEntropySpan f Z ε`. -/
theorem upperCapScaleEntropy_eq_scaleEntropySpan (f : X → X) (Z : Set X) (ε : ℝ) :
    upperCapScaleEntropy f Z ε = scaleEntropySpan f Z ε := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp
  · exact upperCapScaleEntropy_eq_expGrowthSup_metricSpan f hZ ε

/-- On every subset `Z ⊆ X`, `upperCapMetricMeanDim f Z = upperMetricMeanDim f Z`. -/
theorem upperCapMetricMeanDim_eq_upperMetricMeanDim (f : X → X) (Z : Set X) :
    upperCapMetricMeanDim f Z = upperMetricMeanDim f Z := by
  simp_rw [upperCapMetricMeanDim_def, upperMetricMeanDim_def,
    upperCapScaleEntropy_eq_scaleEntropySpan]

/-- On every subset `Z ⊆ X`, `lowerCapMetricMeanDim f Z ≤ lowerMetricMeanDim f Z`. -/
theorem lowerCapMetricMeanDim_le_lowerMetricMeanDim (f : X → X) (Z : Set X) :
    lowerCapMetricMeanDim f Z ≤ lowerMetricMeanDim f Z :=
  liminf_le_liminf (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right
    ((lowerCapScaleEntropy_le_upperCapScaleEntropy f Z ε).trans_eq
      (upperCapScaleEntropy_eq_scaleEntropySpan f Z ε)) _)

/-- Equivalence of `Dynamics.upperMetricMeanDim` with its separated-set formulation. -/
theorem upperMetricMeanDim_eq_limsup_sep (f : X → X) (Z : Set X) :
    upperMetricMeanDim f Z =
      limsup (fun ε : ℝ ↦ scaleEntropySep f Z ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0) := by
  apply le_antisymm
  · refine limsup_le_limsup ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ENNReal.div_le_div_right (EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (metricSpanMincard_le_metricSepMaxcard f Z n hε)) _
  · rw [upperMetricMeanDim_def]
    change _ ≤ limsup (fun ε : ℝ ↦ scaleEntropySpan f Z ε / negLogENN ε) (𝓝[>] 0)
    rw [← limsup_div_negLog_comp_mul (scaleEntropySpan f Z) (by norm_num : (0 : ℝ) < 1 / 2)]
    refine limsup_le_limsup ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [show (1 / 2 : ℝ) * ε = ε / 2 by ring]
    exact ENNReal.div_le_div_right (EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (metricSepMaxcard_le_metricSpanMincard_half f Z n hε)) _

/-- Equivalence of `Dynamics.lowerMetricMeanDim` with its separated-set formulation. -/
theorem lowerMetricMeanDim_eq_liminf_sep (f : X → X) (Z : Set X) :
    lowerMetricMeanDim f Z =
      liminf (fun ε : ℝ ↦ scaleEntropySep f Z ε / ENNReal.ofReal (-Real.log ε)) (𝓝[>] 0) := by
  apply le_antisymm
  · refine liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ENNReal.div_le_div_right (EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (metricSpanMincard_le_metricSepMaxcard f Z n hε)) _
  · rw [lowerMetricMeanDim_def]
    change _ ≤ liminf (fun ε : ℝ ↦ scaleEntropySpan f Z ε / negLogENN ε) (𝓝[>] 0)
    rw [← liminf_div_negLog_comp_mul (scaleEntropySpan f Z) (by norm_num : (0 : ℝ) < 1 / 2)]
    refine liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [show (1 / 2 : ℝ) * ε = ε / 2 by ring]
    exact ENNReal.div_le_div_right (EReal.toENNReal_le_toENNReal <| expGrowthSup_monotone fun n ↦
      ENat.toENNReal_mono (metricSepMaxcard_le_metricSpanMincard_half f Z n hε)) _

/-- If `coverEntropy f Z < ⊤`, then `upperMetricMeanDim f Z = 0`. -/
theorem upperMetricMeanDim_eq_zero_of_coverEntropy_lt_top {f : X → X} {Z : Set X}
    (hfin : coverEntropy f Z < ⊤) : upperMetricMeanDim f Z = 0 := by
  refine limsup_div_negLog_eq_zero_of_eventually_le (C := (coverEntropy f Z).toENNReal)
    (EReal.toENNReal_ne_top_iff.mpr hfin.ne) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine EReal.toENNReal_le_toENNReal ?_
  rw [coverEntropy_eq_sSup_metricSpan]; exact le_sSup ⟨ε, hε, rfl⟩

/-- If `coverEntropy f Z < ⊤`, then `bowenUpperMetricMeanDim f Z = 0`. -/
theorem bowenUpperMetricMeanDim_eq_zero_of_coverEntropy_lt_top {f : X → X} {Z : Set X}
    (hfin : coverEntropy f Z < ⊤) : bowenUpperMetricMeanDim f Z = 0 :=
  nonpos_iff_eq_zero.mp <|
    (bowenUpperMetricMeanDim_le_upperCapMetricMeanDim f Z).trans <|
      (upperCapMetricMeanDim_eq_upperMetricMeanDim f Z).trans_le
        (upperMetricMeanDim_eq_zero_of_coverEntropy_lt_top hfin).le

end MetricMeanDimensionDefs

/-! ## Section 4: Coincidence Theorem on Compact Forward-Invariant Subsets -/

section Coincidence

variable {X : Type*} [PseudoMetricSpace X]

private lemma tsum_snd_image_le_mdim {α β : Type*} {I : Set (α × ℕ)} (g : α × ℕ → β × ℕ)
    (hg : ∀ p ∈ I, (g p).2 = p.2) (s : ℝ) :
    (∑' q : g '' I, ENNReal.ofReal (Real.exp (-s * (q.val.2 : ℝ)))) ≤
      ∑' p : I, ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ))) := by
  classical
  have hinv : ∀ q : g '' I, ∃ p : I, g p.val = q.val := by
      rintro ⟨q, p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩
  choose sec hsec using hinv
  have hinj : Function.Injective sec := fun _ _ h ↦ Subtype.ext (by rw [← hsec _, ← hsec _, h])
  have heq : ∀ q : g '' I, ENNReal.ofReal (Real.exp (-s * (q.val.2 : ℝ))) =
      ENNReal.ofReal (Real.exp (-s * ((sec q).val.2 : ℝ))) := fun q ↦ by
    rw [← congrArg Prod.snd (hsec q), hg (sec q).val (sec q).property]
  simp_rw [heq]
  exact tsum_comp_le_tsum_of_injective hinj
    (fun p : I ↦ ENNReal.ofReal (Real.exp (-s * (p.val.2 : ℝ))))

private lemma threshold_mono_mdim {g₁ g₂ : ℝ≥0 → ℝ≥0∞} (h : ∀ s : ℝ≥0, g₁ s ≤ g₂ s) :
    (⨅ (s : ℝ≥0) (_ : g₁ s = 0), (s : ℝ≥0∞)) ≤ ⨅ (s : ℝ≥0) (_ : g₂ s = 0), (s : ℝ≥0∞) :=
  iInf_mono fun s ↦ iInf_mono' fun hs ↦ ⟨nonpos_iff_eq_zero.mp ((h s).trans_eq hs), le_rfl⟩

private lemma bowenCarathScaleEntropy_restrict_le {f : X → X} {Z : Set X} (hf_inv : MapsTo f Z Z)
    (r : ℝ) :
    bowenCarathScaleEntropy (hf_inv.restrict f Z Z) Set.univ (2 * r) ≤
      bowenCarathScaleEntropy f Z r := by
  classical
  let fZ : Z → Z := hf_inv.restrict f Z Z
  have hfZ_iter : ∀ (k : ℕ) (z : Z), ((fZ^[k] z : Z) : X) = f^[k] (z : X) := fun k z ↦ by
    induction k generalizing z with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply, ih]; rfl
  refine threshold_mono_mdim fun s ↦ iSup_mono fun N ↦ ?_
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · have hu : (Set.univ : Set (∅ : Set X)) = ∅ := eq_empty_of_isEmpty _
    rw [hu, bowenCarathPremeasure_empty]; exact zero_le
  · refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hN ↦ le_iInf fun hcov ↦ ?_
    let I' : Set (X × ℕ) := {p ∈ I | (bowenBall f p.2 p.1 r ∩ Z).Nonempty}
    have hI'sub : I' ⊆ I := fun _ hp ↦ hp.1
    let g : X × ℕ → Z × ℕ := fun p ↦
      if h : (bowenBall f p.2 p.1 r ∩ Z).Nonempty then (⟨h.some, h.some_mem.2⟩, p.2)
      else (⟨z₀, hz₀⟩, p.2)
    have hg2 : ∀ p, (g p).2 = p.2 := fun p ↦ by dsimp only [g]; split_ifs <;> rfl
    have hgN : ∀ q ∈ g '' I', N ≤ q.2 := by rintro _ ⟨p, hp, rfl⟩; rw [hg2]; exact hN p hp.1
    have hgcov : Set.univ ⊆ ⋃ q ∈ g '' I', bowenBall fZ q.2 q.1 (2 * r) := fun z _ ↦ by
      obtain ⟨p, hpI, hzp⟩ := mem_iUnion₂.mp (hcov z.property)
      have hne : (bowenBall f p.2 p.1 r ∩ Z).Nonempty := ⟨z.val, hzp, z.property⟩
      refine mem_iUnion₂.mpr ⟨g p, ⟨p, ⟨hpI, hne⟩, rfl⟩, fun k hk ↦ ?_⟩
      have hk' : k < p.2 := by rwa [hg2] at hk
      simp only [g, dite_eq_left hne, Subtype.dist_eq, hfZ_iter]
      linarith [dist_triangle_right (f^[k] z.val) (f^[k] hne.some) (f^[k] p.1),
        hzp k hk', hne.some_mem.1 k hk']
    exact (bowenCarathPremeasure_le_tsum ((hI.mono hI'sub).image g) hgN hgcov).trans <|
      (tsum_snd_image_le_mdim g (fun p _ ↦ hg2 p) (s : ℝ)).trans
        (tsum_comp_le_tsum_of_injective (Set.inclusion_injective hI'sub)
          (fun p : I ↦ ENNReal.ofReal (Real.exp (-(s : ℝ) * (p.val.2 : ℝ)))))

private lemma capCarathPremeasure_le_restrict {f : X → X} {Z : Set X} (hf_inv : MapsTo f Z Z)
    (s : ℝ) (N : ℕ) (r : ℝ) :
    capCarathPremeasure f Z s N r ≤
      capCarathPremeasure (hf_inv.restrict f Z Z) Set.univ s N r := by
  let fZ : Z → Z := hf_inv.restrict f Z Z
  have hfZ_iter : ∀ (k : ℕ) (z : Z), ((fZ^[k] z : Z) : X) = f^[k] (z : X) := fun k z ↦ by
    induction k generalizing z with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply, ih]; rfl
  rw [capCarathPremeasure_eq_metricSpanMincard_mul, capCarathPremeasure_eq_metricSpanMincard_mul]
  refine mul_le_mul_left (ENat.toENNReal_mono ?_) _
  rw [metricSpanMincard_def, metricSpanMincard_def]
  refine le_iInf₂ fun t ht ↦ ?_
  classical
  have hspan : IsMetricSpanning f Z N r (t.image Subtype.val : Set X) := fun y hy ↦ by
    obtain ⟨z, hzt, hyz⟩ := ht ⟨y, hy⟩ (mem_univ _)
    refine ⟨z.val, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hzt), fun k hk ↦ ?_⟩
    have hlt := hyz k hk; rw [Subtype.dist_eq, hfZ_iter, hfZ_iter] at hlt; exact hlt
  exact (iInf₂_le (t.image Subtype.val) hspan).trans (Nat.cast_le.mpr Finset.card_image_le)

private lemma upperCapScaleEntropy_le_bowen_compact_invariant {f : X → X} (hf_cont : Continuous f)
    {Z : Set X} (hZ_comp : IsCompact Z) (hZ_ne : Z.Nonempty) (hf_inv : MapsTo f Z Z)
    {ε : ℝ} (hε : 0 < ε) :
    upperCapScaleEntropy f Z (2 * ε) ≤ bowenCarathScaleEntropy f Z (ε / 8) := by
  let fZ : Z → Z := hf_inv.restrict f Z Z
  have hfZ_cont : Continuous fZ :=
    Continuous.subtype_mk (hf_cont.comp continuous_subtypeVal) (fun z ↦ hf_inv z.property)
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_comp
  have : Nonempty Z := hZ_ne.to_subtype
  obtain ⟨𝒰, h𝒰_cov, h𝒰_diam, h𝒰_leb⟩ :=
    exists_finset_openCover_univ_diam_le_lebesgue_ge (X := Z) hε
  have hpesin := openCoverCarathEntropy_eq_capEntropies hfZ_cont isCompact_univ
    Set.univ_nonempty (mapsTo_univ fZ _) h𝒰_cov
  have h1 : upperCapScaleEntropy f Z (2 * ε) ≤ upperCapScaleEntropy fZ Set.univ (2 * ε) :=
    threshold_mono_mdim fun s ↦ limsup_le_limsup (Eventually.of_forall fun N ↦
      capCarathPremeasure_le_restrict hf_inv (s : ℝ) N (2 * ε))
  have h2 : upperCapScaleEntropy fZ Set.univ (2 * ε) ≤
      bowenCarathScaleEntropy fZ Set.univ (ε / 4) :=
    calc upperCapScaleEntropy fZ Set.univ (2 * ε)
        ≤ openCoverUpperCapEntropy fZ Set.univ (𝒰 : Set (Set Z)) :=
          upperCapScaleEntropy_le_openCoverUpperCapEntropy hε fun U hU ↦ h𝒰_diam U hU
      _ = openCoverCarathEntropy fZ Set.univ (𝒰 : Set (Set Z)) := (hpesin.1.trans hpesin.2).symm
      _ ≤ bowenCarathScaleEntropy fZ Set.univ (ε / 4) :=
          openCoverCarathEntropy_le_bowenCarathScaleEntropy fun x ↦ by
            obtain ⟨U, hU, hsub⟩ := h𝒰_leb x; exact ⟨U, Finset.mem_coe.mpr hU, hsub⟩
  have h3 : bowenCarathScaleEntropy fZ Set.univ (ε / 4) ≤ bowenCarathScaleEntropy f Z (ε / 8) := by
    simpa [show (2 : ℝ) * (ε / 8) = ε / 4 by ring] using
      bowenCarathScaleEntropy_restrict_le hf_inv (ε / 8)
  exact h1.trans (h2.trans h3)

/-- **Coincidence of Bowen and upper capacity metric mean dimensions**: on any compact
forward-invariant subset `Z` of a pseudometric space under a continuous map `f`,
`bowenUpperMetricMeanDim f Z = upperCapMetricMeanDim f Z`. -/
theorem bowenUpperMetricMeanDim_eq_upperCapMetricMeanDim {f : X → X} (hf_cont : Continuous f)
    {Z : Set X} (hZ_comp : IsCompact Z) (hf_inv : MapsTo f Z Z) :
    bowenUpperMetricMeanDim f Z = upperCapMetricMeanDim f Z := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · simp
  refine le_antisymm (bowenUpperMetricMeanDim_le_upperCapMetricMeanDim f Z) ?_
  calc upperCapMetricMeanDim f Z
      = limsup (fun ε : ℝ ↦ upperCapScaleEntropy f Z (2 * ε) / negLogENN ε) (𝓝[>] 0) :=
        (limsup_div_negLog_comp_mul (upperCapScaleEntropy f Z) two_pos).symm
    _ ≤ limsup (fun ε : ℝ ↦ bowenCarathScaleEntropy f Z ((1 / 8 : ℝ) * ε) / negLogENN ε)
          (𝓝[>] 0) := by
        refine limsup_le_limsup ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [show (1 / 8 : ℝ) * ε = ε / 8 by ring]
        exact ENNReal.div_le_div_right
          (upperCapScaleEntropy_le_bowen_compact_invariant hf_cont hZ_comp hZ_ne hf_inv hε) _
    _ = bowenUpperMetricMeanDim f Z :=
        limsup_div_negLog_comp_mul (bowenCarathScaleEntropy f Z) (by norm_num)

/-- **Coincidence of Bowen and classical upper metric mean dimensions**:
on any compact forward-invariant subset `Z` under continuous `f`,
`bowenUpperMetricMeanDim f Z = upperMetricMeanDim f Z`. -/
theorem bowenUpperMetricMeanDim_eq_upperMetricMeanDim {f : X → X} (hf_cont : Continuous f)
    {Z : Set X} (hZ_comp : IsCompact Z) (hf_inv : MapsTo f Z Z) :
    bowenUpperMetricMeanDim f Z = upperMetricMeanDim f Z :=
  (bowenUpperMetricMeanDim_eq_upperCapMetricMeanDim hf_cont hZ_comp hf_inv).trans
    (upperCapMetricMeanDim_eq_upperMetricMeanDim f Z)

/-- **Coincidence of Bowen and classical lower metric mean dimensions**:
on any compact forward-invariant subset `Z` under continuous `f`,
`bowenLowerMetricMeanDim f Z = lowerMetricMeanDim f Z`. -/
theorem bowenLowerMetricMeanDim_eq_lowerMetricMeanDim {f : X → X} (hf_cont : Continuous f)
    {Z : Set X} (hZ_comp : IsCompact Z) (hf_inv : MapsTo f Z Z) :
    bowenLowerMetricMeanDim f Z = lowerMetricMeanDim f Z := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · simp
  refine le_antisymm
    ((bowenLowerMetricMeanDim_le_lowerCapMetricMeanDim f Z).trans
      (lowerCapMetricMeanDim_le_lowerMetricMeanDim f Z)) ?_
  calc lowerMetricMeanDim f Z
      = liminf (fun ε : ℝ ↦ upperCapScaleEntropy f Z (2 * ε) / negLogENN ε) (𝓝[>] 0) := by
        simp_rw [lowerMetricMeanDim_def, ← upperCapScaleEntropy_eq_scaleEntropySpan]
        exact (liminf_div_negLog_comp_mul (upperCapScaleEntropy f Z) two_pos).symm
    _ ≤ liminf (fun ε : ℝ ↦ bowenCarathScaleEntropy f Z ((1 / 8 : ℝ) * ε) / negLogENN ε)
          (𝓝[>] 0) := by
        refine liminf_le_liminf ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [show (1 / 8 : ℝ) * ε = ε / 8 by ring]
        exact ENNReal.div_le_div_right
          (upperCapScaleEntropy_le_bowen_compact_invariant hf_cont hZ_comp hZ_ne hf_inv hε) _
    _ = bowenLowerMetricMeanDim f Z :=
        liminf_div_negLog_comp_mul (bowenCarathScaleEntropy f Z) (by norm_num)

/-- **Coincidence of Bowen and lower capacity metric mean dimensions**:
on any compact forward-invariant subset `Z` under continuous `f`,
`bowenLowerMetricMeanDim f Z = lowerCapMetricMeanDim f Z`. -/
theorem bowenLowerMetricMeanDim_eq_lowerCapMetricMeanDim {f : X → X} (hf_cont : Continuous f)
    {Z : Set X} (hZ_comp : IsCompact Z) (hf_inv : MapsTo f Z Z) :
    bowenLowerMetricMeanDim f Z = lowerCapMetricMeanDim f Z :=
  le_antisymm (bowenLowerMetricMeanDim_le_lowerCapMetricMeanDim f Z) <|
    (lowerCapMetricMeanDim_le_lowerMetricMeanDim f Z).trans_eq
      (bowenLowerMetricMeanDim_eq_lowerMetricMeanDim hf_cont hZ_comp hf_inv).symm

/-- Full-space specialization of `Dynamics.bowenUpperMetricMeanDim_eq_upperMetricMeanDim`. -/
theorem bowenUpperMetricMeanDim_univ_eq_upperMetricMeanDim [CompactSpace X] {f : X → X}
    (hf_cont : Continuous f) :
    bowenUpperMetricMeanDim f Set.univ = upperMetricMeanDim f Set.univ :=
  bowenUpperMetricMeanDim_eq_upperMetricMeanDim hf_cont isCompact_univ (mapsTo_univ f _)

/-- Full-space specialization of `Dynamics.bowenLowerMetricMeanDim_eq_lowerMetricMeanDim`. -/
theorem bowenLowerMetricMeanDim_univ_eq_lowerMetricMeanDim [CompactSpace X] {f : X → X}
    (hf_cont : Continuous f) :
    bowenLowerMetricMeanDim f Set.univ = lowerMetricMeanDim f Set.univ :=
  bowenLowerMetricMeanDim_eq_lowerMetricMeanDim hf_cont isCompact_univ (mapsTo_univ f _)

end Coincidence

/-! ## Section 5: Bi-Lipschitz Conjugacy Invariance and Product Subadditivity -/

section BiLipschitzAndProducts

private lemma semiconj_symm_equiv {X Y : Type*} {f : X → X} {g : Y → Y} {e : X ≃ Y}
    (hconj : Function.Semiconj e f g) : Function.Semiconj e.symm g f := fun y ↦
  e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])

private lemma prod_map_iterate_mdim {X Y : Type*} (f : X → X) (g : Y → Y) (k : ℕ) (p : X × Y) :
    (Prod.map f g)^[k] p = (f^[k] p.1, g^[k] p.2) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, ih]; rfl

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma scaleEntropySpan_image_le_of_lipschitz {f : X → X} {g : Y → Y} {φ : X → Y}
    (hconj : Function.Semiconj φ f g) {L : ℝ≥0} (hL : 0 < L) (hlip : LipschitzWith L φ)
    (Z : Set X) (ε : ℝ) :
    scaleEntropySpan g (φ '' Z) ((L : ℝ) * ε) ≤ scaleEntropySpan f Z ε := by
  classical
  refine EReal.toENNReal_le_toENNReal (expGrowthSup_monotone fun n ↦ ENat.toENNReal_mono ?_)
  rw [metricSpanMincard_def, metricSpanMincard_def]
  refine le_iInf₂ fun s hs ↦ ?_
  have hspan : IsMetricSpanning g (φ '' Z) n ((L : ℝ) * ε) (s.image φ : Set Y) := by
    rintro _ ⟨y, hyZ, rfl⟩
    obtain ⟨x, hxs, hyx⟩ := hs y hyZ
    refine ⟨φ x, Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hxs), fun k hk ↦ ?_⟩
    rw [← hconj.iterate_right k y, ← hconj.iterate_right k x]
    exact (hlip.dist_le_mul _ _).trans_lt
      (mul_lt_mul_of_pos_left (hyx k hk) (NNReal.coe_pos.mpr hL))
  exact (iInf₂_le (s.image φ) hspan).trans (Nat.cast_le.mpr Finset.card_image_le)

private lemma bowenCarathScaleEntropy_image_le_of_lipschitz {f : X → X} {g : Y → Y} {φ : X → Y}
    (hconj : Function.Semiconj φ f g) {L : ℝ≥0} (hL : 0 < L) (hlip : LipschitzWith L φ)
    (Z : Set X) (ε : ℝ) :
    bowenCarathScaleEntropy g (φ '' Z) ((L : ℝ) * ε) ≤ bowenCarathScaleEntropy f Z ε := by
  refine threshold_mono_mdim fun s ↦ iSup_mono fun N ↦ ?_
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hN ↦ le_iInf fun hcov ↦ ?_
  let ψ : X × ℕ → Y × ℕ := fun p ↦ (φ p.1, p.2)
  have hψN : ∀ q ∈ ψ '' I, N ≤ q.2 := by rintro _ ⟨p, hp, rfl⟩; exact hN p hp
  have hψcov : φ '' Z ⊆ ⋃ q ∈ ψ '' I, bowenBall g q.2 q.1 ((L : ℝ) * ε) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, hpI, hzp⟩ := mem_iUnion₂.mp (hcov hz)
    refine mem_iUnion₂.mpr ⟨ψ p, ⟨p, hpI, rfl⟩, fun k hk ↦ ?_⟩
    dsimp only [ψ]; rw [← hconj.iterate_right k z, ← hconj.iterate_right k p.1]
    exact (hlip.dist_le_mul _ _).trans_lt
      (mul_lt_mul_of_pos_left (hzp k hk) (NNReal.coe_pos.mpr hL))
  exact (bowenCarathPremeasure_le_tsum (hI.image ψ) hψN hψcov).trans
    (tsum_snd_image_le_mdim ψ (fun _ _ ↦ rfl) (s : ℝ))

private lemma lipschitzWith_symm_of_antilipschitz {e : X ≃ Y} {K : ℝ≥0}
    (hanti : AntilipschitzWith K e) : LipschitzWith K e.symm := fun y₁ y₂ ↦ by
  simpa only [e.apply_symm_apply] using hanti (e.symm y₁) (e.symm y₂)

private lemma upperMetricMeanDim_image_le_of_lipschitz {f : X → X} {g : Y → Y} {φ : X → Y}
    (hconj : Function.Semiconj φ f g) {L : ℝ≥0} (hlip : LipschitzWith L φ) (Z : Set X) :
    upperMetricMeanDim g (φ '' Z) ≤ upperMetricMeanDim f Z := by
  let L' : ℝ≥0 := max L 1
  have hL' : 0 < L' := zero_lt_one.trans_le (le_max_right _ _)
  calc upperMetricMeanDim g (φ '' Z)
      = limsup (fun ε : ℝ ↦ scaleEntropySpan g (φ '' Z) ((L' : ℝ) * ε) / negLogENN ε) (𝓝[>] 0) :=
        (limsup_div_negLog_comp_mul (scaleEntropySpan g (φ '' Z)) (NNReal.coe_pos.mpr hL')).symm
    _ ≤ upperMetricMeanDim f Z :=
        limsup_le_limsup (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right
          (scaleEntropySpan_image_le_of_lipschitz hconj hL' (hlip.weaken (le_max_left _ _)) Z ε) _)

private lemma lowerMetricMeanDim_image_le_of_lipschitz {f : X → X} {g : Y → Y} {φ : X → Y}
    (hconj : Function.Semiconj φ f g) {L : ℝ≥0} (hlip : LipschitzWith L φ) (Z : Set X) :
    lowerMetricMeanDim g (φ '' Z) ≤ lowerMetricMeanDim f Z := by
  let L' : ℝ≥0 := max L 1
  have hL' : 0 < L' := zero_lt_one.trans_le (le_max_right _ _)
  calc lowerMetricMeanDim g (φ '' Z)
      = liminf (fun ε : ℝ ↦ scaleEntropySpan g (φ '' Z) ((L' : ℝ) * ε) / negLogENN ε) (𝓝[>] 0) :=
        (liminf_div_negLog_comp_mul (scaleEntropySpan g (φ '' Z)) (NNReal.coe_pos.mpr hL')).symm
    _ ≤ lowerMetricMeanDim f Z :=
        liminf_le_liminf (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right
          (scaleEntropySpan_image_le_of_lipschitz hconj hL' (hlip.weaken (le_max_left _ _)) Z ε) _)

private lemma bowenUpperMetricMeanDim_image_le_of_lipschitz {f : X → X} {g : Y → Y} {φ : X → Y}
    (hconj : Function.Semiconj φ f g) {L : ℝ≥0} (hlip : LipschitzWith L φ) (Z : Set X) :
    bowenUpperMetricMeanDim g (φ '' Z) ≤ bowenUpperMetricMeanDim f Z := by
  let L' : ℝ≥0 := max L 1
  have hL' : 0 < L' := zero_lt_one.trans_le (le_max_right _ _)
  calc bowenUpperMetricMeanDim g (φ '' Z)
      = limsup (fun ε : ℝ ↦ bowenCarathScaleEntropy g (φ '' Z) ((L' : ℝ) * ε) / negLogENN ε)
          (𝓝[>] 0) :=
        (limsup_div_negLog_comp_mul (bowenCarathScaleEntropy g (φ '' Z))
          (NNReal.coe_pos.mpr hL')).symm
    _ ≤ bowenUpperMetricMeanDim f Z :=
        limsup_le_limsup (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right
          (bowenCarathScaleEntropy_image_le_of_lipschitz hconj hL'
            (hlip.weaken (le_max_left _ _)) Z ε) _)

private lemma bowenLowerMetricMeanDim_image_le_of_lipschitz {f : X → X} {g : Y → Y} {φ : X → Y}
    (hconj : Function.Semiconj φ f g) {L : ℝ≥0} (hlip : LipschitzWith L φ) (Z : Set X) :
    bowenLowerMetricMeanDim g (φ '' Z) ≤ bowenLowerMetricMeanDim f Z := by
  let L' : ℝ≥0 := max L 1
  have hL' : 0 < L' := zero_lt_one.trans_le (le_max_right _ _)
  calc bowenLowerMetricMeanDim g (φ '' Z)
      = liminf (fun ε : ℝ ↦ bowenCarathScaleEntropy g (φ '' Z) ((L' : ℝ) * ε) / negLogENN ε)
          (𝓝[>] 0) :=
        (liminf_div_negLog_comp_mul (bowenCarathScaleEntropy g (φ '' Z))
          (NNReal.coe_pos.mpr hL')).symm
    _ ≤ bowenLowerMetricMeanDim f Z :=
        liminf_le_liminf (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right
          (bowenCarathScaleEntropy_image_le_of_lipschitz hconj hL'
            (hlip.weaken (le_max_left _ _)) Z ε) _)

/-- Bi-Lipschitz conjugacy invariance of `Dynamics.upperMetricMeanDim`. -/
theorem upperMetricMeanDim_biLipschitz_eq {f : X → X} {g : Y → Y} {e : X ≃ Y}
    {K₁ K₂ : ℝ≥0} (hbi : BiLipschitzWith K₁ K₂ e) (hconj : Function.Semiconj e f g) (Z : Set X) :
    upperMetricMeanDim g (e '' Z) = upperMetricMeanDim f Z :=
  le_antisymm (upperMetricMeanDim_image_le_of_lipschitz hconj hbi.2 Z) <| by
    have h := upperMetricMeanDim_image_le_of_lipschitz (semiconj_symm_equiv hconj)
      (lipschitzWith_symm_of_antilipschitz hbi.1) (e '' Z)
    rwa [e.symm_image_image] at h

/-- Bi-Lipschitz conjugacy invariance of `Dynamics.lowerMetricMeanDim`. -/
theorem lowerMetricMeanDim_biLipschitz_eq {f : X → X} {g : Y → Y} {e : X ≃ Y}
    {K₁ K₂ : ℝ≥0} (hbi : BiLipschitzWith K₁ K₂ e) (hconj : Function.Semiconj e f g) (Z : Set X) :
    lowerMetricMeanDim g (e '' Z) = lowerMetricMeanDim f Z :=
  le_antisymm (lowerMetricMeanDim_image_le_of_lipschitz hconj hbi.2 Z) <| by
    have h := lowerMetricMeanDim_image_le_of_lipschitz (semiconj_symm_equiv hconj)
      (lipschitzWith_symm_of_antilipschitz hbi.1) (e '' Z)
    rwa [e.symm_image_image] at h

/-- Bi-Lipschitz conjugacy invariance of `Dynamics.bowenUpperMetricMeanDim`. -/
theorem bowenUpperMetricMeanDim_biLipschitz_eq {f : X → X} {g : Y → Y} {e : X ≃ Y}
    {K₁ K₂ : ℝ≥0} (hbi : BiLipschitzWith K₁ K₂ e) (hconj : Function.Semiconj e f g) (Z : Set X) :
    bowenUpperMetricMeanDim g (e '' Z) = bowenUpperMetricMeanDim f Z :=
  le_antisymm (bowenUpperMetricMeanDim_image_le_of_lipschitz hconj hbi.2 Z) <| by
    have h := bowenUpperMetricMeanDim_image_le_of_lipschitz (semiconj_symm_equiv hconj)
      (lipschitzWith_symm_of_antilipschitz hbi.1) (e '' Z)
    rwa [e.symm_image_image] at h

/-- Bi-Lipschitz conjugacy invariance of `Dynamics.bowenLowerMetricMeanDim`. -/
theorem bowenLowerMetricMeanDim_biLipschitz_eq {f : X → X} {g : Y → Y} {e : X ≃ Y}
    {K₁ K₂ : ℝ≥0} (hbi : BiLipschitzWith K₁ K₂ e) (hconj : Function.Semiconj e f g) (Z : Set X) :
    bowenLowerMetricMeanDim g (e '' Z) = bowenLowerMetricMeanDim f Z :=
  le_antisymm (bowenLowerMetricMeanDim_image_le_of_lipschitz hconj hbi.2 Z) <| by
    have h := bowenLowerMetricMeanDim_image_le_of_lipschitz (semiconj_symm_equiv hconj)
      (lipschitzWith_symm_of_antilipschitz hbi.1) (e '' Z)
    rwa [e.symm_image_image] at h

private lemma metricSpanMincard_prod_le (f : X → X) (g : Y → Y) (Z₁ : Set X) (Z₂ : Set Y)
    (n : ℕ) (ε : ℝ) :
    metricSpanMincard (Prod.map f g) (Z₁ ×ˢ Z₂) n ε ≤
      metricSpanMincard f Z₁ n ε * metricSpanMincard g Z₂ n ε := by
  classical
  rcases Z₁.eq_empty_or_nonempty with rfl | hZ₁; · simp [metricSpanMincard_eq_coverMincard]
  rcases Z₂.eq_empty_or_nonempty with rfl | hZ₂; · simp [metricSpanMincard_eq_coverMincard]
  have h1_pos : metricSpanMincard f Z₁ n ε ≠ 0 := by
    rw [metricSpanMincard_eq_coverMincard]
    exact (coverMincard_eq_zero_iff _ _ _ _).not.mpr hZ₁.ne_empty
  have h2_pos : metricSpanMincard g Z₂ n ε ≠ 0 := by
    rw [metricSpanMincard_eq_coverMincard]
    exact (coverMincard_eq_zero_iff _ _ _ _).not.mpr hZ₂.ne_empty
  rcases eq_top_or_lt_top (metricSpanMincard f Z₁ n ε) with htop | hfin₁
  · rw [htop, ENat.top_mul h2_pos]; exact le_top
  rcases eq_top_or_lt_top (metricSpanMincard g Z₂ n ε) with htop | hfin₂
  · rw [htop, ENat.mul_top h1_pos]; exact le_top
  rw [metricSpanMincard_eq_coverMincard] at hfin₁ hfin₂
  obtain ⟨s₁, hs₁_cov, hs₁_card⟩ := (coverMincard_finite_iff f Z₁ (metricEntourage ε) n).mp hfin₁
  obtain ⟨s₂, hs₂_cov, hs₂_card⟩ := (coverMincard_finite_iff g Z₂ (metricEntourage ε) n).mp hfin₂
  have hspan : IsMetricSpanning (Prod.map f g) (Z₁ ×ˢ Z₂) n ε
      ((s₁ ×ˢ s₂ : Finset (X × Y)) : Set (X × Y)) := by
    rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    obtain ⟨x₁, hx₁, hxy₁⟩ := hs₁_cov hy₁
    obtain ⟨x₂, hx₂, hxy₂⟩ := hs₂_cov hy₂
    refine ⟨(x₁, x₂), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hx₁, hx₂⟩), fun k hk ↦ ?_⟩
    rw [prod_map_iterate_mdim, prod_map_iterate_mdim, Prod.dist_eq]
    have h1 : y₁ ∈ bowenBall f n x₁ ε := (bowenBall_eq_dynEntourage_ball f n x₁ ε).symm ▸ hxy₁
    have h2 : y₂ ∈ bowenBall g n x₂ ε := (bowenBall_eq_dynEntourage_ball g n x₂ ε).symm ▸ hxy₂
    exact max_lt (h1 k hk) (h2 k hk)
  calc metricSpanMincard (Prod.map f g) (Z₁ ×ˢ Z₂) n ε
      ≤ ((s₁ ×ˢ s₂).card : ℕ∞) := iInf₂_le (s₁ ×ˢ s₂) hspan
    _ = (s₁.card : ℕ∞) * (s₂.card : ℕ∞) := by rw [Finset.card_product, Nat.cast_mul]
    _ = metricSpanMincard f Z₁ n ε * metricSpanMincard g Z₂ n ε := by
          rw [metricSpanMincard_eq_coverMincard, metricSpanMincard_eq_coverMincard,
            hs₁_card, hs₂_card]

private lemma scaleEntropySpan_prod_le (f : X → X) (g : Y → Y) (Z₁ : Set X) (Z₂ : Set Y) (ε : ℝ) :
    scaleEntropySpan (Prod.map f g) (Z₁ ×ˢ Z₂) ε ≤
      scaleEntropySpan f Z₁ ε + scaleEntropySpan g Z₂ ε := by
  rcases Z₁.eq_empty_or_nonempty with rfl | hZ₁; · simp
  rcases Z₂.eq_empty_or_nonempty with rfl | hZ₂; · simp
  have hge₁ : (0 : EReal) ≤ expGrowthSup fun n ↦ (metricSpanMincard f Z₁ n ε : ℝ≥0∞) := by
    have h0 : expGrowthSup (fun _ ↦ (1 : ℝ≥0∞)) ≤
        expGrowthSup fun n ↦ (metricSpanMincard f Z₁ n ε : ℝ≥0∞) :=
      expGrowthSup_monotone fun n ↦ by
        rw [metricSpanMincard_eq_coverMincard]
        have h1 : (1 : ℕ∞) ≤ coverMincard f Z₁ (metricEntourage ε) n :=
          Order.one_le_iff_ne_zero.mpr ((coverMincard_eq_zero_iff _ _ _ _).not.mpr hZ₁.ne_empty)
        simpa only [ENat.toENNReal_one] using ENat.toENNReal_mono h1
    rwa [expGrowthSup_const one_ne_zero one_ne_top] at h0
  have hge₂ : (0 : EReal) ≤ expGrowthSup fun n ↦ (metricSpanMincard g Z₂ n ε : ℝ≥0∞) := by
    have h0 : expGrowthSup (fun _ ↦ (1 : ℝ≥0∞)) ≤
        expGrowthSup fun n ↦ (metricSpanMincard g Z₂ n ε : ℝ≥0∞) :=
      expGrowthSup_monotone fun n ↦ by
        rw [metricSpanMincard_eq_coverMincard]
        have h1 : (1 : ℕ∞) ≤ coverMincard g Z₂ (metricEntourage ε) n :=
          Order.one_le_iff_ne_zero.mpr ((coverMincard_eq_zero_iff _ _ _ _).not.mpr hZ₂.ne_empty)
        simpa only [ENat.toENNReal_one] using ENat.toENNReal_mono h1
    rwa [expGrowthSup_const one_ne_zero one_ne_top] at h0
  have hmul : expGrowthSup (fun n ↦ (metricSpanMincard (Prod.map f g) (Z₁ ×ˢ Z₂) n ε : ℝ≥0∞)) ≤
      expGrowthSup (fun n ↦ (metricSpanMincard f Z₁ n ε : ℝ≥0∞)) +
      expGrowthSup (fun n ↦ (metricSpanMincard g Z₂ n ε : ℝ≥0∞)) := by
    refine (expGrowthSup_monotone fun n ↦ ?_).trans
      (expGrowthSup_mul_le (Or.inl (ne_bot_of_le_ne_bot EReal.zero_ne_bot hge₁))
        (Or.inr (ne_bot_of_le_ne_bot EReal.zero_ne_bot hge₂)))
    simpa only [Pi.mul_apply, ENat.toENNReal_mul] using
      ENat.toENNReal_mono (metricSpanMincard_prod_le f g Z₁ Z₂ n ε)
  exact (EReal.toENNReal_le_toENNReal hmul).trans EReal.toENNReal_add_le

/-- **Acevedo's product subadditivity (max product metric)**:
`upperMetricMeanDim (Prod.map f g) (Z₁ ×ˢ Z₂) ≤ upperMetricMeanDim f Z₁ + upperMetricMeanDim g Z₂`.
-/
theorem upperMetricMeanDim_prod_le (f : X → X) (g : Y → Y) (Z₁ : Set X) (Z₂ : Set Y) :
    upperMetricMeanDim (Prod.map f g) (Z₁ ×ˢ Z₂) ≤
      upperMetricMeanDim f Z₁ + upperMetricMeanDim g Z₂ := by
  calc upperMetricMeanDim (Prod.map f g) (Z₁ ×ˢ Z₂)
      ≤ limsup (fun ε : ℝ ↦ (scaleEntropySpan f Z₁ ε + scaleEntropySpan g Z₂ ε) / negLogENN ε)
          (𝓝[>] 0) :=
        limsup_le_limsup (Eventually.of_forall fun ε ↦
          ENNReal.div_le_div_right (scaleEntropySpan_prod_le f g Z₁ Z₂ ε) _)
    _ = limsup (fun ε : ℝ ↦ scaleEntropySpan f Z₁ ε / negLogENN ε +
          scaleEntropySpan g Z₂ ε / negLogENN ε) (𝓝[>] 0) := by simp_rw [ENNReal.add_div]
    _ ≤ upperMetricMeanDim f Z₁ + upperMetricMeanDim g Z₂ := limsup_add_le_ennreal _ _

/-- Equality of `Dynamics.upperMetricMeanDim` between the $\ell^1$ sum product metric
`Metric.sumProdPseudoMetricSpace` and the standard $\ell^\infty$ max product metric. -/
theorem upperMetricMeanDim_prod_sum_eq (h : X × Y → X × Y) (S : Set (X × Y)) :
    @upperMetricMeanDim (X × Y) (Metric.sumProdPseudoMetricSpace X Y) h S =
      upperMetricMeanDim h S := by
  have heq := @upperMetricMeanDim_biLipschitz_eq (X × Y) (X × Y)
    Prod.pseudoMetricSpaceMax (Metric.sumProdPseudoMetricSpace X Y) h h (Equiv.refl (X × Y)) 1 2
    (Metric.biLipschitzWith_id_sumProdPseudoMetricSpace X Y) (fun _ ↦ rfl) S
  have himg : (Equiv.refl (X × Y)) '' S = S := Set.image_id S
  rwa [himg] at heq

/-- **Acevedo's product subadditivity ($\ell^1$ sum product metric)**:
`upperMetricMeanDim (Prod.map f g) (Z₁ ×ˢ Z₂)` under `Metric.sumProdPseudoMetricSpace` is at most
`upperMetricMeanDim f Z₁ + upperMetricMeanDim g Z₂`. -/
theorem upperMetricMeanDim_prod_sum_le (f : X → X) (g : Y → Y) (Z₁ : Set X) (Z₂ : Set Y) :
    @upperMetricMeanDim (X × Y) (Metric.sumProdPseudoMetricSpace X Y) (Prod.map f g) (Z₁ ×ˢ Z₂) ≤
      upperMetricMeanDim f Z₁ + upperMetricMeanDim g Z₂ := by
  rw [upperMetricMeanDim_prod_sum_eq]; exact upperMetricMeanDim_prod_le f g Z₁ Z₂

end BiLipschitzAndProducts

/-! ## Section 6: Shi's Two-Sided Full Shift Formula and Product-of-Shifts Identity -/

section FullShiftFormula

private lemma exists_nat_diam_tail_lt_mdim (K : Type*) [PseudoMetricSpace K] {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N) < ε := by
  have hgeom : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hmul : Tendsto (fun N : ℕ ↦ (Metric.diam (Set.univ : Set K) * 2) * (1 / 2 : ℝ) ^ N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hgeom.const_mul (Metric.diam (Set.univ : Set K) * 2)
  have htend : Tendsto (fun N : ℕ ↦ Metric.diam (Set.univ : Set K) * (2 / (2 : ℝ) ^ N))
      atTop (𝓝 0) := hmul.congr fun N ↦ by rw [one_div, inv_pow]; ring
  exact ((tendsto_order.mp htend).2 ε hε).exists

private lemma sum_Icc_inv_two_pow_le (m : ℕ) :
    (∑ i ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (1 : ℝ) / (2 : ℝ) ^ i.natAbs) ≤ 3 := by
  have hnat : HasSum (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) 2 := by
    simpa only [one_div, inv_pow] using hasSum_geometric_two
  have hsum_int : Summable (fun n : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ n.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa only [Int.natAbs_natCast] using hnat.summable,
      by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hnat.summable⟩
  have htsum : (∑' n : ℤ, (1 : ℝ) / (2 : ℝ) ^ n.natAbs) = 3 := by
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n : ℤ).natAbs) := by
      simpa only [Int.natAbs_natCast] using hnat.summable
    have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) := by
      have heq : (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) =
          fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n + 1) :=
        funext fun n ↦ by rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega]
      rw [heq]; exact (summable_nat_add_iff 1).mpr hnat.summable
    rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ n.natAbs) h1 h2]
    have ht1 : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (n : ℤ).natAbs) = 2 := by
      simpa only [Int.natAbs_natCast] using hnat.tsum_eq
    have ht2 : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) = 1 := by
      have hshift : (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) =
          fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) := funext fun n ↦ by
        rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ']; ring
      rw [hshift, tsum_mul_left, hnat.tsum_eq]; norm_num
    rw [ht1, ht2]; norm_num
  rw [← htsum]
  exact hsum_int.sum_le_tsum (Finset.Icc (-(m : ℤ)) (m : ℤ)) (fun _ _ ↦ by positivity)

private lemma boxDimScaleRatio_eq_ennreal (N : ℝ → ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Metric.boxDimScaleRatio N ε =
      ((ENNReal.ofReal (Real.log (N ε : ℝ)) / negLogENN ε : ℝ≥0∞) : EReal) := by
  rw [Metric.boxDimScaleRatio_apply, negLogENN]
  have hnn : 0 ≤ Real.log (N ε : ℝ) := by
    rcases (N ε).eq_zero_or_pos with hz | hp
    · simp [hz]
    · exact Real.log_nonneg (by exact_mod_cast hp)
  have hdiv_pos : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg h0 h1)
  rw [← ENNReal.ofReal_div_of_pos hdiv_pos, EReal.coe_ennreal_ofReal,
    max_eq_left (div_nonneg hnn hdiv_pos.le)]

private lemma upperMetricMeanDim_twoSidedShift_weighted_ge (K : Type*) [PseudoMetricSpace K]
    [CompactSpace K] :
    Metric.upperBoxDim (Set.univ : Set K) ≤
      @upperMetricMeanDim (ℤ → K) (shiftWeightedPseudoMetricSpace K)
        (twoSidedShift K) Set.univ := by
  classical
  let _ : PseudoMetricSpace (ℤ → K) := shiftWeightedPseudoMetricSpace K
  rcases isEmpty_or_nonempty K with hK_empty | hK_ne
  · have hu : (Set.univ : Set K) = ∅ := eq_empty_of_isEmpty _
    rw [hu, Metric.upperBoxDim_empty]; exact zero_le
  obtain ⟨k₀⟩ := hK_ne
  have hK_tb : TotallyBounded (Set.univ : Set K) := isCompact_univ.totallyBounded
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, ← Metric.eUpperBoxDim_eq_coe_upperBoxDim hK_tb,
    Metric.eUpperBoxDim_eq_limsup_packingNumber hK_tb, upperMetricMeanDim_eq_limsup_sep]
  have hstep : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (Real.log ((Metric.packingNumber ε.toNNReal (Set.univ : Set K)).toNat : ℝ)) ≤
        scaleEntropySep (twoSidedShift K) Set.univ ε := fun ε hε ↦ by
    obtain ⟨G, _, hG_sep, hG_card⟩ :=
      Metric.exists_finset_isSeparated_card_eq_packingNumber hK_tb hε
    have hcard_sep : ∀ n : ℕ, 1 ≤ n →
        ((G.card ^ n : ℕ) : ℕ∞) ≤ metricSepMaxcard (twoSidedShift K) Set.univ n ε := fun n _ ↦ by
      let embed : (Fin n → G) → (ℤ → K) := fun w i ↦
        if hi : 0 ≤ i ∧ i < (n : ℤ) then (w ⟨i.toNat, by omega⟩).val else k₀
      have hinj : Function.Injective embed := fun w₁ w₂ heq ↦ by
        funext j
        have h := congrFun heq (j.val : ℤ)
        have hcond : (0 : ℤ) ≤ (j.val : ℤ) ∧ (j.val : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
        simp only [embed, dite_eq_left hcond] at h
        exact Subtype.ext (by simpa using h)
      let S : Finset (ℤ → K) := (Finset.univ : Finset (Fin n → G)).image embed
      have hS_sep : IsMetricSeparated (twoSidedShift K) Set.univ n ε (S : Set (ℤ → K)) := by
        refine ⟨subset_univ _, fun x hx y hy hxy ↦ ?_⟩
        obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hxy (congrArg embed h))
        refine ⟨j.val, j.isLt, ?_⟩
        have hcoord := div_two_pow_le_shiftWeightedDist
          ((twoSidedShift K)^[j.val] (embed w₁)) ((twoSidedShift K)^[j.val] (embed w₂)) 0
        have hcond : (0 : ℤ) ≤ (j.val : ℤ) ∧ (j.val : ℤ) < (n : ℤ) := ⟨by omega, by omega⟩
        have he1 : ((twoSidedShift K)^[j.val] (embed w₁)) 0 = (w₁ j).val := by
          rw [twoSidedShift_iterate_apply, zero_add]; simp [embed, hcond]
        have he2 : ((twoSidedShift K)^[j.val] (embed w₂)) 0 = (w₂ j).val := by
          rw [twoSidedShift_iterate_apply, zero_add]; simp [embed, hcond]
        rw [he1, he2, Int.natAbs_zero, pow_zero, div_one] at hcoord
        have hdist_gt : ε < dist (w₁ j).val (w₂ j).val := by
          have hed : (ε.toNNReal : ℝ≥0∞) < edist (w₁ j).val (w₂ j).val :=
            hG_sep (w₁ j).property (w₂ j).property (fun h ↦ hj (Subtype.ext h))
          rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le] at hed
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).mp hed
        exact hdist_gt.le.trans hcoord
      have hScard : S.card = G.card ^ n := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
          Fintype.card_coe, Fintype.card_fin]
      exact hScard ▸ (le_iSup₂ (f := fun (s : Finset (ℤ → K))
        (_ : IsMetricSeparated (twoSidedShift K) Set.univ n ε s) ↦ (s.card : ℕ∞)) S hS_sep)
    rcases G.card.eq_zero_or_pos with hG0 | hGpos
    · rw [← hG_card, hG0, Nat.cast_zero, Real.log_zero, ENNReal.ofReal_zero]; exact zero_le
    · have hpow : expGrowthSup (fun n : ℕ ↦ ((G.card : ℝ≥0∞) ^ n)) ≤
          expGrowthSup (fun n : ℕ ↦ (metricSepMaxcard (twoSidedShift K) Set.univ n ε : ℝ≥0∞)) :=
        expGrowthSup_eventually_monotone <| eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have h1 := ENat.toENNReal_mono (hcard_sep n hn)
          rwa [ENat.toENNReal_coe, Nat.cast_pow] at h1⟩
      rw [expGrowthSup_pow] at hpow
      have hlog_eq : ENNReal.log (G.card : ℝ≥0∞) = (Real.log (G.card : ℝ) : EReal) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr hGpos)]
      rw [← hG_card, scaleEntropySep_def, ← EReal.real_coe_toENNReal, ← hlog_eq]
      exact EReal.toENNReal_le_toENNReal hpow
  have hlimsup_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Metric.boxDimScaleRatio (fun r ↦ (Metric.packingNumber r.toNNReal (Set.univ : Set K)).toNat)
        ε ≤ ((scaleEntropySep (twoSidedShift K) Set.univ ε / negLogENN ε : ℝ≥0∞) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [boxDimScaleRatio_eq_ennreal _ hε.1 hε.2, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact ENNReal.div_le_div_right (hstep ε hε.1) _
  calc limsup (Metric.boxDimScaleRatio
          (fun r ↦ (Metric.packingNumber r.toNNReal (Set.univ : Set K)).toNat)) (𝓝[>] 0)
      ≤ limsup (fun ε : ℝ ↦ ((scaleEntropySep (twoSidedShift K) Set.univ ε /
          negLogENN ε : ℝ≥0∞) : EReal)) (𝓝[>] 0) := limsup_le_limsup hlimsup_le
    _ = ((limsup (fun ε : ℝ ↦ scaleEntropySep (twoSidedShift K) Set.univ ε /
          negLogENN ε) (𝓝[>] 0) : ℝ≥0∞) : EReal) := limsup_coe_ennreal_eq _

private lemma upperMetricMeanDim_twoSidedShift_weighted_le (K : Type*) [PseudoMetricSpace K]
    [CompactSpace K] :
    @upperMetricMeanDim (ℤ → K) (shiftWeightedPseudoMetricSpace K) (twoSidedShift K) Set.univ ≤
      Metric.upperBoxDim (Set.univ : Set K) := by
  classical
  let _ : PseudoMetricSpace (ℤ → K) := shiftWeightedPseudoMetricSpace K
  rcases isEmpty_or_nonempty K with hK_empty | hK_ne
  · have hu : (Set.univ : Set (ℤ → K)) = ∅ := eq_empty_of_isEmpty _
    rw [hu, upperMetricMeanDim_empty]; exact zero_le
  obtain ⟨k₀⟩ := hK_ne
  have hK_tb : TotallyBounded (Set.univ : Set K) := isCompact_univ.totallyBounded
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, ← Metric.eUpperBoxDim_eq_coe_upperBoxDim hK_tb,
    Metric.eUpperBoxDim_eq_limsup_coveringNumber hK_tb]
  have hstep : ∀ ε : ℝ, 0 < ε →
      scaleEntropySpan (twoSidedShift K) Set.univ ε ≤
        ENNReal.ofReal (Real.log
          ((Metric.coveringNumber (ε / 12).toNNReal (Set.univ : Set K)).toNat : ℝ)) := fun ε hε ↦ by
    have hr_pos : 0 < (ε / 12).toNNReal := Real.toNNReal_pos.mpr (by positivity)
    have hcov_ne : Metric.coveringNumber (ε / 12).toNNReal (Set.univ : Set K) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        (Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded hr_pos hK_tb)
    obtain ⟨C, _, hC_fin, hC_cov, hC_card⟩ := Metric.exists_set_encard_eq_coveringNumber hcov_ne
    let F : Finset K := hC_fin.toFinset
    have hF_card : F.card = (Metric.coveringNumber (ε / 12).toNNReal (Set.univ : Set K)).toNat := by
      rw [← hC_card, hC_fin.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
    have hF_pos : 0 < F.card := by
      obtain ⟨c, hcC, _⟩ := mem_iUnion₂.mp (hC_cov.subset_iUnion_closedBall (mem_univ k₀))
      exact Finset.card_pos.mpr ⟨c, hC_fin.mem_toFinset.mpr hcC⟩
    obtain ⟨m, hm⟩ := exists_nat_diam_tail_lt_mdim K (half_pos hε)
    have hspan_card : ∀ n : ℕ, 1 ≤ n →
        metricSpanMincard (twoSidedShift K) Set.univ n ε ≤
          ((F.card ^ (n + 2 * m) : ℕ) : ℕ∞) := fun n _ ↦ by
      let W : Finset ℤ := Finset.Icc (-(m : ℤ)) ((n : ℤ) - 1 + (m : ℤ))
      have hW_card : W.card = n + 2 * m := by dsimp only [W]; rw [Int.card_Icc]; omega
      let build : (W → F) → (ℤ → K) := fun w i ↦ if hi : i ∈ W then (w ⟨i, hi⟩).val else k₀
      let S : Finset (ℤ → K) := (Finset.univ : Finset (W → F)).image build
      have hS_span : IsMetricSpanning (twoSidedShift K) Set.univ n ε (S : Set (ℤ → K)) := by
        intro x _
        have hpick : ∀ i : W, ∃ c : F, dist (x i.val) c.val ≤ ε / 12 := fun i ↦ by
          obtain ⟨c, hcC, hxc⟩ :=
            mem_iUnion₂.mp (hC_cov.subset_iUnion_closedBall (mem_univ (x i.val)))
          refine ⟨⟨c, hC_fin.mem_toFinset.mpr hcC⟩, ?_⟩
          simpa [Metric.mem_closedBall, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ ε / 12)]
            using hxc
        choose w hw using hpick
        refine ⟨build w, Finset.mem_coe.mpr (Finset.mem_image_of_mem build (Finset.mem_univ w)),
          fun k hk ↦ ?_⟩
        have hsplit := shiftWeightedDist_le_sum_Icc_add_tail
          ((twoSidedShift K)^[k] x) ((twoSidedShift K)^[k] (build w)) m
        have hsum_le : (∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
            dist (((twoSidedShift K)^[k] x) j) (((twoSidedShift K)^[k] (build w)) j) /
              (2 : ℝ) ^ j.natAbs) ≤ (ε / 12) * 3 := by
          calc ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
                dist (((twoSidedShift K)^[k] x) j) (((twoSidedShift K)^[k] (build w)) j) /
                  (2 : ℝ) ^ j.natAbs
              ≤ ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
                  (ε / 12) * ((1 : ℝ) / (2 : ℝ) ^ j.natAbs) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
                have hjW : j + (k : ℤ) ∈ W := by
                  rw [Finset.mem_Icc] at hj; dsimp only [W]; rw [Finset.mem_Icc]; omega
                rw [show build w (j + (k : ℤ)) = (w ⟨j + (k : ℤ), hjW⟩).val from dite_eq_left hjW,
                  mul_one_div]
                exact div_le_div_of_nonneg_right (hw ⟨j + (k : ℤ), hjW⟩) (by positivity)
            _ = (ε / 12) * ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (1 : ℝ) / (2 : ℝ) ^ j.natAbs := by
                rw [Finset.mul_sum]
            _ ≤ (ε / 12) * 3 :=
                mul_le_mul_of_nonneg_left (sum_Icc_inv_two_pow_le m) (by positivity)
        change shiftWeightedDist ((twoSidedShift K)^[k] x) ((twoSidedShift K)^[k] (build w)) < ε
        linarith
      have hScard : S.card ≤ F.card ^ (n + 2 * m) :=
        Finset.card_image_le.trans_eq (by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hW_card])
      exact (iInf₂_le S hS_span).trans (Nat.cast_le.mpr hScard)
    have hgr : expGrowthSup (fun n ↦ (metricSpanMincard (twoSidedShift K) Set.univ n ε : ℝ≥0∞)) ≤
        ENNReal.log (F.card : ℝ≥0∞) := by
      have hev : (fun n : ℕ ↦ (metricSpanMincard (twoSidedShift K) Set.univ n ε : ℝ≥0∞)) ≤ᶠ[atTop]
          fun n : ℕ ↦ ((F.card : ℝ≥0∞) ^ (2 * m)) * (F.card : ℝ≥0∞) ^ n := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have h1 := ENat.toENNReal_mono (hspan_card n hn)
        rwa [ENat.toENNReal_coe, Nat.cast_pow, pow_add, mul_comm] at h1
      exact (expGrowthSup_le_of_eventually_le (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
        hev).trans_eq expGrowthSup_pow
    have hlog_eq : ENNReal.log (F.card : ℝ≥0∞) = (Real.log (F.card : ℝ) : EReal) := by
      rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr hF_pos)]
    rw [scaleEntropySpan_def, ← hF_card, ← EReal.real_coe_toENNReal, ← hlog_eq]
    exact EReal.toENNReal_le_toENNReal hgr
  let N : ℝ → ℕ := fun r ↦ (Metric.coveringNumber r.toNNReal (Set.univ : Set K)).toNat
  have hle_enn :
      @upperMetricMeanDim (ℤ → K) (shiftWeightedPseudoMetricSpace K) (twoSidedShift K) Set.univ ≤
      limsup (fun ε : ℝ ↦ ENNReal.ofReal (Real.log (N ε : ℝ)) / negLogENN ε) (𝓝[>] 0) := by
    rw [← limsup_div_negLog_comp_mul (fun r ↦ ENNReal.ofReal (Real.log (N r : ℝ)))
      (by norm_num : (0 : ℝ) < 1 / 12)]
    refine limsup_le_limsup ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [N]
    rw [show (1 / 12 : ℝ) * ε = ε / 12 by ring]
    exact ENNReal.div_le_div_right (hstep ε hε) _
  have hcongr :
      (fun ε : ℝ ↦ ((ENNReal.ofReal (Real.log (N ε : ℝ)) / negLogENN ε : ℝ≥0∞) : EReal))
        =ᶠ[𝓝[>] 0] Metric.boxDimScaleRatio N := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact (boxDimScaleRatio_eq_ennreal N hε.1 hε.2).symm
  calc ((@upperMetricMeanDim (ℤ → K) (shiftWeightedPseudoMetricSpace K)
          (twoSidedShift K) Set.univ : ℝ≥0∞) : EReal)
      ≤ ((limsup (fun ε : ℝ ↦ ENNReal.ofReal (Real.log (N ε : ℝ)) / negLogENN ε)
          (𝓝[>] 0) : ℝ≥0∞) : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_enn
    _ = limsup (fun ε : ℝ ↦ ((ENNReal.ofReal (Real.log (N ε : ℝ)) /
          negLogENN ε : ℝ≥0∞) : EReal)) (𝓝[>] 0) := (limsup_coe_ennreal_eq _).symm
    _ = limsup (Metric.boxDimScaleRatio N) (𝓝[>] 0) := limsup_congr hcongr

/-- **Shi's Two-Sided Full Shift Formula**: for any compact pseudometric space `K`
equipped with the dyadically weighted metric `Dynamics.shiftWeightedPseudoMetricSpace K`, the
upper metric mean dimension of the two-sided full shift `Dynamics.twoSidedShift K` equals
`Metric.upperBoxDim (Set.univ : Set K)`. -/
theorem upperMetricMeanDim_twoSidedShift_weighted (K : Type*) [PseudoMetricSpace K]
    [CompactSpace K] :
    @upperMetricMeanDim (ℤ → K) (shiftWeightedPseudoMetricSpace K) (twoSidedShift K) Set.univ =
      Metric.upperBoxDim (Set.univ : Set K) :=
  le_antisymm (upperMetricMeanDim_twoSidedShift_weighted_le K)
    (upperMetricMeanDim_twoSidedShift_weighted_ge K)

/-- **Product-of-shifts exact formula ($\ell^1$ sum product metric)**: on `(ℤ → K) × (ℤ → L)` with
the $\ell^1$ sum of the dyadically weighted metrics on each factor, the upper metric mean dimension
of `Prod.map (twoSidedShift K) (twoSidedShift L)` equals the upper box dimension of `K × L`. -/
theorem upperMetricMeanDim_prod_twoSidedShift_weighted_sum (K L : Type*) [PseudoMetricSpace K]
    [CompactSpace K] [PseudoMetricSpace L] [CompactSpace L] :
    @upperMetricMeanDim ((ℤ → K) × (ℤ → L))
      (@Metric.sumProdPseudoMetricSpace (ℤ → K) (ℤ → L)
        (shiftWeightedPseudoMetricSpace K) (shiftWeightedPseudoMetricSpace L))
      (Prod.map (twoSidedShift K) (twoSidedShift L)) Set.univ =
    @Metric.upperBoxDim (K × L) (Metric.sumProdPseudoMetricSpace K L) Set.univ := by
  let mKL : PseudoMetricSpace (K × L) := Metric.sumProdPseudoMetricSpace K L
  let m1 : PseudoMetricSpace ((ℤ → K) × (ℤ → L)) :=
    @Metric.sumProdPseudoMetricSpace (ℤ → K) (ℤ → L)
      (shiftWeightedPseudoMetricSpace K) (shiftWeightedPseudoMetricSpace L)
  let m2 : PseudoMetricSpace (ℤ → K × L) :=
    @shiftWeightedPseudoMetricSpace (K × L) mKL inferInstance
  let e : ((ℤ → K) × (ℤ → L)) ≃ (ℤ → K × L) :=
    { toFun := fun p n ↦ (p.1 n, p.2 n)
      invFun := fun z ↦ (fun n ↦ (z n).1, fun n ↦ (z n).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hiso : @Isometry ((ℤ → K) × (ℤ → L)) (ℤ → K × L)
      m1.toPseudoEMetricSpace m2.toPseudoEMetricSpace e := by
    refine (@isometry_iff_dist_eq _ _ m1 m2 e).mpr fun p q ↦ ?_
    change @shiftWeightedDist (K × L) mKL (e p) (e q) =
      shiftWeightedDist (K := K) p.1 q.1 + shiftWeightedDist (K := L) p.2 q.2
    rw [shiftWeightedDist_def, shiftWeightedDist_def, shiftWeightedDist_def,
      ← (shiftWeightedDist_summable p.1 q.1).tsum_add (shiftWeightedDist_summable p.2 q.2)]
    refine tsum_congr fun n ↦ ?_
    change (dist (p.1 n) (q.1 n) + dist (p.2 n) (q.2 n)) / (2 : ℝ) ^ n.natAbs =
      dist (p.1 n) (q.1 n) / (2 : ℝ) ^ n.natAbs + dist (p.2 n) (q.2 n) / (2 : ℝ) ^ n.natAbs
    rw [add_div]
  have hbi : @BiLipschitzWith ((ℤ → K) × (ℤ → L)) (ℤ → K × L)
      m1.toPseudoEMetricSpace m2.toPseudoEMetricSpace 1 1 e :=
    @Isometry.biLipschitzWith _ _ m1.toPseudoEMetricSpace m2.toPseudoEMetricSpace e hiso
  have heq := @upperMetricMeanDim_biLipschitz_eq ((ℤ → K) × (ℤ → L)) (ℤ → K × L) m1 m2
    (Prod.map (twoSidedShift K) (twoSidedShift L)) (twoSidedShift (K × L)) e 1 1
    hbi (fun _ ↦ rfl) Set.univ
  have himg : e '' Set.univ = Set.univ := Set.image_univ.trans e.surjective.range_eq
  rw [himg] at heq
  exact heq.symm.trans (@upperMetricMeanDim_twoSidedShift_weighted (K × L) mKL inferInstance)

/-- **Product-of-shifts exact formula ($\ell^\infty$ max product metric)**: on `(ℤ → K) × (ℤ → L)`
with the product max metric of the dyadically weighted metrics, the upper metric mean dimension of
`Prod.map (twoSidedShift K) (twoSidedShift L)` equals `Metric.upperBoxDim (Set.univ : Set (K × L))`.
-/
theorem upperMetricMeanDim_prod_twoSidedShift_weighted_max (K L : Type*) [PseudoMetricSpace K]
    [CompactSpace K] [PseudoMetricSpace L] [CompactSpace L] :
    @upperMetricMeanDim ((ℤ → K) × (ℤ → L))
      (@Prod.pseudoMetricSpaceMax (ℤ → K) (ℤ → L)
        (shiftWeightedPseudoMetricSpace K) (shiftWeightedPseudoMetricSpace L))
      (Prod.map (twoSidedShift K) (twoSidedShift L)) Set.univ =
    Metric.upperBoxDim (Set.univ : Set (K × L)) := by
  rw [← @upperMetricMeanDim_prod_sum_eq (ℤ → K) (ℤ → L)
    (shiftWeightedPseudoMetricSpace K) (shiftWeightedPseudoMetricSpace L)]
  exact (upperMetricMeanDim_prod_twoSidedShift_weighted_sum K L).trans
    (Metric.upperBoxDim_sumProd_eq K L Set.univ)

end FullShiftFormula

/-! ## Section 7: Nontrivial Zero, Positive, and Strict Subadditivity Witnesses -/

section Witnesses

/-- **Zero witness (identity map)**: on any totally bounded subset `Z`, the identity map has zero
upper metric mean dimension. -/
theorem upperMetricMeanDim_id_eq_zero {X : Type*} [PseudoMetricSpace X] {Z : Set X}
    (hZ : TotallyBounded Z) : upperMetricMeanDim (id : X → X) Z = 0 := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · simp
  exact upperMetricMeanDim_eq_zero_of_coverEntropy_lt_top
    (by rw [coverEntropy_eq_zero_of_isometry hZ_ne hZ isometry_id]; exact EReal.zero_lt_top)

/-- **Zero witness (finite-alphabet full shift)**: the two-sided full shift over `Bool` equipped
with the dyadically weighted metric has upper metric mean dimension `0`. -/
theorem upperMetricMeanDim_twoSidedShift_bool_weighted_eq_zero :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    upperMetricMeanDim (twoSidedShift Bool) Set.univ = 0 := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
  change @upperMetricMeanDim (ℤ → Bool) (shiftWeightedPseudoMetricSpace Bool)
    (twoSidedShift Bool) Set.univ = 0
  rw [upperMetricMeanDim_twoSidedShift_weighted Bool]
  exact Set.finite_univ.upperBoxDim_eq_zero

/-- **Positive witness**: there exists a nonempty compact metric space `K` whose two-sided full
shift `(ℤ → K, Dynamics.twoSidedShift K)` (under `Dynamics.shiftWeightedMetricSpace K`) has upper
metric mean dimension equal to `1`. -/
theorem exists_compactSpace_upperMetricMeanDim_twoSidedShift_eq_one :
    ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K) (_ : Nonempty K),
      @upperMetricMeanDim (ℤ → K) (shiftWeightedMetricSpace K).toPseudoMetricSpace
        (twoSidedShift K) Set.univ = 1 := by
  obtain ⟨E, _, mE, hCE, hNE, _, _, _, hE, _, _, _⟩ :=
    Metric.exists_compactSpace_upperBoxDim_prod_eq (β := 1) (γ := 1) (lam := 1)
      zero_le_one zero_le_one (by norm_num) (by norm_num)
  refine ⟨E, mE, hCE, hNE, ?_⟩
  change @upperMetricMeanDim (ℤ → E) (shiftWeightedPseudoMetricSpace E)
    (twoSidedShift E) Set.univ = 1
  rw [upperMetricMeanDim_twoSidedShift_weighted E, hE, ENNReal.ofReal_one]

/-- **Strict product subadditivity witness**: there exist nonempty compact metric spaces `K` and `L`
whose two-sided full shifts satisfy strict product subadditivity (with finite upper metric mean
dimension `1 < 1 + 1`) under the $\ell^1$ sum product metric. -/
theorem exists_compactSpace_upperMetricMeanDim_prod_lt_add :
    ∃ (K L : Type) (_ : MetricSpace K) (_ : CompactSpace K) (_ : Nonempty K)
      (_ : MetricSpace L) (_ : CompactSpace L) (_ : Nonempty L),
      @upperMetricMeanDim ((ℤ → K) × (ℤ → L))
        (@Metric.sumProdPseudoMetricSpace (ℤ → K) (ℤ → L)
          (shiftWeightedPseudoMetricSpace K) (shiftWeightedPseudoMetricSpace L))
        (Prod.map (twoSidedShift K) (twoSidedShift L)) Set.univ <
      @upperMetricMeanDim (ℤ → K) (shiftWeightedPseudoMetricSpace K) (twoSidedShift K) Set.univ +
      @upperMetricMeanDim (ℤ → L) (shiftWeightedPseudoMetricSpace L)
        (twoSidedShift L) Set.univ := by
  obtain ⟨K, L, mK, hCK, hNK, mL, hCL, hNL, hK, hL, _, hKL_sum⟩ :=
    Metric.exists_compactSpace_upperBoxDim_prod_eq (β := 1) (γ := 1) (lam := 1)
      zero_le_one zero_le_one (by norm_num) (by norm_num)
  refine ⟨K, L, mK, hCK, hNK, mL, hCL, hNL, ?_⟩
  rw [upperMetricMeanDim_prod_twoSidedShift_weighted_sum K L,
    upperMetricMeanDim_twoSidedShift_weighted K, upperMetricMeanDim_twoSidedShift_weighted L]
  have h1 : @Metric.upperBoxDim (K × L) (Metric.sumProdPseudoMetricSpace K L) Set.univ = 1 := by
    simpa only [Metric.sumProdMetricSpace_toPseudoMetricSpace, ENNReal.ofReal_one] using hKL_sum
  rw [h1, hK, hL, ENNReal.ofReal_one, one_add_one_eq_two]
  exact ENNReal.one_lt_two

end Witnesses

end Dynamics
