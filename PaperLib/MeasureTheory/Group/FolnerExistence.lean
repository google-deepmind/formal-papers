module

public import PaperLib.MeasureTheory.Group.FoelnerVanHove
public import TauCeti.GroupTheory.Amenable.LocallyCompact

import PaperLib.MeasureTheory.Group.CompactReiter
import PaperLib.MeasureTheory.Group.FolnerSmoothing
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Emerson–Greenleaf Existence of Compact Følner Sequences

Existence of compact left, right, and two-sided Følner sequences on locally compact σ-compact
Hausdorff amenable topological groups under standard Lean axioms via the compact Reiter condition,
convolution
smoothing, and Namioka's layer-cake trick.

## Main declarations

- `MeasureTheory.exists_isCompactLeftFolnerSeq_of_amenable`: every locally compact σ-compact
  Hausdorff amenable group with a regular left Haar measure admits a compact left Følner sequence.
- `MeasureTheory.exists_isCompactRightFolnerSeq_of_amenable`: every locally compact σ-compact
  Hausdorff amenable group with a regular right Haar measure admits a compact right Følner
  sequence.
- `MeasureTheory.exists_isTwoSidedFolnerSeq_of_amenable_unimodular`: every locally compact
  σ-compact Hausdorff amenable unimodular group admits a two-sided compact Følner sequence.
-/

@[expose] public section

open scoped ENNReal NNReal Pointwise Topology symmDiff
open Filter MeasureTheory Set TauCeti

namespace MeasureTheory

/-! ### 1. Emerson–Greenleaf existence of compact Følner sequences -/

section FolnerExistence

open PaperLib.MeasureTheory

private lemma integral_abs_sub_comp_le {G : Type*} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {φ : G → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) {E : Set G} (hEc : IsCompact E)
    {η' : ℝ} (hφ_L1 : ∫ x, |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| ∂μ ≤ η')
    {f : G → G} (hmp : MeasurePreserving f μ μ) :
    ∫ x, |φ (f x) - φ x| ∂μ ≤ 2 * η' + (μ (symmDiff (f ⁻¹' E) E)).toReal := by
  have hEm : MeasurableSet E := hEc.isClosed.measurableSet
  have hE_ne : μ E ≠ ⊤ := hEc.measure_lt_top.ne
  have hφi : Integrable φ μ := hφc.integrable_of_hasCompactSupport hφs
  have hEi : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_indicator_iff hEm).mpr (integrableOn_const (C := (1 : ℝ)) hE_ne)
  have h_f0 : Integrable (fun x ↦ |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x|) μ := (hφi.sub hEi).abs
  have h_f0_f : Integrable (fun x ↦ |φ (f x) - E.indicator (fun _ ↦ (1 : ℝ)) (f x)|) μ :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr h_f0).comp_measurePreserving hmp)
  have hm_fE : MeasurableSet (f ⁻¹' E) := hEm.preimage hmp.measurable
  have hfE_ne : μ (f ⁻¹' E) ≠ ⊤ := by
    rw [hmp.measure_preimage hEm.nullMeasurableSet]; exact hE_ne
  have h_ind_eq : ∀ x, |E.indicator (fun _ ↦ (1 : ℝ)) (f x) - E.indicator (fun _ ↦ (1 : ℝ)) x| =
      (symmDiff (f ⁻¹' E) E).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    by_cases hx1 : f x ∈ E <;> by_cases hx2 : x ∈ E <;>
      simp [hx1, hx2, Set.mem_symmDiff]
  have h_ind_int : Integrable (fun x ↦
      |E.indicator (fun _ ↦ (1 : ℝ)) (f x) - E.indicator (fun _ ↦ (1 : ℝ)) x|) μ := by
    simp_rw [h_ind_eq]
    exact (integrable_indicator_iff (hm_fE.symmDiff hEm)).mpr
      (integrableOn_const (C := (1 : ℝ)) (measure_symmDiff_ne_top hfE_ne hE_ne))
  have h_tri : ∀ x, |φ (f x) - φ x| ≤
      |φ (f x) - E.indicator (fun _ ↦ (1 : ℝ)) (f x)| +
      |E.indicator (fun _ ↦ (1 : ℝ)) (f x) - E.indicator (fun _ ↦ (1 : ℝ)) x| +
      |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| := fun x ↦ by
    have h1 := abs_sub_le (φ (f x)) (E.indicator (fun _ ↦ (1 : ℝ)) (f x)) (φ x)
    have h2 := abs_sub_le (E.indicator (fun _ ↦ (1 : ℝ)) (f x)) (E.indicator (fun _ ↦ (1 : ℝ)) x)
      (φ x)
    rw [abs_sub_comm (E.indicator (fun _ ↦ (1 : ℝ)) x) (φ x)] at h2
    linarith
  have hφ_comp : Integrable (fun x ↦ φ (f x)) μ :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hφi).comp_measurePreserving hmp)
  have hmono := integral_mono (hφ_comp.sub hφi).abs ((h_f0_f.add h_ind_int).add h_f0) h_tri
  simp only [Pi.sub_apply, Pi.add_apply] at hmono
  have h_add1 := integral_add (h_f0_f.add h_ind_int) h_f0
  have h_add2 := integral_add h_f0_f h_ind_int
  simp only [Pi.add_apply] at h_add1 h_add2
  have h_comp_eq : ∫ x, |φ (f x) - E.indicator (fun _ ↦ (1 : ℝ)) (f x)| ∂μ =
      ∫ x, |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| ∂μ := by
    have hg : AEStronglyMeasurable (fun x ↦ |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x|)
        (Measure.map f μ) := by
      rw [hmp.map_eq]; exact h_f0.aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable hg, hmp.map_eq]
  rw [h_add1, h_add2, h_comp_eq] at hmono
  have h_ind_val : ∫ x, |E.indicator (fun _ ↦ (1 : ℝ)) (f x) -
      E.indicator (fun _ ↦ (1 : ℝ)) x| ∂μ = (μ (symmDiff (f ⁻¹' E) E)).toReal := by
    simp_rw [h_ind_eq]
    rw [integral_indicator (hm_fE.symmDiff hEm), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]
  rw [h_ind_val] at hmono
  linarith

private lemma exists_compact_leftFolner_of_base_set {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {k : G → ℝ} (hkc : Continuous k)
    (hks : HasCompactSupport k) (hk0_le : ∀ y, 0 ≤ k y) (hk1 : ∫ y, k y ∂μ = 1) {V : Set G}
    (hVL : ∀ v ∈ V,
      ‖Lp.leftTranslation μ 1 ℝ v⁻¹ ((hkc.integrable_of_hasCompactSupport hks).toL1 k) -
        (hkc.integrable_of_hasCompactSupport hks).toL1 k‖ < 1 / 16)
    (hV_inv_mem : ∀ v ∈ V, v⁻¹ ∈ V) {K : Set G} (hKc : IsCompact K) (hKne : K.Nonempty)
    {S : Finset G} (hK_cov : K ⊆ ⋃ s ∈ S, (s * ·) '' V) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 8) (hδ2 : δ ≤ ε / (8 * (32 * (S.card : ℝ) + 16))) {E : Set G}
    (hEc : IsCompact E) (hE_pos : 0 < μ E)
    (hI_lt : (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal < δ * (μ E).toReal)
    (hS_lt : ∑ s ∈ S, (μ (symmDiff (s • E) E)).toReal < δ * (μ E).toReal) :
    ∃ F : Set G, IsCompact F ∧ 0 < μ F ∧ (μ (symmDiff (K * F) F)).toReal < ε * (μ F).toReal := by
  have hE_ne : μ E ≠ ⊤ := hEc.measure_lt_top.ne
  have hE_toReal_pos : 0 < (μ E).toReal := ENNReal.toReal_pos hE_pos.ne' hE_ne
  have h_smul_eq : ∀ s : G, (fun x ↦ s⁻¹ * x) ⁻¹' E = s • E := fun s ↦ by
    ext x; exact (Set.mem_smul_set_iff_inv_smul_mem (a := s) (A := E)).symm
  obtain ⟨φ, hφc, hφs, _, hφ_V, hφ_L1⟩ :=
    exists_smooth_left_approx hkc hks hk0_le hk1 (V := V) hVL hEc
      (gap := δ * (μ E).toReal) (mul_pos hδ hE_toReal_pos)
  let η' : ℝ := 2 * δ * (μ E).toReal
  have hφ_L1' : ∫ x, |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| ∂μ ≤ η' := by
    dsimp only [η']; linarith
  have hη'_small : 2 * η' ≤ (1 / 2) * (μ E).toReal := by
    have hδ4 : 4 * δ ≤ 1 / 2 := by linarith
    calc 2 * η' = 4 * δ * (μ E).toReal := by dsimp only [η']; ring
      _ ≤ (1 / 2) * (μ E).toReal := mul_le_mul_of_nonneg_right hδ4 hE_toReal_pos.le
  obtain ⟨hF_comp, hF_pos, hE_sub_F, hB_le⟩ :=
    superlevel_pos_and_band_le hφc hφs hEc (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) hφ_L1' (by linarith)
  let F : Set G := {x | 1 / 2 ≤ φ x}
  have hE_le_F : (μ E).toReal ≤ 2 * (μ F).toReal := by
    have hdiv : η' / (1 - (1 / 2 : ℝ)) = 2 * η' := by ring
    linarith
  rw [show min (1 / 4 : ℝ) (1 - 1 / 2) = 1 / 4 by norm_num] at hB_le
  have hV_inv : ∀ v ∈ V, ∀ x, |φ (v⁻¹ * x) - φ x| < 1 / 8 := fun v hv x ↦ by
    linarith [hφ_V v⁻¹ (hV_inv_mem v hv) x]
  have hKF_le := measure_leftProduct_symmDiff_le (μ := μ) hφc hφs hKc hKne hK_cov
    (a := 1 / 4) (b := 1 / 2) (r := 1 / 8) (by norm_num) (by norm_num)
    fun v hv x ↦ (hV_inv v hv x).le
  rw [show (1 / 2 - 1 / 4 - 1 / 8 : ℝ)⁻¹ = 8 by norm_num] at hKF_le
  have hφ_int_s : ∀ s : G, ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ ≤
      2 * η' + (μ (symmDiff (s • E) E)).toReal := fun s ↦
    (h_smul_eq s) ▸ integral_abs_sub_comp_le hφc hφs hEc hφ_L1' (measurePreserving_mul_left μ s⁻¹)
  have hsum_s : ∑ s ∈ S, ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ ≤
      (4 * (S.card : ℝ) + 1) * δ * (μ E).toReal := by
    calc ∑ s ∈ S, ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ
        ≤ ∑ s ∈ S, (2 * η' + (μ (symmDiff (s • E) E)).toReal) :=
          Finset.sum_le_sum fun s _ ↦ hφ_int_s s
      _ = (S.card : ℝ) * (2 * η') + ∑ s ∈ S, (μ (symmDiff (s • E) E)).toReal := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * (4 * δ * (μ E).toReal) + δ * (μ E).toReal := by
          dsimp only [η']; linarith
      _ = (4 * (S.card : ℝ) + 1) * δ * (μ E).toReal := by ring
  let Ctot : ℝ := 32 * (S.card : ℝ) + 16
  have hCtot_pos : 0 < Ctot := by dsimp only [Ctot]; positivity
  have hF_toReal_pos : 0 < (μ F).toReal := ENNReal.toReal_pos hF_pos.ne' hF_comp.measure_lt_top.ne
  have h_final : (μ (symmDiff (K * F) F)).toReal ≤ 4 * Ctot * δ * (μ F).toReal := by
    have h1 : (μ {x | 1 / 4 < φ x ∧ φ x < 1 / 2}).toReal ≤ 8 * δ * (μ E).toReal := by
      dsimp only [η'] at hB_le; linarith
    have h2 : (μ (symmDiff (K * F) F)).toReal ≤ 2 * Ctot * δ * (μ E).toReal := by
      dsimp only [Ctot]
      calc (μ (symmDiff (K * F) F)).toReal
          ≤ 2 * ((μ {x | 1 / 4 < φ x ∧ φ x < 1 / 2}).toReal +
              8 * ∑ s ∈ S, ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ) := hKF_le
        _ ≤ 2 * (8 * δ * (μ E).toReal + 8 * ((4 * (S.card : ℝ) + 1) * δ * (μ E).toReal)) := by
            linarith
        _ = 2 * (32 * (S.card : ℝ) + 16) * δ * (μ E).toReal := by ring
    calc (μ (symmDiff (K * F) F)).toReal
        ≤ 2 * Ctot * δ * (μ E).toReal := h2
      _ ≤ 2 * Ctot * δ * (2 * (μ F).toReal) := by
          refine mul_le_mul_of_nonneg_left hE_le_F (by linarith [mul_pos hCtot_pos hδ])
      _ = 4 * Ctot * δ * (μ F).toReal := by ring
  have h_eps : 4 * Ctot * δ ≤ ε / 2 := by
    have hδ_le : δ ≤ ε / (8 * Ctot) := hδ2
    calc 4 * Ctot * δ ≤ 4 * Ctot * (ε / (8 * Ctot)) :=
          mul_le_mul_of_nonneg_left hδ_le (by linarith)
      _ = ε / 2 := by
          have hne : Ctot ≠ 0 := hCtot_pos.ne'
          rw [show 4 * Ctot * (ε / (8 * Ctot)) = (Ctot / Ctot) * (ε / 2) by ring_nf,
            div_self hne, one_mul]
  have h_lt : (μ (symmDiff (K * F) F)).toReal < ε * (μ F).toReal :=
    h_final.trans_lt ((mul_le_mul_of_nonneg_right h_eps hF_toReal_pos.le).trans_lt
      (mul_lt_mul_of_pos_right (half_lt_self hε) hF_toReal_pos))
  exact ⟨F, hF_comp, hF_pos, h_lt⟩

private lemma exists_compact_leftFolner_set {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Amenable G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {K : Set G} (hKc : IsCompact K) (hKne : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set G, IsCompact F ∧ 0 < μ F ∧ (μ (symmDiff (K * F) F)).toReal < ε * (μ F).toReal := by
  classical
  obtain ⟨U, hUc, hU_mem⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨k, hk0_le, hk_supp, hk1⟩ :=
    exists_nonneg_tsupport_subset_integral_eq_one μ (x₀ := (1 : G)) hU_mem
  have hkc : Continuous k := k.continuous
  have hks : HasCompactSupport k := k.hasCompactSupport
  have hki : Integrable k μ := hkc.integrable_of_hasCompactSupport (μ := μ) hks
  let kL1 := hki.toL1 k
  have hV_mem : {v : G | ‖Lp.leftTranslation μ 1 ℝ v⁻¹ kL1 - kL1‖ < 1 / 16} ∈ 𝓝 (1 : G) := by
    have hcont := (Lp.continuous_leftTranslation_apply (𝕜 := ℝ) ENNReal.one_ne_top kL1).comp
      continuous_inv
    have hlim := Metric.tendsto_nhds.mp (hcont.tendsto 1) (1 / 16) (by norm_num)
    filter_upwards [hlim] with v hv
    simpa [dist_eq_norm] using hv
  obtain ⟨V₀, hV₀_sub, hV₀_open, h1V₀⟩ := mem_nhds_iff.mp hV_mem
  let V : Set G := V₀ ∩ V₀⁻¹
  have hV_open : IsOpen V := hV₀_open.inter hV₀_open.inv
  have h1V : (1 : G) ∈ V := ⟨h1V₀, by simpa using h1V₀⟩
  obtain ⟨S0, hS0_sub, hS0_fin, hS0_cov⟩ := hKc.elim_finite_subcover_image
    (fun s _ ↦ (Homeomorph.mulLeft s).isOpenMap V hV_open)
    (fun g hg ↦ mem_iUnion₂.mpr ⟨g, hg, 1, h1V, mul_one g⟩)
  let S : Finset G := hS0_fin.toFinset
  have hK_cov : K ⊆ ⋃ s ∈ S, (s * ·) '' V := fun g hg ↦ by
    obtain ⟨s, hs0, v, hvV, rfl⟩ := mem_iUnion₂.mp (hS0_cov hg)
    exact mem_iUnion₂.mpr ⟨s, hS0_fin.mem_toFinset.mpr hs0, v, hvV, rfl⟩
  let Ctot : ℝ := 32 * (S.card : ℝ) + 16
  let δ : ℝ := min (1 / 8) (ε / (8 * Ctot))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  let η : ℝ := (δ / 2) / (1 + (S.card : ℝ))
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  obtain ⟨h, hhc, hhs, hh0, hh1, hhK⟩ :=
    exists_compact_reiter_of_amenable (μ := μ) (hKc.union hUc) hη
  have hhi : Integrable h μ := hhc.integrable_of_hasCompactSupport (μ := μ) hhs
  obtain ⟨M0, hM0⟩ := hhc.bounded_above_of_compact_support hhs
  let M : ℝ := max M0 1
  have hM : ∀ x, h x ≤ M := fun x ↦ (Real.norm_of_nonneg (hh0 x) ▸ hM0 x).trans (le_max_left _ _)
  have hsymm_left_cont : ∀ {E : Set G}, IsCompact E → μ E ≠ ⊤ →
      Continuous fun y : G ↦ (μ (symmDiff ((fun x ↦ y⁻¹ * x) ⁻¹' E) E)).toReal := by
    intro E hEc hE_ne
    have heq : (fun y : G ↦ (μ (symmDiff ((fun x ↦ y⁻¹ * x) ⁻¹' E) E)).toReal) =
        fun y : G ↦ (μ (symmDiff (y • E) E)).toReal := by
      ext y; congr 3; ext x; exact (Set.mem_smul_set_iff_inv_smul_mem (a := y) (A := E)).symm
    rw [heq]
    exact continuous_measure_symmDiff_left hEc.isClosed.measurableSet hE_ne
  let F₀ : ℝ → G → ℝ≥0∞ := fun t y ↦
    ENNReal.ofReal (k y) *
      (if 0 < t then μ (symmDiff ((fun x ↦ y⁻¹ * x) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) else 0)
  let G₀ : G → ℝ → ℝ≥0∞ := fun s t ↦
    if 0 < t then μ (symmDiff ((fun x ↦ s⁻¹ * x) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) else 0
  have hG₀m : ∀ s : G, Measurable (G₀ s) := fun s ↦
    (measurable_prod_measure_symmDiff_preimage hhc hhs
      (fun y ↦ measurePreserving_mul_left μ y⁻¹) hsymm_left_cont).comp
      (measurable_id.prodMk measurable_const)
  have hF₀m : Measurable (Function.uncurry F₀) :=
    ((hkc.measurable.comp measurable_snd).ennreal_ofReal).mul
      (measurable_prod_measure_symmDiff_preimage hhc hhs
        (fun y ↦ measurePreserving_mul_left μ y⁻¹) hsymm_left_cont)
  let Φ : ℝ → ℝ≥0∞ := fun t ↦ (∫⁻ y, F₀ t y ∂μ) + ∑ s ∈ S, G₀ s t
  have hΦ_int : ∫⁻ t in Ioc 0 M, Φ t ≤ ENNReal.ofReal (δ / 2) := by
    have hL1 : ∫⁻ t in Ioc 0 M, ∫⁻ y, F₀ t y ∂μ ≤ ENNReal.ofReal η := by
      have heq : ∫⁻ t in Ioc 0 M, ∫⁻ y, F₀ t y ∂μ =
          ∫⁻ t in Ioc 0 M, ∫⁻ y, ENNReal.ofReal (k y) *
            μ (symmDiff ((fun x ↦ y⁻¹ * x) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) ∂μ := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
        simp [F₀, ht.1]
      rw [heq]
      refine lintegral_Ioc_weighted_symmDiff_le (f := fun y x ↦ y⁻¹ * x) hkc (fun y ↦ hk0_le y)
        hk1 hki hhc hhs hhi hh0 hM (fun y ↦ measurePreserving_mul_left μ y⁻¹) hsymm_left_cont
        (fun y hy ↦ (hhK y (Or.inr (hk_supp hy))).le)
    have hL2 : ∫⁻ t in Ioc 0 M, ∑ s ∈ S, G₀ s t ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal η := by
      rw [lintegral_finsetSum _ fun s _ ↦ hG₀m s]
      calc ∑ s ∈ S, ∫⁻ t in Ioc 0 M, G₀ s t
          = ∑ s ∈ S, ∫⁻ t in Ioc 0 M,
              μ (symmDiff ((fun x ↦ s⁻¹ * x) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
            simp [G₀, ht.1]
        _ = ∑ s ∈ S, ENNReal.ofReal (∫ x, |h (s⁻¹ * x) - h x| ∂μ) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            exact lintegral_Ioc_measure_symmDiff_preimage_eq hhc.measurable hhi hh0 hM
              (measurePreserving_mul_left μ s⁻¹)
        _ ≤ ∑ _ ∈ S, ENNReal.ofReal η := Finset.sum_le_sum fun s hs ↦
            ENNReal.ofReal_le_ofReal
              (hhK s (Or.inl (hS0_sub (hS0_fin.mem_toFinset.mp hs)))).le
        _ = (S.card : ℝ≥0∞) * ENNReal.ofReal η := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∫⁻ t in Ioc 0 M, Φ t
        = (∫⁻ t in Ioc 0 M, ∫⁻ y, F₀ t y ∂μ) +
            ∫⁻ t in Ioc 0 M, ∑ s ∈ S, G₀ s t :=
          lintegral_add_left (Measurable.lintegral_prod_right' hF₀m) _
      _ ≤ ENNReal.ofReal η + (S.card : ℝ≥0∞) * ENNReal.ofReal η := add_le_add hL1 hL2
      _ = (1 + (S.card : ℝ≥0∞)) * ENNReal.ofReal η := by ring
      _ = ENNReal.ofReal ((1 + (S.card : ℝ)) * η) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (δ / 2) := by
          have hne : (1 + (S.card : ℝ)) ≠ 0 := by positivity
          dsimp only [η]; rw [mul_div_cancel₀ _ hne]
  have hΦ_lt : ∫⁻ t in Ioc 0 M, Φ t < ENNReal.ofReal δ * ENNReal.ofReal (∫ x, h x ∂μ) := by
    rw [hh1, ENNReal.ofReal_one, mul_one]
    exact hΦ_int.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ))
  obtain ⟨t, ht_Ioc, ht_lt⟩ :=
    exists_mem_Ioc_lt_mul_measure hhc.measurable hhi hh0 hM hΦ_lt
  let E : Set G := {x | t ≤ h x}
  have hEc : IsCompact E :=
    hhs.isCompact.of_isClosed_subset (isClosed_le continuous_const hhc) fun x hx ↦ by
      by_contra hx_not
      linarith [image_eq_zero_of_notMem_tsupport hx_not, show t ≤ h x from hx, ht_Ioc.1]
  have hE_ne : μ E ≠ ⊤ := hEc.measure_lt_top.ne
  have hE_pos : 0 < μ E := by
    by_contra h0
    have h0' : μ E = 0 := le_antisymm (not_lt.mp h0) bot_le
    simp [E, h0'] at ht_lt
  have hE_toReal_pos : 0 < (μ E).toReal := ENNReal.toReal_pos hE_pos.ne' hE_ne
  have hΦ_ne_top : Φ t ≠ ⊤ :=
    ne_top_of_lt (ht_lt.trans (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE_ne.lt_top))
  have h_smul_eq : ∀ s : G, (fun x ↦ s⁻¹ * x) ⁻¹' E = s • E := fun s ↦ by
    ext x; exact (Set.mem_smul_set_iff_inv_smul_mem (a := s) (A := E)).symm
  have hΦ_toReal :
      (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal +
        ∑ s ∈ S, (μ (symmDiff (s • E) E)).toReal < δ * (μ E).toReal := by
    have h1 : Φ t = (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ) +
        ∑ s ∈ S, μ (symmDiff (s • E) E) := by
      dsimp only [Φ]
      congr 1
      · refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [F₀, ht_Ioc.1, ↓reduceIte]
        rw [show (fun x ↦ y⁻¹ * x) ⁻¹' {x | t ≤ h x} = y • E from h_smul_eq y]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [G₀, ht_Ioc.1, ↓reduceIte]
        rw [show (fun x ↦ s⁻¹ * x) ⁻¹' {x | t ≤ h x} = s • E from h_smul_eq s]
    have hlt' := ENNReal.toReal_strict_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_ne) ht_lt
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, h1] at hlt'
    have hne1 : ∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ ≠ ⊤ := by
      intro htop; rw [h1, htop, top_add] at hΦ_ne_top; exact hΦ_ne_top rfl
    have hne2 : ∀ s ∈ S, μ (symmDiff (s • E) E) ≠ ⊤ := fun s _ ↦
      measure_symmDiff_ne_top (by rw [← h_smul_eq s, measure_preimage_mul]; exact hE_ne) hE_ne
    rw [ENNReal.toReal_add hne1 (ENNReal.sum_ne_top.mpr hne2), ENNReal.toReal_sum hne2] at hlt'
    exact hlt'
  have hI_lt : (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal <
      δ * (μ E).toReal := by
    have hsum0 : 0 ≤ ∑ s ∈ S, (μ (symmDiff (s • E) E)).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    linarith
  have hS_lt : ∑ s ∈ S, (μ (symmDiff (s • E) E)).toReal < δ * (μ E).toReal := by
    linarith [ENNReal.toReal_nonneg
      (a := ∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ)]
  exact exists_compact_leftFolner_of_base_set μ hkc hks hk0_le hk1 (V := V)
    (fun v hv ↦ hV₀_sub hv.1) (fun v hv ↦ ⟨by simpa using hv.2, by simpa using hv.1⟩)
    hKc hKne hK_cov hε hδ (min_le_left _ _) (min_le_right _ _) hEc hE_pos hI_lt hS_lt

private lemma measure_leftProduct_symmDiff_mono {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsHaarMeasure] {C K F : Set G} (hCne : C.Nonempty) (hFc : IsCompact F) (hCK : C ⊆ K) :
    μ (symmDiff (C * F) F) ≤ 2 * μ (symmDiff (K * F) F) := by
  obtain ⟨c₀, hc₀⟩ := hCne
  have hF_ne : μ F ≠ ⊤ := hFc.measure_lt_top.ne
  have hsub1 : F \ (C * F) ⊆ F \ (c₀ • F) :=
    Set.sdiff_subset_sdiff_right fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
      exact Set.mem_mul.mpr ⟨c₀, hc₀, y, hy, rfl⟩
  have h_eq : μ (F \ (c₀ • F)) = μ ((c₀ • F) \ F) := by
    have hmF : MeasurableSet F := hFc.isClosed.measurableSet
    have hmcF : MeasurableSet (c₀ • F) := (hFc.smul c₀).isClosed.measurableSet
    have hdisj1 : Disjoint (F \ (c₀ • F)) (F ∩ (c₀ • F)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    have hdisj2 : Disjoint ((c₀ • F) \ F) (F ∩ (c₀ • F)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
    have h1 : μ (F \ (c₀ • F)) + μ (F ∩ (c₀ • F)) = μ F := by
      rw [← measure_union hdisj1 (hmF.inter hmcF), sdiff_union_inter]
    have h2 : μ ((c₀ • F) \ F) + μ (F ∩ (c₀ • F)) = μ (c₀ • F) := by
      rw [← measure_union hdisj2 (hmF.inter hmcF)]
      congr 1; ext x; by_cases hx1 : x ∈ F <;> by_cases hx2 : x ∈ c₀ • F <;> simp [hx1, hx2]
    have h_smul : μ (c₀ • F) = μ F := by
      rw [show c₀ • F = (fun x ↦ c₀⁻¹ * x) ⁻¹' F from by
        ext x; exact Set.mem_smul_set_iff_inv_smul_mem, measure_preimage_mul]
    exact (ENNReal.add_left_inj (ne_top_of_le_ne_top hF_ne
      (measure_mono inter_subset_left))).mp (h1.trans (h_smul.symm.trans h2.symm))
  have hsub2 : (c₀ • F) \ F ⊆ (K * F) \ F :=
    Set.sdiff_subset_sdiff_left fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
      exact Set.mem_mul.mpr ⟨c₀, hCK hc₀, y, hy, rfl⟩
  have hdiff1 : μ ((C * F) \ F) ≤ μ (symmDiff (K * F) F) :=
    measure_mono (Set.sdiff_subset_sdiff_left (mul_subset_mul_right hCK) |>.trans subset_union_left)
  have hdiff2 : μ (F \ (C * F)) ≤ μ (symmDiff (K * F) F) :=
    (measure_mono hsub1).trans <| h_eq.le.trans <| (measure_mono hsub2).trans <|
      measure_mono subset_union_left
  calc μ (symmDiff (C * F) F)
      ≤ μ ((C * F) \ F) + μ (F \ (C * F)) := measure_union_le _ _
    _ ≤ μ (symmDiff (K * F) F) + μ (symmDiff (K * F) F) := add_le_add hdiff1 hdiff2
    _ = 2 * μ (symmDiff (K * F) F) := (two_mul _).symm

/-- **Emerson–Greenleaf existence theorem (left Følner sequence)**: every locally compact
σ-compact Hausdorff amenable topological group equipped with a regular left Haar measure `μ` admits
a compact left Følner sequence. -/
theorem exists_isCompactLeftFolnerSeq_of_amenable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Amenable G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] :
    ∃ F : ℕ → Set G, IsCompactLeftFolnerSeq μ F := by
  let K₀ : CompactExhaustion G := CompactExhaustion.choice G
  let K : ℕ → Set G := fun n ↦ insert (1 : G) (K₀ n)
  have hKc : ∀ n, IsCompact (K n) := fun n ↦ (K₀.isCompact n).insert 1
  have hKne : ∀ n, (K n).Nonempty := fun n ↦ ⟨1, mem_insert 1 _⟩
  choose F hFc hFpos hFlt using fun n : ℕ ↦
    exists_compact_leftFolner_set μ (hKc n) (hKne n) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨F, hFc, hFpos, fun C hCc hCne ↦ ?_⟩
  obtain ⟨N, hCN⟩ := K₀.exists_superset_of_isCompact hCc
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop N] with n hn
  have hCK : C ⊆ K n := hCN.trans ((K₀.subset hn).trans (subset_insert 1 _))
  have hsymm_ne : μ (symmDiff (K n * F n) (F n)) ≠ ⊤ :=
    measure_symmDiff_ne_top ((hKc n).mul (hFc n)).measure_lt_top.ne (hFc n).measure_lt_top.ne
  have hF_toReal_pos : 0 < (μ (F n)).toReal :=
    ENNReal.toReal_pos (hFpos n).ne' (hFc n).measure_lt_top.ne
  have hmono : (μ (symmDiff (C * F n) (F n))).toReal ≤
      2 * (μ (symmDiff (K n * F n) (F n))).toReal := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hsymm_ne)
      (measure_leftProduct_symmDiff_mono (μ := μ) hCne (hFc n) hCK)
  calc (μ (symmDiff (C * F n) (F n))).toReal / (μ (F n)).toReal
      ≤ (2 * (μ (symmDiff (K n * F n) (F n))).toReal) / (μ (F n)).toReal :=
        div_le_div_of_nonneg_right hmono hF_toReal_pos.le
    _ = 2 * ((μ (symmDiff (K n * F n) (F n))).toReal / (μ (F n)).toReal) := by ring
    _ ≤ 2 * (1 / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hF_toReal_pos).mpr (hFlt n).le) (by norm_num)

/-- **Emerson–Greenleaf existence theorem (right Følner sequence)**: every locally compact
σ-compact Hausdorff amenable topological group equipped with a regular right Haar measure `μ`
admits a compact right Følner sequence. -/
theorem exists_isCompactRightFolnerSeq_of_amenable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Amenable G] (μ : Measure G) [μ.IsMulRightInvariant]
    [μ.IsOpenPosMeasure] [μ.Regular] :
    ∃ F : ℕ → Set G, IsCompactRightFolnerSeq μ F := by
  have : μ.inv.IsHaarMeasure := {}
  obtain ⟨F, hF⟩ := exists_isCompactLeftFolnerSeq_of_amenable μ.inv
  refine ⟨fun n ↦ (F n)⁻¹, fun n ↦ (hF.isCompact n).inv, fun n ↦ ?_, fun K hKc hKne ↦ ?_⟩
  · simpa [Measure.inv_apply] using hF.measure_pos n
  · have hmul_inv : ∀ n, (F n)⁻¹ * K = (K⁻¹ * F n)⁻¹ := fun n ↦ by
      ext x
      simp only [Set.mem_mul, Set.mem_inv]
      constructor
      · rintro ⟨a, ha, k, hk, rfl⟩
        exact ⟨k⁻¹, by simpa using hk, a⁻¹, ha, by simp [mul_inv_rev]⟩
      · rintro ⟨u, hu, a, ha, hua⟩
        exact ⟨a⁻¹, by simpa using ha, u⁻¹, hu, by
          calc a⁻¹ * u⁻¹ = (u * a)⁻¹ := (mul_inv_rev u a).symm
            _ = x := by rw [hua, inv_inv]⟩
    have hsymm_eq : ∀ n, symmDiff ((F n)⁻¹ * K) (F n)⁻¹ = (symmDiff (K⁻¹ * F n) (F n))⁻¹ := by
      intro n
      rw [hmul_inv n]
      ext x
      simp only [Set.mem_symmDiff, Set.mem_inv]
    refine (hF.tendsto_symmDiff_div hKc.inv hKne.inv).congr fun n ↦ ?_
    rw [hsymm_eq n, ← Measure.inv_apply μ, ← Measure.inv_apply μ (F n)]

private lemma exists_smooth_two_sided_approx {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    [μ.IsMulRightInvariant] {k : G → ℝ} (hkc : Continuous k) (hks : HasCompactSupport k)
    (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∫ y, k y ∂μ = 1) {V : Set G}
    (hVL : ∀ v ∈ V,
      ‖Lp.leftTranslation μ 1 ℝ v⁻¹ ((hkc.integrable_of_hasCompactSupport hks).toL1 k) -
        (hkc.integrable_of_hasCompactSupport hks).toL1 k‖ < 1 / 16)
    (hVR : ∀ v ∈ V,
      ‖Lp.rightTranslation μ 1 ℝ v⁻¹ ((hkc.integrable_of_hasCompactSupport hks).toL1 k) -
        (hkc.integrable_of_hasCompactSupport hks).toL1 k‖ < 1 / 16)
    {E : Set G} (hEc : IsCompact E) {gap : ℝ} (hgap : 0 < gap) :
    ∃ φ : G → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ v ∈ V, ∀ x, |φ (v * x) - φ x| < 1 / 16) ∧
      (∀ v ∈ V, ∀ x, |φ (x * v⁻¹) - φ x| < 1 / 8) ∧
      ∫ x, |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| ∂μ ≤
        gap + (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal +
          (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal := by
  have hki : Integrable k μ := hkc.integrable_of_hasCompactSupport (μ := μ) hks
  let kL1 := hki.toL1 k
  have hEm : MeasurableSet E := hEc.isClosed.measurableSet
  have hE_ne : μ E ≠ ⊤ := hEc.measure_lt_top.ne
  let eL1 : Lp ℝ 1 μ := indicatorConstLp 1 hEm hE_ne (1 : ℝ)
  have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℝ) (μ := μ) ENNReal.one_ne_top
  obtain ⟨uu, huu_mem, huu_dist⟩ :=
    Metric.mem_closure_iff.mp (hD.closure_eq ▸ mem_univ eL1) gap hgap
  obtain ⟨u₁, hu₁c, hu₁s, huu_ae⟩ := huu_mem
  have hu₁i : Integrable u₁ μ := hu₁c.integrable_of_hasCompactSupport (μ := μ) hu₁s
  have huu_eq : uu = hu₁i.toL1 u₁ := Lp.ext (huu_ae.trans hu₁i.coeFn_toL1.symm)
  subst huu_eq
  let u₀ : G → ℝ := fun x ↦ min (max (u₁ x) 0) 1
  have hu₀c : Continuous u₀ := (hu₁c.max continuous_const).min continuous_const
  have hu₀s : HasCompactSupport u₀ :=
    HasCompactSupport.of_support_subset_isCompact hu₁s fun x hx ↦
      subset_tsupport _ (fun h0 ↦ hx (by simp [u₀, h0]))
  have hu₀_01 : ∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ 1 := fun x ↦
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hu₀i : Integrable u₀ μ := hu₀c.integrable_of_hasCompactSupport (μ := μ) hu₀s
  have hu₀_dist : ‖hu₀i.toL1 u₀ - eL1‖ < gap := by
    refine lt_of_le_of_lt ?_ (by simpa [dist_comm, dist_eq_norm] using huu_dist)
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
    refine integral_mono_ae (L1.integrable_coeFn _).norm (L1.integrable_coeFn _).norm ?_
    filter_upwards [Lp.coeFn_sub (hu₀i.toL1 u₀) eL1, Lp.coeFn_sub eL1 (hu₁i.toL1 u₁),
      hu₀i.coeFn_toL1, hu₁i.coeFn_toL1,
      indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hEm) (hμs := hE_ne) (c := (1 : ℝ))]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
    dsimp only [eL1]; rw [h5, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [u₀]
    by_cases hxE : x ∈ E
    · simp only [hxE, indicator_of_mem]
      rcases le_total (u₁ x) 0 with h0 | h0 <;> rcases le_total (u₁ x) 1 with h1' | h1'
      · rw [max_eq_right h0, min_eq_left zero_le_one, abs_of_nonpos (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · exact False.elim (by linarith)
      · rw [max_eq_left h0, min_eq_left h1', abs_sub_comm]
      · rw [max_eq_left h0, min_eq_right h1', sub_self, abs_zero]; exact abs_nonneg _
    · rw [indicator_of_notMem hxE, sub_zero, zero_sub, abs_neg]
      rcases le_total (u₁ x) 0 with h0 | h0 <;> rcases le_total (u₁ x) 1 with h1' | h1'
      · rw [max_eq_right h0, min_eq_left zero_le_one, abs_zero]; exact abs_nonneg _
      · exact False.elim (by linarith)
      · rw [max_eq_left h0, min_eq_left h1', abs_of_nonneg h0]
      · rw [max_eq_left h0, min_eq_right h1', abs_one, abs_of_nonneg h0]; exact h1'
  have hinv_int : ∀ f : G → ℝ, ∫ x, f x⁻¹ ∂μ = ∫ x, f x ∂μ := fun f ↦ by
    rw [integral_inv_eq_integral_modularCharacter_smul_of_regular]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [modularCharacter_eq_one_of_isMulRightInvariant (μ := μ) x, NNReal.coe_one, one_smul]
  have hk_shift_int : ∀ u : G, Integrable (fun y ↦ k (y⁻¹ * u)) μ := fun u ↦ by
    have heq : (fun y ↦ k (y⁻¹ * u)) = fun y ↦ k (u⁻¹ * y)⁻¹ := by
      ext y; simp [mul_inv_rev]
    rw [heq]
    have hcont : Continuous fun y : G ↦ k (u⁻¹ * y)⁻¹ :=
      hkc.comp (continuous_inv.comp (continuous_const.mul continuous_id))
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hks.inv.smul u) fun y hy ↦ ?_)
    refine Set.mem_smul_set.mpr ⟨u⁻¹ * y, ?_, by simp⟩
    rw [Set.mem_inv]
    exact subset_tsupport _ (by simpa using hy)
  have hnorm_kL1 : ‖kL1‖ = 1 := by
    rw [L1.norm_eq_integral_of_nonneg]
    · exact (integral_congr_ae hki.coeFn_toL1).trans hk1
    · rw [← Lp.coeFn_nonneg kL1]
      filter_upwards [hki.coeFn_toL1] with y hy; exact hy ▸ hk0 y
  let ψ : G → ℝ := fun w ↦ ∫ y, u₀ y * k (y⁻¹ * w) ∂μ
  have hψc : Continuous ψ := by
    refine continuousOn_univ.mp <| continuousOn_integral_of_compact_support hu₀s ?_
      fun w y _ hy ↦ ?_
    · exact ((hu₀c.comp continuous_snd).mul
        (hkc.comp (continuous_snd.inv.mul continuous_fst))).continuousOn
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hψs : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (hu₀s.mul hks) fun w hw ↦ ?_
    by_contra hw_not; apply hw
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    change u₀ y * k (y⁻¹ * w) = 0
    by_cases hy : y ∈ tsupport u₀
    · have hyw : y⁻¹ * w ∉ tsupport k :=
        fun h ↦ hw_not (Set.mem_mul.mpr ⟨y, hy, y⁻¹ * w, h, by simp⟩)
      rw [image_eq_zero_of_notMem_tsupport hyw, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hψ_01 : ∀ w, 0 ≤ ψ w ∧ ψ w ≤ 1 := fun w ↦ by
    have hi : Integrable (fun y ↦ u₀ y * k (y⁻¹ * w)) μ :=
      (hu₀c.mul (hkc.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hu₀s fun y hy ↦
          subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)))
    have hkw_int : Integrable (fun y ↦ k (y⁻¹ * w)) μ := hk_shift_int w
    have hkw_val : ∫ y, k (y⁻¹ * w) ∂μ = 1 := by
      rw [← integral_mul_left_eq_self (fun y ↦ k (y⁻¹ * w)) w]
      simpa [mul_inv_rev, mul_assoc] using (hinv_int k).trans hk1
    refine ⟨integral_nonneg fun y ↦ mul_nonneg (hu₀_01 _).1 (hk0 _), ?_⟩
    calc ∫ y, u₀ y * k (y⁻¹ * w) ∂μ
        ≤ ∫ y, 1 * k (y⁻¹ * w) ∂μ := integral_mono_of_nonneg
          (.of_forall fun y ↦ mul_nonneg (hu₀_01 _).1 (hk0 _)) (hkw_int.const_mul 1)
          (.of_forall fun y ↦ mul_le_mul_of_nonneg_right (hu₀_01 _).2 (hk0 _))
      _ = 1 := by simp [hkw_val]
  have hψ_V : ∀ v ∈ V, ∀ w, |ψ (w * v⁻¹) - ψ w| < 1 / 16 := fun v hv w ↦ by
    have hi1 : Integrable (fun y ↦ u₀ y * k (y⁻¹ * (w * v⁻¹))) μ :=
      (hu₀c.mul (hkc.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hu₀s fun y hy ↦
          subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)))
    have hi2 : Integrable (fun y ↦ u₀ y * k (y⁻¹ * w)) μ :=
      (hu₀c.mul (hkc.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hu₀s fun y hy ↦
          subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)))
    have hi_abs : Integrable (fun y ↦ |k (y⁻¹ * w * v⁻¹) - k (y⁻¹ * w)|) μ := by
      simpa [mul_assoc] using ((hk_shift_int (w * v⁻¹)).sub (hk_shift_int w)).abs
    have hmod : (Measure.modularCharacter (v⁻¹)⁻¹ : ℝ) = 1 := by
      rw [inv_inv, modularCharacter_eq_one_of_isMulRightInvariant (μ := μ) v, NNReal.coe_one]
    have hnorm_k : ∫ y, |k (y * v⁻¹) - k y| ∂μ = ‖Lp.rightTranslation μ 1 ℝ v⁻¹ kL1 - kL1‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Lp.rightTranslation μ 1 ℝ v⁻¹ kL1) kL1,
        Lp.coeFn_rightTranslation (𝕜 := ℝ) v⁻¹ kL1,
        (measurePreserving_mul_right μ v⁻¹).quasiMeasurePreserving.ae hki.coeFn_toL1,
        hki.coeFn_toL1] with y h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, ENNReal.toReal_one, inv_one, Real.rpow_one, hmod, one_smul,
        h3, h4, Real.norm_eq_abs]
    calc |ψ (w * v⁻¹) - ψ w|
        = |∫ y, u₀ y * (k (y⁻¹ * w * v⁻¹) - k (y⁻¹ * w)) ∂μ| := by
          dsimp only [ψ]; rw [← integral_sub hi1 hi2]
          refine congrArg abs (integral_congr_ae (.of_forall fun y ↦ ?_))
          simp [mul_sub, mul_assoc]
      _ ≤ ∫ y, |k (y⁻¹ * w * v⁻¹) - k (y⁻¹ * w)| ∂μ := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans
            (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hi_abs
              (.of_forall fun y ↦ ?_))
          dsimp only; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _)
            (by rw [abs_of_nonneg (hu₀_01 _).1]; exact (hu₀_01 _).2)
      _ = ∫ y, |k (y⁻¹ * v⁻¹) - k y⁻¹| ∂μ := by
          rw [← integral_mul_left_eq_self (fun y ↦ |k (y⁻¹ * w * v⁻¹) - k (y⁻¹ * w)|) w]
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          simp [mul_inv_rev, mul_assoc]
      _ = ∫ y, |k (y * v⁻¹) - k y| ∂μ := hinv_int (fun y ↦ |k (y * v⁻¹) - k y|)
      _ = ‖Lp.rightTranslation μ 1 ℝ v⁻¹ kL1 - kL1‖ := hnorm_k
      _ < 1 / 16 := hVR v hv
  let φ : G → ℝ := fun x ↦ ∫ y, k y * ψ (y⁻¹ * x) ∂μ
  have hφc : Continuous φ := by
    refine continuousOn_univ.mp <| continuousOn_integral_of_compact_support hks ?_
      fun x y _ hy ↦ ?_
    · exact ((hkc.comp continuous_snd).mul
        (hψc.comp (continuous_snd.inv.mul continuous_fst))).continuousOn
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hφs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (hks.mul hψs) fun x hx ↦ ?_
    by_contra hx_not; apply hx
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    change k y * ψ (y⁻¹ * x) = 0
    by_cases hy : y ∈ tsupport k
    · have hyx : y⁻¹ * x ∉ tsupport ψ :=
        fun h ↦ hx_not (Set.mem_mul.mpr ⟨y, hy, y⁻¹ * x, h, by simp⟩)
      rw [image_eq_zero_of_notMem_tsupport hyx, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hφ_01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x ↦ by
    have hi : Integrable (fun y ↦ k y * ψ (y⁻¹ * x)) μ :=
      (hkc.mul (hψc.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hks fun y hy ↦
          subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)))
    refine ⟨integral_nonneg fun y ↦ mul_nonneg (hk0 y) (hψ_01 _).1, ?_⟩
    calc ∫ y, k y * ψ (y⁻¹ * x) ∂μ
        ≤ ∫ y, k y * 1 ∂μ := integral_mono_of_nonneg
          (.of_forall fun y ↦ mul_nonneg (hk0 y) (hψ_01 _).1) (hki.mul_const 1)
          (.of_forall fun y ↦ mul_le_mul_of_nonneg_left (hψ_01 _).2 (hk0 y))
      _ = 1 := by simp [hk1]
  have hφ_VL : ∀ v ∈ V, ∀ x, |φ (v * x) - φ x| < 1 / 16 := fun v hv x ↦ by
    have hshift : φ (v * x) = ∫ y, k (v * y) * ψ (y⁻¹ * x) ∂μ := by
      dsimp only [φ]
      rw [← integral_mul_left_eq_self (fun y ↦ k y * ψ (y⁻¹ * (v * x))) v]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [mul_assoc]
    have hi1 : Integrable (fun y ↦ k (v * y) * ψ (y⁻¹ * x)) μ :=
      ((hkc.comp (continuous_const.mul continuous_id)).mul
        (hψc.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hks.smul v⁻¹) fun y hy ↦
          Set.mem_smul_set.mpr ⟨v * y, subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)),
            by simp⟩)
    have hi2 : Integrable (fun y ↦ k y * ψ (y⁻¹ * x)) μ :=
      (hkc.mul (hψc.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hks fun y hy ↦
          subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)))
    have hi_abs : Integrable (fun y ↦ |k (v * y) - k y|) μ :=
      (((hkc.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hks.smul v⁻¹) fun y hy ↦
          Set.mem_smul_set.mpr ⟨v * y, subset_tsupport _ (by simpa using hy), by simp⟩)).sub
        hki).abs
    have hnorm_k : ∫ y, |k (v * y) - k y| ∂μ = ‖Lp.leftTranslation μ 1 ℝ v⁻¹ kL1 - kL1‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Lp.leftTranslation μ 1 ℝ v⁻¹ kL1) kL1,
        Lp.coeFn_leftTranslation (𝕜 := ℝ) v⁻¹ kL1,
        (measurePreserving_mul_left μ (v⁻¹)⁻¹).quasiMeasurePreserving.ae hki.coeFn_toL1,
        hki.coeFn_toL1] with y h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, inv_inv, Real.norm_eq_abs]
    calc |φ (v * x) - φ x|
        = |∫ y, (k (v * y) - k y) * ψ (y⁻¹ * x) ∂μ| := by
          rw [hshift, ← integral_sub hi1 hi2]; simp_rw [sub_mul]
      _ ≤ ∫ y, |k (v * y) - k y| ∂μ := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans
            (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hi_abs
              (.of_forall fun y ↦ ?_))
          dsimp only; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (by rw [abs_of_nonneg (hψ_01 _).1]; exact (hψ_01 _).2)
      _ = ‖Lp.leftTranslation μ 1 ℝ v⁻¹ kL1 - kL1‖ := hnorm_k
      _ < 1 / 16 := hVL v hv
  have hφ_VR : ∀ v ∈ V, ∀ x, |φ (x * v⁻¹) - φ x| < 1 / 8 := fun v hv x ↦ by
    have hi1 : Integrable (fun y ↦ k y * ψ (y⁻¹ * (x * v⁻¹))) μ :=
      (hkc.mul (hψc.comp (continuous_inv.mul
        (continuous_const.mul continuous_const)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hks fun y hy ↦
          subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)))
    have hi2 : Integrable (fun y ↦ k y * ψ (y⁻¹ * x)) μ :=
      (hkc.mul (hψc.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hks fun y hy ↦
          subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)))
    have hbd : ∀ y, k y * |ψ (y⁻¹ * x * v⁻¹) - ψ (y⁻¹ * x)| ≤ k y * (1 / 16) := fun y ↦
      mul_le_mul_of_nonneg_left (hψ_V v hv (y⁻¹ * x)).le (hk0 y)
    have hle_16 : ∫ y, k y * |ψ (y⁻¹ * x * v⁻¹) - ψ (y⁻¹ * x)| ∂μ ≤ 1 / 16 := by
      have hint_diff : Integrable (fun y ↦ k y * |ψ (y⁻¹ * x * v⁻¹) - ψ (y⁻¹ * x)|) μ :=
        (hkc.mul (((hψc.comp ((continuous_inv.mul continuous_const).mul continuous_const)).sub
          (hψc.comp (continuous_inv.mul continuous_const))).abs)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hks fun y hy ↦
            subset_tsupport _ (left_ne_zero_of_mul (by simpa using hy)))
      calc ∫ y, k y * |ψ (y⁻¹ * x * v⁻¹) - ψ (y⁻¹ * x)| ∂μ
          ≤ ∫ y, k y * (1 / 16 : ℝ) ∂μ := integral_mono hint_diff (hki.mul_const _) hbd
        _ = (∫ y, k y ∂μ) * (1 / 16) := integral_mul_const _ _
        _ = 1 / 16 := by rw [hk1, one_mul]
    have hnorm_le : |φ (x * v⁻¹) - φ x| ≤ ∫ y, k y * |ψ (y⁻¹ * x * v⁻¹) - ψ (y⁻¹ * x)| ∂μ := by
      have heq : φ (x * v⁻¹) - φ x = ∫ y, k y * (ψ (y⁻¹ * x * v⁻¹) - ψ (y⁻¹ * x)) ∂μ := by
        dsimp only [φ]
        rw [← integral_sub hi1 hi2]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp [mul_sub, mul_assoc]
      rw [heq, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun y ↦ ?_))
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 y)]
    linarith
  have hψi : Integrable ψ μ := hψc.integrable_of_hasCompactSupport (μ := μ) hψs
  have hψ_conv : hψi.toL1 ψ = Lp.convolutionL μ 1 ENNReal.one_ne_top (hu₀i.toL1 u₀) kL1 := by
    refine Lp.ext ?_
    have hcoe := Lp.convolutionL_toL1_ae_eq (μ := μ) hu₀c hu₀s hkc hks
    simp only [smul_eq_mul] at hcoe
    exact hψi.coeFn_toL1.trans hcoe.symm
  have hψ_L1 : ‖hψi.toL1 ψ - eL1‖ ≤
      gap + (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal := by
    have hconv_R : ‖Lp.convolutionL μ 1 ENNReal.one_ne_top eL1 kL1 - eL1‖ ≤
        (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal := by
      have hsub_int : Lp.convolutionL μ 1 ENNReal.one_ne_top eL1 kL1 - eL1 =
          ∫ z, k z • (Lp.rightTranslation μ 1 ℝ z⁻¹ eL1 - eL1) ∂μ := by
        rw [Lp.convolutionL_eq_integral_smul_rightTranslation_inv]
        have hconv_coe : ∫ z, (kL1 : G → ℝ) z • Lp.rightTranslation μ 1 ℝ z⁻¹ eL1 ∂μ =
            ∫ z, k z • Lp.rightTranslation μ 1 ℝ z⁻¹ eL1 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hki.coeFn_toL1] with z hz; rw [hz]
        have heq_e : eL1 = ∫ z, k z • eL1 ∂μ := by rw [integral_smul_const, hk1, one_smul]
        rw [hconv_coe]; conv_lhs => rhs; rw [heq_e]
        rw [← integral_sub (Lp.integrable_smul_rightTranslation_inv ENNReal.one_ne_top hki eL1)
          (hki.smul_const eL1)]
        refine integral_congr_ae (.of_forall fun z ↦ (smul_sub _ _ _).symm)
      have h_symm_le : ∀ z : G, μ (symmDiff (E * {z}) E) ≤ 2 * μ E := fun z ↦ by
        have h_mul : μ (E * {z}) = μ E := by
          rw [show E * {z} = (fun w ↦ w * z⁻¹) ⁻¹' E from by ext w; simp,
            measure_preimage_mul_right]
        calc μ (symmDiff (E * {z}) E)
            ≤ μ ((E * {z}) \ E) + μ (E \ (E * {z})) := measure_union_le _ _
          _ ≤ μ (E * {z}) + μ E :=
              add_le_add (measure_mono sdiff_subset) (measure_mono sdiff_subset)
          _ = 2 * μ E := by rw [h_mul, two_mul]
      have hlint_ne_top : ∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ ≠ ⊤ := by
        have h1 : ∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ ≤
            ∫⁻ z, ENNReal.ofReal (k z) * (2 * μ E) ∂μ :=
          lintegral_mono fun z ↦ by gcongr; exact h_symm_le z
        have h2 : ∫⁻ z, ENNReal.ofReal (k z) * (2 * μ E) ∂μ = 2 * μ E := by
          rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top (by norm_num) hE_ne),
            ← ofReal_integral_eq_lintegral_ofReal hki (.of_forall hk0), hk1, ENNReal.ofReal_one,
            one_mul]
        exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hE_ne) (h1.trans_eq h2)
      have hint_lhs : Integrable (fun z ↦ k z * (μ (symmDiff (E * {z}) E)).toReal) μ := by
        refine (hki.mul_const (2 * (μ E).toReal)).mono' ?_ (.of_forall fun z ↦ ?_)
        · exact (hkc.mul (continuous_measure_symmDiff_right hEm hE_ne)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 z) ENNReal.toReal_nonneg)]
          refine mul_le_mul_of_nonneg_left ?_ (hk0 z)
          simpa [ENNReal.toReal_mul] using
            ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hE_ne) (h_symm_le z)
      have hnorm_int : ∫ z, k z * (μ (symmDiff (E * {z}) E)).toReal ∂μ ≤
          (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal := by
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hlint_ne_top,
          ofReal_integral_eq_lintegral_ofReal hint_lhs
            (.of_forall fun z ↦ mul_nonneg (hk0 z) ENNReal.toReal_nonneg)]
        refine lintegral_mono fun z ↦ ?_
        have h_mul_ne : μ (E * {z}) ≠ ⊤ := by
          rw [show E * {z} = (fun w ↦ w * z⁻¹) ⁻¹' E from by ext w; simp,
            measure_preimage_mul_right]; exact hE_ne
        rw [ENNReal.ofReal_mul (hk0 z),
          ENNReal.ofReal_toReal (measure_symmDiff_ne_top h_mul_ne hE_ne)]
      calc ‖Lp.convolutionL μ 1 ENNReal.one_ne_top eL1 kL1 - eL1‖
          = ‖∫ z, k z • (Lp.rightTranslation μ 1 ℝ z⁻¹ eL1 - eL1) ∂μ‖ := by rw [hsub_int]
        _ ≤ ∫ z, ‖k z • (Lp.rightTranslation μ 1 ℝ z⁻¹ eL1 - eL1)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ = ∫ z, k z * (μ (symmDiff (E * {z}) E)).toReal ∂μ := by
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk0 z)]
            dsimp only [eL1]; rw [toReal_symmDiff_right_eq_norm hEm hE_ne z]
        _ ≤ (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal := hnorm_int
    rw [hψ_conv]
    calc ‖Lp.convolutionL μ 1 ENNReal.one_ne_top (hu₀i.toL1 u₀) kL1 - eL1‖
        ≤ ‖Lp.convolutionL μ 1 ENNReal.one_ne_top (hu₀i.toL1 u₀ - eL1) kL1‖ +
            ‖Lp.convolutionL μ 1 ENNReal.one_ne_top eL1 kL1 - eL1‖ := by
          simpa [map_sub] using norm_add_le
            (Lp.convolutionL μ 1 ENNReal.one_ne_top (hu₀i.toL1 u₀ - eL1) kL1)
            (Lp.convolutionL μ 1 ENNReal.one_ne_top eL1 kL1 - eL1)
      _ ≤ ‖hu₀i.toL1 u₀ - eL1‖ * ‖kL1‖ +
            (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal :=
          add_le_add (Lp.norm_convolutionL_apply_le _ _) hconv_R
      _ ≤ gap + (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal := by
          rw [hnorm_kL1, mul_one]; exact add_le_add hu₀_dist.le le_rfl
  have hφ_L1 : ∫ x, |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| ∂μ ≤
      gap + (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal +
        (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal := by
    have hφi : Integrable φ μ := hφc.integrable_of_hasCompactSupport (μ := μ) hφs
    have hconv_eq : hφi.toL1 φ = Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 (hψi.toL1 ψ) := by
      refine Lp.ext ?_
      have hcoe := Lp.convolutionL_toL1_ae_eq (μ := μ) hkc hks hψc hψs
      simp only [smul_eq_mul] at hcoe
      exact hφi.coeFn_toL1.trans hcoe.symm
    have hL1_eq : ∫ x, |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| ∂μ = ‖hφi.toL1 φ - eL1‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hφi.toL1 φ) eL1, hφi.coeFn_toL1,
        indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hEm) (hμs := hE_ne) (c := (1 : ℝ))]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2]; dsimp only [eL1]; rw [h3, Real.norm_eq_abs]
    have hconv_eL1 : ‖Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 eL1 - eL1‖ ≤
        (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal := by
      have hsub_int : Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 eL1 - eL1 =
          ∫ y, k y • (Lp.leftTranslation μ 1 ℝ y eL1 - eL1) ∂μ := by
        rw [Lp.convolutionL_apply]
        have hconv_coe : ∫ y, (kL1 : G → ℝ) y • Lp.leftTranslation μ 1 ℝ y eL1 ∂μ =
            ∫ y, k y • Lp.leftTranslation μ 1 ℝ y eL1 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hki.coeFn_toL1] with y hy; rw [hy]
        have heq_e : eL1 = ∫ y, k y • eL1 ∂μ := by rw [integral_smul_const, hk1, one_smul]
        rw [hconv_coe]; conv_lhs => rhs; rw [heq_e]
        rw [← integral_sub (Lp.integrable_smul_leftTranslation ENNReal.one_ne_top hki eL1)
          (hki.smul_const eL1)]
        refine integral_congr_ae (.of_forall fun y ↦ (smul_sub _ _ _).symm)
      have h_symm_le : ∀ y : G, μ (symmDiff (y • E) E) ≤ 2 * μ E := fun y ↦ by
        have h_smul : μ (y • E) = μ E := by
          rw [show y • E = (fun x ↦ y⁻¹ * x) ⁻¹' E from by
            ext x; exact Set.mem_smul_set_iff_inv_smul_mem, measure_preimage_mul]
        calc μ (symmDiff (y • E) E) ≤ μ (y • E \ E) + μ (E \ y • E) := measure_union_le _ _
          _ ≤ μ (y • E) + μ E := add_le_add (measure_mono sdiff_subset) (measure_mono sdiff_subset)
          _ = 2 * μ E := by rw [h_smul, two_mul]
      have hlint_ne_top :
          ∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ ≠ ⊤ := by
        have h1 : ∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ ≤
            ∫⁻ y, ENNReal.ofReal (k y) * (2 * μ E) ∂μ :=
          lintegral_mono fun y ↦ by gcongr; exact h_symm_le y
        have h2 : ∫⁻ y, ENNReal.ofReal (k y) * (2 * μ E) ∂μ = 2 * μ E := by
          rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top (by norm_num) hE_ne),
            ← ofReal_integral_eq_lintegral_ofReal hki (.of_forall hk0), hk1, ENNReal.ofReal_one,
            one_mul]
        exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hE_ne) (h1.trans_eq h2)
      have hint_lhs : Integrable (fun y ↦ k y * (μ (symmDiff (y • E) E)).toReal) μ := by
        refine (hki.mul_const (2 * (μ E).toReal)).mono' ?_ (.of_forall fun y ↦ ?_)
        · exact (hkc.mul (continuous_measure_symmDiff_left hEm hE_ne)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 y) ENNReal.toReal_nonneg)]
          refine mul_le_mul_of_nonneg_left ?_ (hk0 y)
          simpa [ENNReal.toReal_mul] using
            ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hE_ne) (h_symm_le y)
      have hnorm_int : ∫ y, k y * (μ (symmDiff (y • E) E)).toReal ∂μ ≤
          (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal := by
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hlint_ne_top,
          ofReal_integral_eq_lintegral_ofReal hint_lhs
            (.of_forall fun y ↦ mul_nonneg (hk0 y) ENNReal.toReal_nonneg)]
        refine lintegral_mono fun y ↦ ?_
        have h_smul_ne : μ (y • E) ≠ ⊤ := by
          rw [show y • E = (fun x ↦ y⁻¹ * x) ⁻¹' E from by
            ext x; exact Set.mem_smul_set_iff_inv_smul_mem, measure_preimage_mul]; exact hE_ne
        rw [ENNReal.ofReal_mul (hk0 y),
          ENNReal.ofReal_toReal (measure_symmDiff_ne_top h_smul_ne hE_ne)]
      calc ‖Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 eL1 - eL1‖
          = ‖∫ y, k y • (Lp.leftTranslation μ 1 ℝ y eL1 - eL1) ∂μ‖ := by rw [hsub_int]
        _ ≤ ∫ y, ‖k y • (Lp.leftTranslation μ 1 ℝ y eL1 - eL1)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ = ∫ y, k y * (μ (symmDiff (y • E) E)).toReal ∂μ := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk0 y)]
            dsimp only [eL1]; rw [toReal_symmDiff_left_eq_norm hEm hE_ne y]
        _ ≤ (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal := hnorm_int
    rw [hL1_eq, hconv_eq]
    calc ‖Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 (hψi.toL1 ψ) - eL1‖
        ≤ ‖Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 (hψi.toL1 ψ - eL1)‖ +
            ‖Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 eL1 - eL1‖ := by
          simpa [map_sub] using norm_add_le
            (Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 (hψi.toL1 ψ - eL1))
            (Lp.convolutionL μ 1 ENNReal.one_ne_top kL1 eL1 - eL1)
      _ ≤ ‖kL1‖ * ‖hψi.toL1 ψ - eL1‖ +
            (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal :=
          add_le_add (Lp.norm_convolutionL_apply_le _ _) hconv_eL1
      _ = ‖hψi.toL1 ψ - eL1‖ +
            (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal := by
          rw [hnorm_kL1, one_mul]
      _ ≤ gap + (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal +
            (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal := by linarith
  exact ⟨φ, hφc, hφs, hφ_01, hφ_VL, hφ_VR, hφ_L1⟩

private lemma exists_compact_two_sided_Folner_set {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Amenable G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant] {K : Set G} (hKc : IsCompact K) (hKne : K.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set G, IsCompact F ∧ 0 < μ F ∧
      (μ (symmDiff (K * F) F)).toReal < ε * (μ F).toReal ∧
      (μ (symmDiff (F * K) F)).toReal < ε * (μ F).toReal := by
  classical
  obtain ⟨U, hUc, hU_mem⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨k, hk0_le, hk_supp, hk1⟩ :=
    exists_nonneg_tsupport_subset_integral_eq_one μ (x₀ := (1 : G)) hU_mem
  have hkc : Continuous k := k.continuous
  have hks : HasCompactSupport k := k.hasCompactSupport
  have hki : Integrable k μ := hkc.integrable_of_hasCompactSupport (μ := μ) hks
  let kL1 := hki.toL1 k
  have hVL_mem : {v : G | ‖Lp.leftTranslation μ 1 ℝ v⁻¹ kL1 - kL1‖ < 1 / 16} ∈ 𝓝 (1 : G) := by
    have hcont := (Lp.continuous_leftTranslation_apply (𝕜 := ℝ) ENNReal.one_ne_top kL1).comp
      continuous_inv
    have hlim := Metric.tendsto_nhds.mp (hcont.tendsto 1) (1 / 16) (by norm_num)
    filter_upwards [hlim] with v hv; simpa [dist_eq_norm] using hv
  have hVR_mem : {v : G | ‖Lp.rightTranslation μ 1 ℝ v⁻¹ kL1 - kL1‖ < 1 / 16} ∈ 𝓝 (1 : G) := by
    have hcont := (Lp.continuous_rightTranslation_apply (𝕜 := ℝ) ENNReal.one_ne_top kL1).comp
      continuous_inv
    have hlim := Metric.tendsto_nhds.mp (hcont.tendsto 1) (1 / 16) (by norm_num)
    filter_upwards [hlim] with v hv; simpa [dist_eq_norm] using hv
  obtain ⟨V₀, hV₀_sub, hV₀_open, h1V₀⟩ := mem_nhds_iff.mp (inter_mem hVL_mem hVR_mem)
  let V : Set G := V₀ ∩ V₀⁻¹
  have hV_open : IsOpen V := hV₀_open.inter hV₀_open.inv
  have h1V : (1 : G) ∈ V := ⟨h1V₀, by simpa using h1V₀⟩
  obtain ⟨SL0, hSL0_sub, hSL0_fin, hSL0_cov⟩ := hKc.elim_finite_subcover_image
    (fun s _ ↦ (Homeomorph.mulLeft s).isOpenMap V hV_open)
    (fun g hg ↦ mem_iUnion₂.mpr ⟨g, hg, 1, h1V, mul_one g⟩)
  let SL : Finset G := hSL0_fin.toFinset
  have hK_covL : K ⊆ ⋃ s ∈ SL, (s * ·) '' V := fun g hg ↦ by
    obtain ⟨s, hs0, v, hvV, rfl⟩ := mem_iUnion₂.mp (hSL0_cov hg)
    exact mem_iUnion₂.mpr ⟨s, hSL0_fin.mem_toFinset.mpr hs0, v, hvV, rfl⟩
  obtain ⟨SR0, hSR0_sub, hSR0_fin, hSR0_cov⟩ := hKc.elim_finite_subcover_image
    (fun s _ ↦ (Homeomorph.mulRight s).isOpenMap V hV_open)
    (fun g hg ↦ mem_iUnion₂.mpr ⟨g, hg, 1, h1V, one_mul g⟩)
  let SR : Finset G := hSR0_fin.toFinset
  have hK_covR : K ⊆ ⋃ s ∈ SR, (· * s) '' V := fun g hg ↦ by
    obtain ⟨s, hs0, v, hvV, rfl⟩ := mem_iUnion₂.mp (hSR0_cov hg)
    exact mem_iUnion₂.mpr ⟨s, hSR0_fin.mem_toFinset.mpr hs0, v, hvV, rfl⟩
  let Ctot : ℝ := 32 * (max (SL.card : ℝ) (SR.card : ℝ)) + 16
  let δ : ℝ := min (1 / 8) (ε / (8 * Ctot))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  let η : ℝ := (δ / 2) / (2 + (SL.card : ℝ) + (SR.card : ℝ))
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  obtain ⟨h, hhc, hhs, hh0, hh1, hhKL, hhKR⟩ :=
    exists_compact_two_sided_reiter_of_amenable (μ := μ) (hKc.union hUc) hη
  have hhi : Integrable h μ := hhc.integrable_of_hasCompactSupport (μ := μ) hhs
  obtain ⟨M0, hM0⟩ := hhc.bounded_above_of_compact_support hhs
  let M : ℝ := max M0 1
  have hM : ∀ x, h x ≤ M := fun x ↦ (Real.norm_of_nonneg (hh0 x) ▸ hM0 x).trans (le_max_left _ _)
  have hsymm_left_cont : ∀ {E : Set G}, IsCompact E → μ E ≠ ⊤ →
      Continuous fun y : G ↦ (μ (symmDiff ((fun x ↦ y⁻¹ * x) ⁻¹' E) E)).toReal := by
    intro E hEc hE_ne
    have heq : (fun y : G ↦ (μ (symmDiff ((fun x ↦ y⁻¹ * x) ⁻¹' E) E)).toReal) =
        fun y : G ↦ (μ (symmDiff (y • E) E)).toReal := by
      ext y; congr 3; ext x; exact (Set.mem_smul_set_iff_inv_smul_mem (a := y) (A := E)).symm
    rw [heq]; exact continuous_measure_symmDiff_left hEc.isClosed.measurableSet hE_ne
  have hsymm_right_cont : ∀ {E : Set G}, IsCompact E → μ E ≠ ⊤ →
      Continuous fun y : G ↦ (μ (symmDiff ((fun x ↦ x * y⁻¹) ⁻¹' E) E)).toReal := by
    intro E hEc hE_ne
    have heq : (fun y : G ↦ (μ (symmDiff ((fun x ↦ x * y⁻¹) ⁻¹' E) E)).toReal) =
        fun y : G ↦ (μ (symmDiff (E * {y}) E)).toReal := by
      ext y; congr 3; ext x; simp
    rw [heq]; exact continuous_measure_symmDiff_right hEc.isClosed.measurableSet hE_ne
  let fL : ℝ → G → ℝ≥0∞ := fun t y ↦
    ENNReal.ofReal (k y) *
      (if 0 < t then μ (symmDiff ((fun x ↦ y⁻¹ * x) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) else 0)
  let fR : ℝ → G → ℝ≥0∞ := fun t z ↦
    ENNReal.ofReal (k z) *
      (if 0 < t then μ (symmDiff ((fun x ↦ x * z⁻¹) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) else 0)
  let gL : G → ℝ → ℝ≥0∞ := fun s t ↦
    if 0 < t then μ (symmDiff ((fun x ↦ s⁻¹ * x) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) else 0
  let gR : G → ℝ → ℝ≥0∞ := fun s t ↦
    if 0 < t then μ (symmDiff ((fun x ↦ x * s⁻¹) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) else 0
  have hgLm : ∀ s : G, Measurable (gL s) := fun s ↦
    (measurable_prod_measure_symmDiff_preimage hhc hhs
      (fun y ↦ measurePreserving_mul_left μ y⁻¹) hsymm_left_cont).comp
      (measurable_id.prodMk measurable_const)
  have hgRm : ∀ s : G, Measurable (gR s) := fun s ↦
    (measurable_prod_measure_symmDiff_preimage hhc hhs
      (fun z ↦ measurePreserving_mul_right μ z⁻¹) hsymm_right_cont).comp
      (measurable_id.prodMk measurable_const)
  have hfLm : Measurable (Function.uncurry fL) :=
    ((hkc.measurable.comp measurable_snd).ennreal_ofReal).mul
      (measurable_prod_measure_symmDiff_preimage hhc hhs
        (fun y ↦ measurePreserving_mul_left μ y⁻¹) hsymm_left_cont)
  have hfRm : Measurable (Function.uncurry fR) :=
    ((hkc.measurable.comp measurable_snd).ennreal_ofReal).mul
      (measurable_prod_measure_symmDiff_preimage hhc hhs
        (fun z ↦ measurePreserving_mul_right μ z⁻¹) hsymm_right_cont)
  let Φ : ℝ → ℝ≥0∞ := fun t ↦
    ((∫⁻ y, fL t y ∂μ) + (∫⁻ z, fR t z ∂μ)) + (∑ s ∈ SL, gL s t + ∑ s ∈ SR, gR s t)
  have hΦ_int : ∫⁻ t in Ioc 0 M, Φ t ≤ ENNReal.ofReal (δ / 2) := by
    have hL1 : ∫⁻ t in Ioc 0 M, ∫⁻ y, fL t y ∂μ ≤ ENNReal.ofReal η := by
      have heq : ∫⁻ t in Ioc 0 M, ∫⁻ y, fL t y ∂μ =
          ∫⁻ t in Ioc 0 M, ∫⁻ y, ENNReal.ofReal (k y) *
            μ (symmDiff ((fun x ↦ y⁻¹ * x) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) ∂μ :=
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
          lintegral_congr_ae (.of_forall fun y ↦ by simp [fL, ht.1])
      rw [heq]
      refine lintegral_Ioc_weighted_symmDiff_le (f := fun y x ↦ y⁻¹ * x) hkc (fun y ↦ hk0_le y)
        hk1 hki hhc hhs hhi hh0 hM (fun y ↦ measurePreserving_mul_left μ y⁻¹) hsymm_left_cont
        (fun y hy ↦ (hhKL y (Or.inr (hk_supp hy))).le)
    have hR1 : ∫⁻ t in Ioc 0 M, ∫⁻ z, fR t z ∂μ ≤ ENNReal.ofReal η := by
      have heq : ∫⁻ t in Ioc 0 M, ∫⁻ z, fR t z ∂μ =
          ∫⁻ t in Ioc 0 M, ∫⁻ z, ENNReal.ofReal (k z) *
            μ (symmDiff ((fun x ↦ x * z⁻¹) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) ∂μ :=
        setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦
          lintegral_congr_ae (.of_forall fun z ↦ by simp [fR, ht.1])
      rw [heq]
      refine lintegral_Ioc_weighted_symmDiff_le (f := fun z x ↦ x * z⁻¹) hkc (fun z ↦ hk0_le z)
        hk1 hki hhc hhs hhi hh0 hM (fun z ↦ measurePreserving_mul_right μ z⁻¹) hsymm_right_cont
        (fun z hz ↦ (hhKR z (Or.inr (hk_supp hz))).le)
    have hL2 : ∫⁻ t in Ioc 0 M, ∑ s ∈ SL, gL s t ≤ (SL.card : ℝ≥0∞) * ENNReal.ofReal η := by
      rw [lintegral_finsetSum _ fun s _ ↦ hgLm s]
      calc ∑ s ∈ SL, ∫⁻ t in Ioc 0 M, gL s t
          = ∑ s ∈ SL, ∫⁻ t in Ioc 0 M,
              μ (symmDiff ((fun x ↦ s⁻¹ * x) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) :=
            Finset.sum_congr rfl fun s _ ↦ setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
              simp [gL, ht.1]
        _ = ∑ s ∈ SL, ENNReal.ofReal (∫ x, |h (s⁻¹ * x) - h x| ∂μ) :=
            Finset.sum_congr rfl fun s _ ↦
              lintegral_Ioc_measure_symmDiff_preimage_eq hhc.measurable hhi hh0 hM
                (measurePreserving_mul_left μ s⁻¹)
        _ ≤ ∑ _ ∈ SL, ENNReal.ofReal η := Finset.sum_le_sum fun s hs ↦
            ENNReal.ofReal_le_ofReal
              (hhKL s (Or.inl (hSL0_sub (hSL0_fin.mem_toFinset.mp hs)))).le
        _ = (SL.card : ℝ≥0∞) * ENNReal.ofReal η := by rw [Finset.sum_const, nsmul_eq_mul]
    have hR2 : ∫⁻ t in Ioc 0 M, ∑ s ∈ SR, gR s t ≤ (SR.card : ℝ≥0∞) * ENNReal.ofReal η := by
      rw [lintegral_finsetSum _ fun s _ ↦ hgRm s]
      calc ∑ s ∈ SR, ∫⁻ t in Ioc 0 M, gR s t
          = ∑ s ∈ SR, ∫⁻ t in Ioc 0 M,
              μ (symmDiff ((fun x ↦ x * s⁻¹) ⁻¹' {x | t ≤ h x}) {x | t ≤ h x}) :=
            Finset.sum_congr rfl fun s _ ↦ setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
              simp [gR, ht.1]
        _ = ∑ s ∈ SR, ENNReal.ofReal (∫ x, |h (x * s⁻¹) - h x| ∂μ) :=
            Finset.sum_congr rfl fun s _ ↦
              lintegral_Ioc_measure_symmDiff_preimage_eq hhc.measurable hhi hh0 hM
                (measurePreserving_mul_right μ s⁻¹)
        _ ≤ ∑ _ ∈ SR, ENNReal.ofReal η := Finset.sum_le_sum fun s hs ↦
            ENNReal.ofReal_le_ofReal
              (hhKR s (Or.inl (hSR0_sub (hSR0_fin.mem_toFinset.mp hs)))).le
        _ = (SR.card : ℝ≥0∞) * ENNReal.ofReal η := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∫⁻ t in Ioc 0 M, Φ t
        = ((∫⁻ t in Ioc 0 M, ∫⁻ y, fL t y ∂μ) + (∫⁻ t in Ioc 0 M, ∫⁻ z, fR t z ∂μ)) +
            ((∫⁻ t in Ioc 0 M, ∑ s ∈ SL, gL s t) +
              (∫⁻ t in Ioc 0 M, ∑ s ∈ SR, gR s t)) := by
          have ha1 := lintegral_add_left (μ := (volume : Measure ℝ).restrict (Ioc 0 M))
            ((hfLm.lintegral_prod_right' (ν := μ)).add (hfRm.lintegral_prod_right' (ν := μ)))
            (fun t ↦ ∑ s ∈ SL, gL s t + ∑ s ∈ SR, gR s t)
          have ha2 := lintegral_add_left (μ := (volume : Measure ℝ).restrict (Ioc 0 M))
            (hfLm.lintegral_prod_right' (ν := μ)) (fun t ↦ ∫⁻ z, fR t z ∂μ)
          have ha3 := lintegral_add_left (μ := (volume : Measure ℝ).restrict (Ioc 0 M))
            (Finset.measurable_sum SL fun s _ ↦ hgLm s) (fun t ↦ ∑ s ∈ SR, gR s t)
          simp only [Pi.add_apply, Function.uncurry_apply_pair] at ha1 ha2 ha3
          dsimp only [Φ]
          rw [ha1, ha2, ha3]
      _ ≤ (ENNReal.ofReal η + ENNReal.ofReal η) +
            ((SL.card : ℝ≥0∞) * ENNReal.ofReal η + (SR.card : ℝ≥0∞) * ENNReal.ofReal η) :=
          add_le_add (add_le_add hL1 hR1) (add_le_add hL2 hR2)
      _ = ((2 : ℝ≥0∞) + (SL.card : ℝ≥0∞) + (SR.card : ℝ≥0∞)) * ENNReal.ofReal η := by ring
      _ = ENNReal.ofReal ((2 + (SL.card : ℝ) + (SR.card : ℝ)) * η) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
            ← ENNReal.ofReal_add (by norm_num) (Nat.cast_nonneg _),
            ← ENNReal.ofReal_add (by positivity) (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (δ / 2) := by
          have hne : (2 + (SL.card : ℝ) + (SR.card : ℝ)) ≠ 0 := by positivity
          dsimp only [η]; rw [mul_div_cancel₀ _ hne]
  have hΦ_lt : ∫⁻ t in Ioc 0 M, Φ t < ENNReal.ofReal δ * ENNReal.ofReal (∫ x, h x ∂μ) := by
    rw [hh1, ENNReal.ofReal_one, mul_one]
    exact hΦ_int.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (half_lt_self hδ))
  obtain ⟨t, ht_Ioc, ht_lt⟩ :=
    exists_mem_Ioc_lt_mul_measure hhc.measurable hhi hh0 hM hΦ_lt
  let E : Set G := {x | t ≤ h x}
  have hEc : IsCompact E :=
    hhs.isCompact.of_isClosed_subset (isClosed_le continuous_const hhc) fun x hx ↦ by
      by_contra hx_not
      linarith [image_eq_zero_of_notMem_tsupport hx_not, show t ≤ h x from hx, ht_Ioc.1]
  have hE_ne : μ E ≠ ⊤ := hEc.measure_lt_top.ne
  have hE_pos : 0 < μ E := by
    by_contra h0
    have h0' : μ E = 0 := le_antisymm (not_lt.mp h0) bot_le
    simp [E, h0'] at ht_lt
  have hE_toReal_pos : 0 < (μ E).toReal := ENNReal.toReal_pos hE_pos.ne' hE_ne
  have hΦ_ne_top : Φ t ≠ ⊤ :=
    ne_top_of_lt (ht_lt.trans (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE_ne.lt_top))
  have h_smul_eq : ∀ s : G, (fun x ↦ s⁻¹ * x) ⁻¹' E = s • E := fun s ↦ by
    ext x; exact (Set.mem_smul_set_iff_inv_smul_mem (a := s) (A := E)).symm
  have h_rmul_eq : ∀ s : G, (fun x ↦ x * s⁻¹) ⁻¹' E = E * {s} := fun s ↦ by
    ext x; simp
  have hΦ_toReal :
      ((∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal +
        (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal) +
        (∑ s ∈ SL, (μ (symmDiff (s • E) E)).toReal +
          ∑ s ∈ SR, (μ (symmDiff (E * {s}) E)).toReal) < δ * (μ E).toReal := by
    have h1 : Φ t =
        ((∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ) +
          (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ)) +
        ((∑ s ∈ SL, μ (symmDiff (s • E) E)) + ∑ s ∈ SR, μ (symmDiff (E * {s}) E)) := by
      dsimp only [Φ]
      congr 1
      · congr 1
        · refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
          simp only [fL, ht_Ioc.1, ↓reduceIte]
          rw [show (fun x ↦ y⁻¹ * x) ⁻¹' {x | t ≤ h x} = y • E from h_smul_eq y]
        · refine lintegral_congr_ae (.of_forall fun z ↦ ?_)
          simp only [fR, ht_Ioc.1, ↓reduceIte]
          rw [show (fun x ↦ x * z⁻¹) ⁻¹' {x | t ≤ h x} = E * {z} from h_rmul_eq z]
      · congr 1
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [gL, ht_Ioc.1, ↓reduceIte]
          rw [show (fun x ↦ s⁻¹ * x) ⁻¹' {x | t ≤ h x} = s • E from h_smul_eq s]
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [gR, ht_Ioc.1, ↓reduceIte]
          rw [show (fun x ↦ x * s⁻¹) ⁻¹' {x | t ≤ h x} = E * {s} from h_rmul_eq s]
    have hlt' := ENNReal.toReal_strict_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_ne) ht_lt
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, h1] at hlt'
    have hneL : ∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ ≠ ⊤ := by
      intro htop; rw [h1, htop, top_add, top_add] at hΦ_ne_top; exact hΦ_ne_top rfl
    have hneR : ∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ ≠ ⊤ := by
      intro htop; rw [h1, htop, add_top, top_add] at hΦ_ne_top; exact hΦ_ne_top rfl
    have hneSL : ∀ s ∈ SL, μ (symmDiff (s • E) E) ≠ ⊤ := fun s _ ↦
      measure_symmDiff_ne_top (by rw [← h_smul_eq s, measure_preimage_mul]; exact hE_ne) hE_ne
    have hneSR : ∀ s ∈ SR, μ (symmDiff (E * {s}) E) ≠ ⊤ := fun s _ ↦
      measure_symmDiff_ne_top (by rw [← h_rmul_eq s, measure_preimage_mul_right]; exact hE_ne) hE_ne
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hneL, hneR⟩)
          (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr hneSL, ENNReal.sum_ne_top.mpr hneSR⟩),
        ENNReal.toReal_add hneL hneR,
        ENNReal.toReal_add (ENNReal.sum_ne_top.mpr hneSL) (ENNReal.sum_ne_top.mpr hneSR),
        ENNReal.toReal_sum hneSL, ENNReal.toReal_sum hneSR] at hlt'
    exact hlt'
  have hI_lt : (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal +
      (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal < δ * (μ E).toReal := by
    have h1 : 0 ≤ ∑ s ∈ SL, (μ (symmDiff (s • E) E)).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have h2 : 0 ≤ ∑ s ∈ SR, (μ (symmDiff (E * {s}) E)).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    linarith
  have hSL_lt : ∑ s ∈ SL, (μ (symmDiff (s • E) E)).toReal < δ * (μ E).toReal := by
    have h1 : 0 ≤ (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal :=
      ENNReal.toReal_nonneg
    have h2 : 0 ≤ (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal :=
      ENNReal.toReal_nonneg
    have h3 : 0 ≤ ∑ s ∈ SR, (μ (symmDiff (E * {s}) E)).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    linarith
  have hSR_lt : ∑ s ∈ SR, (μ (symmDiff (E * {s}) E)).toReal < δ * (μ E).toReal := by
    have h1 : 0 ≤ (∫⁻ y, ENNReal.ofReal (k y) * μ (symmDiff (y • E) E) ∂μ).toReal :=
      ENNReal.toReal_nonneg
    have h2 : 0 ≤ (∫⁻ z, ENNReal.ofReal (k z) * μ (symmDiff (E * {z}) E) ∂μ).toReal :=
      ENNReal.toReal_nonneg
    have h3 : 0 ≤ ∑ s ∈ SL, (μ (symmDiff (s • E) E)).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    linarith
  obtain ⟨φ, hφc, hφs, _, hφ_VL, hφ_VR, hφ_L1⟩ :=
    exists_smooth_two_sided_approx hkc hks (fun y ↦ hk0_le y) hk1 (V := V)
      (fun v hv ↦ (hV₀_sub hv.1).1) (fun v hv ↦ (hV₀_sub hv.1).2) hEc
      (gap := δ * (μ E).toReal) (mul_pos hδ hE_toReal_pos)
  let η' : ℝ := 2 * δ * (μ E).toReal
  have hφ_L1' : ∫ x, |φ x - E.indicator (fun _ ↦ (1 : ℝ)) x| ∂μ ≤ η' := by
    dsimp only [η']; linarith
  have hη'_small : 2 * η' ≤ (1 / 2) * (μ E).toReal := by
    have hδ4 : 4 * δ ≤ 1 / 2 := by linarith [min_le_left (1 / 8) (ε / (8 * Ctot))]
    calc 2 * η' = 4 * δ * (μ E).toReal := by dsimp only [η']; ring
      _ ≤ (1 / 2) * (μ E).toReal := mul_le_mul_of_nonneg_right hδ4 hE_toReal_pos.le
  obtain ⟨hF_comp, hF_pos, hE_sub_F, hB_le⟩ :=
    superlevel_pos_and_band_le hφc hφs hEc (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) hφ_L1' (by linarith)
  let F : Set G := {x | 1 / 2 ≤ φ x}
  have hE_le_F : (μ E).toReal ≤ 2 * (μ F).toReal := by
    have hdiv : η' / (1 - (1 / 2 : ℝ)) = 2 * η' := by ring
    linarith
  rw [show min (1 / 4 : ℝ) (1 - 1 / 2) = 1 / 4 by norm_num] at hB_le
  have hV_invL : ∀ v ∈ V, ∀ x, |φ (v⁻¹ * x) - φ x| < 1 / 8 := fun v hv x ↦ by
    have hv' : v⁻¹ ∈ V := ⟨by simpa using hv.2, by simpa using hv.1⟩
    linarith [hφ_VL v⁻¹ hv' x]
  have hV_invR : ∀ v ∈ V, ∀ x, |φ (x * v⁻¹) - φ x| < 1 / 8 := hφ_VR
  have hKF_le := measure_leftProduct_symmDiff_le (μ := μ) hφc hφs hKc hKne hK_covL
    (a := 1 / 4) (b := 1 / 2) (r := 1 / 8) (by norm_num) (by norm_num)
    fun v hv x ↦ (hV_invL v hv x).le
  rw [show (1 / 2 - 1 / 4 - 1 / 8 : ℝ)⁻¹ = 8 by norm_num] at hKF_le
  have hFK_le := measure_rightProduct_symmDiff_le (μ := μ) hφc hφs hKc hKne hK_covR
    (a := 1 / 4) (b := 1 / 2) (r := 1 / 8) (by norm_num) (by norm_num)
    fun v hv x ↦ (hV_invR v hv x).le
  rw [show (1 / 2 - 1 / 4 - 1 / 8 : ℝ)⁻¹ = 8 by norm_num] at hFK_le
  have hφ_int_L : ∀ s : G, ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ ≤
      2 * η' + (μ (symmDiff (s • E) E)).toReal := fun s ↦
    (h_smul_eq s) ▸ integral_abs_sub_comp_le hφc hφs hEc hφ_L1' (measurePreserving_mul_left μ s⁻¹)
  have hφ_int_R : ∀ s : G, ∫ x, |φ (x * s⁻¹) - φ x| ∂μ ≤
      2 * η' + (μ (symmDiff (E * {s}) E)).toReal := fun s ↦
    (h_rmul_eq s) ▸ integral_abs_sub_comp_le hφc hφs hEc hφ_L1' (measurePreserving_mul_right μ s⁻¹)
  have hsum_L : ∑ s ∈ SL, ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ ≤
      (4 * (SL.card : ℝ) + 1) * δ * (μ E).toReal := by
    calc ∑ s ∈ SL, ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ
        ≤ ∑ s ∈ SL, (2 * η' + (μ (symmDiff (s • E) E)).toReal) :=
          Finset.sum_le_sum fun s _ ↦ hφ_int_L s
      _ = (SL.card : ℝ) * (2 * η') + ∑ s ∈ SL, (μ (symmDiff (s • E) E)).toReal := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (SL.card : ℝ) * (4 * δ * (μ E).toReal) + δ * (μ E).toReal := by
          dsimp only [η']; linarith
      _ = (4 * (SL.card : ℝ) + 1) * δ * (μ E).toReal := by ring
  have hsum_R : ∑ s ∈ SR, ∫ x, |φ (x * s⁻¹) - φ x| ∂μ ≤
      (4 * (SR.card : ℝ) + 1) * δ * (μ E).toReal := by
    calc ∑ s ∈ SR, ∫ x, |φ (x * s⁻¹) - φ x| ∂μ
        ≤ ∑ s ∈ SR, (2 * η' + (μ (symmDiff (E * {s}) E)).toReal) :=
          Finset.sum_le_sum fun s _ ↦ hφ_int_R s
      _ = (SR.card : ℝ) * (2 * η') + ∑ s ∈ SR, (μ (symmDiff (E * {s}) E)).toReal := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (SR.card : ℝ) * (4 * δ * (μ E).toReal) + δ * (μ E).toReal := by
          dsimp only [η']; linarith
      _ = (4 * (SR.card : ℝ) + 1) * δ * (μ E).toReal := by ring
  have hF_toReal_pos : 0 < (μ F).toReal := ENNReal.toReal_pos hF_pos.ne' hF_comp.measure_lt_top.ne
  have hCtot_pos : 0 < Ctot := by
    dsimp only [Ctot]
    have hmax : (0 : ℝ) ≤ max (SL.card : ℝ) (SR.card : ℝ) := le_max_of_le_left (Nat.cast_nonneg _)
    linarith
  have h_eps : 4 * Ctot * δ ≤ ε / 2 := by
    have hδ_le : δ ≤ ε / (8 * Ctot) := min_le_right _ _
    calc 4 * Ctot * δ ≤ 4 * Ctot * (ε / (8 * Ctot)) :=
          mul_le_mul_of_nonneg_left hδ_le (by linarith)
      _ = ε / 2 := by field_simp; ring
  have hB_lt : (μ {x | 1 / 4 < φ x ∧ φ x < 1 / 2}).toReal ≤ 8 * δ * (μ E).toReal := by
    dsimp only [η'] at hB_le; linarith
  have hL_lt : (μ (symmDiff (K * F) F)).toReal < ε * (μ F).toReal := by
    have h1 : (μ (symmDiff (K * F) F)).toReal ≤ 2 * Ctot * δ * (μ E).toReal := by
      have hcard : (SL.card : ℝ) ≤ max (SL.card : ℝ) (SR.card : ℝ) := le_max_left _ _
      have hsum_le : (4 * (SL.card : ℝ) + 1) * δ * (μ E).toReal ≤
          (4 * max (SL.card : ℝ) (SR.card : ℝ) + 1) * δ * (μ E).toReal := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hδ.le hE_toReal_pos.le)
      dsimp only [Ctot]
      calc (μ (symmDiff (K * F) F)).toReal
          ≤ 2 * ((μ {x | 1 / 4 < φ x ∧ φ x < 1 / 2}).toReal +
              8 * ∑ s ∈ SL, ∫ x, |φ (s⁻¹ * x) - φ x| ∂μ) := hKF_le
        _ ≤ 2 * (8 * δ * (μ E).toReal +
              8 * ((4 * max (SL.card : ℝ) (SR.card : ℝ) + 1) * δ * (μ E).toReal)) := by linarith
        _ = 2 * (32 * max (SL.card : ℝ) (SR.card : ℝ) + 16) * δ * (μ E).toReal := by ring
    have h_final : (μ (symmDiff (K * F) F)).toReal ≤ 4 * Ctot * δ * (μ F).toReal := by
      calc (μ (symmDiff (K * F) F)).toReal
          ≤ 2 * Ctot * δ * (μ E).toReal := h1
        _ ≤ 2 * Ctot * δ * (2 * (μ F).toReal) :=
            mul_le_mul_of_nonneg_left hE_le_F
              (mul_nonneg (mul_nonneg (by norm_num) hCtot_pos.le) hδ.le)
        _ = 4 * Ctot * δ * (μ F).toReal := by ring
    exact h_final.trans_lt ((mul_le_mul_of_nonneg_right h_eps hF_toReal_pos.le).trans_lt
      (mul_lt_mul_of_pos_right (half_lt_self hε) hF_toReal_pos))
  have hR_lt : (μ (symmDiff (F * K) F)).toReal < ε * (μ F).toReal := by
    have h1 : (μ (symmDiff (F * K) F)).toReal ≤ 2 * Ctot * δ * (μ E).toReal := by
      have hcard : (SR.card : ℝ) ≤ max (SL.card : ℝ) (SR.card : ℝ) := le_max_right _ _
      have hsum_le : (4 * (SR.card : ℝ) + 1) * δ * (μ E).toReal ≤
          (4 * max (SL.card : ℝ) (SR.card : ℝ) + 1) * δ * (μ E).toReal := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hδ.le hE_toReal_pos.le)
      dsimp only [Ctot]
      calc (μ (symmDiff (F * K) F)).toReal
          ≤ 2 * ((μ {x | 1 / 4 < φ x ∧ φ x < 1 / 2}).toReal +
              8 * ∑ s ∈ SR, ∫ x, |φ (x * s⁻¹) - φ x| ∂μ) := hFK_le
        _ ≤ 2 * (8 * δ * (μ E).toReal +
              8 * ((4 * max (SL.card : ℝ) (SR.card : ℝ) + 1) * δ * (μ E).toReal)) := by linarith
        _ = 2 * (32 * max (SL.card : ℝ) (SR.card : ℝ) + 16) * δ * (μ E).toReal := by ring
    have h_final : (μ (symmDiff (F * K) F)).toReal ≤ 4 * Ctot * δ * (μ F).toReal := by
      calc (μ (symmDiff (F * K) F)).toReal
          ≤ 2 * Ctot * δ * (μ E).toReal := h1
        _ ≤ 2 * Ctot * δ * (2 * (μ F).toReal) :=
            mul_le_mul_of_nonneg_left hE_le_F
              (mul_nonneg (mul_nonneg (by norm_num) hCtot_pos.le) hδ.le)
        _ = 4 * Ctot * δ * (μ F).toReal := by ring
    exact h_final.trans_lt ((mul_le_mul_of_nonneg_right h_eps hF_toReal_pos.le).trans_lt
      (mul_lt_mul_of_pos_right (half_lt_self hε) hF_toReal_pos))
  exact ⟨F, hF_comp, hF_pos, hL_lt, hR_lt⟩

private lemma measure_rightProduct_symmDiff_mono {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] {C K F : Set G}
    (hCne : C.Nonempty) (hFc : IsCompact F) (hCK : C ⊆ K) :
    μ (symmDiff (F * C) F) ≤ 2 * μ (symmDiff (F * K) F) := by
  obtain ⟨c₀, hc₀⟩ := hCne
  have hF_ne : μ F ≠ ⊤ := hFc.measure_lt_top.ne
  have hsub1 : F \ (F * C) ⊆ F \ (F * {c₀}) :=
    Set.sdiff_subset_sdiff_right fun x ⟨y, hy, _, hc, hyc⟩ ↦ by
      rw [mem_singleton_iff] at hc; rw [hc] at hyc; exact Set.mem_mul.mpr ⟨y, hy, c₀, hc₀, hyc⟩
  have h_eq : μ (F \ (F * {c₀})) = μ ((F * {c₀}) \ F) := by
    have hmF : MeasurableSet F := hFc.isClosed.measurableSet
    have hmFc₀ : MeasurableSet (F * {c₀}) :=
      (hFc.mul isCompact_singleton).isClosed.measurableSet
    have hdisj1 : Disjoint (F \ (F * {c₀})) (F ∩ (F * {c₀})) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    have hdisj2 : Disjoint ((F * {c₀}) \ F) (F ∩ (F * {c₀})) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
    have h1 : μ (F \ (F * {c₀})) + μ (F ∩ (F * {c₀})) = μ F := by
      rw [← measure_union hdisj1 (hmF.inter hmFc₀), sdiff_union_inter]
    have h2 : μ ((F * {c₀}) \ F) + μ (F ∩ (F * {c₀})) = μ (F * {c₀}) := by
      rw [← measure_union hdisj2 (hmF.inter hmFc₀)]
      congr 1; ext x; by_cases hx1 : x ∈ F <;> by_cases hx2 : x ∈ F * {c₀} <;> simp [hx1]
    have h_mul : μ (F * {c₀}) = μ F := by
      rw [show F * {c₀} = (fun x ↦ x * c₀⁻¹) ⁻¹' F from by ext x; simp,
        measure_preimage_mul_right]
    exact (ENNReal.add_left_inj (ne_top_of_le_ne_top hF_ne
      (measure_mono inter_subset_left))).mp (h1.trans (h_mul.symm.trans h2.symm))
  have hsub2 : (F * {c₀}) \ F ⊆ (F * K) \ F :=
    Set.sdiff_subset_sdiff_left fun x ⟨y, hy, _, hc, hyc⟩ ↦ by
      rw [mem_singleton_iff] at hc; rw [hc] at hyc
      exact Set.mem_mul.mpr ⟨y, hy, c₀, hCK hc₀, hyc⟩
  have hdiff1 : μ ((F * C) \ F) ≤ μ (symmDiff (F * K) F) :=
    measure_mono (Set.sdiff_subset_sdiff_left (mul_subset_mul_left hCK) |>.trans subset_union_left)
  have hdiff2 : μ (F \ (F * C)) ≤ μ (symmDiff (F * K) F) :=
    (measure_mono hsub1).trans <| h_eq.le.trans <| (measure_mono hsub2).trans <|
      measure_mono subset_union_left
  calc μ (symmDiff (F * C) F)
      ≤ μ ((F * C) \ F) + μ (F \ (F * C)) := measure_union_le _ _
    _ ≤ μ (symmDiff (F * K) F) + μ (symmDiff (F * K) F) := add_le_add hdiff1 hdiff2
    _ = 2 * μ (symmDiff (F * K) F) := (two_mul _).symm

/-- **Emerson–Greenleaf existence theorem (two-sided Følner sequence)**: every locally compact
σ-compact Hausdorff amenable unimodular topological group (with a regular bi-invariant Haar
measure `μ`) admits a two-sided compact Følner sequence. -/
theorem exists_isTwoSidedFolnerSeq_of_amenable_unimodular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Amenable G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant] :
    ∃ F : ℕ → Set G, IsTwoSidedFolnerSeq μ F := by
  let K₀ : CompactExhaustion G := CompactExhaustion.choice G
  let K : ℕ → Set G := fun n ↦ insert (1 : G) (K₀ n)
  have hKc : ∀ n, IsCompact (K n) := fun n ↦ (K₀.isCompact n).insert 1
  have hKne : ∀ n, (K n).Nonempty := fun n ↦ ⟨1, mem_insert 1 _⟩
  choose F hFc hFpos hFL hFR using fun n : ℕ ↦
    exists_compact_two_sided_Folner_set μ (hKc n) (hKne n) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  refine ⟨F, ⟨hFc, hFpos, fun C hCc hCne ↦ ?_⟩, ⟨hFc, hFpos, fun C hCc hCne ↦ ?_⟩⟩
  · obtain ⟨N, hCN⟩ := K₀.exists_superset_of_isCompact hCc
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
        div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hlim
    filter_upwards [eventually_ge_atTop N] with n hn
    have hCK : C ⊆ K n := hCN.trans ((K₀.subset hn).trans (subset_insert 1 _))
    have hsymm_ne : μ (symmDiff (K n * F n) (F n)) ≠ ⊤ :=
      measure_symmDiff_ne_top ((hKc n).mul (hFc n)).measure_lt_top.ne (hFc n).measure_lt_top.ne
    have hF_toReal_pos : 0 < (μ (F n)).toReal :=
      ENNReal.toReal_pos (hFpos n).ne' (hFc n).measure_lt_top.ne
    have hmono : (μ (symmDiff (C * F n) (F n))).toReal ≤
        2 * (μ (symmDiff (K n * F n) (F n))).toReal := by
      simpa [ENNReal.toReal_mul] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hsymm_ne)
          (measure_leftProduct_symmDiff_mono (μ := μ) hCne (hFc n) hCK)
    calc (μ (symmDiff (C * F n) (F n))).toReal / (μ (F n)).toReal
        ≤ (2 * (μ (symmDiff (K n * F n) (F n))).toReal) / (μ (F n)).toReal :=
          div_le_div_of_nonneg_right hmono hF_toReal_pos.le
      _ = 2 * ((μ (symmDiff (K n * F n) (F n))).toReal / (μ (F n)).toReal) := by ring
      _ ≤ 2 * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hF_toReal_pos).mpr (hFL n).le) (by norm_num)
  · obtain ⟨N, hCN⟩ := K₀.exists_superset_of_isCompact hCc
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
        div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hlim
    filter_upwards [eventually_ge_atTop N] with n hn
    have hCK : C ⊆ K n := hCN.trans ((K₀.subset hn).trans (subset_insert 1 _))
    have hsymm_ne : μ (symmDiff (F n * K n) (F n)) ≠ ⊤ :=
      measure_symmDiff_ne_top ((hFc n).mul (hKc n)).measure_lt_top.ne (hFc n).measure_lt_top.ne
    have hF_toReal_pos : 0 < (μ (F n)).toReal :=
      ENNReal.toReal_pos (hFpos n).ne' (hFc n).measure_lt_top.ne
    have hmono : (μ (symmDiff (F n * C) (F n))).toReal ≤
        2 * (μ (symmDiff (F n * K n) (F n))).toReal := by
      simpa [ENNReal.toReal_mul] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hsymm_ne)
          (measure_rightProduct_symmDiff_mono (μ := μ) hCne (hFc n) hCK)
    calc (μ (symmDiff (F n * C) (F n))).toReal / (μ (F n)).toReal
        ≤ (2 * (μ (symmDiff (F n * K n) (F n))).toReal) / (μ (F n)).toReal :=
          div_le_div_of_nonneg_right hmono hF_toReal_pos.le
      _ = 2 * ((μ (symmDiff (F n * K n) (F n))).toReal / (μ (F n)).toReal) := by ring
      _ ≤ 2 * (1 / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hF_toReal_pos).mpr (hFR n).le) (by norm_num)

end FolnerExistence

end MeasureTheory
