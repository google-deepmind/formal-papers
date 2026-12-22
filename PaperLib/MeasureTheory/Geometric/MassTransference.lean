module

public import PaperLib.MeasureTheory.Geometric.MassTransferenceTree

import PaperLib.MeasureTheory.Covering.LocalDoublingDensity
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Beresnevich--Velani Mass Transference Principle

The Beresnevich--Velani Mass Transference Principle (2006) transfers full measure of a
$\limsup$ set of transformed balls $B_i^f = B(x_i, g^{-1}(f(r_i)))$ with respect to a
gauge-Ahlfors regular measure $\mu$ (with doubling gauge $g$) to full $\mathcal{H}^f$-measure of
the original $\limsup$ set $\limsup_{i \to \infty} B(x_i, r_i)$, whenever $f$ is a dimension
function with $r \mapsto f(r)/g(r)$ antitone on $(0, \infty)$.

## Main declarations

- `MeasureTheory.gaugeHausdorffMeasure_inter_limsup_eq_of_antitoneOn_div`
- `MeasureTheory.gaugeHausdorffMeasure_limsup_inter_eq_of_antitoneOn_div`
- `MeasureTheory.IsAhlforsRegularUpTo.gaugeHausdorffMeasure_inter_limsup_eq_of_antitoneOn_div`
- `MeasureTheory.IsAhlforsRegularUpTo.gaugeHausdorffMeasure_limsup_inter_eq_of_antitoneOn_div`
- `MeasureTheory.gaugeHausdorffMeasure_inter_limsup_Icc_rpow_eq_top`
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Auxiliary Dichotomy and Measurability Lemmas -/

section AuxLemmas

private lemma measurableSet_limsup_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x : ℕ → X) (r : ℕ → ℝ) :
    MeasurableSet (Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  exact MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet

private lemma antitoneOn_div_dichotomy {f g : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hg : IsDimensionFunction g) (hanti : AntitoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0)) :
    (∃ L : ℝ, 0 < L ∧ (∀ r : ℝ, 0 < r → f r / g r ≤ L) ∧
        Filter.Tendsto (fun r : ℝ ↦ f r / g r) (𝓝[>] 0) (𝓝 L)) ∨
      Filter.Tendsto (fun r : ℝ ↦ f r / g r) (𝓝[>] 0) Filter.atTop := by
  by_cases hbdd : BddAbove ((fun r : ℝ ↦ f r / g r) '' Set.Ioi 0)
  · left
    let L : ℝ := sSup ((fun r : ℝ ↦ f r / g r) '' Set.Ioi 0)
    have hle : ∀ r : ℝ, 0 < r → f r / g r ≤ L := fun r hr ↦
      le_csSup hbdd ⟨r, mem_Ioi.mpr hr, rfl⟩
    have hL_pos : 0 < L := lt_of_lt_of_le (div_pos (hf.pos one_pos) (hg.pos one_pos))
      (hle 1 one_pos)
    refine ⟨L, hL_pos, hle, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    have hne : ((fun r : ℝ ↦ f r / g r) '' Set.Ioi 0).Nonempty := ⟨f 1 / g 1, 1, one_pos, rfl⟩
    obtain ⟨_, ⟨r₁, hr₁, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self L hε)
    filter_upwards [Ioo_mem_nhdsGT hr₁] with r ⟨hr0, hrr₁⟩
    have h1 : f r₁ / g r₁ ≤ f r / g r := hanti hr0 hr₁ hrr₁.le
    have h2 : f r / g r ≤ L := hle r hr0
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · right
    refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    have hex : ∃ r₁ : ℝ, 0 < r₁ ∧ M < f r₁ / g r₁ := by
      by_contra hnot; push Not at hnot
      exact hbdd ⟨M, by rintro _ ⟨r, hr, rfl⟩; exact hnot r hr⟩
    obtain ⟨r₁, hr₁, hM⟩ := hex
    filter_upwards [Ioo_mem_nhdsGT hr₁] with r ⟨hr0, hrr₁⟩
    exact hM.le.trans (hanti hr0 hr₁ hrr₁.le)

private lemma exists_pos_ofReal_lt {R₀ : ℝ≥0∞} (hR₀ : 0 < R₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < R₀ := by
  by_cases htop : R₀ = ⊤
  · exact ⟨1, one_pos, by simp [htop]⟩
  · have hpos : 0 < R₀.toReal := ENNReal.toReal_pos hR₀.ne' htop
    refine ⟨R₀.toReal / 2, half_pos hpos, ?_⟩
    conv_rhs => rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)

end AuxLemmas

/-! ### Bounded-Ratio Local Density Case -/

section BoundedRatioCase

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma measure_diff_limsup_eq_zero_of_bddAbove
    {μ : Measure X} {g f : ℝ → ℝ} {c₁ c₂ r₀ L : ℝ} {K : Set X}
    (hreg : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K)
    (hg : IsDoublingDimensionFunction g) (hf : IsDimensionFunction f)
    (hL_pos : 0 < L) (hL_le : ∀ r : ℝ, 0 < r → f r / g r ≤ L)
    {x : ℕ → X} {r : ℕ → ℝ} (hx : ∀ i, x i ∈ K) (hr : ∀ i, 0 < r i)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : ∀ z ∈ K, ∀ ρ : ℝ, 0 < ρ →
      μ (Metric.ball z ρ ∩ Filter.limsup (fun i ↦ transformedBall g f (x i) (r i)) Filter.atTop) =
        μ (Metric.ball z ρ)) :
    μ (K \ Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) = 0 := by
  classical
  let E : Set X := Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop
  let Ef : Set X := Filter.limsup (fun i ↦ transformedBall g f (x i) (r i)) Filter.atTop
  let rf : ℕ → ℝ := fun i ↦ transformedRadius g f (r i)
  have hE_meas : MeasurableSet E := measurableSet_limsup_ball x r
  have hg_dim : IsDimensionFunction g := hg.isDimensionFunction
  obtain ⟨C₁₀, hC₁₀, r₁₀, hr₁₀, hscale⟩ := hg.scale_le (k := 10) (by norm_num)
  have hrf_tend : Filter.Tendsto rf Filter.atTop (𝓝[>] 0) :=
    tendsto_transformedRadius_zero hg_dim hf hr hr_tend
  have hrf_tend0 : Filter.Tendsto rf Filter.atTop (𝓝 0) :=
    hrf_tend.mono_right nhdsWithin_le_nhds
  have hev_i : ∀ᶠ i : ℕ in Filter.atTop,
      0 < rf i ∧ r i ≤ r₁₀ ∧ rf i ≤ min (r₀ / 5) r₁₀ ∧ g (rf i) = f (r i) := by
    have h1 : ∀ᶠ i : ℕ in Filter.atTop, r i < min r₁₀ r₀ :=
      hr_tend.eventually (gt_mem_nhds (lt_min hr₁₀ hreg.r₀_pos))
    have h2 : ∀ᶠ i : ℕ in Filter.atTop, rf i < min (r₀ / 5) r₁₀ :=
      hrf_tend0.eventually (gt_mem_nhds (lt_min (by linarith [hreg.r₀_pos]) hr₁₀))
    have h3 : ∀ᶠ i : ℕ in Filter.atTop, f (r i) < g r₀ :=
      (hf.tendsto_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hr_tend (Eventually.of_forall hr))).eventually (gt_mem_nhds (hg_dim.pos hreg.r₀_pos))
    filter_upwards [h1, h2, h3, hrf_tend.eventually self_mem_nhdsWithin] with i hi1 hi2 hi3 hi_pos
    exact ⟨hi_pos, hi1.le.trans (min_le_left _ _), hi2.le,
      apply_gaugeInv_eq_of_isDimensionFunction hg_dim hreg.r₀_pos (hf.pos (hr i)) hi3⟩
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hev_i
  let C_tot : ℝ := max (C₁₀ * L * C₁₀) C₁₀
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le hC₁₀ (le_max_right _ _)
  let c_dens : ℝ := c₁ / (c₂ * C_tot)
  have hcdens_pos : 0 < c_dens := div_pos hreg.c₁_pos (mul_pos hreg.c₂_pos hCtot_pos)
  have hdens : ∀ z ∈ K, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ →
      ENNReal.ofReal c_dens * μ (Metric.ball z ρ) ≤ μ (E ∩ Metric.ball z ρ) := by
    intro z hz ρ hρ hρ0
    have hfin_B : μ (Metric.ball z ρ) < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt
        ((hreg.measure_closedBall_le hz hρ hρ0).trans_lt ENNReal.ofReal_lt_top)
    have htail_ge : ∀ m : ℕ, m₀ ≤ m →
        ENNReal.ofReal c_dens * μ (Metric.ball z ρ) ≤
          μ ((⋃ i ≥ m, Metric.ball (x i) (r i)) ∩ Metric.ball z ρ) := by
      intro m hm
      let F : Set ℕ := {i : ℕ | m ≤ i ∧ Metric.closedBall (x i) (rf i) ⊆ Metric.ball z ρ}
      have hcov_F : Metric.ball z ρ ∩ Ef ⊆ ⋃ i ∈ F, Metric.closedBall (x i) (rf i) := by
        intro y ⟨hyB, hyEf⟩
        obtain ⟨δ, hδ_pos, hδB⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hyB
        obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp
          (hrf_tend0.eventually (gt_mem_nhds (half_pos hδ_pos)))
        dsimp only [Ef] at hyEf
        rw [Filter.limsup_eq_iInf_iSup_of_nat] at hyEf
        simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hyEf
        obtain ⟨i, hi_ge, hyi⟩ := hyEf (max m m₁)
        have him : m ≤ i := (le_max_left m m₁).trans hi_ge
        have hri_lt : rf i < δ / 2 := hm₁ i ((le_max_right m m₁).trans hi_ge)
        have hsubB : Metric.closedBall (x i) (rf i) ⊆ Metric.ball z ρ := fun w hw ↦ hδB <| by
          rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hw
          rw [transformedBall_def, Metric.mem_ball] at hyi
          have htri := dist_triangle w (x i) y; rw [dist_comm (x i) y] at htri; linarith
        exact mem_iUnion₂.mpr ⟨i, ⟨him, hsubB⟩, Metric.ball_subset_closedBall hyi⟩
      obtain ⟨J, hJF, hJ_disj, hJ_cov⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall F x rf (min (r₀ / 5) r₁₀)
          (fun i hi ↦ (hm₀ i (hm.trans hi.1)).2.2.1) 5 (by norm_num)
      have hcov_J : Metric.ball z ρ ∩ Ef ⊆ ⋃ i ∈ J, Metric.closedBall (x i) (5 * rf i) := by
        intro y hy
        rcases mem_iUnion₂.mp (hcov_F hy) with ⟨i, hiF, hyi⟩
        obtain ⟨j, hjJ, hij⟩ := hJ_cov i hiF
        exact mem_iUnion₂.mpr ⟨j, hjJ, hij hyi⟩
      let r' : ℕ → ℝ := fun i ↦ min (r i) (rf i) / 2
      have hr'_pos : ∀ i ∈ J, 0 < r' i := fun i hi ↦
        half_pos (lt_min (hr i) (hm₀ i (hm.trans (hJF hi).1)).1)
      have hsub_rf : ∀ i ∈ J, Metric.closedBall (x i) (r' i) ⊆ Metric.closedBall (x i) (rf i) :=
        fun i hi ↦ Metric.closedBall_subset_closedBall <| by
          have hpos := (hm₀ i (hm.trans (hJF hi).1)).1
          dsimp only [r']; linarith [min_le_right (r i) (rf i)]
      have hsub_r : ∀ i ∈ J, Metric.closedBall (x i) (r' i) ⊆ Metric.ball (x i) (r i) :=
        fun i hi ↦ Metric.closedBall_subset_ball <| by
          dsimp only [r']; linarith [hr i, min_le_left (r i) (rf i)]
      have hmeasure_step : ∀ i ∈ J,
          μ (Metric.closedBall (x i) (5 * rf i)) ≤
            ENNReal.ofReal (c₂ * C_tot / c₁) * μ (Metric.closedBall (x i) (r' i)) := by
        intro i hi
        obtain ⟨hrf_pos, hri_r10, hrf_le, hgrf_eq⟩ := hm₀ i (hm.trans (hJF hi).1)
        have hr'_le_r0 : r' i ≤ r₀ := by
          have h1 : rf i ≤ r₀ / 5 := hrf_le.trans (min_le_left _ _)
          dsimp only [r']; linarith [min_le_right (r i) (rf i), hreg.r₀_pos]
        have hup : μ (Metric.closedBall (x i) (5 * rf i)) ≤
            ENNReal.ofReal (c₂ * g (5 * rf i)) :=
          hreg.measure_closedBall_le (hx i) (by positivity)
            (by linarith [hrf_le.trans (min_le_left _ _)])
        have hlow : ENNReal.ofReal (c₁ * g (r' i)) ≤ μ (Metric.closedBall (x i) (r' i)) :=
          hreg.le_measure_closedBall (hx i) (hr'_pos i hi) hr'_le_r0
        have hg_bound : g (5 * rf i) ≤ C_tot * g (r' i) := by
          have h5_le_10 : g (5 * rf i) ≤ g (10 * rf i) :=
            hg_dim.monotoneOn (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
              (by linarith)
          rcases le_total (r i) (rf i) with hle_r | hle_rf
          · have hr'_eq : r' i = r i / 2 := by simp [r', min_eq_left hle_r]
            have h1 : g (5 * rf i) ≤ C₁₀ * g (rf i) :=
              h5_le_10.trans (hscale (rf i) hrf_pos (hrf_le.trans (min_le_right _ _)))
            have h2 : f (r i) ≤ L * g (r i) :=
              (div_le_iff₀ (hg_dim.pos (hr i))).mp (hL_le (r i) (hr i))
            have h3 : g (r i) ≤ C₁₀ * g (r' i) := by
              rw [hr'_eq]
              have hmono : g (r i) ≤ g (10 * (r i / 2)) :=
                hg_dim.monotoneOn (mem_Ioi.mpr (hr i)) (mem_Ioi.mpr (by linarith [hr i]))
                  (by linarith [hr i])
              exact hmono.trans (hscale (r i / 2) (half_pos (hr i)) (by linarith [hr i]))
            have h4 : g (5 * rf i) ≤ C₁₀ * L * C₁₀ * g (r' i) := by
              rw [hgrf_eq] at h1
              calc g (5 * rf i) ≤ C₁₀ * f (r i) := h1
                _ ≤ C₁₀ * (L * g (r i)) := mul_le_mul_of_nonneg_left h2 hC₁₀.le
                _ ≤ C₁₀ * (L * (C₁₀ * g (r' i))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hL_pos.le) hC₁₀.le
                _ = C₁₀ * L * C₁₀ * g (r' i) := by ring
            exact h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (hg_dim.pos (hr'_pos i hi)).le)
          · have hr'_eq : r' i = rf i / 2 := by simp [r', min_eq_right hle_rf]
            have h1 : g (5 * rf i) ≤ C₁₀ * g (r' i) := by
              rw [hr'_eq, show (5 : ℝ) * rf i = 10 * (rf i / 2) by ring]
              exact hscale (rf i / 2) (half_pos hrf_pos)
                (by linarith [hrf_le.trans (min_le_right _ _)])
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
              (hg_dim.pos (hr'_pos i hi)).le)
        have hCrat_pos : 0 < c₂ * C_tot / c₁ :=
          div_pos (mul_pos hreg.c₂_pos hCtot_pos) hreg.c₁_pos
        have halg : c₂ * (C_tot * g (r' i)) = (c₂ * C_tot / c₁) * (c₁ * g (r' i)) := by
          have hc₁ := hreg.c₁_pos.ne'; field_simp [hc₁]
        calc μ (Metric.closedBall (x i) (5 * rf i))
            ≤ ENNReal.ofReal (c₂ * g (5 * rf i)) := hup
          _ ≤ ENNReal.ofReal (c₂ * (C_tot * g (r' i))) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg_bound hreg.c₂_pos.le)
          _ = ENNReal.ofReal (c₂ * C_tot / c₁) * ENNReal.ofReal (c₁ * g (r' i)) := by
              rw [halg, ENNReal.ofReal_mul hCrat_pos.le]
          _ ≤ ENNReal.ofReal (c₂ * C_tot / c₁) * μ (Metric.closedBall (x i) (r' i)) := by gcongr
      have hdisj' : J.PairwiseDisjoint (fun i ↦ Metric.closedBall (x i) (r' i)) := by
        intro i hi j hj hij
        exact (hJ_disj hi hj hij).mono (hsub_rf i hi) (hsub_rf j hj)
      have hunion_sub : (⋃ i ∈ J, Metric.closedBall (x i) (r' i)) ⊆
          (⋃ i ≥ m, Metric.ball (x i) (r i)) ∩ Metric.ball z ρ :=
        iUnion₂_subset fun i hi ↦ subset_inter
          ((hsub_r i hi).trans (subset_iUnion₂_of_subset i (hJF hi).1 Subset.rfl))
          ((hsub_rf i hi).trans (hJF hi).2)
      have hB_le : μ (Metric.ball z ρ) ≤
          ENNReal.ofReal (c₂ * C_tot / c₁) *
            μ ((⋃ i ≥ m, Metric.ball (x i) (r i)) ∩ Metric.ball z ρ) := by
        calc μ (Metric.ball z ρ)
            = μ (Metric.ball z ρ ∩ Ef) := (hfull z hz ρ hρ).symm
          _ ≤ μ (⋃ i ∈ J, Metric.closedBall (x i) (5 * rf i)) := measure_mono hcov_J
          _ ≤ ∑' i : J, μ (Metric.closedBall (x i) (5 * rf i)) := by
              rw [biUnion_eq_iUnion]; exact measure_iUnion_le _
          _ ≤ ∑' i : J, (ENNReal.ofReal (c₂ * C_tot / c₁) *
                μ (Metric.closedBall (x i) (r' i))) :=
              tsum_le_tsum fun i ↦ hmeasure_step i i.property
          _ = ENNReal.ofReal (c₂ * C_tot / c₁) *
                ∑' i : J, μ (Metric.closedBall (x i) (r' i)) := ENNReal.tsum_mul_left
          _ = ENNReal.ofReal (c₂ * C_tot / c₁) *
                μ (⋃ i ∈ J, Metric.closedBall (x i) (r' i)) := by
              rw [measure_biUnion (Set.to_countable J) hdisj' fun _ _ ↦ measurableSet_closedBall]
          _ ≤ ENNReal.ofReal (c₂ * C_tot / c₁) *
                μ ((⋃ i ≥ m, Metric.ball (x i) (r i)) ∩ Metric.ball z ρ) := by gcongr
      have hprod : ENNReal.ofReal c_dens * ENNReal.ofReal (c₂ * C_tot / c₁) = 1 := by
        rw [← ENNReal.ofReal_mul hcdens_pos.le]
        have h1 : c_dens * (c₂ * C_tot / c₁) = 1 := by
          dsimp only [c_dens]; field_simp [hreg.c₁_pos.ne', hreg.c₂_pos.ne', hCtot_pos.ne']
        rw [h1, ENNReal.ofReal_one]
      calc ENNReal.ofReal c_dens * μ (Metric.ball z ρ)
          ≤ ENNReal.ofReal c_dens * (ENNReal.ofReal (c₂ * C_tot / c₁) *
              μ ((⋃ i ≥ m, Metric.ball (x i) (r i)) ∩ Metric.ball z ρ)) := by gcongr
        _ = μ ((⋃ i ≥ m, Metric.ball (x i) (r i)) ∩ Metric.ball z ρ) := by
            rw [← mul_assoc, hprod, one_mul]
    let S : ℕ → Set X := fun m ↦ (⋃ i ≥ m, Metric.ball (x i) (r i)) ∩ Metric.ball z ρ
    have hS_eq : (⋂ m : ℕ, S m) = E ∩ Metric.ball z ρ := by
      ext y; simp only [S, E, Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter,
        Set.iSup_eq_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
      exact ⟨fun h ↦ ⟨fun m ↦ (h m).1, (h 0).2⟩, fun ⟨h1, h2⟩ m ↦ ⟨h1 m, h2⟩⟩
    have hS_anti : Antitone S := fun a b hab ↦
      inter_subset_inter_left _ (iUnion₂_subset fun i hi ↦
        subset_iUnion₂_of_subset i (hab.trans hi) Subset.rfl)
    have hS_meas : ∀ m, NullMeasurableSet (S m) μ := fun m ↦
      ((MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
        Metric.isOpen_ball.measurableSet).inter Metric.isOpen_ball.measurableSet).nullMeasurableSet
    have hS_fin : ∃ m, μ (S m) ≠ ⊤ :=
      ⟨0, ((measure_mono inter_subset_right).trans_lt hfin_B).ne⟩
    have htend_S := tendsto_measure_iInter_atTop hS_meas hS_anti hS_fin
    rw [hS_eq] at htend_S
    exact ge_of_tendsto htend_S (Filter.eventually_atTop.mpr ⟨m₀, htail_ge⟩)
  obtain ⟨s, hs_cnt, hs_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun z : K ↦ Metric.ball (z : X) r₀)
      (fun _ ↦ Metric.isOpen_ball)
  have hK_sub : K \ E ⊆ ⋃ z ∈ s, (K ∩ Metric.ball (z : X) r₀) \ E := fun y ⟨hyK, hyE⟩ ↦ by
    have hy_in : y ∈ ⋃ z : K, Metric.ball (z : X) r₀ :=
      mem_iUnion.mpr ⟨⟨y, hyK⟩, Metric.mem_ball_self hreg.r₀_pos⟩
    rw [← hs_eq] at hy_in
    rcases mem_iUnion₂.mp hy_in with ⟨z, hzs, hyz⟩
    exact mem_iUnion₂.mpr ⟨z, hzs, ⟨hyK, hyz⟩, hyE⟩
  have hloc_doub : IsLocallyDoublingOn μ K := hreg.isLocallyDoublingOn hg
  have hpiece : ∀ z : K, μ ((K ∩ Metric.ball (z : X) r₀) \ E) = 0 := fun z ↦ by
    let Bz : Set X := Metric.ball (z : X) r₀
    let μz : Measure X := μ.restrict Bz
    have hfin_Bz : μ Bz < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt
        ((hreg.measure_closedBall_le z.property hreg.r₀_pos le_rfl).trans_lt ENNReal.ofReal_lt_top)
    have : IsFiniteMeasure μz := ⟨by rw [Measure.restrict_apply_univ]; exact hfin_Bz⟩
    have hDz : IsLocallyDoublingOn μz (K ∩ Bz) := by
      obtain ⟨C, hC, hdoub⟩ := hloc_doub
      refine ⟨C, hC, fun y ⟨hyK, hyB⟩ ↦ ?_⟩
      obtain ⟨r₁, hr₁, hball⟩ := hdoub y hyK
      obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hyB
      refine ⟨min r₁ (δ / 2), lt_min hr₁ (half_pos hδ), fun ρ hρ hle ↦ ?_⟩
      have h2sub : Metric.ball y (2 * ρ) ⊆ Bz :=
        (Metric.ball_subset_ball (by linarith [hle.trans (min_le_right _ _)])).trans hδB
      have h1sub : Metric.ball y ρ ⊆ Bz :=
        (Metric.ball_subset_ball (by linarith)).trans h2sub
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        inter_eq_left.mpr h2sub, inter_eq_left.mpr h1sub]
      exact hball ρ hρ (hle.trans (min_le_left _ _))
    have hdens_z : ∀ y ∈ K ∩ Bz, ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₁ →
        ENNReal.ofReal c_dens * μz (Metric.ball y ρ) ≤ μz (E ∩ Metric.ball y ρ) := by
      intro y ⟨hyK, hyB⟩
      obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hyB
      refine ⟨min r₀ δ, lt_min hreg.r₀_pos hδ, fun ρ hρ hle ↦ ?_⟩
      have hsub : Metric.ball y ρ ⊆ Bz :=
        (Metric.ball_subset_ball (hle.trans (min_le_right _ _))).trans hδB
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Measure.restrict_apply (hE_meas.inter Metric.isOpen_ball.measurableSet),
        inter_eq_left.mpr hsub, inter_assoc, inter_eq_left.mpr hsub]
      exact hdens y hyK ρ hρ (hle.trans (min_le_left _ _))
    have hzero := measure_diff_eq_zero_of_forall_pos_density hDz hE_meas.nullMeasurableSet
      hcdens_pos hdens_z
    have hEq : μ ((K ∩ Bz) \ E) = μz ((K ∩ Bz) \ E) := by
      rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
      congr 1; ext y; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
    exact hEq.trans hzero
  exact le_antisymm ((measure_mono hK_sub).trans
    ((measure_biUnion_null_iff hs_cnt).mpr fun z _ ↦ hpiece z).le) zero_le

end BoundedRatioCase

/-! ### Beresnevich--Velani Mass Transference Principle -/

section MassTransferencePrinciple

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Beresnevich--Velani Mass Transference Principle (local form, general doubling gauge)**.
Let $\mu$ be a Borel measure on a separable metric space $X$ that is gauge-Ahlfors regular on a
locally compact subset $K$ for a doubling dimension function $g$, and let $f$ be a dimension
function with $r \mapsto f(r)/g(r)$ antitone on $(0, \infty)$. For any sequence of balls
$B_i = B(x_i, r_i)$ with $x_i \in K$ and $r_i \to 0^+$, if the transformed $\limsup$ set
$\limsup_i B(x_i, g^{-1}(f(r_i)))$ has full $\mu$-measure in every open ball centered in $K$, then
$\mathcal{H}^f(B(z, \rho) \cap K \cap \limsup_i B_i) = \mathcal{H}^f(B(z, \rho) \cap K)$ for every
$z \in K$ and $\rho > 0$. -/
theorem gaugeHausdorffMeasure_inter_limsup_eq_of_antitoneOn_div
    {μ : Measure X} {g f : ℝ → ℝ} {c₁ c₂ r₀ : ℝ} {K : Set X}
    (hreg : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K)
    (hg : IsDoublingDimensionFunction g) (hf : IsDimensionFunction f)
    (hanti : AntitoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0))
    (hK_loc : ∀ z ∈ K, ∃ ρ > 0, IsCompact (K ∩ Metric.closedBall z ρ))
    {x : ℕ → X} {r : ℕ → ℝ} (hx : ∀ i, x i ∈ K) (hr : ∀ i, 0 < r i)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : ∀ z ∈ K, ∀ ρ : ℝ, 0 < ρ →
      μ (Metric.ball z ρ ∩ Filter.limsup (fun i ↦ transformedBall g f (x i) (r i)) Filter.atTop) =
        μ (Metric.ball z ρ))
    {z : X} (hz : z ∈ K) {ρ : ℝ} (hρ : 0 < ρ) :
    gaugeHausdorffMeasure f
      (Metric.ball z ρ ∩ K ∩ Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) =
      gaugeHausdorffMeasure f (Metric.ball z ρ ∩ K) := by
  let E : Set X := Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop
  have hE_meas : MeasurableSet E := measurableSet_limsup_ball x r
  rcases antitoneOn_div_dichotomy hf hg.isDimensionFunction hanti with
    ⟨L, hL_pos, hL_le, hL_tend⟩ | hdiv
  · have hμ_null : μ (K \ E) = 0 :=
      measure_diff_limsup_eq_zero_of_bddAbove hreg hg hf hL_pos hL_le hx hr hr_tend hfull
    have hHg_null : gaugeHausdorffMeasure g (K \ E) = 0 :=
      hreg.gaugeHausdorffMeasure_eq_zero_of_measure_eq_zero hg sdiff_subset hμ_null
    have hHf_eq : (gaugeHausdorffMeasure f : Measure X) =
        ENNReal.ofReal L • gaugeHausdorffMeasure g :=
      gaugeHausdorffMeasure_eq_smul_of_tendsto_div hL_pos
        (Eventually.mono self_mem_nhdsWithin fun _ hr ↦ hg.isDimensionFunction.pos hr) hL_tend
    have hHf_null : gaugeHausdorffMeasure f ((Metric.ball z ρ ∩ K) \ E) = 0 :=
      measure_mono_null (sdiff_subset_sdiff_left inter_subset_right)
        (by rw [hHf_eq, FunLike.coe_smul, Pi.smul_apply, hHg_null, smul_zero])
    have hadd := measure_inter_add_sdiff (Metric.ball z ρ ∩ K) hE_meas
      (μ := gaugeHausdorffMeasure f)
    rw [hHf_null, add_zero] at hadd; exact hadd
  · have htop : gaugeHausdorffMeasure f (Metric.ball z ρ ∩ K ∩ E) = ⊤ :=
      gaugeHausdorffMeasure_inter_ball_limsup_eq_top_of_tendsto_div_atTop
        hreg hg hf hanti hdiv hK_loc hx hr hr_tend hfull hz hρ
    have htop_B : gaugeHausdorffMeasure f (Metric.ball z ρ ∩ K) = ⊤ :=
      eq_top_iff.mpr (htop.ge.trans (measure_mono inter_subset_left))
    rw [htop, htop_B]

/-- **Beresnevich--Velani Mass Transference Principle (global form, general doubling gauge)**.
Under the hypotheses of `gaugeHausdorffMeasure_inter_limsup_eq_of_antitoneOn_div`,
$\mathcal{H}^f(K \cap \limsup_i B_i) = \mathcal{H}^f(K)$. -/
theorem gaugeHausdorffMeasure_limsup_inter_eq_of_antitoneOn_div
    {μ : Measure X} {g f : ℝ → ℝ} {c₁ c₂ r₀ : ℝ} {K : Set X}
    (hreg : IsGaugeAhlforsRegularUpTo μ g c₁ c₂ r₀ K)
    (hg : IsDoublingDimensionFunction g) (hf : IsDimensionFunction f)
    (hanti : AntitoneOn (fun r : ℝ ↦ f r / g r) (Set.Ioi 0))
    (hK_loc : ∀ z ∈ K, ∃ ρ > 0, IsCompact (K ∩ Metric.closedBall z ρ))
    {x : ℕ → X} {r : ℕ → ℝ} (hx : ∀ i, x i ∈ K) (hr : ∀ i, 0 < r i)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : ∀ z ∈ K, ∀ ρ : ℝ, 0 < ρ →
      μ (Metric.ball z ρ ∩ Filter.limsup (fun i ↦ transformedBall g f (x i) (r i)) Filter.atTop) =
        μ (Metric.ball z ρ)) :
    gaugeHausdorffMeasure f
      (K ∩ Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) =
      gaugeHausdorffMeasure f K := by
  let E : Set X := Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop
  have hE_meas : MeasurableSet E := measurableSet_limsup_ball x r
  rcases antitoneOn_div_dichotomy hf hg.isDimensionFunction hanti with
    ⟨L, hL_pos, hL_le, hL_tend⟩ | hdiv
  · have hμ_null : μ (K \ E) = 0 :=
      measure_diff_limsup_eq_zero_of_bddAbove hreg hg hf hL_pos hL_le hx hr hr_tend hfull
    have hHg_null : gaugeHausdorffMeasure g (K \ E) = 0 :=
      hreg.gaugeHausdorffMeasure_eq_zero_of_measure_eq_zero hg sdiff_subset hμ_null
    have hHf_eq : (gaugeHausdorffMeasure f : Measure X) =
        ENNReal.ofReal L • gaugeHausdorffMeasure g :=
      gaugeHausdorffMeasure_eq_smul_of_tendsto_div hL_pos
        (Eventually.mono self_mem_nhdsWithin fun _ hr ↦ hg.isDimensionFunction.pos hr) hL_tend
    have hHf_null : gaugeHausdorffMeasure f (K \ E) = 0 := by
      rw [hHf_eq, FunLike.coe_smul, Pi.smul_apply, hHg_null, smul_zero]
    have hadd := measure_inter_add_sdiff K hE_meas (μ := gaugeHausdorffMeasure f)
    rw [hHf_null, add_zero] at hadd; exact hadd
  · rcases K.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    · have htop_loc : gaugeHausdorffMeasure f (Metric.ball z 1 ∩ K ∩ E) = ⊤ :=
        gaugeHausdorffMeasure_inter_ball_limsup_eq_top_of_tendsto_div_atTop
          hreg hg hf hanti hdiv hK_loc hx hr hr_tend hfull hz one_pos
      have htop_KE : gaugeHausdorffMeasure f (K ∩ E) = ⊤ :=
        eq_top_iff.mpr (htop_loc.ge.trans
          (measure_mono (inter_subset_inter_left E inter_subset_right)))
      have htop_K : gaugeHausdorffMeasure f K = ⊤ :=
        eq_top_iff.mpr (htop_KE.ge.trans (measure_mono inter_subset_left))
      rw [htop_KE, htop_K]

/-- **Beresnevich--Velani Mass Transference Principle (local Ahlfors $s$-regular form)**.
Specialization of `gaugeHausdorffMeasure_inter_limsup_eq_of_antitoneOn_div` to a power-Ahlfors
$s$-regular measure (`IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K`, $s > 0$) with transformed balls
$B_i^f = B(x_i, f(r_i)^{1/s})$. -/
theorem IsAhlforsRegularUpTo.gaugeHausdorffMeasure_inter_limsup_eq_of_antitoneOn_div
    {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {K : Set X}
    (hreg : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K) (hs : 0 < s) (hK_supp : μ Kᶜ = 0)
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hanti : AntitoneOn (fun r : ℝ ↦ f r / r ^ s) (Set.Ioi 0))
    (hK_loc : ∀ z ∈ K, ∃ ρ > 0, IsCompact (K ∩ Metric.closedBall z ρ))
    {x : ℕ → X} {r : ℕ → ℝ} (hx : ∀ i, x i ∈ K) (hr : ∀ i, 0 < r i)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : ∀ z ∈ K, ∀ ρ : ℝ, 0 < ρ →
      μ (Metric.ball z ρ ∩
          Filter.limsup (fun i ↦ Metric.ball (x i) (f (r i) ^ s⁻¹)) Filter.atTop) =
        μ (Metric.ball z ρ))
    {z : X} (hz : z ∈ K) {ρ : ℝ} (hρ : 0 < ρ) :
    gaugeHausdorffMeasure f
      (Metric.ball z ρ ∩ K ∩ Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) =
      gaugeHausdorffMeasure f (Metric.ball z ρ ∩ K) := by
  obtain ⟨r₀, hr₀, hr₀R⟩ := exists_pos_ofReal_lt hreg.R₀_pos
  have hgreg := hreg.isGaugeAhlforsRegularUpTo hK_supp hr₀ hr₀R
  have htr : (fun i ↦ transformedBall (fun t : ℝ ↦ t ^ s) f (x i) (r i)) =
      fun i ↦ Metric.ball (x i) (f (r i) ^ s⁻¹) := by
    funext i
    simpa [one_div] using transformedBall_rpow hs f (x i) (hf.pos (hr i))
  exact MeasureTheory.gaugeHausdorffMeasure_inter_limsup_eq_of_antitoneOn_div hgreg
    (isDoublingDimensionFunction_rpow hs) hf hanti hK_loc hx hr hr_tend
    (by simpa only [htr] using hfull) hz hρ

/-- **Beresnevich--Velani Mass Transference Principle (global Ahlfors $s$-regular form)**.
Specialization of `gaugeHausdorffMeasure_limsup_inter_eq_of_antitoneOn_div` to a power-Ahlfors
$s$-regular measure (`IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K`, $s > 0$). -/
theorem IsAhlforsRegularUpTo.gaugeHausdorffMeasure_limsup_inter_eq_of_antitoneOn_div
    {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {K : Set X}
    (hreg : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ K) (hs : 0 < s) (hK_supp : μ Kᶜ = 0)
    {f : ℝ → ℝ} (hf : IsDimensionFunction f)
    (hanti : AntitoneOn (fun r : ℝ ↦ f r / r ^ s) (Set.Ioi 0))
    (hK_loc : ∀ z ∈ K, ∃ ρ > 0, IsCompact (K ∩ Metric.closedBall z ρ))
    {x : ℕ → X} {r : ℕ → ℝ} (hx : ∀ i, x i ∈ K) (hr : ∀ i, 0 < r i)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : ∀ z ∈ K, ∀ ρ : ℝ, 0 < ρ →
      μ (Metric.ball z ρ ∩
          Filter.limsup (fun i ↦ Metric.ball (x i) (f (r i) ^ s⁻¹)) Filter.atTop) =
        μ (Metric.ball z ρ)) :
    gaugeHausdorffMeasure f
      (K ∩ Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) =
      gaugeHausdorffMeasure f K := by
  obtain ⟨r₀, hr₀, hr₀R⟩ := exists_pos_ofReal_lt hreg.R₀_pos
  have hgreg := hreg.isGaugeAhlforsRegularUpTo hK_supp hr₀ hr₀R
  have htr : (fun i ↦ transformedBall (fun t : ℝ ↦ t ^ s) f (x i) (r i)) =
      fun i ↦ Metric.ball (x i) (f (r i) ^ s⁻¹) := by
    funext i
    simpa [one_div] using transformedBall_rpow hs f (x i) (hf.pos (hr i))
  exact MeasureTheory.gaugeHausdorffMeasure_limsup_inter_eq_of_antitoneOn_div hgreg
    (isDoublingDimensionFunction_rpow hs) hf hanti hK_loc hx hr hr_tend
    (by simpa only [htr] using hfull)

end MassTransferencePrinciple

/-! ### Nontrivial Witness on `[0, 1]` -/

section Witnesses

/-- Concrete non-vacuity witness on `K = [0, 1] ⊂ ℝ`: for any `0 < s < 1` and any sequence of
balls `B(x_i, r_i)` (`x_i ∈ [0, 1]`, `r_i → 0⁺`) whose `r_i^s`-enlarged `limsup` set has full
Lebesgue measure in every ball centered in `[0, 1]`, the `r ↦ r^s` Hausdorff measure of
`B(z, ρ) ∩ [0, 1] ∩ limsup B(x_i, r_i)` is `∞`. -/
theorem gaugeHausdorffMeasure_inter_limsup_Icc_rpow_eq_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {x : ℕ → ℝ} {r : ℕ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ i, 0 < r i)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      (volume.restrict (Set.Icc (0 : ℝ) 1))
        (Metric.ball z ρ ∩
          Filter.limsup (fun i ↦ Metric.ball (x i) (r i ^ s)) Filter.atTop) =
        (volume.restrict (Set.Icc (0 : ℝ) 1)) (Metric.ball z ρ))
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) {ρ : ℝ} (hρ : 0 < ρ) :
    gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ s)
      (Metric.ball z ρ ∩ Set.Icc (0 : ℝ) 1 ∩
        Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) = ⊤ := by
  have hg : IsDoublingDimensionFunction (fun t : ℝ ↦ t ^ (1 : ℝ)) :=
    isDoublingDimensionFunction_rpow one_pos
  have hf : IsDimensionFunction (fun t : ℝ ↦ t ^ s) := isDimensionFunction_rpow hs0
  have hreg : IsGaugeAhlforsRegularUpTo (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun t : ℝ ↦ t ^ (1 : ℝ)) 1 2 1 (Set.Icc (0 : ℝ) 1) := by
    have h := isGaugeAhlforsRegularUpTo_volume_Icc
    exact ⟨h.c₁_pos, h.c₂_pos, h.r₀_pos, h.measure_compl, fun y hy t ht ht1 ↦
      ⟨by simpa [Real.rpow_one] using h.le_measure_closedBall hy ht ht1,
       by simpa [Real.rpow_one] using h.measure_closedBall_le hy ht ht1⟩⟩
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ s / t ^ (1 : ℝ)) (Set.Ioi 0) := by
    intro a ha b hb hab
    have heq : ∀ t : ℝ, 0 < t → t ^ s / t ^ (1 : ℝ) = (t ^ (1 - s))⁻¹ := fun t ht ↦ by
      rw [Real.rpow_one, Real.rpow_sub ht, Real.rpow_one, inv_div]
    dsimp only; rw [heq a ha, heq b hb]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha _)
      (Real.rpow_le_rpow ha.le hab (sub_nonneg.mpr hs1.le))
  have hdiv : Filter.Tendsto (fun t : ℝ ↦ t ^ s / t ^ (1 : ℝ)) (𝓝[>] 0) Filter.atTop := by
    have hcongr : (fun t : ℝ ↦ t ^ s / t ^ (1 : ℝ)) =ᶠ[𝓝[>] 0] fun t : ℝ ↦ (t ^ (1 - s))⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.rpow_one, Real.rpow_sub ht, Real.rpow_one, inv_div]
    refine Filter.Tendsto.congr' hcongr.symm ?_
    have hpow : Filter.Tendsto (fun t : ℝ ↦ t ^ (1 - s)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((isDimensionFunction_rpow (sub_pos.mpr hs1)).tendsto_zero)
        (Eventually.mono self_mem_nhdsWithin fun t ht ↦ Real.rpow_pos_of_pos ht _)
    exact tendsto_inv_nhdsGT_zero.comp hpow
  have hK_loc : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ r' > 0,
      IsCompact (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r') := fun y _ ↦
    ⟨1, one_pos, isCompact_Icc.inter_right Metric.isClosed_closedBall⟩
  have htr : (fun i ↦ transformedBall (fun t : ℝ ↦ t ^ (1 : ℝ)) (fun t : ℝ ↦ t ^ s) (x i) (r i)) =
      fun i ↦ Metric.ball (x i) (r i ^ s) := by
    funext i
    simpa [one_div, Real.rpow_one] using
      transformedBall_rpow one_pos (fun t : ℝ ↦ t ^ s) (x i) (hf.pos (hr i))
  have hEq := gaugeHausdorffMeasure_inter_limsup_eq_of_antitoneOn_div hreg hg hf hanti hK_loc
    hx hr hr_tend (by simpa only [htr] using hfull) hz hρ
  exact hEq.trans (hreg.gaugeHausdorffMeasure_inter_ball_eq_top hg.isDimensionFunction hdiv hz hρ)

end Witnesses

end MeasureTheory
