module

public import PaperLib.Analysis.Polynomial.RudinShapiro.ContinuousEquidistribution

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Montgomery's Unit-Disk Equidistribution and Borel-Measurable Sharpness

This module establishes Montgomery's Conjecture (proved by B. Rodgers) for the normalized
Rudin–Shapiro circle functions $u_k(t) = P_k(e^{it}) / \sqrt{2^{k+1}}$ and
$v_k(t) = Q_k(e^{it}) / \sqrt{2^{k+1}}$ together with the sharpness of the Jordan-measurability
hypothesis against general Borel subsets of the open unit disk
$D = \{z \in \mathbb{C} : |z| < 1\}$:

1. **Montgomery's Equidistribution Theorem**: for every Jordan-measurable subset $E \subseteq D$
   ($m_2(\partial E) = 0$), approximates $\mathbf{1}_{\overline{E}}$ from above and
   $\mathbf{1}_{E^\circ}$ from below on $\overline{D}$ via infimal-distance functions, applies
   closed-unit-disk continuous equidistribution and the dominated convergence theorem to obtain
   $m(\{t \in [0, 2\pi) : u_k(t) \in E\}) \to 2 m_2(E)$ (and identically for $v_k$, in both
   `toReal` and `ENNReal` measure forms and on `AddCircle (2 * Real.pi)`).
2. **Sharpness against general Borel sets**: constructs a Borel subset $E \subseteq D$ of planar
   Lebesgue measure $m_2(E) = 0$ such that both $\{t \in [0, 2\pi) : u_k(t) \in E\}$ and
   $\{t \in [0, 2\pi) : v_k(t) \in E\}$ have full measure $2\pi$ for every $k \in \mathbb{N}$, so
   neither sequence of measures converges to $2 m_2(E) = 0$.

## Main declarations

- `Polynomial.tendsto_volume_rudinShapiroNormP_mem`,
  `Polynomial.tendsto_volume_rudinShapiroNormQ_mem`,
  `Polynomial.tendsto_volume_rudinShapiroNormP_mem_ennreal`,
  `Polynomial.tendsto_volume_rudinShapiroNormQ_mem_ennreal`.
- `Polynomial.tendsto_volume_addCircle_rudinShapiroP_mem`,
  `Polynomial.tendsto_volume_addCircle_rudinShapiroQ_mem`,
  `Polynomial.tendsto_volume_addCircle_rudinShapiroP_mem_ennreal`,
  `Polynomial.tendsto_volume_addCircle_rudinShapiroQ_mem_ennreal`.
- `Polynomial.exists_measurableSet_subset_ball_not_tendsto_montgomery`.

## References

* Tamás Erdélyi, *Improved results on the oscillation of the modulus of the Rudin-Shapiro
  polynomials on the unit circle*, arXiv:1802.02906 (2018) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open scoped Polynomial Real ENNReal

namespace Polynomial

/-! ### Jordan-Measurable Distance Approximations and Montgomery's Theorem on $[0, 2\pi)$ -/

section MontgomeryInterval

private lemma volume_closedBall_zero_one_lt_top :
    MeasureTheory.volume (Metric.closedBall (0 : ℂ) 1) < ⊤ := by
  simp [Complex.volume_closedBall]

private lemma toReal_volume_Ico_eq_integral_indicator {S : Set ℝ} (hS : MeasurableSet S) :
    (MeasureTheory.volume (Set.Ico (0 : ℝ) (2 * Real.pi) ∩ S)).toReal =
      ∫ t in (0 : ℝ)..(2 * Real.pi), S.indicator (fun _ ↦ (1 : ℝ)) t := by
  have hae : Set.Ico (0 : ℝ) (2 * Real.pi) ∩ S =ᵐ[MeasureTheory.volume]
      Set.Ioc (0 : ℝ) (2 * Real.pi) ∩ S :=
    MeasureTheory.Ico_ae_eq_Ioc.inter (Filter.EventuallyEqSet.refl _ _)
  rw [MeasureTheory.measure_congr hae, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    MeasureTheory.setIntegral_indicator hS, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    MeasureTheory.measureReal_def]

private lemma intervalIntegrable_indicator_Ioc {S : Set ℝ} (hS : MeasurableSet S) :
    IntervalIntegrable (S.indicator (fun _ ↦ (1 : ℝ))) MeasureTheory.volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  exact (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hS

private lemma tendsto_ennreal_ofReal_volume_Ico {S : ℕ → Set ℝ} {L : ℝ}
    (hsub : ∀ k, S k ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (ht : Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume (S k)).toReal)
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume (S k))
      Filter.atTop (nhds (ENNReal.ofReal L)) :=
  (ENNReal.tendsto_ofReal ht).congr fun k ↦ ENNReal.ofReal_toReal
    ((MeasureTheory.measure_mono (hsub k)).trans_lt
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne

private lemma volume_interior_eq_and_volume_closure_eq {E : Set ℂ}
    (hEsub : E ⊆ Metric.closedBall (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    MeasureTheory.volume (interior E) = MeasureTheory.volume E ∧
      MeasureTheory.volume (closure E) = MeasureTheory.volume E ∧
      MeasureTheory.volume E < ⊤ := by
  have hlt : MeasureTheory.volume E < ⊤ :=
    (MeasureTheory.measure_mono hEsub).trans_lt volume_closedBall_zero_one_lt_top
  have hint_null : MeasureTheory.volume (E \ interior E) = 0 := by
    refine MeasureTheory.measure_mono_null (fun _ hz ↦ ?_) hEbd
    exact ⟨subset_closure hz.1, hz.2⟩
  have hclo_null : MeasureTheory.volume (closure E \ E) = 0 := by
    refine MeasureTheory.measure_mono_null (fun _ hz ↦ ?_) hEbd
    exact ⟨hz.1, fun hi ↦ hz.2 (interior_subset hi)⟩
  have hsub1 : E ⊆ interior E ∪ (E \ interior E) := fun z hz ↦ by
    by_cases hi : z ∈ interior E <;> [exact Or.inl hi; exact Or.inr ⟨hz, hi⟩]
  have hsub2 : closure E ⊆ E ∪ (closure E \ E) := fun z hz ↦ by
    by_cases hE : z ∈ E <;> [exact Or.inl hE; exact Or.inr ⟨hz, hE⟩]
  have hint_eq : MeasureTheory.volume (interior E) = MeasureTheory.volume E :=
    le_antisymm (MeasureTheory.measure_mono interior_subset)
      ((MeasureTheory.measure_mono hsub1).trans
        ((MeasureTheory.measure_union_le _ _).trans_eq (by rw [hint_null, add_zero])))
  have hclo_eq : MeasureTheory.volume (closure E) = MeasureTheory.volume E :=
    le_antisymm ((MeasureTheory.measure_mono hsub2).trans
        ((MeasureTheory.measure_union_le _ _).trans_eq (by rw [hclo_null, add_zero])))
      (MeasureTheory.measure_mono subset_closure)
  exact ⟨hint_eq, hclo_eq, hlt⟩

private lemma tendsto_integral_distApprox_upper {K : Set ℂ} (hKne : K.Nonempty)
    (hKclo : IsClosed K) (hKsub : K ⊆ Metric.closedBall (0 : ℂ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ ∫ z in Metric.closedBall (0 : ℂ) 1,
        max 0 (1 - (n + 1 : ℝ) * Metric.infDist z K))
      Filter.atTop (nhds (MeasureTheory.volume K).toReal) := by
  have hlim : ∫ z in Metric.closedBall (0 : ℂ) 1, K.indicator (fun _ ↦ (1 : ℝ)) z =
      (MeasureTheory.volume K).toReal := by
    rw [MeasureTheory.setIntegral_indicator hKclo.measurableSet,
      Set.inter_eq_self_of_subset_right hKsub, MeasureTheory.setIntegral_const, smul_eq_mul,
      mul_one, MeasureTheory.measureReal_def]
  let _ : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr volume_closedBall_zero_one_lt_top.ne
  rw [← hlim]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (continuous_const.max (continuous_const.sub
      (continuous_const.mul (Metric.continuous_infDist_pt K)))).aestronglyMeasurable)
    (MeasureTheory.integrable_const 1)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (sub_le_self 1 (mul_nonneg (by positivity) Metric.infDist_nonneg)))
    (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ K
  · rw [Set.indicator_of_mem hz]
    exact tendsto_const_nhds.congr fun n ↦ by simp [Metric.infDist_zero_of_mem hz]
  · rw [Set.indicator_of_notMem hz]
    have hd : 0 < Metric.infDist z K := lt_of_le_of_ne Metric.infDist_nonneg
      (Ne.symm fun h0 ↦ hz ((hKclo.mem_iff_infDist_zero hKne).mpr h0))
    obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist z K)⁻¹
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have h1 : 1 ≤ (n + 1 : ℝ) * Metric.infDist z K :=
      ((inv_lt_iff_one_lt_mul₀ hd).mp (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn))).le
    simp [max_eq_left (sub_nonpos.mpr h1)]

private lemma tendsto_integral_distApprox_lower {U : Set ℂ} (hUopen : IsOpen U)
    (hUsub : U ⊆ Metric.closedBall (0 : ℂ) 1) :
    Filter.Tendsto (fun n : ℕ ↦ ∫ z in Metric.closedBall (0 : ℂ) 1,
        min 1 ((n + 1 : ℝ) * Metric.infDist z Uᶜ))
      Filter.atTop (nhds (MeasureTheory.volume U).toReal) := by
  have hUne : Uᶜ.Nonempty := ⟨2, fun h ↦ by
    have h2 : (2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := hUsub h; norm_num at h2⟩
  have hlim : ∫ z in Metric.closedBall (0 : ℂ) 1, U.indicator (fun _ ↦ (1 : ℝ)) z =
      (MeasureTheory.volume U).toReal := by
    rw [MeasureTheory.setIntegral_indicator hUopen.measurableSet,
      Set.inter_eq_self_of_subset_right hUsub, MeasureTheory.setIntegral_const, smul_eq_mul,
      mul_one, MeasureTheory.measureReal_def]
  let _ : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr volume_closedBall_zero_one_lt_top.ne
  rw [← hlim]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (continuous_const.min
      (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))).aestronglyMeasurable)
    (MeasureTheory.integrable_const 1)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity)
        Metric.infDist_nonneg))]; exact min_le_left _ _)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ U
  · rw [Set.indicator_of_mem hz]
    have hd : 0 < Metric.infDist z Uᶜ := lt_of_le_of_ne Metric.infDist_nonneg
      (Ne.symm fun h0 ↦ (not_not.mpr hz) ((hUopen.isClosed_compl.mem_iff_infDist_zero hUne).mpr h0))
    obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist z Uᶜ)⁻¹
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have h1 : 1 ≤ (n + 1 : ℝ) * Metric.infDist z Uᶜ :=
      ((inv_lt_iff_one_lt_mul₀ hd).mp (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn))).le
    simp [min_eq_left h1]
  · rw [Set.indicator_of_notMem hz]
    exact tendsto_const_nhds.congr fun n ↦ by simp [Metric.infDist_zero_of_mem (Set.mem_compl hz)]

private lemma tendsto_volume_mem_of_equidist {u : ℕ → ℝ → ℂ} (hu_cont : ∀ k, Continuous (u k))
    (hu_eq : ∀ {f : ℂ → ℝ}, ContinuousOn f (Metric.closedBall 0 1) →
      Filter.Tendsto (fun k : ℕ ↦ (2 * Real.pi)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi), f (u k t))
        Filter.atTop (nhds (Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, f z)))
    {E : Set ℂ} (hEsub : E ⊆ Metric.closedBall (0 : ℂ) 1)
    (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | u k t ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) := by
  by_cases hEempty : E = ∅
  · subst hEempty; simp
  obtain ⟨hint_eq, hclo_eq, _⟩ := volume_interior_eq_and_volume_closure_eq hEsub hEbd
  let ψ : ℕ → ℂ → ℝ := fun n z ↦ max 0 (1 - (n + 1 : ℝ) * Metric.infDist z (closure E))
  let φ : ℕ → ℂ → ℝ := fun n z ↦ min 1 ((n + 1 : ℝ) * Metric.infDist z (interior E)ᶜ)
  have hψ_cont : ∀ n, Continuous (ψ n) := fun n ↦ continuous_const.max
    (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt (closure E))))
  have hφ_cont : ∀ n, Continuous (φ n) := fun n ↦ continuous_const.min
    (continuous_const.mul (Metric.continuous_infDist_pt (interior E)ᶜ))
  have hψ_dct := tendsto_integral_distApprox_upper (Set.ne_empty_iff_nonempty.mp hEempty).closure
    isClosed_closure (closure_minimal hEsub Metric.isClosed_closedBall)
  have hφ_dct := tendsto_integral_distApprox_lower isOpen_interior (interior_subset.trans hEsub)
  rw [hclo_eq] at hψ_dct; rw [hint_eq] at hφ_dct
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hψ_dct.const_mul 2) (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hφ_dct.const_mul 2) (ε / 2) (by positivity)
  let n : ℕ := max N₁ N₂
  have hψ_n := hN₁ n (le_max_left N₁ N₂); rw [Real.dist_eq, abs_lt] at hψ_n
  have hφ_n := hN₂ n (le_max_right N₁ N₂); rw [Real.dist_eq, abs_lt] at hφ_n
  have hlhs_c : ∀ g : ℂ → ℝ, ∀ k : ℕ, 2 * Real.pi * ((2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi), g (u k t)) = ∫ t in (0 : ℝ)..(2 * Real.pi), g (u k t) :=
    fun g k ↦ by rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hlim_c : ∀ c : ℝ, 2 * Real.pi * (Real.pi⁻¹ * c) = 2 * c :=
    fun c ↦ by field_simp [Real.pi_pos.ne']
  have hψ_k := (hu_eq (hψ_cont n).continuousOn).const_mul (2 * Real.pi)
  have hφ_k := (hu_eq (hφ_cont n).continuousOn).const_mul (2 * Real.pi)
  simp_rw [hlhs_c (ψ n), hlim_c] at hψ_k; simp_rw [hlhs_c (φ n), hlim_c] at hφ_k
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hψ_k (ε / 2) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hφ_k (ε / 2) (by positivity)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have hψ_k' := hK₁ k ((le_max_left K₁ K₂).trans hk); rw [Real.dist_eq, abs_lt] at hψ_k'
  have hφ_k' := hK₂ k ((le_max_right K₁ K₂).trans hk); rw [Real.dist_eq, abs_lt] at hφ_k'
  have hIco_fin : ∀ S : Set ℝ,
      MeasureTheory.volume (Set.Ico (0 : ℝ) (2 * Real.pi) ∩ S) ≠ ⊤ := fun S ↦
    ((MeasureTheory.measure_mono (Set.inter_subset_left :
        Set.Ico (0 : ℝ) (2 * Real.pi) ∩ S ⊆ _)).trans_lt
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
  have hmeas_clo : MeasurableSet {t : ℝ | u k t ∈ closure E} :=
    (isClosed_closure.preimage (hu_cont k)).measurableSet
  have hmeas_int : MeasurableSet {t : ℝ | u k t ∈ interior E} :=
    (isOpen_interior.preimage (hu_cont k)).measurableSet
  have hle_up : (MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | u k t ∈ E}).toReal ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), ψ n (u k t) := by
    calc (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | u k t ∈ E}).toReal
        ≤ (MeasureTheory.volume
            (Set.Ico (0 : ℝ) (2 * Real.pi) ∩ {t : ℝ | u k t ∈ closure E})).toReal :=
          ENNReal.toReal_mono (hIco_fin {t : ℝ | u k t ∈ closure E})
            (MeasureTheory.measure_mono fun _ h ↦ ⟨h.1, subset_closure h.2⟩)
      _ = ∫ t in (0 : ℝ)..(2 * Real.pi),
            {t : ℝ | u k t ∈ closure E}.indicator (fun _ ↦ (1 : ℝ)) t :=
          toReal_volume_Ico_eq_integral_indicator hmeas_clo
      _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ψ n (u k t) := by
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (intervalIntegrable_indicator_Ioc hmeas_clo)
            (((hψ_cont n).comp (hu_cont k)).intervalIntegrable 0 (2 * Real.pi)) fun t _ ↦ ?_
          by_cases hz : u k t ∈ closure E
          · rw [Set.indicator_of_mem (by exact hz)]; simp [ψ, Metric.infDist_zero_of_mem hz]
          · rw [Set.indicator_of_notMem (by exact hz)]; exact le_max_left _ _
  have hle_lo : ∫ t in (0 : ℝ)..(2 * Real.pi), φ n (u k t) ≤
      (MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | u k t ∈ E}).toReal := by
    calc ∫ t in (0 : ℝ)..(2 * Real.pi), φ n (u k t)
        ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
            {t : ℝ | u k t ∈ interior E}.indicator (fun _ ↦ (1 : ℝ)) t := by
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
            (((hφ_cont n).comp (hu_cont k)).intervalIntegrable 0 (2 * Real.pi))
            (intervalIntegrable_indicator_Ioc hmeas_int) fun t _ ↦ ?_
          by_cases hz : u k t ∈ interior E
          · rw [Set.indicator_of_mem (by exact hz)]; exact min_le_left _ _
          · rw [Set.indicator_of_notMem (by exact hz)]
            simp [φ, Metric.infDist_zero_of_mem (Set.mem_compl hz)]
      _ = (MeasureTheory.volume
            (Set.Ico (0 : ℝ) (2 * Real.pi) ∩ {t : ℝ | u k t ∈ interior E})).toReal :=
          (toReal_volume_Ico_eq_integral_indicator hmeas_int).symm
      _ ≤ (MeasureTheory.volume
            (Set.Ico (0 : ℝ) (2 * Real.pi) ∩ {t : ℝ | u k t ∈ E})).toReal :=
          ENNReal.toReal_mono (hIco_fin {t : ℝ | u k t ∈ E})
            (MeasureTheory.measure_mono fun _ h ↦ ⟨h.1, interior_subset (s := E) h.2⟩)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Montgomery's Equidistribution Theorem** for $u_k$: for every Jordan-measurable subset
`E ⊆ Metric.ball (0 : ℂ) 1` (`volume (frontier E) = 0`),
`m({t ∈ [0, 2π) : u_k(t) ∈ E}) → 2 m_2(E)` as `k → ∞`. -/
theorem tendsto_volume_rudinShapiroNormP_mem {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | rudinShapiroNormP k t ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) :=
  tendsto_volume_mem_of_equidist continuous_rudinShapiroNormP
    (fun hf ↦ tendsto_circleAverage_real_comp_rudinShapiroNormP hf)
    (hEsub.trans Metric.ball_subset_closedBall) hEbd

/-- **Montgomery's Equidistribution Theorem** for $v_k$: for every Jordan-measurable subset
`E ⊆ Metric.ball (0 : ℂ) 1` (`volume (frontier E) = 0`),
`m({t ∈ [0, 2π) : v_k(t) ∈ E}) → 2 m_2(E)` as `k → ∞`. -/
theorem tendsto_volume_rudinShapiroNormQ_mem {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | rudinShapiroNormQ k t ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) :=
  tendsto_volume_mem_of_equidist continuous_rudinShapiroNormQ
    (fun hf ↦ tendsto_circleAverage_real_comp_rudinShapiroNormQ hf)
    (hEsub.trans Metric.ball_subset_closedBall) hEbd

/-- `ENNReal` measure form of **Montgomery's Equidistribution Theorem** for $u_k$. -/
theorem tendsto_volume_rudinShapiroNormP_mem_ennreal {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | rudinShapiroNormP k t ∈ E})
      Filter.atTop (nhds (ENNReal.ofReal (2 * (MeasureTheory.volume E).toReal))) :=
  tendsto_ennreal_ofReal_volume_Ico (fun _ _ h ↦ h.1)
    (tendsto_volume_rudinShapiroNormP_mem hEsub hEbd)

/-- `ENNReal` measure form of **Montgomery's Equidistribution Theorem** for $v_k$. -/
theorem tendsto_volume_rudinShapiroNormQ_mem_ennreal {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | rudinShapiroNormQ k t ∈ E})
      Filter.atTop (nhds (ENNReal.ofReal (2 * (MeasureTheory.volume E).toReal))) :=
  tendsto_ennreal_ofReal_volume_Ico (fun _ _ h ↦ h.1)
    (tendsto_volume_rudinShapiroNormQ_mem hEsub hEbd)

end MontgomeryInterval

/-! ### Montgomery's Theorem on `AddCircle (2 * π)` and Borel-Measurable Sharpness -/

section AddCircleAndSharpness

local instance instFactTwoPiPosMontgomery : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma volume_addCircle_eq_Ico {A : Set (AddCircle (2 * Real.pi))} (hA : MeasurableSet A) :
    MeasureTheory.volume A =
      MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (t : AddCircle (2 * Real.pi)) ∈ A} := by
  have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) 0
  rw [← hmp.measure_preimage hA.nullMeasurableSet,
    MeasureTheory.Measure.restrict_apply (AddCircle.measurable_mk' hA), zero_add, Set.inter_comm]
  exact MeasureTheory.measure_congr
    (Filter.EventuallyEqSet.inter MeasureTheory.Ico_ae_eq_Ioc.symm
      (Filter.EventuallyEqSet.refl _ _))

private lemma tendsto_volume_addCircle_mem_of_equidist (p : ℕ → ℂ[X]) (u : ℕ → ℝ → ℂ)
    (hu_cont : ∀ k, Continuous (u k))
    (hu_eq : ∀ {f : ℂ → ℝ}, ContinuousOn f (Metric.closedBall 0 1) →
      Filter.Tendsto
        (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f (u k t))
        Filter.atTop (nhds (Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, f z)))
    (hp_coe : ∀ k (t : ℝ),
      (p k).toAddCircle (t : AddCircle (2 * Real.pi)) / (√((2 : ℝ) ^ (k + 1)) : ℂ) = u k t)
    {E : Set ℂ} (hEsub : E ⊆ Metric.closedBall (0 : ℂ) 1)
    (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (p k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) := by
  obtain ⟨hint_eq, hclo_eq, _⟩ := volume_interior_eq_and_volume_closure_eq hEsub hEbd
  have hfr_int : frontier (interior E) ⊆ frontier E := fun _ hz ↦
    ⟨closure_mono interior_subset hz.1, fun h ↦ hz.2 ((interior_interior (s := E)).symm ▸ h)⟩
  have hfr_clo : frontier (closure E) ⊆ frontier E := fun _ hz ↦
    ⟨closure_closure (s := E) ▸ hz.1, fun h ↦ hz.2 (interior_mono subset_closure h)⟩
  have h_int := tendsto_volume_mem_of_equidist hu_cont hu_eq (interior_subset.trans hEsub)
    (MeasureTheory.measure_mono_null hfr_int hEbd)
  have h_clo := tendsto_volume_mem_of_equidist hu_cont hu_eq
    (closure_minimal hEsub Metric.isClosed_closedBall)
    (MeasureTheory.measure_mono_null hfr_clo hEbd)
  rw [hint_eq] at h_int; rw [hclo_eq] at h_clo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_int h_clo (fun k ↦ ?_) (fun k ↦ ?_)
  · have hmeas : MeasurableSet {x : AddCircle (2 * Real.pi) |
        (p k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ interior E} :=
      (isOpen_interior.preimage (by fun_prop)).measurableSet
    have hcongr : {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | u k t ∈ interior E} =
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (t : AddCircle (2 * Real.pi)) ∈
          {x : AddCircle (2 * Real.pi) |
            (p k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ interior E}} := by
      ext t; simp [hp_coe]
    rw [hcongr, ← volume_addCircle_eq_Ico hmeas]
    exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono
      (fun _ (hx : _ ∈ interior E) ↦ interior_subset (s := E) hx))
  · have hmeas : MeasurableSet {x : AddCircle (2 * Real.pi) |
        (p k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ closure E} :=
      (isClosed_closure.preimage (by fun_prop)).measurableSet
    have hcongr : {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | u k t ∈ closure E} =
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (t : AddCircle (2 * Real.pi)) ∈
          {x : AddCircle (2 * Real.pi) |
            (p k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ closure E}} := by
      ext t; simp [hp_coe]
    rw [hcongr, ← volume_addCircle_eq_Ico hmeas]
    exact ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono
      (fun _ (hx : _ ∈ E) ↦ subset_closure hx))

/-- **Montgomery's Equidistribution Theorem** on `AddCircle (2 * π)` for $P_k$ (`toReal` form). -/
theorem tendsto_volume_addCircle_rudinShapiroP_mem {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) :=
  tendsto_volume_addCircle_mem_of_equidist rudinShapiroP rudinShapiroNormP
    continuous_rudinShapiroNormP (fun hf ↦ tendsto_circleAverage_real_comp_rudinShapiroNormP hf)
    (fun k t ↦ by rw [toAddCircle_coe_eq_eval_exp, ← rudinShapiroNormP_def])
    (hEsub.trans Metric.ball_subset_closedBall) hEbd

/-- **Montgomery's Equidistribution Theorem** on `AddCircle (2 * π)` for $Q_k$ (`toReal` form). -/
theorem tendsto_volume_addCircle_rudinShapiroQ_mem {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (rudinShapiroQ k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) :=
  tendsto_volume_addCircle_mem_of_equidist rudinShapiroQ rudinShapiroNormQ
    continuous_rudinShapiroNormQ (fun hf ↦ tendsto_circleAverage_real_comp_rudinShapiroNormQ hf)
    (fun k t ↦ by rw [toAddCircle_coe_eq_eval_exp, ← rudinShapiroNormQ_def])
    (hEsub.trans Metric.ball_subset_closedBall) hEbd

private lemma tendsto_volume_addCircle_mem_ennreal_of (p : ℕ → ℂ[X]) {E : Set ℂ}
    (ht : Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (p k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E}).toReal)
      Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal))) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (p k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E})
      Filter.atTop (nhds (ENNReal.ofReal (2 * (MeasureTheory.volume E).toReal))) :=
  (ENNReal.tendsto_ofReal ht).congr fun _ ↦ ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)

/-- `ENNReal` measure form of **Montgomery's Equidistribution Theorem** on `AddCircle (2 * π)` for
$P_k$. -/
theorem tendsto_volume_addCircle_rudinShapiroP_mem_ennreal {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E})
      Filter.atTop (nhds (ENNReal.ofReal (2 * (MeasureTheory.volume E).toReal))) :=
  tendsto_volume_addCircle_mem_ennreal_of rudinShapiroP
    (tendsto_volume_addCircle_rudinShapiroP_mem hEsub hEbd)

/-- `ENNReal` measure form of **Montgomery's Equidistribution Theorem** on `AddCircle (2 * π)` for
$Q_k$. -/
theorem tendsto_volume_addCircle_rudinShapiroQ_mem_ennreal {E : Set ℂ}
    (hEsub : E ⊆ Metric.ball (0 : ℂ) 1) (hEbd : MeasureTheory.volume (frontier E) = 0) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        (rudinShapiroQ k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ) ∈ E})
      Filter.atTop (nhds (ENNReal.ofReal (2 * (MeasureTheory.volume E).toReal))) :=
  tendsto_volume_addCircle_mem_ennreal_of rudinShapiroQ
    (tendsto_volume_addCircle_rudinShapiroQ_mem hEsub hEbd)

private lemma differentiable_eval_exp_div (p : ℂ[X]) (s : ℂ) :
    Differentiable ℝ (fun t : ℝ ↦ p.eval (Complex.exp (Complex.I * (t : ℂ))) / s) := by
  have heq : (fun t : ℝ ↦ p.eval (Complex.exp (Complex.I * (t : ℂ))) / s) = fun t : ℝ ↦
      (∑ i ∈ p.support, p.coeff i * Complex.exp (Complex.I * (t : ℂ)) ^ i) / s := by
    ext t; rw [eval_eq_sum, sum_def]
  rw [heq]
  have hexp : Differentiable ℝ (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) :=
    Complex.differentiable_exp.comp
      ((differentiable_const Complex.I).mul Complex.ofRealCLM.differentiable)
  exact (Differentiable.fun_sum fun i _ ↦
    (differentiable_const (p.coeff i)).mul (hexp.pow i)).div_const s

private lemma volume_image_Icc_eq_zero_of_differentiable {f : ℝ → ℂ} (hf : Differentiable ℝ f) :
    MeasureTheory.volume (f '' Set.Icc (0 : ℝ) (2 * Real.pi)) = 0 := by
  let g : ℂ → ℂ := fun z ↦ f z.re
  let S : Set ℂ :=
    Complex.measurableEquivRealProd ⁻¹' (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ ({0} : Set ℝ))
  have hS_vol : MeasureTheory.volume S = 0 := by
    dsimp only [S]
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Icc.prod (measurableSet_singleton 0)).nullMeasurableSet,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_singleton, mul_zero]
  have himg : f '' Set.Icc (0 : ℝ) (2 * Real.pi) = g '' S := by
    ext w; simp only [Set.mem_image, S, Set.mem_preimage, Set.mem_prod,
      Complex.measurableEquivRealProd_apply, Set.mem_singleton_iff]
    exact ⟨fun ⟨t, ht, hft⟩ ↦ ⟨(t : ℂ), ⟨ht, by simp⟩, by simpa [g] using hft⟩,
      fun ⟨z, ⟨hz1, _⟩, hgz⟩ ↦ ⟨z.re, hz1, hgz⟩⟩
  rw [himg]
  exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    MeasureTheory.volume (hf.comp Complex.reCLM.differentiable).differentiableOn hS_vol

private lemma finite_zeros_rudinShapiroP_eval_exp_zero (k : ℕ) :
    {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      ‖(rudinShapiroP k).eval (Complex.exp (Complex.I * t))‖ ^ 2 = 0}.Finite := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [rudinShapiroP_zero, Set.finite_empty]
  · exact finite_zeros_norm_eval_rudinShapiroP_exp_sq (Nat.one_le_iff_ne_zero.mpr hk) 0

private lemma finite_zeros_rudinShapiroQ_eval_exp_zero (k : ℕ) :
    {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      ‖(rudinShapiroQ k).eval (Complex.exp (Complex.I * t))‖ ^ 2 = 0}.Finite := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [rudinShapiroQ_zero, Set.finite_empty]
  · exact finite_zeros_norm_eval_rudinShapiroQ_exp_sq (Nat.one_le_iff_ne_zero.mpr hk) 0

private lemma volume_Ico_mem_ball_of_sq_add_sq {u v : ℝ → ℂ} {q : ℂ[X]} {s : ℝ}
    (hs : 0 < s) (hsq : ∀ t, ‖u t‖ ^ 2 + ‖v t‖ ^ 2 = 1)
    (hv_eq : ∀ t, v t = q.eval (Complex.exp (Complex.I * t)) / (√s : ℂ))
    (hfin : {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      ‖q.eval (Complex.exp (Complex.I * t))‖ ^ 2 = 0}.Finite)
    {E : Set ℂ} (hEsub : E ⊆ Metric.ball (0 : ℂ) 1)
    (hu_mem : ∀ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi), u t ∈ Metric.ball (0 : ℂ) 1 → u t ∈ E) :
    MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | u t ∈ E} =
      ENNReal.ofReal (2 * Real.pi) := by
  let F : Set ℝ := {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
    ‖q.eval (Complex.exp (Complex.I * t))‖ ^ 2 = 0}
  have hset : {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | u t ∈ E} =
      Set.Ico (0 : ℝ) (2 * Real.pi) \ F := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, F]
    refine ⟨fun ⟨htIco, htE⟩ ↦ ⟨htIco, fun ⟨_, hq0⟩ ↦ ?_⟩, fun ⟨htIco, hnotF⟩ ↦ ?_⟩
    · have hlt : ‖u t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hEsub htE
      have hv0 : ‖v t‖ ^ 2 = 0 := by rw [hv_eq t, norm_div, div_pow, hq0, zero_div]
      have hu1 : ‖u t‖ ^ 2 = 1 := by linarith [hsq t]
      nlinarith [norm_nonneg (u t)]
    · have hqne : ‖q.eval (Complex.exp (Complex.I * t))‖ ^ 2 ≠ 0 := fun h0 ↦ hnotF ⟨htIco, h0⟩
      have hv_pos : 0 < ‖v t‖ ^ 2 := by
        rw [hv_eq t, norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt hs.le]
        exact div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hqne)) hs
      have hlt : ‖u t‖ < 1 := by
        have hlt_sq : ‖u t‖ ^ 2 < 1 := by linarith [hsq t]
        nlinarith [norm_nonneg (u t)]
      exact ⟨htIco, hu_mem t htIco (by simpa [Metric.mem_ball, dist_zero_right] using hlt)⟩
  rw [hset, MeasureTheory.measure_sdiff_null (hfin.measure_zero MeasureTheory.volume),
    Real.volume_Ico, sub_zero]

/-- **Sharpness of Jordan measurability in Montgomery's Equidistribution Theorem**: there exists a
Borel-measurable subset `E ⊆ Metric.ball (0 : ℂ) 1` with `volume E = 0` such that both
`{t ∈ [0, 2π) : u_k(t) ∈ E}` and `{t ∈ [0, 2π) : v_k(t) ∈ E}` have full measure `2π` for
every `k : ℕ`, so neither limit equals `2 m_2(E) = 0`. -/
theorem exists_measurableSet_subset_ball_not_tendsto_montgomery :
    ∃ E : Set ℂ, MeasurableSet E ∧ E ⊆ Metric.ball (0 : ℂ) 1 ∧ MeasureTheory.volume E = 0 ∧
      (∀ k : ℕ, MeasureTheory.volume
          {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | rudinShapiroNormP k t ∈ E} =
        ENNReal.ofReal (2 * Real.pi)) ∧
      (∀ k : ℕ, MeasureTheory.volume
          {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | rudinShapiroNormQ k t ∈ E} =
        ENNReal.ofReal (2 * Real.pi)) ∧
      ¬ Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume
          {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | rudinShapiroNormP k t ∈ E}).toReal)
        Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) ∧
      ¬ Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume
          {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | rudinShapiroNormQ k t ∈ E}).toReal)
        Filter.atTop (nhds (2 * (MeasureTheory.volume E).toReal)) := by
  let KP : ℕ → Set ℂ := fun k ↦ rudinShapiroNormP k '' Set.Icc (0 : ℝ) (2 * Real.pi)
  let KQ : ℕ → Set ℂ := fun k ↦ rudinShapiroNormQ k '' Set.Icc (0 : ℝ) (2 * Real.pi)
  let E : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ ((⋃ k : ℕ, KP k) ∪ (⋃ k : ℕ, KQ k))
  have hE_meas : MeasurableSet E := measurableSet_ball.inter
    ((MeasurableSet.iUnion fun k ↦
        (isCompact_Icc.image (continuous_rudinShapiroNormP k)).isClosed.measurableSet).union
      (MeasurableSet.iUnion fun k ↦
        (isCompact_Icc.image (continuous_rudinShapiroNormQ k)).isClosed.measurableSet))
  have hE_vol : MeasureTheory.volume E = 0 := MeasureTheory.measure_mono_null Set.inter_subset_right
    (MeasureTheory.measure_union_null
      (MeasureTheory.measure_iUnion_null fun k ↦ volume_image_Icc_eq_zero_of_differentiable <| by
        have hP_eq : rudinShapiroNormP k = fun t : ℝ ↦
            (rudinShapiroP k).eval (Complex.exp (Complex.I * t)) /
              (√((2 : ℝ) ^ (k + 1)) : ℂ) := by
          ext t; exact rudinShapiroNormP_def k t
        rw [hP_eq]; exact differentiable_eval_exp_div (rudinShapiroP k) _)
      (MeasureTheory.measure_iUnion_null fun k ↦ volume_image_Icc_eq_zero_of_differentiable <| by
        have hQ_eq : rudinShapiroNormQ k = fun t : ℝ ↦
            (rudinShapiroQ k).eval (Complex.exp (Complex.I * t)) /
              (√((2 : ℝ) ^ (k + 1)) : ℂ) := by
          ext t; exact rudinShapiroNormQ_def k t
        rw [hQ_eq]; exact differentiable_eval_exp_div (rudinShapiroQ k) _))
  have hP_full : ∀ k : ℕ, MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      rudinShapiroNormP k t ∈ E} = ENNReal.ofReal (2 * Real.pi) := fun k ↦
    volume_Ico_mem_ball_of_sq_add_sq (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))
      (norm_rudinShapiroNormP_sq_add_Q_sq k) (rudinShapiroNormQ_def k)
      (finite_zeros_rudinShapiroQ_eval_exp_zero k)
      Set.inter_subset_left fun t ht hball ↦ ⟨hball, Or.inl (Set.mem_iUnion.mpr
        ⟨k, t, Set.Ico_subset_Icc_self ht, rfl⟩)⟩
  have hQ_full : ∀ k : ℕ, MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      rudinShapiroNormQ k t ∈ E} = ENNReal.ofReal (2 * Real.pi) := fun k ↦
    volume_Ico_mem_ball_of_sq_add_sq (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))
      (fun t ↦ by rw [add_comm]; exact norm_rudinShapiroNormP_sq_add_Q_sq k t)
      (rudinShapiroNormP_def k)
      (finite_zeros_rudinShapiroP_eval_exp_zero k)
      Set.inter_subset_left fun t ht hball ↦ ⟨hball, Or.inr (Set.mem_iUnion.mpr
        ⟨k, t, Set.Ico_subset_Icc_self ht, rfl⟩)⟩
  refine ⟨E, hE_meas, Set.inter_subset_left, hE_vol, hP_full, hQ_full, ?_, ?_⟩
  · simp_rw [hP_full, hE_vol, ENNReal.toReal_zero, mul_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, tendsto_const_nhds_iff]; exact Real.two_pi_pos.ne'
  · simp_rw [hQ_full, hE_vol, ENNReal.toReal_zero, mul_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, tendsto_const_nhds_iff]; exact Real.two_pi_pos.ne'

end AddCircleAndSharpness

end Polynomial
