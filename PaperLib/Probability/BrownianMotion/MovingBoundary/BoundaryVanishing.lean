module

public import PaperLib.Probability.BrownianMotion.MovingBoundary.HeatPDE

import TauCeti.Probability.BrownianMotion.Girsanov

/-!
# Initial Convergence, Far-Field Decay, and Lipschitz Boundary Vanishing

This module establishes the small-time, far-field, and lateral-boundary asymptotics for
`ProbabilityTheory.movingBoundaryKilledDensity` relative to a continuous moving boundary
`F : ℝ → ℝ` with `x₀ < F 0`:

1. **Initial convergence and far-field decay**:
   as `t ↓ 0`, `movingBoundaryKilledDensity x₀ F W P t x - brownianHeatKernel t (x - x₀)`
   vanishes as `O(t)` uniformly over `x : ℝ`; as `R → ∞`, `movingBoundaryKilledDensity`
   vanishes at `F t - R` uniformly over `t ∈ Ioc 0 T`.
2. **Lipschitz boundary vanishing and joint continuity up to `x = F t`**:
   conditioning on `ℱ (t / 2)` and combining Girsanov's drift change of measure with the
   reflection identity yields `movingBoundaryKilledDensity x₀ F W P t x ≤ C * (F t - x)` on
   `Ico (F t - 1) (F t)` whenever `F` is Lipschitz on `Icc 0 T`, and joint continuity of the zero
   extension `if x < F t then movingBoundaryKilledDensity x₀ F W P t x else 0` up to `x = F t`.

## Main declarations

* `ProbabilityTheory.tendsto_movingBoundaryKilledDensity_sub_brownianHeatKernel_zero`,
  `ProbabilityTheory.tendsto_movingBoundaryKilledDensity_far_left`.
* `ProbabilityTheory.movingBoundaryKilledDensity_le_of_lipschitzOn`,
  `ProbabilityTheory.continuousOn_movingBoundaryKilledDensity_ext`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Initial Convergence and Far-Field Decay -/

section InitialAndFarField

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma pow_mul_exp_neg_le_fact (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k * Real.exp (-u) ≤ (Nat.factorial k : ℝ) := by
  have hsum : u ^ k / (Nat.factorial k : ℝ) ≤ Real.exp u := by
    have hsingle : u ^ k / (Nat.factorial k : ℝ) ≤ ∑ i ∈ Finset.range (k + 1),
        u ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hsingle.trans (Real.sum_le_exp_of_nonneg hu (k + 1))
  rw [Real.exp_neg, ← div_eq_mul_inv]
  have hpos : (0 : ℝ) < Real.exp u := Real.exp_pos u
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hfac] at hsum
  nlinarith

private lemma brownianHeatKernel_le_mul_of_ge {r z δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hz : δ ≤ |z|) :
    brownianHeatKernel r z ≤ (6 / (Real.sqrt Real.pi * δ ^ 3)) * r := by
  let u : ℝ := z ^ 2 / (2 * r)
  have hz_pos : 0 < |z| := hδ.trans_le hz
  have hz_ne : z ≠ 0 := abs_pos.mp hz_pos
  have hu : 0 < u := div_pos (sq_pos_iff.mpr hz_ne) (by positivity)
  have hsq_u : Real.sqrt u ≤ 1 + u := by
    have : (Real.sqrt u) ^ 2 ≤ (1 + u) ^ 2 := by rw [Real.sq_sqrt hu.le]; nlinarith
    exact le_of_sq_le_sq this (by positivity)
  have he1 : u * Real.exp (-u) ≤ 1 := by simpa using pow_mul_exp_neg_le_fact 1 hu.le
  have he2 : u ^ 2 * Real.exp (-u) ≤ 2 := by simpa using pow_mul_exp_neg_le_fact 2 hu.le
  have h1 : Real.sqrt u = |z| / Real.sqrt (2 * r) := by
    rw [show u = z ^ 2 / (2 * r) from rfl, Real.sqrt_div (sq_nonneg z), Real.sqrt_sq_eq_abs]
  have h2 : Real.sqrt (2 * Real.pi * r) = Real.sqrt Real.pi * Real.sqrt (2 * r) := by
    rw [show 2 * Real.pi * r = Real.pi * (2 * r) by ring, Real.sqrt_mul Real.pi_pos.le]
  have hG_eq : brownianHeatKernel r z =
      (2 / (Real.sqrt Real.pi * |z| ^ 3)) * (u * Real.sqrt u * Real.exp (-u)) * r := by
    rw [brownianHeatKernel_eq_of_pos hr z, h1, h2]
    have hsr : Real.sqrt (2 * r) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h_abs3 : |z| ^ 3 = z ^ 2 * |z| := by rw [← sq_abs z]; ring
    dsimp only [u]
    rw [h_abs3, show -z ^ 2 / (2 * r) = -(z ^ 2 / (2 * r)) by ring]
    field_simp [hr.ne', hz_pos.ne', hsr, hsp]
  have hpoly : u * Real.sqrt u * Real.exp (-u) ≤ 3 := by
    calc u * Real.sqrt u * Real.exp (-u)
        = (u * Real.exp (-u)) * Real.sqrt u := by ring
      _ ≤ (u * Real.exp (-u)) * (1 + u) := mul_le_mul_of_nonneg_left hsq_u (by positivity)
      _ = u * Real.exp (-u) + u ^ 2 * Real.exp (-u) := by ring
      _ ≤ 1 + 2 := add_le_add he1 he2
      _ = 3 := by norm_num
  have hinv : 2 / (Real.sqrt Real.pi * |z| ^ 3) ≤ 2 / (Real.sqrt Real.pi * δ ^ 3) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hz 3) (Real.sqrt_nonneg _)
  rw [hG_eq]
  have hprod : 2 / (Real.sqrt Real.pi * |z| ^ 3) * (u * Real.sqrt u * Real.exp (-u)) ≤
      6 / (Real.sqrt Real.pi * δ ^ 3) := by
    calc 2 / (Real.sqrt Real.pi * |z| ^ 3) * (u * Real.sqrt u * Real.exp (-u))
        ≤ 2 / (Real.sqrt Real.pi * δ ^ 3) * 3 :=
          mul_le_mul hinv hpoly (by positivity) (by positivity)
      _ = 6 / (Real.sqrt Real.pi * δ ^ 3) := by ring
  exact mul_le_mul_of_nonneg_right hprod hr.le

/-- **Uniform initial convergence as `t ↓ 0`**: for `x₀ < F 0`, there exist `t₁ > 0` and `C ≥ 0`
such that `|movingBoundaryKilledDensity x₀ F W P t x - brownianHeatKernel t (x - x₀)| ≤ C * t`
for all `t ∈ Ioc 0 t₁` and every `x : ℝ`. -/
theorem tendsto_movingBoundaryKilledDensity_sub_brownianHeatKernel_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0) :
    ∃ t₁ > 0, ∃ C ≥ 0, ∀ t ∈ Set.Ioc (0 : ℝ) t₁, ∀ x : ℝ,
      |movingBoundaryKilledDensity x₀ F W P t x - brownianHeatKernel t (x - x₀)| ≤ C * t := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let δ : ℝ := (F 0 - x₀) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨t₁, ht₁, ht₁_cont⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := 0)) δ hδ
  let C : ℝ := 6 / (Real.sqrt Real.pi * δ ^ 3)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨t₁, ht₁, C, hC_nn, fun t ht x ↦ ?_⟩
  let tnn : ℝ≥0 := ⟨t, ht.1.le⟩
  have htnn_pos : 0 < tnn := NNReal.coe_pos.mp ht.1
  have hnn : 0 ≤ movingBoundaryKilledDensity x₀ F W P t x :=
    movingBoundaryKilledDensity_nonneg hW hcont h0 hF hx₀ htnn_pos x
  have hle : movingBoundaryKilledDensity x₀ F W P t x ≤ brownianHeatKernel t (x - x₀) :=
    movingBoundaryKilledDensity_le_brownianHeatKernel x₀ F W P t x
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  by_cases hx : x₀ + 2 * δ ≤ x
  · have hsep : δ ≤ |x - x₀| := (by linarith : δ ≤ x - x₀).trans (le_abs_self _)
    have hG_le : brownianHeatKernel t (x - x₀) ≤ C * t :=
      brownianHeatKernel_le_mul_of_ge ht.1 hδ hsep
    linarith
  · have hx_lt : x < x₀ + 2 * δ := not_le.mp hx
    let σ := movingBoundaryPassageLaw x₀ F W P
    have hdiff_eq : brownianHeatKernel t (x - x₀) - movingBoundaryKilledDensity x₀ F W P t x =
        ∫ s in Set.Ioo (0 : ℝ) t, brownianHeatKernel (t - s) (x - F s) ∂σ := by
      rw [movingBoundaryKilledDensity_def]; ring
    rw [hdiff_eq]
    have hbd_on : ∀ s ∈ Set.Ioo (0 : ℝ) t, brownianHeatKernel (t - s) (x - F s) ≤ C * t := by
      intro s hs
      have hs_dist : dist s 0 < t₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact hs.2.trans_le ht.2
      have hFs : |F s - F 0| < δ := by simpa [Real.dist_eq] using ht₁_cont hs_dist
      have hF_low : F 0 - δ < F s := by linarith [(abs_lt.mp hFs).1]
      have hsep : δ ≤ |x - F s| := by
        have h1 : x - F s ≤ -δ := by dsimp [δ] at hF_low hx_lt ⊢; linarith
        exact (by linarith : δ ≤ -(x - F s)).trans (neg_le_abs _)
      exact (brownianHeatKernel_le_mul_of_ge (sub_pos.mpr hs.2) hδ hsep).trans
        (mul_le_mul_of_nonneg_left (by linarith [hs.1] : t - s ≤ t) hC_nn)
    have hint : IntegrableOn (fun s ↦ brownianHeatKernel (t - s) (x - F s))
        (Set.Ioo (0 : ℝ) t) σ :=
      (integrable_const (C * t)).mono'
        ((measurable_uncurry_brownianHeatKernel.comp
          ((measurable_const.sub measurable_id).prodMk
            (measurable_const.sub hF.measurable))).aestronglyMeasurable.restrict)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
          exact hbd_on s hs)
    have hle_int : ∫ s in Set.Ioo (0 : ℝ) t, brownianHeatKernel (t - s) (x - F s) ∂σ ≤
        (C * t) * σ.real (Set.Ioo (0 : ℝ) t) := by
      calc ∫ s in Set.Ioo (0 : ℝ) t, brownianHeatKernel (t - s) (x - F s) ∂σ
          ≤ ∫ _ in Set.Ioo (0 : ℝ) t, (C * t) ∂σ :=
            setIntegral_mono_on hint (integrableOn_const (hs := (measure_ne_top σ _)))
              measurableSet_Ioo hbd_on
        _ = (C * t) * σ.real (Set.Ioo (0 : ℝ) t) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hσ_le : σ.real (Set.Ioo (0 : ℝ) t) ≤ 1 := by
      have h_le1 : σ.real (Set.Ioo (0 : ℝ) t) ≤ σ.real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      have h_univ : σ.real Set.univ ≤ 1 := by
        have hτ_meas : Measurable (movingBoundaryPassageTime x₀ F W) :=
          measurable_movingBoundaryPassageTime
            (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont hF
        have h_map_le : σ Set.univ ≤ 1 := by
          dsimp only [σ]
          have hf_meas : Measurable (fun ω ↦
              (((movingBoundaryPassageTime x₀ F W ω).untopD 0 : ℝ≥0) : ℝ)) :=
            NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)
          rw [movingBoundaryPassageLaw_def, Measure.map_apply hf_meas MeasurableSet.univ,
            Set.preimage_univ, Measure.restrict_apply_univ]
          exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
        rw [Measure.real_def]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top h_map_le).trans_eq ENNReal.toReal_one
      exact h_le1.trans h_univ
    exact hle_int.trans (mul_le_of_le_one_right (mul_nonneg hC_nn ht.1.le) hσ_le)

/-- **Uniform far-field decay as `x → -∞`**: for every `T > 0` and continuous `F`,
`movingBoundaryKilledDensity x₀ F W P t (F t - R)` and `brownianHeatKernel t (F t - R - x₀)`
converge to `0` uniformly over `t ∈ Ioc 0 T` as `R → ∞`. -/
theorem tendsto_movingBoundaryKilledDensity_far_left
    (x₀ : ℝ) {T : ℝ} {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc 0 T)) (W : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hT : 0 < T) :
    ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ t ∈ Set.Ioc (0 : ℝ) T,
      movingBoundaryKilledDensity x₀ F W P t (F t - R) ≤ ε ∧
        brownianHeatKernel t (F t - R - x₀) ≤ ε := by
  intro ε hε
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT.le) hF
  let M_F : ℝ := F t_max
  let δ : ℝ := max (2 / ε) ((Real.sqrt (2 * Real.pi) * ε)⁻¹ + 1)
  have hδ : 0 < δ := lt_of_lt_of_le (div_pos two_pos hε) (le_max_left _ _)
  let R₀ : ℝ := max 0 (M_F - x₀) + δ
  refine ⟨R₀, fun R hR t ht ↦ ?_⟩
  have hFt_le : F t ≤ M_F := ht_max (Set.Ioc_subset_Icc_self ht)
  have hδ_le : δ ≤ |F t - R - x₀| := by
    have h1 : F t - R - x₀ ≤ -δ := by
      have h_b : M_F - x₀ ≤ max 0 (M_F - x₀) := le_max_right _ _
      linarith
    exact (by linarith : δ ≤ -(F t - R - x₀)).trans (neg_le_abs _)
  have hG_bd := brownianHeatKernel_bound_of_ge ht.1 hδ hδ_le
  have h_left : (Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹ ≤ ε := by
    have hsqrt_eq : Real.sqrt (2 * Real.pi * δ ^ 2) = Real.sqrt (2 * Real.pi) * δ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le]
    rw [hsqrt_eq, inv_le_comm₀ (by positivity) hε]
    have hδ_ge : (Real.sqrt (2 * Real.pi) * ε)⁻¹ ≤ δ :=
      (by linarith : (Real.sqrt (2 * Real.pi) * ε)⁻¹ ≤
        (Real.sqrt (2 * Real.pi) * ε)⁻¹ + 1).trans (le_max_right _ _)
    calc ε⁻¹ = Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi) * ε)⁻¹ := by
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hε.ne']
      _ ≤ Real.sqrt (2 * Real.pi) * δ := mul_le_mul_of_nonneg_left hδ_ge (by positivity)
  have h_right : 2 / δ ≤ ε := by
    rw [div_le_iff₀ hδ]
    have h2 : 2 / ε ≤ δ := le_max_left _ _
    exact (div_le_iff₀ hε).mp h2 |>.trans_eq (mul_comm δ ε)
  have hG_le : brownianHeatKernel t (F t - R - x₀) ≤ ε :=
    hG_bd.trans (max_le h_left h_right)
  exact ⟨(movingBoundaryKilledDensity_le_brownianHeatKernel x₀ F W P t (F t - R)).trans hG_le,
    hG_le⟩

end InitialAndFarField

/-! ### 2. Lipschitz Boundary Vanishing and Extended Continuity -/

section LipschitzBoundaryVanishing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma probReal_levelPassageTime_lt_and_mem_Ioo_eq
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal 𝒢 B Q) (hcont : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) {δnn : ℝ≥0} {M a b : ℝ} (hδnn : 0 < δnn) (hM : 0 < M)
    (hbM : b < M) :
    Q.real {ω | (δnn : WithTop ℝ≥0) < levelPassageTime B M ω ∧
        B δnn ω ∈ Ioo a b} =
      ∫ x in Ioo a b, (brownianHeatKernel δnn x - brownianHeatKernel δnn (2 * M - x)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let δ : ℝ := (δnn : ℝ)
  have hδ : 0 < δ := NNReal.coe_pos.mpr hδnn
  let τ := levelPassageTime B M
  have hτ_eq : τ = movingBoundaryPassageTime 0 (fun _ ↦ M) B := by
    ext ω
    dsimp only [τ, levelPassageTime_def, movingBoundaryPassageTime_def]
    have hcomp : (fun t ↦ 0 + B t ω - M) = (fun y : ℝ ↦ y - M) ∘ (B · ω) := by
      ext t; simp only [Function.comp_apply, zero_add]
    rw [hcomp, Function.hittingAfter_comp]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_Ici, sub_nonneg]
  have hB_meas : ∀ s, Measurable (B s) := fun s ↦ (hB.adapted s).mono (𝒢.le s) le_rfl
  have hτ_meas : Measurable τ := measurable_levelPassageTime hB_meas hcont M
  let ψ : ℕ → ℝ → ℝ := fun n y ↦ min (max (((n : ℝ) + 1) * min (y - a) (b - y)) 0) 1
  have hψ_cont : ∀ n, Continuous (ψ n) := fun n ↦
    ((continuous_const.mul ((continuous_id.sub continuous_const).min
      (continuous_const.sub continuous_id))).max continuous_const).min continuous_const
  have hψ_nn : ∀ n y, 0 ≤ ψ n y := fun n y ↦ le_min (le_max_right _ _) zero_le_one
  have hψ_le : ∀ n y, ψ n y ≤ 1 := fun n y ↦ min_le_right _ _
  have hψ_out : ∀ n y, y ∉ Ioo a b → ψ n y = 0 := fun n y hy ↦ by
    have hmin : min (y - a) (b - y) ≤ 0 := by
      rcases le_or_gt y a with h | h
      · exact min_le_of_left_le (by linarith)
      · exact min_le_of_right_le (by
          have : b ≤ y := by by_contra hlt; exact hy ⟨h, not_le.mp hlt⟩
          linarith)
    have hmul : ((n : ℝ) + 1) * min (y - a) (b - y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin
    simp [ψ, max_eq_right hmul]
  have hψ_M : ∀ n, ψ n M = 0 := fun n ↦ hψ_out n M fun h ↦ not_lt.mpr hbM.le h.2
  have hψ_lim : ∀ y, Tendsto (fun n ↦ ψ n y) atTop
      (𝓝 ((Ioo a b).indicator (fun _ ↦ (1 : ℝ)) y)) := fun y ↦ by
    by_cases hy : y ∈ Ioo a b
    · rw [indicator_of_mem hy]
      have hm : 0 < min (y - a) (b - y) := lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
      have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * min (y - a) (b - y)) atTop atTop :=
        Tendsto.atTop_mul_const hm
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_const_nhds.congr'
        ((htend.eventually (eventually_ge_atTop 1)).mono fun n hn ↦ ?_)
      dsimp only [ψ]; rw [max_eq_left (zero_le_one.trans hn), min_eq_right hn]
    · rw [indicator_of_notMem hy]
      exact tendsto_const_nhds.congr fun n ↦ (hψ_out n y hy).symm
  have heq_n : ∀ n : ℕ, ∫ ω in {ω | (δnn : WithTop ℝ≥0) < τ ω}, ψ n (B δnn ω) ∂Q =
      ∫ x : ℝ, ψ n x * (brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x)) := by
    intro n
    have h_lt := hB.setIntegral_movingBoundaryPassageTime_lt hcont h0 continuous_const hM hδnn
      (hψ_cont n) ⟨1, fun y ↦ by rw [abs_of_nonneg (hψ_nn n y)]; exact hψ_le n y⟩ (hψ_M n)
    have hψ_refl_cont : Continuous (fun y ↦ ψ n (2 * M - y)) :=
      (hψ_cont n).comp (continuous_const.sub continuous_id)
    have h_lt_refl := hB.setIntegral_movingBoundaryPassageTime_lt hcont h0 continuous_const hM hδnn
      hψ_refl_cont
      ⟨1, fun y ↦ by rw [abs_of_nonneg (hψ_nn n _)]; exact hψ_le n _⟩
      (by rw [show (2 : ℝ) * M - M = M by ring]; exact hψ_M n)
    have h_rhs_eq : ∀ s : ℝ,
        ∫ x : ℝ, ψ n (2 * M - x) * brownianHeatKernel (δ - s) (x - M) =
          ∫ x : ℝ, ψ n x * brownianHeatKernel (δ - s) (x - M) := fun s ↦ by
      calc ∫ x : ℝ, ψ n (2 * M - x) * brownianHeatKernel (δ - s) (x - M)
          = ∫ x : ℝ, ψ n (2 * M - x) * brownianHeatKernel (δ - s) (M - (2 * M - x)) := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [show M - (2 * M - x) = x - M by ring]
        _ = ∫ x : ℝ, ψ n x * brownianHeatKernel (δ - s) (M - x) :=
            integral_sub_left_eq_self
              (fun x : ℝ ↦ ψ n x * brownianHeatKernel (δ - s) (M - x)) volume (2 * M)
        _ = ∫ x : ℝ, ψ n x * brownianHeatKernel (δ - s) (x - M) := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [show M - x = -(x - M) by ring, brownianHeatKernel_neg]
    have h_set_eq : ∫ ω in {ω | τ ω < (δnn : WithTop ℝ≥0)}, ψ n (B δnn ω) ∂Q =
        ∫ ω in {ω | τ ω < (δnn : WithTop ℝ≥0)}, ψ n (2 * M - B δnn ω) ∂Q := by
      rw [hτ_eq]
      have h_int_eq :
          (∫ s in Ioo (0 : ℝ) δnn,
            (∫ x : ℝ, ψ n x * brownianHeatKernel (δnn - s) (x - M))
              ∂(movingBoundaryPassageLaw 0 (fun _ ↦ M) B Q)) =
          ∫ s in Ioo (0 : ℝ) δnn,
            (∫ x : ℝ, ψ n (2 * M - x) * brownianHeatKernel (δnn - s) (x - M))
              ∂(movingBoundaryPassageLaw 0 (fun _ ↦ M) B Q) :=
        setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (h_rhs_eq s).symm
      simpa only [zero_add, NNReal.coe_mk] using h_lt.trans (h_int_eq.trans h_lt_refl.symm)
    have h_refl_full : ∫ ω in {ω | τ ω < (δnn : WithTop ℝ≥0)}, ψ n (2 * M - B δnn ω) ∂Q =
        ∫ ω, ψ n (2 * M - B δnn ω) ∂Q := by
      rw [← integral_indicator (measurableSet_lt hτ_meas measurable_const)]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hlt : τ ω < (δnn : WithTop ℝ≥0)
      · rw [indicator_of_mem hlt]
      · rw [indicator_of_notMem hlt]
        have hle : B δnn ω ≤ M := by
          by_contra hgt
          have h_gt : M < 0 + B δnn ω := by linarith
          have := movingBoundaryPassageTime_lt_of_gt (hcont ω) continuous_const (h0 ω) hM h_gt
          exact hlt (hτ_eq ▸ this)
        exact (hψ_out n (2 * M - B δnn ω) fun hm ↦ by linarith [hm.2]).symm
    have h_psi_int : Integrable (fun ω ↦ ψ n (B δnn ω)) Q :=
      Integrable.of_bound ((hψ_cont n).measurable.comp (hB_meas δnn)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nn n _)]; exact hψ_le n _)
    have h_split := integral_add_compl (s := {ω | τ ω < (δnn : WithTop ℝ≥0)})
      (measurableSet_lt hτ_meas measurable_const) h_psi_int
    have h_compl_eq : {ω | τ ω < (δnn : WithTop ℝ≥0)}ᶜ = {ω | (δnn : WithTop ℝ≥0) ≤ τ ω} := by
      ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    have h_le_eq : {ω | (δnn : WithTop ℝ≥0) ≤ τ ω} ∩ (B δnn ⁻¹' Ioo a b) =
        {ω | (δnn : WithTop ℝ≥0) < τ ω} ∩ (B δnn ⁻¹' Ioo a b) := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨hle, hab_mem⟩
        refine ⟨lt_of_le_of_ne hle fun heq ↦ ?_, hab_mem⟩
        have hfin : τ ω < ⊤ := heq ▸ WithTop.coe_lt_top δnn
        have hspec := (levelPassageTime_spec_of_lt_top (hcont ω) (by rw [h0 ω]; exact hM.le)
          hfin).1
        have huntop : (τ ω).untopD 0 = δnn := by rw [← heq]; rfl
        rw [huntop] at hspec
        linarith [hab_mem.2]
      · rintro ⟨hlt, hab_mem⟩; exact ⟨hlt.le, hab_mem⟩
    have h_set_le_to_lt : ∫ ω in {ω | (δnn : WithTop ℝ≥0) ≤ τ ω}, ψ n (B δnn ω) ∂Q =
        ∫ ω in {ω | (δnn : WithTop ℝ≥0) < τ ω}, ψ n (B δnn ω) ∂Q := by
      rw [← integral_indicator (measurableSet_le measurable_const hτ_meas),
        ← integral_indicator (measurableSet_lt measurable_const hτ_meas)]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hmem : B δnn ω ∈ Ioo a b
      · by_cases hlt : (δnn : WithTop ℝ≥0) < τ ω
        · rw [indicator_of_mem hlt.le, indicator_of_mem hlt]
        · have hnot : ¬ (δnn : WithTop ℝ≥0) ≤ τ ω := by
            intro hle
            have h1 : ω ∈ {ω | (δnn : WithTop ℝ≥0) ≤ τ ω} ∩ (B δnn ⁻¹' Ioo a b) := ⟨hle, hmem⟩
            rw [h_le_eq] at h1
            exact hlt h1.1
          rw [indicator_of_notMem hnot, indicator_of_notMem hlt]
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hψ_out n (B δnn ω) hmem, ite_self]
    have h_law := hB.hasLaw_eval δnn
    have h_full1 : ∫ ω, ψ n (B δnn ω) ∂Q = ∫ x : ℝ, ψ n x * brownianHeatKernel δ x := by
      change ∫ ω, (ψ n ∘ B δnn) ω ∂Q = _
      rw [h_law.integral_comp (hψ_cont n).aestronglyMeasurable,
        integral_gaussianReal_eq_integral_smul hδnn.ne']
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [δ]
      rw [smul_eq_mul, ← brownianHeatKernel_eq_gaussianPDFReal hδnn x, mul_comm]
    have h_full2 : ∫ ω, ψ n (2 * M - B δnn ω) ∂Q =
        ∫ x : ℝ, ψ n x * brownianHeatKernel δ (2 * M - x) := by
      have hc : Continuous (fun y : ℝ ↦ ψ n (2 * M - y)) :=
        (hψ_cont n).comp (continuous_const.sub continuous_id)
      change ∫ ω, ((fun y : ℝ ↦ ψ n (2 * M - y)) ∘ B δnn) ω ∂Q = _
      rw [h_law.integral_comp hc.aestronglyMeasurable,
        integral_gaussianReal_eq_integral_smul hδnn.ne']
      have hsub := integral_sub_left_eq_self
        (fun x : ℝ ↦ ψ n x * brownianHeatKernel δ (2 * M - x)) volume (2 * M)
      refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hsub
      dsimp only [δ]
      rw [smul_eq_mul, ← brownianHeatKernel_eq_gaussianPDFReal hδnn x,
        show (2 * M - (2 * M - x)) = x by ring, mul_comm]
    have h_int_sub : Integrable (fun x : ℝ ↦ ψ n x * brownianHeatKernel δ x) :=
      (integrable_brownianHeatKernel hδ).bdd_mul (hψ_cont n).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nn n x)]; exact hψ_le n x)
    have h_int_refl : Integrable (fun x : ℝ ↦ ψ n x * brownianHeatKernel δ (2 * M - x)) := by
      have hG : Integrable (fun x : ℝ ↦ brownianHeatKernel δ (2 * M - x)) :=
        (integrable_brownianHeatKernel hδ).comp_sub_left (2 * M)
      exact hG.bdd_mul (hψ_cont n).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nn n x)]; exact hψ_le n x)
    rw [h_compl_eq] at h_split
    rw [← h_set_le_to_lt]
    have h_sub_eq : ∫ ω in {ω | (δnn : WithTop ℝ≥0) ≤ τ ω}, ψ n (B δnn ω) ∂Q =
        ∫ ω, ψ n (B δnn ω) ∂Q - ∫ ω in {ω | τ ω < (δnn : WithTop ℝ≥0)}, ψ n (B δnn ω) ∂Q := by
      linarith
    rw [h_sub_eq, h_set_eq, h_refl_full, h_full1, h_full2, ← integral_sub h_int_sub h_int_refl]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  let E : Set Ω := {ω | (δnn : WithTop ℝ≥0) < τ ω ∧ B δnn ω ∈ Ioo a b}
  have hE_meas : MeasurableSet E :=
    (measurableSet_lt measurable_const hτ_meas).inter (measurableSet_Ioo.preimage (hB_meas δnn))
  have h_lim1 : Tendsto (fun n ↦ ∫ ω in {ω | (δnn : WithTop ℝ≥0) < τ ω}, ψ n (B δnn ω) ∂Q) atTop
      (𝓝 (Q.real E)) := by
    have hdom : Integrable (fun _ : Ω ↦ (1 : ℝ)) (Q.restrict {ω | (δnn : WithTop ℝ≥0) < τ ω}) :=
      integrable_const 1
    have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((hψ_cont n).measurable.comp (hB_meas δnn)).aestronglyMeasurable.restrict)
      hdom (fun n ↦ Eventually.of_forall fun ω ↦ by
        change |ψ n (B δnn ω)| ≤ 1
        rw [abs_of_nonneg (hψ_nn n _)]
        exact hψ_le n _)
      (Eventually.of_forall fun ω ↦ hψ_lim (B δnn ω))
    have hset_int : ∫ ω in {ω | (δnn : WithTop ℝ≥0) < τ ω},
        (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) (B δnn ω) ∂Q = Q.real E := by
      have hfun : (fun ω ↦ (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) (B δnn ω)) =
          (B δnn ⁻¹' Ioo a b).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h : B δnn ω ∈ Ioo a b <;> simp [h]
      rw [hfun, setIntegral_indicator (measurableSet_Ioo.preimage (hB_meas δnn)),
        setIntegral_const, smul_eq_mul, mul_one,
        show {ω | (δnn : WithTop ℝ≥0) < τ ω} ∩ B δnn ⁻¹' Ioo a b = E by rfl]
    exact hset_int ▸ hlim
  have h_int_ker : Integrable (fun x : ℝ ↦
      |brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x)|) :=
    ((integrable_brownianHeatKernel hδ).sub
      ((integrable_brownianHeatKernel hδ).comp_sub_left (2 * M))).abs
  have h_lim2 : Tendsto (fun n ↦ ∫ x : ℝ, ψ n x *
      (brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x))) atTop
      (𝓝 (∫ x in Ioo a b, (brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x)))) := by
    have hlim := tendsto_integral_of_dominated_convergence
      (fun x ↦ |brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x)|)
      (fun n ↦ ((hψ_cont n).aestronglyMeasurable).mul
        (((contDiff_brownianHeatKernel (k := 0) δ).continuous.sub
          ((contDiff_brownianHeatKernel (k := 0) δ).continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable))
      h_int_ker (fun n ↦ Eventually.of_forall fun x ↦ by
        change |ψ n x * (brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x))| ≤
          |brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x)|
        rw [abs_mul, abs_of_nonneg (hψ_nn n x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hψ_le n x))
      (Eventually.of_forall fun x ↦ (hψ_lim x).mul_const _)
    have hset_int : ∫ x : ℝ, (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x *
        (brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x)) =
        ∫ x in Ioo a b, (brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x)) := by
      have hfun : (fun x : ℝ ↦ (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x *
          (brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x))) =
          (Ioo a b).indicator
            (fun x ↦ brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x)) := by
        ext x; by_cases h : x ∈ Ioo a b <;> simp [h]
      rw [hfun, integral_indicator measurableSet_Ioo]
    exact hset_int ▸ hlim
  simp_rw [heq_n] at h_lim1
  exact tendsto_nhds_unique h_lim1 h_lim2

private lemma probReal_processRunningMax_le_and_mem_Ioo_le
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal 𝒢 B Q) (hcont : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) {δ M v₁ v₂ : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hv₁ : 0 < v₁) :
    Q.real {ω | processRunningMax B ⟨δ, hδ.le⟩ ω ≤ M ∧
        B ⟨δ, hδ.le⟩ ω ∈ Ioo (M - v₂) (M - v₁)} ≤
      ∫ v in Ioo v₁ v₂, (brownianHeatKernel δ (M - v) - brownianHeatKernel δ (M + v)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let δnn : ℝ≥0 := ⟨δ, hδ.le⟩
  let A : Set Ω := {ω | processRunningMax B δnn ω ≤ M ∧ B δnn ω ∈ Ioo (M - v₂) (M - v₁)}
  have hle_n : ∀ n : ℕ, Q.real A ≤
      ∫ x in Ioo (M - v₂) (M - v₁),
        (brownianHeatKernel δ x - brownianHeatKernel δ (2 * (M + 1 / ((n : ℝ) + 1)) - x)) := by
    intro n
    let η : ℝ := 1 / ((n : ℝ) + 1)
    have hη : 0 < η := by positivity
    have hM' : 0 < M + η := by linarith
    have hbM' : M - v₁ < M + η := by linarith
    have hsub : A ⊆ {ω | (δnn : WithTop ℝ≥0) < levelPassageTime B (M + η) ω ∧
        B δnn ω ∈ Ioo (M - v₂) (M - v₁)} := by
      rintro ω ⟨hmax, hmem⟩
      refine ⟨?_, hmem⟩
      have hlt_max : processRunningMax B δnn ω < M + η := lt_of_le_of_lt hmax (by linarith)
      rw [← not_le]
      intro hle
      have h_le_max := (levelPassageTime_le_iff_le_processRunningMax (hcont ω) δnn (M + η)).mp hle
      linarith
    have hδnn : 0 < δnn := NNReal.coe_pos.mp hδ
    have hmono := measureReal_mono hsub (measure_ne_top Q _)
    rw [probReal_levelPassageTime_lt_and_mem_Ioo_eq hB hcont h0 hδnn hM' hbM'] at hmono
    exact hmono
  let C : ℝ := 2 * (Real.sqrt (2 * Real.pi * δ))⁻¹
  have h_lim : Tendsto (fun n : ℕ ↦ ∫ x in Ioo (M - v₂) (M - v₁),
      (brownianHeatKernel δ x - brownianHeatKernel δ (2 * (M + 1 / ((n : ℝ) + 1)) - x))) atTop
      (𝓝 (∫ x in Ioo (M - v₂) (M - v₁),
        (brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) ?_
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_ ?_
    · intro n
      exact (((contDiff_brownianHeatKernel (k := 0) δ).continuous.sub
        ((contDiff_brownianHeatKernel (k := 0) δ).continuous.comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable).restrict
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs]
      have h1 : |brownianHeatKernel δ x| ≤ (Real.sqrt (2 * Real.pi * δ))⁻¹ := by
        rw [abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
        exact brownianHeatKernel_le_of_pos hδ x
      have h2 : |brownianHeatKernel δ (2 * (M + 1 / ((n : ℝ) + 1)) - x)| ≤
          (Real.sqrt (2 * Real.pi * δ))⁻¹ := by
        rw [abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
        exact brownianHeatKernel_le_of_pos hδ _
      exact (abs_sub _ _).trans (by dsimp [C]; linarith)
    · refine Eventually.of_forall fun x ↦ ?_
      have htend_η : Tendsto (fun n : ℕ ↦ 2 * (M + 1 / ((n : ℝ) + 1)) - x)
          atTop (𝓝 (2 * M - x)) := by
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using ((tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)).sub tendsto_const_nhds)
      exact tendsto_const_nhds.sub
        (((contDiff_brownianHeatKernel (k := 0) δ).continuous.tendsto _).comp htend_η)
  have hle_x : Q.real A ≤ ∫ x in Ioo (M - v₂) (M - v₁),
      (brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x)) :=
    ge_of_tendsto h_lim (Eventually.of_forall hle_n)
  have h_cov : ∫ x in Ioo (M - v₂) (M - v₁),
      (brownianHeatKernel δ x - brownianHeatKernel δ (2 * M - x)) =
      ∫ v in Ioo v₁ v₂, (brownianHeatKernel δ (M - v) - brownianHeatKernel δ (M + v)) := by
    have h1 := integral_sub_left_eq_self
      (fun v : ℝ ↦ (Ioo v₁ v₂).indicator
        (fun u ↦ brownianHeatKernel δ (M - u) - brownianHeatKernel δ (M + u)) v) volume M
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans h1
    by_cases hx : x ∈ Ioo (M - v₂) (M - v₁)
    · have hm : M - x ∈ Ioo v₁ v₂ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [indicator_of_mem hx, indicator_of_mem hm]
      simp [show M - (M - x) = x by ring, show M + (M - x) = 2 * M - x by ring]
    · have hm : M - x ∉ Ioo v₁ v₂ := fun hm ↦ hx ⟨by linarith [hm.2], by linarith [hm.1]⟩
      rw [indicator_of_notMem hx, indicator_of_notMem hm]
  exact h_cov ▸ hle_x

private lemma probReal_processRunningMax_add_drift_le_and_mem_Ioo_le
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcont : ∀ ω, Continuous (B · ω))
    (h0 : ∀ ω, B 0 ω = 0) {δ K M v₁ v₂ : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hv₁ : 0 < v₁) (hv₁₂ : v₁ < v₂) (hv_len : v₂ - v₁ ≤ 1) :
    P.real {ω | processRunningMax (fun u ω' ↦ B u ω' + K * (u : ℝ)) ⟨δ, hδ.le⟩ ω ≤ M ∧
        B ⟨δ, hδ.le⟩ ω + K * δ ∈ Ioo (M - v₂) (M - v₁)} ≤
      Real.exp K * (2 / δ) *
        ((Real.sqrt (2 * Real.pi))⁻¹ + (Real.sqrt (2 * Real.pi * δ))⁻¹ * (v₂ + K * δ)) *
        v₂ * (v₂ - v₁) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let δnn : ℝ≥0 := ⟨δ, hδ.le⟩
  let Q := P.tilted (fun ω ↦ (-K) * B δnn ω)
  have : IsProbabilityMeasure Q :=
    isProbabilityMeasure_tilted (hB.integrable_exp_mul_eval (-K) δnn)
  let B_tilt : ℝ≥0 → Ω → ℝ := fun u ω ↦ B u ω - (-K) * (min u δnn : ℝ≥0)
  have hB_tilt : IsFilteredPreBrownianReal 𝒢 B_tilt Q := hB.sub_mul_min_tilted_mul_eval (-K) δnn
  have hBt_cont : ∀ ω, Continuous (B_tilt · ω) := fun ω ↦ by
    dsimp only [B_tilt]
    fun_prop
  have hBt_0 : ∀ ω, B_tilt 0 ω = 0 := fun ω ↦ by simp [B_tilt, h0 ω]
  let A : Set Ω :=
    {ω | processRunningMax (fun u ω' ↦ B u ω' + K * (u : ℝ)) δnn ω ≤ M ∧
      B δnn ω + K * δ ∈ Ioo (M - v₂) (M - v₁)}
  have hA_eq : A = {ω | processRunningMax B_tilt δnn ω ≤ M ∧
      B_tilt δnn ω ∈ Ioo (M - v₂) (M - v₁)} := by
    ext ω
    have hmax_eq : processRunningMax (fun u ω' ↦ B u ω' + K * (u : ℝ)) δnn ω =
        processRunningMax B_tilt δnn ω := by
      simp only [processRunningMax_def]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_Icc]
      constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩ <;>
        simp only [B_tilt, min_eq_left hu.2] <;> ring
    have hev_eq : B δnn ω + K * δ = B_tilt δnn ω := by
      simp only [B_tilt, min_self]
      change B δnn ω + K * δ = B δnn ω - (-K) * δ
      ring
    change (processRunningMax (fun u ω' ↦ B u ω' + K * (u : ℝ)) δnn ω ≤ M ∧
        B δnn ω + K * δ ∈ Ioo (M - v₂) (M - v₁)) ↔
      (processRunningMax B_tilt δnn ω ≤ M ∧ B_tilt δnn ω ∈ Ioo (M - v₂) (M - v₁))
    rw [hmax_eq, hev_eq]
  have hQ_rw : Q = P.withDensity (fun ω ↦ ENNReal.ofReal (exponentialMartingale (-K) B δnn ω)) :=
    hB.tilted_mul_eval_eq_withDensity (-K) δnn
  let c_exp : ℝ := K * (M - v₁) - K ^ 2 * δ / 2
  have h_tilt_bd : ∀ ω ∈ A, ENNReal.ofReal (Real.exp (-c_exp)) ≤
      ENNReal.ofReal (exponentialMartingale (-K) B δnn ω) := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal ?_
    rw [exponentialMartingale_def]
    refine Real.exp_le_exp.mpr ?_
    have hB_le : B δnn ω + K * δ ≤ M - v₁ := hω.2.2.le
    change -c_exp ≤ (-K) * B δnn ω - (-K) ^ 2 * δ / 2
    dsimp only [c_exp]
    nlinarith
  have hA_meas : MeasurableSet A := by
    have h1 : Measurable (processRunningMax (fun u ω' ↦ B u ω' + K * (u : ℝ)) δnn) :=
      measurable_processRunningMax (fun s ↦ ((hB.adapted s).mono (𝒢.le s) le_rfl).add_const _)
        (fun ω ↦ (hcont ω).add (continuous_const.mul NNReal.continuous_coe)) δnn
    have h2 : Measurable (fun ω ↦ B δnn ω + K * δ) :=
      ((hB.adapted δnn).mono (𝒢.le δnn) le_rfl).add_const _
    exact (measurableSet_le h1 measurable_const).inter (measurableSet_Ioo.preimage h2)
  have h_P_le_Q : P A ≤ ENNReal.ofReal (Real.exp c_exp) * Q A := by
    have hQ_ge : ENNReal.ofReal (Real.exp (-c_exp)) * P A ≤ Q A := by
      rw [hQ_rw, withDensity_apply _ hA_meas]
      calc ENNReal.ofReal (Real.exp (-c_exp)) * P A
          = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (-c_exp)) ∂P := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ ω in A, ENNReal.ofReal (exponentialMartingale (-K) B δnn ω) ∂P :=
            setLIntegral_mono_ae' hA_meas (Eventually.of_forall h_tilt_bd)
    have h_inv_mul : ENNReal.ofReal (Real.exp c_exp) * ENNReal.ofReal (Real.exp (-c_exp)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    calc P A = 1 * P A := (one_mul _).symm
      _ = ENNReal.ofReal (Real.exp c_exp) * (ENNReal.ofReal (Real.exp (-c_exp)) * P A) := by
          rw [← mul_assoc, h_inv_mul]
      _ ≤ ENNReal.ofReal (Real.exp c_exp) * Q A := by gcongr
  have h_Preal_le_Qreal : P.real A ≤ Real.exp c_exp * Q.real A := by
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q A)) h_P_le_Q
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
  have hQ_refl :=
    probReal_processRunningMax_le_and_mem_Ioo_le (v₂ := v₂) hB_tilt hBt_cont hBt_0 hδ hM hv₁
  rw [← hA_eq] at hQ_refl
  have hv₂_pos : 0 < v₂ := hv₁.trans hv₁₂
  have hv₂K_nn : 0 ≤ v₂ + K * δ := by positivity
  let C_bd : ℝ := Real.exp K * (2 / δ) *
    ((Real.sqrt (2 * Real.pi))⁻¹ + (Real.sqrt (2 * Real.pi * δ))⁻¹ * (v₂ + K * δ)) * v₂
  have h_ker_int : ∀ v ∈ Ioo v₁ v₂, Real.exp c_exp *
      (brownianHeatKernel δ (M - v) - brownianHeatKernel δ (M + v)) ≤ C_bd := by
    intro v hv
    have hG_diff : brownianHeatKernel δ (M - v) - brownianHeatKernel δ (M + v) =
        brownianHeatKernel δ (M - v) * (1 - Real.exp (-(2 * M * v / δ))) := by
      rw [brownianHeatKernel_eq_of_pos hδ (M - v), brownianHeatKernel_eq_of_pos hδ (M + v)]
      have hexp_eq : Real.exp (-(M + v) ^ 2 / (2 * δ)) =
          Real.exp (-(M - v) ^ 2 / (2 * δ)) * Real.exp (-(2 * M * v / δ)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hδ.ne']
        ring
      rw [hexp_eq]
      ring
    have h_one_sub : 1 - Real.exp (-(2 * M * v / δ)) ≤ 2 * M * v / δ := by
      linarith [Real.add_one_le_exp (-(2 * M * v / δ))]
    have h_exp_c : Real.exp c_exp ≤ Real.exp K * Real.exp (K * (M - v) - K ^ 2 * δ / 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hv_bd : v - v₁ ≤ 1 := by linarith [hv.1, hv.2]
      dsimp only [c_exp]
      nlinarith
    have h_tilt_G : Real.exp (K * (M - v) - K ^ 2 * δ / 2) * brownianHeatKernel δ (M - v) =
        brownianHeatKernel δ (M - v - K * δ) := by
      rw [brownianHeatKernel_eq_of_pos hδ (M - v), brownianHeatKernel_eq_of_pos hδ (M - v - K * δ)]
      have h_mul : Real.exp (K * (M - v) - K ^ 2 * δ / 2) *
          ((Real.sqrt (2 * Real.pi * δ))⁻¹ * Real.exp (-(M - v) ^ 2 / (2 * δ))) =
          (Real.sqrt (2 * Real.pi * δ))⁻¹ *
            (Real.exp (K * (M - v) - K ^ 2 * δ / 2) * Real.exp (-(M - v) ^ 2 / (2 * δ))) := by
        ring
      rw [h_mul, ← Real.exp_add]
      congr 2
      field_simp [hδ.ne']
      ring
    let z : ℝ := M - v - K * δ
    have hM_le : M ≤ |z| + (v₂ + K * δ) := by
      have : M = z + v + K * δ := by dsimp [z]; ring
      linarith [le_abs_self z, hv.2]
    have hz_gauss : |z| * brownianHeatKernel δ z ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [brownianHeatKernel_eq_of_pos hδ z]
      let u : ℝ := |z| / Real.sqrt δ
      have hu_nn : 0 ≤ u := by positivity
      have h_exp_u : u * Real.exp (-u ^ 2 / 2) ≤ 1 := by
        have h1 : u ≤ 1 + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
        have h2 : Real.exp (-u ^ 2 / 2) ≤ (1 + u ^ 2 / 2)⁻¹ := by
          rw [show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, Real.exp_neg]
          exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (u ^ 2 / 2)])
        calc u * Real.exp (-u ^ 2 / 2) ≤ (1 + u ^ 2 / 2) * (1 + u ^ 2 / 2)⁻¹ :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
          _ = 1 := mul_inv_cancel₀ (by positivity)
      have h_eq : |z| * ((Real.sqrt (2 * Real.pi * δ))⁻¹ * Real.exp (-z ^ 2 / (2 * δ))) =
          (Real.sqrt (2 * Real.pi))⁻¹ * (u * Real.exp (-u ^ 2 / 2)) := by
        dsimp only [u]
        rw [show 2 * Real.pi * δ = (2 * Real.pi) * δ by ring, Real.sqrt_mul (by positivity),
          mul_inv, div_pow, Real.sq_sqrt hδ.le, sq_abs]
        rw [show -(z ^ 2 / δ) / 2 = -z ^ 2 / (2 * δ) by ring, ← sq_abs z]
        have hsr : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
        field_simp
      rw [h_eq]
      exact mul_le_of_le_one_right (by positivity) h_exp_u
    have hGM_le : brownianHeatKernel δ z * M ≤
        (Real.sqrt (2 * Real.pi))⁻¹ + (Real.sqrt (2 * Real.pi * δ))⁻¹ * (v₂ + K * δ) := by
      have h1 : brownianHeatKernel δ z * M ≤
          brownianHeatKernel δ z * (|z| + (v₂ + K * δ)) :=
        mul_le_mul_of_nonneg_left hM_le (brownianHeatKernel_nonneg _ _)
      have h2 : brownianHeatKernel δ z * (v₂ + K * δ) ≤
          (Real.sqrt (2 * Real.pi * δ))⁻¹ * (v₂ + K * δ) :=
        mul_le_mul_of_nonneg_right (brownianHeatKernel_le_of_pos hδ z) hv₂K_nn
      linarith [mul_comm (brownianHeatKernel δ z) (|z|)]
    calc Real.exp c_exp * (brownianHeatKernel δ (M - v) - brownianHeatKernel δ (M + v))
        = Real.exp c_exp * brownianHeatKernel δ (M - v) * (1 - Real.exp (-(2 * M * v / δ))) := by
          rw [hG_diff]; ring
      _ ≤ (Real.exp K * Real.exp (K * (M - v) - K ^ 2 * δ / 2)) * brownianHeatKernel δ (M - v) *
            (2 * M * v / δ) := by
          have h_pos_arg : 0 ≤ 2 * M * v / δ :=
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) (hv₁.trans hv.1).le) hδ.le
          have h_nonneg1 : 0 ≤ 1 - Real.exp (-(2 * M * v / δ)) := by
            linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr h_pos_arg)]
          have h_nonneg2 : 0 ≤ Real.exp c_exp * brownianHeatKernel δ (M - v) :=
            mul_nonneg (Real.exp_pos _).le (brownianHeatKernel_nonneg _ _)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right h_exp_c (brownianHeatKernel_nonneg _ _))
            h_one_sub h_nonneg1 (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
              (brownianHeatKernel_nonneg _ _))
      _ = Real.exp K * (2 / δ) * (brownianHeatKernel δ z * M) * v := by
          rw [mul_assoc (Real.exp K), h_tilt_G]
          dsimp only [z]; ring
      _ ≤ Real.exp K * (2 / δ) *
            ((Real.sqrt (2 * Real.pi))⁻¹ + (Real.sqrt (2 * Real.pi * δ))⁻¹ * (v₂ + K * δ)) *
            v₂ := by
          have hcoef_nn : 0 ≤ Real.exp K * (2 / δ) :=
            mul_nonneg (Real.exp_pos _).le (div_nonneg zero_le_two hδ.le)
          refine mul_le_mul (mul_le_mul_of_nonneg_left hGM_le hcoef_nn) hv.2.le
            (hv₁.trans hv.1).le (mul_nonneg hcoef_nn (by positivity))
  have hint_Q : IntegrableOn
      (fun v ↦ brownianHeatKernel δ (M - v) - brownianHeatKernel δ (M + v)) (Ioo v₁ v₂) :=
    (((contDiff_brownianHeatKernel (k := 0) δ).continuous.comp
      (continuous_const.sub continuous_id)).sub
      ((contDiff_brownianHeatKernel (k := 0) δ).continuous.comp
        (continuous_const.add continuous_id))).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  calc P.real A ≤ Real.exp c_exp * Q.real A := h_Preal_le_Qreal
    _ ≤ Real.exp c_exp *
          ∫ v in Ioo v₁ v₂, (brownianHeatKernel δ (M - v) - brownianHeatKernel δ (M + v)) :=
        mul_le_mul_of_nonneg_left hQ_refl (Real.exp_pos _).le
    _ = ∫ v in Ioo v₁ v₂,
          Real.exp c_exp * (brownianHeatKernel δ (M - v) - brownianHeatKernel δ (M + v)) := by
        rw [← integral_const_mul]
    _ ≤ ∫ _ in Ioo v₁ v₂, C_bd :=
        setIntegral_mono_on (hint_Q.const_mul _) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          measurableSet_Ioo h_ker_int
    _ = C_bd * (v₂ - v₁) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hv₁₂.le, mul_comm]

/-- **Markov-reflection Lipschitz boundary vanishing**: if `F` is continuous everywhere and
`K`-Lipschitz on `Icc 0 T` with `0 < t₀ ≤ T` and `x₀ < F 0`, there exists `C ≥ 0` such that
`movingBoundaryKilledDensity x₀ F W P t x ≤ C * (F t - x)` for all `t ∈ Icc t₀ T` and all
`x ∈ Ico (F t - 1) (F t)`. -/
theorem movingBoundaryKilledDensity_le_of_lipschitzOn
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {T t₀ : ℝ} {K : ℝ≥0} (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T)
    (hF_lip : LipschitzOnWith K F (Set.Icc 0 T)) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc t₀ T, ∀ x ∈ Set.Ico (F t - 1) (F t),
      movingBoundaryKilledDensity x₀ F W P t x ≤ C * (F t - x) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let C₀ : ℝ := Real.exp (K : ℝ) * (2 / (t₀ / 2)) *
    ((Real.sqrt (2 * Real.pi))⁻¹ +
      (Real.sqrt (2 * Real.pi * (t₀ / 2)))⁻¹ * (1 + (K : ℝ) * (T / 2)))
  let C : ℝ := max C₀ (Real.sqrt (2 * Real.pi * t₀))⁻¹
  have hC_nn : 0 ≤ C := le_max_of_le_right (by positivity)
  refine ⟨C, hC_nn, fun t ht x hx ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
  by_cases hx_eq : x = F t - 1
  · have h_sub1 : F t - x = 1 := by linarith
    have h_bd : movingBoundaryKilledDensity x₀ F W P t x ≤ (Real.sqrt (2 * Real.pi * t₀))⁻¹ := by
      refine (movingBoundaryKilledDensity_le_brownianHeatKernel x₀ F W P t x).trans ?_
      refine (brownianHeatKernel_le_of_pos ht_pos _).trans ?_
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, ht.1]))
    rw [h_sub1, mul_one]
    exact h_bd.trans (le_max_right _ _)
  · have hx_lt_left : F t - 1 < x := lt_of_le_of_ne hx.1 (Ne.symm hx_eq)
    have hx_lt_right : x < F t := hx.2
    have hδ_pos : 0 < t / 2 := half_pos ht_pos
    let r_nn : ℝ≥0 := ⟨t / 2, hδ_pos.le⟩
    let δ_nn : ℝ≥0 := ⟨t / 2, hδ_pos.le⟩
    let t_nn : ℝ≥0 := ⟨t, ht_pos.le⟩
    have hsum_nn : r_nn + δ_nn = t_nn :=
      NNReal.coe_injective (by change t / 2 + t / 2 = t; ring)
    have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
    have hK_nn : 0 ≤ (K : ℝ) := K.val_nonneg
    have hT_pos : 0 < T := lt_of_lt_of_le ht₀ ht₀T
    have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
    have hC₀_nn : 0 ≤ C₀ := hC₀_pos.le
    let B : ℝ≥0 → Ω → ℝ := fun u ω ↦ W (r_nn + u) ω - W r_nn ω
    have hB_filt : IsFilteredPreBrownianReal (ℱ.comp (monotone_id.const_add r_nn)) B P :=
      hW.shift r_nn
    have hBs : ∀ s, Measurable (B s) := fun s ↦ (hW_meas (r_nn + s)).sub (hW_meas r_nn)
    have hB_cont : ∀ ω, Continuous (B · ω) := fun ω ↦
      ((hcont ω).comp (continuous_const.add continuous_id)).sub continuous_const
    have hB_0 : ∀ ω, B 0 ω = 0 := fun ω ↦ by simp [B]
    let y₀ : Ω → ℝ := fun ω ↦ x₀ + W r_nn ω
    have hy₀_ℱ : Measurable[ℱ r_nn] y₀ := (hW.adapted r_nn).const_add x₀
    have hy₀_meas : Measurable y₀ := hy₀_ℱ.mono (ℱ.le r_nn) le_rfl
    have hBs_mB : ∀ s, Measurable[MeasurableSpace.comap (fun ω u ↦ B u ω) inferInstance] (B s) :=
      fun s S hS ↦ ⟨(fun f : ℝ≥0 → ℝ ↦ f s) ⁻¹' S, measurable_pi_apply s hS, rfl⟩
    let Z : Ω → ℝ × ℝ := fun ω ↦
      (processRunningMax (fun u ω' ↦ B u ω' + (K : ℝ) * (u : ℝ)) δ_nn ω,
        B δ_nn ω + (K : ℝ) * (t / 2))
    have hZ_mB : Measurable[MeasurableSpace.comap (fun ω u ↦ B u ω) inferInstance] Z := by
      have h1 : Measurable[MeasurableSpace.comap (fun ω u ↦ B u ω) inferInstance]
          (processRunningMax (fun u ω' ↦ B u ω' + (K : ℝ) * (u : ℝ)) δ_nn) :=
        @measurable_processRunningMax Ω
          (MeasurableSpace.comap (fun ω u ↦ B u ω) inferInstance)
          (fun u ω' ↦ B u ω' + (K : ℝ) * (u : ℝ))
          (fun u ↦ (hBs_mB u).add_const _)
          (fun ω ↦ (hB_cont ω).add (continuous_const.mul NNReal.continuous_coe)) δ_nn
      have h2 : Measurable[MeasurableSpace.comap (fun ω u ↦ B u ω) inferInstance]
          (fun ω ↦ B δ_nn ω + (K : ℝ) * (t / 2)) :=
        (hBs_mB δ_nn).add_const _
      exact h1.prodMk h2
    have hZ_meas : Measurable Z :=
      (measurable_processRunningMax (fun u ↦ (hBs u).add_const _)
        (fun ω ↦ (hB_cont ω).add (continuous_const.mul NNReal.continuous_coe)) δ_nn).prodMk
        ((hBs δ_nn).add_const _)
    have hIndep_shift := hW.indep_shift r_nn
    have hIndepFun : IndepFun y₀ Z P :=
      (indep_of_indep_of_le_left (indep_of_indep_of_le_right hIndep_shift hy₀_ℱ.comap_le)
        hZ_mB.comap_le).symm
    have hmap_prod : P.map (fun ω ↦ (y₀ ω, Z ω)) = (P.map y₀).prod (P.map Z) :=
      hIndepFun.map_prod_eq_prod_map_map hy₀_meas.aemeasurable hZ_meas.aemeasurable
    have hC_step : Real.exp (K : ℝ) * (2 / (t / 2)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ +
          (Real.sqrt (2 * Real.pi * (t / 2)))⁻¹ * (1 + (K : ℝ) * (t / 2))) ≤ C₀ := by
      have h2_le : 2 / (t / 2) ≤ 2 / (t₀ / 2) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) (by linarith [ht.1])
      have hsq_le : (Real.sqrt (2 * Real.pi * (t / 2)))⁻¹ ≤
          (Real.sqrt (2 * Real.pi * (t₀ / 2)))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, ht.1]))
      have hK_le : 1 + (K : ℝ) * (t / 2) ≤ 1 + (K : ℝ) * (T / 2) := by
        have ht_half : t / 2 ≤ T / 2 := div_le_div_of_nonneg_right ht.2 zero_le_two
        linarith [mul_le_mul_of_nonneg_left ht_half hK_nn]
      refine mul_le_mul (mul_le_mul_of_nonneg_left h2_le (Real.exp_pos _).le)
        (add_le_add le_rfl (mul_le_mul hsq_le hK_le (by positivity) (by positivity)))
        (by positivity) (by positivity)
    let p_kill : ℝ → ℝ := movingBoundaryKilledDensity x₀ F W P t
    have hp_cont : ContinuousAt p_kill x :=
      hasDerivAt_movingBoundaryKilledDensity_space hW hF ht_pos hx_lt_right |>.continuousAt
    have h_rho_bd : ∀ ρ : ℝ, 0 < ρ → ρ < min (x - (F t - 1)) ((F t - x) / 2) →
        (∫ y in Ioo (x - ρ) (x + ρ), p_kill y) ≤ C₀ * (F t - (x - ρ)) * (2 * ρ) := by
      intro ρ hρ hρ_lt
      let a : ℝ := x - ρ
      let b : ℝ := x + ρ
      have ha_gt : F t - 1 < a := by linarith [hρ_lt.trans_le (min_le_left _ _)]
      have hb_lt : b < F t := by linarith [hρ_lt.trans_le (min_le_right _ _)]
      have hab : a < b := by dsimp [a, b]; linarith
      let v₁ : ℝ := F t - b
      let v₂ : ℝ := F t - a
      have hv₁ : 0 < v₁ := sub_pos.mpr hb_lt
      have hv₁₂ : v₁ < v₂ := by dsimp [v₁, v₂]; linarith
      have hv₂_lt1 : v₂ < 1 := by dsimp [v₂]; linarith
      have hv_len : v₂ - v₁ ≤ 1 := by dsimp [v₁, v₂, a, b]; linarith [hv₂_lt1, hv₁]
      let E : Set Ω :=
        {ω | (t_nn : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω ∧ x₀ + W t_nn ω ∈ Ioo a b}
      have hE_eq : P.real E = ∫ y in Ioo a b, p_kill y :=
        probReal_movingBoundary_survive_mem hW hcont h0 hF hx₀
          ((NNReal.coe_pos (r := t_nn)).mp ht_pos)
          measurableSet_Ioo (fun y hy ↦ hy.2.trans hb_lt)
      let C₁ : ℝ := F t + (K : ℝ) * (t / 2)
      let S : Set (ℝ × (ℝ × ℝ)) :=
        {p | p.1 ≤ C₁ ∧ p.2.1 ≤ C₁ - p.1 ∧ C₁ - v₂ < p.1 + p.2.2 ∧ p.1 + p.2.2 < C₁ - v₁}
      have hS_meas : MeasurableSet S :=
        (measurableSet_le measurable_fst measurable_const).inter
          ((measurableSet_le (measurable_fst.comp measurable_snd)
              (measurable_const.sub measurable_fst)).inter
            ((measurableSet_lt measurable_const
                (measurable_fst.add (measurable_snd.comp measurable_snd))).inter
              (measurableSet_lt (measurable_fst.add (measurable_snd.comp measurable_snd))
                measurable_const)))
      have hE_sub : E ⊆ (fun ω ↦ (y₀ ω, Z ω)) ⁻¹' S := by
        intro ω ⟨ht_le, hx_mem⟩
        have h_le_F : ∀ u : ℝ≥0, u ≤ δ_nn → x₀ + W (r_nn + u) ω ≤ F (t / 2 + (u : ℝ)) := by
          intro u hu
          have hru_le : ((r_nn + u : ℝ≥0) : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω :=
            le_trans (WithTop.coe_le_coe.mpr (hsum_nn ▸ add_le_add le_rfl hu)) ht_le
          by_contra hgt
          have hlt := movingBoundaryPassageTime_lt_of_gt (hcont ω) hF (h0 ω) hx₀ (not_le.mp hgt)
          exact (not_lt.mpr hru_le) hlt
        have hr_mem : t / 2 ∈ Set.Icc (0 : ℝ) T := ⟨hδ_pos.le, by linarith [ht.2]⟩
        have ht_mem : t ∈ Set.Icc (0 : ℝ) T := ⟨ht_pos.le, ht.2⟩
        have hy₀_le_F : y₀ ω ≤ F (t / 2) := by simpa [y₀] using h_le_F 0 bot_le
        have hlip_r := hF_lip.dist_le_mul (t / 2) hr_mem t ht_mem
        rw [Real.dist_eq, Real.dist_eq] at hlip_r
        have hFr_le : F (t / 2) ≤ C₁ := by
          have hsub : F (t / 2) - F t ≤ (K : ℝ) * |t / 2 - t| := (le_abs_self _).trans hlip_r
          have habs : |t / 2 - t| = t / 2 := by rw [abs_of_neg (by linarith)]; ring
          rw [habs] at hsub; dsimp [C₁]; linarith
        have hy₀_le : y₀ ω ≤ C₁ := hy₀_le_F.trans hFr_le
        have hZ1_le : (Z ω).1 ≤ C₁ - y₀ ω := by
          have hdrift_cont : Continuous (fun u : ℝ≥0 ↦ B u ω + (K : ℝ) * (u : ℝ)) :=
            (hB_cont ω).add (continuous_const.mul NNReal.continuous_coe)
          refine (processRunningMax_le_iff (X := fun u ω' ↦ B u ω' + (K : ℝ) * (u : ℝ))
            hdrift_cont δ_nn _).mpr ?_
          intro u hu
          have hu_le : (u : ℝ) ≤ t / 2 := NNReal.coe_le_coe.mpr hu.2
          have hru_mem : t / 2 + (u : ℝ) ∈ Set.Icc (0 : ℝ) T :=
            ⟨by linarith [NNReal.coe_nonneg u], by linarith [ht.2]⟩
          have hlip_u := hF_lip.dist_le_mul (t / 2 + (u : ℝ)) hru_mem t ht_mem
          rw [Real.dist_eq, Real.dist_eq] at hlip_u
          have hFru_le : F (t / 2 + (u : ℝ)) ≤ F t + (K : ℝ) * (t / 2 - (u : ℝ)) := by
            have hsub : F (t / 2 + (u : ℝ)) - F t ≤ (K : ℝ) * |t / 2 + (u : ℝ) - t| :=
              (le_abs_self _).trans hlip_u
            have habs : |t / 2 + (u : ℝ) - t| = t / 2 - (u : ℝ) := by
              rw [abs_of_nonpos (by linarith)]; ring
            rw [habs] at hsub; linarith
          have hBu_eq : B u ω + (K : ℝ) * (u : ℝ) =
              (x₀ + W (r_nn + u) ω) - y₀ ω + (K : ℝ) * (u : ℝ) := by
            dsimp only [B, y₀]; ring
          rw [hBu_eq]
          have h_bd := h_le_F u hu.2
          dsimp only [C₁]; linarith
        have hZ2_eq : y₀ ω + (Z ω).2 = x₀ + W t_nn ω + (K : ℝ) * (t / 2) := by
          dsimp only [Z, y₀, B]
          rw [hsum_nn]
          ring
        refine ⟨hy₀_le, hZ1_le, ?_, ?_⟩ <;> rw [hZ2_eq] <;> dsimp only [C₁, v₁, v₂] <;>
          linarith [hx_mem.1, hx_mem.2]
      have h_slice_le : ∀ y : ℝ, (P.map Z) (Prod.mk y ⁻¹' S) ≤
          ENNReal.ofReal (C₀ * v₂ * (v₂ - v₁)) := by
        intro y
        by_cases hy : y ≤ C₁
        · let M : ℝ := C₁ - y
          have hM : 0 ≤ M := sub_nonneg.mpr hy
          have hpre_eq : Z ⁻¹' (Prod.mk y ⁻¹' S) =
              {ω | processRunningMax (fun u ω' ↦ B u ω' + (K : ℝ) * (u : ℝ)) δ_nn ω ≤ M ∧
                B δ_nn ω + (K : ℝ) * (t / 2) ∈ Ioo (M - v₂) (M - v₁)} := by
            ext ω
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, M, Z, Set.mem_Ioo]
            exact ⟨fun h ↦ ⟨h.2.1, ⟨by linarith [h.2.2.1], by linarith [h.2.2.2]⟩⟩,
              fun h ↦ ⟨hy, h.1, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩⟩
          have hZ_meas_pre : MeasurableSet (Prod.mk y ⁻¹' S) := measurable_prodMk_left hS_meas
          rw [Measure.map_apply hZ_meas hZ_meas_pre, hpre_eq, ← ofReal_measureReal]
          refine ENNReal.ofReal_le_ofReal ?_
          have hprob := probReal_processRunningMax_add_drift_le_and_mem_Ioo_le hB_filt hB_cont hB_0
            hδ_pos hK_nn hM hv₁ hv₁₂ hv_len
          have hcoef : Real.exp (K : ℝ) * (2 / (t / 2)) *
              ((Real.sqrt (2 * Real.pi))⁻¹ +
                (Real.sqrt (2 * Real.pi * (t / 2)))⁻¹ * (v₂ + (K : ℝ) * (t / 2))) *
              v₂ * (v₂ - v₁) ≤ C₀ * v₂ * (v₂ - v₁) := by
            have h_inner : Real.exp (K : ℝ) * (2 / (t / 2)) *
                ((Real.sqrt (2 * Real.pi))⁻¹ +
                  (Real.sqrt (2 * Real.pi * (t / 2)))⁻¹ * (v₂ + (K : ℝ) * (t / 2))) ≤ C₀ := by
              refine le_trans ?_ hC_step
              refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (add_le_add hv₂_lt1.le le_rfl) (by positivity))) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h_inner (hv₁.trans hv₁₂).le) (sub_pos.mpr hv₁₂).le
          exact hprob.trans hcoef
        · have hempty : Prod.mk y ⁻¹' S = ∅ := by
            ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro hy_le; exact False.elim (hy hy_le)
          rw [hempty, measure_empty]
          exact bot_le
      have h_prod_le : ((P.map y₀).prod (P.map Z)) S ≤ ENNReal.ofReal (C₀ * v₂ * (v₂ - v₁)) := by
        rw [Measure.prod_apply hS_meas]
        have : IsProbabilityMeasure (P.map y₀) := isProbabilityMeasure_iff.mpr (by
          rw [Measure.map_apply hy₀_meas MeasurableSet.univ]; simp)
        calc ∫⁻ y, (P.map Z) (Prod.mk y ⁻¹' S) ∂(P.map y₀)
            ≤ ∫⁻ _, ENNReal.ofReal (C₀ * v₂ * (v₂ - v₁)) ∂(P.map y₀) :=
              lintegral_mono h_slice_le
          _ = ENNReal.ofReal (C₀ * v₂ * (v₂ - v₁)) := by simp
      have hPE_le : P E ≤ ENNReal.ofReal (C₀ * v₂ * (v₂ - v₁)) := by
        have h1 : P E ≤ P ((fun ω ↦ (y₀ ω, Z ω)) ⁻¹' S) := measure_mono hE_sub
        rw [← Measure.map_apply (hy₀_meas.prodMk hZ_meas) hS_meas, hmap_prod] at h1
        exact h1.trans h_prod_le
      have hPE_real : P.real E ≤ C₀ * v₂ * (v₂ - v₁) := by
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPE_le
        have hnonneg : 0 ≤ C₀ * v₂ * (v₂ - v₁) :=
          mul_nonneg (mul_nonneg hC₀_nn (hv₁.trans hv₁₂).le) (sub_pos.mpr hv₁₂).le
        rwa [ENNReal.toReal_ofReal hnonneg] at hto
      rw [← hE_eq]
      simpa [v₁, v₂, a, b, show (x + ρ) - (x - ρ) = 2 * ρ by ring] using hPE_real
    have hp_le_C₀ : p_kill x ≤ C₀ * (F t - x) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hp_cont (ε / 2) (half_pos hε)
      let ρ : ℝ := min (min (x - (F t - 1)) ((F t - x) / 2))
        (min (δ₁ / 2) ((ε / 2) / (C₀ + 1))) / 2
      have hρ_pos : 0 < ρ := by
        have h1 : 0 < x - (F t - 1) := sub_pos.mpr hx_lt_left
        have h2 : 0 < (F t - x) / 2 := half_pos (sub_pos.mpr hx_lt_right)
        have h3 : 0 < δ₁ / 2 := half_pos hδ₁
        have h4 : 0 < (ε / 2) / (C₀ + 1) := by positivity
        positivity
      have hρ_lt1 : ρ < min (x - (F t - 1)) ((F t - x) / 2) := by
        have hle : ρ ≤ min (x - (F t - 1)) ((F t - x) / 2) / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
        have h1 : 0 < x - (F t - 1) := sub_pos.mpr hx_lt_left
        have h2 : 0 < (F t - x) / 2 := half_pos (sub_pos.mpr hx_lt_right)
        linarith
      have hρ_lt_δ₁ : ρ < δ₁ := by
        have hle : ρ ≤ (δ₁ / 2) / 2 :=
          div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) zero_le_two
        linarith
      have hρ_le_ε : C₀ * ρ ≤ ε / 2 := by
        have hle : ρ ≤ ((ε / 2) / (C₀ + 1)) :=
          (div_le_self (by positivity) (by norm_num)).trans
            ((min_le_right _ _).trans (min_le_right _ _))
        calc C₀ * ρ ≤ (C₀ + 1) * ρ := by nlinarith
          _ ≤ (C₀ + 1) * ((ε / 2) / (C₀ + 1)) := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = ε / 2 := by field_simp [show C₀ + 1 ≠ 0 by positivity]
      have h_low : (p_kill x - ε / 2) * (2 * ρ) ≤ ∫ y in Ioo (x - ρ) (x + ρ), p_kill y := by
        have h_mono : ∫ _ in Ioo (x - ρ) (x + ρ), (p_kill x - ε / 2) ≤
            ∫ y in Ioo (x - ρ) (x + ρ), p_kill y := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
            measurableSet_Ioo fun y hy ↦ ?_
          · exact (integrable_movingBoundaryKilledDensity hW (x₀ := x₀) hF
              ((NNReal.coe_pos (r := t_nn)).mp ht_pos)).1.integrableOn
          · have hdist : dist y x < δ₁ := by
              rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
            linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hball hdist)).1]
        simpa [setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioo_of_le (by linarith : x - ρ ≤ x + ρ),
          show x + ρ - (x - ρ) = 2 * ρ by ring, mul_comm] using h_mono
      have h_up := h_rho_bd ρ hρ_pos hρ_lt1
      have h_div : p_kill x - ε / 2 ≤ C₀ * (F t - (x - ρ)) := by
        have hmul : (p_kill x - ε / 2) * (2 * ρ) ≤ (C₀ * (F t - (x - ρ))) * (2 * ρ) :=
          h_low.trans h_up
        exact le_of_mul_le_mul_right hmul (by linarith)
      have h_eq_add : C₀ * (F t - (x - ρ)) = C₀ * (F t - x) + C₀ * ρ := by ring
      linarith
    exact hp_le_C₀.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sub_nonneg.mpr hx_lt_right.le))

/-- **Extended joint continuity up to the moving boundary**: the zero-extended killed transition
density `fun (t, x) ↦ if x < F t then movingBoundaryKilledDensity x₀ F W P t x else 0` is jointly
continuous on `{p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 T ∧ p.2 ≤ F p.1}` whenever `F` is continuous and
`K`-Lipschitz on `Icc 0 T`. -/
theorem continuousOn_movingBoundaryKilledDensity_ext
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {T : ℝ} {K : ℝ≥0} (hT : 0 < T) (hF_lip : LipschitzOnWith K F (Set.Icc 0 T)) :
    ContinuousOn
      (Function.uncurry fun t x ↦
        if x < F t then movingBoundaryKilledDensity x₀ F W P t x else 0)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1} := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1}
  intro p₀ hp₀
  rcases lt_or_eq_of_le hp₀.2 with hp_lt | hp_eq
  · let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ q.2 < F q.1}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_snd (hF.comp continuous_fst))
    have hp₀_U : p₀ ∈ U := ⟨hp₀.1.1, hp_lt⟩
    have hca : ContinuousAt (Function.uncurry (movingBoundaryKilledDensity x₀ F W P)) p₀ :=
      (continuousOn_movingBoundaryKilledDensity hW (x₀ := x₀) hF).continuousAt
        (hU_open.mem_nhds hp₀_U)
    have hcongr : Function.uncurry (movingBoundaryKilledDensity x₀ F W P) =ᶠ[𝓝 p₀]
        Function.uncurry (fun t x ↦
          if x < F t then movingBoundaryKilledDensity x₀ F W P t x else 0) := by
      filter_upwards [hU_open.mem_nhds hp₀_U] with q hq
      change movingBoundaryKilledDensity x₀ F W P q.1 q.2 =
        if q.2 < F q.1 then movingBoundaryKilledDensity x₀ F W P q.1 q.2 else 0
      simp only [hq.2, ↓reduceIte]
    exact (hca.congr hcongr).continuousWithinAt
  · have hpExt_0 :
        Function.uncurry (fun t x ↦
          if x < F t then movingBoundaryKilledDensity x₀ F W P t x else 0) p₀ = 0 := by
      change (if p₀.2 < F p₀.1 then movingBoundaryKilledDensity x₀ F W P p₀.1 p₀.2 else 0) = 0
      simp only [hp_eq, lt_irrefl, ↓reduceIte]
    let t₀ : ℝ := p₀.1 / 2
    have ht₀ : 0 < t₀ := half_pos hp₀.1.1
    have ht₀T : t₀ ≤ T := by dsimp [t₀]; linarith [hp₀.1.2]
    obtain ⟨C, hC_nn, hC_bd⟩ :=
      movingBoundaryKilledDensity_le_of_lipschitzOn hW hcont h0 hF hx₀ ht₀ ht₀T hF_lip
    rw [ContinuousWithinAt, hpExt_0, tendsto_zero_iff_norm_tendsto_zero]
    have h_diff_tend : Tendsto (fun q : ℝ × ℝ ↦ C * (F q.1 - q.2)) (𝓝[S] p₀) (𝓝 0) := by
      have hca : ContinuousAt (fun q : ℝ × ℝ ↦ C * (F q.1 - q.2)) p₀ :=
        continuousAt_const.mul ((hF.continuousAt.comp continuousAt_fst).sub continuousAt_snd)
      simpa [hp_eq] using hca.continuousWithinAt.tendsto
    refine squeeze_zero' ?_ ?_ h_diff_tend
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · have h1 : ∀ᶠ q in 𝓝[S] p₀, t₀ < q.1 :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds
          (by dsimp [t₀]; linarith [hp₀.1.1]))
      have h2 : ∀ᶠ q in 𝓝[S] p₀, F q.1 - q.2 < 1 := by
        have hopen : IsOpen {q : ℝ × ℝ | F q.1 - q.2 < 1} :=
          isOpen_lt ((hF.comp continuous_fst).sub continuous_snd) continuous_const
        exact nhdsWithin_le_nhds (hopen.mem_nhds (by simp [hp_eq]))
      filter_upwards [eventually_mem_nhdsWithin, h1, h2] with q hqS hqt hqgap
      change |(if q.2 < F q.1 then movingBoundaryKilledDensity x₀ F W P q.1 q.2 else 0)| ≤
        C * (F q.1 - q.2)
      by_cases hq_lt : q.2 < F q.1
      · have hq_nn : 0 ≤ movingBoundaryKilledDensity x₀ F W P q.1 q.2 := by
          let qnn : ℝ≥0 := ⟨q.1, hqS.1.1.le⟩
          have hqnn_pos : 0 < qnn := (NNReal.coe_pos (r := qnn)).mp hqS.1.1
          exact movingBoundaryKilledDensity_nonneg hW hcont h0 hF hx₀ hqnn_pos q.2
        have hq_le := hC_bd q.1 ⟨hqt.le, hqS.1.2⟩ q.2 ⟨by linarith, hq_lt⟩
        simp only [hq_lt, ↓reduceIte, abs_of_nonneg hq_nn]
        exact hq_le
      · have hq_eq : q.2 = F q.1 := le_antisymm hqS.2 (not_lt.mp hq_lt)
        rw [ite_eq_right hq_lt, abs_zero, hq_eq, sub_self, mul_zero]

end LipschitzBoundaryVanishing

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.tendsto_movingBoundaryKilledDensity_sub_brownianHeatKernel_zero`. -/
alias tendsto_movingBoundaryKilledDensity_sub_brownianHeatKernel_zero :=
  ProbabilityTheory.tendsto_movingBoundaryKilledDensity_sub_brownianHeatKernel_zero

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.tendsto_movingBoundaryKilledDensity_far_left`. -/
alias tendsto_movingBoundaryKilledDensity_far_left :=
  ProbabilityTheory.tendsto_movingBoundaryKilledDensity_far_left

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.movingBoundaryKilledDensity_le_of_lipschitzOn`. -/
alias movingBoundaryKilledDensity_le_of_lipschitzOn :=
  ProbabilityTheory.movingBoundaryKilledDensity_le_of_lipschitzOn

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.continuousOn_movingBoundaryKilledDensity_ext`. -/
alias continuousOn_movingBoundaryKilledDensity_ext :=
  ProbabilityTheory.continuousOn_movingBoundaryKilledDensity_ext

end TauCeti.Probability.IsFilteredPreBrownianReal

end
