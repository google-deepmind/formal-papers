module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMoments

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Shifted Dyadic Cell Approximations and Quantization for Walsh BDG

Provides the deterministic shifted dyadic cell-averaging operator `shiftAvgDet`, its $L^2$
contraction and $L^2$ convergence on $(0, T] \times \mathbb{R}$, truncated finite-range
quantization `truncQuantize`, and $\mathcal{F}_t$-adaptedness of cell integrals of predictable
Walsh integrands.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Quantization and Adaptedness of Cell Integrals -/

section QuantizationAndCellAdaptedness

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}

/-- Truncated dyadic quantization towards $0$ with finite range, satisfying $|q_M(y)| \le |y|$. -/
noncomputable def truncQuantize (M : ℕ) (y : ℝ) : ℝ :=
  if 0 ≤ y then min (M : ℝ) ((Int.floor ((M + 1 : ℝ) * y) : ℝ) / (M + 1 : ℝ))
  else -min (M : ℝ) ((Int.floor ((M + 1 : ℝ) * (-y)) : ℝ) / (M + 1 : ℝ))

lemma abs_truncQuantize_le (M : ℕ) (y : ℝ) : |truncQuantize M y| ≤ |y| := by
  have hM1 : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hpos : ∀ u : ℝ, 0 ≤ u →
      0 ≤ min (M : ℝ) ((Int.floor ((M + 1 : ℝ) * u) : ℝ) / (M + 1 : ℝ)) ∧
      min (M : ℝ) ((Int.floor ((M + 1 : ℝ) * u) : ℝ) / (M + 1 : ℝ)) ≤ u := fun u hu ↦ by
    refine ⟨le_min (Nat.cast_nonneg M) (div_nonneg
      (by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hM1.le hu)) hM1.le), ?_⟩
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ hM1]
    exact (Int.floor_le _).trans_eq (mul_comm _ _)
  dsimp only [truncQuantize]
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy, abs_of_nonneg (hpos y hy).1, abs_of_nonneg hy]
    exact (hpos y hy).2
  · have hny : 0 ≤ -y := by linarith
    rw [ite_eq_right hy, abs_neg, abs_of_nonneg (hpos (-y) hny).1, abs_of_neg (lt_of_not_ge hy)]
    exact (hpos (-y) hny).2

lemma measurable_truncQuantize (M : ℕ) : Measurable (truncQuantize M) := by
  have h1 : Measurable (fun y : ℝ ↦
      min (M : ℝ) ((Int.floor ((M + 1 : ℝ) * y) : ℝ) / (M + 1 : ℝ))) :=
    measurable_const.min ((measurable_from_top.comp
      ((Monotone.measurable fun _ _ h ↦ Int.floor_mono h).comp
        (measurable_const.mul measurable_id))).div measurable_const)
  have h2 : Measurable (fun y : ℝ ↦
      -min (M : ℝ) ((Int.floor ((M + 1 : ℝ) * (-y)) : ℝ) / (M + 1 : ℝ))) :=
    (h1.comp measurable_neg).neg
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) h1 h2

lemma truncQuantize_mem_finset (M : ℕ) :
    ∃ S : Finset ℝ, ∀ y : ℝ, truncQuantize M y ∈ S := by
  classical
  let A : Finset ℝ := (Finset.range (M * (M + 1) + 1)).image fun k : ℕ ↦ (k : ℝ) / (M + 1 : ℝ)
  refine ⟨insert (M : ℝ) (insert (-(M : ℝ)) (A ∪ A.image Neg.neg)), fun y ↦ ?_⟩
  have hpos : ∀ u : ℝ, 0 ≤ u →
      min (M : ℝ) ((Int.floor ((M + 1 : ℝ) * u) : ℝ) / (M + 1 : ℝ)) ∈ insert (M : ℝ) A := by
    intro u hu
    have hM1 : (0 : ℝ) < (M + 1 : ℝ) := by positivity
    by_cases hle : (M : ℝ) ≤ (Int.floor ((M + 1 : ℝ) * u) : ℝ) / (M + 1 : ℝ)
    · rw [min_eq_left hle]; exact Finset.mem_insert_self _ _
    · rw [min_eq_right (le_of_not_ge hle)]
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
      have hfl_nn : 0 ≤ Int.floor ((M + 1 : ℝ) * u) := Int.floor_nonneg.mpr (by positivity)
      let k : ℕ := (Int.floor ((M + 1 : ℝ) * u)).toNat
      have hk_eq : (k : ℝ) = (Int.floor ((M + 1 : ℝ) * u) : ℝ) := by
        dsimp only [k]; rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nn]
      have hk_lt : (k : ℝ) < (M : ℝ) * (M + 1 : ℝ) := by
        rw [hk_eq]; have hlt := lt_of_not_ge hle; rwa [div_lt_iff₀ hM1] at hlt
      have hk_nat : k < M * (M + 1) + 1 := by
        have hcast : ((k : ℕ) : ℝ) < ((M * (M + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.cast_lt.mp hcast
      exact ⟨k, Finset.mem_range.mpr hk_nat, by rw [hk_eq]⟩
  dsimp only [truncQuantize]
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy]
    rcases Finset.mem_insert.mp (hpos y hy) with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  · rw [ite_eq_right hy]
    rcases Finset.mem_insert.mp (hpos (-y) (by linarith)) with h | h
    · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩)))

lemma tendsto_truncQuantize (y : ℝ) :
    Tendsto (fun M ↦ truncQuantize M y) atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt |y|
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ε⁻¹
  refine ⟨max N₁ N₂, fun M hM ↦ ?_⟩
  have hM1 : |y| < (M : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr ((le_max_left _ _).trans hM))
  have hM2 : ε⁻¹ < (M : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr ((le_max_right _ _).trans hM))
  have hMp : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hstep : (1 : ℝ) / (M + 1 : ℝ) < ε := by
    rw [div_lt_iff₀ hMp]; have h1 := (inv_lt_iff_one_lt_mul₀ hε).mp hM2; nlinarith
  have hpos_err : ∀ u : ℝ, 0 ≤ u → u < (M : ℝ) →
      |min (M : ℝ) ((Int.floor ((M + 1 : ℝ) * u) : ℝ) / (M + 1 : ℝ)) - u| < ε := by
    intro u hu huM
    have hle : (Int.floor ((M + 1 : ℝ) * u) : ℝ) / (M + 1 : ℝ) ≤ u := by
      rw [div_le_iff₀ hMp]; exact (Int.floor_le _).trans_eq (mul_comm _ _)
    rw [min_eq_right (hle.trans huM.le), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hgt : (M + 1 : ℝ) * u - 1 < (Int.floor ((M + 1 : ℝ) * u) : ℝ) := Int.sub_one_lt_floor _
    have hsub : u - (Int.floor ((M + 1 : ℝ) * u) : ℝ) / (M + 1 : ℝ) < 1 / (M + 1 : ℝ) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hMp]; linarith
    exact hsub.trans hstep
  rw [Real.dist_eq]; dsimp only [truncQuantize]
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy]; exact hpos_err y hy (by rwa [abs_of_nonneg hy] at hM1)
  · rw [ite_eq_right hy]
    have hrew : -min (M : ℝ) ((Int.floor ((M + 1 : ℝ) * (-y)) : ℝ) / (M + 1 : ℝ)) - y =
        -(min (M : ℝ) ((Int.floor ((M + 1 : ℝ) * (-y)) : ℝ) / (M + 1 : ℝ)) - (-y)) := by ring
    rw [hrew, abs_neg]
    exact hpos_err (-y) (by linarith) (by rwa [abs_of_neg (lt_of_not_ge hy)] at hM1)

lemma exists_quantize_approx_L2 {Y : Ω → ℝ} (hYm : Measurable Y)
    (hY2 : MemLp Y 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∫ om, (truncQuantize M (Y om) - Y om) ^ 2 ∂μ ≤ ε := by
  have htend : Tendsto (fun M ↦ ∫ om, (truncQuantize M (Y om) - Y om) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hlim : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂μ := by simp
    rw [hlim]
    refine tendsto_integral_of_dominated_convergence (fun om ↦ 4 * Y om ^ 2)
      (fun M ↦
        (((measurable_truncQuantize M).comp hYm).sub hYm |>.pow_const 2).aestronglyMeasurable)
      (hY2.integrable_sq.const_mul 4) (fun M ↦ .of_forall fun om ↦ ?_) (.of_forall fun om ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsub : |truncQuantize M (Y om) - Y om| ≤ 2 * |Y om| := by
        calc |truncQuantize M (Y om) - Y om|
            ≤ |truncQuantize M (Y om)| + |Y om| := abs_sub _ _
          _ ≤ |Y om| + |Y om| := add_le_add (abs_truncQuantize_le M (Y om)) le_rfl
          _ = 2 * |Y om| := by ring
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hsub 2
      rw [sq_abs, mul_pow, sq_abs] at hsq; linarith
    · have h1 := (tendsto_truncQuantize (Y om)).sub_const (Y om)
      simpa using h1.pow 2
  have hev := (Metric.tendsto_atTop.mp htend) ε hε
  obtain ⟨M, hM⟩ := hev
  refine ⟨M, ?_⟩
  have hlt := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
  exact hlt.le

/-- Cell integrals of a predictable Walsh integrand over $(a, b] \times (c, d]$ with $b \le t$ are
a.e. $\mathcal{F}_t$-measurable. -/
lemma adapted_setIntegral_of_predictable [IsProbabilityMeasure μ]
    {a b c d t : ℝ} (ha : 0 ≤ a) (hbt : b ≤ t)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧
      (fun om ↦ ∫ z in Ioc a b ×ˢ Ioc c d, H z om ∂posHalfLineSpaceTimeMeasure) =ᵐ[μ] Y := by
  let ν := posHalfLineSpaceTimeMeasure
  let B : Set (ℝ × ℝ) := Ioc a b ×ˢ Ioc c d
  have hB_meas : MeasurableSet B := measurableSet_Ioc.prod measurableSet_Ioc
  have hB_fin : ν B ≠ ∞ := by
    dsimp only [ν, B]; rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc a b ⊆ Ioi 0 from fun x hx ↦ lt_of_le_of_lt ha hx.1),
      Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h1B_ν : MemLp (B.indicator fun _ : ℝ × ℝ ↦ (1 : ℝ)) 2 ν :=
    memLp_indicator_const 2 hB_meas.nullMeasurableSet 1 (Or.inr hB_fin)
  have h1B_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) p.1) 2 (ν.prod μ) :=
    h1B_ν.comp_fst μ
  have hL_int : ∀ u : Lp ℝ 2 (ν.prod μ),
      Integrable (fun p : (ℝ × ℝ) × Ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) p.1 * u p) (ν.prod μ) :=
    fun u ↦ h1B_lp.integrable_mul (Lp.memLp u)
  let Lfun : Lp ℝ 2 (ν.prod μ) → Lp ℝ 1 μ := fun u ↦
    (memLp_one_iff_integrable.mpr (hL_int u).integral_prod_right).toLp
      (fun om ↦ ∫ z, B.indicator (fun _ ↦ (1 : ℝ)) z * u (z, om) ∂ν)
  have hL_coe : ∀ u : Lp ℝ 2 (ν.prod μ), (Lfun u : Ω → ℝ) =ᵐ[μ]
      fun om ↦ ∫ z in B, (u : (ℝ × ℝ) × Ω → ℝ) (z, om) ∂ν := fun u ↦ by
    filter_upwards [(memLp_one_iff_integrable.mpr (hL_int u).integral_prod_right).coeFn_toLp]
      with om hom
    rw [hom, ← integral_indicator hB_meas]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ B <;> simp [hz]
  have hae_right : ∀ {R : (ℝ × ℝ) × Ω → Prop}, (∀ᵐ p ∂(ν.prod μ), R p) →
      ∀ᵐ om ∂μ, ∀ᵐ z ∂ν, R (z, om) := fun h ↦
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving.ae h)
  have hL_add : ∀ u v, Lfun (u + v) = Lfun u + Lfun v := fun u v ↦ by
    refine Lp.ext ?_
    filter_upwards [hL_coe (u + v), hL_coe u, hL_coe v, Lp.coeFn_add (Lfun u) (Lfun v),
      hae_right (Lp.coeFn_add u v), (hL_int u).prod_left_ae, (hL_int v).prod_left_ae]
      with om h1 h2 h3 h4 hadd hi1 hi2
    rw [h1, h4, Pi.add_apply, h2, h3]
    have hi1' : IntegrableOn (fun z ↦ (u : (ℝ × ℝ) × Ω → ℝ) (z, om)) B ν := by
      rw [← integrable_indicator_iff hB_meas]
      exact hi1.congr (.of_forall fun z ↦ by by_cases hz : z ∈ B <;> simp [hz])
    have hi2' : IntegrableOn (fun z ↦ (v : (ℝ × ℝ) × Ω → ℝ) (z, om)) B ν := by
      rw [← integrable_indicator_iff hB_meas]
      exact hi2.congr (.of_forall fun z ↦ by by_cases hz : z ∈ B <;> simp [hz])
    rw [← integral_add hi1' hi2']
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hadd] with z hz
    rw [hz, Pi.add_apply]
  have hL_smul : ∀ (c : ℝ) u, Lfun (c • u) = c • Lfun u := fun c u ↦ by
    refine Lp.ext ?_
    filter_upwards [hL_coe (c • u), hL_coe u, Lp.coeFn_smul c (Lfun u),
      hae_right (Lp.coeFn_smul c u)] with om h1 h2 hs hsm
    rw [h1, hs, Pi.smul_apply, h2, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hsm] with z hz
    rw [hz, Pi.smul_apply, smul_eq_mul]
  let Llin : Lp ℝ 2 (ν.prod μ) →ₗ[ℝ] Lp ℝ 1 μ :=
    { toFun := Lfun, map_add' := hL_add, map_smul' := hL_smul }
  have hL_bound : ∀ u : Lp ℝ 2 (ν.prod μ), ‖Llin u‖ ≤ ‖h1B_lp.toLp _‖ * ‖u‖ := fun u ↦ by
    have hnorm1 : ‖Llin u‖ = ∫ om, ‖(Lfun u : Ω → ℝ) om‖ ∂μ := L1.norm_eq_integral_norm _
    rw [hnorm1]
    have hle1 : ∫ om, ‖(Lfun u : Ω → ℝ) om‖ ∂μ ≤
        ∫ om, ∫ z, |B.indicator (fun _ ↦ (1 : ℝ)) z * u (z, om)| ∂ν ∂μ := by
      have hcoe := (memLp_one_iff_integrable.mpr (hL_int u).integral_prod_right).coeFn_toLp
      have hcongr : ∫ om, ‖(Lfun u : Ω → ℝ) om‖ ∂μ =
          ∫ om, |∫ z, B.indicator (fun _ ↦ (1 : ℝ)) z * u (z, om) ∂ν| ∂μ :=
        integral_congr_ae (hcoe.mono fun om hom ↦ by dsimp only [Lfun]; rw [hom, Real.norm_eq_abs])
      rw [hcongr]
      refine integral_mono ((hL_int u).integral_prod_right.abs)
        ((hL_int u).norm.integral_prod_right.congr (.of_forall fun om ↦ by
          simp_rw [Real.norm_eq_abs])) fun om ↦ ?_
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun z ↦ B.indicator (fun _ ↦ (1 : ℝ)) z * u (z, om))
    have hprod_eq : ∫ om, ∫ z, |B.indicator (fun _ ↦ (1 : ℝ)) z * u (z, om)| ∂ν ∂μ =
        ∫ p, |B.indicator (fun _ ↦ (1 : ℝ)) p.1| * |u p| ∂(ν.prod μ) := by
      rw [← integral_prod_symm _ (hL_int u).abs]
      refine integral_congr_ae (.of_forall fun p ↦ abs_mul _ _)
    have hcs : ∫ p, |B.indicator (fun _ ↦ (1 : ℝ)) p.1| * |u p| ∂(ν.prod μ) ≤
        ‖h1B_lp.toLp _‖ * ‖u‖ := by
      let f_abs : Lp ℝ 2 (ν.prod μ) := h1B_lp.norm.toLp _
      let u_abs : Lp ℝ 2 (ν.prod μ) := (Lp.memLp u).norm.toLp _
      have hinn : ∫ p, |B.indicator (fun _ ↦ (1 : ℝ)) p.1| * |u p| ∂(ν.prod μ) =
          inner ℝ f_abs u_abs := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h1B_lp.norm.coeFn_toLp, (Lp.memLp u).norm.coeFn_toLp] with p h1 h2
        rw [h1, h2]; simp [Real.norm_eq_abs, mul_comm]
      have hf_norm : ‖f_abs‖ = ‖h1B_lp.toLp _‖ := by
        dsimp only [f_abs]
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h1B_lp.norm.coeFn_toLp,
          eLpNorm_congr_ae h1B_lp.coeFn_toLp,
          eLpNorm_norm (fun p : (ℝ × ℝ) × Ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) p.1)
            h1B_lp.aestronglyMeasurable]
      have hu_norm : ‖u_abs‖ = ‖u‖ := by
        dsimp only [u_abs]
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp u).norm.coeFn_toLp,
          eLpNorm_norm (u : (ℝ × ℝ) × Ω → ℝ) (Lp.memLp u).aestronglyMeasurable]
      rw [hinn, ← hf_norm, ← hu_norm]
      exact (le_abs_self _).trans (abs_real_inner_le_norm f_abs u_abs)
    exact (hle1.trans_eq hprod_eq).trans hcs
  let L : Lp ℝ 2 (ν.prod μ) →L[ℝ] Lp ℝ 1 μ := Llin.mkContinuous ‖h1B_lp.toLp _‖ hL_bound
  -- Closed submodule A_t of L¹(μ) with F_t-measurable representatives
  let A_t : Set (Lp ℝ 1 μ) := {w | ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ (w : Ω → ℝ) =ᵐ[μ] Y}
  have hAt_closed : IsClosed A_t := isClosed_aeMeasurable_Lp (m := ℱ t) (p := 1)
  let hAt_sub : Submodule ℝ (Lp ℝ 1 μ) :=
    { carrier := A_t
      zero_mem' := ⟨0, measurable_const, Lp.coeFn_zero ℝ 1 μ⟩
      add_mem' := fun {u v} ⟨Y₁, h1m, h1e⟩ ⟨Y₂, h2m, h2e⟩ ↦
        ⟨Y₁ + Y₂, h1m.add h2m, by
          filter_upwards [Lp.coeFn_add u v, h1e, h2e] with om ha h1 h2
          rw [ha, Pi.add_apply, h1, h2]; rfl⟩
      smul_mem' := fun c {u} ⟨Y, hYm, hYe⟩ ↦
        ⟨c • Y, hYm.const_smul c, by
          filter_upwards [Lp.coeFn_smul c u, hYe] with om hs h1
          rw [hs, Pi.smul_apply, h1]; rfl⟩ }
  let K : Submodule ℝ (Lp ℝ 2 (ν.prod μ)) := hAt_sub.comap L.toLinearMap
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 (ν.prod μ))) := hAt_closed.preimage L.continuous
  have hgen :
      {u : Lp ℝ 2 (ν.prod μ) |
        (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 ν)
          (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (ν.prod μ)),
          (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
        ∃ (a' b' : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
          (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
            if a' < p.1.1 ∧ p.1.1 ≤ b' then φ p.1.2 * Y p.2 else 0) 2 (ν.prod μ)),
          0 ≤ a' ∧ a' ≤ b' ∧ b' ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧
            Measurable[ℱ a'] Y ∧ MemLp Y ⊤ μ ∧ u = h_lp.toLp _} ⊆
      (K : Set (Lp ℝ 2 (ν.prod μ))) := by
    rintro u (⟨ψ, _, h_lp, _, rfl⟩ | ⟨a', b', φ, Y, h_lp, _, _, _, _, hYm, _, rfl⟩)
    · refine ⟨fun _ ↦ ∫ z in B, ψ z ∂ν, measurable_const, ?_⟩
      filter_upwards [hL_coe (h_lp.toLp _), hae_right h_lp.coeFn_toLp] with om h1 h2
      change (Lfun (h_lp.toLp _) : Ω → ℝ) om = _
      rw [h1]; exact integral_congr_ae (ae_restrict_of_ae h2)
    · let c_val : ℝ := ∫ z in B, (if a' < z.1 ∧ z.1 ≤ b' then φ z.2 else 0) ∂ν
      by_cases hba : b ≤ a'
      · refine ⟨0, measurable_const, ?_⟩
        filter_upwards [hL_coe (h_lp.toLp _), hae_right h_lp.coeFn_toLp] with om h1 h2
        change (Lfun (h_lp.toLp _) : Ω → ℝ) om = _
        rw [h1]
        have hzero : ∀ᵐ z ∂(ν.restrict B), (h_lp.toLp _ : (ℝ × ℝ) × Ω → ℝ) (z, om) = 0 := by
          filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem hB_meas] with z hz hBmem
          rw [hz]; exact ite_eq_right fun h ↦ by linarith [hBmem.1.2, h.1]
        rw [integral_congr_ae hzero, integral_zero]; rfl
      · have hat : a' ≤ t := le_trans (le_of_not_ge hba) hbt
        refine ⟨fun om ↦ c_val * Y om, measurable_const.mul (hYm.mono (ℱ.mono hat) le_rfl), ?_⟩
        filter_upwards [hL_coe (h_lp.toLp _), hae_right h_lp.coeFn_toLp] with om h1 h2
        change (Lfun (h_lp.toLp _) : Ω → ℝ) om = _
        rw [h1, ← integral_mul_const]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae h2] with z hz
        rw [hz]; by_cases hcond : a' < z.1 ∧ z.1 ≤ b' <;> simp [hcond]
  have hsub : lineWalshPredictableSubspace μ ℱ T ≤ K := by
    rw [lineWalshPredictableSubspace_def]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen) hK_closed
  rcases hH with ⟨hH_lp, hH_mem⟩
  obtain ⟨Y, hYm, hYe⟩ := hsub hH_mem
  refine ⟨Y, hYm, ?_⟩
  filter_upwards [hL_coe (hH_lp.toLp (Function.uncurry H)), hYe,
    hae_right hH_lp.coeFn_toLp] with om h1 h2 h3
  rw [← h2]; change _ = (Lfun (hH_lp.toLp (Function.uncurry H)) : Ω → ℝ) om; rw [h1]
  exact integral_congr_ae (ae_restrict_of_ae (h3.mono fun z hz ↦ hz.symm))

end QuantizationAndCellAdaptedness

/-! ### 2. Shifted Dyadic Cell-Average Contraction and $L^2$ Convergence -/

section ShiftedDyadicCells

/-- Time mesh step $\Delta t_n = T / (n + 2)$ for shifted cell approximation. -/
noncomputable def bdgDt (T : ℝ) (n : ℕ) : ℝ := T / (n + 2 : ℝ)

/-- Spatial mesh step $\Delta x_n = 1 / (n + 2)$ for shifted cell approximation. -/
noncomputable def bdgDx (n : ℕ) : ℝ := (1 : ℝ) / (n + 2 : ℝ)

/-- $k$-th temporal grid point $k \Delta t_n$. -/
noncomputable def bdgTPt (T : ℝ) (n k : ℕ) : ℝ := (k : ℝ) * bdgDt T n

/-- $j$-th spatial grid point $-(n + 2) + j \Delta x_n$. -/
noncomputable def bdgXPt (n j : ℕ) : ℝ := -((n + 2 : ℕ) : ℝ) + (j : ℝ) * bdgDx n

/-- Number of spatial cells $2 (n + 2)^2$ covering $[-(n + 2), n + 2]$. -/
def bdgSpaceCount (n : ℕ) : ℕ := 2 * (n + 2) ^ 2

/-- Source averaging cell $(t_k, t_{k+1}] \times (x_j, x_{j+1}]$. -/
noncomputable def bdgAvgCell (T : ℝ) (n : ℕ) (k : Fin (n + 1)) (j : Fin (bdgSpaceCount n)) :
    Set (ℝ × ℝ) :=
  Ioc (bdgTPt T n k.val) (bdgTPt T n (k.val + 1)) ×ˢ Ioc (bdgXPt n j.val) (bdgXPt n (j.val + 1))

/-- Shifted output cell $(t_{k+1}, t_{k+2}] \times (x_j, x_{j+1}]$. -/
noncomputable def bdgOutCell (T : ℝ) (n : ℕ) (k : Fin (n + 1)) (j : Fin (bdgSpaceCount n)) :
    Set (ℝ × ℝ) :=
  Ioc (bdgTPt T n (k.val + 1)) (bdgTPt T n (k.val +
      2)) ×ˢ Ioc (bdgXPt n j.val) (bdgXPt n (j.val + 1))

/-- Shifted cell-average operator on deterministic space-time functions. -/
noncomputable def shiftAvgDet (T : ℝ) (n : ℕ) (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ k : Fin (n + 1), ∑ j : Fin (bdgSpaceCount n),
    if bdgTPt T n (k.val + 1) < z.1 ∧ z.1 ≤ bdgTPt T n (k.val + 2) then
      (Ioc (bdgXPt n j.val) (bdgXPt n (j.val + 1))).indicator (fun _ ↦ (1 : ℝ)) z.2 *
        ((bdgDt T n * bdgDx n)⁻¹ * ∫ w in bdgAvgCell T n k j, ψ w ∂posHalfLineSpaceTimeMeasure)
    else 0

lemma bdgTPt_sub (T : ℝ) (n k : ℕ) :
    bdgTPt T n (k + 1) - bdgTPt T n k = bdgDt T n := by
  dsimp only [bdgTPt]; push_cast; ring

lemma bdgXPt_sub (n j : ℕ) :
    bdgXPt n (j + 1) - bdgXPt n j = bdgDx n := by
  dsimp only [bdgXPt]; push_cast; ring

lemma bdgCell_vol {T : ℝ} (hT : 0 < T) (n : ℕ) (k : Fin (n + 1))
    (j : Fin (bdgSpaceCount n)) :
    posHalfLineSpaceTimeMeasure (bdgAvgCell T n k j) = ENNReal.ofReal (bdgDt T n * bdgDx n) ∧
    posHalfLineSpaceTimeMeasure (bdgOutCell T n k j) = ENNReal.ofReal (bdgDt T n * bdgDx n) := by
  have hdt : 0 < bdgDt T n := div_pos hT (by positivity)
  have hdx : 0 < bdgDx n := by dsimp only [bdgDx]; positivity
  have hvol : ∀ m : ℕ,
      posHalfLineSpaceTimeMeasure
        (Ioc (bdgTPt T n m) (bdgTPt T n (m + 1)) ×ˢ Ioc (bdgXPt n j.val) (bdgXPt n (j.val + 1))) =
      ENNReal.ofReal (bdgDt T n * bdgDx n) := fun m ↦ by
    have hm_nn : 0 ≤ bdgTPt T n m := mul_nonneg (Nat.cast_nonneg m) hdt.le
    rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left
        (show Ioc (bdgTPt T n m) (bdgTPt T n (m + 1)) ⊆ Ioi 0 from
          fun x hx ↦ lt_of_le_of_lt hm_nn hx.1),
      Real.volume_Ioc, Real.volume_Ioc, bdgTPt_sub, bdgXPt_sub, ENNReal.ofReal_mul hdt.le]
  exact ⟨hvol k.val, hvol (k.val + 1)⟩

lemma bdgAvgCell_pairwiseDisjoint {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun p : Fin (n + 1) × Fin (bdgSpaceCount n) ↦
      bdgAvgCell T n p.1 p.2) := by
  intro p q hpq
  have hdt : 0 < bdgDt T n := div_pos hT (by positivity)
  have hdx : 0 < bdgDx n := by dsimp only [bdgDx]; positivity
  rw [Function.onFun, Set.disjoint_left]
  intro z hp hq
  apply hpq; refine Prod.ext ?_ ?_
  · apply Fin.ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : bdgTPt T n (p.1.val + 1) ≤ bdgTPt T n q.1.val := by
        dsimp only [bdgTPt]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)) hdt.le
      linarith [hp.1.2, hq.1.1]
    · have hle : bdgTPt T n (q.1.val + 1) ≤ bdgTPt T n p.1.val := by
        dsimp only [bdgTPt]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)) hdt.le
      linarith [hq.1.2, hp.1.1]
  · apply Fin.ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : bdgXPt n (p.2.val + 1) ≤ bdgXPt n q.2.val := by
        dsimp only [bdgXPt]
        have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt hlt)) hdx.le
        linarith
      linarith [hp.2.2, hq.2.1]
    · have hle : bdgXPt n (q.2.val + 1) ≤ bdgXPt n p.2.val := by
        dsimp only [bdgXPt]
        have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt hgt)) hdx.le
        linarith
      linarith [hq.2.2, hp.2.1]

lemma bdgOutCell_pairwiseDisjoint {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun p : Fin (n + 1) × Fin (bdgSpaceCount n) ↦
      bdgOutCell T n p.1 p.2) := by
  intro p q hpq
  have hdt : 0 < bdgDt T n := div_pos hT (by positivity)
  have hdx : 0 < bdgDx n := by dsimp only [bdgDx]; positivity
  rw [Function.onFun, Set.disjoint_left]
  intro z hp hq
  apply hpq; refine Prod.ext ?_ ?_
  · apply Fin.ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : bdgTPt T n (p.1.val + 2) ≤ bdgTPt T n (q.1.val + 1) := by
        dsimp only [bdgTPt]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hdt.le
      linarith [hp.1.2, hq.1.1]
    · have hle : bdgTPt T n (q.1.val + 2) ≤ bdgTPt T n (p.1.val + 1) := by
        dsimp only [bdgTPt]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hdt.le
      linarith [hq.1.2, hp.1.1]
  · apply Fin.ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : bdgXPt n (p.2.val + 1) ≤ bdgXPt n q.2.val := by
        dsimp only [bdgXPt]
        have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt hlt)) hdx.le
        linarith
      linarith [hp.2.2, hq.2.1]
    · have hle : bdgXPt n (q.2.val + 1) ≤ bdgXPt n p.2.val := by
        dsimp only [bdgXPt]
        have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt hgt)) hdx.le
        linarith
      linarith [hq.2.2, hp.2.1]

lemma shiftAvgDet_eq_sum_indicator (T : ℝ) (n : ℕ) (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    shiftAvgDet T n ψ z =
      ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
        (bdgOutCell T n p.1 p.2).indicator (fun _ ↦
          (bdgDt T n * bdgDx n)⁻¹ *
            ∫ w in bdgAvgCell T n p.1 p.2, ψ w ∂posHalfLineSpaceTimeMeasure) z := by
  dsimp only [shiftAvgDet]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : bdgTPt T n (p.1.val + 1) < z.1 ∧ z.1 ≤ bdgTPt T n (p.1.val + 2)
  · by_cases h2 : bdgXPt n p.2.val < z.2 ∧ z.2 ≤ bdgXPt n (p.2.val + 1)
    · have hm : z ∈ bdgOutCell T n p.1 p.2 := ⟨h1, h2⟩
      have hm2 : z.2 ∈ Ioc (bdgXPt n p.2.val) (bdgXPt n (p.2.val + 1)) := h2
      simp [h1, hm, hm2]
    · have hm : z ∉ bdgOutCell T n p.1 p.2 := fun h ↦ h2 h.2
      have hm2 : z.2 ∉ Ioc (bdgXPt n p.2.val) (bdgXPt n (p.2.val + 1)) := h2
      simp [h1, hm, hm2]
  · have hm : z ∉ bdgOutCell T n p.1 p.2 := fun h ↦ h1 h.1
    simp [h1, hm]

lemma shiftAvgDet_contraction {T : ℝ} (hT : 0 < T) (n : ℕ) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure) :
    MemLp (shiftAvgDet T n ψ) 2 posHalfLineSpaceTimeMeasure ∧
      ∫ z, (shiftAvgDet T n ψ z) ^ 2 ∂posHalfLineSpaceTimeMeasure ≤
        ∫ z, (ψ z) ^ 2 ∂posHalfLineSpaceTimeMeasure := by
  let ν := posHalfLineSpaceTimeMeasure
  have hdt : 0 < bdgDt T n := div_pos hT (by positivity)
  have hdx : 0 < bdgDx n := by dsimp only [bdgDx]; positivity
  have hvol_pos : 0 < bdgDt T n * bdgDx n := mul_pos hdt hdx
  let c : Fin (n + 1) × Fin (bdgSpaceCount n) → ℝ := fun p ↦
    (bdgDt T n * bdgDx n)⁻¹ * ∫ w in bdgAvgCell T n p.1 p.2, ψ w ∂ν
  have heq : shiftAvgDet T n ψ =
      ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
        (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ c p) := by
    ext z; rw [shiftAvgDet_eq_sum_indicator, Finset.sum_apply]
  have hmem : MemLp (shiftAvgDet T n ψ) 2 ν := by
    rw [heq]
    refine memLp_finset_sum_pi Finset.univ fun p _ ↦
      memLp_indicator_const 2
        (show MeasurableSet (bdgOutCell T n p.1 p.2) from
          measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet (c p)
        (Or.inr (by rw [(bdgCell_vol hT n p.1 p.2).2]; exact ENNReal.ofReal_ne_top))
  refine ⟨hmem, ?_⟩
  have hsq : ∀ z, (shiftAvgDet T n ψ z) ^ 2 =
      ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
        (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ c p ^ 2) z := fun z ↦ by
    rw [shiftAvgDet_eq_sum_indicator, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p]
    · by_cases hm : z ∈ bdgOutCell T n p.1 p.2
      · simp [hm, c]; ring
      · simp [hm]
    · intro q _ hqp
      by_cases hm : z ∈ bdgOutCell T n p.1 p.2
      · have hnot : z ∉ bdgOutCell T n q.1 q.2 :=
          Set.disjoint_left.mp (bdgOutCell_pairwiseDisjoint hT n hqp.symm) hm
        simp [hm, hnot]
      · simp [hm]
    · intro h; exact absurd (Finset.mem_univ p) h
  simp_rw [hsq]
  rw [integral_finsetSum _ fun p _ ↦ by
    have hm : MeasurableSet (bdgOutCell T n p.1 p.2) := measurableSet_Ioc.prod measurableSet_Ioc
    exact (integrable_indicator_iff hm).mpr
      (integrableOn_const (by rw [(bdgCell_vol hT n p.1 p.2).2]; exact ENNReal.ofReal_ne_top))]
  have hterm : ∀ p : Fin (n + 1) × Fin (bdgSpaceCount n),
      ∫ z, (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ c p ^ 2) z ∂ν ≤
        ∫ w in bdgAvgCell T n p.1 p.2, ψ w ^ 2 ∂ν := fun p ↦ by
    have hm : MeasurableSet (bdgOutCell T n p.1 p.2) := measurableSet_Ioc.prod measurableSet_Ioc
    rw [integral_indicator hm, setIntegral_const,
      smul_eq_mul, Measure.real_def, (bdgCell_vol hT n p.1 p.2).2,
      ENNReal.toReal_ofReal hvol_pos.le]
    have hfin : ν (bdgAvgCell T n p.1 p.2) ≠ ∞ := by
      rw [(bdgCell_vol hT n p.1 p.2).1]; exact ENNReal.ofReal_ne_top
    have hcs := sq_setIntegral_le_mul_setIntegral_sq hfin hψ
    rw [Measure.real_def, (bdgCell_vol hT n p.1 p.2).1, ENNReal.toReal_ofReal hvol_pos.le] at hcs
    have hrew : (bdgDt T n * bdgDx n) * c p ^ 2 =
        (bdgDt T n * bdgDx n)⁻¹ * (∫ w in bdgAvgCell T n p.1 p.2, ψ w ∂ν) ^ 2 := by
      dsimp only [c]; field_simp [hvol_pos.ne']
    rw [hrew, inv_mul_le_iff₀ hvol_pos]
    exact hcs
  calc ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
        ∫ z, (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ c p ^ 2) z ∂ν
      ≤ ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
        ∫ w in bdgAvgCell T n p.1 p.2, ψ w ^ 2 ∂ν := Finset.sum_le_sum fun p _ ↦ hterm p
    _ = ∫ w in ⋃ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (bdgSpaceCount n))),
          bdgAvgCell T n p.1 p.2, ψ w ^ 2 ∂ν :=
        (integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioc.prod measurableSet_Ioc)
          (fun _ _ _ _ h ↦ bdgAvgCell_pairwiseDisjoint hT n h)
          (fun _ _ ↦ hψ.integrable_sq.integrableOn)).symm
    _ ≤ ∫ w, ψ w ^ 2 ∂ν :=
        setIntegral_le_integral hψ.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)

lemma shiftAvgDet_tendsto_L2 {T : ℝ} (hT : 0 < T) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) :
    Tendsto (fun n ↦ ∫ z, (shiftAvgDet T n ψ z - ψ z) ^ 2 ∂posHalfLineSpaceTimeMeasure)
      atTop (𝓝 0) := by
  let ν := posHalfLineSpaceTimeMeasure
  -- First prove convergence for continuous compactly supported g restricted to Ioc 0 T
  have hcont_conv : ∀ g : ℝ × ℝ → ℝ, Continuous g → HasCompactSupport g →
      let gT : ℝ × ℝ → ℝ := fun z ↦ if z.1 ∈ Ioc 0 T then g z else 0
      Tendsto (fun n ↦ ∫ z, (shiftAvgDet T n gT z - gT z) ^ 2 ∂ν) atTop (𝓝 0) := by
    intro g hg_cont hg_supp gT
    obtain ⟨R₀, hR₀⟩ := hg_supp.isBounded.subset_closedBall (0 : ℝ × ℝ)
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨M₀, hM₀⟩ := hg_supp.exists_bound_of_continuous hg_cont
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hg_bdd : ∀ z, |g z| ≤ M := fun z ↦
      le_trans (by simpa [Real.norm_eq_abs] using hM₀ z) (le_max_left _ _)
    have hg_zero_y : ∀ z : ℝ × ℝ, R < |z.2| → g z = 0 := fun z hz ↦ by
      by_contra hne
      have hball : dist z (0 : ℝ × ℝ) ≤ R₀ := Metric.mem_closedBall.mp (hR₀ (subset_tsupport g hne))
      have hy : |z.2| ≤ dist z (0 : ℝ × ℝ) := by
        rw [Prod.dist_eq]
        exact (by simp : |z.2| = dist z.2 0).le.trans (le_max_right _ _)
      linarith [le_max_left R₀ 1]
    -- Domination on box (0, T] × (-(R+1), R+1]
    let domBox : Set (ℝ × ℝ) := Ioc 0 T ×ˢ Icc (-(R + 1)) (R + 1)
    have hdom_meas : MeasurableSet domBox := measurableSet_Ioc.prod measurableSet_Icc
    have hdom_vol : ν domBox ≠ ∞ := by
      dsimp only [ν, domBox]; rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
        Real.volume_Ioc, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hdom_int : Integrable (domBox.indicator fun _ ↦ (2 * M) ^ 2) ν :=
      integrable_indicator_iff hdom_meas |>.mpr (integrableOn_const hdom_vol)
    have hS_bdd : ∀ n z, |shiftAvgDet T n gT z| ≤ domBox.indicator (fun _ ↦ M) z := fun n z ↦ by
      have hdt : 0 < bdgDt T n := div_pos hT (by positivity)
      have hdx : 0 < bdgDx n := by dsimp only [bdgDx]; positivity
      have hvol_pos : 0 < bdgDt T n * bdgDx n := mul_pos hdt hdx
      have hdx_le1 : bdgDx n ≤ 1 := by
        dsimp only [bdgDx]; rw [div_le_one (by positivity)]; linarith
      rw [shiftAvgDet_eq_sum_indicator]
      by_cases hex : ∃ p : Fin (n + 1) × Fin (bdgSpaceCount n), z ∈ bdgOutCell T n p.1 p.2
      · obtain ⟨p, hp⟩ := hex
        rw [Finset.sum_eq_single p]
        · rw [indicator_of_mem hp]
          have hzt : z.1 ∈ Ioc 0 T := by
            refine ⟨lt_trans (by dsimp only [bdgTPt]; positivity) hp.1.1, hp.1.2.trans ?_⟩
            dsimp only [bdgTPt, bdgDt]
            have hle : ((p.1.val + 2 : ℕ) : ℝ) ≤ (n + 2 : ℝ) := by
              have : p.1.val + 2 ≤ n + 2 := by omega
              exact_mod_cast this
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            exact (mul_le_mul_of_nonneg_right hle hT.le).trans_eq (mul_comm _ _)
          by_cases hy : |z.2| ≤ R + 1
          · have hzm : z ∈ domBox := ⟨hzt, abs_le.mp hy⟩
            rw [indicator_of_mem hzm, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
            have hgT_meas : AEStronglyMeasurable gT ν :=
              (hg_cont.measurable.ite (measurableSet_Ioc.preimage measurable_fst)
                measurable_const).aestronglyMeasurable
            have hgT_bdd : ∀ w, |gT w| ≤ M := fun w ↦ by
              dsimp only [gT]; by_cases h : w.1 ∈ Ioc 0 T
              · rw [ite_eq_left h]; exact hg_bdd w
              · rw [ite_eq_right h, abs_zero]; exact hM_nn
            have hfin : ν (bdgAvgCell T n p.1 p.2) ≠ ∞ := by
              rw [(bdgCell_vol hT n p.1 p.2).1]; exact ENNReal.ofReal_ne_top
            have hgT_int : IntegrableOn (fun w ↦ |gT w|) (bdgAvgCell T n p.1 p.2) ν :=
              (integrableOn_const (C := M) hfin).mono'
                (continuous_abs.comp_aestronglyMeasurable hgT_meas).restrict (.of_forall fun w ↦ by
                  rw [Real.norm_eq_abs, abs_abs]; exact hgT_bdd w)
            have hint_le :
                |∫ w in bdgAvgCell T n p.1 p.2, gT w ∂ν| ≤ (bdgDt T n * bdgDx n) * M := by
              calc |∫ w in bdgAvgCell T n p.1 p.2, gT w ∂ν|
                  ≤ ∫ w in bdgAvgCell T n p.1 p.2, |gT w| ∂ν := abs_integral_le_integral_abs
                _ ≤ ∫ _ in bdgAvgCell T n p.1 p.2, M ∂ν :=
                    setIntegral_mono_on hgT_int (integrableOn_const hfin)
                      (measurableSet_Ioc.prod measurableSet_Ioc) fun w _ ↦ hgT_bdd w
                _ = (bdgDt T n * bdgDx n) * M := by
                    rw [setIntegral_const, smul_eq_mul, Measure.real_def,
                      (bdgCell_vol hT n p.1 p.2).1, ENNReal.toReal_ofReal hvol_pos.le]
            calc (bdgDt T n * bdgDx n)⁻¹ * |∫ w in bdgAvgCell T n p.1 p.2, gT w ∂ν|
                ≤ (bdgDt T n * bdgDx n)⁻¹ * ((bdgDt T n * bdgDx n) * M) :=
                  mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvol_pos.le)
              _ = M := by field_simp [hvol_pos.ne']
          · have hgt : R + 1 < |z.2| := lt_of_not_ge hy
            have hint0 : ∫ w in bdgAvgCell T n p.1 p.2, gT w ∂ν = 0 := by
              refine setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
              have hdiff : |w.2 - z.2| ≤ bdgDx n := by
                have hsub := bdgXPt_sub n p.2.val
                rw [abs_le]
                exact ⟨by linarith [hw.2.1, hp.2.2], by linarith [hw.2.2, hp.2.1]⟩
              have hRw : R < |w.2| := by
                have htri : |z.2| - |w.2| ≤ |z.2 - w.2| := abs_sub_abs_le_abs_sub z.2 w.2
                rw [abs_sub_comm] at htri
                linarith
              dsimp only [gT]
              split_ifs <;> simp [hg_zero_y w hRw]
            rw [hint0, mul_zero, abs_zero]
            exact indicator_nonneg (fun _ _ ↦ hM_nn) _
        · intro q _ hqp
          exact indicator_of_notMem
            (Set.disjoint_left.mp (bdgOutCell_pairwiseDisjoint hT n hqp.symm) hp) _
        · intro h; exact absurd (Finset.mem_univ p) h
      · push Not at hex
        have h0 : ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
            (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ (bdgDt T n * bdgDx n)⁻¹ *
              ∫ w in bdgAvgCell T n p.1 p.2, gT w ∂ν) z = 0 :=
          Finset.sum_eq_zero fun p _ ↦ indicator_of_notMem (hex p) _
        rw [h0, abs_zero]
        exact indicator_nonneg (fun _ _ ↦ hM_nn) _
    have hgT_dom : ∀ z, |gT z| ≤ domBox.indicator (fun _ ↦ M) z := fun z ↦ by
      dsimp only [gT]
      by_cases h1 : z.1 ∈ Ioc 0 T
      · rw [ite_eq_left h1]
        by_cases h2 : |z.2| ≤ R + 1
        · rw [indicator_of_mem (show z ∈ domBox from ⟨h1, abs_le.mp h2⟩)]; exact hg_bdd z
        · rw [hg_zero_y z (by linarith [lt_of_not_ge h2]), abs_zero]
          exact indicator_nonneg (fun _ _ ↦ hM_nn) _
      · rw [ite_eq_right h1, abs_zero]
        exact indicator_nonneg (fun _ _ ↦ hM_nn) _
    have hgT_meas : AEStronglyMeasurable gT ν :=
      (hg_cont.measurable.ite (measurableSet_Ioc.preimage measurable_fst)
        measurable_const).aestronglyMeasurable
    have hS_meas : ∀ n, AEStronglyMeasurable (shiftAvgDet T n gT) ν := fun n ↦ by
      have heq : shiftAvgDet T n gT =
          ∑ p : Fin (n + 1) × Fin (bdgSpaceCount n),
            (bdgOutCell T n p.1 p.2).indicator (fun _ ↦ (bdgDt T n * bdgDx n)⁻¹ *
              ∫ w in bdgAvgCell T n p.1 p.2, gT w ∂ν) := by
        ext z; rw [shiftAvgDet_eq_sum_indicator, Finset.sum_apply]
      rw [heq]
      exact Finset.aestronglyMeasurable_sum Finset.univ fun p _ ↦
        aestronglyMeasurable_const.indicator (measurableSet_Ioc.prod measurableSet_Ioc)
    have hae_pos : ∀ᵐ z ∂ν, 0 < z.1 ∧ z.1 ≠ T := by
      have h1 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), (0 : ℝ) < t :=
        ae_restrict_mem measurableSet_Ioi
      have h2 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ T := by
        rw [ae_iff]; push Not
        have hsub : {t : ℝ | t = T} = {T} := rfl
        rw [hsub, Measure.restrict_apply (measurableSet_singleton T)]
        exact measure_mono_null Set.inter_subset_left (by simp)
      have h12 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), (0 : ℝ) < t ∧ t ≠ T := h1.and h2
      have hqmp : QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) ν
          (volume.restrict (Ioi (0 : ℝ))) := by
        dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
        exact Measure.quasiMeasurePreserving_fst
      exact hqmp.ae h12
    have hpt : ∀ᵐ z ∂ν, Tendsto (fun n ↦ (shiftAvgDet T n gT z - gT z) ^ 2) atTop (𝓝 0) := by
      filter_upwards [hae_pos] with z ⟨hz0, hzT⟩
      have hpt0 : Tendsto (fun n ↦ shiftAvgDet T n gT z) atTop (𝓝 (gT z)) := by
        by_cases hlt : z.1 < T
        · have hzI : z.1 ∈ Ioc 0 T := ⟨hz0, hlt.le⟩
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨δ, hδ, hcontδ⟩ := Metric.continuous_iff.mp hg_cont z (ε / 2) (half_pos hε)
          obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * T / min δ z.1)
          obtain ⟨N₂, hN₂⟩ := exists_nat_gt δ⁻¹
          obtain ⟨N₃, hN₃⟩ := exists_nat_gt |z.2|
          refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
          have hdt : 0 < bdgDt T n := div_pos hT (by positivity)
          have hdx : 0 < bdgDx n := by dsimp only [bdgDx]; positivity
          have hvol_pos : 0 < bdgDt T n * bdgDx n := mul_pos hdt hdx
          have hn1 : 2 * T / min δ z.1 < (n + 2 : ℝ) := by
            have hle : (N₁ : ℝ) ≤ (n : ℝ) :=
              Nat.cast_le.mpr ((le_max_left _ _).trans hn)
            linarith
          have h2dt_lt : 2 * bdgDt T n < min δ z.1 := by
            dsimp only [bdgDt]
            have hmin_pos : 0 < min δ z.1 := lt_min hδ hz0
            rw [div_lt_iff₀ hmin_pos] at hn1
            rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
            linarith
          have hdt_lt_z : bdgDt T n < z.1 := by
            linarith [lt_of_lt_of_le h2dt_lt (min_le_right _ _)]
          have h2dt_lt_δ : 2 * bdgDt T n < δ := lt_of_lt_of_le h2dt_lt (min_le_left _ _)
          have hdx_lt_δ : bdgDx n < δ := by
            have hle : (N₂ : ℝ) ≤ (n : ℝ) :=
              Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
            have h1 : δ⁻¹ < (n + 2 : ℝ) := by linarith
            dsimp only [bdgDx]
            rw [div_lt_iff₀ (by positivity)]
            have h2 := (inv_lt_iff_one_lt_mul₀ hδ).mp h1
            linarith
          have hz2_lt : |z.2| < (n + 2 : ℝ) := by
            have hle : (N₃ : ℝ) ≤ (n : ℝ) :=
              Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
            linarith
          -- Locate unique cell (k, j) containing z
          let mt : ℕ := Nat.ceil (z.1 / bdgDt T n)
          have hmt_ge2 : 2 ≤ mt := by
            have h1 : (1 : ℝ) < z.1 / bdgDt T n := (one_lt_div hdt).mpr hdt_lt_z
            have h1' : 1 < mt := Nat.lt_ceil.mpr (by simpa using h1)
            omega
          have hmt_le : mt ≤ n + 2 := by
            refine Nat.ceil_le.mpr ?_
            rw [div_le_iff₀ hdt]
            have hT_eq : ((n + 2 : ℕ) : ℝ) * bdgDt T n = T := by
              dsimp only [bdgDt]; push_cast; field_simp
            linarith
          let k : Fin (n + 1) := ⟨mt - 2, by omega⟩
          have hk_mem : bdgTPt T n (k.val + 1) < z.1 ∧ z.1 ≤ bdgTPt T n (k.val + 2) := by
            have hk2 : k.val + 2 = mt := by dsimp only [k]; omega
            have hk1 : k.val + 1 < mt := by dsimp only [k]; omega
            dsimp only [bdgTPt]
            constructor
            · have hlt' : ((k.val + 1 : ℕ) : ℝ) < z.1 / bdgDt T n := Nat.lt_ceil.mp hk1
              exact (lt_div_iff₀ hdt).mp hlt'
            · rw [hk2]
              exact (div_le_iff₀ hdt).mp (Nat.le_ceil _)
          let mj : ℕ := Nat.ceil ((z.2 + (n + 2 : ℝ)) / bdgDx n)
          have hmj_ge1 : 1 ≤ mj := by
            have hpos : 0 < (z.2 + (n + 2 : ℝ)) / bdgDx n :=
              div_pos (by linarith [(abs_lt.mp hz2_lt).1]) hdx
            have h0 : 0 < mj := Nat.lt_ceil.mpr (by simpa using hpos)
            omega
          have hmj_le : mj ≤ bdgSpaceCount n := by
            refine Nat.ceil_le.mpr ?_
            rw [div_le_iff₀ hdx]
            have hsc : (bdgSpaceCount n : ℝ) * bdgDx n = 2 * (n + 2 : ℝ) := by
              dsimp only [bdgSpaceCount, bdgDx]; push_cast; field_simp
            linarith [(abs_lt.mp hz2_lt).2]
          let j : Fin (bdgSpaceCount n) := ⟨mj - 1, by omega⟩
          have hj_mem : bdgXPt n j.val < z.2 ∧ z.2 ≤ bdgXPt n (j.val + 1) := by
            have hj1 : j.val + 1 = mj := by dsimp only [j]; omega
            have hj0 : j.val < mj := by dsimp only [j]; omega
            dsimp only [bdgXPt]
            constructor
            · have hlt' : (j.val : ℝ) < (z.2 + (n + 2 : ℝ)) / bdgDx n := Nat.lt_ceil.mp hj0
              have h1 := (lt_div_iff₀ hdx).mp hlt'
              push_cast; linarith
            · rw [hj1]
              have h1 := (div_le_iff₀ hdx).mp (Nat.le_ceil ((z.2 + (n + 2 : ℝ)) / bdgDx n))
              push_cast; linarith
          have hp_mem : z ∈ bdgOutCell T n k j := ⟨hk_mem, hj_mem⟩
          have hS_eq : shiftAvgDet T n gT z =
              (bdgDt T n * bdgDx n)⁻¹ * ∫ w in bdgAvgCell T n k j, gT w ∂ν := by
            rw [shiftAvgDet_eq_sum_indicator, Finset.sum_eq_single (k, j)]
            · exact indicator_of_mem hp_mem _
            · intro q _ hq
              exact indicator_of_notMem
                (Set.disjoint_left.mp (bdgOutCell_pairwiseDisjoint hT n hq.symm) hp_mem) _
            · intro h; exact absurd (Finset.mem_univ _) h
          have hfin : ν (bdgAvgCell T n k j) ≠ ∞ := by
            rw [(bdgCell_vol hT n k j).1]; exact ENNReal.ofReal_ne_top
          have hconst_int : ∫ _ in bdgAvgCell T n k j, g z ∂ν = (bdgDt T n * bdgDx n) * g z := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def,
              (bdgCell_vol hT n k j).1, ENNReal.toReal_ofReal hvol_pos.le]
          have hgT_int_cell : IntegrableOn gT (bdgAvgCell T n k j) ν :=
            (integrableOn_const (C := M) hfin).mono' hgT_meas.restrict (.of_forall fun w ↦ by
              rw [Real.norm_eq_abs]; exact (hgT_dom w).trans (by
                by_cases hm : w ∈ domBox <;> simp [hm, hM_nn]))
          have hsub_eq : shiftAvgDet T n gT z - gT z =
              (bdgDt T n * bdgDx n)⁻¹ * ∫ w in bdgAvgCell T n k j, (gT w - g z) ∂ν := by
            rw [hS_eq, integral_sub hgT_int_cell (integrableOn_const hfin), hconst_int]
            dsimp only [gT]; rw [ite_eq_left hzI]
            field_simp [hvol_pos.ne']
          rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
          have hw_close : ∀ w ∈ bdgAvgCell T n k j, |gT w - g z| ≤ ε / 2 := fun w hw ↦ by
            have hwI : w.1 ∈ Ioc 0 T := by
              refine ⟨lt_of_le_of_lt (by dsimp only [bdgTPt]; positivity) hw.1.1, hw.1.2.trans ?_⟩
              dsimp only [bdgTPt, bdgDt]
              have hle : ((k.val + 1 : ℕ) : ℝ) ≤ (n + 2 : ℝ) := by
                have : k.val + 1 ≤ n + 2 := by omega
                exact_mod_cast this
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              exact (mul_le_mul_of_nonneg_right hle hT.le).trans_eq (mul_comm _ _)
            dsimp only [gT]; rw [ite_eq_left hwI]
            have hdist : dist w z < δ := by
              rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
              constructor
              · have h1 := bdgTPt_sub T n k.val
                have h2 := bdgTPt_sub T n (k.val + 1)
                rw [abs_lt]
                exact ⟨by linarith [hw.1.1, hk_mem.2, h1, h2],
                  by linarith [hw.1.2, hk_mem.1, h1, h2]⟩
              · have h1 := bdgXPt_sub n j.val
                rw [abs_lt]
                exact ⟨by linarith [hw.2.1, hj_mem.2, h1], by linarith [hw.2.2, hj_mem.1, h1]⟩
            exact (by simpa [Real.dist_eq] using hcontδ w hdist : |g w - g z| < ε / 2).le
          have hint_le :
              |∫ w in bdgAvgCell T n k j, (gT w - g z) ∂ν| ≤ (bdgDt T n * bdgDx n) * (ε / 2) := by
            calc |∫ w in bdgAvgCell T n k j, (gT w - g z) ∂ν|
                ≤ ∫ w in bdgAvgCell T n k j, |gT w - g z| ∂ν := abs_integral_le_integral_abs
              _ ≤ ∫ _ in bdgAvgCell T n k j, (ε / 2) ∂ν :=
                  setIntegral_mono_on (hgT_int_cell.sub (integrableOn_const hfin)).abs
                    (integrableOn_const hfin) (measurableSet_Ioc.prod measurableSet_Ioc) hw_close
              _ = (bdgDt T n * bdgDx n) * (ε / 2) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def,
                    (bdgCell_vol hT n k j).1, ENNReal.toReal_ofReal hvol_pos.le]
          calc (bdgDt T n * bdgDx n)⁻¹ * |∫ w in bdgAvgCell T n k j, (gT w - g z) ∂ν|
              ≤ (bdgDt T n * bdgDx n)⁻¹ * ((bdgDt T n * bdgDx n) * (ε / 2)) :=
                mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvol_pos.le)
            _ = ε / 2 := by field_simp [hvol_pos.ne']
            _ < ε := half_lt_self hε
        · have hgt : T < z.1 := lt_of_le_of_ne (le_of_not_gt hlt) hzT.symm
          have hnot : z.1 ∉ Ioc 0 T := fun h ↦ not_lt_of_ge h.2 hgt
          have heq0 : ∀ n, shiftAvgDet T n gT z = gT z := fun n ↦ by
            dsimp only [gT]; rw [ite_eq_right hnot, shiftAvgDet_eq_sum_indicator]
            refine Finset.sum_eq_zero fun p _ ↦ indicator_of_notMem (fun hp ↦ ?_) _
            have hle : bdgTPt T n (p.1.val + 2) ≤ T := by
              dsimp only [bdgTPt, bdgDt]
              have h1 : ((p.1.val + 2 : ℕ) : ℝ) ≤ (n + 2 : ℝ) := by
                have : p.1.val + 2 ≤ n + 2 := by omega
                exact_mod_cast this
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              exact (mul_le_mul_of_nonneg_right h1 hT.le).trans_eq (mul_comm _ _)
            linarith [hp.1.2]
          simp_rw [heq0]; exact tendsto_const_nhds
      simpa using (hpt0.sub_const (gT z)).pow 2
    have h0 : (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂ν := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (domBox.indicator fun _ ↦ (2 * M) ^ 2)
      (fun n ↦ ((hS_meas n).sub hgT_meas).pow 2) hdom_int (fun n ↦ .of_forall fun z ↦ ?_) hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htri : |shiftAvgDet T n gT z - gT z| ≤ domBox.indicator (fun _ ↦ 2 * M) z := by
      calc |shiftAvgDet T n gT z - gT z|
          ≤ |shiftAvgDet T n gT z| + |gT z| := abs_sub _ _
        _ ≤ domBox.indicator (fun _ ↦ M) z + domBox.indicator (fun _ ↦ M) z :=
            add_le_add (hS_bdd n z) (hgT_dom z)
        _ = domBox.indicator (fun _ ↦ 2 * M) z := by
            by_cases hm : z ∈ domBox <;> simp [hm]; ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hsq
    refine hsq.trans_eq ?_
    by_cases hm : z ∈ domBox <;> simp [hm]
  -- Now approximate general ψ ∈ L²(ν) supported on Ioc 0 T
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := Real.sqrt (ε / 10)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hη_sq : 9 * η ^ 2 < ε := by
    have hsq : η ^ 2 = ε / 10 := Real.sq_sqrt (by positivity)
    linarith
  -- Lift ψ to MemLp ψ 2 (volume : Measure (ℝ × ℝ))
  have hν_eq : ν = (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    dsimp only [ν]
    rw [posHalfLineSpaceTimeMeasure_def, Measure.volume_eq_prod,
      ← Measure.prod_restrict, Measure.restrict_univ]
  have hψ_ind : (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator ψ = ψ := by
    ext z
    by_cases hz : z ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hnot : z.1 ∉ Ioc 0 T := fun h ↦ hz ⟨h.1, trivial⟩
      exact (hsupp z hnot).symm
  have hψ_vol : MemLp ψ 2 (volume : Measure (ℝ × ℝ)) := by
    have hmeas_set : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    rw [← hψ_ind, memLp_indicator_iff_restrict hmeas_set.nullMeasurableSet, ← hν_eq]
    exact hψ
  obtain ⟨g, hg_supp, hψg_dist, hg_cont, hg_vol⟩ :=
    hψ_vol.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr hη_pos).ne'
  let gT : ℝ × ℝ → ℝ := fun z ↦ if z.1 ∈ Ioc 0 T then g z else 0
  have hgT_meas : AEStronglyMeasurable gT ν :=
    (hg_cont.measurable.ite (measurableSet_Ioc.preimage measurable_fst)
      measurable_const).aestronglyMeasurable
  have hgT_mem : MemLp gT 2 ν := by
    have hg_ν : MemLp g 2 ν := by rw [hν_eq]; exact hg_vol.restrict _
    refine hg_ν.norm.mono' hgT_meas (.of_forall fun z ↦ ?_)
    dsimp only [gT]
    by_cases h : z.1 ∈ Ioc 0 T
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, norm_zero]; exact norm_nonneg _
  have hψ_gT_sq : ∫ z, (ψ z - gT z) ^ 2 ∂ν ≤ η ^ 2 := by
    have heLp : eLpNorm (ψ - gT) 2 ν ≤ ENNReal.ofReal η := by
      have hle1 : eLpNorm (ψ - gT) 2 ν ≤ eLpNorm (ψ - g) 2 ν := by
        refine eLpNorm_mono_ae (hψ.aestronglyMeasurable.sub hgT_meas) (.of_forall fun z ↦ ?_)
        simp only [Pi.sub_apply, Real.norm_eq_abs]
        dsimp only [gT]
        by_cases h : z.1 ∈ Ioc 0 T
        · rw [ite_eq_left h]
        · rw [ite_eq_right h, hsupp z h, sub_zero, zero_sub, abs_zero]
          exact abs_nonneg _
      have hle2 : eLpNorm (ψ - g) 2 ν ≤ eLpNorm (ψ - g) 2 (volume : Measure (ℝ × ℝ)) := by
        rw [hν_eq]; exact eLpNorm_mono_measure _ Measure.restrict_le_self
      exact (hle1.trans hle2).trans hψg_dist
    have hdiff_mem : MemLp (ψ - gT) 2 ν := hψ.sub hgT_mem
    have hnorm_le : ‖hdiff_mem.toLp (ψ - gT)‖ ≤ η := by
      rw [Lp.norm_toLp]
      exact (ENNReal.toReal_le_toReal hdiff_mem.eLpNorm_ne_top ENNReal.ofReal_ne_top).mpr heLp
        |>.trans_eq (ENNReal.toReal_ofReal hη_pos.le)
    have hsq_eq : ∫ z, (ψ z - gT z) ^ 2 ∂ν = ‖hdiff_mem.toLp (ψ - gT)‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral_sq]
      exact integral_congr_ae (hdiff_mem.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz]; rfl)
    rw [hsq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hlin : ∀ n z, shiftAvgDet T n ψ z - shiftAvgDet T n gT z =
      shiftAvgDet T n (ψ - gT) z := fun n z ↦ by
    rw [shiftAvgDet_eq_sum_indicator, shiftAvgDet_eq_sum_indicator, shiftAvgDet_eq_sum_indicator,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hm : z ∈ bdgOutCell T n p.1 p.2
    · rw [indicator_of_mem hm, indicator_of_mem hm, indicator_of_mem hm, ← mul_sub]
      congr 1
      have hfin : ν (bdgAvgCell T n p.1 p.2) ≠ ∞ := by
        rw [(bdgCell_vol hT n p.1 p.2).1]; exact ENNReal.ofReal_ne_top
      have hBm : MeasurableSet (bdgAvgCell T n p.1 p.2) :=
        measurableSet_Ioc.prod measurableSet_Ioc
      have hi1 : IntegrableOn ψ (bdgAvgCell T n p.1 p.2) ν := by
        have h1B : MemLp ((bdgAvgCell T n p.1 p.2).indicator fun _ ↦ (1 : ℝ)) 2 ν :=
          memLp_indicator_const 2 hBm.nullMeasurableSet 1 (Or.inr hfin)
        rw [← integrable_indicator_iff hBm]
        exact (h1B.integrable_mul hψ).congr (.of_forall fun w ↦ by
          by_cases hw : w ∈ bdgAvgCell T n p.1 p.2 <;> simp [hw])
      have hi2 : IntegrableOn gT (bdgAvgCell T n p.1 p.2) ν := by
        have h1B : MemLp ((bdgAvgCell T n p.1 p.2).indicator fun _ ↦ (1 : ℝ)) 2 ν :=
          memLp_indicator_const 2 hBm.nullMeasurableSet 1 (Or.inr hfin)
        rw [← integrable_indicator_iff hBm]
        exact (h1B.integrable_mul hgT_mem).congr (.of_forall fun w ↦ by
          by_cases hw : w ∈ bdgAvgCell T n p.1 p.2 <;> simp [hw])
      rw [← integral_sub hi1 hi2]; rfl
    · simp [hm]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hcont_conv g hg_cont hg_supp))
    (η ^ 2) (sq_pos_of_pos hη_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hmid : ∫ z, (shiftAvgDet T n gT z - gT z) ^ 2 ∂ν < η ^ 2 := by
    have hlt := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
  have hSdiff : ∫ z, (shiftAvgDet T n (ψ - gT) z) ^ 2 ∂ν ≤ η ^ 2 :=
    (shiftAvgDet_contraction hT n (hψ.sub hgT_mem)).2.trans hψ_gT_sq
  have hpt_le : ∀ z, (shiftAvgDet T n ψ z - ψ z) ^ 2 ≤
      3 * (shiftAvgDet T n (ψ - gT) z) ^ 2 +
      3 * (shiftAvgDet T n gT z - gT z) ^ 2 + 3 * (ψ z - gT z) ^ 2 := fun z ↦ by
    have hrew : shiftAvgDet T n ψ z - ψ z =
        shiftAvgDet T n (ψ - gT) z + (shiftAvgDet T n gT z - gT z) - (ψ z - gT z) := by
      linarith [hlin n z]
    rw [hrew]
    nlinarith [sq_nonneg (shiftAvgDet T n (ψ - gT) z - (shiftAvgDet T n gT z - gT z)),
      sq_nonneg (shiftAvgDet T n (ψ - gT) z + (ψ z - gT z)),
      sq_nonneg ((shiftAvgDet T n gT z - gT z) + (ψ z - gT z))]
  have hi1 : Integrable (fun z ↦ (shiftAvgDet T n ψ z - ψ z) ^ 2) ν :=
    ((shiftAvgDet_contraction hT n hψ).1.sub hψ).integrable_sq
  have hi2 : Integrable (fun z ↦ 3 * (shiftAvgDet T n (ψ - gT) z) ^ 2) ν :=
    (shiftAvgDet_contraction hT n (hψ.sub hgT_mem)).1.integrable_sq.const_mul 3
  have hi3 : Integrable (fun z ↦ 3 * (shiftAvgDet T n gT z - gT z) ^ 2) ν :=
    ((shiftAvgDet_contraction hT n hgT_mem).1.sub hgT_mem).integrable_sq.const_mul 3
  have hi4 : Integrable (fun z ↦ 3 * (ψ z - gT z) ^ 2) ν :=
    (hψ.sub hgT_mem).integrable_sq.const_mul 3
  have hle : ∫ z, (shiftAvgDet T n ψ z - ψ z) ^ 2 ∂ν ≤
      3 * ∫ z, (shiftAvgDet T n (ψ - gT) z) ^ 2 ∂ν +
      3 * ∫ z, (shiftAvgDet T n gT z - gT z) ^ 2 ∂ν +
      3 * ∫ z, (ψ z - gT z) ^ 2 ∂ν := by
    calc ∫ z, (shiftAvgDet T n ψ z - ψ z) ^ 2 ∂ν
        ≤ ∫ z, (3 * (shiftAvgDet T n (ψ - gT) z) ^ 2 +
            3 * (shiftAvgDet T n gT z - gT z) ^ 2 + 3 * (ψ z - gT z) ^ 2) ∂ν :=
          integral_mono hi1 ((hi2.add hi3).add hi4) hpt_le
      _ = 3 * ∫ z, (shiftAvgDet T n (ψ - gT) z) ^ 2 ∂ν +
          3 * ∫ z, (shiftAvgDet T n gT z - gT z) ^ 2 ∂ν +
          3 * ∫ z, (ψ z - gT z) ^ 2 ∂ν := by
          have hi23 : Integrable (fun z ↦ 3 * (shiftAvgDet T n (ψ - gT) z) ^ 2 +
              3 * (shiftAvgDet T n gT z - gT z) ^ 2) ν := hi2.add hi3
          rw [integral_add hi23 hi4, integral_add hi2 hi3,
            integral_const_mul, integral_const_mul, integral_const_mul]
  linarith


@[simp] lemma truncQuantize_zero (M : ℕ) : truncQuantize M 0 = 0 := by
  have h := abs_truncQuantize_le M 0
  simpa using h

@[simp] lemma bdgDt_def (T : ℝ) (n : ℕ) : bdgDt T n = T / (n + 2 : ℝ) := rfl

@[simp] lemma bdgDx_def (n : ℕ) : bdgDx n = (1 : ℝ) / (n + 2 : ℝ) := rfl

@[simp] lemma bdgTPt_def (T : ℝ) (n k : ℕ) : bdgTPt T n k = (k : ℝ) * bdgDt T n := rfl

@[simp] lemma bdgXPt_def (n j : ℕ) :
    bdgXPt n j = -((n + 2 : ℕ) : ℝ) + (j : ℝ) * bdgDx n := rfl

@[simp] lemma bdgSpaceCount_def (n : ℕ) : bdgSpaceCount n = 2 * (n + 2) ^ 2 := rfl

@[simp] lemma bdgAvgCell_def (T : ℝ) (n : ℕ) (k : Fin (n + 1)) (j : Fin (bdgSpaceCount n)) :
    bdgAvgCell T n k j =
      Ioc (bdgTPt T n k.val) (bdgTPt T n (k.val + 1)) ×ˢ
        Ioc (bdgXPt n j.val) (bdgXPt n (j.val + 1)) := rfl

@[simp] lemma bdgOutCell_def (T : ℝ) (n : ℕ) (k : Fin (n + 1)) (j : Fin (bdgSpaceCount n)) :
    bdgOutCell T n k j =
      Ioc (bdgTPt T n (k.val + 1)) (bdgTPt T n (k.val + 2)) ×ˢ
        Ioc (bdgXPt n j.val) (bdgXPt n (j.val + 1)) := rfl

lemma bdgDt_pos {T : ℝ} (hT : 0 < T) (n : ℕ) : 0 < bdgDt T n := div_pos hT (by positivity)

lemma bdgDx_pos (n : ℕ) : 0 < bdgDx n := by rw [bdgDx_def]; positivity

lemma bdgSpaceCount_pos (n : ℕ) : 0 < bdgSpaceCount n := by rw [bdgSpaceCount_def]; positivity

lemma bdgTPt_nonneg {T : ℝ} (hT : 0 < T) (n k : ℕ) : 0 ≤ bdgTPt T n k :=
  mul_nonneg (Nat.cast_nonneg k) (bdgDt_pos hT n).le

lemma bdgTPt_mono {T : ℝ} (hT : 0 < T) (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    bdgTPt T n a ≤ bdgTPt T n b :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (bdgDt_pos hT n).le

lemma bdgTPt_last {T : ℝ} (n : ℕ) : bdgTPt T n (n + 2) = T := by
  rw [bdgTPt_def, bdgDt_def]; push_cast; field_simp

lemma bdgXPt_Ioc_disjoint (n : ℕ) {i j : Fin (bdgSpaceCount n)} (hij : i ≠ j) :
    Disjoint (Ioc (bdgXPt n i.val) (bdgXPt n (i.val + 1)))
      (Ioc (bdgXPt n j.val) (bdgXPt n (j.val + 1))) := by
  rw [Set.disjoint_left]; intro y hi hj
  apply hij; apply Fin.ext; by_contra hne
  have hdx := bdgDx_pos n
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : bdgXPt n (i.val + 1) ≤ bdgXPt n j.val := by
      rw [bdgXPt_def, bdgXPt_def]
      have := mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt hlt)) hdx.le
      linarith
    linarith [hi.2, hj.1]
  · have hle : bdgXPt n (j.val + 1) ≤ bdgXPt n i.val := by
      rw [bdgXPt_def, bdgXPt_def]
      have := mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt hgt)) hdx.le
      linarith
    linarith [hj.2, hi.1]

end ShiftedDyadicCells

end ProbabilityTheory
