module

public import PaperLib.Analysis.NonlinearParabolicRegularity.InteriorDeGiorgi.BaseEnergy

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Interior Parabolic De Giorgi `L^∞` Regularity Theorem

This module proves the interior parabolic De Giorgi local boundedness theorem
(Giga--Kohn 1985 / Ladyzhenskaya--Solonnikov--Ural'ceva, Ch. III, §§7--8) for classical solutions
of linear and semilinear parabolic drift-diffusion equations
`∂_t v - Δ v + ⟪b, ∇ v⟫ = H` on open cylinders `Ioi 0 ×ˢ ball 0 R` (and time-shifted cylinders
`Ioi s₀ ×ˢ ball 0 R`) in `ℝ × EuclideanSpace ℝ (Fin N)` (`1 ≤ N`), with bounded drift `‖b‖ ≤ μ₁`
and linear-growth forcing `|H| ≤ g (|v| + 1)` controlled in the subcritical anisotropic Lebesgue
class `L^{α', β'}` (`1 ≤ α'`, `0 < β'`, `1 / β' + N / (2 α') < 1`).

## Main declarations

* `PDE.exists_interior_parabolic_linfty_bound`:
  main interior parabolic De Giorgi `L^∞` regularity theorem on `Ioi 0 ×ˢ ball 0 R`, producing
  a uniform bound `C > 0` depending only on `(N, R, τ, α', β', μ₁, μ₂, μ₃)` such that
  `|v t x| ≤ C` for all `t > τ` and `x ∈ ball 0 (R / 4)`.
* `PDE.exists_interior_parabolic_linfty_bound_Ioi`:
  time-shifted interior boundedness theorem on `Ioi s₀ ×ˢ ball 0 R` yielding `|v t x| ≤ C`
  for all `t > s₀ + τ` and `x ∈ ball 0 (R / 4)` with `C` independent of `s₀`.
* `PDE.exists_interior_parabolic_linfty_positive_witness`:
  active non-vacuity witness `v(t, x) = exp(-t)` satisfying all hypotheses with `b = 0`,
  `H = -v`, `g = 1`.
* `PDE.not_exists_interior_parabolic_linfty_bound_without_L2`:
  sharpness counterexample showing that dropping the `L^2` hypothesis `μ₃` allows constant
  solutions `v(t, x) = K` to violate any uniform `L^∞` bound.

## References

* Mohamed Ali Hamza, Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat
  Equation*, arXiv:2102.00768 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Module Set TauCeti
  TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Step 2: Single-step De Giorgi nonlinear energy recurrence -/


section UpperBound

/-- One-sided De Giorgi iteration: under the hypotheses of the interior parabolic theorem,
there exists a uniform constant `C_up > 0` depending only on `(N, R, τ, α', β', μ₁, μ₂, μ₃)`
such that `v t₀ x₀ ≤ C_up` for all `t₀ > τ` and `x₀ ∈ ball 0 (R / 4)`. -/
private lemma exists_interior_parabolic_upper_bound {N : ℕ} {R τ α' β' μ₁ μ₂ μ₃ : ℝ}
    (hN : 1 ≤ N) (hR : 0 < R) (hτ : 0 < τ) (hα' : 1 ≤ α') (hβ' : 0 < β')
    (hsub : 1 / β' + (N : ℝ) / (2 * α') < 1)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃) :
    let E := EuclideanSpace ℝ (Fin N)
    ∃ C_up : ℝ, 0 < C_up ∧
      ∀ (b : ℝ → E → E) (H g v : ℝ → E → ℝ),
        IsClassicalParabolicDriftSolOn R b H v →
        (∀ t > 0, ∀ x ∈ ball 0 R, ‖b t x‖ ≤ μ₁) →
        (∀ t > 0, ∀ x ∈ ball 0 R, |H t x| ≤ g t x * (|v t x| + 1)) →
        (∀ t > 0, ∀ x ∈ ball 0 R, 0 ≤ g t x) →
        AEStronglyMeasurable (Function.uncurry g)
          ((volume.restrict (Ioi 0)).prod (volume.restrict (ball 0 R))) →
        (∀ t > 0, eMixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1)
          (ENNReal.ofReal α') (ENNReal.ofReal β')
          (volume.restrict (ball 0 R)) (volume.restrict (Ioo t (t + 1))) ≤
          ENNReal.ofReal (μ₂ ^ (1 / β'))) →
        (∀ t > 0, eLpNorm (Function.uncurry v) 2
          ((volume.restrict (Ioo t (t + 1))).prod (volume.restrict (ball 0 R))) ≤
          ENNReal.ofReal (Real.sqrt μ₃)) →
        ∀ t > τ, ∀ x ∈ ball 0 (R / 4), v t x ≤ C_up := by
  intro E
  obtain ⟨α₁, β₁, q_s, r_s, q_σ, r_σ, hκ_pos, hσ_pos, hβ'_gt1, hconj_α, hconj_β, hβ₁0,
    hqs_pair, hqσ_pair, hα_s, hβ_s, hdiff_s, hα_σ, hβ_σ⟩ :=
    exists_subcritical_exponents hN hα' hβ' hsub
  have hqs_pair' : IsParabolicSobolevPair (finrank ℝ E) q_s r_s := by
    dsimp only [E]; rwa [finrank_euclideanSpace_fin]
  have hqσ_pair' : IsParabolicSobolevPair (finrank ℝ E) q_σ r_σ := by
    dsimp only [E]; rwa [finrank_euclideanSpace_fin]
  have hκ2_pos : 0 < 2 * (((ENNReal.ofReal 2 * β₁)⁻¹).toReal - (r_s⁻¹).toReal) := by
    rw [hdiff_s]; positivity
  obtain ⟨τ₀, C_init, hτ₀_pos, hτ₀_le_min, hC_init_pos, hbase⟩ :=
    base_energy_from_L2 (p_α := ENNReal.ofReal α') (p_β := ENNReal.ofReal β')
      (α₁ := α₁) (β₁ := β₁) (q_s := q_s) (r_s := r_s)
      hR hτ hμ₁ hμ₂ hμ₃ hβ₁0 hα_s hβ_s hκ2_pos hqs_pair'
  have hτ₀_le1 : τ₀ ≤ 1 := hτ₀_le_min.trans (min_le_right _ _)
  have hτ₀_le_half : τ₀ ≤ τ / 2 := hτ₀_le_min.trans (min_le_left _ _)
  let p_d : ℝ := 2 * ((N : ℝ) + 2) / (N : ℝ)
  let hpair_d : IsParabolicSobolevPair (finrank ℝ E) (ENNReal.ofReal p_d) (ENNReal.ofReal p_d) := by
    dsimp only [E]; rw [finrank_euclideanSpace_fin]; exact isParabolicSobolevPair_diag hN
  let C_d : ℝ := parabolicSobolevConst (volume : Measure E) (ENNReal.ofReal p_d)
    hpair_d.isDirichletGNExponent.1
  let C_σ : ℝ := parabolicSobolevConst (volume : Measure E) q_σ hqσ_pair'.isDirichletGNExponent.1
  let γ_d : ℝ := 2 / (N : ℝ)
  let σ : ℝ := 2 * (1 - (1 / β' + (N : ℝ) / (2 * α'))) / (N : ℝ)
  let α_exp : ℝ := min γ_d σ
  have hα_exp_pos : 0 < α_exp := lt_min (by positivity) hσ_pos
  let M_g : ℝ := μ₂ ^ (1 / β')
  let A_V2 : ℝ := 1 + Real.sqrt (2 + 2 * (8 * caccioppoliCutoffConst / R) ^ 2)
  let K_cut0 : ℝ := 8 * (8 * caccioppoliCutoffConst / R) ^ 2 +
    8 * caccioppoliCutoffConst / τ₀ + 2 * μ₁ ^ 2
  have hC_d_pos : 0 < C_d := parabolicSobolevConst_pos _
  have hC_σ_pos : 0 < C_σ := parabolicSobolevConst_pos _
  have hA_V2_pos : 0 < A_V2 := by dsimp [A_V2]; positivity
  have hK_cut0_pos : 0 < K_cut0 := by
    dsimp [K_cut0]; have := caccioppoliCutoffConst_pos; positivity
  let P_A : ℝ := 4 * K_cut0 * (2 : ℝ) ^ (2 * γ_d) * (C_d * A_V2) ^ (2 + 2 * γ_d)
  let P_B : ℝ := 48 * M_g * (2 : ℝ) ^ (2 + 2 * σ) * (C_σ * A_V2) ^ (2 + 2 * σ)
  let b_A : ℝ := (2 : ℝ) ^ (4 + 4 * γ_d)
  let b_B : ℝ := (2 : ℝ) ^ (4 + 4 * σ)
  let b_geo : ℝ := max b_A b_B
  have hPA_pos : 0 < P_A := by dsimp [P_A]; positivity
  have hPB_nn : 0 ≤ P_B := by dsimp [P_B]; have := Real.rpow_nonneg hμ₂ (1 / β'); positivity
  have hb_gt1 : 1 < b_geo := by
    have h1 : (1 : ℝ) < b_A := by
      dsimp [b_A]; exact Real.one_lt_rpow (by norm_num) (by positivity)
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  set thresh : ℝ := b_geo ^ (-(α_exp⁻¹))
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (zero_lt_one.trans hb_gt1) _
  have hthresh_lt1 : thresh < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hb_gt1 (neg_neg_of_pos (inv_pos.mpr hα_exp_pos))
  set M_A : ℝ := (2 * P_A * C_init ^ γ_d / thresh) ^ (1 / (2 * γ_d))
  set M_B : ℝ := (2 * P_B * C_init ^ σ / thresh) ^ (1 / (2 * σ))
  set M : ℝ := max 1 (max M_A M_B)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge1
  have hMA_bd : P_A * M ^ (-(2 * γ_d)) * C_init ^ γ_d ≤ thresh / 2 := by
    have h1 : M_A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : M_A ^ (2 * γ_d) ≤ M ^ (2 * γ_d) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 (by positivity)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one] at h2
    have h3 : M ^ (-(2 * γ_d)) ≤ (2 * P_A * C_init ^ γ_d / thresh)⁻¹ := by
      rw [Real.rpow_neg hM_pos.le]; exact inv_anti₀ (by positivity) h2
    calc P_A * M ^ (-(2 * γ_d)) * C_init ^ γ_d
        ≤ P_A * (2 * P_A * C_init ^ γ_d / thresh)⁻¹ * C_init ^ γ_d := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hPA_pos.le)
            (Real.rpow_nonneg hC_init_pos.le _)
      _ = thresh / 2 := by
          have hCγ : C_init ^ γ_d ≠ 0 := (Real.rpow_pos_of_pos hC_init_pos _).ne'
          field_simp [hPA_pos.ne', hCγ, hthresh_pos.ne']
  have hMB_bd : P_B * M ^ (-(2 * σ)) * C_init ^ σ ≤ thresh / 2 := by
    by_cases hPB0 : P_B = 0
    · rw [hPB0, zero_mul, zero_mul]; exact div_nonneg hthresh_pos.le zero_le_two
    · have hPB_pos : 0 < P_B := lt_of_le_of_ne hPB_nn (Ne.symm hPB0)
      have h1 : M_B ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      have h2 : M_B ^ (2 * σ) ≤ M ^ (2 * σ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1 (by positivity)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one] at h2
      have h3 : M ^ (-(2 * σ)) ≤ (2 * P_B * C_init ^ σ / thresh)⁻¹ := by
        rw [Real.rpow_neg hM_pos.le]; exact inv_anti₀ (by positivity) h2
      calc P_B * M ^ (-(2 * σ)) * C_init ^ σ
          ≤ P_B * (2 * P_B * C_init ^ σ / thresh)⁻¹ * C_init ^ σ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hPB_pos.le)
              (Real.rpow_nonneg hC_init_pos.le _)
        _ = thresh / 2 := by
            have hCσ : C_init ^ σ ≠ 0 := (Real.rpow_pos_of_pos hC_init_pos _).ne'
            field_simp [hPB_pos.ne', hCσ, hthresh_pos.ne']
  set C_geo : ℝ := (P_A * M ^ (-(2 * γ_d)) * C_init ^ (γ_d - α_exp) +
    P_B * M ^ (-(2 * σ)) * C_init ^ (σ - α_exp))
  have hCgeo_mul : C_geo * C_init ^ α_exp ≤ thresh := by
    have h1 : C_init ^ (γ_d - α_exp) * C_init ^ α_exp = C_init ^ γ_d := by
      rw [← Real.rpow_add hC_init_pos]; congr 1; ring
    have h2 : C_init ^ (σ - α_exp) * C_init ^ α_exp = C_init ^ σ := by
      rw [← Real.rpow_add hC_init_pos]; congr 1; ring
    calc C_geo * C_init ^ α_exp
        = P_A * M ^ (-(2 * γ_d)) * (C_init ^ (γ_d - α_exp) * C_init ^ α_exp) +
            P_B * M ^ (-(2 * σ)) * (C_init ^ (σ - α_exp) * C_init ^ α_exp) := by
          dsimp [C_geo]; ring
      _ = P_A * M ^ (-(2 * γ_d)) * C_init ^ γ_d + P_B * M ^ (-(2 * σ)) * C_init ^ σ := by
          rw [h1, h2]
      _ ≤ thresh / 2 + thresh / 2 := add_le_add hMA_bd hMB_bd
      _ = thresh := add_halves thresh
  refine ⟨2 * M, by linarith, fun b H g v hv hb hH hg_nn hg_meas hg_bd hv_L2 t₀ ht₀ x₀ hx₀ ↦ ?_⟩
  have hbase_t₀ := hbase b H g v hv hb hH hg_nn hg_meas hg_bd hv_L2 t₀ ht₀
  have ht₀_gt_τ₀ : τ₀ < t₀ := by linarith
  let r : ℕ → ℝ := fun m ↦ R / 4 + R / (2 * (2 : ℝ) ^ m)
  let t_lo : ℕ → ℝ := fun m ↦ t₀ - τ₀ / 4 - τ₀ / (4 * (2 : ℝ) ^ m)
  let k : ℕ → ℝ := fun m ↦ M * (2 - 1 / (2 : ℝ) ^ m)
  let Y : ℕ → ℝ := fun m ↦ thresh ^ m * C_init
  have hY_nonneg : ∀ m, 0 ≤ Y m := fun m ↦ mul_nonneg (pow_nonneg hthresh_pos.le m) hC_init_pos.le
  have hY_le_C : ∀ m, Y m ≤ C_init := fun m ↦ by
    have h1 : thresh ^ m ≤ 1 := pow_le_one₀ hthresh_pos.le hthresh_lt1.le
    exact (mul_le_mul_of_nonneg_right h1 hC_init_pos.le).trans_eq (one_mul _)
  have hY_bound : ∀ j : ℕ,
      (∀ t ∈ Ioo (t_lo j) t₀, ∫ x in ball 0 (r j), (max (v t x - k j) 0) ^ 2 ≤ Y j) ∧
      (∫ s in Ioo (t_lo j) t₀, ∫ x in ball 0 (r j),
        (if k j < v s x then ‖∇ (v s) x‖ ^ 2 else 0) ≤ Y j) := by
    intro j
    induction j with
    | zero =>
      have hr0 : r 0 = 3 * R / 4 := by dsimp [r]; ring
      have ht0 : t_lo 0 = t₀ - τ₀ / 2 := by dsimp [t_lo]; ring
      have hk0 : k 0 = M := by dsimp [k]; ring
      have hY0 : Y 0 = C_init := by dsimp [Y]; ring
      rw [hr0, ht0, hk0, hY0]
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · have hpt : ∀ x ∈ ball (0 : E) (3 * R / 4), (max (v t x - M) 0) ^ 2 ≤ (max (v t x) 0) ^ 2 :=
          fun x _ ↦ pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (by linarith)) 2
        have hint : IntegrableOn (fun x ↦ (max (v t x) 0) ^ 2) (ball 0 (3 * R / 4)) volume :=
          ((((continuous_id.max continuous_const).comp_continuousOn
            ((hv.2.1 t (by linarith [ht.1])).continuousOn.mono
              (closedBall_subset_ball (by linarith : 3 * R / 4 < R)))).pow 2).integrableOn_compact
            (isCompact_closedBall 0 (3 * R / 4))).mono_set ball_subset_closedBall
        have hint_M : IntegrableOn (fun x ↦ (max (v t x - M) 0) ^ 2) (ball 0 (3 * R / 4)) volume :=
          ((((continuous_id.max continuous_const).comp_continuousOn
            (((hv.2.1 t (by linarith [ht.1])).continuousOn.mono
              (closedBall_subset_ball (by linarith : 3 * R / 4 < R))).sub
              continuousOn_const)).pow 2).integrableOn_compact
            (isCompact_closedBall 0 (3 * R / 4))).mono_set ball_subset_closedBall
        exact (setIntegral_mono_on hint_M hint measurableSet_ball hpt).trans (hbase_t₀.1 t ht)
      · have hτ₀_lt : τ₀ / 2 < t₀ := by
          have h1 : τ₀ / 2 ≤ τ / 4 := by linarith [hτ₀_le_half]
          linarith
        have hsub_0 : Ioo (t₀ - τ₀ / 2) t₀ ⊆ Ioi 0 := fun s hs ↦ by
          change (0 : ℝ) < s; linarith [hs.1]
        have hsub_BR : Ioo (t₀ - τ₀ / 2) t₀ ×ˢ ball (0 : E) (3 * R / 4) ⊆ Ioi 0 ×ˢ ball 0 R :=
          Set.prod_mono hsub_0 (ball_subset_ball (by linarith))
        have hKcpt : IsCompact (Icc (t₀ - τ₀ / 2) t₀ ×ˢ closedBall (0 : E) (3 * R / 4)) :=
          isCompact_Icc.prod (isCompact_closedBall 0 (3 * R / 4))
        have hKsub : Icc (t₀ - τ₀ / 2) t₀ ×ˢ closedBall (0 : E) (3 * R / 4) ⊆ Ioi 0 ×ˢ ball 0 R :=
          Set.prod_mono (fun s hs ↦ by change (0 : ℝ) < s; linarith [hs.1])
            (closedBall_subset_ball (by linarith))
        obtain ⟨Mgv, hMgv⟩ := hKcpt.exists_bound_of_continuousOn (hv.2.2.1.mono hKsub)
        have hm_int : ∀ c : ℝ, IntegrableOn (fun z : ℝ × E ↦
            if c < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0)
            (Ioo (t₀ - τ₀ / 2) t₀ ×ˢ ball 0 (3 * R / 4)) volume := fun c ↦ by
          have hm1 : AEStronglyMeasurable (fun z : ℝ × E ↦ v z.1 z.2)
              (volume.restrict (Ioo (t₀ - τ₀ / 2) t₀ ×ˢ ball 0 (3 * R / 4))) :=
            (hv.1.mono hsub_BR).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_ball)
          have hm2 : AEStronglyMeasurable (fun z : ℝ × E ↦ ‖∇ (v z.1) z.2‖ ^ 2)
              (volume.restrict (Ioo (t₀ - τ₀ / 2) t₀ ×ˢ ball 0 (3 * R / 4))) :=
            ((hv.2.2.1.mono hsub_BR).norm.pow 2).aestronglyMeasurable
              (measurableSet_Ioo.prod measurableSet_ball)
          have hmi : AEStronglyMeasurable (fun z : ℝ × E ↦
              if c < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0)
              (volume.restrict (Ioo (t₀ - τ₀ / 2) t₀ ×ˢ ball 0 (3 * R / 4))) :=
            (hm2.indicator₀ (nullMeasurableSet_lt (aemeasurable_const (b := c))
              hm1.aemeasurable)).congr
              (Eventually.of_forall fun z ↦ by by_cases h : c < v z.1 z.2 <;> simp [h])
          have hfin : (volume : Measure (ℝ × E))
              (Ioo (t₀ - τ₀ / 2) t₀ ×ˢ ball (0 : E) (3 * R / 4)) < (∞ : ℝ≥0∞) := by
            rw [Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
              Metric.isBounded_ball.measure_lt_top
          have : IsFiniteMeasure
              (volume.restrict (Ioo (t₀ - τ₀ / 2) t₀ ×ˢ ball (0 : E) (3 * R / 4))) :=
            isFiniteMeasure_restrict.mpr hfin.ne
          refine (integrable_const ((max Mgv 0) ^ 2)).mono' hmi ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)]
            with ⟨s, x⟩ ⟨hs, hx⟩
          split_ifs
          · rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hgv := (hMgv (s, x) ⟨⟨hs.1.le, hs.2.le⟩, ball_subset_closedBall hx⟩).trans
              (le_max_left Mgv 0)
            exact pow_le_pow_left₀ (norm_nonneg _) hgv 2
          · rw [norm_zero]; exact sq_nonneg _
        have hM_int := hm_int M
        have h0_int := hm_int 0
        have hEqM : (volume.restrict (Ioo (t₀ - τ₀ / 2) t₀)).prod
            (volume.restrict (ball (0 : E) (3 * R / 4))) =
            volume.restrict (Ioo (t₀ - τ₀ / 2) t₀ ×ˢ ball 0 (3 * R / 4)) := by
          change (volume.restrict _).prod (volume.restrict _) = (volume.prod volume).restrict _
          exact Measure.prod_restrict _ _
        have hM_pr : Integrable (fun z : ℝ × E ↦
            if M < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0)
            ((volume.restrict (Ioo (t₀ - τ₀ / 2) t₀)).prod
              (volume.restrict (ball 0 (3 * R / 4)))) := by rwa [hEqM]
        have h0_pr : Integrable (fun z : ℝ × E ↦
            if 0 < v z.1 z.2 then ‖∇ (v z.1) z.2‖ ^ 2 else 0)
            ((volume.restrict (Ioo (t₀ - τ₀ / 2) t₀)).prod
              (volume.restrict (ball 0 (3 * R / 4)))) := by rwa [hEqM]
        have hle := integral_mono_ae hM_pr h0_pr (Eventually.of_forall fun ⟨s, x⟩ ↦ by
          by_cases hM_v : M < v s x
          · have h0_v : 0 < v s x := lt_trans hM_pos hM_v
            simp [hM_v, h0_v]
          · simp only [hM_v, ↓reduceIte]; split_ifs <;> positivity)
        rw [integral_prod _ hM_pr, integral_prod _ h0_pr] at hle
        exact hle.trans hbase_t₀.2
    | succ j ih =>
      have hstep := degiorgi_iteration_step hN hR hτ₀_pos hτ₀_le1 hμ₁ hμ₂ hM_ge1 ht₀_gt_τ₀
        hσ_pos hβ₁0 hα_σ hβ_σ hqσ_pair' hv hb hH hg_nn hg_meas hg_bd j (hY_nonneg j)
        ih.1 ih.2
      set B_j :=
        4 * K_cut0 * (2 : ℝ) ^ (2 * j) * ((2 : ℝ) ^ (j + 1) / M) ^ (2 * γ_d) *
          (C_d * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * γ_d) * (Y j) ^ (1 + γ_d) +
        48 * M_g * M ^ 2 * ((2 : ℝ) ^ (j + 1) / M) ^ (2 + 2 * σ) *
          (C_σ * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * σ) * (Y j) ^ (1 + σ)
      have hB_le : B_j ≤ Y (j + 1) := by
        have hYj_le : Y j ≤ C_init := hY_le_C j
        have hA_term : 4 * K_cut0 * (2 : ℝ) ^ (2 * j) * ((2 : ℝ) ^ (j + 1) / M) ^ (2 * γ_d) *
            (C_d * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * γ_d) * (Y j) ^ (1 + γ_d) ≤
            (P_A * M ^ (-(2 * γ_d)) * C_init ^ (γ_d - α_exp)) * b_A ^ j *
              (Y j) ^ (1 + α_exp) := by
          have hpow_1 : ((2 : ℝ) ^ (j + 1) / M) ^ (2 * γ_d) =
              (2 : ℝ) ^ (2 * γ_d) * ((2 : ℝ) ^ (2 * γ_d)) ^ j * M ^ (-(2 * γ_d)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), pow_succ,
              Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hM_pos.le,
              ← Real.rpow_neg hM_pos.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ)]
            ring
          have hpow_2 : (C_d * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * γ_d) =
              (C_d * A_V2) ^ (2 + 2 * γ_d) * ((2 : ℝ) ^ (2 + 2 * γ_d)) ^ j := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              mul_comm (j : ℝ)]
          have hpow_3 : (2 : ℝ) ^ (2 * j) * ((2 : ℝ) ^ (2 * γ_d)) ^ j *
              ((2 : ℝ) ^ (2 + 2 * γ_d)) ^ j = b_A ^ j := by
            dsimp [b_A]
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
              ← Real.rpow_add (by norm_num)]
            congr 1; push_cast; ring
          have hY_pow : (Y j) ^ (1 + γ_d) ≤ C_init ^ (γ_d - α_exp) * (Y j) ^ (1 + α_exp) := by
            by_cases hY0 : Y j = 0
            · simp [hY0, Real.zero_rpow (by positivity : (1 + γ_d) ≠ 0),
                Real.zero_rpow (by positivity : (1 + α_exp) ≠ 0)]
            · have hYp : 0 < Y j := lt_of_le_of_ne (hY_nonneg j) (Ne.symm hY0)
              have hexp : 0 ≤ γ_d - α_exp := sub_nonneg.mpr (min_le_left _ _)
              calc (Y j) ^ (1 + γ_d) = (Y j) ^ (γ_d - α_exp) * (Y j) ^ (1 + α_exp) := by
                    rw [← Real.rpow_add hYp]; congr 1; ring
                _ ≤ C_init ^ (γ_d - α_exp) * (Y j) ^ (1 + α_exp) :=
                    mul_le_mul_of_nonneg_right
                      (Real.rpow_le_rpow (hY_nonneg j) hYj_le hexp)
                      (Real.rpow_nonneg (hY_nonneg j) _)
          rw [hpow_1, hpow_2]
          have hrew : 4 * K_cut0 * (2 : ℝ) ^ (2 * j) *
              ((2 : ℝ) ^ (2 * γ_d) * ((2 : ℝ) ^ (2 * γ_d)) ^ j * M ^ (-(2 * γ_d))) *
              ((C_d * A_V2) ^ (2 + 2 * γ_d) * ((2 : ℝ) ^ (2 + 2 * γ_d)) ^ j) =
              P_A * M ^ (-(2 * γ_d)) *
                ((2 : ℝ) ^ (2 * j) * ((2 : ℝ) ^ (2 * γ_d)) ^ j *
                  ((2 : ℝ) ^ (2 + 2 * γ_d)) ^ j) := by dsimp [P_A]; ring
          rw [hrew, hpow_3]
          calc P_A * M ^ (-(2 * γ_d)) * b_A ^ j * (Y j) ^ (1 + γ_d)
              ≤ P_A * M ^ (-(2 * γ_d)) * b_A ^ j *
                  (C_init ^ (γ_d - α_exp) * (Y j) ^ (1 + α_exp)) :=
                mul_le_mul_of_nonneg_left hY_pow (by positivity)
            _ = _ := by ring
        have hB_term : 48 * M_g * M ^ 2 * ((2 : ℝ) ^ (j + 1) / M) ^ (2 + 2 * σ) *
            (C_σ * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * σ) * (Y j) ^ (1 + σ) ≤
            (P_B * M ^ (-(2 * σ)) * C_init ^ (σ - α_exp)) * b_B ^ j *
              (Y j) ^ (1 + α_exp) := by
          have hpow_1 : ((2 : ℝ) ^ (j + 1) / M) ^ (2 + 2 * σ) =
              (2 : ℝ) ^ (2 + 2 * σ) * ((2 : ℝ) ^ (2 + 2 * σ)) ^ j * M ^ (-(2 + 2 * σ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), pow_succ,
              Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hM_pos.le,
              ← Real.rpow_neg hM_pos.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (j : ℝ)]
            ring
          have hpow_2 : (C_σ * A_V2 * (2 : ℝ) ^ j) ^ (2 + 2 * σ) =
              (C_σ * A_V2) ^ (2 + 2 * σ) * ((2 : ℝ) ^ (2 + 2 * σ)) ^ j := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
              mul_comm (j : ℝ)]
          have hM_cancel : M ^ 2 * M ^ (-(2 + 2 * σ)) = M ^ (-(2 * σ)) := by
            rw [← Real.rpow_two, ← Real.rpow_add hM_pos]; congr 1; ring
          have hpow_3 : ((2 : ℝ) ^ (2 + 2 * σ)) ^ j * ((2 : ℝ) ^ (2 + 2 * σ)) ^ j = b_B ^ j := by
            dsimp [b_B]
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; ring
          have hY_pow : (Y j) ^ (1 + σ) ≤ C_init ^ (σ - α_exp) * (Y j) ^ (1 + α_exp) := by
            by_cases hY0 : Y j = 0
            · simp [hY0, Real.zero_rpow (by positivity : (1 + σ) ≠ 0),
                Real.zero_rpow (by positivity : (1 + α_exp) ≠ 0)]
            · have hYp : 0 < Y j := lt_of_le_of_ne (hY_nonneg j) (Ne.symm hY0)
              have hexp : 0 ≤ σ - α_exp := sub_nonneg.mpr (min_le_right _ _)
              calc (Y j) ^ (1 + σ) = (Y j) ^ (σ - α_exp) * (Y j) ^ (1 + α_exp) := by
                    rw [← Real.rpow_add hYp]; congr 1; ring
                _ ≤ C_init ^ (σ - α_exp) * (Y j) ^ (1 + α_exp) :=
                    mul_le_mul_of_nonneg_right
                      (Real.rpow_le_rpow (hY_nonneg j) hYj_le hexp)
                      (Real.rpow_nonneg (hY_nonneg j) _)
          rw [hpow_1, hpow_2]
          have hrew : 48 * M_g * M ^ 2 *
              ((2 : ℝ) ^ (2 + 2 * σ) * ((2 : ℝ) ^ (2 + 2 * σ)) ^ j * M ^ (-(2 + 2 * σ))) *
              ((C_σ * A_V2) ^ (2 + 2 * σ) * ((2 : ℝ) ^ (2 + 2 * σ)) ^ j) =
              P_B * (M ^ 2 * M ^ (-(2 + 2 * σ))) *
                (((2 : ℝ) ^ (2 + 2 * σ)) ^ j * ((2 : ℝ) ^ (2 + 2 * σ)) ^ j) := by
            dsimp [P_B]; ring
          rw [hrew, hM_cancel, hpow_3]
          calc P_B * M ^ (-(2 * σ)) * b_B ^ j * (Y j) ^ (1 + σ)
              ≤ P_B * M ^ (-(2 * σ)) * b_B ^ j *
                  (C_init ^ (σ - α_exp) * (Y j) ^ (1 + α_exp)) :=
                mul_le_mul_of_nonneg_left hY_pow (by positivity)
            _ = _ := by ring
        have hBA : b_A ^ j ≤ b_geo ^ j := pow_le_pow_left₀ (by positivity) (le_max_left _ _) j
        have hBB : b_B ^ j ≤ b_geo ^ j := pow_le_pow_left₀ (by positivity) (le_max_right _ _) j
        have hC_step : B_j ≤ C_geo * b_geo ^ j * (Y j) ^ (1 + α_exp) := by
          have h1 : (P_A * M ^ (-(2 * γ_d)) * C_init ^ (γ_d - α_exp)) * b_A ^ j *
              (Y j) ^ (1 + α_exp) ≤
              (P_A * M ^ (-(2 * γ_d)) * C_init ^ (γ_d - α_exp)) * b_geo ^ j *
              (Y j) ^ (1 + α_exp) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBA (by positivity))
              (Real.rpow_nonneg (hY_nonneg j) _)
          have h2 : (P_B * M ^ (-(2 * σ)) * C_init ^ (σ - α_exp)) * b_B ^ j *
              (Y j) ^ (1 + α_exp) ≤
              (P_B * M ^ (-(2 * σ)) * C_init ^ (σ - α_exp)) * b_geo ^ j *
              (Y j) ^ (1 + α_exp) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBB
              (mul_nonneg (mul_nonneg hPB_nn (Real.rpow_nonneg hM_pos.le _))
                (Real.rpow_nonneg hC_init_pos.le _)))
              (Real.rpow_nonneg (hY_nonneg j) _)
          dsimp only [C_geo]
          linarith [hA_term, hB_term, h1, h2]
        have hgeom : C_geo * b_geo ^ j * (Y j) ^ (1 + α_exp) ≤ Y (j + 1) := by
          have hb_pos : 0 < b_geo := zero_lt_one.trans hb_gt1
          have h1 : (Y j) ^ (1 + α_exp) =
              (thresh ^ α_exp) ^ j * (thresh ^ j * C_init ^ (1 + α_exp)) := by
            dsimp only [Y]
            have hpow_j : (thresh ^ (j : ℝ)) ^ (1 + α_exp) = (thresh ^ α_exp) ^ j * thresh ^ j := by
              rw [← Real.rpow_mul hthresh_pos.le,
                show (j : ℝ) * (1 + α_exp) = α_exp * (j : ℝ) + (j : ℝ) by ring,
                Real.rpow_add hthresh_pos, Real.rpow_mul hthresh_pos.le,
                Real.rpow_natCast, Real.rpow_natCast]
            rw [Real.mul_rpow (pow_nonneg hthresh_pos.le j) hC_init_pos.le,
              ← Real.rpow_natCast thresh j, hpow_j, Real.rpow_natCast]
            ring
          have h2 : b_geo * thresh ^ α_exp = 1 := by
            dsimp [thresh]
            rw [← Real.rpow_mul hb_pos.le, neg_mul, inv_mul_cancel₀ hα_exp_pos.ne',
              Real.rpow_neg hb_pos.le, Real.rpow_one, mul_inv_cancel₀ hb_pos.ne']
          have h3 : b_geo ^ j * (thresh ^ α_exp) ^ j = 1 := by rw [← mul_pow, h2, one_pow]
          calc C_geo * b_geo ^ j * (Y j) ^ (1 + α_exp)
              = C_geo * (b_geo ^ j * (thresh ^ α_exp) ^ j) *
                  (thresh ^ j * (C_init * C_init ^ α_exp)) := by
                rw [h1, Real.rpow_add hC_init_pos, Real.rpow_one]; ring
            _ = (C_geo * C_init ^ α_exp) * thresh ^ j * C_init := by rw [h3]; ring
            _ ≤ thresh * thresh ^ j * C_init :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hCgeo_mul (pow_nonneg hthresh_pos.le j))
                  hC_init_pos.le
            _ = Y (j + 1) := by dsimp [Y]; rw [pow_succ]; ring
        exact hC_step.trans hgeom
      exact ⟨fun t ht ↦ (hstep.1 t ht).trans hB_le, hstep.2.trans hB_le⟩
  by_contra hgt
  push Not at hgt
  set δ : ℝ := v t₀ x₀ - 2 * M
  have hδ_pos : 0 < δ := sub_pos.mpr hgt
  have hmem0 : (t₀, x₀) ∈ Ioi 0 ×ˢ ball 0 R :=
    ⟨lt_trans hτ₀_pos ht₀_gt_τ₀, ball_subset_ball (by linarith) hx₀⟩
  have hcont_at : ContinuousAt (Function.uncurry v) (t₀, x₀) :=
    hv.1.continuousAt (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_ball) hmem0)
  obtain ⟨ρ_x, hρ_x_pos, hρ_x_sub⟩ : ∃ ρ_x > 0, ball x₀ ρ_x ⊆ ball (0 : E) (R / 4) :=
    Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hx₀)
  obtain ⟨ρ, hρ_pos, hρ_near⟩ :=
    Metric.continuousAt_iff.mp hcont_at (δ / 2) (by positivity)
  set ε_t : ℝ := min (τ₀ / 8) (ρ / 2)
  set ε_x : ℝ := min ρ_x (ρ / 2)
  have hεt_pos : 0 < ε_t := lt_min (by positivity) (by positivity)
  have hεx_pos : 0 < ε_x := lt_min hρ_x_pos (by positivity)
  have hv_ge : ∀ t ∈ Ioo (t₀ - ε_t) t₀, ∀ x ∈ ball x₀ ε_x, 2 * M + δ / 2 ≤ v t x := by
    intro t ht x hx
    have hd : dist (t, x) (t₀, x₀) < ρ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, abs_lt]
        have hε_le : ε_t ≤ ρ / 2 := min_le_right (τ₀ / 8) (ρ / 2)
        constructor <;> linarith [ht.1, ht.2]
      · have hεx_le : ε_x ≤ ρ / 2 := min_le_right ρ_x (ρ / 2)
        linarith [mem_ball.mp hx]
    have hvd := hρ_near hd
    rw [Real.dist_eq, abs_lt] at hvd
    dsimp [Function.uncurry, δ] at hvd ⊢
    linarith [hvd.1]
  have hball_vol : 0 < (volume (ball x₀ ε_x)).toReal := by
    rw [ENNReal.toReal_pos_iff]
    exact ⟨(Metric.measure_ball_pos volume x₀ hεx_pos), Metric.isBounded_ball.measure_lt_top⟩
  have hY_lim : Tendsto Y atTop (𝓝 0) := by
    simpa only [Y, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hthresh_pos.le hthresh_lt1).mul_const C_init
  obtain ⟨j, hj⟩ := (hY_lim.eventually (gt_mem_nhds (by positivity :
    0 < (δ / 2) ^ 2 * (volume (ball x₀ ε_x)).toReal))).exists
  have ht_lo_lt : t_lo j < t₀ := by
    dsimp [t_lo]
    have h1 : 0 < τ₀ / 4 := by positivity
    have h2 : 0 < τ₀ / (4 * (2 : ℝ) ^ j) := by positivity
    linarith
  have ht_lo_pos : 0 < t_lo j := by
    dsimp [t_lo]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h2 : τ₀ / (4 * (2 : ℝ) ^ j) ≤ τ₀ / 4 :=
      div_le_div_of_nonneg_left hτ₀_pos.le (by norm_num) (by linarith)
    linarith
  have hr_j_lt : r j < R := by
    dsimp [r]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have h2 : R / (2 * (2 : ℝ) ^ j) ≤ R / 2 := div_le_div_of_nonneg_left hR.le two_pos (by linarith)
    linarith
  set t₁ : ℝ := (max (t₀ - ε_t) (t_lo j) + t₀) / 2
  have ht₁_gt_lo : t_lo j < t₁ := by
    dsimp [t₁]; linarith [le_max_right (t₀ - ε_t) (t_lo j)]
  have ht₁_gt_ε : t₀ - ε_t < t₁ := by
    dsimp [t₁]; linarith [le_max_left (t₀ - ε_t) (t_lo j)]
  have ht₁_lt : t₁ < t₀ := by dsimp [t₁]; linarith [max_lt (by linarith : t₀ - ε_t < t₀) ht_lo_lt]
  have hsub_x : ball x₀ ε_x ⊆ ball (0 : E) (r j) :=
    (ball_subset_ball (min_le_left _ _)).trans
      (hρ_x_sub.trans (ball_subset_ball
        (by dsimp [r]; linarith [show 0 ≤ R / (2 * (2 : ℝ) ^ j) by positivity])))
  have hlow_int : (δ / 2) ^ 2 * (volume (ball x₀ ε_x)).toReal ≤
      ∫ x in ball 0 (r j), (max (v t₁ x - k j) 0) ^ 2 := by
    have hpt : ∀ x ∈ ball x₀ ε_x, (δ / 2) ^ 2 ≤ (max (v t₁ x - k j) 0) ^ 2 := fun x hx ↦ by
      have hk_le : k j ≤ 2 * M := by
        dsimp [k]; have hpos : 0 ≤ 1 / (2 : ℝ) ^ j := by positivity
        linarith [mul_nonneg hM_pos.le hpos]
      have hvx := hv_ge t₁ ⟨ht₁_gt_ε, ht₁_lt⟩ x hx
      have h1 : δ / 2 ≤ v t₁ x - k j := by linarith
      exact pow_le_pow_left₀ (by positivity) (h1.trans (le_max_left _ _)) 2
    have hint_j : IntegrableOn (fun x ↦ (max (v t₁ x - k j) 0) ^ 2) (ball 0 (r j)) volume :=
      ((((continuous_id.max continuous_const).comp_continuousOn
        (((hv.2.1 t₁ (lt_trans ht_lo_pos ht₁_gt_lo)).continuousOn.mono
          (closedBall_subset_ball hr_j_lt)).sub continuousOn_const)).pow 2).integrableOn_compact
        (isCompact_closedBall 0 (r j))).mono_set ball_subset_closedBall
    have hmono1 : ∫ x in ball x₀ ε_x, (δ / 2) ^ 2 ≤
        ∫ x in ball x₀ ε_x, (max (v t₁ x - k j) 0) ^ 2 :=
      setIntegral_mono_on (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne))
        (hint_j.mono_set hsub_x) measurableSet_ball hpt
    have hmono2 : ∫ x in ball x₀ ε_x, (max (v t₁ x - k j) 0) ^ 2 ≤
        ∫ x in ball 0 (r j), (max (v t₁ x - k j) 0) ^ 2 :=
      setIntegral_mono_set hint_j (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hsub_x)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm] at hmono1
    exact hmono1.trans hmono2
  linarith [hlow_int, (hY_bound j).1 t₁ ⟨ht₁_gt_lo, ht₁_lt⟩, hj]

end UpperBound

/-! ### Main Interior Parabolic De Giorgi Theorems, Witness, and Counterexample -/

section MainTheorems

/-- **Interior parabolic De Giorgi `L^∞` regularity theorem** (Giga--Kohn / LSU Ch. III §§7--8).
Let `v` solve `∂_t v - Δ v + ⟪b, ∇ v⟫ = H` classically on `Ioi 0 ×ˢ ball 0 R ⊆ ℝ × ℝ^N` (`N ≥ 1`)
with bounded drift `‖b‖ ≤ μ₁` and linear-growth forcing `|H| ≤ g (|v| + 1)` controlled in the
subcritical anisotropic class `L^{α', β'}` (`1 ≤ α'`, `0 < β'`, `1 / β' + N / (2 α') < 1`), and
unit-slab `L^2` bound `‖v‖_{L^2((t, t + 1) × B_R)} ≤ √μ₃`. Then there exists a uniform constant
`C > 0` depending only on `(N, R, τ, α', β', μ₁, μ₂, μ₃)` such that `|v t x| ≤ C` for all
`t > τ` and `x ∈ ball 0 (R / 4)`. -/
theorem exists_interior_parabolic_linfty_bound {N : ℕ} {R τ α' β' μ₁ μ₂ μ₃ : ℝ}
    (hN : 1 ≤ N) (hR : 0 < R) (hτ : 0 < τ) (hα' : 1 ≤ α') (hβ' : 0 < β')
    (hsub : 1 / β' + (N : ℝ) / (2 * α') < 1)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃) :
    let E := EuclideanSpace ℝ (Fin N)
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ → E → E) (H g v : ℝ → E → ℝ),
        IsClassicalParabolicDriftSolOn R b H v →
        (∀ t > 0, ∀ x ∈ ball 0 R, ‖b t x‖ ≤ μ₁) →
        (∀ t > 0, ∀ x ∈ ball 0 R, |H t x| ≤ g t x * (|v t x| + 1)) →
        (∀ t > 0, ∀ x ∈ ball 0 R, 0 ≤ g t x) →
        AEStronglyMeasurable (Function.uncurry g)
          ((volume.restrict (Ioi 0)).prod (volume.restrict (ball 0 R))) →
        (∀ t > 0, eMixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1)
          (ENNReal.ofReal α') (ENNReal.ofReal β')
          (volume.restrict (ball 0 R)) (volume.restrict (Ioo t (t + 1))) ≤
          ENNReal.ofReal (μ₂ ^ (1 / β'))) →
        (∀ t > 0, eLpNorm (Function.uncurry v) 2
          ((volume.restrict (Ioo t (t + 1))).prod (volume.restrict (ball 0 R))) ≤
          ENNReal.ofReal (Real.sqrt μ₃)) →
        ∀ t > τ, ∀ x ∈ ball 0 (R / 4), |v t x| ≤ C := by
  intro E
  obtain ⟨C, hC_pos, hC_up⟩ :=
    exists_interior_parabolic_upper_bound hN hR hτ hα' hβ' hsub hμ₁ hμ₂ hμ₃
  refine ⟨C, hC_pos, fun b H g v hv hb hH hg_nn hg_meas hg_bd hv_L2 t ht x hx ↦ ?_⟩
  have hpos := hC_up b H g v hv hb hH hg_nn hg_meas hg_bd hv_L2 t ht x hx
  have hv_neg : IsClassicalParabolicDriftSolOn R b (fun t x ↦ -H t x) (fun t x ↦ -v t x) := hv.neg
  have hH_neg : ∀ t > 0, ∀ x ∈ ball (0 : E) R, |-H t x| ≤ g t x * (|-v t x| + 1) := by
    intro s hs y hy; simpa only [abs_neg] using hH s hs y hy
  have hv_neg_L2 : ∀ t > 0, eLpNorm (Function.uncurry (fun s y ↦ -v s y)) 2
      ((volume.restrict (Ioo t (t + 1))).prod (volume.restrict (ball 0 R))) ≤
      ENNReal.ofReal (Real.sqrt μ₃) := by
    intro s hs
    have heq : Function.uncurry (fun s y ↦ -v s y) = -Function.uncurry v := rfl
    rw [heq, eLpNorm_neg]
    exact hv_L2 s hs
  have hneg := hC_up b (fun t x ↦ -H t x) g (fun t x ↦ -v t x)
    hv_neg hb hH_neg hg_nn hg_meas hg_bd hv_neg_L2 t ht x hx
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- **Time-shifted interior parabolic De Giorgi `L^∞` regularity theorem** on `Ioi s₀ ×ˢ ball 0 R`.
The uniform interior bound `C > 0` is completely independent of the initial time `s₀`. -/
theorem exists_interior_parabolic_linfty_bound_Ioi {N : ℕ} {R τ α' β' μ₁ μ₂ μ₃ : ℝ}
    (hN : 1 ≤ N) (hR : 0 < R) (hτ : 0 < τ) (hα' : 1 ≤ α') (hβ' : 0 < β')
    (hsub : 1 / β' + (N : ℝ) / (2 * α') < 1)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 ≤ μ₃) :
    let E := EuclideanSpace ℝ (Fin N)
    ∃ C : ℝ, 0 < C ∧
      ∀ (s₀ : ℝ) (b : ℝ → E → E) (H g v : ℝ → E → ℝ),
        IsClassicalParabolicDriftSolOnIoi s₀ R b H v →
        (∀ t > s₀, ∀ x ∈ ball 0 R, ‖b t x‖ ≤ μ₁) →
        (∀ t > s₀, ∀ x ∈ ball 0 R, |H t x| ≤ g t x * (|v t x| + 1)) →
        (∀ t > s₀, ∀ x ∈ ball 0 R, 0 ≤ g t x) →
        AEStronglyMeasurable (Function.uncurry g)
          ((volume.restrict (Ioi s₀)).prod (volume.restrict (ball 0 R))) →
        (∀ t > s₀, eMixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1)
          (ENNReal.ofReal α') (ENNReal.ofReal β')
          (volume.restrict (ball 0 R)) (volume.restrict (Ioo t (t + 1))) ≤
          ENNReal.ofReal (μ₂ ^ (1 / β'))) →
        (∀ t > s₀, eLpNorm (Function.uncurry v) 2
          ((volume.restrict (Ioo t (t + 1))).prod (volume.restrict (ball 0 R))) ≤
          ENNReal.ofReal (Real.sqrt μ₃)) →
        ∀ t > s₀ + τ, ∀ x ∈ ball 0 (R / 4), |v t x| ≤ C := by
  intro E
  obtain ⟨C, hC_pos, hC_bd⟩ :=
    exists_interior_parabolic_linfty_bound hN hR hτ hα' hβ' hsub hμ₁ hμ₂ hμ₃
  refine ⟨C, hC_pos, fun s₀ b H g v hv hb hH hg_nn hg_meas hg_bd hv_L2 t ht x hx ↦ ?_⟩
  let b' : ℝ → E → E := fun s y ↦ b (s + s₀) y
  let H' : ℝ → E → ℝ := fun s y ↦ H (s + s₀) y
  let g' : ℝ → E → ℝ := fun s y ↦ g (s + s₀) y
  let v' : ℝ → E → ℝ := fun s y ↦ v (s + s₀) y
  have hv' : IsClassicalParabolicDriftSolOn R b' H' v' := hv.timeShift
  have hshift_mp : MeasurePreserving (fun s : ℝ ↦ s + s₀) volume volume :=
    measurePreserving_add_right volume s₀
  have hg'_meas : AEStronglyMeasurable (Function.uncurry g')
      ((volume.restrict (Ioi 0)).prod (volume.restrict (ball 0 R))) := by
    have hpre : (fun r : ℝ ↦ r + s₀) ⁻¹' Ioi s₀ = Ioi 0 := by
      ext r; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
    have hmp : MeasurePreserving (fun r : ℝ ↦ r + s₀)
        (volume.restrict (Ioi 0)) (volume.restrict (Ioi s₀)) := by
      rw [← hpre]; exact hshift_mp.restrict_preimage measurableSet_Ioi
    have hmp2 : MeasurePreserving (fun z : ℝ × E ↦ (z.1 + s₀, z.2))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (ball 0 R)))
        ((volume.restrict (Ioi s₀)).prod (volume.restrict (ball 0 R))) :=
      hmp.prod (MeasurePreserving.id _)
    exact hg_meas.comp_measurePreserving hmp2
  have hg'_bd : ∀ s > 0, eMixedLpNorm (fun z : E × ℝ ↦ g' z.2 z.1)
      (ENNReal.ofReal α') (ENNReal.ofReal β')
      (volume.restrict (ball 0 R)) (volume.restrict (Ioo s (s + 1))) ≤
      ENNReal.ofReal (μ₂ ^ (1 / β')) := by
    intro s hs
    have hpre : (fun r : ℝ ↦ r + s₀) ⁻¹' Ioo (s + s₀) (s + s₀ + 1) = Ioo s (s + 1) := by
      ext r; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
        constructor <;> linarith
    have hmp : MeasurePreserving (fun r : ℝ ↦ r + s₀)
        (volume.restrict (Ioo s (s + 1))) (volume.restrict (Ioo (s + s₀) (s + s₀ + 1))) := by
      rw [← hpre]; exact hshift_mp.restrict_preimage measurableSet_Ioo
    have heq : eMixedLpNorm (fun z : E × ℝ ↦ g' z.2 z.1)
          (ENNReal.ofReal α') (ENNReal.ofReal β')
          (volume.restrict (ball 0 R)) (volume.restrict (Ioo s (s + 1))) =
        eMixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1)
          (ENNReal.ofReal α') (ENNReal.ofReal β')
          (volume.restrict (ball 0 R)) (volume.restrict (Ioo (s + s₀) (s + s₀ + 1))) := by
      rw [eMixedLpNorm_def, eMixedLpNorm_def]
      let Φ : ℝ → ℝ≥0∞ := fun r ↦ eLpNorm (fun x : E ↦ g r x) (ENNReal.ofReal α')
        (volume.restrict (ball 0 R))
      have hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Ioo (s + s₀) (s + s₀ + 1))) := by
        have hsub_s₀ : Ioo (s + s₀) (s + s₀ + 1) ⊆ Ioi s₀ := fun r hr ↦ lt_trans (by linarith) hr.1
        have hm := (hg_meas.mono_measure (Measure.prod_mono
          (Measure.restrict_mono hsub_s₀ le_rfl) le_rfl)).prod_swap
        exact hm.eLpNorm_prod_left
      exact eLpNorm_comp_measurePreserving hΦ_meas hmp
    rw [heq]; exact hg_bd (s + s₀) (by linarith)
  have hv'_L2 : ∀ s > 0, eLpNorm (Function.uncurry v') 2
      ((volume.restrict (Ioo s (s + 1))).prod (volume.restrict (ball 0 R))) ≤
      ENNReal.ofReal (Real.sqrt μ₃) := by
    intro s hs
    have hpre : (fun r : ℝ ↦ r + s₀) ⁻¹' Ioo (s + s₀) (s + s₀ + 1) = Ioo s (s + 1) := by
      ext r; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;>
        constructor <;> linarith
    have hmp : MeasurePreserving (fun r : ℝ ↦ r + s₀)
        (volume.restrict (Ioo s (s + 1))) (volume.restrict (Ioo (s + s₀) (s + s₀ + 1))) := by
      rw [← hpre]; exact hshift_mp.restrict_preimage measurableSet_Ioo
    have hmp2 : MeasurePreserving (fun z : ℝ × E ↦ (z.1 + s₀, z.2))
        ((volume.restrict (Ioo s (s + 1))).prod (volume.restrict (ball 0 R)))
        ((volume.restrict (Ioo (s + s₀) (s + s₀ + 1))).prod (volume.restrict (ball 0 R))) :=
      hmp.prod (MeasurePreserving.id _)
    have hm_v : AEStronglyMeasurable (Function.uncurry v)
        ((volume.restrict (Ioo (s + s₀) (s + s₀ + 1))).prod (volume.restrict (ball 0 R))) := by
      have hM : (volume.restrict (Ioo (s + s₀) (s + s₀ + 1))).prod
          (volume.restrict (ball (0 : E) R)) =
          volume.restrict (Ioo (s + s₀) (s + s₀ + 1) ×ˢ ball 0 R) := by
        change (volume.restrict _).prod (volume.restrict _) = (volume.prod volume).restrict _
        exact Measure.prod_restrict _ _
      rw [hM]
      have hsub_s₀ : Ioo (s + s₀) (s + s₀ + 1) ×ˢ ball (0 : E) R ⊆ Ioi s₀ ×ˢ ball 0 R :=
        Set.prod_mono (fun r hr ↦ lt_trans (by linarith : s₀ < s + s₀) hr.1) subset_rfl
      exact (hv.1.mono hsub_s₀).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_ball)
    rw [show Function.uncurry v' = (Function.uncurry v) ∘ fun z : ℝ × E ↦ (z.1 + s₀, z.2) from rfl,
      eLpNorm_comp_measurePreserving hm_v hmp2]
    exact hv_L2 (s + s₀) (by linarith)
  have hbd := hC_bd b' H' g' v' hv'
    (fun s hs y hy ↦ hb (s + s₀) (by linarith) y hy)
    (fun s hs y hy ↦ hH (s + s₀) (by linarith) y hy)
    (fun s hs y hy ↦ hg_nn (s + s₀) (by linarith) y hy)
    hg'_meas hg'_bd hv'_L2 (t - s₀) (by linarith) x hx
  simpa only [v', sub_add_cancel] using hbd

/-- **Active non-vacuity witness**: `v(t, x) = exp(-t)` solves `∂_t v - Δ v = -v` classically on
`Ioi 0 ×ˢ ball 0 1` in `ℝ^1` and satisfies all hypotheses of
`exists_interior_parabolic_linfty_bound`. -/
theorem exists_interior_parabolic_linfty_positive_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    let b : ℝ → E → E := fun _ _ ↦ 0
    let H : ℝ → E → ℝ := fun t _ ↦ -Real.exp (-t)
    let g : ℝ → E → ℝ := fun _ _ ↦ 1
    let v : ℝ → E → ℝ := fun t _ ↦ Real.exp (-t)
    IsClassicalParabolicDriftSolOn 1 b H v ∧
    (∀ t > 0, ∀ x ∈ ball (0 : E) 1, ‖b t x‖ ≤ 0) ∧
    (∀ t > 0, ∀ x ∈ ball (0 : E) 1, |H t x| ≤ g t x * (|v t x| + 1)) ∧
    (∀ t > 0, ∀ x ∈ ball (0 : E) 1, 0 ≤ g t x) ∧
    AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (ball (0 : E) 1))) ∧
    (∀ t > 0, eMixedLpNorm (fun z : E × ℝ ↦ g z.2 z.1)
      (ENNReal.ofReal 2) (ENNReal.ofReal 4)
      (volume.restrict (ball 0 1)) (volume.restrict (Ioo t (t + 1))) ≤
      ENNReal.ofReal ((volume (ball (0 : E) 1)).toReal ^ (1 / (2 : ℝ)))) ∧
    (∀ t > 0, eLpNorm (Function.uncurry v) 2
      ((volume.restrict (Ioo t (t + 1))).prod (volume.restrict (ball 0 1))) ≤
      ENNReal.ofReal (Real.sqrt ((volume (ball (0 : E) 1)).toReal))) := by
  intro E b H g v
  have hv_sol : IsClassicalParabolicDriftSolOn 1 b H v := by
    refine ⟨(Real.continuous_exp.comp continuous_fst.neg).continuousOn,
      fun _ _ ↦ contDiffOn_const, ?_, ?_, fun t _ ↦ -Real.exp (-t),
      (Real.continuous_exp.comp continuous_fst.neg).neg.continuousOn, fun t _ _ _ ↦ ?_,
      fun t _ x _ ↦ ?_⟩
    · refine (continuousOn_const (c := (0 : E))).congr fun z _ ↦ ?_
      change ∇ (fun _ : E ↦ Real.exp (-z.1)) z.2 = (0 : E)
      rw [TauCeti.gradient_eq_zero_iff]; simp
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun z _ ↦ ?_
      change Δ (fun _ : E ↦ Real.exp (-z.1)) z.2 = (0 : ℝ)
      simp [laplacian_const]
    · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa only [Function.comp_def, mul_neg, mul_one, neg_mul] using
          (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      exact hd
    · change -Real.exp (-t) - Δ (fun _ : E ↦ Real.exp (-t)) x +
        ⟪(0 : E), ∇ (fun _ : E ↦ Real.exp (-t)) x⟫_ℝ = -Real.exp (-t)
      simp [laplacian_const]
  refine ⟨hv_sol, fun _ _ _ _ ↦ by dsimp [b]; simp, fun t _ _ _ ↦ ?_, fun _ _ _ _ ↦ zero_le_one,
    aestronglyMeasurable_const, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp [H, g, v]
    rw [abs_neg, abs_of_pos (Real.exp_pos _), one_mul]
    linarith
  · have : IsFiniteMeasure (volume.restrict (ball (0 : E) 1)) :=
      isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (Ioo t (t + 1))) :=
      isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hrect := eMixedLpNorm_indicator_prod_le
      (μ := (volume : Measure E).restrict (ball 0 1))
      (ν := (volume : Measure ℝ).restrict (Ioo t (t + 1)))
      MeasurableSet.univ MeasurableSet.univ (ENNReal.ofReal 2) (ENNReal.ofReal 4)
    have hμ_u : ((volume : Measure E).restrict (ball 0 1)) univ = volume (ball (0 : E) 1) := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    have hν_u : ((volume : Measure ℝ).restrict (Ioo t (t + 1))) univ = 1 := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
        show t + 1 - t = 1 by ring, ENNReal.ofReal_one]
    simp only [univ_prod_univ, indicator_univ, hμ_u, hν_u, ENNReal.one_rpow, mul_one,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at hrect
    refine hrect.trans_eq ?_
    rw [one_div, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne]
  · let μQ := (volume.restrict (Ioo t (t + 1))).prod (volume.restrict (ball (0 : E) 1))
    have hM : μQ = volume.restrict (Ioo t (t + 1) ×ˢ ball (0 : E) 1) := by
      change (volume.restrict _).prod (volume.restrict _) = (volume.prod volume).restrict _
      exact Measure.prod_restrict _ _
    have : IsFiniteMeasure μQ := by
      rw [hM]; refine isFiniteMeasure_restrict.mpr ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        Metric.isBounded_ball.measure_lt_top).ne
    have hv_m : AEStronglyMeasurable (Function.uncurry v) μQ := by
      rw [hM]
      exact (Real.continuous_exp.comp continuous_fst.neg).continuousOn.aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_ball)
    have hsq_le : ∀ᵐ z ∂μQ, ‖Function.uncurry v z‖ ^ 2 ≤ (1 : ℝ) := by
      rw [hM]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)]
        with ⟨s, _⟩ ⟨hs, _⟩
      have hs_pos : 0 ≤ s := (lt_trans ht hs.1).le
      have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      change ‖Real.exp (-s)‖ ^ 2 ≤ 1
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp 2).trans_eq (one_pow 2)
    have hsq_int : Integrable (fun z ↦ ‖Function.uncurry v z‖ ^ 2) μQ :=
      (integrable_const (1 : ℝ)).mono' (hv_m.norm.pow 2)
        (hsq_le.mono fun z hz ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
    have hint_le : ∫ z, ‖Function.uncurry v z‖ ^ 2 ∂μQ ≤ (volume (ball (0 : E) 1)).toReal := by
      have h1 := integral_mono_ae hsq_int (integrable_const (1 : ℝ)) hsq_le
      rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, ← univ_prod_univ,
        Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
        show t + 1 - t = 1 by ring, ENNReal.ofReal_one, one_mul] at h1
      exact h1
    exact eLpNorm_two_le_ofReal_sqrt hv_m hsq_int hint_le

/-- **Sharpness counterexample**: If the unit-slab `L^2` bound `μ₃` on `v` is omitted, no uniform
interior `L^∞` bound `C` can hold (tested by constant solutions `v(t, x) = K`). -/
theorem not_exists_interior_parabolic_linfty_bound_without_L2 :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (H g v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
        IsClassicalParabolicDriftSolOn 1 b H v →
        (∀ t > 0, ∀ x ∈ ball 0 1, ‖b t x‖ ≤ 0) →
        (∀ t > 0, ∀ x ∈ ball 0 1, |H t x| ≤ g t x * (|v t x| + 1)) →
        (∀ t > 0, ∀ x ∈ ball 0 1, 0 ≤ g t x) →
        (∀ t > 0, ∀ x ∈ ball 0 1, g t x = 0) →
        ∀ t > 1, ∀ x ∈ ball 0 (1 / 4), |v t x| ≤ C := by
  rintro ⟨C, _, hC⟩
  let E := EuclideanSpace ℝ (Fin 1)
  have hsol : IsClassicalParabolicDriftSolOn 1 (fun _ (_ : E) ↦ (0 : E))
      (fun _ _ ↦ 0) (fun _ _ ↦ C + 1) := by
    refine ⟨continuousOn_const, fun _ _ ↦ contDiffOn_const, ?_, ?_,
      fun _ _ ↦ 0, continuousOn_const, fun t _ _ _ ↦ hasDerivAt_const t (C + 1),
      fun t _ x _ ↦ ?_⟩
    · refine (continuousOn_const (c := (0 : E))).congr fun z _ ↦ ?_
      change ∇ (fun _ : E ↦ C + 1) z.2 = (0 : E)
      rw [TauCeti.gradient_eq_zero_iff]; simp
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun z _ ↦ ?_
      change Δ (fun _ : E ↦ C + 1) z.2 = (0 : ℝ)
      simp [laplacian_const]
    · change (0 : ℝ) - Δ (fun _ : E ↦ C + 1) x + ⟪(0 : E), ∇ (fun _ : E ↦ C + 1) x⟫_ℝ = 0
      simp [laplacian_const]
  have hbd := hC (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ C + 1)
    hsol (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ rfl) 2 (by norm_num) 0 (by simp)
  have h1 : |C + 1| ≤ C := hbd
  linarith [le_abs_self (C + 1)]

end MainTheorems

end PDE
