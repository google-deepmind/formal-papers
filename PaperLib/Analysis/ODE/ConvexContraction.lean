/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.WeakPairing

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Logarithmic-Norm Incremental Contraction on Open Convex Domains

Proves the nonlinear incremental contraction theorem for locally Lipschitz vector fields on open
convex subsets of finite-dimensional real normed spaces via Rademacher's theorem, Haar measure
disintegration along line segments, and the Bochner-integral Jensen inequality for the operator
logarithmic norm (Bullo, *Contraction Theory for Dynamical Systems*, Theorem 3.7).

## Main declarations

* `ODE.normTangentPos_sub_le_of_ae_logNorm_le`: directional norm tangent incremental bound
  `NormedSpace.normTangentPos (x - y) (F x - F y) ≤ c_F * ‖x - y‖` on an open convex set `D`.
* `ODE.weakPairing_sub_le_of_ae_logNorm_le`: compatible weak-pairing incremental contraction
  `wp (F x - F y) (x - y) ≤ c_F * ‖x - y‖ ^ 2` for any compatible weak pairing `wp`.
* `ODE.weakPairing_sub_le_linear_witness`: nontrivial witness on `ℝ` confirming sharpness of the
  contraction constant `c_F`.

## References

* Emiliano Dall'Anese, *Local Safety Filters for Networked Systems via Two-Time-Scale Design*,
  arXiv:2603.03632 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace ODE

section ConvexContraction

private lemma lipschitzWith_one_normTangentPos_right {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    LipschitzWith 1 (NormedSpace.normTangentPos v) := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  have hle : ∀ a b : E, NormedSpace.normTangentPos v a - NormedSpace.normTangentPos v b ≤
      ‖a - b‖ := fun a b ↦ by
    have hadd := NormedSpace.normTangentPos_add_le v b (a - b)
    rw [add_sub_cancel] at hadd
    linarith [NormedSpace.normTangentPos_le_norm v (a - b)]
  exact abs_sub_le_iff.mpr ⟨hle u₁ u₂, by rw [norm_sub_rev]; exact hle u₂ u₁⟩

private lemma exists_ball_lipschitzOnWith_segment {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) {F : E → E}
    (hF_lip : ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith C F s)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ≥0,
      Metric.ball y δ ⊆ D ∧
      ∀ y' ∈ Metric.ball y δ,
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ r' > (0 : ℝ),
          Metric.ball (y' + t • (x - y)) r' ⊆ D ∧
          LipschitzOnWith C F (Metric.ball (y' + t • (x - y)) r')) ∧
        LipschitzOnWith (C * ‖x - y‖₊) (fun s : ℝ ↦ F (y' + s • (x - y))) (Icc 0 1) := by
  have hseg_sub : segment ℝ y x ⊆ D := hD_conv.segment_subset hy hx
  have hcov : ∀ w ∈ segment ℝ y x, ∃ r > (0 : ℝ), ∃ C : ℝ≥0,
      Metric.ball w (2 * r) ⊆ D ∧ LipschitzOnWith C F (Metric.ball w (2 * r)) := by
    intro w hw
    obtain ⟨C, s, hs, hlip⟩ := hF_lip w (hseg_sub hw)
    obtain ⟨ρ, hρ, hball⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem hs (hD_open.mem_nhds (hseg_sub hw)))
    refine ⟨ρ / 2, half_pos hρ, C, ?_, hlip.mono ?_⟩
    · intro z hz
      rw [Metric.mem_ball, show 2 * (ρ / 2) = ρ by ring] at hz
      exact (hball hz).2
    · intro z hz
      rw [Metric.mem_ball, show 2 * (ρ / 2) = ρ by ring] at hz
      exact (hball hz).1
  choose r hr_pos C hballD hballLip using hcov
  have hcomp : IsCompact (segment ℝ y x) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨tfin, hcover⟩ := hcomp.elim_finite_subcover
    (fun w : segment ℝ y x ↦ Metric.ball w.val (r w.val w.property))
    (fun _ ↦ Metric.isOpen_ball)
    (fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hr_pos w hw)⟩)
  have htfin_ne : tfin.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hy_cov := hcover (left_mem_segment ℝ y x)
    simp [hemp] at hy_cov
  let δ : ℝ := tfin.inf' htfin_ne (fun w ↦ r w.val w.property)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff htfin_ne).mpr fun w _ ↦ hr_pos w.val w.property
  let Cmax : ℝ≥0 := tfin.sup' htfin_ne (fun w ↦ C w.val w.property)
  refine ⟨δ, hδ_pos, Cmax, ?_, fun y' hy' ↦ ?_⟩
  · intro z hz
    obtain ⟨w, hw_mem, hyw⟩ := Set.mem_iUnion₂.mp (hcover (left_mem_segment ℝ y x))
    have hδw : δ ≤ r w.val w.property := Finset.inf'_le _ hw_mem
    have hzw : dist z w.val < 2 * r w.val w.property :=
      (dist_triangle z y w.val).trans_lt
          (by linarith [Metric.mem_ball.mp hz, Metric.mem_ball.mp hyw])
    exact hballD w.val w.property hzw
  · have htube : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w ∈ tfin,
        y' + t • (x - y) ∈ Metric.ball w.val (2 * r w.val w.property) := by
      intro t ht
      have hpt : y + t • (x - y) ∈ segment ℝ y x := by
        rw [segment_eq_image']
        exact ⟨t, ht, rfl⟩
      obtain ⟨w, hw_mem, hptw⟩ := Set.mem_iUnion₂.mp (hcover hpt)
      refine ⟨w, hw_mem, ?_⟩
      rw [Metric.mem_ball]
      have hdist_eq : dist (y' + t • (x - y)) (y + t • (x - y)) = dist y' y := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        abel
      have hδw : δ ≤ r w.val w.property := Finset.inf'_le _ hw_mem
      linarith [dist_triangle (y' + t • (x - y)) (y + t • (x - y)) w.val,
        Metric.mem_ball.mp hy', Metric.mem_ball.mp hptw]
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · obtain ⟨w, hw_mem, hball⟩ := htube t ht
      obtain ⟨r', hr', hsub_b⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hball)
      have hCw : C w.val w.property ≤ Cmax :=
          Finset.le_sup' (fun u : segment ℝ y x ↦ C u.val u.property) hw_mem
      exact ⟨r', hr', hsub_b.trans (hballD w.val w.property),
        ((hballLip w.val w.property).weaken hCw).mono hsub_b⟩
    · let g : ℝ → E := fun s ↦ F (y' + s • (x - y))
      let U : tfin → Set ℝ := fun w ↦
        (fun s : ℝ ↦ y' + s • (x - y)) ⁻¹' Metric.ball w.val.val (2 * r w.val.val w.val.property)
      have hU_open : ∀ w : tfin, IsOpen (U w) := fun w ↦
        Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
      have hU_cov : Icc (0 : ℝ) 1 ⊆ ⋃ w : tfin, U w := fun s hs ↦ by
        obtain ⟨w, hw_mem, hball⟩ := htube s hs
        exact Set.mem_iUnion.mpr ⟨⟨w, hw_mem⟩, hball⟩
      obtain ⟨δ₁, hδ₁, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hU_open hU_cov
      have hlocal_lip : ∀ (w : tfin) {τ₁ τ₂ : ℝ}, τ₁ ∈ U w → τ₂ ∈ U w →
          dist (g τ₁) (g τ₂) ≤ ((Cmax * ‖x - y‖₊ : ℝ≥0) : ℝ) * dist τ₁ τ₂ := by
        intro w τ₁ τ₂ hτ₁ hτ₂
        have hCw : C w.val.val w.val.property ≤ Cmax :=
          Finset.le_sup' (fun u : segment ℝ y x ↦ C u.val u.property) w.property
        have hlip_F := ((hballLip w.val.val w.val.property).weaken hCw).dist_le_mul _ hτ₁ _ hτ₂
        have hdist_pt : dist (y' + τ₁ • (x - y)) (y' + τ₂ • (x - y)) = ‖x - y‖ * |τ₁ - τ₂| := by
          rw [dist_eq_norm]
          have hsub : y' + τ₁ • (x - y) - (y' + τ₂ • (x - y)) = (τ₁ - τ₂) • (x - y) := by
            rw [sub_smul]; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, mul_comm]
        rw [hdist_pt] at hlip_F
        change dist (g τ₁) (g τ₂) ≤ (Cmax : ℝ) * ‖x - y‖ * |τ₁ - τ₂|
        rw [← Real.dist_eq, mul_assoc]
        exact hlip_F
      refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
      wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
      · rw [dist_comm (g s₁) (g s₂), dist_comm s₁ s₂]
        exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge hle)
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · obtain ⟨M, hM⟩ := exists_nat_gt ((s₂ - s₁) / δ₁)
        let N : ℕ := M + 1
        have hN_pos : (0 : ℝ) < N := by positivity
        have hstep_lt : (s₂ - s₁) / (N : ℝ) < δ₁ := by
          rw [div_lt_iff₀ hN_pos]
          have hM' : (s₂ - s₁) / δ₁ < N := hM.trans (by exact_mod_cast Nat.lt_succ_self M)
          rw [div_lt_iff₀ hδ₁] at hM'
          linarith
        let t : ℕ → ℝ := fun k ↦ s₁ + (k : ℝ) / (N : ℝ) * (s₂ - s₁)
        have ht_mem : ∀ k ≤ N, t k ∈ Icc (0 : ℝ) 1 := fun k hk ↦ by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
          have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk)
          have hs_nn : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hlt.le
          constructor
          · linarith [hs₁.1, mul_nonneg hk0 hs_nn]
          · have hmul : (k : ℝ) / (N : ℝ) * (s₂ - s₁) ≤ 1 * (s₂ - s₁) :=
              mul_le_mul_of_nonneg_right hk1 hs_nn
            linarith [hs₂.2]
        have ht_step : ∀ k < N,
            dist (g (t k)) (g (t (k + 1))) ≤ ((Cmax * ‖x - y‖₊ : ℝ≥0) : ℝ) * (t (k + 1) - t k) :=
          fun k hk ↦ by
            obtain ⟨w, hw_sub⟩ := hleb (t k) (ht_mem k hk.le)
            have hdiff : t (k + 1) - t k = (s₂ - s₁) / (N : ℝ) := by
              simp only [t, Nat.cast_add, Nat.cast_one]
              ring
            have hmem1 : t k ∈ U w := hw_sub (Metric.mem_ball_self hδ₁)
            have hmem2 : t (k + 1) ∈ U w := by
              refine hw_sub ?_
              rw [Metric.mem_ball, Real.dist_eq, hdiff,
                abs_of_pos (div_pos (sub_pos.mpr hlt) hN_pos)]
              exact hstep_lt
            have hdist_eq : dist (t k) (t (k + 1)) = t (k + 1) - t k := by
              rw [Real.dist_eq, abs_sub_comm,
                abs_of_pos (by linarith [div_pos (sub_pos.mpr hlt) hN_pos])]
            rw [← hdist_eq]
            exact hlocal_lip w hmem1 hmem2
        have hchain : ∀ n : ℕ,
            dist (g (t 0)) (g (t n)) ≤ ∑ k ∈ Finset.range n, dist (g (t k)) (g (t (k + 1))) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ]
            exact (dist_triangle _ _ _).trans (add_le_add ih le_rfl)
        have ht0 : t 0 = s₁ := by simp [t]
        have htN : t N = s₂ := by
          simp only [t]
          rw [div_self hN_pos.ne', one_mul, add_sub_cancel]
        have hsum_le : ∑ k ∈ Finset.range N, dist (g (t k)) (g (t (k + 1))) ≤
            ((Cmax * ‖x - y‖₊ : ℝ≥0) : ℝ) * (s₂ - s₁) := by
          calc ∑ k ∈ Finset.range N, dist (g (t k)) (g (t (k + 1)))
            _ ≤ ∑ k ∈ Finset.range N,
                ((Cmax * ‖x - y‖₊ : ℝ≥0) : ℝ) * (t (k + 1) - t k) :=
                Finset.sum_le_sum fun k hk ↦ ht_step k (Finset.mem_range.mp hk)
            _ = ((Cmax * ‖x - y‖₊ : ℝ≥0) : ℝ) * ∑ k ∈ Finset.range N, (t (k + 1) - t k) := by
                rw [← Finset.mul_sum]
            _ = ((Cmax * ‖x - y‖₊ : ℝ≥0) : ℝ) * (t N - t 0) := by
                rw [Finset.sum_range_sub t N]
            _ = ((Cmax * ‖x - y‖₊ : ℝ≥0) : ℝ) * (s₂ - s₁) := by rw [ht0, htN]
        have hdist_eq : dist s₁ s₂ = s₂ - s₁ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
        rw [hdist_eq]
        exact (by simpa only [ht0, htN] using hchain N : dist (g s₁) (g s₂) ≤ _).trans hsum_le

private lemma norm_fderiv_le_of_lipschitzOnWith_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {C : ℝ≥0} {z : E} {r : ℝ}
    (hr : 0 < r) (hlip : LipschitzOnWith C F (Metric.ball z r))
    (hdiff : DifferentiableAt ℝ F z) :
    ‖fderiv ℝ F z‖ ≤ (C : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hl : HasDerivAt (fun τ : ℝ ↦ z + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hfd : HasDerivAt (fun τ : ℝ ↦ F (z + τ • v)) (fderiv ℝ F z v) 0 :=
      (by convert hdiff.hasFDerivAt using 2; simp :
        HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • v)).comp_hasDerivAt 0 hl
    have hlim : Tendsto (fun τ : ℝ ↦ ‖τ⁻¹ • (F (z + τ • v) - F z)‖) (𝓝[≠] 0)
        (𝓝 ‖fderiv ℝ F z v‖) := by
      simpa [zero_add] using (hasDerivAt_iff_tendsto_slope_zero.mp hfd).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (div_pos hr hv_pos)),
      self_mem_nhdsWithin] with τ hτ (hτ0 : τ ≠ 0)
    have hτ_abs : |τ| < r / ‖v‖ := by
      simpa [Real.dist_eq, sub_zero] using Metric.mem_ball.mp hτ
    have hzτ : z + τ • v ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      exact (lt_div_iff₀ hv_pos).mp hτ_abs
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    have hdist : ‖F (z + τ • v) - F z‖ ≤ (C : ℝ) * ‖(z + τ • v) - z‖ := by
      simpa only [dist_eq_norm] using hlip.dist_le_mul (z + τ • v) hzτ z (Metric.mem_ball_self hr)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hdist
    calc |τ|⁻¹ * ‖F (z + τ • v) - F z‖
      _ ≤ |τ|⁻¹ * ((C : ℝ) * (|τ| * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr (abs_nonneg τ))
      _ = (C : ℝ) * ‖v‖ := by
          field_simp [hτ0]

/-- **Logarithmic-norm incremental contraction**: on any open convex subset `D` of a
finite-dimensional real normed space `E`, if `F : E → E` is locally Lipschitz on `D` and
`(fderiv ℝ F x).logNorm ≤ c_F` almost everywhere on `D`, then
`NormedSpace.normTangentPos (x - y) (F x - F y) ≤ c_F * ‖x - y‖` for all `x, y ∈ D`. -/
theorem normTangentPos_sub_le_of_ae_logNorm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {D : Set E} (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {F : E → E}
    (hF_lip : ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith C F s) {c_F : ℝ}
    (hlog : ∀ᵐ x ∂volume.restrict D, (fderiv ℝ F x).logNorm ≤ c_F)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    NormedSpace.normTangentPos (x - y) (F x - F y) ≤ c_F * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [NormedSpace.normTangentPos_zero_right]
  have hF_cont : ContinuousOn F D := by
    intro z hz
    obtain ⟨C, s, hs, hlip⟩ := hF_lip z hz
    exact (hlip.continuousOn.continuousWithinAt (mem_of_mem_nhds hs)).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds hs)
  have hae_diff : ∀ᵐ z ∂volume.restrict D, DifferentiableAt ℝ F z := by
    have hcov : ∀ z ∈ D, ∃ r > (0 : ℝ), ∃ C : ℝ≥0,
        Metric.ball z r ⊆ D ∧ LipschitzOnWith C F (Metric.ball z r) := by
      intro z hz
      obtain ⟨C, s, hs, hlip⟩ := hF_lip z hz
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs (hD_open.mem_nhds hz))
      exact ⟨r, hr, C, fun w hw ↦ (hball hw).2, hlip.mono fun w hw ↦ (hball hw).1⟩
    choose r hr_pos C hballD hballLip using hcov
    obtain ⟨t, ht_count, ht_cov⟩ :=
      (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover
        (fun z : D ↦ Metric.ball z.val (r z.val z.property))
        (fun _ ↦ Metric.isOpen_ball)
        (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos z hz)⟩)
    have hD_eq : D = ⋃ z ∈ t, Metric.ball z.val (r z.val z.property) := by
      refine subset_antisymm ht_cov ?_
      rintro w hw
      obtain ⟨z, _, hzw⟩ := Set.mem_iUnion₂.mp hw
      exact hballD z.val z.property hzw
    rw [hD_eq, ae_restrict_biUnion_iff (μ := (volume : Measure E)) _ ht_count]
    intro z _
    have hae_w :=
      (hballLip z.val z.property).ae_differentiableWithinAt (μ := (volume : Measure E))
        Metric.isOpen_ball.measurableSet
    filter_upwards [hae_w, ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw_diff hw_mem
    exact hw_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw_mem)
  let S : Set E := Dᶜ ∪ {z ∈ D | DifferentiableAt ℝ F z ∧ (fderiv ℝ F z).logNorm ≤ c_F}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = Dᶜ ∪
        ((D ∩ {z | DifferentiableAt ℝ F z}) ∩ (fun z ↦ (fderiv ℝ F z).logNorm) ⁻¹' Iic c_F) := by
      ext z
      simp [S, and_assoc]
      tauto
    rw [hS_eq]
    refine hD_open.measurableSet.compl.union ?_
    refine (hD_open.measurableSet.inter (measurableSet_of_differentiableAt ℝ F)).inter ?_
    exact (ContinuousLinearMap.continuous_logNorm.measurable.comp
      (measurable_fderiv ℝ F)) measurableSet_Iic
  have hS_ae : ∀ᵐ z ∂volume, z ∈ S := by
    have h1 := (ae_restrict_iff' hD_open.measurableSet).mp hae_diff
    have h2 := (ae_restrict_iff' hD_open.measurableSet).mp hlog
    filter_upwards [h1, h2] with z hz1 hz2
    by_cases hzD : z ∈ D
    · exact Or.inr ⟨hzD, hz1 hzD, hz2 hzD⟩
    · exact Or.inl hzD
  let L : ℝ →ₗ[ℝ] E := LinearMap.id.smulRight (x - y)
  have hdisint : ∀ᵐ y' ∂volume, ∀ᵐ t ∂(volume : Measure ℝ), y' + t • (x - y) ∈ S := by
    simpa [L] using (MeasureTheory.ae_ae_add_linearMap_mem_iff L volume volume hS_meas).2 hS_ae
  obtain ⟨δ₀, hδ₀_pos, Cmax, _, hseg_prop⟩ :=
    exists_ball_lipschitzOnWith_segment hD_open hD_conv hF_lip hx hy
  have hy_seq : ∀ k : ℕ, ∃ yk ∈ Metric.ball y (min δ₀ (1 / ((k : ℝ) + 1))),
      ∀ᵐ t ∂(volume : Measure ℝ), yk + t • (x - y) ∈ S := by
    intro k
    let δk : ℝ := min δ₀ (1 / ((k : ℝ) + 1))
    have hδk : 0 < δk := lt_min hδ₀_pos (by positivity)
    have hpos_m : 0 < volume (Metric.ball y δk) :=
      Metric.isOpen_ball.measure_pos volume ⟨y, Metric.mem_ball_self hδk⟩
    have hnonempty : (Metric.ball y δk ∩
        {y' : E | ∀ᵐ t ∂(volume : Measure ℝ), y' + t • (x - y) ∈ S}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub_null : Metric.ball y δk ⊆
          {y' : E | ¬ ∀ᵐ t ∂(volume : Measure ℝ), y' + t • (x - y) ∈ S} := by
        intro y' hy' hgood
        exact hemp.subset ⟨hy', hgood⟩
      exact hpos_m.ne' (measure_mono_null hsub_null (ae_iff.mp hdisint))
    obtain ⟨yk, hyk_ball, hyk_ae⟩ := hnonempty
    exact ⟨yk, hyk_ball, hyk_ae⟩
  choose yk hyk_ball hyk_ae using hy_seq
  have hbound_k : ∀ k : ℕ,
      NormedSpace.normTangentPos (x - y) (F (yk k + (x - y)) - F (yk k)) ≤ c_F * ‖x - y‖ := by
    intro k
    have hyk_δ₀ : yk k ∈ Metric.ball y δ₀ :=
      Metric.ball_subset_ball (min_le_left _ _) (hyk_ball k)
    obtain ⟨hseg_balls, hg_lip⟩ := hseg_prop (yk k) hyk_δ₀
    let g : ℝ → E := fun t ↦ F (yk k + t • (x - y))
    let M : ℝ → (E →L[ℝ] E) := fun t ↦ fderiv ℝ F (yk k + t • (x - y))
    have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
      ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ hg_lip).absolutelyContinuousOnInterval
    have hline_deriv : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ yk k + τ • (x - y)) (x - y) t := by
      intro t
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add (yk k)
    have hae_Ioc : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc 0 1 →
        HasDerivAt g (M t (x - y)) t ∧ (M t).logNorm ≤ c_F := by
      rw [uIoc_of_le zero_le_one]
      filter_upwards [hyk_ae k] with t htS ht_mem
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht_mem
      obtain ⟨_, _, hsubD, _⟩ := hseg_balls t ht_Icc
      have hmemD : yk k + t • (x - y) ∈ D := hsubD (Metric.mem_ball_self (by positivity))
      rcases htS with hnotD | ⟨_, hdiff, hlog_le⟩
      · exact False.elim (hnotD hmemD)
      · exact ⟨hdiff.hasFDerivAt.comp_hasDerivAt t (hline_deriv t), hlog_le⟩
    have hM_meas : AEStronglyMeasurable M volume := by
      have hcont_line : Continuous (fun t : ℝ ↦ yk k + t • (x - y)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact ((measurable_fderiv ℝ F).comp hcont_line.measurable).aestronglyMeasurable
    have hM_bound : ∀ᵐ t ∂volume.restrict (uIoc 0 1), ‖M t‖ ≤ (Cmax : ℝ) := by
      rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
      filter_upwards [hyk_ae k] with t htS ht_mem
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht_mem
      obtain ⟨r', hr', hsubD, hlip_b⟩ := hseg_balls t ht_Icc
      have hmemD : yk k + t • (x - y) ∈ D := hsubD (Metric.mem_ball_self hr')
      rcases htS with hnotD | ⟨_, hdiff, _⟩
      · exact False.elim (hnotD hmemD)
      · exact norm_fderiv_le_of_lipschitzOnWith_ball hr' hlip_b hdiff
    have hM_int : IntervalIntegrable M volume 0 1 := by
      rw [intervalIntegrable_iff]
      exact Measure.integrableOn_of_bounded (by simp) hM_meas hM_bound
    have hg_ftc : F (yk k + (x - y)) - F (yk k) = (∫ t in (0 : ℝ)..1, M t) (x - y) := by
      have hsub : ∫ t in (0 : ℝ)..1, M t (x - y) = g 1 - g 0 :=
        hg_ac.integral_eq_sub_of_ae_hasDerivAt (by
          filter_upwards [hae_Ioc] with t ht hmem
          exact (ht hmem).1)
      have hcomm :=
        (ContinuousLinearMap.apply ℝ E (x - y)).intervalIntegral_comp_comm hM_int
      have hg1 : g 1 = F (yk k + (x - y)) := by simp [g]
      have hg0 : g 0 = F (yk k) := by simp [g]
      rw [← hg1, ← hg0, ← hsub]
      exact hcomm
    have hint_log_le : (∫ t in (0 : ℝ)..1, M t).logNorm ≤ c_F := by
      refine (ContinuousLinearMap.logNorm_intervalIntegral_zero_one_le hM_int).trans ?_
      have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ c_F) volume 0 1 := intervalIntegrable_const
      have hlog_int : IntervalIntegrable (fun t : ℝ ↦ (M t).logNorm) volume 0 1 :=
        ContinuousLinearMap.intervalIntegrable_logNorm_comp hM_int
      have hae_le : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (M t).logNorm ≤ c_F := by
        rw [← ae_restrict_congr_set Ioc_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioc,
          ← uIoc_of_le zero_le_one]
        exact hae_Ioc.mono fun t ht hmem ↦ (ht hmem).2
      exact (intervalIntegral.integral_mono_ae_restrict (zero_le_one : (0 : ℝ) ≤ 1)
        hlog_int hconst_int hae_le).trans_eq (by simp)
    rw [hg_ftc]
    calc NormedSpace.normTangentPos (x - y) ((∫ t in (0 : ℝ)..1, M t) (x - y))
      _ ≤ (∫ t in (0 : ℝ)..1, M t).logNorm * ‖x - y‖ :=
          ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm _ _
      _ ≤ c_F * ‖x - y‖ := mul_le_mul_of_nonneg_right hint_log_le (norm_nonneg _)
  have hyk_tend : Tendsto yk atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have hlt1 : dist (yk k) y < 1 / ((k : ℝ) + 1) :=
      (Metric.mem_ball.mp (hyk_ball k)).trans_le (min_le_right _ _)
    have hle2 : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    linarith
  have hyk_memD : ∀ k : ℕ, yk k ∈ D ∧ yk k + (x - y) ∈ D := fun k ↦ by
    have hyk_δ₀ : yk k ∈ Metric.ball y δ₀ :=
      Metric.ball_subset_ball (min_le_left _ _) (hyk_ball k)
    obtain ⟨hseg_balls, _⟩ := hseg_prop (yk k) hyk_δ₀
    obtain ⟨r0, hr0, hsub0, _⟩ := hseg_balls 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨r1, hr1, hsub1, _⟩ := hseg_balls 1 ⟨zero_le_one, le_rfl⟩
    exact ⟨by simpa using hsub0 (Metric.mem_ball_self hr0),
      by simpa using hsub1 (Metric.mem_ball_self hr1)⟩
  have hFx_lim : Tendsto (fun k ↦ F (yk k + (x - y))) atTop (𝓝 (F x)) := by
    have hadd_lim : Tendsto (fun k ↦ yk k + (x - y)) atTop (𝓝 x) := by
      simpa using hyk_tend.add_const (x - y)
    have hnhds : Tendsto (fun k ↦ yk k + (x - y)) atTop (𝓝[D] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hadd_lim
        (Eventually.of_forall fun k ↦ (hyk_memD k).2)
    exact (hF_cont x hx).tendsto.comp hnhds
  have hFy_lim : Tendsto (fun k ↦ F (yk k)) atTop (𝓝 (F y)) := by
    have hnhds : Tendsto yk atTop (𝓝[D] y) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyk_tend
        (Eventually.of_forall fun k ↦ (hyk_memD k).1)
    exact (hF_cont y hy).tendsto.comp hnhds
  have htau_lim : Tendsto
      (fun k ↦ NormedSpace.normTangentPos (x - y) (F (yk k + (x - y)) - F (yk k)))
      atTop (𝓝 (NormedSpace.normTangentPos (x - y) (F x - F y))) :=
    (lipschitzWith_one_normTangentPos_right (x - y)).continuous.continuousAt.tendsto.comp
      (hFx_lim.sub hFy_lim)
  exact le_of_tendsto htau_lim (Eventually.of_forall hbound_k)

/-- **Weak-pairing logarithmic-norm incremental contraction**: under the hypotheses of
`ODE.normTangentPos_sub_le_of_ae_logNorm_le`, any compatible weak pairing `wp` obeys
`wp (F x - F y) (x - y) ≤ c_F * ‖x - y‖ ^ 2` for all `x, y ∈ D`. -/
theorem weakPairing_sub_le_of_ae_logNorm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {wp : E → E → ℝ} (hwp : IsCompatibleWeakPairing wp)
    {D : Set E} (hD_open : IsOpen D) (hD_conv : Convex ℝ D) {F : E → E}
    (hF_lip : ∀ x ∈ D, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith C F s) {c_F : ℝ}
    (hlog : ∀ᵐ x ∂volume.restrict D, (fderiv ℝ F x).logNorm ≤ c_F)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    wp (F x - F y) (x - y) ≤ c_F * ‖x - y‖ ^ 2 := by
  calc wp (F x - F y) (x - y)
    _ ≤ ‖x - y‖ * NormedSpace.normTangentPos (x - y) (F x - F y) :=
        hwp.le_norm_mul_normTangentPos (F x - F y) (x - y)
    _ ≤ ‖x - y‖ * (c_F * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left
          (normTangentPos_sub_le_of_ae_logNorm_le hD_open hD_conv hF_lip hlog hx hy)
          (norm_nonneg _)
    _ = c_F * ‖x - y‖ ^ 2 := by ring

/-- Nontrivial witness on `ℝ` showing `weakPairing_sub_le_of_ae_logNorm_le` yields the exact
quadratic contraction bound `(-2 * x - (-2 * y)) * (x - y) ≤ -2 * ‖x - y‖ ^ 2` on `Ioo (-1) 1`. -/
theorem weakPairing_sub_le_linear_witness :
    ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Ioo (-1 : ℝ) 1,
      ((-2 : ℝ) * x - (-2 : ℝ) * y) * (x - y) ≤ (-2 : ℝ) * ‖x - y‖ ^ 2 := by
  intro x hx y hy
  have hlog : ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 1),
      (fderiv ℝ (fun s : ℝ ↦ (-2 : ℝ) * s) z).logNorm ≤ -2 := by
    refine Eventually.of_forall fun z ↦ ?_
    have hfd : fderiv ℝ (fun s : ℝ ↦ (-2 : ℝ) * s) z = (-2 : ℝ) • (1 : ℝ →L[ℝ] ℝ) :=
      (((hasDerivAt_id z).const_mul (-2 : ℝ)).hasFDerivAt.congr_fderiv (by ext; simp)).fderiv
    rw [hfd, ContinuousLinearMap.logNorm_smul_one]
  have hlip : ∀ z ∈ Ioo (-1 : ℝ) 1, ∃ C : ℝ≥0, ∃ s ∈ 𝓝 z,
      LipschitzOnWith C (fun s : ℝ ↦ (-2 : ℝ) * s) s := fun z _ ↦
    ⟨2, univ, Filter.univ_mem, (LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      norm_num).lipschitzOnWith⟩
  have hwp := weakPairing_sub_le_of_ae_logNorm_le isCompatibleWeakPairing_inner
    isOpen_Ioo (convex_Ioo (-1 : ℝ) 1) hlip hlog hx hy
  simpa [mul_comm] using hwp

end ConvexContraction

end ODE
