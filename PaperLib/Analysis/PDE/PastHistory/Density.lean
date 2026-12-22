module

public import PaperLib.Analysis.PDE.PastHistory.Primitive

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Dense Range of the Past-History Primitive Operator

This module proves that the range of `MeasureTheory.pastHistoryPrimitive` is dense in the
weighted past-history Hilbert space `PastHistorySpace g H` for every exponential memory kernel
$g$ and arbitrary complex Hilbert space $H$, without finite-dimensionality assumptions:

1. Approximate $\zeta \in L^2_g(\mathbb{R}^+; H)$ in $L^2_g$ by a compactly supported continuous
   function $b_0 : \mathbb{R} \to H$.
2. Multiply by a continuous ramp cutoff $\chi_n$ supported in $[1/(n+2), \infty)$ to obtain
   $h_0 \in C_c((0, \infty); H)$ close to $b_0$ in $L^2_g$.
3. Mollify $h_0$ with normalized smooth bumps of radius shrinking below $\frac{1}{2(n+2)}$ to
   obtain $u \in C^1_c((0, \infty); H)$ (in particular $u(0) = 0$) close to $h_0$ in $L^2_g$.
4. Then $\xi = u' \in L^2_g(\mathbb{R}^+; H)$ satisfies $\mathrm{pastHistoryPrimitive}(\xi) = u$
   by the fundamental theorem of calculus.

## Main declarations

- `MeasureTheory.denseRange_pastHistoryPrimitive`

## References

* Jun Zhou, Jiamin He, *Well-posedness and Stability of Thermoelastic Suspension Bridges with
  Cattaneo Heat Conduction: The Role of Viscoelastic Memory*, arXiv:2606.12786 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set Topology
open scoped Convolution ENNReal InnerProductSpace NNReal

section Density

variable {g g' : ℝ → ℝ} {κ₁ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_toLp_sub_lt_of_tendsto {μ : Measure ℝ} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {F : ℕ → ℝ → E} {f : ℝ → E}
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ) (hf_meas : AEStronglyMeasurable f μ)
    {M : ℝ} (hF_bound : ∀ n s, ‖F n s‖ ≤ M) (hf_bound : ∀ s, ‖f s‖ ≤ M)
    (h_ae : ∀ᵐ s ∂μ, Tendsto (fun n ↦ F n s) atTop (𝓝 (f s)))
    (hF_mem : ∀ n, MemLp (F n) 2 μ) (hf_mem : MemLp f 2 μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, ‖(hF_mem n).toLp (F n) - hf_mem.toLp f‖ < δ := by
  have hM_nn : 0 ≤ M := (norm_nonneg (f 0)).trans (hf_bound 0)
  have h_int_tend : Tendsto (fun n ↦ ∫ s, ‖F n s - f s‖ ^ 2 ∂μ) atTop (𝓝 (∫ s, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * M) ^ 2) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact ((hF_meas n).sub hf_meas).norm.pow 2
    · intro n
      filter_upwards with s
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsub : ‖F n s - f s‖ ≤ 2 * M := by
        calc
          ‖F n s - f s‖ ≤ ‖F n s‖ + ‖f s‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hF_bound n s) (hf_bound s)
          _ = 2 * M := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
    · filter_upwards [h_ae] with s hs
      have h0 : Tendsto (fun n ↦ ‖F n s - f s‖ ^ 2) atTop (𝓝 (‖f s - f s‖ ^ 2)) :=
        ((hs.sub tendsto_const_nhds).norm).pow 2
      simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] using h0
  rw [integral_zero] at h_int_tend
  obtain ⟨n, hn⟩ := (h_int_tend.eventually (gt_mem_nhds (sq_pos_of_pos hδ))).exists
  refine ⟨n, ?_⟩
  have hsq : ‖(hF_mem n).toLp (F n) - hf_mem.toLp f‖ ^ 2 < δ ^ 2 := by
    rw [← MemLp.toLp_sub]
    have hmem_sub := (hF_mem n).sub hf_mem
    have hnorm_sq : ‖hmem_sub.toLp (F n - f)‖ ^ 2 = ∫ s, ‖F n s - f s‖ ^ 2 ∂μ := by
      have he := (hmem_sub.eLpNorm_eq_integral_rpow_norm (p := 2) (by norm_num)
        ENNReal.ofNat_ne_top)
      rw [Lp.norm_toLp]
      rw [ENNReal.toReal_ofNat] at he
      have hint_nn : 0 ≤ ∫ s, ‖(F n - f) s‖ ^ (2 : ℝ) ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      calc
        (eLpNorm (F n - f) 2 μ).toReal ^ 2
          = ((∫ s, ‖(F n - f) s‖ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹) ^ 2 := by
              rw [he, ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]
        _ = ∫ s, ‖F n s - f s‖ ^ 2 ∂μ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hint_nn]
              simp
    rw [hnorm_sq]
    exact hn
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq

/-- Density of the range of `pastHistoryPrimitive hg` in `PastHistorySpace g H`. -/
theorem denseRange_pastHistoryPrimitive (hg : IsExponentialMemoryKernel g g' κ₁)
    [CompleteSpace H] :
    DenseRange (pastHistoryPrimitive hg (H := H)) := by
  rw [Metric.denseRange_iff]
  intro ζ ε hε
  have : IsFiniteMeasure (pastHistoryMeasure g) :=
    isFiniteMeasure_pastHistoryMeasure hg.integrableOn
  have hε3 : 0 < ε / 3 := by positivity
  have hε3_ne : ENNReal.ofReal (ε / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr hε3).ne'
  -- Step 1: compactly supported continuous approximation `b₀` in `L^2_g`.
  obtain ⟨b₀, hb₀_cs, hb₀_dist, hb₀_cont, hb₀_mem⟩ :=
    (Lp.memLp ζ).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hε3_ne
  have hb₀_lp_dist : ‖ζ - hb₀_mem.toLp b₀‖ ≤ ε / 3 := by
    rw [← Lp.toLp_coeFn ζ (Lp.memLp ζ), ← MemLp.toLp_sub, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hε3.le hb₀_dist
  obtain ⟨M, hM⟩ := hb₀_cont.bounded_above_of_compact_support hb₀_cs
  have hM_nn : 0 ≤ M := (norm_nonneg (b₀ 0)).trans (hM 0)
  -- Step 2: continuous cutoff supported in `[a, ∞)` with `a > 0`.
  let χ : ℕ → ℝ → ℝ := fun n s ↦ max 0 (min 1 (((n : ℝ) + 2) * s - 1))
  let h : ℕ → ℝ → H := fun n s ↦ χ n s • b₀ s
  have hχ_cont : ∀ n, Continuous (χ n) := fun n ↦ by fun_prop
  have hχ_range : ∀ n s, 0 ≤ χ n s ∧ χ n s ≤ 1 := fun n s ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hh_cont : ∀ n, Continuous (h n) := fun n ↦ (hχ_cont n).smul hb₀_cont
  have hh_cs : ∀ n, HasCompactSupport (h n) := fun n ↦ hb₀_cs.smul_left
  have hh_bound : ∀ n s, ‖h n s‖ ≤ M := fun n s ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hχ_range n s).1]
    exact (mul_le_mul_of_nonneg_right (hχ_range n s).2 (norm_nonneg _)).trans
      (by simpa only [one_mul] using hM s)
  have hh_mem : ∀ n, MemLp (h n) 2 (pastHistoryMeasure g) := fun n ↦
    MemLp.of_bound (hh_cont n).aestronglyMeasurable M (Eventually.of_forall (hh_bound n))
  have hh_ae : ∀ᵐ s ∂pastHistoryMeasure g, Tendsto (fun n ↦ h n s) atTop (𝓝 (b₀ s)) := by
    have hIoi : ∀ᵐ s ∂pastHistoryMeasure g, s ∈ Ioi (0 : ℝ) := by
      rw [pastHistoryMeasure_def]; exact ae_restrict_mem measurableSet_Ioi
    filter_upwards [hIoi] with s hs
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / s)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop N] with n hn
    have hn_r : (2 : ℝ) / s < (n : ℝ) + 2 :=
      hN.trans_le (by exact_mod_cast hn.trans (Nat.le_add_right n 2))
    have hge : 1 ≤ ((n : ℝ) + 2) * s - 1 := by
      have := (div_lt_iff₀ hs).mp hn_r
      linarith
    simp [h, χ, min_eq_left hge]
  obtain ⟨n, hn_dist⟩ := norm_toLp_sub_lt_of_tendsto (fun n ↦ (hh_cont n).aestronglyMeasurable)
    hb₀_cont.aestronglyMeasurable hh_bound hM hh_ae hh_mem hb₀_mem hε3
  let h₀ := h n
  let a : ℝ := ((n : ℝ) + 2)⁻¹
  have ha_pos : 0 < a := by positivity
  have hh₀_zero : ∀ s ≤ a, h₀ s = 0 := fun s hs ↦ by
    have hle : ((n : ℝ) + 2) * s - 1 ≤ 0 := by
      have : ((n : ℝ) + 2) * s ≤ ((n : ℝ) + 2) * a :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      rw [mul_inv_cancel₀ (by positivity)] at this
      linarith
    have hmin : min 1 (((n : ℝ) + 2) * s - 1) ≤ 0 := (min_le_right _ _).trans hle
    simp [h₀, h, χ, max_eq_left hmin]
  -- Step 3: smooth bump mollification of `h₀`.
  let ψ : ℕ → ContDiffBump (0 : ℝ) := fun m ↦
    ⟨a / (4 * ((m : ℝ) + 1)), a / (2 * ((m : ℝ) + 1)), by positivity,
      div_lt_div_of_pos_left ha_pos (by positivity) (by linarith [show (0 : ℝ) ≤ m by positivity])⟩
  let u : ℕ → ℝ → H := fun m ↦
    (ψ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h₀
  have hu_cd : ∀ m, ContDiff ℝ 1 (u m) := fun m ↦
    (ψ m).hasCompactSupport_normed.contDiff_convolution_left _ (ψ m).contDiff_normed
      (hh_cont n).locallyIntegrable
  have hu_cs : ∀ m, HasCompactSupport (u m) := fun m ↦
    (ψ m).hasCompactSupport_normed.convolution _ (hh_cs n)
  have hu_zero : ∀ m, ∀ x ≤ a / 2, u m x = 0 := fun m x hx ↦ by
    dsimp only [u, convolution]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Metric.ball (0 : ℝ) (a / (2 * ((m : ℝ) + 1)))
    · have hy_abs : |y| < a / (2 * ((m : ℝ) + 1)) := by
        simpa [Metric.mem_ball, Real.dist_eq] using hy
      have hy_half : |y| ≤ a / 2 := by
        refine hy_abs.le.trans (div_le_div_of_nonneg_left ha_pos.le (by norm_num) ?_)
        nlinarith [show (0 : ℝ) ≤ m by positivity]
      have hxy : x - y ≤ a := by linarith [(abs_le.mp hy_half).1]
      simp [hh₀_zero (x - y) hxy]
    · have hzero : (ψ m).normed volume y = 0 := by
        rw [← Function.notMem_support, (ψ m).support_normed_eq]
        exact hy
      simp [hzero]
  have hu_bound : ∀ m s, ‖u m s‖ ≤ M := fun m s ↦ by
    have hnorm_le : ‖u m s‖ ≤ ∫ y, (ψ m).normed volume y * ‖h₀ (s - y)‖ := by
      dsimp only [u, convolution]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp [norm_smul, Real.norm_of_nonneg ((ψ m).nonneg_normed y)]
    calc
      ‖u m s‖ ≤ ∫ y, (ψ m).normed volume y * ‖h₀ (s - y)‖ := hnorm_le
      _ ≤ ∫ y, (ψ m).normed volume y * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦
            mul_nonneg ((ψ m).nonneg_normed y) (norm_nonneg _))
            ((ψ m).integrable_normed.mul_const M) (Eventually.of_forall fun y ↦ ?_)
          exact mul_le_mul_of_nonneg_left (hh_bound n (s - y)) ((ψ m).nonneg_normed y)
      _ = M := by
          rw [integral_mul_const, (ψ m).integral_normed, one_mul]
  have hu_mem : ∀ m, MemLp (u m) 2 (pastHistoryMeasure g) := fun m ↦
    MemLp.of_bound (hu_cd m).continuous.aestronglyMeasurable M (Eventually.of_forall (hu_bound m))
  have hu_tend : ∀ s, Tendsto (fun m ↦ u m s) atTop (𝓝 (h₀ s)) := fun s ↦ by
    have h_rOut : Tendsto (fun m : ℕ ↦ (ψ m).rOut) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (a / 2) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine h1.congr fun m ↦ ?_
      dsimp only [ψ]
      rw [div_div, mul_comm 2]
    exact ContDiffBump.convolution_tendsto_right_of_continuous h_rOut (hh_cont n) s
  obtain ⟨m, hm_dist⟩ := norm_toLp_sub_lt_of_tendsto
    (fun m ↦ (hu_cd m).continuous.aestronglyMeasurable) (hh_cont n).aestronglyMeasurable
    hu_bound (hh_bound n) (Eventually.of_forall hu_tend) hu_mem (hh_mem n) hε3
  -- Step 4: `ξ = (deriv (u m)).toLp` satisfies `pastHistoryPrimitive hg ξ = (u m).toLp`.
  let u₀ := u m
  have hdu_cont : Continuous (deriv u₀) := (hu_cd m).continuous_deriv (by simp)
  have hdu_cs : HasCompactSupport (deriv u₀) := (hu_cs m).deriv
  obtain ⟨M', hM'⟩ := hdu_cont.bounded_above_of_compact_support hdu_cs
  have hdu_mem : MemLp (deriv u₀) 2 (pastHistoryMeasure g) :=
    MemLp.of_bound hdu_cont.aestronglyMeasurable M' (Eventually.of_forall hM')
  let ξ : PastHistorySpace g H := hdu_mem.toLp (deriv u₀)
  have hprim_eq : pastHistoryPrimitive hg ξ = (hu_mem m).toLp u₀ := by
    refine Lp.ext ?_
    refine (pastHistoryPrimitive_coeFn hg ξ).trans (EventuallyEq.trans ?_
      (MemLp.coeFn_toLp (hu_mem m)).symm)
    have hIoi : ∀ᵐ s ∂pastHistoryMeasure g, s ∈ Ioi (0 : ℝ) := by
      rw [pastHistoryMeasure_def]; exact ae_restrict_mem measurableSet_Ioi
    have hpos : ∀ᵐ s ∂pastHistoryMeasure g, 0 < g s := by
      rw [pastHistoryMeasure_eq_restrict_withDensity, ae_withDensity_iff'
        hg.aestronglyMeasurable_Ioi.aemeasurable.ennreal_ofReal]
      filter_upwards with s hs
      by_contra! hle
      exact hs (ENNReal.ofReal_eq_zero.mpr hle)
    filter_upwards [hIoi, hpos] with s hs0 hgs
    simp only [hgs, ↓reduceIte]
    have hae_ξ : (ξ : ℝ → H) =ᵐ[volume.restrict (Ioc 0 s)] deriv u₀ :=
      (restrict_Ioc_absolutelyContinuous_pastHistoryMeasure hg hs0 hgs).ae_eq hdu_mem.coeFn_toLp
    have hint_eq : ∫ τ in (0 : ℝ)..s, ξ τ = ∫ τ in (0 : ℝ)..s, deriv u₀ τ := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hs0.le]
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae_ξ
      exact hae_ξ
    rw [hint_eq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ ((hu_cd m).differentiable one_ne_zero τ).hasDerivAt)
      (hdu_cont.intervalIntegrable 0 s)
    have hu₀_zero : u m 0 = 0 := hu_zero m 0 (by positivity)
    rw [hftc, hu₀_zero, sub_zero]
  refine ⟨ξ, ?_⟩
  rw [dist_eq_norm, hprim_eq]
  calc
    ‖ζ - (hu_mem m).toLp u₀‖ ≤ ‖ζ - hb₀_mem.toLp b₀‖ +
          (‖hb₀_mem.toLp b₀ - (hh_mem n).toLp h₀‖ +
            ‖(hh_mem n).toLp h₀ - (hu_mem m).toLp u₀‖) :=
        (norm_sub_le_norm_sub_add_norm_sub _ (hb₀_mem.toLp b₀) _).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ ((hh_mem n).toLp h₀) _))
    _ < ε / 3 + (ε / 3 + ε / 3) := by
        have hm' : ‖(hh_mem n).toLp h₀ - (hu_mem m).toLp u₀‖ < ε / 3 := by
          rw [norm_sub_rev]; exact hm_dist
        have hn' : ‖hb₀_mem.toLp b₀ - (hh_mem n).toLp h₀‖ < ε / 3 := by
          rw [norm_sub_rev]; exact hn_dist
        linarith
    _ = ε := by ring

end Density

end MeasureTheory
