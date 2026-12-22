/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Control-Affine Carathéodory Trajectory Compactness

Weak sequential compactness of measurable controls valued in a compact convex subset of
$\mathbb{R}^m$ and uniform trajectory compactness for control-affine Carathéodory ordinary
differential equations
\[
  y(t) = y(0) + \int_0^t \Bigl(F_0(y(s)) + \sum_{k=1}^m u_k(s)\, F_k(y(s))\Bigr)\,ds
\]
on both fixed and converging time horizons (Vinter, *Optimal Control*, Theorem 2.5.3).

## Main declarations

* `Dynamics.exists_subseq_weak_tendsto_mem_convex`: weak sequential compactness in $L^2([a, b])$
  (upgraded to weak-$*$ $L^\infty$ pairing against all $L^1([a, b])$ test functions) preserving
  almost-everywhere membership in a compact convex control set $U \subseteq \mathbb{R}^m$.
* `Dynamics.tendsto_intervalIntegral_smul_of_tendsto_mul`: finite-dimensional vector-valued weak
  pairing on arbitrary subintervals $[c, d] \subseteq [a, b]$.
* `Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine_varyingHorizon`: converging-horizon
  control-affine trajectory compactness (`S_seq j → S > 0`) with uniform convergence of rescaled
  trajectories and limiting absolutely continuous integral solution.
* `Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine`: fixed-horizon control-affine
  trajectory compactness (`S > 0`).
* `Dynamics.exists_subseq_oscillatingControl_tendstoUniformlyOn`: concrete non-vacuity witness on
  $\mathbb{R}$ with oscillating controls in $[0, 1]$ converging uniformly to $t \mapsto t / 2$.

## References

* Bogna Jaszczak, Łukasz Płociniczak, *Optimal strategy for trail running with nutrition and
  fatigue factors*, arXiv:2401.02919 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set BoundedContinuousFunction
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Dynamics

/-! ### Weak sequential compactness with compact convex control constraints -/

section WeakControlCompactness

private lemma integral_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ t in Icc a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integrableOn_mul_of_ae_bound {a b R : ℝ} {g ψ : ℝ → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hg_b : ∀ᵐ t ∂volume.restrict (Icc a b), |g t| ≤ R)
    (hψ : IntegrableOn ψ (Icc a b)) :
    IntegrableOn (fun t ↦ g t * ψ t) (Icc a b) := by
  refine (hψ.norm.const_mul R).mono' (hg_m.mul hψ.aestronglyMeasurable) ?_
  filter_upwards [hg_b] with t ht
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

/-- Upgrade weak pairing along uniformly `L∞`-bounded sequences from `L²([a, b])` test functions
to all `L¹([a, b])` test functions via symmetric truncation. -/
private lemma tendsto_mul_integrableOn_of_tendsto_mul_memLp {a b R : ℝ} (hab : a ≤ b)
    (hR : 0 ≤ R) {g : ℕ → ℝ → ℝ} {g_lim ψ : ℝ → ℝ}
    (hg_m : ∀ r, AEStronglyMeasurable (g r) (volume.restrict (Icc a b)))
    (hg_b : ∀ r, ∀ᵐ t ∂volume.restrict (Icc a b), |g r t| ≤ R)
    (hgl_m : AEStronglyMeasurable g_lim (volume.restrict (Icc a b)))
    (hgl_b : ∀ᵐ t ∂volume.restrict (Icc a b), |g_lim t| ≤ R)
    (hL2 : ∀ χ : ℝ → ℝ, MemLp χ 2 (volume.restrict (Icc a b)) →
      Tendsto (fun r ↦ ∫ t in a..b, g r t * χ t) atTop (𝓝 (∫ t in a..b, g_lim t * χ t)))
    (hψ : IntegrableOn ψ (Icc a b)) :
    Tendsto (fun r ↦ ∫ t in a..b, g r t * ψ t) atTop (𝓝 (∫ t in a..b, g_lim t * ψ t)) := by
  set μ : Measure ℝ := volume.restrict (Icc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let trunc (M : ℕ) (t : ℝ) : ℝ := max (-(M : ℝ)) (min (M : ℝ) (ψ t))
  have htm : ∀ M, AEStronglyMeasurable (trunc M) μ := fun M ↦
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
      hψ.aestronglyMeasurable
  have htlp : ∀ M, MemLp (trunc M) 2 μ := fun M ↦
    MemLp.of_bound (htm M) (M : ℝ) (Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩)
  have htL1 : Tendsto (fun M : ℕ ↦ ∫ t in Icc a b, |ψ t - trunc M t|) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ in Icc a b, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ |ψ t|)
      (fun M ↦ (hψ.aestronglyMeasurable.sub (htm M)).norm) hψ.norm
      (fun M ↦ Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_abs]; dsimp only [trunc]
        by_cases h1 : ψ t ≤ (M : ℝ)
        · rw [min_eq_right h1]
          by_cases h2 : -(M : ℝ) ≤ ψ t
          · rw [max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
          · rw [max_eq_left (le_of_not_ge h2), abs_of_nonpos (by linarith),
              abs_of_nonpos (by linarith : ψ t ≤ 0)]; linarith
        · rw [min_eq_left (le_of_not_ge h1),
            max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) M] : -(M : ℝ) ≤ (M : ℝ)),
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith : 0 ≤ ψ t)]; linarith)
      (Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop (Nat.ceil |ψ t|)] with M hM
        have habs := abs_le.mp ((Nat.le_ceil _).trans
          (by exact_mod_cast hM : (Nat.ceil |ψ t| : ℝ) ≤ M))
        simp only [trunc, min_eq_right habs.2, max_eq_right habs.1, sub_self, abs_zero])
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htL1 (ε / (3 * (R + 1))) (div_pos hε (by positivity))
  have hM_lt : R * ∫ t in Icc a b, |ψ t - trunc M t| < ε / 3 := by
    have h0 : 0 ≤ ∫ t in Icc a b, |ψ t - trunc M t| := integral_nonneg fun _ ↦ abs_nonneg _
    have hlt := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hlt
    have h1 : (R + 1) * ∫ t in Icc a b, |ψ t - trunc M t| < ε / 3 := by
      have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < R + 1)
      have hEq : (R + 1) * (ε / (3 * (R + 1))) = ε / 3 := by field_simp
      linarith
    nlinarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hL2 (trunc M) (htlp M)) (ε / 3) (div_pos hε three_pos)
  have herr : ∀ (h : ℝ → ℝ), AEStronglyMeasurable h μ → (∀ᵐ t ∂μ, |h t| ≤ R) →
      |(∫ t in a..b, h t * ψ t) - (∫ t in a..b, h t * trunc M t)| ≤
        R * ∫ t in Icc a b, |ψ t - trunc M t| := fun h hm hb ↦ by
    have hi1 := integrableOn_mul_of_ae_bound hm hb hψ
    have hi2 := integrableOn_mul_of_ae_bound hm hb ((htlp M).integrable one_le_two)
    rw [← integral_Icc_eq_intervalIntegral hab, ← integral_Icc_eq_intervalIntegral hab,
      ← integral_sub hi1 hi2, ← integral_const_mul R]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hi1.sub hi2).norm
      ((hψ.sub ((htlp M).integrable one_le_two)).norm.const_mul R) ?_)
    filter_upwards [hb] with t ht
    simp only [Pi.sub_apply]
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  refine ⟨N, fun r hr ↦ ?_⟩
  have h1 := herr (g r) (hg_m r) (hg_b r)
  have h2 := herr g_lim hgl_m hgl_b
  have h3 := hN r hr
  rw [Real.dist_eq] at h3 ⊢
  linarith [abs_sub_le (∫ t in a..b, g r t * ψ t) (∫ t in a..b, g r t * trunc M t)
    (∫ t in a..b, g_lim t * ψ t),
    abs_sub_le (∫ t in a..b, g r t * trunc M t) (∫ t in a..b, g_lim t * trunc M t)
    (∫ t in a..b, g_lim t * ψ t),
    abs_sub_comm (∫ t in a..b, g_lim t * trunc M t) (∫ t in a..b, g_lim t * ψ t)]

/-- **Weak sequential compactness of controls with compact convex constraints.**
Given `a ≤ b`, a compact convex set `U ⊆ Fin m → ℝ`, and a sequence of measurable controls
`u j : ℝ → (Fin m → ℝ)` taking values in `U` a.e. on `[a, b]`, there exist a strictly increasing
subsequence `φ` and a measurable limit control `u_lim` taking values in `U` a.e. on `[a, b]` such
that `∫ t in a..b, u (φ r) t k * ψ t → ∫ t in a..b, u_lim t k * ψ t` for every coordinate
`k : Fin m` and every `ψ ∈ L¹([a, b])`. -/
theorem exists_subseq_weak_tendsto_mem_convex {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {u : ℕ → ℝ → (Fin m → ℝ)}
    (hu_meas : ∀ j, AEStronglyMeasurable (u j) (volume.restrict (Icc a b)))
    (hu_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc a b), u j t ∈ U) :
    ∃ (φ : ℕ → ℕ) (u_lim : ℝ → (Fin m → ℝ)),
      StrictMono φ ∧
      AEStronglyMeasurable u_lim (volume.restrict (Icc a b)) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), u_lim t ∈ U) ∧
      ∀ (k : Fin m) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc a b) →
        Tendsto (fun r ↦ ∫ t in a..b, u (φ r) t k * ψ t) atTop
          (𝓝 (∫ t in a..b, u_lim t k * ψ t)) := by
  rcases hab.eq_or_lt with rfl | _
  · refine ⟨id, 0, strictMono_id, aestronglyMeasurable_zero, ?_, fun k ψ _ ↦ by
      simp only [intervalIntegral.integral_same]; exact tendsto_const_nhds⟩
    simp [Icc_self]
  set μ : Measure ℝ := volume.restrict (Icc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨C, hC⟩ := hU_comp.isBounded.subset_closedBall (0 : Fin m → ℝ)
  set R : ℝ := max C 0
  have hR_nn : 0 ≤ R := le_max_right C 0
  have hU_bdd : ∀ x ∈ U, ‖x‖ ≤ R := fun x hx ↦
    (dist_zero_right x ▸ Metric.mem_closedBall.mp (hC hx)).trans (le_max_left C 0)
  have hu_bdd : ∀ j, ∀ᵐ t ∂μ, ‖u j t‖ ≤ R := fun j ↦ (hu_mem j).mono fun t ht ↦ hU_bdd _ ht
  -- Embed into `H = L²([a, b]; EuclideanSpace ℝ (Fin m))` and extract a weak subsequence.
  let e : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm
  let eL : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) := e.toContinuousLinearMap
  have hv_memLp : ∀ j, MemLp (fun t ↦ e (u j t)) 2 μ := fun j ↦
    MemLp.of_bound (e.continuous.comp_aestronglyMeasurable (hu_meas j)) (‖eL‖ * R)
      ((hu_bdd j).mono fun t ht ↦
        (eL.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
  let v (j : ℕ) : Lp (EuclideanSpace ℝ (Fin m)) 2 μ := (hv_memLp j).toLp (fun t ↦ e (u j t))
  set R₂ : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹ * (‖eL‖ * R)
  have hv_ball : ∀ j, v j ∈ Metric.closedBall (0 : Lp (EuclideanSpace ℝ (Fin m)) 2 μ) R₂ := by
    intro j
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa [R₂, ENNReal.toReal_ofNat] using
      Lp.norm_le_of_ae_bound (f := v j) (C := ‖eL‖ * R) (by positivity)
        (by filter_upwards [(hv_memLp j).coeFn_toLp, hu_bdd j] with t hvt ht
            rw [hvt]
            exact (eL.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
  have h_comp := TauCeti.isCompact_toWeakSpace_closedBall
    (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
      (𝕜 := ℝ) (E := Lp (EuclideanSpace ℝ (Fin m)) 2 μ)) 0 R₂
  obtain ⟨_, ⟨w, _, hw_eq⟩, φ, hφ_mono, hφ_lim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact h_comp
      (x := fun j ↦ toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2 μ) (v j))
      (fun j ↦ mem_image_of_mem _ (hv_ball j))
  rw [← hw_eq] at hφ_lim
  let u_lim : ℝ → (Fin m → ℝ) := fun t ↦ e.symm (w t)
  have hu_lim_meas : AEStronglyMeasurable u_lim μ :=
    e.symm.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)
  have hu_lim_int : IntegrableOn u_lim (Icc a b) :=
    (e.symm.toContinuousLinearMap.comp_memLp w).integrable one_le_two
  -- Weak convergence against every `L²` scalar test function `ψ`.
  have hweak_L2 : ∀ (k : Fin m) (ψ : ℝ → ℝ), MemLp ψ 2 μ →
      Tendsto (fun r ↦ ∫ t in a..b, u (φ r) t k * ψ t) atTop
        (𝓝 (∫ t in a..b, u_lim t k * ψ t)) := fun k ψ hψ ↦ by
    let smulL : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single k (1 : ℝ))
    have hg_memLp : MemLp (fun t ↦ ψ t • EuclideanSpace.single k (1 : ℝ)) 2 μ :=
      smulL.comp_memLp' hψ
    let g := hg_memLp.toLp _
    let f : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin m)) 2 μ) := InnerProductSpace.toDual ℝ _ g
    have hf_lim : Tendsto (fun r ↦ f (v (φ r))) atTop (𝓝 (f w)) :=
      ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ _) f).tendsto _).comp hφ_lim
    have hfv : ∀ j, f (v j) = ∫ t in a..b, u j t k * ψ t := fun j ↦ by
      change ⟪g, v j⟫_ℝ = _
      rw [L2.inner_def, ← integral_Icc_eq_intervalIntegral hab]
      refine integral_congr_ae ?_
      filter_upwards [hg_memLp.coeFn_toLp, (hv_memLp j).coeFn_toLp] with t hgt hvt
      rw [hgt, hvt]
      simp [e, inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]
    have hfw : f w = ∫ t in a..b, u_lim t k * ψ t := by
      change ⟪g, w⟫_ℝ = _
      rw [L2.inner_def, ← integral_Icc_eq_intervalIntegral hab]
      refine integral_congr_ae ?_
      filter_upwards [hg_memLp.coeFn_toLp] with t hgt
      rw [hgt]; simp [u_lim, e, inner_smul_left, EuclideanSpace.inner_single_left, mul_comm]
    simpa only [hfv, hfw] using hf_lim
  -- Convexity + closedness of `U` preserve subinterval averages, hence `u_lim t ∈ U` a.e.
  have havg_mem : ∀ p q : ℝ, p ∈ Icc a b → q ∈ Icc a b → p < q →
      (q - p)⁻¹ • ∫ t in p..q, u_lim t ∈ U := fun p q hp hq hpq ↦ by
    have hsub : Ioc p q ⊆ Icc a b := fun t ht ↦ ⟨hp.1.trans ht.1.le, ht.2.trans hq.2⟩
    have hind_memLp : MemLp ((Ioc p q).indicator (fun _ : ℝ ↦ (1 : ℝ))) 2 μ :=
      MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioc) 1
        (Eventually.of_forall fun t ↦ by by_cases ht : t ∈ Ioc p q <;> simp [ht])
    have hu_int_Icc : ∀ r, IntegrableOn (u (φ r)) (Icc a b) := fun r ↦
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := R)).mono' (hu_meas (φ r))
        ((hu_bdd (φ r)).mono fun t ht ↦ by simpa [Real.norm_of_nonneg hR_nn] using ht)
    have hvec_tend : Tendsto (fun r ↦ (q - p)⁻¹ • ∫ t in p..q, u (φ r) t) atTop
        (𝓝 ((q - p)⁻¹ • ∫ t in p..q, u_lim t)) := by
      refine Tendsto.const_smul (tendsto_pi_nhds.mpr fun k ↦ ?_) (q - p)⁻¹
      let projK : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k
      have h_eq : ∀ f : ℝ → (Fin m → ℝ),
          (∫ t in a..b, f t k * (Ioc p q).indicator (fun _ : ℝ ↦ (1 : ℝ)) t) =
            ∫ t in p..q, f t k := fun f ↦ by
        rw [← integral_Icc_eq_intervalIntegral hab, intervalIntegral.integral_of_le hpq.le,
          show (fun t ↦ f t k * (Ioc p q).indicator (fun _ : ℝ ↦ (1 : ℝ)) t) =
            (Ioc p q).indicator (fun t ↦ f t k) by ext t; by_cases ht : t ∈ Ioc p q <;> simp [ht],
          setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
      have har : ∀ r, (∫ t in p..q, u (φ r) t) k = ∫ t in p..q, u (φ r) t k := fun r ↦ by
        rw [intervalIntegral.integral_of_le hpq.le, intervalIntegral.integral_of_le hpq.le]
        exact (projK.integral_comp_comm ((hu_int_Icc r).mono_set hsub)).symm
      have hal : (∫ t in p..q, u_lim t) k = ∫ t in p..q, u_lim t k := by
        rw [intervalIntegral.integral_of_le hpq.le, intervalIntegral.integral_of_le hpq.le]
        exact (projK.integral_comp_comm (hu_lim_int.mono_set hsub)).symm
      simpa only [har, hal, h_eq] using hweak_L2 k _ hind_memLp
    refine hU_comp.isClosed.mem_of_tendsto hvec_tend (Eventually.of_forall fun r ↦ ?_)
    have hvol0 : volume (Ioc p q) ≠ 0 := by
      rw [Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
    have havg := hU_conv.set_average_mem hU_comp.isClosed hvol0 measure_Ioc_lt_top.ne
      (ae_restrict_of_ae_restrict_of_subset hsub (hu_mem (φ r))) ((hu_int_Icc r).mono_set hsub)
    rwa [setAverage_eq, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hpq.le),
      ← intervalIntegral.integral_of_le hpq.le] at havg
  have hu_lim_mem : ∀ᵐ t ∂μ, u_lim t ∈ U := by
    have h_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hu_lim_int
    have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h_int.ae_hasDerivAt_integral, hne_b] with t ht htb htab
    have hslope := (ht (uIcc_of_le hab ▸ htab) t (uIcc_of_le hab ▸ htab)).tendsto_slope_zero_right
    simp only [intervalIntegral.integral_same, sub_zero] at hslope
    refine hU_comp.isClosed.mem_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (htab.2.lt_of_ne htb))] with h hh
    simpa only [add_sub_cancel_left] using
      havg_mem t (t + h) htab ⟨by linarith [htab.1, hh.1], by linarith [hh.2]⟩ (by linarith [hh.1])
  refine ⟨φ, u_lim, hφ_mono, hu_lim_meas, hu_lim_mem, fun k ψ hψ ↦
    tendsto_mul_integrableOn_of_tendsto_mul_memLp hab hR_nn
      (fun r ↦ (continuous_apply k).comp_aestronglyMeasurable (hu_meas (φ r)))
      (fun r ↦ (hu_bdd (φ r)).mono fun t ht ↦ (norm_le_pi_norm (u (φ r) t) k).trans ht)
      ((continuous_apply k).comp_aestronglyMeasurable hu_lim_meas)
      ((hu_lim_mem.mono fun t ht ↦ hU_bdd _ ht).mono fun t ht ↦
        (norm_le_pi_norm (u_lim t) k).trans ht)
      (hweak_L2 k) hψ⟩

/-- **Vector-valued weak pairing on subintervals.**
If real-valued controls `w r` converge weakly on `[a, b]` to `w_lim` against all scalar `L¹([a, b])`
test functions, and all `w r` and `w_lim` are a.e. bounded on `[a, b]`, then for any
finite-dimensional real normed space `F`, any `ψ ∈ L¹([a, b]; F)`, and any subinterval
`[c, d] ⊆ [a, b]`, `∫ t in c..d, w r t • ψ t → ∫ t in c..d, w_lim t • ψ t`. -/
theorem tendsto_intervalIntegral_smul_of_tendsto_mul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {a b c d R : ℝ} (hab : a ≤ b)
    (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d)
    {w : ℕ → ℝ → ℝ} {w_lim : ℝ → ℝ}
    (hw_meas : ∀ r, AEStronglyMeasurable (w r) (volume.restrict (Icc a b)))
    (hw_bdd : ∀ r, ∀ᵐ t ∂volume.restrict (Icc a b), |w r t| ≤ R)
    (hw_lim_meas : AEStronglyMeasurable w_lim (volume.restrict (Icc a b)))
    (hw_lim_bdd : ∀ᵐ t ∂volume.restrict (Icc a b), |w_lim t| ≤ R)
    (hweak : ∀ φ : ℝ → ℝ, IntegrableOn φ (Icc a b) →
      Tendsto (fun r ↦ ∫ t in a..b, w r t * φ t) atTop (𝓝 (∫ t in a..b, w_lim t * φ t)))
    {ψ : ℝ → F} (hψ : IntegrableOn ψ (Icc a b)) :
    Tendsto (fun r ↦ ∫ t in c..d, w r t • ψ t) atTop (𝓝 (∫ t in c..d, w_lim t • ψ t)) := by
  let B := Module.finBasis ℝ F
  have hsub : Ioc c d ⊆ Icc a b := fun t ht ↦ ⟨hc.1.trans ht.1.le, ht.2.trans hd.2⟩
  let coordL (i) : F →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp
    B.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  have hdecomp : ∀ g : ℝ → ℝ, AEStronglyMeasurable g (volume.restrict (Icc a b)) →
      (∀ᵐ t ∂volume.restrict (Icc a b), |g t| ≤ R) →
      (∫ t in c..d, g t • ψ t) =
        ∑ i, (∫ t in a..b, g t * (Ioc c d).indicator (fun s ↦ B.repr (ψ s) i) t) • B i := by
    intro g hg_m hg_b
    have hsmul_int : ∀ i, IntervalIntegrable (fun t ↦ (g t * B.repr (ψ t) i) • B i) volume c d :=
      fun i ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr <|
        ((integrableOn_mul_of_ae_bound hg_m hg_b ((coordL i).integrable_comp hψ)).mono_set
          hsub).smul_const (B i)
    have hfun : (fun t ↦ g t • ψ t) = fun t ↦ ∑ i, (g t * B.repr (ψ t) i) • B i := by
      ext t; conv_lhs => rw [← B.sum_repr (ψ t)]
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul ..
    rw [hfun, intervalIntegral.integral_finsetSum fun i _ ↦ hsmul_int i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_smul_const, ← integral_Icc_eq_intervalIntegral hab,
      intervalIntegral.integral_of_le hcd,
      show (fun t ↦ g t * (Ioc c d).indicator (fun s ↦ B.repr (ψ s) i) t) =
        (Ioc c d).indicator (fun t ↦ g t * B.repr (ψ t) i) by
          ext t; by_cases ht : t ∈ Ioc c d <;> simp [ht],
      setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub]
  simp_rw [hdecomp (w _) (hw_meas _) (hw_bdd _), hdecomp w_lim hw_lim_meas hw_lim_bdd]
  exact tendsto_finsetSum _ fun i _ ↦
    (hweak _ (((coordL i).integrable_comp hψ).indicator measurableSet_Ioc)).smul_const (B i)

end WeakControlCompactness

/-! ### Control-affine Carathéodory trajectory compactness -/

section ControlAffineCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any uniformly bounded solution `y` of a control-affine integral equation on `[0, T]` with
measurable control `u` valued a.e. in a compact set `U` automatically has an integrable integrand on
`[0, T]` (ruling out totalized Bochner-integral pathologies without assuming continuity of `y`). -/
private lemma integrableOn_controlAffine_of_eq_add_intervalIntegral {m : ℕ} {T R R_U M : ℝ}
    (hT : 0 < T) (hR_U : 0 ≤ R_U) (hM : 0 ≤ M)
    {F₀ : E → E} {F : Fin m → E → E}
    (hF₀_b : ∀ x ∈ Metric.closedBall (0 : E) R, ‖F₀ x‖ ≤ M)
    (hF_b : ∀ k, ∀ x ∈ Metric.closedBall (0 : E) R, ‖F k x‖ ≤ M)
    {u : ℝ → (Fin m → ℝ)}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bdd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖u t‖ ≤ R_U)
    {y : ℝ → E}
    (hy_bdd : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R)
    (hy_eq : ∀ t ∈ Icc 0 T, y t = y 0 +
      ∫ s in (0 : ℝ)..t, (F₀ (y s) + ∑ k : Fin m, u s k • F k (y s))) :
    IntegrableOn (fun s ↦ F₀ (y s) + ∑ k : Fin m, u s k • F k (y s)) (Icc 0 T) ∧
      (∀ᵐ s ∂volume.restrict (Icc 0 T),
        ‖F₀ (y s) + ∑ k : Fin m, u s k • F k (y s)‖ ≤ M + (m : ℝ) * (R_U * M)) := by
  let g : ℝ → E := fun s ↦ F₀ (y s) + ∑ k : Fin m, u s k • F k (y s)
  set L : ℝ := M + (m : ℝ) * (R_U * M)
  have hL_nn : 0 ≤ L := by positivity
  have hg_bdd : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖g s‖ ≤ L := by
    filter_upwards [hu_bdd, ae_restrict_mem measurableSet_Icc] with s hsu hs
    have hy_mem : y s ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hy_bdd s hs
    have hsum : ‖∑ k : Fin m, u s k • F k (y s)‖ ≤ (m : ℝ) * (R_U * M) := by
      calc ‖∑ k : Fin m, u s k • F k (y s)‖
        _ ≤ ∑ k : Fin m, ‖u s k • F k (y s)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin m, (R_U * M) := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((norm_le_pi_norm (u s) k).trans hsu) (hF_b k _ hy_mem)
              (norm_nonneg _) hR_U
        _ = (m : ℝ) * (R_U * M) := by simp
    exact (norm_add_le _ _).trans (add_le_add (hF₀_b _ hy_mem) hsum)
  refine ⟨?_, hg_bdd⟩
  by_contra hnot
  let B : Set ℝ := {t ∈ Icc (0 : ℝ) T | ¬ IntegrableOn g (Icc 0 t)}
  have hB_ne : B.Nonempty := ⟨T, ⟨hT.le, le_rfl⟩, hnot⟩
  have hB_bdd : BddBelow B := ⟨0, fun t ht ↦ ht.1.1⟩
  set t₀ : ℝ := sInf B
  have ht₀_nonneg : 0 ≤ t₀ := le_csInf hB_ne fun t ht ↦ ht.1.1
  have ht₀_le : t₀ ≤ T := csInf_le hB_bdd ⟨⟨hT.le, le_rfl⟩, hnot⟩
  have hmeas_left : AEStronglyMeasurable g (volume.restrict (Ico (0 : ℝ) t₀)) := by
    rcases ht₀_nonneg.eq_or_lt with h0 | ht₀_pos
    · rw [← h0, Ico_self, Measure.restrict_empty]
      exact aestronglyMeasurable_zero_measure (f := g)
    have hunion : Ico (0 : ℝ) t₀ = ⋃ n : ℕ, Icc 0 (t₀ - t₀ / ((n : ℝ) + 2)) := by
      ext s; simp only [mem_Ico, mem_iUnion, mem_Icc]
      refine ⟨fun ⟨hs0, hst⟩ ↦ ?_, fun ⟨n, hs0, hsn⟩ ↦
        ⟨hs0, by linarith [div_pos ht₀_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (t₀ / (t₀ - s))
      refine ⟨n, hs0, ?_⟩
      have h1 : t₀ / ((n : ℝ) + 2) < t₀ - s :=
        (div_lt_iff₀ (by positivity)).mpr <| by nlinarith [(div_lt_iff₀ (sub_pos.mpr hst)).mp hn]
      linarith
    rw [hunion, aestronglyMeasurable_iUnion_iff]
    intro n
    set tn : ℝ := t₀ - t₀ / ((n : ℝ) + 2)
    have htn_lt : tn < t₀ := by linarith [div_pos ht₀_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have htn_mem : tn ∈ Icc (0 : ℝ) T :=
      ⟨by linarith [div_le_self ht₀_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)],
        htn_lt.le.trans ht₀_le⟩
    exact (by_contra fun htn_not ↦ not_le_of_gt htn_lt (csInf_le hB_bdd ⟨htn_mem, htn_not⟩) :
      IntegrableOn g (Icc 0 tn)).aestronglyMeasurable
  have hy_const_right : ∀ t ∈ Ioc t₀ T, y t = y 0 := fun t ht ↦ by
    obtain ⟨b, hb, hbt⟩ := exists_lt_of_csInf_lt hB_ne ht.1
    have hnot_ii : ¬ IntervalIntegrable g volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (ht₀_nonneg.trans ht.1.le)]
      exact fun hint ↦ hb.2 (hint.mono_set (Icc_subset_Icc_right hbt.le))
    simpa only [g, intervalIntegral.integral_undef hnot_ii, add_zero] using
      hy_eq t ⟨ht₀_nonneg.trans ht.1.le, ht.2⟩
  have hmeas_right : AEStronglyMeasurable g (volume.restrict (Ioc t₀ T)) := by
    have hsub : Ioc t₀ T ⊆ Icc 0 T := fun s hs ↦ ⟨ht₀_nonneg.trans hs.1.le, hs.2⟩
    have hmeas_c : AEStronglyMeasurable (fun s ↦ F₀ (y 0) + ∑ k : Fin m, u s k • F k (y 0))
        (volume.restrict (Ioc t₀ T)) :=
      aestronglyMeasurable_const.add (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        (((continuous_apply k).comp_aestronglyMeasurable hu_meas).mono_measure
          (Measure.restrict_mono hsub le_rfl)).smul aestronglyMeasurable_const)
    refine hmeas_c.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simp [g, hy_const_right s hs]
  have hsplit : volume.restrict (Icc 0 T) =
      volume.restrict (Ico (0 : ℝ) t₀) + volume.restrict (Ioc t₀ T) := by
    have hdisj : Disjoint (Ico (0 : ℝ) t₀) (Icc t₀ T) :=
      disjoint_left.mpr fun x (h1 : x ∈ Ico (0 : ℝ) t₀) (h2 : x ∈ Icc t₀ T) ↦ not_lt_of_ge h2.1 h1.2
    rw [(Ico_union_Icc_eq_Icc ht₀_nonneg ht₀_le).symm,
      Measure.restrict_union hdisj measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact hnot <| (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := L)).mono'
    (hsplit ▸ hmeas_left.add_measure hmeas_right)
    (hg_bdd.mono fun t ht ↦ by simpa [Real.norm_of_nonneg hL_nn] using ht)

private lemma lipschitz_controlAffine_of_eq_add_intervalIntegral {m : ℕ} {T R R_U M : ℝ}
    (hT : 0 < T) (hR_U : 0 ≤ R_U) (hM : 0 ≤ M)
    {F₀ : E → E} {F : Fin m → E → E}
    (hF₀_b : ∀ x ∈ Metric.closedBall (0 : E) R, ‖F₀ x‖ ≤ M)
    (hF_b : ∀ k, ∀ x ∈ Metric.closedBall (0 : E) R, ‖F k x‖ ≤ M)
    {u : ℝ → (Fin m → ℝ)}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bdd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖u t‖ ≤ R_U)
    {y : ℝ → E}
    (hy_bdd : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ R)
    (hy_eq : ∀ t ∈ Icc 0 T, y t = y 0 +
      ∫ s in (0 : ℝ)..t, (F₀ (y s) + ∑ k : Fin m, u s k • F k (y s))) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖y t - y s‖ ≤ (M + (m : ℝ) * (R_U * M)) * |t - s| := by
  obtain ⟨hg_int, hg_bdd⟩ := integrableOn_controlAffine_of_eq_add_intervalIntegral hT hR_U hM
    hF₀_b hF_b hu_meas hu_bdd hy_bdd hy_eq
  set L : ℝ := M + (m : ℝ) * (R_U * M)
  have h_le : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → ‖y b - y a‖ ≤ L * (b - a) :=
    fun a ha b hb hab ↦ by
      have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
        (hg_int.mono_set (Icc_subset_Icc_right ha.2))
      have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hg_int.mono_set (Icc_subset_Icc ha.1 hb.2))
      have hdiff : y b - y a = ∫ τ in a..b, (F₀ (y τ) + ∑ k : Fin m, u τ k • F k (y τ)) := by
        rw [hy_eq b hb, hy_eq a ha, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
      rw [hdiff]
      refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ intervalIntegrable_const).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg_bdd] with τ hτ hτab
      exact hτ ⟨ha.1.trans hτab.1.le, hτab.2.trans hb.2⟩
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact h_le s hs t ht hst
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]; exact h_le t ht s hs hts

/-- Rescaling `s ↦ s * c` (`c > 0`) is quasi-measure-preserving from `volume.restrict (Icc 0 S)` to
`volume.restrict (Icc 0 (S * c))`. -/
private lemma quasiMeasurePreserving_mul_right_Icc {S c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun s : ℝ ↦ s * c)
      (volume.restrict (Icc 0 S)) (volume.restrict (Icc 0 (S * c))) := by
  have hm : Measurable (fun s : ℝ ↦ s * c) := measurable_mul_const c
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA hzero ↦ ?_⟩
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA)]
  rw [Measure.restrict_apply hA] at hzero
  have hpre : (fun s : ℝ ↦ s * c) ⁻¹' A ∩ Icc 0 S = (c • ·) ⁻¹' (A ∩ Icc 0 (S * c)) := by
    ext s; simp only [mem_inter_iff, mem_preimage, mem_Icc, smul_eq_mul, mul_comm c s]
    exact ⟨fun ⟨hsA, h0, hS⟩ ↦ ⟨hsA, mul_nonneg h0 hc.le, mul_le_mul_of_nonneg_right hS hc.le⟩,
      fun ⟨hsA, h0, hS⟩ ↦ ⟨hsA, nonneg_of_mul_nonneg_left h0 hc, le_of_mul_le_mul_right hS hc⟩⟩
  rw [hpre, Measure.addHaar_preimage_smul volume hc.ne', hzero, mul_zero]

variable [FiniteDimensional ℝ E]

/-- Arzelà–Ascoli sequential compactness on `[0, S]` for uniformly bounded, uniformly Lipschitz
curves in a finite-dimensional real normed space. -/
private lemma exists_subseq_tendstoUniformlyOn_of_lipschitz {S R L : ℝ} (hS : 0 < S) (hL : 0 ≤ L)
    {y : ℕ → ℝ → E}
    (hy_bdd : ∀ j, ∀ s ∈ Icc 0 S, ‖y j s‖ ≤ R)
    (hy_lip : ∀ j, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S, ‖y j t - y j s‖ ≤ L * |t - s|) :
    ∃ (ψ : ℕ → ℕ) (y_lim : ℝ → E), StrictMono ψ ∧
      TendstoUniformlyOn (fun r ↦ y (ψ r)) y_lim atTop (Icc 0 S) := by
  have hy_cont : ∀ j, ContinuousOn (y j) (Icc 0 S) := fun j ↦
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun t ht s hs ↦ by
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hL]
      exact hy_lip j s hs t ht).continuousOn
  let Y (j : ℕ) : BoundedContinuousFunction (Icc (0 : ℝ) S) E :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : Icc (0 : ℝ) S ↦ y j t.val,
        (hy_cont j).comp_continuous continuous_subtypeVal Subtype.prop⟩
  have hY_compact : IsCompact (closure (range Y)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) R)
      (isCompact_closedBall 0 R) (range Y) ?_ ?_
    · rintro _ t ⟨j, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]; exact hy_bdd j t.val t.property
    · rw [Equicontinuous]; intro t₀; rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      set δ : ℝ := ε / (2 * (L + 1))
      refine ⟨Metric.ball t₀ δ, Metric.ball_mem_nhds t₀ (div_pos hε (by positivity)),
        fun t₁ ht₁ t₂ ht₂ ⟨_, j, rfl⟩ ↦ ?_⟩
      change dist (y j t₁.val) (y j t₂.val) < ε
      rw [dist_eq_norm]
      have h1 : |t₁.val - t₀.val| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht₁
      have h2 : |t₂.val - t₀.val| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht₂
      have htri : |t₁.val - t₂.val| ≤ |t₁.val - t₀.val| + |t₂.val - t₀.val| := by
        simpa only [sub_sub_sub_cancel_right] using abs_sub (t₁.val - t₀.val) (t₂.val - t₀.val)
      have hdist : |t₁.val - t₂.val| < 2 * δ := by linarith
      calc ‖y j t₁.val - y j t₂.val‖
        _ ≤ L * |t₁.val - t₂.val| := hy_lip j t₂.val t₂.property t₁.val t₁.property
        _ ≤ (L + 1) * |t₁.val - t₂.val| := by nlinarith [abs_nonneg (t₁.val - t₂.val)]
        _ < (L + 1) * (2 * δ) := mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε := by dsimp only [δ]; field_simp
  obtain ⟨Y_lim, _, ψ, hψ_mono, hψ_lim⟩ := hY_compact.isSeqCompact fun j ↦
    subset_closure (mem_range_self j)
  refine ⟨ψ, IccExtend hS.le Y_lim.toContinuousMap, hψ_mono, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψ_lim ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun r hr t ht ↦ ?_⟩
  rw [dist_comm]
  calc dist (y (ψ r) t) (IccExtend hS.le Y_lim.toContinuousMap t)
    _ = dist (Y (ψ r) ⟨t, ht⟩) (Y_lim ⟨t, ht⟩) := by simp [Y, IccExtend_of_mem hS.le _ ht]
    _ ≤ dist (Y (ψ r)) Y_lim := BoundedContinuousFunction.dist_coe_le_dist _
    _ < ε := hN r hr

/-- Passage to the limit in the control-affine integral under uniform convergence of trajectories
and weak control convergence on `[0, S]`. -/
private lemma tendsto_controlAffine_integral {m : ℕ} {S R R_U M : ℝ}
    (hS : 0 < S) (hR_U : 0 ≤ R_U)
    {F₀ : E → E} {F : Fin m → E → E}
    (hF₀ : Continuous F₀) (hF : ∀ k, Continuous (F k))
    (hF₀_b : ∀ x ∈ Metric.closedBall (0 : E) R, ‖F₀ x‖ ≤ M)
    (hF_b : ∀ k, ∀ x ∈ Metric.closedBall (0 : E) R, ‖F k x‖ ≤ M)
    {y_seq : ℕ → ℝ → E} {y_lim : ℝ → E}
    (hy_cont : ∀ r, ContinuousOn (y_seq r) (Icc 0 S))
    (hy_bdd : ∀ r, ∀ s ∈ Icc 0 S, ‖y_seq r s‖ ≤ R)
    (hy_unif : TendstoUniformlyOn y_seq y_lim atTop (Icc 0 S))
    {u_seq : ℕ → ℝ → (Fin m → ℝ)} {u_lim : ℝ → (Fin m → ℝ)}
    (hu_meas : ∀ r, AEStronglyMeasurable (u_seq r) (volume.restrict (Icc 0 S)))
    (hu_bdd : ∀ r, ∀ᵐ s ∂volume.restrict (Icc 0 S), ‖u_seq r s‖ ≤ R_U)
    (hu_lim_meas : AEStronglyMeasurable u_lim (volume.restrict (Icc 0 S)))
    (hu_lim_bdd : ∀ᵐ s ∂volume.restrict (Icc 0 S), ‖u_lim s‖ ≤ R_U)
    (hweak : ∀ (k : Fin m) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc 0 S) →
      Tendsto (fun r ↦ ∫ s in (0 : ℝ)..S, u_seq r s k * ψ s) atTop
        (𝓝 (∫ s in (0 : ℝ)..S, u_lim s k * ψ s)))
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t,
        (F₀ (y_seq r s) + ∑ k : Fin m, u_seq r s k • F k (y_seq r s))) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, (F₀ (y_lim s) + ∑ k : Fin m, u_lim s k • F k (y_lim s)))) := by
  have hy_lim_cont : ContinuousOn y_lim (Icc 0 S) :=
    hy_unif.continuousOn (Eventually.of_forall hy_cont).frequently
  have hy_lim_bdd : ∀ s ∈ Icc 0 S, ‖y_lim s‖ ≤ R := fun s hs ↦
    le_of_tendsto (hy_unif.tendsto_at hs).norm (Eventually.of_forall fun r ↦ hy_bdd r s hs)
  have hsub : Icc 0 t ⊆ Icc 0 S := Icc_subset_Icc_right ht.2
  have hsub_ioc : Ioc 0 t ⊆ Icc 0 S := Ioc_subset_Icc_self.trans hsub
  have h_ctrl_int : ∀ (k : Fin m) (z : ℝ → E) (w : ℝ → (Fin m → ℝ)),
      ContinuousOn z (Icc 0 S) → (∀ s ∈ Icc 0 S, ‖z s‖ ≤ R) →
      AEStronglyMeasurable w (volume.restrict (Icc 0 S)) →
      (∀ᵐ s ∂volume.restrict (Icc 0 S), ‖w s‖ ≤ R_U) →
      IntervalIntegrable (fun s ↦ w s k • F k (z s)) volume 0 t := fun k z w hz hzb hwm hwb ↦ by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    refine ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := R_U * M)).mono_set hsub).mono'
      ((((continuous_apply k).comp_aestronglyMeasurable hwm).smul
        (((hF k).comp_continuousOn hz).aestronglyMeasurable measurableSet_Icc)).mono_measure
          (Measure.restrict_mono hsub le_rfl)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hwb,
      ae_restrict_mem measurableSet_Icc] with s hsw hs
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((norm_le_pi_norm (w s) k).trans hsw)
      (hF_b k _ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hzb s (hsub hs)))
      (norm_nonneg _) hR_U
  have hsplit : ∀ (z : ℝ → E) (w : ℝ → (Fin m → ℝ)),
      ContinuousOn z (Icc 0 S) → (∀ s ∈ Icc 0 S, ‖z s‖ ≤ R) →
      AEStronglyMeasurable w (volume.restrict (Icc 0 S)) →
      (∀ᵐ s ∂volume.restrict (Icc 0 S), ‖w s‖ ≤ R_U) →
      (∫ s in (0 : ℝ)..t, (F₀ (z s) + ∑ k : Fin m, w s k • F k (z s))) =
        (∫ s in (0 : ℝ)..t, F₀ (z s)) +
          ∑ k : Fin m, ∫ s in (0 : ℝ)..t, w s k • F k (z s) := fun z w hz hzb hwm hwb ↦ by
    have hdrift : IntervalIntegrable (fun s ↦ F₀ (z s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hF₀.comp_continuousOn hz).integrableOn_Icc.mono_set hsub)
    have hsum_ii : IntervalIntegrable (fun s ↦ ∑ k : Fin m, w s k • F k (z s)) volume 0 t := by
      rw [show (fun s ↦ ∑ k : Fin m, w s k • F k (z s)) =
        ∑ k : Fin m, (fun s ↦ w s k • F k (z s)) by ext s; simp]
      exact IntervalIntegrable.sum Finset.univ fun k _ ↦ h_ctrl_int k z w hz hzb hwm hwb
    rw [intervalIntegral.integral_add hdrift hsum_ii,
      intervalIntegral.integral_finsetSum fun k _ ↦ h_ctrl_int k z w hz hzb hwm hwb]
  simp_rw [hsplit (y_seq _) (u_seq _) (hy_cont _) (hy_bdd _) (hu_meas _) (hu_bdd _),
    hsplit y_lim u_lim hy_lim_cont hy_lim_bdd hu_lim_meas hu_lim_bdd]
  have hdrift_tend : Tendsto (fun r ↦ ∫ s in (0 : ℝ)..t, F₀ (y_seq r s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, F₀ (y_lim s))) := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun r ↦ (((hF₀.comp_continuousOn (hy_cont r)).aestronglyMeasurable
        measurableSet_Icc).mono_measure (Measure.restrict_mono hsub_ioc le_rfl)))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun r ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hF₀_b _ (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hy_bdd r s (hsub_ioc hs)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hF₀.tendsto (y_lim s)).comp (hy_unif.tendsto_at (hsub_ioc hs)))
  refine hdrift_tend.add (tendsto_finsetSum _ fun k _ ↦ ?_)
  have hweak_k := tendsto_intervalIntegral_smul_of_tendsto_mul hS.le
    (left_mem_Icc.mpr hS.le) ht ht.1
    (fun r ↦ (continuous_apply k).comp_aestronglyMeasurable (hu_meas r))
    (fun r ↦ (hu_bdd r).mono fun s hs ↦ (norm_le_pi_norm (u_seq r s) k).trans hs)
    ((continuous_apply k).comp_aestronglyMeasurable hu_lim_meas)
    (hu_lim_bdd.mono fun s hs ↦ (norm_le_pi_norm (u_lim s) k).trans hs)
    (hweak k) ((hF k).comp_continuousOn hy_lim_cont).integrableOn_Icc
  have hdiff_tend : Tendsto
      (fun r ↦ ∫ s in (0 : ℝ)..t, u_seq r s k • (F k (y_seq r s) - F k (y_lim s))) atTop (𝓝 0) := by
    have hnorm_tend : Tendsto
        (fun r ↦ ∫ s in (0 : ℝ)..t, R_U * ‖F k (y_seq r s) - F k (y_lim s)‖) atTop (𝓝 0) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      suffices Tendsto (fun r ↦ ∫ s in Ioc (0 : ℝ) t, R_U * ‖F k (y_seq r s) - F k (y_lim s)‖)
          atTop (𝓝 (∫ _ in Ioc (0 : ℝ) t, (0 : ℝ))) by
        simpa only [integral_zero] using this
      refine tendsto_integral_of_dominated_convergence
        (F := fun r s ↦ R_U * ‖F k (y_seq r s) - F k (y_lim s)‖) (fun _ ↦ R_U * (M + M))
        (fun r ↦ ((continuousOn_const.mul (((hF k).comp_continuousOn (hy_cont r)).sub
          ((hF k).comp_continuousOn hy_lim_cont)).norm).aestronglyMeasurable
            measurableSet_Icc).mono_measure (Measure.restrict_mono hsub_ioc le_rfl))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun r ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_of_nonneg (mul_nonneg hR_U (norm_nonneg _))]
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hR_U
          · exact hF_b k _ (by
              rw [Metric.mem_closedBall, dist_zero_right]; exact hy_bdd r s (hsub_ioc hs))
          · exact hF_b k _ (by
              rw [Metric.mem_closedBall, dist_zero_right]; exact hy_lim_bdd s (hsub_ioc hs)))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hpt : Tendsto (fun r ↦ F k (y_seq r s) - F k (y_lim s)) atTop (𝓝 0) := by
            simpa only [Function.comp_apply, sub_self] using
              (((hF k).tendsto (y_lim s)).comp (hy_unif.tendsto_at (hsub_ioc hs))).sub
                (tendsto_const_nhds (x := F k (y_lim s)))
          simpa only [norm_zero, mul_zero] using hpt.norm.const_mul R_U)
    refine squeeze_zero_norm (fun r ↦ intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ ?_)
      hnorm_tend
    · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu_bdd r)] with s hsu hs
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (u_seq r s) k).trans (hsu (hsub_ioc hs)))
        (norm_nonneg _)
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((continuousOn_const.mul (((hF k).comp_continuousOn (hy_cont r)).sub
          ((hF k).comp_continuousOn hy_lim_cont)).norm).integrableOn_Icc.mono_set hsub)
  have hcombine := hdiff_tend.add hweak_k
  rw [zero_add] at hcombine
  refine hcombine.congr fun r ↦ ?_
  have hi1 := h_ctrl_int k (y_seq r) (u_seq r) (hy_cont r) (hy_bdd r) (hu_meas r) (hu_bdd r)
  have hi2 := h_ctrl_int k y_lim (u_seq r) hy_lim_cont hy_lim_bdd (hu_meas r) (hu_bdd r)
  rw [show (fun s ↦ u_seq r s k • (F k (y_seq r s) - F k (y_lim s))) =
    fun s ↦ u_seq r s k • F k (y_seq r s) - u_seq r s k • F k (y_lim s) by
      ext s; exact smul_sub _ _ _,
    intervalIntegral.integral_sub hi1 hi2]
  simp only [Function.comp_apply, sub_add_cancel]

/-- **Converging-horizon control-affine trajectory compactness (Vinter, Theorem 2.5.3).**
Let `S_seq j → S` with `0 < S` and `0 < S_seq j`, let `U ⊆ Fin m → ℝ` be compact and convex,
let `F₀, F k : E → E` be continuous on a finite-dimensional real normed space `E`, and let
`(y j, u j)` be a sequence of uniformly bounded control-affine Carathéodory integral solutions on
`[0, S_seq j]` with `u j` measurable and taking values in `U` a.e. on `[0, S_seq j]`. Then there
exist a strictly increasing subsequence `φ`, an absolutely continuous limit trajectory `y_lim` on
`[0, S]`, and a measurable limit control `u_lim` taking values in `U` a.e. on `[0, S]` such that
the rescaled trajectories `s ↦ y (φ r) (s * (S_seq (φ r) / S))` converge uniformly to `y_lim` on
`[0, S]` and `(y_lim, u_lim)` solves the control-affine integral equation on `[0, S]`. -/
theorem exists_subseq_tendstoUniformlyOn_controlAffine_varyingHorizon {m : ℕ}
    {S : ℝ} (hS : 0 < S) {S_seq : ℕ → ℝ} (hS_pos : ∀ j, 0 < S_seq j)
    (hS_tend : Tendsto S_seq atTop (𝓝 S))
    {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {F₀ : E → E} {F : Fin m → E → E}
    (hF₀ : Continuous F₀) (hF : ∀ k : Fin m, Continuous (F k))
    {u : ℕ → ℝ → (Fin m → ℝ)} {y : ℕ → ℝ → E}
    (hu_meas : ∀ j, AEStronglyMeasurable (u j) (volume.restrict (Icc 0 (S_seq j))))
    (hu_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 (S_seq j)), u j t ∈ U)
    (hy_bdd : ∃ R, ∀ j, ∀ t ∈ Icc 0 (S_seq j), ‖y j t‖ ≤ R)
    (hy_eq : ∀ j, ∀ t ∈ Icc 0 (S_seq j),
      y j t = y j 0 + ∫ s in (0 : ℝ)..t, (F₀ (y j s) + ∑ k : Fin m, u j s k • F k (y j s))) :
    ∃ (φ : ℕ → ℕ) (y_lim : ℝ → E) (u_lim : ℝ → (Fin m → ℝ)),
      StrictMono φ ∧
      AEStronglyMeasurable u_lim (volume.restrict (Icc 0 S)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 S), u_lim t ∈ U) ∧
      AbsolutelyContinuousOnInterval y_lim 0 S ∧
      TendstoUniformlyOn (fun r s ↦ y (φ r) (s * (S_seq (φ r) / S))) y_lim atTop (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, y_lim t = y_lim 0 +
        ∫ s in (0 : ℝ)..t, (F₀ (y_lim s) + ∑ k : Fin m, u_lim s k • F k (y_lim s)) := by
  obtain ⟨R₀, hR₀⟩ := hy_bdd
  set R : ℝ := max R₀ 0
  have hy_R : ∀ j, ∀ t ∈ Icc 0 (S_seq j), ‖y j t‖ ≤ R := fun j t ht ↦
    (hR₀ j t ht).trans (le_max_left R₀ 0)
  obtain ⟨C_U, hC_U⟩ := hU_comp.isBounded.subset_closedBall (0 : Fin m → ℝ)
  set R_U : ℝ := max C_U 0
  have hR_U_nn : 0 ≤ R_U := le_max_right C_U 0
  have hU_bdd : ∀ x ∈ U, ‖x‖ ≤ R_U := fun x hx ↦
    (dist_zero_right x ▸ Metric.mem_closedBall.mp (hC_U hx)).trans (le_max_left C_U 0)
  -- Uniform bound `M_f` for `F₀` and all `F k` on `closedBall 0 R`.
  have hball_comp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  obtain ⟨M₀, hM₀⟩ := hball_comp.exists_bound_of_continuousOn hF₀.continuousOn
  choose Mf hMf using fun k : Fin m ↦ hball_comp.exists_bound_of_continuousOn (hF k).continuousOn
  set M_f : ℝ := max M₀ 0 + ∑ k : Fin m, max (Mf k) 0
  have hM_nn : 0 ≤ M_f := add_nonneg (le_max_right _ _)
    (Finset.sum_nonneg fun k _ ↦ le_max_right _ _)
  have hF₀_b : ∀ x ∈ Metric.closedBall (0 : E) R, ‖F₀ x‖ ≤ M_f := fun x hx ↦ by
    have := Finset.sum_nonneg (s := Finset.univ) fun k : Fin m ↦ fun _ ↦ le_max_right (Mf k) 0
    linarith [(hM₀ x hx).trans (le_max_left M₀ 0)]
  have hF_b : ∀ k, ∀ x ∈ Metric.closedBall (0 : E) R, ‖F k x‖ ≤ M_f := fun k x hx ↦ by
    have h1 := (hMf k x hx).trans (le_max_left (Mf k) 0)
    have h2 := Finset.single_le_sum (fun j _ ↦ le_max_right (Mf j) 0) (Finset.mem_univ k)
    linarith [le_max_right M₀ 0]
  -- Rescaling factors `lam j = S_seq j / S → 1` and uniform upper bound `Λ`.
  let lam (j : ℕ) : ℝ := S_seq j / S
  have hlam_pos : ∀ j, 0 < lam j := fun j ↦ div_pos (hS_pos j) hS
  have hlam_tend : Tendsto lam atTop (𝓝 1) := by
    simpa only [div_self hS.ne'] using hS_tend.div_const S
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlam_tend 1 zero_lt_one
  set Λ : ℝ := max 2 (∑ j ∈ Finset.range N₀, lam j)
  have hlam_le : ∀ j, lam j ≤ Λ := fun j ↦ by
    by_cases hj : N₀ ≤ j
    · have h := hN₀ j hj; rw [Real.dist_eq, abs_lt] at h
      exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (Finset.single_le_sum (fun i _ ↦ (hlam_pos i).le)
        (Finset.mem_range.mpr (not_le.mp hj))) (le_max_right _ _)
  -- Rescaled trajectories `yTilde` and controls `uTilde` on `[0, S]`.
  let yTilde (j : ℕ) (s : ℝ) : E := y j (s * lam j)
  let uTilde (j : ℕ) (s : ℝ) : Fin m → ℝ := u j (s * lam j)
  have hS_lam : ∀ j, S * lam j = S_seq j := fun j ↦ mul_div_cancel₀ (S_seq j) hS.ne'
  have hmem_lam : ∀ j {s}, s ∈ Icc 0 S → s * lam j ∈ Icc 0 (S_seq j) := fun j _ hs ↦
    ⟨mul_nonneg hs.1 (hlam_pos j).le,
      by rw [← hS_lam j]; exact mul_le_mul_of_nonneg_right hs.2 (hlam_pos j).le⟩
  have hqmp : ∀ j, QuasiMeasurePreserving (fun s : ℝ ↦ s * lam j)
      (volume.restrict (Icc 0 S)) (volume.restrict (Icc 0 (S_seq j))) := fun j ↦ by
    simpa only [hS_lam j] using quasiMeasurePreserving_mul_right_Icc (S := S) (hlam_pos j)
  have huT_meas : ∀ j, AEStronglyMeasurable (uTilde j) (volume.restrict (Icc 0 S)) := fun j ↦
    (hu_meas j).comp_quasiMeasurePreserving (hqmp j)
  have huT_mem : ∀ j, ∀ᵐ s ∂volume.restrict (Icc 0 S), uTilde j s ∈ U := fun j ↦
    (hqmp j).ae (hu_mem j)
  have huT_bdd : ∀ j, ∀ᵐ s ∂volume.restrict (Icc 0 S), ‖uTilde j s‖ ≤ R_U := fun j ↦
    (huT_mem j).mono fun s hs ↦ hU_bdd _ hs
  have hyT_bdd : ∀ j, ∀ s ∈ Icc 0 S, ‖yTilde j s‖ ≤ R := fun j s hs ↦ hy_R j _ (hmem_lam j hs)
  -- Uniform Lipschitz constant `L_unif` for `yTilde j` on `[0, S]`.
  set L : ℝ := M_f + (m : ℝ) * (R_U * M_f)
  set L_unif : ℝ := Λ * L
  have hL_nn : 0 ≤ L := by positivity
  have hL_unif_nn : 0 ≤ L_unif := mul_nonneg (le_trans (by norm_num) (le_max_left _ _)) hL_nn
  have hyT_lip : ∀ j, ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      ‖yTilde j t - yTilde j s‖ ≤ L_unif * |t - s| := fun j s hs t ht ↦ by
    have hlip_j := lipschitz_controlAffine_of_eq_add_intervalIntegral (hS_pos j)
      hR_U_nn hM_nn hF₀_b hF_b (hu_meas j) ((hu_mem j).mono fun s hs ↦ hU_bdd _ hs)
      (hy_R j) (hy_eq j) _ (hmem_lam j hs) _ (hmem_lam j ht)
    calc ‖yTilde j t - yTilde j s‖
      _ ≤ L * |t * lam j - s * lam j| := hlip_j
      _ = (lam j * L) * |t - s| := by
          rw [← sub_mul, abs_mul, abs_of_pos (hlam_pos j)]; ring
      _ ≤ L_unif * |t - s| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hlam_le j) hL_nn) (abs_nonneg _)
  have hyT_cont : ∀ j, ContinuousOn (yTilde j) (Icc 0 S) := fun j ↦
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L_unif) fun t ht s hs ↦ by
      rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hL_unif_nn]
      exact hyT_lip j s hs t ht).continuousOn
  have hyT_eq : ∀ j, ∀ t ∈ Icc 0 S, yTilde j t = yTilde j 0 +
      lam j • ∫ s in (0 : ℝ)..t, (F₀ (yTilde j s) + ∑ k : Fin m, uTilde j s k • F k (yTilde j s)) :=
    fun j t ht ↦ by
      have hcomp := intervalIntegral.integral_comp_mul_right
        (f := fun τ ↦ F₀ (y j τ) + ∑ k : Fin m, u j τ k • F k (y j τ)) (hlam_pos j).ne'
        (a := (0 : ℝ)) (b := t)
      simp only [zero_mul] at hcomp
      have hsmul : lam j • ∫ s in (0 : ℝ)..t,
          (F₀ (yTilde j s) + ∑ k : Fin m, uTilde j s k • F k (yTilde j s)) =
          ∫ τ in (0 : ℝ)..(t * lam j), (F₀ (y j τ) + ∑ k : Fin m, u j τ k • F k (y j τ)) := by
        rw [hcomp, smul_smul, mul_inv_cancel₀ (hlam_pos j).ne', one_smul]
      simpa only [yTilde, zero_mul, hsmul] using hy_eq j (t * lam j) (hmem_lam j ht)
  -- Extract uniformly convergent trajectory subsequence and weakly convergent control subsequence.
  obtain ⟨ψ, y_lim, hψ_mono, hy_unif_ψ⟩ :=
    exists_subseq_tendstoUniformlyOn_of_lipschitz hS hL_unif_nn hyT_bdd hyT_lip
  obtain ⟨η, u_lim, hη_mono, hu_lim_meas, hu_lim_mem, hweak⟩ :=
    exists_subseq_weak_tendsto_mem_convex hS.le hU_comp hU_conv
      (fun r ↦ huT_meas (ψ r)) (fun r ↦ huT_mem (ψ r))
  let φ : ℕ → ℕ := ψ ∘ η
  have hφ_mono : StrictMono φ := hψ_mono.comp hη_mono
  have hy_unif_φ : TendstoUniformlyOn (fun r ↦ yTilde (φ r)) y_lim atTop (Icc 0 S) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hy_unif_ψ ε hε)
      exact Filter.eventually_atTop.mpr
        ⟨N, fun r hr t ht ↦ hN (η r) (hr.trans (hη_mono.id_le r)) t ht⟩
  have hu_lim_bdd : ∀ᵐ s ∂volume.restrict (Icc 0 S), ‖u_lim s‖ ≤ R_U :=
    hu_lim_mem.mono fun s hs ↦ hU_bdd _ hs
  have hy_lim_eq : ∀ t ∈ Icc 0 S, y_lim t = y_lim 0 +
      ∫ s in (0 : ℝ)..t, (F₀ (y_lim s) + ∑ k : Fin m, u_lim s k • F k (y_lim s)) := fun t ht ↦ by
    have hint_tend := tendsto_controlAffine_integral hS hR_U_nn hF₀ hF hF₀_b hF_b
      (fun r ↦ hyT_cont (φ r)) (fun r ↦ hyT_bdd (φ r)) hy_unif_φ
      (fun r ↦ huT_meas (φ r)) (fun r ↦ huT_bdd (φ r)) hu_lim_meas hu_lim_bdd hweak ht
    have hrhs : Tendsto (fun r ↦ yTilde (φ r) 0 + lam (φ r) • ∫ s in (0 : ℝ)..t,
          (F₀ (yTilde (φ r) s) + ∑ k : Fin m, uTilde (φ r) s k • F k (yTilde (φ r) s))) atTop
        (𝓝 (y_lim 0 + ∫ s in (0 : ℝ)..t,
          (F₀ (y_lim s) + ∑ k : Fin m, u_lim s k • F k (y_lim s)))) := by
      simpa only [Function.comp_apply, one_smul] using
        (hy_unif_φ.tendsto_at (left_mem_Icc.mpr hS.le)).add
          ((hlam_tend.comp hφ_mono.tendsto_atTop).smul hint_tend)
    exact tendsto_nhds_unique (hy_unif_φ.tendsto_at ht)
      (hrhs.congr fun r ↦ (hyT_eq (φ r) t ht).symm)
  have hy_lim_ac : AbsolutelyContinuousOnInterval y_lim 0 S := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L_unif) fun t ht s hs ↦ ?_
      ).absolutelyContinuousOnInterval
    rw [uIcc_of_le hS.le] at ht hs
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hL_unif_nn]
    exact le_of_tendsto ((hy_unif_φ.tendsto_at ht).sub (hy_unif_φ.tendsto_at hs)).norm
      (Eventually.of_forall fun r ↦ hyT_lip (φ r) s hs t ht)
  exact ⟨φ, y_lim, u_lim, hφ_mono, hu_lim_meas, hu_lim_mem, hy_lim_ac, hy_unif_φ, hy_lim_eq⟩

/-- **Fixed-horizon control-affine trajectory compactness (Vinter, Theorem 2.5.3).**
Let `0 < S`, let `U ⊆ Fin m → ℝ` be compact and convex, let `F₀, F k : E → E` be continuous on a
finite-dimensional real normed space `E`, and let `(y j, u j)` be a sequence of uniformly bounded
control-affine Carathéodory integral solutions on `[0, S]` with `u j` measurable and taking values
in `U` a.e. on `[0, S]`. Then there exist a strictly increasing subsequence `φ`, an absolutely
continuous limit trajectory `y_lim` on `[0, S]`, and a measurable limit control `u_lim` taking
values in `U` a.e. on `[0, S]` such that `y (φ r) → y_lim` uniformly on `[0, S]` and
`(y_lim, u_lim)` solves the control-affine integral equation on `[0, S]`. -/
theorem exists_subseq_tendstoUniformlyOn_controlAffine {m : ℕ}
    {S : ℝ} (hS : 0 < S)
    {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {F₀ : E → E} {F : Fin m → E → E}
    (hF₀ : Continuous F₀) (hF : ∀ k : Fin m, Continuous (F k))
    {u : ℕ → ℝ → (Fin m → ℝ)} {y : ℕ → ℝ → E}
    (hu_meas : ∀ j, AEStronglyMeasurable (u j) (volume.restrict (Icc 0 S)))
    (hu_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 S), u j t ∈ U)
    (hy_bdd : ∃ R, ∀ j, ∀ t ∈ Icc 0 S, ‖y j t‖ ≤ R)
    (hy_eq : ∀ j, ∀ t ∈ Icc 0 S,
      y j t = y j 0 + ∫ s in (0 : ℝ)..t, (F₀ (y j s) + ∑ k : Fin m, u j s k • F k (y j s))) :
    ∃ (φ : ℕ → ℕ) (y_lim : ℝ → E) (u_lim : ℝ → (Fin m → ℝ)),
      StrictMono φ ∧
      AEStronglyMeasurable u_lim (volume.restrict (Icc 0 S)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 S), u_lim t ∈ U) ∧
      AbsolutelyContinuousOnInterval y_lim 0 S ∧
      TendstoUniformlyOn (fun r ↦ y (φ r)) y_lim atTop (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, y_lim t = y_lim 0 +
        ∫ s in (0 : ℝ)..t, (F₀ (y_lim s) + ∑ k : Fin m, u_lim s k • F k (y_lim s)) := by
  obtain ⟨φ, y_lim, u_lim, hφ, hu_m, hu_U, hy_ac, hy_unif, hy_sol⟩ :=
    exists_subseq_tendstoUniformlyOn_controlAffine_varyingHorizon hS
      (S_seq := fun _ ↦ S) (fun _ ↦ hS) tendsto_const_nhds
      hU_comp hU_conv hF₀ hF hu_meas hu_mem hy_bdd hy_eq
  simp only [div_self hS.ne', mul_one] at hy_unif
  exact ⟨φ, y_lim, u_lim, hφ, hu_m, hu_U, hy_ac, hy_unif, hy_sol⟩

end ControlAffineCompactness

/-! ### Concrete non-vacuity witness -/

section Witness

/-- **Non-vacuity witness for control-affine trajectory compactness on `ℝ`.**
For the compact convex control set `U = {v : Fin 1 → ℝ | v 0 ∈ [0, 1]}` and the oscillating
controls `u j t 0 = (1 + sin (2π(j + 1)t)) / 2` driving `y' = u` from `y j 0 = 0` on `[0, 1]`,
all hypotheses of `exists_subseq_tendstoUniformlyOn_controlAffine` hold and the uniformly
convergent subsequence extracted by compactness has explicit limit trajectory `y_lim t = t / 2`
on `[0, 1]`. -/
theorem exists_subseq_oscillatingControl_tendstoUniformlyOn :
    let U : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1
    let y : ℕ → ℝ → ℝ := fun j t ↦
      t / 2 + (1 - Real.cos (2 * Real.pi * ((j : ℝ) + 1) * t)) /
        (4 * Real.pi * ((j : ℝ) + 1))
    ∃ (φ : ℕ → ℕ) (y_lim : ℝ → ℝ) (u_lim : ℝ → (Fin 1 → ℝ)),
      StrictMono φ ∧
      AEStronglyMeasurable u_lim (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), u_lim t ∈ U) ∧
      AbsolutelyContinuousOnInterval y_lim 0 1 ∧
      TendstoUniformlyOn (fun r ↦ y (φ r)) y_lim atTop (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, y_lim t = t / 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, y_lim t = y_lim 0 +
        ∫ s in (0 : ℝ)..t, ((0 : ℝ) + ∑ k : Fin 1, u_lim s k • (1 : ℝ))) := by
  intro U y
  let u : ℕ → ℝ → (Fin 1 → ℝ) :=
    fun j t _ ↦ (1 + Real.sin (2 * Real.pi * ((j : ℝ) + 1) * t)) / 2
  have hu_cont : ∀ j, Continuous (u j) := fun j ↦
    continuous_pi fun _ ↦ ((continuous_const.add
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div_const 2)
  have hu_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), u j t ∈ U := fun j ↦
    Eventually.of_forall fun t _ _ ↦
      ⟨by dsimp [u]; linarith [Real.neg_one_le_sin (2 * Real.pi * ((j : ℝ) + 1) * t)],
       by dsimp [u]; linarith [Real.sin_le_one (2 * Real.pi * ((j : ℝ) + 1) * t)]⟩
  have hcos_le : ∀ x : ℝ, |1 - Real.cos x| ≤ 2 := fun x ↦
    abs_le.mpr ⟨by linarith [Real.cos_le_one x], by linarith [Real.neg_one_le_cos x]⟩
  have hy_bdd : ∃ R, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ‖y j t‖ ≤ R := by
    refine ⟨1 + 1 / (2 * Real.pi), fun j t ht ↦ ?_⟩
    have hω : 0 < 4 * Real.pi * ((j : ℝ) + 1) := by positivity
    have hden : 4 * Real.pi ≤ 4 * Real.pi * ((j : ℝ) + 1) := by
      nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) j]
    have hfrac : |(1 - Real.cos (2 * Real.pi * ((j : ℝ) + 1) * t)) /
        (4 * Real.pi * ((j : ℝ) + 1))| ≤ 1 / (2 * Real.pi) := by
      rw [abs_div, abs_of_pos hω]
      calc |1 - Real.cos _| / (4 * Real.pi * ((j : ℝ) + 1))
        _ ≤ 2 / (4 * Real.pi * ((j : ℝ) + 1)) := div_le_div_of_nonneg_right (hcos_le _) hω.le
        _ ≤ 2 / (4 * Real.pi) := div_le_div_of_nonneg_left zero_le_two (by positivity) hden
        _ = 1 / (2 * Real.pi) := by ring
    rw [Real.norm_eq_abs]
    have ht_abs : |t / 2| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg ht.1 zero_le_two)]; linarith [ht.2]
    exact (abs_add_le _ _).trans (by linarith)
  have hy_eq : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, y j t = y j 0 +
      ∫ s in (0 : ℝ)..t, ((0 : ℝ) + ∑ k : Fin 1, u j s k • (1 : ℝ)) := fun j t _ ↦ by
    set ω : ℝ := 2 * Real.pi * ((j : ℝ) + 1)
    have hω : ω ≠ 0 := by positivity
    have hd : ∀ s, HasDerivAt (y j) (u j s 0) s := fun s ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ ω * r) ω s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul ω
      have h2 : HasDerivAt (fun r ↦ (1 - Real.cos (ω * r)) / (2 * ω)) (Real.sin (ω * s) / 2) s :=
        (((hlin.cos.const_sub 1).congr_deriv (by ring : -(-Real.sin (ω * s) * ω) =
          Real.sin (ω * s) * ω)).div_const (2 * ω)).congr_deriv (by field_simp [hω])
      have hy_fun : y j = fun r ↦ r / 2 + (1 - Real.cos (ω * r)) / (2 * ω) := by
        ext r; dsimp only [y, ω]; ring
      rw [hy_fun]
      exact (((hasDerivAt_id' s).div_const 2).add h2).congr_deriv (by dsimp only [u, ω]; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (((continuous_apply (0 : Fin 1)).comp (hu_cont j)).intervalIntegrable 0 t)
    rw [show (fun s ↦ (0 : ℝ) + ∑ k : Fin 1, u j s k • (1 : ℝ)) = fun s ↦ u j s 0 by ext s; simp,
      hftc]; ring
  obtain ⟨φ, y_lim, u_lim, hφ, hu_m, hu_U, hy_ac, hy_unif, hy_sol⟩ :=
    exists_subseq_tendstoUniformlyOn_controlAffine zero_lt_one
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) (convex_pi fun _ _ ↦ convex_Icc 0 1)
      continuous_const (fun _ ↦ continuous_const)
      (fun j ↦ (hu_cont j).aestronglyMeasurable) hu_mem hy_bdd hy_eq
  refine ⟨φ, y_lim, u_lim, hφ, hu_m, hu_U, hy_ac, hy_unif, fun t ht ↦ ?_, hy_sol⟩
  have hrem : Tendsto (fun j : ℕ ↦ (1 - Real.cos (2 * Real.pi * ((j : ℝ) + 1) * t)) /
      (4 * Real.pi * ((j : ℝ) + 1))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j ↦ by
      have hω : 0 < 4 * Real.pi * ((j : ℝ) + 1) := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hω]
      exact div_le_div_of_nonneg_right (hcos_le _) hω.le)
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by positivity : 0 < 4 * Real.pi)))
  exact tendsto_nhds_unique (hy_unif.tendsto_at ht)
    ((by simpa only [add_zero] using tendsto_const_nhds.add hrem :
      Tendsto (fun j ↦ y j t) atTop (𝓝 (t / 2))).comp hφ.tendsto_atTop)

end Witness

end Dynamics
