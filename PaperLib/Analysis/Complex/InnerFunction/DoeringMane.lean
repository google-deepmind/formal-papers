/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.Ergodic

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Herglotz.Basic
import TauCeti.Analysis.Complex.Herglotz.WeakConvergence

/-!
# Unconditional Doering–Mañé Recurrence-Implies-Ergodicity for Inner Functions

Pure-proof under standard Lean axioms that conservativity implies quasi-ergodicity for
`Complex.innerRadialMap g` of any
non-elliptic-automorphism inner function `g` on `Metric.ball (0 : ℂ) 1` with respect to
`Complex.unitCircleMeasure`, together with conditional Cowen-type dichotomy corollaries:

1. **Unconditional Doering–Mañé recurrence-implies-ergodicity**: Herglotz transform, Jensen
   zero-set boundary non-vanishing, and wandering-annulus argument showing that
   `Conservative (innerRadialMap g) unitCircleMeasure` implies
   `QuasiErgodic (innerRadialMap g) unitCircleMeasure` whenever `¬ IsEllipticAut g`.
2. **Frequent visits and a.e. dense boundary orbits**: unconditional consequences from
   conservativity alone for non-elliptic-automorphism inner functions.
3. **Conditional Cowen-type dichotomy corollaries**: Doering–Mañé–Bonfert ergodicity
   characterization and iterate invariance of quasi-ergodicity given `∃ t, HasCowenType g t`.
-/

public section

open Filter Function MeasureTheory MeromorphicAt MeromorphicOn Metric Set TopologicalSpace
  Topology
open scoped ComplexConjugate ENNReal Real UpperHalfPlane

namespace Complex

/-! ### Section 2: Unconditional Doering–Mañé Recurrence-Implies-Ergodicity -/

section RecurrenceImpliesErgodicity

private lemma innerRadialMap_singleton_null (a : ℂ) : unitCircleMeasure {a} = 0 := by
  rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_unitCircleParam (measurableSet_singleton a),
    Measure.restrict_apply (measurable_unitCircleParam (measurableSet_singleton a))]
  refine mul_eq_zero_of_right _ (Set.Subsingleton.measure_zero (fun x hx y hy ↦ ?_) _)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hx.1.trans hy.1.symm)
  have hre : x = y + 2 * (k : ℝ) * π := by
    have hmul : (x : ℂ) = (y : ℂ) + 2 * (k : ℂ) * π :=
      mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hk)
    simpa using congrArg Complex.re hmul
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [hx.2.1, hy.2.2, Real.pi_pos]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [hx.2.2, hy.2.1, Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  simp [hre, hk0]

private lemma innerRadialMap_zero_measure_eq_zero {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 ≠ 0)
    (hf_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) :
    unitCircleMeasure {ξ : ℂ | innerRadialMap f ξ = 0} = 0 := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  let E : Set ℂ := {ξ : ℂ | innerRadialMap f ξ = 0}
  have hEm : MeasurableSet E :=
    (Complex.measurable_innerRadialMap hf_an.differentiableOn.continuousOn)
      (measurableSet_singleton 0)
  by_contra hE0
  have hE_pos : 0 < (unitCircleMeasure E).toReal := ENNReal.toReal_pos hE0 (measure_ne_top _ _)
  set K : ℝ := max 1 (2 * (1 - Real.log ‖f 0‖) / (unitCircleMeasure E).toReal)
  have hK_bd : -K * ((unitCircleMeasure E).toReal / 2) ≤ Real.log ‖f 0‖ - 1 := by
    have h2 : 1 - Real.log ‖f 0‖ ≤ K * ((unitCircleMeasure E).toReal / 2) := by
      have := (div_le_iff₀ hE_pos).mp (le_max_right 1
        (2 * (1 - Real.log ‖f 0‖) / (unitCircleMeasure E).toReal))
      linarith
    linarith
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    dsimp only [r]; have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ by
    dsimp only [r]; have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hr_tend : Tendsto r atTop (𝓝[<] (1 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two, one_div]
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0,
    Eventually.of_forall hr_lt⟩
  let A : ℕ → Set ℂ := fun N ↦
    E ∩ unitCircleSet ∩ ⋂ n ∈ Ici N, (unitCircleSet ∩ {ξ | ‖f ((r n : ℂ) * ξ)‖ ≤ Real.exp (-K)})
  have hAm : ∀ N : ℕ, MeasurableSet (A N) := fun N ↦ by
    refine (hEm.inter measurableSet_unitCircleSet).inter (MeasurableSet.biInter (to_countable _)
      fun n _ ↦ ?_)
    have hcont : ContinuousOn (fun ξ : ℂ ↦ ‖f ((r n : ℂ) * ξ)‖) unitCircleSet := by
      refine (hf_an.continuousOn.comp
        ((continuous_const (y := (r n : ℂ))).mul continuous_id).continuousOn fun ξ hξ ↦ ?_).norm
      change (r n : ℂ) * ξ ∈ ball 0 1
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos n).le,
        mem_unitCircleSet_iff.mp hξ, mul_one]; exact hr_lt n
    exact (hcont.preimage_isClosed_of_isClosed isClosed_sphere isClosed_Iic).measurableSet
  have hA_mono : Monotone A := fun _ _ hmn ↦
    inter_subset_inter_right _ (biInter_subset_biInter_left (Ici_subset_Ici.mpr hmn))
  have hae_rad := ae_exists_radial_limit_of_isBoundedHolomorphicOn
    ⟨hf_an.differentiableOn, 1, zero_le_one, hf_bd⟩
  have hdiff_null : unitCircleMeasure (E \ ⋃ N, A N) = 0 := by
    refine measure_mono_null (fun ξ ⟨hξE, hξU⟩ ↦ ?_) (ae_iff.mp (hae_rad.and ae_mem_unitCircleSet))
    rintro ⟨hrad, hξc⟩
    have hlim : Tendsto (fun n : ℕ ↦ f ((r n : ℂ) * ξ)) atTop (𝓝 0) :=
      ((show innerRadialMap f ξ = 0 from hξE) ▸ hrad).comp hr_tend
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp hlim (Real.exp (-K)) (Real.exp_pos _))
    refine hξU (mem_iUnion.mpr ⟨N, ⟨hξE, hξc⟩, mem_biInter fun n hn ↦ ⟨hξc, ?_⟩⟩)
    simpa [dist_zero_right] using (hN n hn).le
  have hE_le : unitCircleMeasure E ≤ unitCircleMeasure (⋃ N, A N) := by
    have h1 := measure_le_inter_add_sdiff unitCircleMeasure E (⋃ N, A N)
    rw [hdiff_null, add_zero] at h1
    exact h1.trans (measure_mono inter_subset_right)
  have htend_A : Tendsto (fun N : ℕ ↦ (unitCircleMeasure (A N)).toReal) atTop
      (𝓝 (unitCircleMeasure (⋃ N, A N)).toReal) :=
    ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto).comp
      (tendsto_measure_iUnion_atTop hA_mono)
  have hhalf_lt : (unitCircleMeasure E).toReal / 2 < (unitCircleMeasure (⋃ N, A N)).toReal :=
    lt_of_lt_of_le (half_lt_self hE_pos) (ENNReal.toReal_mono (measure_ne_top _ _) hE_le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_A.eventually (lt_mem_nhds hhalf_lt))
  set R : ℝ := r N
  have hR0 : 0 < R := hr_pos N
  have hR1 : R < 1 := hr_lt N
  have hf_an_R : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) R) :=
    hf_an.mono (closedBall_subset_ball hR1)
  let Z : Set ℂ := unitCircleSet ∩ {ξ : ℂ | f ((R : ℂ) * ξ) = 0}
  have hZ_fin : Z.Finite := by
    have hdiv_fin := (divisor f (closedBall (0 : ℂ) R)).finiteSupport (isCompact_closedBall 0 R)
    have hmap_sub : (fun ξ : ℂ ↦ (R : ℂ) * ξ) '' Z ⊆
        (divisor f (closedBall (0 : ℂ) R)).support := by
      rintro _ ⟨ξ, ⟨hξU, hξf⟩, rfl⟩
      have hz_cl : (R : ℂ) * ξ ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hR0.le,
          mem_unitCircleSet_iff.mp hξU, mul_one]
      have hz_b : (R : ℂ) * ξ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hR1 hz_cl
      have h0_top : analyticOrderAt f 0 ≠ ⊤ := by
        rw [(hf_an 0 (mem_ball_self one_pos)).analyticOrderAt_eq_zero.mpr hf0]; simp
      have hntop := hf_an.analyticOrderAt_ne_top_of_isPreconnected
        (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) hz_b h0_top
      have hpos : 0 < analyticOrderAt f ((R : ℂ) * ξ) :=
        pos_iff_ne_zero.mpr ((hf_an _ hz_b).analyticOrderAt_eq_zero.not.mpr (not_not.mpr hξf))
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop
      have hk0 : 0 < k := by rw [← hk] at hpos; exact_mod_cast hpos
      rw [Function.mem_support, hf_an_R.divisor_apply hz_cl, ← hk]
      simpa using hk0.ne'
    exact (hdiv_fin.subset hmap_sub).of_finite_image
      ((mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hR0.ne')).injOn)
  have hZm : MeasurableSet Z := by
    have hcont : ContinuousOn (fun ξ : ℂ ↦ f ((R : ℂ) * ξ)) unitCircleSet :=
      hf_an.continuousOn.comp
        ((continuous_const (y := (R : ℂ))).mul continuous_id).continuousOn fun ξ hξ ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hR0.le,
          mem_unitCircleSet_iff.mp hξ, mul_one]; exact hR1
    exact (hcont.preimage_isClosed_of_isClosed isClosed_sphere isClosed_singleton).measurableSet
  let B : Set ℂ := A N \ Z
  have hBm : MeasurableSet B := (hAm N).diff hZm
  have hZ0 : unitCircleMeasure Z = 0 := by
    rw [← Set.biUnion_of_singleton Z]
    exact (measure_biUnion_null_iff hZ_fin.countable).mpr fun z _ ↦ innerRadialMap_singleton_null z
  have hB_meas : unitCircleMeasure B = unitCircleMeasure (A N) :=
    measure_sdiff_null hZ0
  have hf_an_abs : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |R|) := by
    rwa [abs_of_pos hR0]
  have hjensen := hf_an_abs.circleAverage_log_norm hf0
  rw [abs_of_pos hR0] at hjensen
  have havg_ge : Real.log ‖f 0‖ ≤ Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R := by
    rw [hjensen]
    refine le_add_of_nonneg_of_le (finsum_nonneg fun u ↦ ?_) le_rfl
    by_cases hu : u ∈ (divisor f (closedBall (0 : ℂ) R)).support
    · have hu_cl := (divisor f (closedBall (0 : ℂ) R)).supportWithinDomain hu
      have hu0 : u ≠ 0 := by
        rintro rfl
        have : divisor f (closedBall (0 : ℂ) R) 0 = 0 := by
          rw [hf_an_R.divisor_apply (mem_closedBall_self hR0.le),
            (hf_an 0 (mem_ball_self one_pos)).analyticOrderAt_eq_zero.mpr hf0]; rfl
        exact hu this
      exact mul_nonneg (by exact_mod_cast hf_an_R.divisor_nonneg u) (Real.log_nonneg (by
        rw [zero_sub, norm_neg, le_mul_inv_iff₀ (norm_pos_iff.mpr hu0), one_mul]
        exact mem_closedBall_zero_iff.mp hu_cl))
    · simp [Function.notMem_support.mp hu]
  have hci := (hf_an_abs.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hint : Integrable (fun ξ : ℂ ↦ Real.log ‖f ((R : ℂ) * ξ)‖) unitCircleMeasure := by
    rw [integrable_unitCircleMeasure_iff]
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp ?_
    simpa [CircleIntegrable, circleMap, unitCircleParam_def, mul_assoc, mul_left_comm] using
      hci.congr fun θ _ ↦ by
        congr 2; simp [circleMap, mul_comm]
  have hint_eq : Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R =
      ∫ ξ : ℂ, Real.log ‖f ((R : ℂ) * ξ)‖ ∂unitCircleMeasure := by
    rw [Real.circleAverage_eq_circleAverage_zero_one, ← integral_unitCircleMeasure_eq_circleAverage]
    congr 1; funext z; simp only [add_zero]
  rw [hint_eq, ← integral_add_compl hBm hint] at havg_ge
  have hcompl_le : ∫ ξ in Bᶜ, Real.log ‖f ((R : ℂ) * ξ)‖ ∂unitCircleMeasure ≤ 0 := by
    refine setIntegral_nonpos_ae hBm.compl (ae_mem_unitCircleSet.mono fun ξ hξU _ ↦ ?_)
    have hnorm_le : ‖f ((R : ℂ) * ξ)‖ ≤ 1 := hf_bd _ (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hR0.le,
        mem_unitCircleSet_iff.mp hξU, mul_one]; exact hR1)
    by_cases h0 : f ((R : ℂ) * ξ) = 0
    · simp [h0]
    · exact Real.log_nonpos (norm_pos_iff.mpr h0).le hnorm_le
  have hB_le : ∫ ξ in B, Real.log ‖f ((R : ℂ) * ξ)‖ ∂unitCircleMeasure ≤
      -K * (unitCircleMeasure B).toReal := by
    have h1 : ∫ ξ in B, Real.log ‖f ((R : ℂ) * ξ)‖ ∂unitCircleMeasure ≤
        ∫ _ in B, (-K : ℝ) ∂unitCircleMeasure := by
      refine setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top _ _)) hBm
        fun ξ ⟨⟨⟨_, hξU⟩, hξ_bd⟩, hξZ⟩ ↦ ?_
      exact (Real.log_le_log (norm_pos_iff.mpr fun h0 ↦ hξZ ⟨hξU, h0⟩)
        (mem_iInter₂.mp hξ_bd N (mem_Ici.mpr le_rfl)).2).trans_eq (Real.log_exp (-K))
    exact h1.trans_eq (by simp [smul_eq_mul, Measure.real, mul_comm])
  have hK_nn : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  have hfinal : -K * (unitCircleMeasure B).toReal ≤ Real.log ‖f 0‖ - 1 := by
    rw [hB_meas]
    exact (mul_le_mul_of_nonpos_left (hN N le_rfl).le (neg_nonpos.mpr hK_nn)).trans hK_bd
  linarith

private lemma false_of_conservative_of_herglotz_invariant {g F : ℂ → ℂ} (hg : IsInnerFunction g)
    (hnot_fix : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ z)
    (hdiv : ¬ Summable (fun n : ℕ ↦ 1 - ‖g^[n] 0‖))
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1))
    (hF_re : ∀ w ∈ ball (0 : ℂ) 1, 0 < (F w).re)
    (hF_nc : ∃ z₁ ∈ ball (0 : ℂ) 1, F z₁ ≠ F 0)
    (hFg : ∀ z ∈ ball (0 : ℂ) 1, F (g z) = F z) : False := by
  obtain ⟨z₁, hz₁, hFz₁⟩ := hF_nc
  have hden : ∀ w ∈ ball (0 : ℂ) 1, F w + conj (F 0) ≠ 0 := fun w hw h0 ↦ by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
    linarith [hF_re w hw, hF_re 0 (mem_ball_self one_pos)]
  let Φ : ℂ → ℂ := fun w ↦ (F w - F 0) / (F w + conj (F 0))
  have hΦ_lt : ∀ w ∈ ball (0 : ℂ) 1, ‖Φ w‖ < 1 := fun w hw ↦ by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hden w hw)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im]
    nlinarith [hF_re w hw, hF_re 0 (mem_ball_self one_pos)]
  have hΦ_an : AnalyticOnNhd ℂ Φ (ball (0 : ℂ) 1) :=
    ((hF.differentiableOn.sub (differentiableOn_const _)).div
      (hF.differentiableOn.add (differentiableOn_const _)) hden).analyticOnNhd isOpen_ball
  let σ : ℂ → ℂ := fun w ↦ (w - (-z₁)) / (1 - conj (-z₁) * w)
  let τ : ℂ → ℂ := fun z ↦ (z - z₁) / (1 - conj z₁ * z)
  have hσ_maps : MapsTo σ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one
      (by simpa [norm_neg] using mem_ball_zero_iff.mp hz₁)
  have hτ_maps : MapsTo τ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hz₁)
  have hσ_an : AnalyticOnNhd ℂ σ (ball (0 : ℂ) 1) :=
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one
      (by simpa [norm_neg] using mem_ball_zero_iff.mp hz₁)).analyticOnNhd isOpen_ball
  have hτ_diff : DifferentiableOn ℂ τ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hz₁)
  have hστ : ∀ z ∈ ball (0 : ℂ) 1, σ (τ z) = z :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hz₁)
  let Ψ : ℂ → ℂ := Φ ∘ σ
  have hΨ_an : AnalyticOnNhd ℂ Ψ (ball (0 : ℂ) 1) := hΦ_an.comp hσ_an hσ_maps
  have hΨ0 : Ψ 0 ≠ 0 := fun h0 ↦ by
    have h1 : Φ z₁ = 0 := by simpa [Ψ, show σ 0 = z₁ by simp [σ]] using h0
    exact hFz₁ (sub_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right (hden z₁ hz₁)))
  let b : ℕ → ℂ := fun n ↦ τ (g^[n] 0)
  have hb_ball : ∀ n : ℕ, b n ∈ ball (0 : ℂ) 1 := fun n ↦
    hτ_maps (hg.mapsTo.iterate n (mem_ball_self one_pos))
  have hgn_ball : ∀ n : ℕ, g^[n] 0 ∈ ball (0 : ℂ) 1 := fun n ↦
    hg.mapsTo.iterate n (mem_ball_self one_pos)
  have hFg_n : ∀ n : ℕ, F (g^[n] 0) = F 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hFg _ (hgn_ball n), ih]
  have hb_zero : ∀ n : ℕ, Ψ (b n) = 0 := fun n ↦ by
    simp [Ψ, b, hστ _ (hgn_ball n), Φ, hFg_n n]
  have hb_ne0 : ∀ n : ℕ, b n ≠ 0 := fun n h0 ↦ hΨ0 (h0 ▸ hb_zero n)
  have hb_inj : Function.Injective b := by
    have hnot_ell : ¬ IsEllipticAut g := fun hell ↦ by
      obtain ⟨_, _, z₀, hz₀, hgz₀⟩ := isEllipticAut_iff.mp hell
      exact hnot_fix z₀ hz₀ hgz₀
    rcases exists_fixedPt_or_denjoy_wolff_sphere hg.differentiableOn hg.mapsTo hnot_ell with
      ⟨z₀, hz₀, hgz₀, _, _⟩ | ⟨_, p, ⟨hp, hconv, _, _, _, _, _⟩, _⟩
    · exact absurd hgz₀ (hnot_fix z₀ hz₀)
    · have hgn_inj_le : ∀ m n : ℕ, m ≤ n → g^[m] 0 = g^[n] 0 → m = n := fun m n hle hmn ↦ by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rfl
        · exfalso
          set k : ℕ := n - m
          have hk : 0 < k := Nat.sub_pos_of_lt hlt
          have hfix_k : g^[k] (g^[m] 0) = g^[m] 0 := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hmn]
          have hkm_top : Tendsto (fun j : ℕ ↦ k * j) atTop atTop :=
            tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by nlinarith⟩
          have hconst : ∀ j : ℕ, g^[k * j] (g^[m] 0) = g^[m] 0 := fun j ↦ by
            rw [Function.iterate_mul]; exact (Function.IsFixedPt.iterate hfix_k j).eq
          have hpeq : g^[m] 0 = p := tendsto_nhds_unique
            (tendsto_const_nhds.congr fun j ↦ (hconst j).symm)
            ((hconv.tendsto_at (hgn_ball m)).comp hkm_top)
          have hnorm := mem_ball_zero_iff.mp (hgn_ball m)
          rw [hpeq, mem_sphere_zero_iff_norm.mp hp] at hnorm; exact lt_irrefl 1 hnorm
      have hgn_inj : Function.Injective (fun n : ℕ ↦ g^[n] 0) := fun m n hmn ↦ by
        rcases le_total m n with hle | hle
        · exact hgn_inj_le m n hle hmn
        · exact (hgn_inj_le n m hle hmn.symm).symm
      intro m n hmn
      exact hgn_inj (show g^[m] 0 = g^[n] 0 by
        rw [← hστ _ (hgn_ball m), ← hστ _ (hgn_ball n)]
        exact congrArg σ hmn)
  have hsum_b : Summable (fun n : ℕ ↦ 1 - ‖b n‖) := by
    refine summable_of_sum_range_le (c := -Real.log ‖Ψ 0‖)
      (fun n ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hb_ball n)).le) fun N ↦ ?_
    by_cases hN : N = 0
    · subst hN
      simp only [Finset.range_zero, Finset.sum_empty]
      exact neg_nonneg.mpr (Real.log_nonpos (norm_pos_iff.mpr hΨ0).le
        (hΦ_lt _ (hσ_maps (mem_ball_self one_pos))).le)
    · let rmax : ℝ := (Finset.range N).sup' (Finset.nonempty_range_iff.mpr hN) fun n ↦ ‖b n‖
      have hrmax_lt : rmax < 1 := by
        dsimp only [rmax]; rw [Finset.sup'_lt_iff]
        intro n _; exact mem_ball_zero_iff.mp (hb_ball n)
      have hrmax_nn : 0 ≤ rmax := le_trans (norm_nonneg _)
        (Finset.le_sup' (fun n ↦ ‖b n‖) (Finset.mem_range.mpr (Nat.pos_of_ne_zero hN)))
      have hR_bound : ∀ R : ℝ, rmax < R → R < 1 →
          ∑ n ∈ Finset.range N, (1 - ‖b n‖ / R) ≤ -Real.log ‖Ψ 0‖ := fun R hR_gt hR1 ↦ by
        have hR0 : 0 < R := hrmax_nn.trans_lt hR_gt
        have hΨ_an_R : AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) R) :=
          hΨ_an.mono (closedBall_subset_ball hR1)
        have hΨ_an_abs : AnalyticOnNhd ℂ Ψ (closedBall (0 : ℂ) |R|) := by
          rwa [abs_of_pos hR0]
        have hjensen := hΨ_an_abs.circleAverage_log_norm hΨ0
        rw [abs_of_pos hR0] at hjensen
        have havg_le : Real.circleAverage (fun x ↦ Real.log ‖Ψ x‖) 0 R ≤ 0 := by
          refine Real.circleAverage_mono_on_of_le_circle
            ((hΨ_an_abs.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm)
            fun z hz ↦ ?_
          rw [abs_of_pos hR0] at hz
          by_cases hz0 : Ψ z = 0
          · simp [hz0]
          · exact Real.log_nonpos (norm_pos_iff.mpr hz0).le
              (hΦ_lt _ (hσ_maps (closedBall_subset_ball hR1 (sphere_subset_closedBall hz)))).le
        have hterm_nn : ∀ u : ℂ, 0 ≤ (divisor Ψ (closedBall (0 : ℂ) R) u : ℝ) *
            Real.log (R * ‖0 - u‖⁻¹) := fun u ↦ by
          by_cases hu : u ∈ (divisor Ψ (closedBall (0 : ℂ) R)).support
          · have hu_cl := (divisor Ψ (closedBall (0 : ℂ) R)).supportWithinDomain hu
            have hu0 : u ≠ 0 := by
              rintro rfl
              have : divisor Ψ (closedBall (0 : ℂ) R) 0 = 0 := by
                rw [hΨ_an_R.divisor_apply (mem_closedBall_self hR0.le),
                  (hΨ_an 0 (mem_ball_self one_pos)).analyticOrderAt_eq_zero.mpr hΨ0]; rfl
              exact hu this
            exact mul_nonneg (by exact_mod_cast hΨ_an_R.divisor_nonneg u)
              (Real.log_nonneg (by
                rw [zero_sub, norm_neg, le_mul_inv_iff₀ (norm_pos_iff.mpr hu0), one_mul]
                exact mem_closedBall_zero_iff.mp hu_cl))
          · simp [Function.notMem_support.mp hu]
        have hfin_supp : ((fun u ↦ (divisor Ψ (closedBall (0 : ℂ) R) u : ℝ) *
            Real.log (R * ‖0 - u‖⁻¹)).support).Finite :=
          ((divisor Ψ (closedBall (0 : ℂ) R)).finiteSupport (isCompact_closedBall 0 R)).subset
            fun u hu h0 ↦ hu (by simp [h0])
        have hdiv_ge : ∀ n ∈ Finset.range N, (1 : ℝ) ≤
            (divisor Ψ (closedBall (0 : ℂ) R) (b n) : ℝ) := fun n hn ↦ by
          have hbn_cl : b n ∈ closedBall (0 : ℂ) R :=
            mem_closedBall_zero_iff.mpr ((Finset.le_sup' (fun k ↦ ‖b k‖) hn).trans hR_gt.le)
          have h0_top : analyticOrderAt Ψ 0 ≠ ⊤ := by
            rw [(hΨ_an 0 (mem_ball_self one_pos)).analyticOrderAt_eq_zero.mpr hΨ0]; simp
          have hntop := hΨ_an.analyticOrderAt_ne_top_of_isPreconnected
            (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) (hb_ball n) h0_top
          have hpos : 0 < analyticOrderAt Ψ (b n) := pos_iff_ne_zero.mpr
            ((hΨ_an _ (hb_ball n)).analyticOrderAt_eq_zero.not.mpr (not_not.mpr (hb_zero n)))
          obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hntop
          have hk0 : 0 < k := by rw [← hk] at hpos; exact_mod_cast hpos
          rw [hΨ_an_R.divisor_apply hbn_cl, ← hk]
          simpa using Nat.succ_le_of_lt hk0
        have hmem_supp : ∀ n ∈ Finset.range N, b n ∈ hfin_supp.toFinset := fun n hn ↦ by
          have hbn_lt : ‖b n‖ < R := (Finset.le_sup' (fun k ↦ ‖b k‖) hn).trans_lt hR_gt
          have hlog0 : Real.log (R * ‖0 - b n‖⁻¹) ≠ 0 := (Real.log_pos (by
            rw [zero_sub, norm_neg, lt_mul_inv_iff₀ (norm_pos_iff.mpr (hb_ne0 n)), one_mul]
            exact hbn_lt)).ne'
          exact hfin_supp.mem_toFinset.mpr (mul_ne_zero (by linarith [hdiv_ge n hn]) hlog0)
        have hfin_lb : ∑ n ∈ Finset.range N, (1 - ‖b n‖ / R) ≤
            ∑ᶠ u, (divisor Ψ (closedBall (0 : ℂ) R) u : ℝ) * Real.log (R * ‖0 - u‖⁻¹) := by
          calc ∑ n ∈ Finset.range N, (1 - ‖b n‖ / R)
              ≤ ∑ n ∈ Finset.range N, Real.log (R * ‖0 - b n‖⁻¹) := by
                refine Finset.sum_le_sum fun n _ ↦ ?_
                have hlog := Real.log_le_sub_one_of_pos
                  (div_pos (norm_pos_iff.mpr (hb_ne0 n)) hR0)
                rw [zero_sub, norm_neg, show R * ‖b n‖⁻¹ = (‖b n‖ / R)⁻¹ by
                  rw [inv_div, div_eq_mul_inv], Real.log_inv]; linarith
            _ ≤ ∑ n ∈ Finset.range N, (divisor Ψ (closedBall (0 : ℂ) R) (b n) : ℝ) *
                  Real.log (R * ‖0 - b n‖⁻¹) := by
                refine Finset.sum_le_sum fun n hn ↦ ?_
                have hlog_nn : 0 ≤ Real.log (R * ‖0 - b n‖⁻¹) := Real.log_nonneg (by
                  rw [zero_sub, norm_neg, le_mul_inv_iff₀ (norm_pos_iff.mpr (hb_ne0 n)), one_mul]
                  exact (Finset.le_sup' (fun k ↦ ‖b k‖) hn).trans hR_gt.le)
                exact le_mul_of_one_le_left hlog_nn (hdiv_ge n hn)
            _ = ∑ u ∈ (Finset.range N).image b,
                  (divisor Ψ (closedBall (0 : ℂ) R) u : ℝ) * Real.log (R * ‖0 - u‖⁻¹) := by
                rw [Finset.sum_image (fun x _ y _ hxy ↦ hb_inj hxy)]
            _ ≤ ∑ᶠ u, (divisor Ψ (closedBall (0 : ℂ) R) u : ℝ) * Real.log (R * ‖0 - u‖⁻¹) := by
                rw [finsum_eq_sum _ hfin_supp]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem_supp)
                  (fun u _ _ ↦ hterm_nn u)
        linarith
      have htend_sum : Tendsto (fun R : ℝ ↦ ∑ n ∈ Finset.range N, (1 - ‖b n‖ / R))
          (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range N, (1 - ‖b n‖))) := by
        have hct : ContinuousAt (fun R : ℝ ↦ ∑ n ∈ Finset.range N, (1 - ‖b n‖ / R)) 1 := by
          fun_prop (disch := norm_num)
        simpa only [div_one] using hct.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend_sum ?_
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT hrmax_lt] with R (hR1 : R < 1) hR
      exact hR_bound R hR.1 hR1
  have hexp_zero : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 →
      Real.exp (2 * TauCeti.hyperbolicDist w 0) = (1 + ‖w‖) / (1 - ‖w‖) := fun {w} hw ↦ by
    have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [TauCeti.hyperbolicDist_zero_right, Real.artanh_eq_half_log ⟨by linarith [norm_nonneg w],
      hlt.le⟩, show 2 * ((1 / 2 : ℝ) * Real.log ((1 + ‖w‖) / (1 - ‖w‖))) =
      Real.log ((1 + ‖w‖) / (1 - ‖w‖)) by ring, Real.exp_log (div_pos
      (by linarith [norm_nonneg w]) (sub_pos.mpr hlt))]
  have hsum_g0 : Summable (fun n : ℕ ↦ 1 - ‖g^[n] 0‖) := by
    have h0z1 : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
    have h1z1 : 0 < 1 - ‖z₁‖ := sub_pos.mpr h0z1
    set C₁ : ℝ := 2 * (1 + ‖z₁‖) / (1 - ‖z₁‖)
    refine Summable.of_nonneg_of_le
      (fun n ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hg.mapsTo.iterate n
        (mem_ball_self one_pos))).le)
      (fun n ↦ ?_) (hsum_b.mul_left C₁)
    have hgn := hg.mapsTo.iterate n (mem_ball_self one_pos)
    have hmap_le : TauCeti.hyperbolicDist (b n) 0 ≤ TauCeti.hyperbolicDist (g^[n] 0) z₁ := by
      simpa [b, show τ z₁ = 0 by simp [τ]] using
        TauCeti.hyperbolicDist_map_le hτ_diff hτ_maps hgn hz₁
    have htri : TauCeti.hyperbolicDist (b n) 0 ≤
        TauCeti.hyperbolicDist (g^[n] 0) 0 + TauCeti.hyperbolicDist 0 z₁ :=
      hmap_le.trans (TauCeti.hyperbolicDist_triangle hgn hz₁ (mem_ball_self one_pos))
    have h1bn : 0 < 1 - ‖b n‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hb_ball n))
    have h1gn : 0 < 1 - ‖g^[n] 0‖ := sub_pos.mpr (mem_ball_zero_iff.mp hgn)
    have hhi : 1 / (1 - ‖b n‖) ≤ 2 / (1 - ‖g^[n] 0‖) * ((1 + ‖z₁‖) / (1 - ‖z₁‖)) := by
      calc 1 / (1 - ‖b n‖)
          ≤ Real.exp (2 * TauCeti.hyperbolicDist (b n) 0) := by
            rw [hexp_zero (hb_ball n)]
            exact div_le_div_of_nonneg_right (by linarith [norm_nonneg (b n)]) h1bn.le
        _ ≤ Real.exp (2 * TauCeti.hyperbolicDist (g^[n] 0) 0) *
              Real.exp (2 * TauCeti.hyperbolicDist 0 z₁) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        _ ≤ 2 / (1 - ‖g^[n] 0‖) * ((1 + ‖z₁‖) / (1 - ‖z₁‖)) := by
            rw [TauCeti.hyperbolicDist_comm 0 z₁, hexp_zero hgn, hexp_zero hz₁]
            gcongr; linarith [mem_ball_zero_iff.mp hgn]
    have hpos1 : 0 < 1 + ‖z₁‖ := by linarith [norm_nonneg z₁]
    have hmul := mul_le_mul_of_nonneg_left hhi (mul_pos h1bn h1gn).le
    dsimp only [C₁]
    field_simp [h1gn.ne', h1bn.ne', hpos1.ne', h1z1.ne'] at hmul ⊢
    linarith
  exact hdiv hsum_g0

private lemma false_of_conservative_of_herglotz_shift {g F : ℂ → ℂ} (hg : IsInnerFunction g)
    (hC : Conservative (innerRadialMap g) unitCircleMeasure)
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1))
    (hF_re : ∀ w ∈ ball (0 : ℂ) 1, 0 < (F w).re ∧ (F w).re < 1)
    {c : ℝ} (hc0 : c ≠ 0)
    (hFg : ∀ z ∈ ball (0 : ℂ) 1, F (g z) = F z + (c : ℂ) * I) : False := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  let H : ℂ → ℂ := fun z ↦ Complex.exp ((π : ℂ) * I * F z)
  have hH_im : ∀ z ∈ ball (0 : ℂ) 1, 0 < (H z).im := fun z hz ↦ by
    dsimp only [H]; rw [Complex.exp_im, show ((π : ℂ) * I * F z).im = π * (F z).re by
      simp [mul_assoc]]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (hF_re z hz).1) (by nlinarith [Real.pi_pos, (hF_re z hz).2]))
  let r₀ : ℝ := Real.exp (-π * c)
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_ne1 : r₀ ≠ 1 := fun h ↦ by
    have hlog : -π * c = 0 := by simpa [r₀] using congrArg Real.log h
    exact (mul_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero) hc0) hlog
  have hH_shift : ∀ z ∈ ball (0 : ℂ) 1, H (g z) = (r₀ : ℂ) * H z := fun z hz ↦ by
    dsimp only [H, r₀]; rw [hFg z hz, mul_add, Complex.exp_add, mul_comm]; congr 1
    rw [show (π : ℂ) * I * ((c : ℂ) * I) = ((-π * c : ℝ) : ℂ) by
      push_cast; linear_combination (π * c : ℂ) * Complex.I_sq, Complex.ofReal_exp]
  have hH_den : ∀ z ∈ ball (0 : ℂ) 1, H z + I ≠ 0 := fun z hz h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith [hH_im z hz]
  let B : ℂ → ℂ := fun z ↦ (H z - I) / (H z + I)
  have hB_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖B z‖ < 1 := fun z hz ↦ by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hH_den z hz)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, sub_zero, add_zero]
    nlinarith [hH_im z hz]
  have hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) :=
    ((differentiableOn_const ((π : ℂ) * I)).mul hF.differentiableOn).cexp.analyticOnNhd
      isOpen_ball
  have hB_an : AnalyticOnNhd ℂ B (ball (0 : ℂ) 1) :=
    ((hH_an.differentiableOn.sub (differentiableOn_const _)).div
      (hH_an.differentiableOn.add (differentiableOn_const _)) hH_den).analyticOnNhd isOpen_ball
  have hB_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) B :=
    ⟨hB_an.differentiableOn, 1, zero_le_one, fun z hz ↦ (hB_lt z hz).le⟩
  let M : ℂ → ℂ := fun ζ ↦ ((r₀ : ℂ) * (1 + ζ) - (1 - ζ)) / ((r₀ : ℂ) * (1 + ζ) + (1 - ζ))
  have hM_den : ∀ ζ ∈ closedBall (0 : ℂ) 1, (r₀ : ℂ) * (1 + ζ) + (1 - ζ) ≠ 0 := fun ζ hζ h0 ↦ by
    have hsplit : (r₀ : ℂ) * (1 + ζ) + (1 - ζ) = ((r₀ + 1 : ℝ) : ℂ) + ((r₀ - 1 : ℝ) : ℂ) * ζ := by
      push_cast; ring
    have hnorm : ‖((r₀ + 1 : ℝ) : ℂ)‖ ≤ ‖((r₀ + 1 : ℝ) : ℂ) + ((r₀ - 1 : ℝ) : ℂ) * ζ‖ +
        ‖((r₀ - 1 : ℝ) : ℂ) * ζ‖ := by
      simpa using norm_sub_le (((r₀ + 1 : ℝ) : ℂ) + ((r₀ - 1 : ℝ) : ℂ) * ζ)
        (((r₀ - 1 : ℝ) : ℂ) * ζ)
    rw [← hsplit, h0, norm_zero, zero_add, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ r₀ + 1), Real.norm_eq_abs] at hnorm
    have hmul : |r₀ - 1| * ‖ζ‖ ≤ |r₀ - 1| :=
      mul_le_of_le_one_right (abs_nonneg _) (mem_closedBall_zero_iff.mp hζ)
    have hlt : |r₀ - 1| < r₀ + 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hM_cont : ∀ ζ ∈ closedBall (0 : ℂ) 1, ContinuousAt M ζ := fun ζ hζ ↦
    ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).sub
      (continuousAt_const.sub continuousAt_id)).div
      ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).add
        (continuousAt_const.sub continuousAt_id)) (hM_den ζ hζ)
  have hMB_eq : ∀ z ∈ ball (0 : ℂ) 1, B (g z) = M (B z) := fun z hz ↦ by
    dsimp only [M, B]; rw [hH_shift z hz]
    have hd1 := hH_den z hz
    have hd2 : (r₀ : ℂ) * H z + I ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp at this; nlinarith [hH_im z hz]
    have hadd : 1 + (H z - I) / (H z + I) = 2 * H z / (H z + I) := by
      field_simp [hd1]; ring
    have hsub : 1 - (H z - I) / (H z + I) = 2 * I / (H z + I) := by
      field_simp [hd1]; ring
    rw [hadd, hsub]
    field_simp [hd1, hd2]
  have hB_ne_pm : ∀ᵐ ξ ∂unitCircleMeasure,
      innerRadialMap B ξ ≠ 1 ∧ innerRadialMap B ξ ≠ -1 := by
    let f₁ : ℂ → ℂ := fun z ↦ (1 - B z) / 2
    let f₂ : ℂ → ℂ := fun z ↦ (1 + B z) / 2
    have hf₁_an : AnalyticOnNhd ℂ f₁ (ball (0 : ℂ) 1) :=
      ((differentiableOn_const 1).sub hB_an.differentiableOn |>.div_const 2).analyticOnNhd
        isOpen_ball
    have hf₂_an : AnalyticOnNhd ℂ f₂ (ball (0 : ℂ) 1) :=
      ((differentiableOn_const 1).add hB_an.differentiableOn |>.div_const 2).analyticOnNhd
        isOpen_ball
    have hf₁_0 : f₁ 0 ≠ 0 := fun h0 ↦ by
      have h1 : B 0 = 1 :=
        (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (by norm_num))).symm
      have h2 := hB_lt 0 (mem_ball_self one_pos); rw [h1, norm_one] at h2; exact lt_irrefl 1 h2
    have hf₂_0 : f₂ 0 ≠ 0 := fun h0 ↦ by
      have h1 : B 0 = -1 := eq_neg_of_add_eq_zero_right
        ((div_eq_zero_iff.mp h0).resolve_right (by norm_num))
      have h2 := hB_lt 0 (mem_ball_self one_pos)
      rw [h1, norm_neg, norm_one] at h2; exact lt_irrefl 1 h2
    have hz1 := innerRadialMap_zero_measure_eq_zero hf₁_an hf₁_0 fun z hz ↦ by
      rw [show f₁ z = (1 - B z) / 2 from rfl, norm_div, Complex.norm_ofNat]
      linarith [norm_sub_le (1 : ℂ) (B z), (norm_one : ‖(1 : ℂ)‖ = 1), (hB_lt z hz).le]
    have hz2 := innerRadialMap_zero_measure_eq_zero hf₂_an hf₂_0 fun z hz ↦ by
      rw [show f₂ z = (1 + B z) / 2 from rfl, norm_div, Complex.norm_ofNat]
      linarith [norm_add_le (1 : ℂ) (B z), (norm_one : ‖(1 : ℂ)‖ = 1), (hB_lt z hz).le]
    have hae1 : ∀ᵐ ξ ∂unitCircleMeasure, innerRadialMap f₁ ξ ≠ 0 := by
      rw [ae_iff]; simpa [not_not] using hz1
    have hae2 : ∀ᵐ ξ ∂unitCircleMeasure, innerRadialMap f₂ ξ ≠ 0 := by
      rw [ae_iff]; simpa [not_not] using hz2
    filter_upwards [ae_mem_unitCircleSet, ae_exists_radial_limit_of_isBoundedHolomorphicOn hB_bh,
      hae1, hae2] with ξ hξU hrad h1 h2
    have hrad1 := innerRadialMap_eq_of_tendsto (g := f₁) hξU
      (((tendsto_const_nhds (x := (1 : ℂ))).sub hrad).div_const 2)
    have hrad2 := innerRadialMap_eq_of_tendsto (g := f₂) hξU
      (((tendsto_const_nhds (x := (1 : ℂ))).add hrad).div_const 2)
    exact ⟨fun heq ↦ h1 (by simp [hrad1, heq]), fun heq ↦ h2 (by simp [hrad2, heq])⟩
  have hB_rad_le : ∀ ξ : ℂ, ‖innerRadialMap B ξ‖ ≤ 1 :=
    norm_innerRadialMap_le zero_le_one fun z hz ↦ (hB_lt z hz).le
  have hae_comp_M : ∀ᵐ ξ ∂unitCircleMeasure,
      innerRadialMap B (innerRadialMap g ξ) = M (innerRadialMap B ξ) := by
    have hrad_M : ∀ᵐ ξ ∂unitCircleMeasure,
        innerRadialMap (M ∘ B) ξ = M (innerRadialMap B ξ) := by
      filter_upwards [ae_mem_unitCircleSet,
        ae_exists_radial_limit_of_isBoundedHolomorphicOn hB_bh] with ξ hξU hrad
      exact innerRadialMap_eq_of_tendsto hξU
        ((hM_cont _ (mem_closedBall_zero_iff.mpr (hB_rad_le ξ))).tendsto.comp hrad)
    filter_upwards [hg.ae_innerRadialMap_comp hB_bh, hrad_M] with ξ h1 h2
    dsimp only [Function.comp_apply] at h1
    rw [← h1, show B ∘ g = fun z ↦ B (g z) from rfl,
      innerRadialMap_congr_ball fun z hz ↦ hMB_eq z hz,
      show (fun z ↦ M (B z)) = M ∘ B from rfl, h2]
  let ρ : ℂ → ℝ := fun ξ ↦ ‖(1 + innerRadialMap B ξ) / (1 - innerRadialMap B ξ)‖
  have hρ_meas : Measurable ρ :=
    ((measurable_const.add
      (Complex.measurable_innerRadialMap hB_an.differentiableOn.continuousOn)).div
      (measurable_const.sub
        (Complex.measurable_innerRadialMap hB_an.differentiableOn.continuousOn))).norm
  have hqmp := hg.isNonsingular_innerRadialMap.quasiMeasurePreserving
  have hae_ρ : ∀ᵐ ξ ∂unitCircleMeasure, 0 < ρ ξ ∧ ρ (innerRadialMap g ξ) = r₀ * ρ ξ := by
    filter_upwards [hB_ne_pm, hqmp.ae hB_ne_pm, hae_comp_M] with ξ ⟨h1, h2⟩ _ hcomp
    have h1sub : 1 - innerRadialMap B ξ ≠ 0 := sub_ne_zero.mpr h1.symm
    have h1add : 1 + innerRadialMap B ξ ≠ 0 := fun h0 ↦ h2 (by linear_combination h0)
    refine ⟨norm_pos_iff.mpr (div_ne_zero h1add h1sub), ?_⟩
    dsimp only [ρ]; rw [hcomp]
    have hdM := hM_den (innerRadialMap B ξ) (mem_closedBall_zero_iff.mpr (hB_rad_le ξ))
    have hdenM : (r₀ : ℂ) * (1 + innerRadialMap B ξ) + (1 - innerRadialMap B ξ) -
        ((r₀ : ℂ) * (1 + innerRadialMap B ξ) - (1 - innerRadialMap B ξ)) ≠ 0 := by
      rw [show (r₀ : ℂ) * (1 + innerRadialMap B ξ) + (1 - innerRadialMap B ξ) -
          ((r₀ : ℂ) * (1 + innerRadialMap B ξ) - (1 - innerRadialMap B ξ)) =
          2 * (1 - innerRadialMap B ξ) by ring]
      exact mul_ne_zero two_ne_zero h1sub
    have hM_quo : (1 + M (innerRadialMap B ξ)) / (1 - M (innerRadialMap B ξ)) =
        (r₀ : ℂ) * ((1 + innerRadialMap B ξ) / (1 - innerRadialMap B ξ)) := by
      dsimp only [M]; field_simp [hdM, hdenM, h1sub]; ring
    rw [hM_quo, norm_mul, Complex.norm_of_nonneg hr₀_pos.le]
  let P : Set ℂ := {ξ : ℂ | 0 < ρ ξ ∧ ρ (innerRadialMap g ξ) = r₀ * ρ ξ}
  have hPm : MeasurableSet P := (measurableSet_lt measurable_const hρ_meas).inter
    (measurableSet_eq_fun (hρ_meas.comp hg.measurable_innerRadialMap)
      (measurable_const.mul hρ_meas))
  let G : Set ℂ := ⋂ n : ℕ, ((innerRadialMap g)^[n]) ⁻¹' P
  have hGm : MeasurableSet G := MeasurableSet.iInter fun n ↦
    (hg.measurable_innerRadialMap.iterate n) hPm
  have hG_ae : ∀ᵐ ξ ∂unitCircleMeasure, ξ ∈ G := by
    simp only [G, mem_iInter, mem_preimage]; exact ae_all_iff.mpr fun n ↦ (hqmp.iterate n).ae hae_ρ
  have hG_meas1 : unitCircleMeasure G = 1 := by
    have h0 : unitCircleMeasure Gᶜ = 0 := ae_iff.mp hG_ae
    rw [← add_zero (unitCircleMeasure G), ← h0, measure_add_measure_compl hGm, measure_univ]
  set L : ℝ := |Real.log r₀|
  have hL_pos : 0 < L := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hr₀_pos hr₀_ne1)
  let S : ℤ → Set ℂ := fun k ↦
    G ∩ {ξ : ℂ | Real.log (ρ ξ) ∈ Ico ((k : ℝ) * L) (((k : ℝ) + 1) * L)}
  have hSm : ∀ k : ℤ, MeasurableSet (S k) := fun _ ↦
    hGm.inter (measurableSet_Ico.preimage (Real.measurable_log.comp hρ_meas))
  have hG_sub : G ⊆ ⋃ k : ℤ, S k := fun ξ hξG ↦ mem_iUnion.mpr ⟨⌊Real.log (ρ ξ) / L⌋, hξG,
    (le_div_iff₀ hL_pos).mp (Int.floor_le _),
    (div_lt_iff₀ hL_pos).mp (Int.lt_floor_add_one _)⟩
  have hex_k : ∃ k : ℤ, unitCircleMeasure (S k) ≠ 0 := by
    by_contra hall; push Not at hall
    have hG0 : unitCircleMeasure G = 0 := measure_mono_null hG_sub (measure_iUnion_null hall)
    exact absurd hG_meas1 (by rw [hG0]; exact zero_ne_one)
  obtain ⟨k₀, hk₀⟩ := hex_k
  obtain ⟨ξ, hξS, m, hm0, hxm⟩ := hC.exists_mem_iterate_mem' (hSm k₀) hk₀
  have hρ_iter : ∀ j : ℕ, ρ ((innerRadialMap g)^[j] ξ) = r₀ ^ j * ρ ξ := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', (mem_iInter.mp hξS.1 j).2, ih, pow_succ']; ring
  have hρ0 : 0 < ρ ξ := by simpa using (mem_iInter.mp hξS.1 0).1
  have hlog_eq : Real.log (ρ ((innerRadialMap g)^[m] ξ)) =
      (m : ℝ) * Real.log r₀ + Real.log (ρ ξ) := by
    rw [hρ_iter m, Real.log_mul (pow_pos hr₀_pos m).ne' hρ0.ne', Real.log_pow]
  have hdiff_lt : |(m : ℝ) * Real.log r₀| < L := by
    have h1 : Real.log (ρ ξ) ∈ Ico ((k₀ : ℝ) * L) (((k₀ : ℝ) + 1) * L) := hξS.2
    have h2 : Real.log (ρ ((innerRadialMap g)^[m] ξ)) ∈
        Ico ((k₀ : ℝ) * L) (((k₀ : ℝ) + 1) * L) := hxm.2
    rw [hlog_eq] at h2
    exact abs_lt.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
  have hdiff_ge : L ≤ |(m : ℝ) * Real.log r₀| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact le_mul_of_one_le_left hL_pos.le (by exact_mod_cast Nat.pos_of_ne_zero hm0)
  linarith

/-- **Unconditional Doering–Mañé Recurrence Implies Ergodicity (under standard Lean axioms)**
(Doering–Mañé 1991; Aaronson 1997): for every inner function `g` on `Metric.ball (0 : ℂ) 1` that
is not an elliptic automorphism, if `innerRadialMap g` is conservative with respect to
`Complex.unitCircleMeasure`, then `innerRadialMap g` is quasi-ergodic. -/
theorem IsInnerFunction.quasiErgodic_innerRadialMap_of_conservative {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hnot : ¬ IsEllipticAut g)
    (hC : Conservative (innerRadialMap g) unitCircleMeasure) :
    QuasiErgodic (innerRadialMap g) unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  by_cases hfix : ∃ z₀ ∈ ball (0 : ℂ) 1, g z₀ = z₀
  · obtain ⟨z₀, hz₀, hgz₀⟩ := hfix
    exact hg.quasiErgodic_innerRadialMap_of_elliptic
      (hasCowenType_elliptic_iff.mpr ⟨hg.differentiableOn, hg.mapsTo, z₀, hz₀, hgz₀⟩) hnot
  · push Not at hfix
    have hdiv := hg.not_summable_one_sub_norm_iterate_of_conservative hC (mem_ball_self one_pos)
    refine QuasiErgodic.of_preimage_eq_of_measurable hg.measurable_innerRadialMap
      hg.isNonsingular_innerRadialMap.quasiMeasurePreserving fun A hAm hinv ↦ ?_
    by_contra hnot_eu
    rw [eventuallyEmptyOrUniv_iff'] at hnot_eu
    have hA_pos : 0 < unitCircleMeasure A :=
      pos_iff_ne_zero.mpr fun h0 ↦ hnot_eu (Or.inl (ae_eq_empty.mpr h0))
    have hAc_pos : 0 < unitCircleMeasure Aᶜ :=
      pos_iff_ne_zero.mpr fun h0 ↦ hnot_eu (Or.inr (ae_eq_univ.mpr h0))
    let φ : ℂ → ℝ := A.indicator fun _ ↦ (1 : ℝ)
    have hφ_meas : Measurable φ := measurable_const.indicator hAm
    have hφ_bd : ∀ ζ : ℂ, ‖φ ζ‖ ≤ 1 := fun ζ ↦ by
      by_cases hζ : ζ ∈ A <;> simp [φ, hζ]
    have hφ_int : Integrable φ unitCircleMeasure :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Eventually.of_forall hφ_bd)
    have hφ_ci : CircleIntegrable φ 0 1 := by
      have hi := integrable_unitCircleMeasure_iff.mp hφ_int
      simpa only [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le
        Real.two_pi_pos.le, ← unitCircleParam_eq_circleMap] using hi
    have hφc_ci : CircleIntegrable (fun ζ ↦ (φ ζ : ℂ)) 0 1 := by
      have hi : IntervalIntegrable (fun θ ↦ φ (circleMap 0 1 θ)) volume 0 (2 * π) := hφ_ci
      exact intervalIntegrable_iff.mpr (Complex.ofRealCLM.integrable_comp
        (intervalIntegrable_iff.mp hi))
    let F : ℂ → ℂ := fun w ↦
      Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (φ ζ : ℂ)) 0 1
    have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) :=
      (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hφc_ci).mono fun w hw hws ↦
        (mem_ball_zero_iff.mp hw).ne (by simpa [mem_sphere_zero_iff_norm] using hws)
    have hF_re_eq : ∀ w ∈ ball (0 : ℂ) 1,
        (F w).re = (diskHarmonicMeasure w A).toReal := fun w hw ↦ by
      have hws : w ∉ sphere (0 : ℂ) |1| := by
        simpa [mem_sphere_zero_iff_norm] using (mem_ball_zero_iff.mp hw).ne
      have hre1 : (F w).re = Real.circleAverage (poissonKernel 0 w • φ) 0 1 := by
        dsimp only [F]
        rw [re_circleAverage_herglotzRieszKernel_smul hφ_ci hws]
        congr 1; funext ζ; simp [poissonKernel_eq_re_herglotzRieszKernel]
      have hre2 : Real.circleAverage (poissonKernel 0 w • φ) 0 1 =
          ∫ ζ, poissonKernel 0 w ζ * φ ζ ∂unitCircleMeasure := by
        rw [← integral_unitCircleMeasure_eq_circleAverage]; rfl
      have hre3 : ∫ ζ, poissonKernel 0 w ζ * φ ζ ∂unitCircleMeasure =
          (diskHarmonicMeasure w A).toReal := by
        have : IsProbabilityMeasure (diskHarmonicMeasure w) :=
          isProbabilityMeasure_diskHarmonicMeasure hw
        simpa [φ, smul_eq_mul, integral_indicator hAm, Measure.real] using
          (integral_diskHarmonicMeasure_eq hw φ).symm
      rw [hre1, hre2, hre3]
    have hF_re_bounds : ∀ w ∈ ball (0 : ℂ) 1, 0 < (F w).re ∧ (F w).re < 1 := fun w hw ↦ by
      rw [hF_re_eq w hw]
      have : IsProbabilityMeasure (diskHarmonicMeasure w) :=
        isProbabilityMeasure_diskHarmonicMeasure hw
      have hpos : 0 < diskHarmonicMeasure w A :=
        pos_iff_ne_zero.mpr fun h0 ↦ hA_pos.ne' ((diskHarmonicMeasure_eq_zero_iff hw hAm).mp h0)
      have hlt1 : diskHarmonicMeasure w A < 1 := by
        have hcompl : 0 < diskHarmonicMeasure w Aᶜ := pos_iff_ne_zero.mpr fun h0 ↦
          hAc_pos.ne' ((diskHarmonicMeasure_eq_zero_iff hw hAm.compl).mp h0)
        have hsum : diskHarmonicMeasure w A + diskHarmonicMeasure w Aᶜ = 1 := by
          rw [measure_add_measure_compl hAm, measure_univ]
        by_contra hle; push Not at hle
        have h1 : diskHarmonicMeasure w A = 1 := le_antisymm prob_le_one hle
        have hsum' := congrArg ENNReal.toReal hsum
        rw [h1, ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top _ _),
          ENNReal.toReal_one] at hsum'
        have hc0 : (diskHarmonicMeasure w Aᶜ).toReal = 0 := by linarith
        exact hcompl.ne'
          ((ENNReal.toReal_eq_zero_iff _).mp hc0 |>.resolve_right (measure_ne_top _ _))
      refine ⟨ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _), ?_⟩
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono (by simp) hlt1
    have hF_re_inv : ∀ z ∈ ball (0 : ℂ) 1, (F (g z)).re = (F z).re := fun z hz ↦ by
      rw [hF_re_eq _ (hg.mapsTo hz), hF_re_eq _ hz,
        ← hg.map_innerRadialMap_diskHarmonicMeasure hz,
        Measure.map_apply hg.measurable_innerRadialMap hAm, hinv]
    have hdiff_an : AnalyticOnNhd ℂ (fun z ↦ F (g z) - F z) (ball (0 : ℂ) 1) :=
      (hF_an.comp (hg.differentiableOn.analyticOnNhd isOpen_ball) hg.mapsTo).sub hF_an
    obtain ⟨c, hc⟩ := hdiff_an.eq_re_add_const_mul_I_of_re_eq_const (c₀ := 0)
      (fun z hz ↦ by simp [hF_re_inv z hz]) isOpen_ball
      ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.mpr one_pos))
    have hF_shift : ∀ z ∈ ball (0 : ℂ) 1, F (g z) = F z + (c : ℂ) * I := fun z hz ↦ by
      have h1 := hc z hz; simp only [Complex.ofReal_zero, zero_add] at h1
      exact eq_add_of_sub_eq' h1
    by_cases hc0 : c = 0
    · subst hc0
      have hF_inv : ∀ z ∈ ball (0 : ℂ) 1, F (g z) = F z := fun z hz ↦ by
        simpa using hF_shift z hz
      have hF_nc : ∃ z₁ ∈ ball (0 : ℂ) 1, F z₁ ≠ F 0 := by
        by_contra hconst; push Not at hconst
        have hconst_re : ∀ w ∈ ball (0 : ℂ) 1, (F w).re = (F 0).re := fun w hw ↦
          congrArg Complex.re (hconst w hw)
        set c₀ : ℝ := (F 0).re
        let f : ℂ → ℂ := fun ζ ↦ ((φ ζ - c₀ : ℝ) : ℂ)
        have hzero : ∀ w ∈ ball (0 : ℂ) 1,
            ∫ ζ, poissonKernel 0 w ζ • f ζ ∂unitCircleMeasure = 0 := fun w hw ↦ by
          have hK_cont : ContinuousOn (poissonKernel 0 w) unitCircleSet :=
            TauCeti.continuousOn_poissonKernel fun hmem ↦
              (mem_ball_zero_iff.mp hw).ne (mem_unitCircleSet_iff.mp hmem)
          obtain ⟨K, hK⟩ := isCompact_unitCircleSet.exists_bound_of_continuousOn hK_cont
          have hmK : Measurable (poissonKernel 0 w) := by
            have hfn : poissonKernel 0 w =
                fun z ↦ (‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) / ‖z - 0 - (w - 0)‖ ^ 2 :=
              funext (poissonKernel_def 0 w)
            rw [hfn]; fun_prop
          have hint1 : Integrable (fun ζ ↦ poissonKernel 0 w ζ * φ ζ) unitCircleMeasure :=
            Integrable.of_bound (hmK.mul hφ_meas).aestronglyMeasurable (max K 0 * 1)
              (ae_mem_unitCircleSet.mono fun ζ hζ ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul ((hK ζ hζ).trans (le_max_left K 0)) (hφ_bd ζ)
                  (abs_nonneg _) (le_max_right K 0))
          have hint2 : Integrable (fun ζ ↦ poissonKernel 0 w ζ * c₀) unitCircleMeasure :=
            Integrable.of_bound (hmK.mul measurable_const).aestronglyMeasurable (max K 0 * |c₀|)
              (ae_mem_unitCircleSet.mono fun ζ hζ ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul ((hK ζ hζ).trans (le_max_left K 0)) le_rfl
                  (abs_nonneg _) (le_max_right K 0))
          have h1 : ∫ ζ, poissonKernel 0 w ζ * φ ζ ∂unitCircleMeasure = (F w).re := by
            rw [hF_re_eq w hw]
            have : IsProbabilityMeasure (diskHarmonicMeasure w) :=
              isProbabilityMeasure_diskHarmonicMeasure hw
            simpa [φ, smul_eq_mul, integral_indicator hAm, Measure.real] using
              (integral_diskHarmonicMeasure_eq hw φ).symm
          have hreal : ∫ ζ, poissonKernel 0 w ζ * (φ ζ - c₀) ∂unitCircleMeasure = 0 := by
            rw [show (fun ζ ↦ poissonKernel 0 w ζ * (φ ζ - c₀)) =
                fun ζ ↦ poissonKernel 0 w ζ * φ ζ - poissonKernel 0 w ζ * c₀ from
              funext fun ζ ↦ by ring, integral_sub hint1 hint2, h1, hconst_re w hw,
              integral_mul_const, integral_poissonKernel_unitCircleMeasure hw, one_mul, sub_self]
          have hsmul : (fun ζ ↦ poissonKernel 0 w ζ • f ζ) =
              fun ζ ↦ Complex.ofRealCLM (poissonKernel 0 w ζ * (φ ζ - c₀)) := by
            funext ζ; simp [f, Complex.real_smul, Complex.ofRealCLM_apply]
          rw [hsmul, Complex.ofRealCLM.integral_comp_comm ((hint1.sub hint2).congr
            (Eventually.of_forall fun ζ ↦ by simp [mul_sub])), hreal, map_zero]
        have hf_m : Measurable f := Complex.continuous_ofReal.measurable.comp
          (hφ_meas.sub measurable_const)
        have hf_bd : ∀ ζ, ‖f ζ‖ ≤ 1 + |c₀| := fun ζ ↦ by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (abs_sub _ _).trans (add_le_add_left (hφ_bd ζ) _)
        have hae := ae_eq_zero_of_forall_integral_poissonKernel_eq_zero hf_m hf_bd hzero
        have hae_φ : ∀ᵐ ζ ∂unitCircleMeasure, φ ζ = c₀ := hae.mono fun ζ hζ ↦
          sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (by simpa [f] using hζ))
        obtain ⟨ζ₀, hζ₀⟩ := hae_φ.exists
        by_cases hs₀ : ζ₀ ∈ A
        · have hc1 : c₀ = 1 := by simpa [φ, hs₀] using hζ₀.symm
          have hsub : Aᶜ ⊆ {ζ | ¬ φ ζ = c₀} := fun ζ hζ heq ↦ by
            have : φ ζ = 0 := by simp [φ, show ζ ∉ A from hζ]
            linarith [show φ ζ = c₀ from heq]
          exact hAc_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_φ))
        · have hc0' : c₀ = 0 := by simpa [φ, hs₀] using hζ₀.symm
          have hsub : A ⊆ {ζ | ¬ φ ζ = c₀} := fun ζ hζ heq ↦ by
            have : φ ζ = 1 := by simp [φ, hζ]
            linarith [show φ ζ = c₀ from heq]
          exact hA_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_φ))
      exact false_of_conservative_of_herglotz_invariant hg hfix hdiv hF_an
        (fun w hw ↦ (hF_re_bounds w hw).1) hF_nc hF_inv
    · exact false_of_conservative_of_herglotz_shift hg hC hF_an hF_re_bounds hc0 hF_shift

/-- **Frequent visits from conservativity (unconditional, under standard Lean axioms)**: for every
non-elliptic-automorphism inner function `g` whose radial boundary map is conservative, every
measurable set `s` of positive `unitCircleMeasure` is visited infinitely often by almost every
boundary orbit. -/
theorem IsInnerFunction.ae_frequently_mem_of_conservative {g : ℂ → ℂ} (hg : IsInnerFunction g)
    (hnot : ¬ IsEllipticAut g) (hC : Conservative (innerRadialMap g) unitCircleMeasure)
    {s : Set ℂ} (hs : MeasurableSet s) (hμs : 0 < unitCircleMeasure s) :
    ∀ᵐ ξ ∂unitCircleMeasure, ∃ᶠ n in atTop, innerRadialMap (g^[n]) ξ ∈ s :=
  hg.ae_frequently_mem_of_conservative_of_quasiErgodic hC
    (hg.quasiErgodic_innerRadialMap_of_conservative hnot hC) hs hμs

/-- **Almost every boundary orbit is dense from conservativity (unconditional, in Lean with standard
axioms)**: for
every non-elliptic-automorphism inner function `g` whose radial boundary map is conservative,
almost every forward orbit is dense in `unitCircleSet`. -/
theorem IsInnerFunction.ae_closure_range_eq_unitCircleSet_of_conservative {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hnot : ¬ IsEllipticAut g)
    (hC : Conservative (innerRadialMap g) unitCircleMeasure) :
    ∀ᵐ ξ ∂unitCircleMeasure,
      closure (Set.range fun n : ℕ ↦ (innerRadialMap g)^[n] ξ) = unitCircleSet ∧
        closure (Set.range fun n : ℕ ↦ innerRadialMap (g^[n]) ξ) = unitCircleSet :=
  hg.ae_closure_range_innerRadialMap_iterate_eq_unitCircleSet hC
    (hg.quasiErgodic_innerRadialMap_of_conservative hnot hC)

end RecurrenceImpliesErgodicity

/-! ### Section 3: standard Lean axioms Conditional Cowen-Type Dichotomy Corollaries -/

section CowenDichotomyCorollaries

/-- **Doering–Mañé–Bonfert Ergodicity Characterization (standard Lean axioms, given a Cowen
type)**:
for every inner function `g` that is not an elliptic automorphism and admits a Cowen type,
`innerRadialMap g` is quasi-ergodic with respect to `Complex.unitCircleMeasure` if and only if
`g` is elliptic or doubly parabolic. -/
theorem IsInnerFunction.quasiErgodic_innerRadialMap_iff_of_hasCowenType {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hnot : ¬ IsEllipticAut g)
    (hex : ∃ t : CowenType, HasCowenType g t) :
    QuasiErgodic (innerRadialMap g) unitCircleMeasure ↔
      HasCowenType g .elliptic ∨ HasCowenType g .doublyParabolic := by
  constructor
  · intro hE
    obtain ⟨t, ht⟩ := hex
    cases t with
    | elliptic => exact Or.inl ht
    | doublyParabolic => exact Or.inr ht
    | hyperbolic => exact (hg.not_quasiErgodic_innerRadialMap_of_hyperbolic ht hE).elim
    | simplyParabolic => exact (hg.not_quasiErgodic_innerRadialMap_of_simplyParabolic ht hE).elim
  · rintro (hell | hdp)
    · exact hg.quasiErgodic_innerRadialMap_of_elliptic hell hnot
    · exact hg.quasiErgodic_innerRadialMap_of_doublyParabolic hdp

/-- **Iterate invariance of ergodicity for inner functions (standard Lean axioms, given a Cowen
type)**:
for every non-elliptic-automorphism inner function `g` admitting a Cowen type and every positive
integer `k`, `innerRadialMap (g^[k])` is quasi-ergodic with respect to
`Complex.unitCircleMeasure` if and only if `innerRadialMap g` is quasi-ergodic. -/
theorem IsInnerFunction.quasiErgodic_innerRadialMap_iterate_iff_of_hasCowenType {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hnot : ¬ IsEllipticAut g)
    (hex : ∃ t : CowenType, HasCowenType g t) {k : ℕ} (hk : 0 < k) :
    QuasiErgodic (innerRadialMap (g^[k])) unitCircleMeasure ↔
      QuasiErgodic (innerRadialMap g) unitCircleMeasure := by
  have hnotk : ¬ IsEllipticAut (g^[k]) :=
    not_isEllipticAut_iterate hg.differentiableOn hg.mapsTo hnot hk
  have hexk : ∃ t : CowenType, HasCowenType (g^[k]) t :=
    let ⟨t, ht⟩ := hex; ⟨t, ht.iterate hg.differentiableOn hg.mapsTo hk⟩
  rw [(hg.iterate k).quasiErgodic_innerRadialMap_iff_of_hasCowenType hnotk hexk,
    hg.quasiErgodic_innerRadialMap_iff_of_hasCowenType hnot hex,
    HasCowenType.iff_iterate hg.differentiableOn hg.mapsTo hk hex .elliptic,
    HasCowenType.iff_iterate hg.differentiableOn hg.mapsTo hk hex .doublyParabolic]

end CowenDichotomyCorollaries

end Complex
