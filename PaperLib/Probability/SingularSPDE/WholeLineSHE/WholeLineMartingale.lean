module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
import PaperLib.Probability.SingularSPDE.WholeLineSHE.DuhamelCutoff
import PaperLib.Probability.SingularSPDE.WholeLineSHE.DuhamelMollify
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MartingaleNoise
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildLaw
import PaperLib.Probability.SingularSPDE.WholeLineSHE.PosMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# Whole-Line Bertini–Giacomin Martingale Problem to Mild SHE Equivalence

This module proves weak-to-mild equivalence and path-law uniqueness for the whole-line
Bertini–Giacomin martingale problem (`wholeLineSheMartingale_law_unique`) by sending the lower
cutoff $a_n \downarrow 0$ and terminal mollification $\delta_n \downarrow 0$ in the mollified
Duhamel identity `duhamel_posTime_mollified`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory

/-! ### 1. Shared Analytic and Predictability Transfer Helpers -/

section CommonHelpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma isLinePredictableWalshIntegrand_congr_ae {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {H H' : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hH'_lp : MemLp (Function.uncurry H') 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (hae : Function.uncurry H =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] Function.uncurry H') :
    IsLinePredictableWalshIntegrand μ ℱ T H' := by
  refine isLinePredictableWalshIntegrand_of_tendsto_L2 (fun _ : ℕ ↦ hH) hH'_lp ?_
  have h0 : ∫ p, (H p.1 p.2 - H' p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ) = 0 := by
    refine integral_eq_zero_of_ae (hae.mono fun p hp ↦ ?_)
    have : H p.1 p.2 = H' p.1 p.2 := hp
    change (H p.1 p.2 - H' p.1 p.2) ^ 2 = 0
    rw [this, sub_self, zero_pow two_ne_zero]
  simp_rw [h0]; exact tendsto_const_nhds

private lemma walshIntegral_congr_ae {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H H' : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hH' : IsLinePredictableWalshIntegrand μ ℱ T H')
    (hae : Function.uncurry H =ᵐ[posHalfLineSpaceTimeMeasure.prod μ] Function.uncurry H') :
    J H =ᵐ[μ] J H' := by
  have hisom := (hJ.isometry (H - H') (hH.sub hH')).2.2
  have h0 : ∫ om, (J (H - H') om) ^ 2 ∂μ = 0 := by
    rw [hisom]
    refine integral_eq_zero_of_ae (hae.mono fun p hp ↦ ?_)
    have : H p.1 p.2 = H' p.1 p.2 := hp
    change (H p.1 p.2 - H' p.1 p.2) ^ 2 = 0
    rw [this, sub_self, zero_pow two_ne_zero]
  have hdiff0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (hJ.isometry _ (hH.sub hH')).1.integrable_sq).mp h0
  filter_upwards [hJ.map_sub hH hH', hdiff0] with om hsub hsq
  have : J (H - H') om = 0 := sq_eq_zero_iff.mp hsq
  have hsub' : J (H - H') om = J H om - J H' om := hsub
  linarith

/-- Continuity of the heat kernel $r \mapsto G_\alpha(r, u)$ at $r_0 > 0$. -/
public lemma tendsto_lineHeatKernel_r {α r₀ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (u : ℝ) :
    Tendsto (fun r ↦ lineHeatKernel α r u) (𝓝 r₀) (𝓝 (lineHeatKernel α r₀ u)) := by
  let g : ℝ → ℝ := fun r ↦ (2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(u ^ 2) / (2 * α * r))
  have hev : (fun r ↦ lineHeatKernel α r u) =ᶠ[𝓝 r₀] g :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr₀) fun r hr ↦
      lineHeatKernel_of_pos hα hr u
  have hcg : ContinuousAt g r₀ := by
    refine ContinuousAt.mul ?_ ?_
    · exact (continuousAt_const.mul continuousAt_id).rpow_const
        (Or.inl (by change 2 * Real.pi * α * r₀ ≠ 0; positivity))
    · refine Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (by change 2 * α * r₀ ≠ 0; positivity))
  rw [lineHeatKernel_of_pos hα hr₀ u]
  exact hcg.tendsto.congr' hev.symm

/-- Integrability of $(t - s)^{-1/2}$ and $s^{-1/2}$ on $(0, t)$. -/
public lemma integrableOn_Ioo_rpow_neg_half {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) (Ioo 0 t) volume ∧
    IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (Ioo 0 t) volume := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2))
  have h2 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
    have h := h1.comp_sub_left t
    simpa only [sub_self, sub_zero] using h.symm
  exact ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp h2).mono_set Ioo_subset_Ioc_self,
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp h1).mono_set Ioo_subset_Ioc_self⟩


end CommonHelpers

/-! ### 2. Whole-Line Martingale Problem to Mild SHE and Law Uniqueness -/

section WholeLineMartingaleToMild

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma duhamel_wholeLine_init_L1 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T α C c : ℝ} (hα : 0 < α) (hT : 0 < T) (hC : 0 ≤ C) (hc : 0 ≤ c)
    {z₀ : C(ℝ, ℝ)} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ_meas : Measurable Z)
    (hZ_bd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ C * Real.exp (c * |y|))
    (hZ_init : ∀ᵐ om ∂μ, Z om ⟨0, le_rfl, hT.le⟩ = z₀)
    (t : Icc (0 : ℝ) T) (ht_pos : 0 < t.val) (x δ : ℝ) (hδ : 0 < δ) :
    let aseq : ℕ → ℝ := fun n ↦ t.val / ((n : ℝ) + 2)
    have ha_pos : ∀ n, 0 < aseq n := fun n ↦ by dsimp only [aseq]; positivity
    have ha_lt : ∀ n, aseq n < t.val := fun n ↦ by
      dsimp only [aseq]; rw [div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
    Tendsto (fun n ↦ ∫ om,
      |(∫ y, Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ y *
          lineHeatKernel α (t.val + δ - aseq n) (x - y)) -
        lineHeatPropagator α (t.val + δ) z₀ x| ∂μ) atTop (𝓝 0) := by
  intro aseq ha_pos ha_lt
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have ha_tend : Tendsto aseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hprod_0 : Integrable (Function.uncurry fun (y : ℝ) (om : Ω) ↦
      Z om ⟨0, h0⟩ y * lineHeatKernel α (t.val + δ) (x - y)) ((volume : Measure ℝ).prod μ) :=
    integrable_pairing_heatKernel (F := fun om ↦ Z om ⟨0, h0⟩) hα (by positivity) hC hc x
      ((continuous_eval_const (⟨0, h0⟩ : Icc (0 : ℝ) T)).measurable.comp hZ_meas) (hZ_bd ⟨0, h0⟩)
  have hprod_n : ∀ n, Integrable (Function.uncurry fun (y : ℝ) (om : Ω) ↦
      Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ y *
        lineHeatKernel α (t.val + δ - aseq n) (x - y)) ((volume : Measure ℝ).prod μ) := fun n ↦
    integrable_pairing_heatKernel
      (F := fun om ↦ Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩)
      hα (by linarith [ha_lt n]) hC hc x
      ((continuous_eval_const (⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ :
        Icc (0 : ℝ) T)).measurable.comp hZ_meas)
      (hZ_bd ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩)
  have hae_P : ∀ᵐ om ∂μ, lineHeatPropagator α (t.val + δ) z₀ x =
      ∫ y, Z om ⟨0, h0⟩ y * lineHeatKernel α (t.val + δ) (x - y) :=
    hZ_init.mono fun om hp ↦ by
      rw [lineHeatPropagator_def]; congr 1 with y
      have : Z om ⟨0, h0⟩ y = z₀ y := congrArg (fun f : C(ℝ, ℝ) ↦ f y) hp
      rw [this, mul_comm]
  have hub : ∀ n, ∫ om, |(∫ y, Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ y *
        lineHeatKernel α (t.val + δ - aseq n) (x - y)) -
      lineHeatPropagator α (t.val + δ) z₀ x| ∂μ ≤
      ∫ y : ℝ, ∫ om, |Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ y *
          lineHeatKernel α (t.val + δ - aseq n) (x - y) -
        Z om ⟨0, h0⟩ y * lineHeatKernel α (t.val + δ) (x - y)| ∂μ := fun n ↦ by
    have hsub_prod := (hprod_n n).sub hprod_0
    have hae_le : ∀ᵐ om ∂μ,
        |(∫ y, Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ y *
            lineHeatKernel α (t.val + δ - aseq n) (x - y)) -
          lineHeatPropagator α (t.val + δ) z₀ x| ≤
        ∫ y : ℝ, |Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ y *
            lineHeatKernel α (t.val + δ - aseq n) (x - y) -
          Z om ⟨0, h0⟩ y * lineHeatKernel α (t.val + δ) (x - y)| := by
      filter_upwards [hae_P, (hprod_n n).prod_left_ae, hprod_0.prod_left_ae] with om hp h1 h2
      rw [hp]
      have h1' : Integrable (fun y ↦
          Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ y *
          lineHeatKernel α (t.val + δ - aseq n) (x - y)) := h1
      have h2' : Integrable (fun y ↦
          Z om ⟨0, h0⟩ y * lineHeatKernel α (t.val + δ) (x - y)) := h2
      rw [← integral_sub h1' h2']; exact abs_integral_le_integral_abs
    calc ∫ om, |(∫ y, Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ y *
            lineHeatKernel α (t.val + δ - aseq n) (x - y)) -
          lineHeatPropagator α (t.val + δ) z₀ x| ∂μ
        ≤ ∫ om, (∫ y : ℝ, |Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ y *
            lineHeatKernel α (t.val + δ - aseq n) (x - y) -
          Z om ⟨0, h0⟩ y * lineHeatKernel α (t.val + δ) (x - y)|) ∂μ :=
          integral_mono_ae (((hprod_n n).integral_prod_right.sub (integrable_const _)).abs)
            (hsub_prod.abs.integral_prod_right) hae_le
      _ = ∫ y : ℝ, ∫ om, |Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ y *
            lineHeatKernel α (t.val + δ - aseq n) (x - y) -
          Z om ⟨0, h0⟩ y * lineHeatKernel α (t.val + δ) (x - y)| ∂μ :=
          (integral_integral_swap hsub_prod.abs).symm
  have hdom_init : Integrable (fun y : ℝ ↦
      2 * √((t.val + δ) / δ) * √C *
        (lineHeatKernel α (t.val + δ) (x - y) * Real.exp ((c / 2) * |y|))) :=
    (integrable_lineHeatKernel_mul_exp_abs hα (by positivity) (c / 2) x).const_mul _
  have hsqrt_ge1 : (1 : ℝ) ≤ √((t.val + δ) / δ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hδ).mpr (by linarith))
  let sn : ℕ → Icc (0 : ℝ) T := fun n ↦ ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩
  let s0 : Icc (0 : ℝ) T := ⟨0, h0⟩
  have htend_y : Tendsto (fun n ↦ ∫ y : ℝ, ∫ om,
      |Z om (sn n) y * lineHeatKernel α (t.val + δ - aseq n) (x - y) -
        Z om s0 y * lineHeatKernel α (t.val + δ) (x - y)| ∂μ) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ ∫ y : ℝ, ∫ om,
        |Z om (sn n) y * lineHeatKernel α (t.val + δ - aseq n) (x - y) -
          Z om s0 y * lineHeatKernel α (t.val + δ) (x - y)| ∂μ) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence _
        (fun n ↦ ((hprod_n n).sub hprod_0).abs.integral_prod_left.1) hdom_init
        (fun n ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        have hK_le := lineHeatKernel_le_of_Icc (r := t.val + δ - aseq n) (r₁ := t.val + δ)
          hα hδ (by linarith [ha_lt n]) (by linarith [ha_pos n]) (x - y)
        have hcs : ∀ (s : Icc (0 : ℝ) T), ∫ om, |Z om s y| ∂μ ≤ √C * Real.exp ((c / 2) * |y|) :=
          fun s ↦ by
            have hle := (integral_abs_le_sqrt_integral_sq (hZ_bd s y).1).trans
              (Real.sqrt_le_sqrt (hZ_bd s y).2)
            rw [Real.sqrt_mul hC, show √(Real.exp (c * |y|)) = Real.exp ((c / 2) * |y|) by
              rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring] at hle
            exact hle
        have hi1 : Integrable (fun om ↦
            |Z om (sn n) y| * lineHeatKernel α (t.val + δ - aseq n) (x - y)) μ :=
          ((hZ_bd (sn n) y).1.integrable one_le_two).abs.mul_const _
        have hi2 : Integrable (fun om ↦ |Z om s0 y| * lineHeatKernel α (t.val + δ) (x - y)) μ :=
          ((hZ_bd s0 y).1.integrable one_le_two).abs.mul_const _
        have htri : ∫ om, |Z om (sn n) y * lineHeatKernel α (t.val + δ - aseq n) (x - y) -
            Z om s0 y * lineHeatKernel α (t.val + δ) (x - y)| ∂μ ≤
            (∫ om, |Z om (sn n) y| ∂μ) * lineHeatKernel α (t.val + δ - aseq n) (x - y) +
            (∫ om, |Z om s0 y| ∂μ) * lineHeatKernel α (t.val + δ) (x - y) := by
          rw [← integral_mul_const, ← integral_mul_const, ← integral_add hi1 hi2]
          refine integral_mono (((hZ_bd (sn n) y).1.mul_const _).sub
            ((hZ_bd s0 y).1.mul_const _) |>.integrable one_le_two).abs (hi1.add hi2) fun om ↦ ?_
          calc _ ≤ |Z om (sn n) y * lineHeatKernel α (t.val + δ - aseq n) (x - y)| +
                |Z om s0 y * lineHeatKernel α (t.val + δ) (x - y)| := abs_sub _ _
            _ = _ := by
                rw [abs_mul, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _),
                  abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
        calc ∫ om, |Z om (sn n) y * lineHeatKernel α (t.val + δ - aseq n) (x - y) -
              Z om s0 y * lineHeatKernel α (t.val + δ) (x - y)| ∂μ
            ≤ (√C * Real.exp ((c / 2) * |y|)) *
                (√((t.val + δ) / δ) * lineHeatKernel α (t.val + δ) (x - y)) +
              (√C * Real.exp ((c / 2) * |y|)) *
                (√((t.val + δ) / δ) * lineHeatKernel α (t.val + δ) (x - y)) :=
              htri.trans (add_le_add
                (mul_le_mul (hcs (sn n)) hK_le (lineHeatKernel_nonneg _ _ _) (by positivity))
                (mul_le_mul (hcs s0)
                  (le_mul_of_one_le_left (lineHeatKernel_nonneg _ _ _) hsqrt_ge1)
                  (lineHeatKernel_nonneg _ _ _) (by positivity)))
          _ = 2 * √((t.val + δ) / δ) * √C *
                (lineHeatKernel α (t.val + δ) (x - y) * Real.exp ((c / 2) * |y|)) := by ring
      · let My : ℝ := 4 * ((t.val + δ) / δ) * lineHeatKernel α (t.val + δ) (x - y) ^ 2 *
            (C * Real.exp (c * |y|))
        refine tendsto_integral_abs_of_ae_tendsto_L2_bdd (M := My) (by positivity)
          (fun n ↦ ((hZ_bd (sn n) y).1.mul_const _).sub ((hZ_bd s0 y).1.mul_const _))
          (fun n ↦ ?_) (.of_forall fun om ↦ ?_)
        · have hK_le := lineHeatKernel_le_of_Icc (r := t.val + δ - aseq n) (r₁ := t.val + δ)
            hα hδ (by linarith [ha_lt n]) (by linarith [ha_pos n]) (x - y)
          have hK_sq : lineHeatKernel α (t.val + δ - aseq n) (x - y) ^ 2 ≤
              ((t.val + δ) / δ) * lineHeatKernel α (t.val + δ) (x - y) ^ 2 := by
            calc _ ≤ (√((t.val + δ) / δ) * lineHeatKernel α (t.val + δ) (x - y)) ^ 2 :=
                  pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) hK_le 2
              _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hK0_sq : lineHeatKernel α (t.val + δ) (x - y) ^ 2 ≤
              ((t.val + δ) / δ) * lineHeatKernel α (t.val + δ) (x - y) ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) ((one_le_div hδ).mpr (by linarith))
          have hpt : ∀ om, (Z om (sn n) y * lineHeatKernel α (t.val + δ - aseq n) (x - y) -
              Z om s0 y * lineHeatKernel α (t.val + δ) (x - y)) ^ 2 ≤
              2 * (lineHeatKernel α (t.val + δ - aseq n) (x - y) ^ 2 * (Z om (sn n) y) ^ 2) +
              2 * (lineHeatKernel α (t.val + δ) (x - y) ^ 2 * (Z om s0 y) ^ 2) := fun om ↦ by
            have := sq_nonneg (Z om (sn n) y * lineHeatKernel α (t.val + δ - aseq n) (x - y) +
              Z om s0 y * lineHeatKernel α (t.val + δ) (x - y))
            nlinarith
          have hi1 := ((hZ_bd (sn n) y).1.integrable_sq.const_mul
            (lineHeatKernel α (t.val + δ - aseq n) (x - y) ^ 2)).const_mul 2
          have hi2 := ((hZ_bd s0 y).1.integrable_sq.const_mul
            (lineHeatKernel α (t.val + δ) (x - y) ^ 2)).const_mul 2
          calc ∫ om, (Z om (sn n) y * lineHeatKernel α (t.val + δ - aseq n) (x - y) -
                Z om s0 y * lineHeatKernel α (t.val + δ) (x - y)) ^ 2 ∂μ
              ≤ ∫ om, (2 * (lineHeatKernel α (t.val + δ - aseq n) (x - y) ^ 2 *
                    (Z om (sn n) y) ^ 2) +
                  2 * (lineHeatKernel α (t.val + δ) (x - y) ^ 2 * (Z om s0 y) ^ 2)) ∂μ :=
                integral_mono (((hZ_bd (sn n) y).1.mul_const _).sub
                  ((hZ_bd s0 y).1.mul_const _)).integrable_sq (hi1.add hi2) hpt
            _ = 2 * (lineHeatKernel α (t.val + δ - aseq n) (x - y) ^ 2 *
                  ∫ om, (Z om (sn n) y) ^ 2 ∂μ) +
                2 * (lineHeatKernel α (t.val + δ) (x - y) ^ 2 *
                  ∫ om, (Z om s0 y) ^ 2 ∂μ) := by
                rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
                  integral_const_mul, integral_const_mul]
            _ ≤ 2 * (((t.val + δ) / δ) * lineHeatKernel α (t.val + δ) (x - y) ^ 2 *
                  (C * Real.exp (c * |y|))) +
                2 * (((t.val + δ) / δ) * lineHeatKernel α (t.val + δ) (x - y) ^ 2 *
                  (C * Real.exp (c * |y|))) :=
                add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hK_sq (hZ_bd (sn n) y).2
                    (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)) zero_le_two)
                  (mul_le_mul_of_nonneg_left (mul_le_mul hK0_sq (hZ_bd s0 y).2
                    (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)) zero_le_two)
            _ = My := by dsimp only [My]; ring
        · have hta : Tendsto sn atTop (𝓝 s0) := tendsto_subtype_rng.mpr ha_tend
          have hZt : Tendsto (fun n ↦ Z om (sn n) y) atTop (𝓝 (Z om s0 y)) :=
            (((continuous_eval_const y).comp (Z om).continuous).tendsto s0).comp hta
          have hKr : Tendsto (fun n ↦ lineHeatKernel α (t.val + δ - aseq n) (x - y))
              atTop (𝓝 (lineHeatKernel α (t.val + δ) (x - y))) :=
            (tendsto_lineHeatKernel_r hα (by positivity) (x - y)).comp
              (by simpa using (tendsto_const_nhds (x := t.val + δ)).sub ha_tend)
          simpa using (hZt.mul hKr).sub
            (tendsto_const_nhds (x := Z om s0 y * lineHeatKernel α (t.val + δ) (x - y)))
    rwa [integral_zero] at h
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hub htend_y

private lemma duhamel_wholeLine_zero_mollified {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam C c : ℝ} (hα : 0 < α) (hT : 0 < T) (hC : 0 ≤ C) (hc : 0 ≤ c)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ_meas : Measurable Z)
    (hZpos_mart : IsPosTimeSheMartingale μ ℱ T α lam (fun om ↦ restrictContinuousToPos T (Z om)))
    (hRep : ∀ (a b : ℝ) (ha : 0 < a) (_ : a ≤ b) (hb : b ≤ T) (φ : ℝ → ℝ)
      (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ),
      let H : ℝ × ℝ → Ω → ℝ := fun z om ↦
        if h : z.1 ∈ Ioc a b then
          lam * (restrictContinuousToPos T (Z om)) ⟨z.1, ha.trans h.1, h.2.trans hb⟩ z.2 * φ z.2
        else 0
      IsLinePredictableWalshIntegrand μ ℱ T H ∧
        shePosLinearMartingale α a (fun om ↦ restrictContinuousToPos T (Z om)) φ b =ᵐ[μ] J H)
    (hZ_bd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ C * Real.exp (c * |y|))
    (hZ_init : ∀ᵐ om ∂μ, Z om ⟨0, le_rfl, hT.le⟩ = z₀)
    (t : Icc (0 : ℝ) T) (ht_pos : 0 < t.val) (x δ : ℝ) (hδ : 0 < δ) :
    let Hδ : ℝ × ℝ → Ω → ℝ := fun z om ↦
      if h : z.1 ∈ Ioc 0 t.val then
        lam * Z om ⟨z.1, h.1.le, h.2.trans t.property.2⟩ z.2 *
          lineHeatKernel α (t.val + δ - z.1) (x - z.2)
      else 0
    IsLinePredictableWalshIntegrand μ ℱ T Hδ ∧
    Integrable (fun om ↦ ∫ y, Z om t y * lineHeatKernel α δ (x - y)) μ ∧
    (fun om ↦ (∫ y, Z om t y * lineHeatKernel α δ (x - y)) -
      lineHeatPropagator α (t.val + δ) z₀ x) =ᵐ[μ] J Hδ := by
  intro Hδ
  let ν := posHalfLineSpaceTimeMeasure
  let Zpos : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦ restrictContinuousToPos T (Z om)
  let aseq : ℕ → ℝ := fun n ↦ t.val / ((n : ℝ) + 2)
  have ha_pos : ∀ n, 0 < aseq n := fun n ↦ by dsimp only [aseq]; positivity
  have ha_lt : ∀ n, aseq n < t.val := fun n ↦ by
    dsimp only [aseq]; rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  have ha_tend : Tendsto aseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Hn : ℕ → ℝ × ℝ → Ω → ℝ := fun n z om ↦
    if h : z.1 ∈ Ioc (aseq n) t.val then
      lam * Zpos om ⟨z.1, (ha_pos n).trans h.1, h.2.trans t.property.2⟩ z.2 *
        lineHeatKernel α (t.val + δ - z.1) (x - z.2)
    else 0
  have hduh : ∀ n, IsLinePredictableWalshIntegrand μ ℱ T (Hn n) ∧
      Integrable (fun om ↦
        ∫ y, Zpos om ⟨t.val, ht_pos, t.property.2⟩ y * lineHeatKernel α δ (x - y)) μ ∧
      Integrable (fun om ↦ ∫ y, Zpos om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩ y *
        lineHeatKernel α (t.val + δ - aseq n) (x - y)) μ ∧
      (fun om ↦ (∫ y, Zpos om ⟨t.val, ht_pos, t.property.2⟩ y * lineHeatKernel α δ (x - y)) -
        ∫ y, Zpos om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩ y *
          lineHeatKernel α (t.val + δ - aseq n) (x - y)) =ᵐ[μ] J (Hn n) := fun n ↦
    duhamel_posTime_mollified hα hJ hZpos_mart hRep (ha_pos n) (ha_lt n).le t.property.2 hδ hC hc
      fun s _ _ y ↦ hZ_bd ⟨s.val, s.property.1.le, s.property.2⟩ y
  let cG2 : ℝ := √((t.val + δ) / (4 * Real.pi * α)) / δ
  have hcG2_nn : 0 ≤ cG2 := by positivity
  have hdom_y : Integrable (fun y : ℝ ↦
      lam ^ 2 * C * cG2 * (lineHeatKernel α ((t.val + δ) / 2) (x - y) * Real.exp (c * |y|))) :=
    (integrable_lineHeatKernel_mul_exp_abs hα (by positivity) c x).const_mul _
  have hHδ_meas : Measurable (Function.uncurry Hδ) := by
    have h1 : Measurable (fun q : (ℝ × ℝ) × Ω ↦
        Z q.2 ⟨max 0 (min t.val q.1.1), le_max_left _ _,
          max_le hT.le ((min_le_left _ _).trans t.property.2)⟩ q.1.2) := by
      have hι : Continuous (fun s : ℝ ↦ (⟨max 0 (min t.val s), le_max_left _ _,
          max_le hT.le ((min_le_left _ _).trans t.property.2)⟩ : Icc (0 : ℝ) T)) := by fun_prop
      exact (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
        (((continuous_eval (X := Icc (0 : ℝ) T) (Y := C(ℝ, ℝ))).measurable.comp
          ((hZ_meas.comp measurable_snd).prodMk
            (hι.measurable.comp (measurable_fst.comp measurable_fst)))).prodMk
          (measurable_snd.comp measurable_fst))
    have h2 : Measurable (fun q : (ℝ × ℝ) × Ω ↦
        lineHeatKernel α (t.val + δ - q.1.1) (x - q.1.2)) :=
      (measurable_lineHeatKernel α).comp
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
          (measurable_const.sub (measurable_snd.comp measurable_fst)))
    have heq : Function.uncurry Hδ = fun q : (ℝ × ℝ) × Ω ↦
        if q.1.1 ∈ Ioc 0 t.val then lam * Z q.2 ⟨max 0 (min t.val q.1.1),
          le_max_left _ _, max_le hT.le ((min_le_left _ _).trans t.property.2)⟩ q.1.2 *
          lineHeatKernel α (t.val + δ - q.1.1) (x - q.1.2) else 0 := by
      ext q; dsimp only [Function.uncurry, Hδ]
      by_cases hs : q.1.1 ∈ Ioc 0 t.val
      · rw [ite_eq_left hs, dite_eq_left hs]
        have hidx : (⟨q.1.1, hs.1.le, hs.2.trans t.property.2⟩ : Icc (0 : ℝ) T) =
            ⟨max 0 (min t.val q.1.1), le_max_left _ _,
              max_le hT.le ((min_le_left _ _).trans t.property.2)⟩ := by
          ext; dsimp only; rw [min_eq_right hs.2, max_eq_right hs.1.le]
        rw [hidx]
      · rw [ite_eq_right hs, dite_eq_right hs]
    rw [heq]
    exact (measurable_const.mul h1 |>.mul h2).ite
      (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst)) measurable_const
  have hHδ_lp : MemLp (Function.uncurry Hδ) 2 (ν.prod μ) := by
    have hlint : ∫⁻ q, ENNReal.ofReal ((Hδ q.1 q.2) ^ 2) ∂(ν.prod μ) ≤
        ENNReal.ofReal (t.val * ∫ y, lam ^ 2 * C * cG2 *
          (lineHeatKernel α ((t.val + δ) / 2) (x - y) * Real.exp (c * |y|))) := by
      have hm : AEMeasurable (fun q : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal ((Hδ q.1 q.2) ^ 2))
          (ν.prod μ) := (hHδ_meas.pow_const 2).ennreal_ofReal.aemeasurable
      rw [lintegral_prod _ hm]
      dsimp only [ν]
      rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hm.lintegral_prod_right']
      have hsy : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ,
          ∫⁻ om, ENNReal.ofReal ((Hδ (s, y) om) ^ 2) ∂μ ≤
            (Ioc 0 t.val).indicator (fun _ ↦ ENNReal.ofReal (lam ^ 2 * C * cG2 *
              (lineHeatKernel α ((t.val + δ) / 2) (x - y) * Real.exp (c * |y|)))) s :=
        fun s _ y ↦ by
          by_cases hs : s ∈ Ioc 0 t.val
          · rw [indicator_of_mem hs]
            have hZs := hZ_bd ⟨s, hs.1.le, hs.2.trans t.property.2⟩ y
            have hK2 := lineHeatKernel_sq_le_half (r := t.val + δ - s) (r₁ := t.val + δ)
              hα hδ (by linarith [hs.2]) (by linarith [hs.1]) (x - y)
            have hsq : (fun om ↦ (Hδ (s, y) om) ^ 2) = fun om ↦
                (lam ^ 2 * lineHeatKernel α (t.val + δ - s) (x - y) ^ 2) *
                  (Z om ⟨s, hs.1.le, hs.2.trans t.property.2⟩ y) ^ 2 := by
              ext om; dsimp only [Hδ]; rw [dite_eq_left hs]; ring
            rw [← ofReal_integral_eq_lintegral_ofReal
              (by rw [hsq]; exact hZs.1.integrable_sq.const_mul _)
              (.of_forall fun _ ↦ sq_nonneg _), hsq, integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            calc (lam ^ 2 * lineHeatKernel α (t.val + δ - s) (x - y) ^ 2) *
                  ∫ om, (Z om ⟨s, hs.1.le, hs.2.trans t.property.2⟩ y) ^ 2 ∂μ
                ≤ (lam ^ 2 * (cG2 * lineHeatKernel α ((t.val + δ) / 2) (x - y))) *
                    (C * Real.exp (c * |y|)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hK2 (sq_nonneg _)) hZs.2
                    (integral_nonneg fun _ ↦ sq_nonneg _)
                    (mul_nonneg (sq_nonneg _) (mul_nonneg hcG2_nn (lineHeatKernel_nonneg _ _ _)))
              _ = _ := by ring
          · rw [indicator_of_notMem hs]; simp_rw [Hδ, dite_eq_right hs]; simp
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((Hδ (s, y) om) ^ 2) ∂μ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioc 0 t.val).indicator (fun _ ↦ ENNReal.ofReal
              (lam ^ 2 * C * cG2 *
                (lineHeatKernel α ((t.val + δ) / 2) (x - y) * Real.exp (c * |y|)))) s :=
            setLIntegral_mono' measurableSet_Ioi fun s hs ↦ lintegral_mono fun y ↦ hsy s hs y
        _ = ENNReal.ofReal (t.val * ∫ y, lam ^ 2 * C * cG2 *
              (lineHeatKernel α ((t.val + δ) / 2) (x - y) * Real.exp (c * |y|))) := by
            have hinner : ∀ s, ∫⁻ y : ℝ, (Ioc 0 t.val).indicator (fun _ ↦ ENNReal.ofReal
                (lam ^ 2 * C * cG2 *
                  (lineHeatKernel α ((t.val + δ) / 2) (x - y) * Real.exp (c * |y|)))) s =
                (Ioc 0 t.val).indicator (fun _ ↦ ENNReal.ofReal (∫ y, lam ^ 2 * C * cG2 *
                  (lineHeatKernel α ((t.val + δ) / 2) (x - y) * Real.exp (c * |y|)))) s :=
              fun s ↦ by
                by_cases hs : s ∈ Ioc 0 t.val
                · simp_rw [indicator_of_mem hs]
                  rw [← ofReal_integral_eq_lintegral_ofReal hdom_y
                    (.of_forall fun y ↦ mul_nonneg (by positivity)
                      (mul_nonneg (lineHeatKernel_nonneg _ _ _) (Real.exp_pos _).le))]
                · simp_rw [indicator_of_notMem hs]; rw [lintegral_zero]
            simp_rw [hinner]
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const,
              Measure.restrict_apply measurableSet_Ioc,
              inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
              Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul ht_pos.le]
    exact memLp_two_of_lintegral_sq_le hHδ_meas.aestronglyMeasurable
      (hlint.trans_lt ENNReal.ofReal_lt_top)
  have hHn_tend : Tendsto (fun n ↦ ∫ q, (Hn n q.1 q.2 - Hδ q.1 q.2) ^ 2 ∂(ν.prod μ))
      atTop (𝓝 0) := by
    let K0 : ℝ := ∫ y, lam ^ 2 * C * cG2 *
      (lineHeatKernel α ((t.val + δ) / 2) (x - y) * Real.exp (c * |y|))
    have hK0_nn : 0 ≤ K0 := integral_nonneg fun y ↦ mul_nonneg (by positivity)
      (mul_nonneg (lineHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (by simpa using ha_tend.mul_const K0)
    have hdiff_lp : MemLp (fun q : (ℝ × ℝ) × Ω ↦ Hn n q.1 q.2 - Hδ q.1 q.2) 2 (ν.prod μ) :=
      (hduh n).1.memLp.sub hHδ_lp
    have hlint : ∫⁻ q, ENNReal.ofReal ((Hn n q.1 q.2 - Hδ q.1 q.2) ^ 2) ∂(ν.prod μ) ≤
        ENNReal.ofReal (aseq n * K0) := by
      have hm : AEMeasurable (fun q : (ℝ × ℝ) × Ω ↦
          ENNReal.ofReal ((Hn n q.1 q.2 - Hδ q.1 q.2) ^ 2)) (ν.prod μ) :=
        (hdiff_lp.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
      rw [lintegral_prod _ hm]
      dsimp only [ν]
      rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hm.lintegral_prod_right']
      have hsy : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ,
          ∫⁻ om, ENNReal.ofReal ((Hn n (s, y) om - Hδ (s, y) om) ^ 2) ∂μ ≤
            (Ioc 0 (aseq n)).indicator (fun _ ↦ ENNReal.ofReal (lam ^ 2 * C * cG2 *
              (lineHeatKernel α ((t.val + δ) / 2) (x - y) * Real.exp (c * |y|)))) s :=
        fun s _ y ↦ by
          by_cases hs : s ∈ Ioc 0 (aseq n)
          · rw [indicator_of_mem hs]
            have hs_t : s ∈ Ioc 0 t.val := ⟨hs.1, hs.2.trans (ha_lt n).le⟩
            have hs_not : s ∉ Ioc (aseq n) t.val := fun h ↦ not_lt.mpr hs.2 h.1
            have hZs := hZ_bd ⟨s, hs_t.1.le, hs_t.2.trans t.property.2⟩ y
            have hK2 := lineHeatKernel_sq_le_half (r := t.val + δ - s) (r₁ := t.val + δ)
              hα hδ (by linarith [hs_t.2]) (by linarith [hs_t.1]) (x - y)
            have hsq : (fun om ↦ (Hn n (s, y) om - Hδ (s, y) om) ^ 2) = fun om ↦
                (lam ^ 2 * lineHeatKernel α (t.val + δ - s) (x - y) ^ 2) *
                  (Z om ⟨s, hs_t.1.le, hs_t.2.trans t.property.2⟩ y) ^ 2 := by
              ext om; dsimp only [Hn, Hδ]
              rw [dite_eq_right hs_not, dite_eq_left hs_t]; ring
            rw [← ofReal_integral_eq_lintegral_ofReal
              (by rw [hsq]; exact hZs.1.integrable_sq.const_mul _)
              (.of_forall fun _ ↦ sq_nonneg _), hsq, integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            calc (lam ^ 2 * lineHeatKernel α (t.val + δ - s) (x - y) ^ 2) *
                  ∫ om, (Z om ⟨s, hs_t.1.le, hs_t.2.trans t.property.2⟩ y) ^ 2 ∂μ
                ≤ (lam ^ 2 * (cG2 * lineHeatKernel α ((t.val + δ) / 2) (x - y))) *
                    (C * Real.exp (c * |y|)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hK2 (sq_nonneg _)) hZs.2
                    (integral_nonneg fun _ ↦ sq_nonneg _)
                    (mul_nonneg (sq_nonneg _) (mul_nonneg hcG2_nn (lineHeatKernel_nonneg _ _ _)))
              _ = _ := by ring
          · rw [indicator_of_notMem hs]
            have h0 : ∀ om, (Hn n (s, y) om - Hδ (s, y) om) ^ 2 = 0 := fun om ↦ by
              dsimp only [Hn, Hδ]
              by_cases hst : s ∈ Ioc 0 t.val
              · have hsn : s ∈ Ioc (aseq n) t.val :=
                  ⟨lt_of_not_ge fun hle ↦ hs ⟨hst.1, hle⟩, hst.2⟩
                rw [dite_eq_left hsn, dite_eq_left hst]
                have heq : Zpos om ⟨s, (ha_pos n).trans hsn.1, hsn.2.trans t.property.2⟩ y =
                    Z om ⟨s, hst.1.le, hst.2.trans t.property.2⟩ y := rfl
                rw [heq, sub_self, zero_pow two_ne_zero]
              · have hsn : s ∉ Ioc (aseq n) t.val := fun h ↦ hst ⟨(ha_pos n).trans h.1, h.2⟩
                rw [dite_eq_right hsn, dite_eq_right hst, sub_self, zero_pow two_ne_zero]
            simp [h0]
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ,
              ∫⁻ om, ENNReal.ofReal ((Hn n (s, y) om - Hδ (s, y) om) ^ 2) ∂μ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioc 0 (aseq n)).indicator (fun _ ↦ ENNReal.ofReal
              (lam ^ 2 * C * cG2 *
                (lineHeatKernel α ((t.val + δ) / 2) (x - y) * Real.exp (c * |y|)))) s :=
            setLIntegral_mono' measurableSet_Ioi fun s hs ↦ lintegral_mono fun y ↦ hsy s hs y
        _ = ENNReal.ofReal (aseq n * K0) := by
            have hinner : ∀ s, ∫⁻ y : ℝ, (Ioc 0 (aseq n)).indicator (fun _ ↦ ENNReal.ofReal
                (lam ^ 2 * C * cG2 *
                  (lineHeatKernel α ((t.val + δ) / 2) (x - y) * Real.exp (c * |y|)))) s =
                (Ioc 0 (aseq n)).indicator (fun _ ↦ ENNReal.ofReal K0) s := fun s ↦ by
              by_cases hs : s ∈ Ioc 0 (aseq n)
              · simp_rw [indicator_of_mem hs]
                rw [← ofReal_integral_eq_lintegral_ofReal hdom_y
                  (.of_forall fun y ↦ mul_nonneg (by positivity)
                    (mul_nonneg (lineHeatKernel_nonneg _ _ _) (Real.exp_pos _).le))]
              · simp_rw [indicator_of_notMem hs]; rw [lintegral_zero]
            simp_rw [hinner]
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const,
              Measure.restrict_apply measurableSet_Ioc,
              inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
              Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul (ha_pos n).le]
    have hof := ofReal_integral_eq_lintegral_ofReal hdiff_lp.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (ha_pos n).le hK0_nn)).mp (hof.symm ▸ hlint)
  have hHδ_pred : IsLinePredictableWalshIntegrand μ ℱ T Hδ :=
    isLinePredictableWalshIntegrand_of_tendsto_L2 (fun n ↦ (hduh n).1) hHδ_lp hHn_tend
  have hJH_L1 : Tendsto (fun n ↦ ∫ om, |J (Hn n) om - J Hδ om| ∂μ) atTop (𝓝 0) :=
    tendsto_L1_of_tendsto_L2
      (fun n ↦ (hJ.isometry _ (hduh n).1).1.sub (hJ.isometry _ hHδ_pred).1)
      (hJ.tendsto_L2 (fun n ↦ (hduh n).1) hHδ_pred hHn_tend)
  have hinit_L1 := duhamel_wholeLine_init_L1 hα hT hC hc hZ_meas hZ_bd hZ_init t ht_pos x δ hδ
  have hZt_int : Integrable (fun om ↦ ∫ y, Z om t y * lineHeatKernel α δ (x - y)) μ := (hduh 0).2.1
  refine ⟨hHδ_pred, hZt_int, ?_⟩
  refine ae_eq_of_tendsto_L1 (fun n ↦ (hduh n).2.2.2)
    (fun n ↦ (((hZt_int.sub (hduh n).2.2.1).sub (hZt_int.sub (integrable_const _))).abs))
    (fun n ↦ (((hJ.isometry _ (hduh n).1).1.sub (hJ.isometry _ hHδ_pred).1).integrable
      one_le_two).abs)
    (((hZt_int.sub (integrable_const _)).sub ((hJ.isometry _ hHδ_pred).1.integrable
      one_le_two)).abs) ?_ hJH_L1
  refine hinit_L1.congr fun n ↦ ?_
  refine integral_congr_ae (.of_forall fun om ↦ ?_)
  have heq : (∫ y, Zpos om ⟨t.val, ht_pos, t.property.2⟩ y * lineHeatKernel α δ (x - y)) -
      (∫ y, Zpos om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩ y *
        lineHeatKernel α (t.val + δ - aseq n) (x - y)) -
      ((∫ y, Z om t y * lineHeatKernel α δ (x - y)) - lineHeatPropagator α (t.val + δ) z₀ x) =
      -((∫ y, Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ y *
          lineHeatKernel α (t.val + δ - aseq n) (x - y)) -
        lineHeatPropagator α (t.val + δ) z₀ x) := by
    have h1 : Zpos om ⟨t.val, ht_pos, t.property.2⟩ = Z om t := rfl
    have h2 : Zpos om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩ =
        Z om ⟨aseq n, (ha_pos n).le, (ha_lt n).le.trans t.property.2⟩ := rfl
    rw [h1, h2]; ring
  dsimp only; rw [heq, abs_neg]

private lemma mild_wholeLine_Hn_tendsto_L2 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T α lam C c : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hc : 0 ≤ c)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_bd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ C * Real.exp (c * |y|))
    (t : Icc (0 : ℝ) T) (ht_pos : 0 < t.val) (x : ℝ)
    {δseq : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δseq n) (hδ_le : ∀ n, δseq n ≤ 1)
    (hδ_tend : Tendsto δseq atTop (𝓝 0))
    {Hn : ℕ → ℝ × ℝ → Ω → ℝ}
    (hHn_def : ∀ n z om, Hn n z om =
      if h : z.1 ∈ Ioc 0 t.val then
        lam * Z om ⟨z.1, h.1.le, h.2.trans t.property.2⟩ z.2 *
          lineHeatKernel α (t.val + δseq n - z.1) (x - z.2)
      else 0)
    (hHn_lp : ∀ n, MemLp (Function.uncurry (Hn n)) 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (hH0_lp : MemLp (Function.uncurry (lineSheMildIntegrand α lam Z t x)) 2
      (posHalfLineSpaceTimeMeasure.prod μ)) :
    Tendsto (fun n ↦ ∫ q, (Hn n q.1 q.2 - lineSheMildIntegrand α lam Z t x q.1 q.2) ^ 2
      ∂(posHalfLineSpaceTimeMeasure.prod μ)) atTop (𝓝 0) := by
  let ν := posHalfLineSpaceTimeMeasure
  let H0 := lineSheMildIntegrand α lam Z t x
  let In : ℕ → ℝ → ℝ := fun n s ↦ ∫ y : ℝ,
    lam ^ 2 * C * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
      lineHeatKernel α (t.val - s) (x - y)) ^ 2 * Real.exp (c * |y|)
  let K_exp : ℝ := lam ^ 2 * C * (4 * Real.exp (c ^ 2 * α * (t.val + 1) / 4) /
      √(Real.pi * α) * Real.exp (c * |x|))
  have hIn_le_dom : ∀ n, ∀ s ∈ Ioo 0 t.val, In n s ≤ K_exp * (t.val - s) ^ (-(1 / 2 : ℝ)) :=
    fun n s hs ↦ by
      have hts : 0 < t.val - s := sub_pos.mpr hs.2
      have htsn : 0 < t.val + δseq n - s := by linarith [hδ_pos n]
      have hi1 := (integrable_lineHeatKernel_sq_mul_exp_abs hα htsn c x).const_mul
        (2 * (lam ^ 2 * C))
      have hi2 := (integrable_lineHeatKernel_sq_mul_exp_abs hα hts c x).const_mul
        (2 * (lam ^ 2 * C))
      have hpt : ∀ y, lam ^ 2 * C * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
            lineHeatKernel α (t.val - s) (x - y)) ^ 2 * Real.exp (c * |y|) ≤
          2 * (lam ^ 2 * C) * (lineHeatKernel α (t.val + δseq n - s) (x - y) ^ 2 *
            Real.exp (c * |y|)) +
          2 * (lam ^ 2 * C) * (lineHeatKernel α (t.val - s) (x - y) ^ 2 *
            Real.exp (c * |y|)) := fun y ↦ by
        have hsq : (lineHeatKernel α (t.val + δseq n - s) (x - y) -
            lineHeatKernel α (t.val - s) (x - y)) ^ 2 ≤
            2 * lineHeatKernel α (t.val + δseq n - s) (x - y) ^ 2 +
            2 * lineHeatKernel α (t.val - s) (x - y) ^ 2 := by
          nlinarith [sq_nonneg (lineHeatKernel α (t.val + δseq n - s) (x - y) +
            lineHeatKernel α (t.val - s) (x - y))]
        have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ lam ^ 2 * C * Real.exp (c * |y|))
        linarith
      have hmeas_y : AEStronglyMeasurable (fun y ↦ lam ^ 2 * C *
          (lineHeatKernel α (t.val + δseq n - s) (x - y) -
            lineHeatKernel α (t.val - s) (x - y)) ^ 2 * Real.exp (c * |y|)) volume :=
        (((measurable_const.mul ((((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
          ((measurable_lineHeatKernel α).comp
            (measurable_const.prodMk (measurable_const.sub measurable_id)))).pow_const 2)).mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul continuous_abs.measurable))).aestronglyMeasurable)
      have hIn_int : Integrable (fun y ↦ lam ^ 2 * C *
          (lineHeatKernel α (t.val + δseq n - s) (x - y) -
            lineHeatKernel α (t.val - s) (x - y)) ^ 2 * Real.exp (c * |y|)) :=
        (hi1.add hi2).mono' hmeas_y (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt y)
      have hb1 := integral_lineHeatKernel_sq_mul_exp_abs_le hα htsn hc x
      have hb2 := integral_lineHeatKernel_sq_mul_exp_abs_le hα hts hc x
      have hfac : ∀ r : ℝ, t.val - s ≤ r → r ≤ t.val + 1 →
          Real.exp (c ^ 2 * α * r / 4) / √(Real.pi * α * r) ≤
            (Real.exp (c ^ 2 * α * (t.val + 1) / 4) / √(Real.pi * α)) *
              (t.val - s) ^ (-(1 / 2 : ℝ)) := fun r hr1 hr2 ↦ by
        have hrp : 0 < r := hts.trans_le hr1
        rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α), Real.rpow_neg hts.le,
          ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_div]
        refine div_le_div₀ (by positivity) (Real.exp_le_exp.mpr (by
          have : 0 ≤ c ^ 2 * α / 4 := by positivity
          nlinarith)) (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr1) (by positivity))
      calc In n s
          ≤ ∫ y, (2 * (lam ^ 2 * C) * (lineHeatKernel α (t.val + δseq n - s) (x - y) ^ 2 *
                Real.exp (c * |y|)) +
              2 * (lam ^ 2 * C) * (lineHeatKernel α (t.val - s) (x - y) ^ 2 *
                Real.exp (c * |y|))) := integral_mono hIn_int (hi1.add hi2) hpt
        _ = 2 * (lam ^ 2 * C) * (∫ y, lineHeatKernel α (t.val + δseq n - s) (x - y) ^ 2 *
                Real.exp (c * |y|)) +
              2 * (lam ^ 2 * C) * (∫ y, lineHeatKernel α (t.val - s) (x - y) ^ 2 *
                Real.exp (c * |y|)) := by
            rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
        _ ≤ 2 * (lam ^ 2 * C) * ((Real.exp (c ^ 2 * α * (t.val + 1) / 4) / √(Real.pi * α)) *
                (t.val - s) ^ (-(1 / 2 : ℝ)) * Real.exp (c * |x|)) +
              2 * (lam ^ 2 * C) * ((Real.exp (c ^ 2 * α * (t.val + 1) / 4) / √(Real.pi * α)) *
                (t.val - s) ^ (-(1 / 2 : ℝ)) * Real.exp (c * |x|)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hb1.trans (mul_le_mul_of_nonneg_right
                (hfac _ (by linarith [hδ_pos n]) (by linarith [hs.1, hδ_le n]))
                (Real.exp_pos _).le)) (by positivity))
              (mul_le_mul_of_nonneg_left (hb2.trans (mul_le_mul_of_nonneg_right
                (hfac _ le_rfl (by linarith [hs.1])) (Real.exp_pos _).le)) (by positivity))
        _ = K_exp * (t.val - s) ^ (-(1 / 2 : ℝ)) := by dsimp only [K_exp]; ring
  have hIn_tend_s : ∀ s ∈ Ioo 0 t.val, Tendsto (fun n ↦ In n s) atTop (𝓝 0) := fun s hs ↦ by
    have hts : 0 < t.val - s := sub_pos.mpr hs.2
    let cs : ℝ := √((t.val + 1 - s) / (4 * Real.pi * α)) / (t.val - s)
    have hdom_s : Integrable (fun y : ℝ ↦
        2 * (lam ^ 2 * C) * (cs * lineHeatKernel α ((t.val + 1 - s) / 2) (x - y) *
          Real.exp (c * |y|)) +
        2 * (lam ^ 2 * C) * (lineHeatKernel α (t.val - s) (x - y) ^ 2 * Real.exp (c * |y|))) :=
      (((integrable_lineHeatKernel_mul_exp_abs hα
        (by linarith : 0 < (t.val + 1 - s) / 2) c x).const_mul
        cs).const_mul (2 * (lam ^ 2 * C)) |>.congr (.of_forall fun y ↦ by ring)).add
        ((integrable_lineHeatKernel_sq_mul_exp_abs hα hts c x).const_mul _)
    have h : Tendsto (fun n ↦ In n s) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence _ (fun n ↦
        (((measurable_const.mul ((((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
          ((measurable_lineHeatKernel α).comp
            (measurable_const.prodMk (measurable_const.sub measurable_id)))).pow_const 2)).mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul continuous_abs.measurable))).aestronglyMeasurable))
        hdom_s (fun n ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hK2 := lineHeatKernel_sq_le_half (r := t.val + δseq n - s) (r₁ := t.val + 1 - s)
          hα hts (by linarith [hδ_pos n]) (by linarith [hδ_le n]) (x - y)
        have hsq : (lineHeatKernel α (t.val + δseq n - s) (x - y) -
            lineHeatKernel α (t.val - s) (x - y)) ^ 2 ≤
            2 * (cs * lineHeatKernel α ((t.val + 1 - s) / 2) (x - y)) +
            2 * lineHeatKernel α (t.val - s) (x - y) ^ 2 := by
          have h1 : (lineHeatKernel α (t.val + δseq n - s) (x - y) -
              lineHeatKernel α (t.val - s) (x - y)) ^ 2 ≤
              2 * lineHeatKernel α (t.val + δseq n - s) (x - y) ^ 2 +
              2 * lineHeatKernel α (t.val - s) (x - y) ^ 2 := by
            nlinarith [sq_nonneg (lineHeatKernel α (t.val + δseq n - s) (x - y) +
              lineHeatKernel α (t.val - s) (x - y))]
          linarith
        have := mul_le_mul_of_nonneg_left hsq
          (by positivity : 0 ≤ lam ^ 2 * C * Real.exp (c * |y|))
        linarith
      · have hKr : Tendsto (fun n ↦ lineHeatKernel α (t.val + δseq n - s) (x - y))
            atTop (𝓝 (lineHeatKernel α (t.val - s) (x - y))) :=
          (tendsto_lineHeatKernel_r hα hts (x - y)).comp
            (by simpa [add_sub_right_comm] using (tendsto_const_nhds (x := t.val - s)).add hδ_tend)
        have hsub0 : Tendsto (fun n ↦ (lineHeatKernel α (t.val + δseq n - s) (x - y) -
            lineHeatKernel α (t.val - s) (x - y)) ^ 2) atTop (𝓝 0) := by
          simpa using (hKr.sub
            (tendsto_const_nhds (x := lineHeatKernel α (t.val - s) (x - y)))).pow 2
        simpa using (hsub0.const_mul (lam ^ 2 * C)).mul_const (Real.exp (c * |y|))
    rwa [integral_zero] at h
  have hIn_tend_int : Tendsto (fun n ↦ ∫ s in Ioo 0 t.val, In n s) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ ∫ s in Ioo 0 t.val, In n s) atTop
        (𝓝 (∫ _ in Ioo 0 t.val, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun s ↦ K_exp * (t.val - s) ^ (-(1 / 2 : ℝ)))
        (fun n ↦ ?_) ((integrableOn_Ioo_rpow_neg_half ht_pos).1.const_mul K_exp)
        (fun n ↦ ?_) ?_
      · have hm_sy : Measurable (fun p : ℝ × ℝ ↦ lam ^ 2 * C *
            (lineHeatKernel α (t.val + δseq n - p.1) (x - p.2) -
              lineHeatKernel α (t.val - p.1) (x - p.2)) ^ 2 * Real.exp (c * |p.2|)) :=
          (measurable_const.mul ((((measurable_lineHeatKernel α).comp
            ((measurable_const.sub measurable_fst).prodMk
              (measurable_const.sub measurable_snd))).sub
            ((measurable_lineHeatKernel α).comp
              ((measurable_const.sub measurable_fst).prodMk
                (measurable_const.sub measurable_snd)))).pow_const 2)).mul
            (Real.continuous_exp.measurable.comp
              (measurable_const.mul (continuous_abs.measurable.comp measurable_snd)))
        exact (hm_sy.aestronglyMeasurable
          (μ := (volume.restrict (Ioo 0 t.val)).prod volume)).integral_prod_right'
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
        exact hIn_le_dom n s hs
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hIn_tend_s s hs
    rwa [integral_zero] at h
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hIn_tend_int
  have hdiff_lp : MemLp (fun q : (ℝ × ℝ) × Ω ↦ Hn n q.1 q.2 - H0 q.1 q.2) 2 (ν.prod μ) :=
    (hHn_lp n).sub hH0_lp
  have hlint : ∫⁻ q, ENNReal.ofReal ((Hn n q.1 q.2 - H0 q.1 q.2) ^ 2) ∂(ν.prod μ) ≤
      ENNReal.ofReal (∫ s in Ioo 0 t.val, In n s) := by
    have hm : AEMeasurable (fun q : (ℝ × ℝ) × Ω ↦
        ENNReal.ofReal ((Hn n q.1 q.2 - H0 q.1 q.2) ^ 2)) (ν.prod μ) :=
      (hdiff_lp.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
    rw [lintegral_prod _ hm]
    dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hm.lintegral_prod_right']
    have hsy : ∀ s ∈ Ioi (0 : ℝ), s ≠ t.val → ∀ y : ℝ,
        ∫⁻ om, ENNReal.ofReal ((Hn n (s, y) om - H0 (s, y) om) ^ 2) ∂μ ≤
          (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal (lam ^ 2 * C *
            (lineHeatKernel α (t.val + δseq n - s) (x - y) -
              lineHeatKernel α (t.val - s) (x - y)) ^ 2 * Real.exp (c * |y|))) s :=
      fun s _ hne y ↦ by
        by_cases hst : s ∈ Ioo 0 t.val
        · rw [indicator_of_mem hst]
          have hZs := hZ_bd ⟨s, hst.1.le, hst.2.le.trans t.property.2⟩ y
          have hsq : (fun om ↦ (Hn n (s, y) om - H0 (s, y) om) ^ 2) = fun om ↦
              (lam ^ 2 * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                lineHeatKernel α (t.val - s) (x - y)) ^ 2) *
                (Z om ⟨s, hst.1.le, hst.2.le.trans t.property.2⟩ y) ^ 2 := by
            ext om; rw [hHn_def n (s, y) om]; dsimp only [H0]
            rw [lineSheMildIntegrand_def, dite_eq_left ⟨hst.1, hst.2.le⟩,
              dite_eq_left ⟨hst.1, hst.2.le⟩]; ring
          rw [← ofReal_integral_eq_lintegral_ofReal
            (by rw [hsq]; exact hZs.1.integrable_sq.const_mul _)
            (.of_forall fun _ ↦ sq_nonneg _), hsq, integral_const_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (lam ^ 2 * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                  lineHeatKernel α (t.val - s) (x - y)) ^ 2) *
                ∫ om, (Z om ⟨s, hst.1.le, hst.2.le.trans t.property.2⟩ y) ^ 2 ∂μ
              ≤ (lam ^ 2 * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                  lineHeatKernel α (t.val - s) (x - y)) ^ 2) * (C * Real.exp (c * |y|)) :=
                mul_le_mul_of_nonneg_left hZs.2 (by positivity)
            _ = _ := by ring
        · rw [indicator_of_notMem hst]
          have hnot_Ioc : s ∉ Ioc 0 t.val := fun h ↦ hst ⟨h.1, lt_of_le_of_ne h.2 hne⟩
          have hnot' : ¬ (0 < s ∧ s ≤ t.val) := hnot_Ioc
          have h0 : ∀ om, (Hn n (s, y) om - H0 (s, y) om) ^ 2 = 0 := fun om ↦ by
            rw [hHn_def n (s, y) om]; dsimp only [H0]; rw [lineSheMildIntegrand_def]
            dsimp only
            rw [dite_eq_right hnot_Ioc, dite_eq_right hnot', sub_self, zero_pow two_ne_zero]
          simp [h0]
    have hae_s : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ∈ Ioi (0 : ℝ) ∧ s ≠ t.val := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t.val))] with s h1 h2
      exact ⟨h1, h2⟩
    have hIn_int_s : IntegrableOn (In n) (Ioo 0 t.val) volume := by
      have hm_sy : Measurable (fun p : ℝ × ℝ ↦ lam ^ 2 * C *
          (lineHeatKernel α (t.val + δseq n - p.1) (x - p.2) -
            lineHeatKernel α (t.val - p.1) (x - p.2)) ^ 2 * Real.exp (c * |p.2|)) :=
        (measurable_const.mul ((((measurable_lineHeatKernel α).comp
          ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub measurable_snd))).sub
          ((measurable_lineHeatKernel α).comp
            ((measurable_const.sub measurable_fst).prodMk
              (measurable_const.sub measurable_snd)))).pow_const 2)).mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (continuous_abs.measurable.comp measurable_snd)))
      refine ((integrableOn_Ioo_rpow_neg_half ht_pos).1.const_mul K_exp).mono'
        ((hm_sy.aestronglyMeasurable
          (μ := (volume.restrict (Ioo 0 t.val)).prod volume)).integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
      exact hIn_le_dom n s hs
    calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ,
            ∫⁻ om, ENNReal.ofReal ((Hn n (s, y) om - H0 (s, y) om) ^ 2) ∂μ
        ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal
            (lam ^ 2 * C * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
              lineHeatKernel α (t.val - s) (x - y)) ^ 2 * Real.exp (c * |y|))) s :=
          lintegral_mono_ae (hae_s.mono fun s hs ↦ lintegral_mono fun y ↦ hsy s hs.1 hs.2 y)
      _ = ∫⁻ s in Ioo 0 t.val, ENNReal.ofReal (In n s) := by
          have hinner : ∀ s, ∫⁻ y : ℝ, (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal
              (lam ^ 2 * C * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                lineHeatKernel α (t.val - s) (x - y)) ^ 2 * Real.exp (c * |y|))) s =
              (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal (In n s)) s := fun s ↦ by
            by_cases hs : s ∈ Ioo 0 t.val
            · simp_rw [indicator_of_mem hs]
              have hts : 0 < t.val - s := sub_pos.mpr hs.2
              have htsn : 0 < t.val + δseq n - s := by linarith [hδ_pos n]
              have hi1 := (integrable_lineHeatKernel_sq_mul_exp_abs hα htsn c x).const_mul
                (2 * (lam ^ 2 * C))
              have hi2 := (integrable_lineHeatKernel_sq_mul_exp_abs hα hts c x).const_mul
                (2 * (lam ^ 2 * C))
              have hIy : Integrable (fun y ↦ lam ^ 2 * C *
                  (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                    lineHeatKernel α (t.val - s) (x - y)) ^ 2 * Real.exp (c * |y|)) :=
                (hi1.add hi2).mono' (((measurable_const.mul
                  ((((measurable_lineHeatKernel α).comp
                    (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
                  ((measurable_lineHeatKernel α).comp
                    (measurable_const.prodMk
                      (measurable_const.sub measurable_id)))).pow_const 2)).mul
                  (Real.continuous_exp.measurable.comp
                    (measurable_const.mul continuous_abs.measurable))).aestronglyMeasurable)
                  (.of_forall fun y ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                    have hsq : (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                        lineHeatKernel α (t.val - s) (x - y)) ^ 2 ≤
                        2 * lineHeatKernel α (t.val + δseq n - s) (x - y) ^ 2 +
                        2 * lineHeatKernel α (t.val - s) (x - y) ^ 2 := by
                      nlinarith [sq_nonneg (lineHeatKernel α (t.val + δseq n - s) (x - y) +
                        lineHeatKernel α (t.val - s) (x - y))]
                    have := mul_le_mul_of_nonneg_left hsq
                      (by positivity : 0 ≤ lam ^ 2 * C * Real.exp (c * |y|))
                    dsimp only [Pi.add_apply]; linarith)
              rw [← ofReal_integral_eq_lintegral_ofReal hIy (.of_forall fun _ ↦ by positivity)]
            · simp_rw [indicator_of_notMem hs]; rw [lintegral_zero]
          simp_rw [hinner]
          rw [lintegral_indicator measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
      _ = ENNReal.ofReal (∫ s in Ioo 0 t.val, In n s) :=
          (ofReal_integral_eq_lintegral_ofReal hIn_int_s
            (.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)).symm
  have hof := ofReal_integral_eq_lintegral_ofReal hdiff_lp.integrable_sq
    (.of_forall fun _ ↦ sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo
    fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)).mp (hof.symm ▸ hlint)

private lemma mild_wholeLine_of_posTimeMartingale {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam C c : ℝ} (hα : 0 < α) (hT : 0 < T) (hC : 0 ≤ C) (hc : 0 ≤ c)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_meas : Measurable Z)
    (hZpos_mart : IsPosTimeSheMartingale μ ℱ T α lam (fun om ↦ restrictContinuousToPos T (Z om)))
    (hRep : ∀ (a b : ℝ) (ha : 0 < a) (_ : a ≤ b) (hb : b ≤ T) (φ : ℝ → ℝ)
      (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ),
      let H : ℝ × ℝ → Ω → ℝ := fun z om ↦
        if h : z.1 ∈ Ioc a b then
          lam * (restrictContinuousToPos T (Z om)) ⟨z.1, ha.trans h.1, h.2.trans hb⟩ z.2 * φ z.2
        else 0
      IsLinePredictableWalshIntegrand μ ℱ T H ∧
        shePosLinearMartingale α a (fun om ↦ restrictContinuousToPos T (Z om)) φ b =ᵐ[μ] J H)
    (hZ_bd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ C * Real.exp (c * |y|))
    (hZ_init : ∀ᵐ om ∂μ, Z om ⟨0, le_rfl, hT.le⟩ = z₀)
    (t : Icc (0 : ℝ) T) (ht_pos : 0 < t.val) (x : ℝ) :
    IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) ∧
    (fun om ↦ Z om t x) =ᵐ[μ]
      fun om ↦ lineHeatPropagator α t.val z₀ x + J (lineSheMildIntegrand α lam Z t x) om := by
  let δseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δseq n := fun n ↦ by dsimp only [δseq]; positivity
  have hδ_le : ∀ n, δseq n ≤ 1 := fun n ↦ by
    dsimp only [δseq]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_tend : Tendsto δseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Hn : ℕ → ℝ × ℝ → Ω → ℝ := fun n z om ↦
    if h : z.1 ∈ Ioc 0 t.val then
      lam * Z om ⟨z.1, h.1.le, h.2.trans t.property.2⟩ z.2 *
        lineHeatKernel α (t.val + δseq n - z.1) (x - z.2)
    else 0
  let H0 : ℝ × ℝ → Ω → ℝ := lineSheMildIntegrand α lam Z t x
  have hs3 : ∀ n, IsLinePredictableWalshIntegrand μ ℱ T (Hn n) ∧
      Integrable (fun om ↦ ∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) μ ∧
      (fun om ↦ (∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) -
        lineHeatPropagator α (t.val + δseq n) z₀ x) =ᵐ[μ] J (Hn n) := fun n ↦
    duhamel_wholeLine_zero_mollified hα hT hC hc hJ hZ_meas hZpos_mart hRep hZ_bd hZ_init
      t ht_pos x (δseq n) (hδ_pos n)
  have hmoll := tendsto_mollify_L1 (F := fun om ↦ Z om t) hα hC hc x
    ((continuous_eval_const t).measurable.comp hZ_meas) (hZ_bd t) hδ_pos hδ_le hδ_tend
  have hdet_tend : Tendsto (fun n ↦ lineHeatPropagator α (t.val + δseq n) z₀ x)
      atTop (𝓝 (lineHeatPropagator α t.val z₀ x)) := by
    rcases hz₀ with ⟨A, hA, b, hb, hzbd⟩
    simp_rw [lineHeatPropagator_def]
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ √((t.val + 1) / t.val) * A *
        (lineHeatKernel α (t.val + 1) (x - y) * Real.exp (b * |y|)))
      (fun n ↦ (((measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
          z₀.continuous.measurable).aestronglyMeasurable)
      ((integrable_lineHeatKernel_mul_exp_abs hα (by positivity) b x).const_mul _)
      (fun n ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
      have hK := lineHeatKernel_le_of_Icc (r := t.val + δseq n) (r₁ := t.val + 1)
        hα ht_pos (by linarith [hδ_pos n]) (by linarith [hδ_le n]) (x - y)
      calc lineHeatKernel α (t.val + δseq n) (x - y) * |z₀ y|
          ≤ (√((t.val + 1) / t.val) * lineHeatKernel α (t.val + 1) (x - y)) *
              (A * Real.exp (b * |y|)) :=
            mul_le_mul hK (hzbd y) (abs_nonneg _)
              (mul_nonneg (by positivity) (lineHeatKernel_nonneg _ _ _))
        _ = _ := by ring
    · exact ((tendsto_lineHeatKernel_r hα ht_pos (x - y)).comp
        (by simpa using tendsto_const_nhds.add hδ_tend)).mul_const (z₀ y)
  have hH0_lp : MemLp (Function.uncurry H0) 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
    (memLp_lineSheMildIntegrand hα hZ_meas hC hc hZ_bd t x).1
  have hHn_tend := mild_wholeLine_Hn_tendsto_L2 hα hC hc hZ_bd t ht_pos x hδ_pos hδ_le hδ_tend
    (fun _ _ _ ↦ rfl) (fun n ↦ (hs3 n).1.memLp) hH0_lp
  have hH0_pred : IsLinePredictableWalshIntegrand μ ℱ T H0 :=
    isLinePredictableWalshIntegrand_of_tendsto_L2 (fun n ↦ (hs3 n).1) hH0_lp hHn_tend
  have hJH_L1 : Tendsto (fun n ↦ ∫ om, |J (Hn n) om - J H0 om| ∂μ) atTop (𝓝 0) :=
    tendsto_L1_of_tendsto_L2 (fun n ↦ (hJ.isometry _ (hs3 n).1).1.sub (hJ.isometry _ hH0_pred).1)
      (hJ.tendsto_L2 (fun n ↦ (hs3 n).1) hH0_pred hHn_tend)
  have hLHS_L1 : Tendsto (fun n ↦ ∫ om,
      |((∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) -
          lineHeatPropagator α (t.val + δseq n) z₀ x) -
        (Z om t x - lineHeatPropagator α t.val z₀ x)| ∂μ) atTop (𝓝 0) := by
    have hdet0 : Tendsto (fun n ↦ |lineHeatPropagator α (t.val + δseq n) z₀ x -
        lineHeatPropagator α t.val z₀ x|) atTop (𝓝 0) := by
      simpa using (hdet_tend.sub
        (tendsto_const_nhds (x := lineHeatPropagator α t.val z₀ x))).abs
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (by simpa using hmoll.2.add hdet0)
    have hi1 : Integrable (fun om ↦
        |(∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) - Z om t x|) μ :=
      ((hmoll.1 n).sub ((hZ_bd t x).1.integrable one_le_two)).abs
    have hi2 := integrable_const (μ := μ) |lineHeatPropagator α (t.val + δseq n) z₀ x -
        lineHeatPropagator α t.val z₀ x|
    calc ∫ om, |((∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) -
            lineHeatPropagator α (t.val + δseq n) z₀ x) -
          (Z om t x - lineHeatPropagator α t.val z₀ x)| ∂μ
        ≤ ∫ om, (|(∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) - Z om t x| +
            |lineHeatPropagator α (t.val + δseq n) z₀ x - lineHeatPropagator α t.val z₀ x|) ∂μ :=
          integral_mono (((hmoll.1 n).sub (integrable_const _)).sub
            (((hZ_bd t x).1.integrable one_le_two).sub (integrable_const _))).abs
            (hi1.add hi2) fun om ↦ by
              have hs : (∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) -
                  lineHeatPropagator α (t.val + δseq n) z₀ x -
                  (Z om t x - lineHeatPropagator α t.val z₀ x) =
                  ((∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) - Z om t x) -
                  (lineHeatPropagator α (t.val + δseq n) z₀ x -
                    lineHeatPropagator α t.val z₀ x) := by
                ring
              rw [hs]; exact abs_sub _ _
      _ = (∫ om, |(∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) - Z om t x| ∂μ) +
            |lineHeatPropagator α (t.val + δseq n) z₀ x - lineHeatPropagator α t.val z₀ x| := by
          rw [integral_add hi1 hi2, integral_const, Measure.real_def, measure_univ,
            ENNReal.toReal_one, one_smul]
  have hae_mild := ae_eq_of_tendsto_L1 (fun n ↦ (hs3 n).2.2)
    (fun n ↦ (((hmoll.1 n).sub (integrable_const _)).sub
      (((hZ_bd t x).1.integrable one_le_two).sub (integrable_const _))).abs)
    (fun n ↦ (((hJ.isometry _ (hs3 n).1).1.sub (hJ.isometry _ hH0_pred).1).integrable
      one_le_two).abs)
    ((((hZ_bd t x).1.integrable one_le_two).sub (integrable_const _)).sub
      ((hJ.isometry _ hH0_pred).1.integrable one_le_two)).abs
    hLHS_L1 hJH_L1
  refine ⟨hH0_pred, hae_mild.mono fun om hp ↦ ?_⟩
  simp only [Pi.sub_apply] at hp
  dsimp only [H0] at hp
  linarith

private theorem exists_lifted_wholeLineMildShe_of_martingale
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (μ' : Measure Ω') (_ : IsProbabilityMeasure μ')
      (ℱ' : Filtration ℝ mΩ') (W : (ℝ × ℝ → ℝ) → Ω × Ω' → ℝ)
      (J : (ℝ × ℝ → Ω × Ω' → ℝ) → Ω × Ω' → ℝ)
      (Zp' : Ω × Ω' → C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
      IsLineWalshIntegralFor (μ.prod μ') (prodFiltration ℱ ℱ') T W J ∧
      IsWholeLineMildSheSolution (μ.prod μ') (prodFiltration ℱ ℱ') T J α lam z₀ Zp' ∧
      (μ.prod μ').map Zp' = μ.map Z := by
  classical
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  obtain ⟨Ω', mΩ', μ', hprob', ℱ', W, J, hJ, hRep⟩ :=
    exists_lifted_walshIntegral_of_posTimeSheMartingale hT hZ.toPosTimeSheMartingale
  let μp : Measure (Ω × Ω') := μ.prod μ'
  let ℱp : Filtration ℝ (mΩ.prod mΩ') := prodFiltration ℱ ℱ'
  let ν := posHalfLineSpaceTimeMeasure
  let Zp : Ω × Ω' → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun p ↦ Z p.1
  have hZpos_mart : IsPosTimeSheMartingale μp ℱp T α lam
      (fun p ↦ restrictContinuousToPos T (Zp p)) :=
    hZ.toPosTimeSheMartingale.prod_fst (μ' := μ') (ℱ' := ℱ')
  rcases hZ.growth with ⟨C, hC, c, hc, hZbd⟩
  have hZp_meas : Measurable Zp := hZ.measurable.comp measurable_fst
  have hZp_bd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun p : Ω × Ω' ↦ Zp p s y) 2 μp ∧
      ∫ p, (Zp p s y) ^ 2 ∂μp ≤ C * Real.exp (c * |y|) := fun s y ↦ by
    have h1 := hZbd s y
    have hmp : MeasurePreserving Prod.fst μp μ :=
      ⟨measurable_fst, by dsimp only [μp]; rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    refine ⟨h1.1.comp_measurePreserving hmp, ?_⟩
    have heq : ∫ p, (Zp p s y) ^ 2 ∂μp = ∫ om, (Z om s y) ^ 2 ∂μ := by
      rw [← hmp.map_eq, integral_map measurable_fst.aemeasurable
        (by rw [hmp.map_eq]; exact h1.1.integrable_sq.aestronglyMeasurable)]
    rw [heq]; exact h1.2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  let S : Set (Ω × Ω') := {p | Z p.1 ⟨0, h0⟩ = z₀}
  have hS_meas : MeasurableSet S :=
    (isClosed_singleton (x := z₀)).measurableSet.preimage
      (((continuous_eval_const ⟨0, h0⟩).measurable.comp hZ.measurable).comp measurable_fst)
  have hS_ae : ∀ᵐ p ∂μp, p ∈ S := Measure.quasiMeasurePreserving_fst.ae (hZ.init h0)
  let Zp' : Ω × Ω' → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
    fun p ↦ if p ∈ S then Z p.1 else ContinuousMap.const _ z₀
  have hZp'_ae : Zp' =ᵐ[μp] Zp := hS_ae.mono fun p hp ↦ by dsimp only [Zp', Zp]; rw [ite_eq_left hp]
  have hZp'_meas : Measurable Zp' := Measurable.ite hS_meas hZp_meas measurable_const
  have hZp'_map : μp.map Zp' = μ.map Z := by
    rw [Measure.map_congr hZp'_ae]
    change (μ.prod μ').map (Z ∘ Prod.fst) = μ.map Z
    rw [← Measure.map_map hZ.measurable measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hZp'_ad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      ∃ Y, Measurable[ℱp t.val] Y ∧ (fun p ↦ Zp' p t x) =ᵐ[μp] Y := fun t x ↦ by
    obtain ⟨Y, hYm, hYae⟩ := hZ.adapted t x
    refine ⟨fun p ↦ Y p.1, hYm.comp (@measurable_fst Ω Ω' (ℱ t.val) (ℱ' t.val)), ?_⟩
    exact Filter.EventuallyEq.trans
      (hZp'_ae.mono fun p hp ↦ congrArg (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f t x) hp)
      (Measure.quasiMeasurePreserving_fst.ae_eq_comp hYae)
  have hZp'_growth : HasExpGrowthBound μp T Zp' := by
    refine ⟨C, hC, c, hc, fun s y ↦ ?_⟩
    have hae_sy : (fun p ↦ Zp' p s y) =ᵐ[μp] fun p ↦ Zp p s y :=
      hZp'_ae.mono fun p hp ↦ congrArg (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f s y) hp
    refine ⟨(hZp_bd s y).1.ae_eq hae_sy.symm, ?_⟩
    rw [integral_congr_ae (hae_sy.mono fun p hp ↦ congrArg (fun r : ℝ ↦ r ^ 2) hp)]
    exact (hZp_bd s y).2
  have hZp'_init : ∀ (h0' : (0 : ℝ) ∈ Icc 0 T) (p : Ω × Ω') (x : ℝ), Zp' p ⟨0, h0'⟩ x = z₀ x :=
    fun _ p x ↦ by
      dsimp only [Zp']
      by_cases hp : p ∈ S
      · rw [ite_eq_left hp]; exact congrArg (fun f : C(ℝ, ℝ) ↦ f x) hp
      · rw [ite_eq_right hp]; rfl
  have hZp_mild : ∀ (t : Icc (0 : ℝ) T), 0 < t.val → ∀ x : ℝ,
      IsLinePredictableWalshIntegrand μp ℱp T (lineSheMildIntegrand α lam Zp t x) ∧
      (fun p ↦ Zp p t x) =ᵐ[μp]
        fun p ↦ lineHeatPropagator α t.val z₀ x + J (lineSheMildIntegrand α lam Zp t x) p :=
    fun t ht_pos x ↦
      mild_wholeLine_of_posTimeMartingale hα hT hC hc hJ hz₀ hZp_meas hZpos_mart hRep hZp_bd hS_ae
        t ht_pos x
  have hZp'_mild : ∀ (t : Icc (0 : ℝ) T), 0 < t.val → ∀ x : ℝ,
      IsLinePredictableWalshIntegrand μp ℱp T (lineSheMildIntegrand α lam Zp' t x) ∧
      (fun p ↦ Zp' p t x) =ᵐ[μp]
        fun p ↦ lineHeatPropagator α t.val z₀ x + J (lineSheMildIntegrand α lam Zp' t x) p := by
    intro t ht_pos x
    obtain ⟨hpred, hmild⟩ := hZp_mild t ht_pos x
    have hae_H : Function.uncurry (lineSheMildIntegrand α lam Zp t x) =ᵐ[ν.prod μp]
        Function.uncurry (lineSheMildIntegrand α lam Zp' t x) := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hZp'_ae] with q hq
      dsimp only [Function.uncurry]
      rw [lineSheMildIntegrand_def, lineSheMildIntegrand_def]
      by_cases h : 0 < q.1.1 ∧ q.1.1 ≤ t.val
      · rw [dite_eq_left h, dite_eq_left h, hq]
      · rw [dite_eq_right h, dite_eq_right h]
    have hpred' : IsLinePredictableWalshIntegrand μp ℱp T (lineSheMildIntegrand α lam Zp' t x) :=
      isLinePredictableWalshIntegrand_congr_ae hpred (hpred.memLp.ae_eq hae_H) hae_H
    refine ⟨hpred', ?_⟩
    filter_upwards [hZp'_ae, hmild, walshIntegral_congr_ae hJ hpred hpred' hae_H] with p hp hm hJe
    rw [hp, hm, hJe]
  exact ⟨Ω', mΩ', μ', hprob', ℱ', W, J, Zp', hJ,
    ⟨hZp'_meas, hZp'_ad, hZp'_growth, hZp'_init, hZp'_mild⟩, hZp'_map⟩

/-- **Path-law uniqueness for the whole-line Bertini–Giacomin martingale problem**: any two
whole-line SHE martingale solutions with the same sub-exponential continuous initial datum $z_0$
have the exact same path law on $C([0, T], C(\mathbb{R}))$. -/
public theorem wholeLineSheMartingale_law_unique {Ω₁ Ω₂ : Type*}
    [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂] {T α lam : ℝ}
    {μ₁ : Measure Ω₁} {ℱ₁ : Filtration ℝ mΩ₁} {Z₁ : Ω₁ → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    {μ₂ : Measure Ω₂} {ℱ₂ : Filtration ℝ mΩ₂} {Z₂ : Ω₂ → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hα : 0 < α) (hT : 0 < T) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀)
    (hZ₁ : IsWholeLineSheMartingaleSolution μ₁ ℱ₁ T α lam z₀ Z₁)
    (hZ₂ : IsWholeLineSheMartingaleSolution μ₂ ℱ₂ T α lam z₀ Z₂) :
    μ₁.map Z₁ = μ₂.map Z₂ := by
  obtain ⟨_, _, _, _, _, _, _, Zp₁', hJ₁, hm₁, hmap₁⟩ :=
    exists_lifted_wholeLineMildShe_of_martingale hα hT hz₀ hZ₁
  obtain ⟨_, _, _, _, _, _, _, Zp₂', hJ₂, hm₂, hmap₂⟩ :=
    exists_lifted_wholeLineMildShe_of_martingale hα hT hz₀ hZ₂
  rw [← hmap₁, ← hmap₂]
  exact wholeLineMildShe_law_unique hα hT hJ₁ hJ₂ hz₀ hm₁ hm₂

end WholeLineMartingaleToMild

end ProbabilityTheory
