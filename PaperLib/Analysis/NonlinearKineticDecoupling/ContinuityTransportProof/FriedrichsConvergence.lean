module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.FriedrichsLp

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# Convergence of the Continuity-Equation Friedrichs Commutator

Proves spatial $L^1(K)$ and spacetime $L^1((0, T) \times K)$ convergence to $0$ of
`contFriedrichsCommutator` as $\varepsilon_n = (n + 1)^{-1} \to 0^+$ for $b \in L^1((0, T);
W^{1, p}_{\mathrm{loc}})$ and $u \in L^\infty((0, T); L^{p'})$ across all conjugate pairs
$1 \le p, p' \le \infty$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution Distributions Gradient InnerProductSpace Topology

namespace MeasureTheory.ContinuityTransportProof

section ContCommutatorConvergence

/-- Spatial `L¹(K)` convergence of `contFriedrichsCommutator` for smooth `b` and locally
integrable `u`. -/
private lemma tendsto_setLIntegral_contFriedrichsCommutator_of_contDiff {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hb : ContDiff ℝ 1 b)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : LocallyIntegrable u volume)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    Tendsto (fun n : ℕ ↦
        ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
          b (fderiv ℝ b) u x‖ₑ)
      atTop (𝓝 0) := by
  set ρ₁ := (mollifierBump (E := EuclideanSpace ℝ (Fin d)) 1 zero_lt_one).normed volume
  have hρ₁_cont : Continuous ρ₁ := (mollifierBump 1 zero_lt_one).continuous_normed
  have hgrad_cont : Continuous (∇ ρ₁) := continuous_gradient_mollifierBump_normed 1 zero_lt_one
  have hfd_cont : Continuous (fderiv ℝ b) := hb.continuous_fderiv one_ne_zero
  set trNorm : ℝ≥0∞ := ‖TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))‖ₑ
  have hzero_int : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ w, (⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ +
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ b x) * ρ₁ w) = 0 := fun x ↦ by
    have h1 : Integrable (fun w ↦ ⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ) volume := by
      have hc : Continuous (fun w ↦ ⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ) :=
        continuous_inner.comp ((fderiv ℝ b x).continuous.prodMk hgrad_cont)
      refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun w hw ↦
          tsupport_gradient_mollifierBump_normed_subset 1 zero_lt_one
            (subset_tsupport (∇ ((mollifierBump 1 zero_lt_one).normed volume)) fun h0 ↦
              hw (by change ⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ = 0; simp [ρ₁, h0])))
    have h2 : Integrable (fun w ↦
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ b x) * ρ₁ w) volume :=
      (mollifierBump 1 zero_lt_one).integrable_normed.const_mul _
    rw [integral_add h1 h2, integral_inner_clm_gradient_mollifier (mollifierBump 1 zero_lt_one)
      (fderiv ℝ b x), integral_const_mul, (mollifierBump 1 zero_lt_one).integral_normed, mul_one,
      neg_add_cancel]
  set I₁ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    ∫ w, (u (x - mollifierScale n • w) - u x) *
      (⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ +
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ b x) * ρ₁ w)
  set I₂ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    ∫ w, u (x - mollifierScale n • w) *
      ⟪(mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w)) - fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ
  have hsplit : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n) b (fderiv ℝ b) u x =
        I₁ n x + I₂ n x := fun n x ↦ by
    rw [contFriedrichsCommutator_eq_rescaled]
    have hu_loc_w : IntegrableOn (fun w ↦ u (x - mollifierScale n • w))
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
      have hsc_ne : (-mollifierScale n) ≠ 0 := neg_ne_zero.mpr (mollifierScale_pos n).ne'
      have hmap_sub : Measure.map (fun w : EuclideanSpace ℝ (Fin d) ↦ x - mollifierScale n • w)
          (volume.restrict (closedBall 0 1)) ≤
          ENNReal.ofReal |(-mollifierScale n) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))|⁻¹ •
            volume.restrict (closedBall x (mollifierScale n)) := by
        have hcomp : (fun w : EuclideanSpace ℝ (Fin d) ↦ x - mollifierScale n • w) =
            (fun y ↦ x + y) ∘ (fun w ↦ (-mollifierScale n) • w) := funext fun w ↦ by
          simp [sub_eq_add_neg, neg_smul]
        have hadd : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ x + y) volume volume :=
          measurePreserving_add_left volume x
        have himg : (fun w : EuclideanSpace ℝ (Fin d) ↦ x - mollifierScale n • w) ⁻¹'
            closedBall x (mollifierScale n) ⊇ closedBall 0 1 := fun w hw ↦ by
          simp only [mem_preimage, mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (mollifierScale_pos n).le]
          exact mul_le_of_le_one_right (mollifierScale_pos n).le (mem_closedBall_zero_iff.mp hw)
        refine Measure.le_iff.mpr fun s hs ↦ ?_
        have hm_f : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ x - mollifierScale n • w) := by
          fun_prop
        rw [Measure.map_apply hm_f hs, Measure.restrict_apply (hm_f hs),
          smul_apply, smul_eq_mul, Measure.restrict_apply hs]
        have hsub : (fun w ↦ x - mollifierScale n • w) ⁻¹' s ∩ closedBall 0 1 ⊆
            (fun w ↦ x - mollifierScale n • w) ⁻¹' (s ∩ closedBall x (mollifierScale n)) :=
          fun w ⟨h1, h2⟩ ↦ ⟨h1, himg h2⟩
        calc volume ((fun w ↦ x - mollifierScale n • w) ⁻¹' s ∩ closedBall 0 1)
            ≤ volume ((fun w ↦ x - mollifierScale n • w) ⁻¹'
                (s ∩ closedBall x (mollifierScale n))) := measure_mono hsub
          _ = Measure.map (fun w ↦ x - mollifierScale n • w) volume
                (s ∩ closedBall x (mollifierScale n)) :=
              (Measure.map_apply hm_f (hs.inter isClosed_closedBall.measurableSet)).symm
          _ = ENNReal.ofReal |(-mollifierScale n) ^
                Module.finrank ℝ (EuclideanSpace ℝ (Fin d))|⁻¹ *
                volume (s ∩ closedBall x (mollifierScale n)) := by
              rw [hcomp, ← Measure.map_map (measurable_const_add x) (measurable_const_smul _),
                Measure.map_addHaar_smul volume hsc_ne,
                Measure.map_apply (measurable_const_add x)
                  (hs.inter isClosed_closedBall.measurableSet),
                smul_apply, smul_eq_mul, abs_inv,
                hadd.measure_preimage
                  (hs.inter isClosed_closedBall.measurableSet).nullMeasurableSet]
      have hu_ball : Integrable u (volume.restrict (closedBall x (mollifierScale n))) :=
        hu.integrableOn_isCompact (isCompact_closedBall x (mollifierScale n))
      have hu_smul : Integrable u
          (ENNReal.ofReal |(-mollifierScale n) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d))|⁻¹ •
            volume.restrict (closedBall x (mollifierScale n))) :=
        hu_ball.smul_measure ENNReal.ofReal_ne_top
      have hm_f : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ x - mollifierScale n • w) := by
        fun_prop
      exact (integrable_map_measure (hu_smul.mono_measure hmap_sub).aestronglyMeasurable
        hm_f.aemeasurable).mp (hu_smul.mono_measure hmap_sub)
    have hker1_c : Continuous (fun w ↦
        ⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ +
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ b x) * ρ₁ w) :=
      (continuous_inner.comp ((fderiv ℝ b x).continuous.prodMk hgrad_cont)).add
        (continuous_const.mul hρ₁_cont)
    have hker1_supp : Function.support (fun w ↦
        ⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ +
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ b x) * ρ₁ w) ⊆
        closedBall 0 1 := fun w hw ↦ by
      by_contra hnot
      obtain ⟨h2, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall zero_lt_one hnot
      exact hw (by change ⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ + _ * ρ₁ w = 0; simp [ρ₁, h1, h2])
    have hker2_c : Continuous (fun w ↦
        ⟪(mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w)) - fderiv ℝ b x w,
          ∇ ρ₁ w⟫_ℝ) := by
      have hb1 : Continuous
          (fun w ↦ (mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w))) := by
        have hbc := hb.continuous
        fun_prop
      exact continuous_inner.comp ((hb1.sub (fderiv ℝ b x).continuous).prodMk hgrad_cont)
    have hker2_supp : Function.support (fun w ↦
        ⟪(mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w)) - fderiv ℝ b x w,
          ∇ ρ₁ w⟫_ℝ) ⊆ closedBall 0 1 := fun w hw ↦ by
      by_contra hnot
      obtain ⟨_, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall zero_lt_one hnot
      exact hw (by change ⟪_, ∇ ρ₁ w⟫_ℝ = 0; simp [ρ₁, h1])
    have hker1 : Integrable (fun w ↦
        ⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ +
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ b x) * ρ₁ w) volume :=
      hker1_c.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) hker1_supp)
    have hmul_int : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, Continuous g →
        Function.support g ⊆ closedBall 0 1 →
        Integrable (fun w ↦ u (x - mollifierScale n • w) * g w) volume := fun {g} hgc hgs ↦ by
      obtain ⟨C, hC⟩ :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
          hgc.continuousOn
      refine (integrableOn_iff_integrable_of_support_subset (s := closedBall 0 1)
        fun w hw ↦ hgs (right_ne_zero_of_mul hw)).mp ?_
      refine (hu_loc_w.norm.const_mul (max C 0)).mono'
        (hu_loc_w.aestronglyMeasurable.mul hgc.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with w hw
      rw [norm_mul, mul_comm (max C 0)]
      exact mul_le_mul_of_nonneg_left ((hC w hw).trans (le_max_left _ _)) (norm_nonneg _)
    have hiI1 : Integrable (fun w ↦ (u (x - mollifierScale n • w) - u x) *
        (⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ +
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ b x) * ρ₁ w)) volume :=
      ((hmul_int hker1_c hker1_supp).sub (hker1.const_mul (u x))).congr
        (ae_of_all _ fun w ↦ by simp only [Pi.sub_apply]; ring)
    have hiI2 : Integrable (fun w ↦ u (x - mollifierScale n • w) *
        ⟪(mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w)) - fderiv ℝ b x w,
          ∇ ρ₁ w⟫_ℝ) volume := hmul_int hker2_c hker2_supp
    have hsub0 : ∫ w, u x * (⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ +
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ b x) * ρ₁ w) = 0 := by
      rw [integral_const_mul, hzero_int x, mul_zero]
    have hsum : I₁ n x + I₂ n x = (I₁ n x + I₂ n x) +
        ∫ w, u x * (⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ +
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ b x) * ρ₁ w) := by
      rw [hsub0, add_zero]
    rw [hsum, ← integral_add hiI1 hiI2,
      ← integral_add (show Integrable (fun w ↦ _ + _) volume from hiI1.add hiI2)
        (hker1.const_mul (u x))]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp only [inner_sub_left]; ring)
  have hlim1 : Tendsto (fun n ↦ ∫⁻ x in K, ‖I₁ n x‖ₑ) atTop (𝓝 0) := by
    obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hfd_cont.continuousOn
    set B := max B₀ 0; have hB_nonneg : 0 ≤ B := le_max_right _ _
    set Ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun w ↦ ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ + trNorm * ‖ρ₁ w‖ₑ
    have hΨ1_meas : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) :=
      continuous_eNorm.measurable.mul hgrad_cont.measurable.eNorm
    have hΨ_meas : Measurable Ψ := hΨ1_meas.add (measurable_const.mul hρ₁_cont.measurable.eNorm)
    have hΨ_int : ∫⁻ w, Ψ w ≠ ⊤ := by
      rw [lintegral_add_left hΨ1_meas, lintegral_const_mul _ hρ₁_cont.measurable.eNorm,
        lintegral_enorm_mollifierBump_one, mul_one]
      dsimp only [trNorm]
      rw [lintegral_commutatorConst_eq]
      exact ENNReal.ofReal_ne_top
    set uK : EuclideanSpace ℝ (Fin d) → ℝ := (cthickening 1 K).indicator u
    have huK_int : Integrable uK volume :=
      (integrable_indicator_iff isClosed_cthickening.measurableSet).mpr
        (hu.integrableOn_isCompact hK.cthickening)
    have huK_mem : MemLp uK 1 volume := memLp_one_iff_integrable.mpr huK_int
    have hI1_le : ∀ n : ℕ,
        ∫⁻ x in K, ‖I₁ n x‖ₑ ≤
          ENNReal.ofReal B * ∫⁻ w, Ψ w *
            ∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ := fun n ↦ by
      have hpt1 : ∀ x ∈ K,
          ‖I₁ n x‖ₑ ≤ ENNReal.ofReal B *
            ∫⁻ w, ‖u (x - mollifierScale n • w) - u x‖ₑ * Ψ w := fun x hx ↦ by
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun w ↦ ?_
        rw [eNorm_mul, mul_left_comm]; gcongr
        have hBx : ‖fderiv ℝ b x‖ ≤ B := (hB₀ x hx).trans (le_max_left _ _)
        refine (eNorm_add_le _ _).trans ?_; rw [mul_add]; refine add_le_add ?_ ?_
        · rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul (norm_nonneg w), ← ENNReal.ofReal_mul hB_nonneg]
          refine ENNReal.ofReal_mono ((norm_inner_le_norm _ _).trans ?_)
          exact (mul_le_mul_of_nonneg_right (((fderiv ℝ b x).le_opNorm w).trans
            (mul_le_mul_of_nonneg_right hBx (norm_nonneg w))) (norm_nonneg _)).trans_eq
              (mul_assoc _ _ _)
        · rw [eNorm_mul, ← mul_assoc]; gcongr
          dsimp only [trNorm]
          rw [← TauCeti.traceCLM_apply, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_mul hB_nonneg]
          refine ENNReal.ofReal_mono
            (((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))).le_opNorm _).trans ?_)
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hBx (norm_nonneg _)
      have hm_prod : AEMeasurable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ‖u (q.1 - mollifierScale n • q.2) - u q.1‖ₑ * Ψ q.2)
          ((volume.restrict K).prod volume) :=
        ((hu.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_fst_sub_smul (mollifierScale n) K)).sub
          (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_fst_restrict K))).eNorm.mul
          (hΨ_meas.comp measurable_snd).aemeasurable
      calc ∫⁻ x in K, ‖I₁ n x‖ₑ
          ≤ ∫⁻ x in K, ENNReal.ofReal B *
              ∫⁻ w, ‖u (x - mollifierScale n • w) - u x‖ₑ * Ψ w :=
            setLIntegral_mono_ae' hK.measurableSet (ae_of_all _ hpt1)
        _ = ENNReal.ofReal B * ∫⁻ x in K,
              ∫⁻ w, ‖u (x - mollifierScale n • w) - u x‖ₑ * Ψ w :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal B * ∫⁻ w,
              ∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ * Ψ w := by
            rw [lintegral_lintegral_swap hm_prod]
        _ = ENNReal.ofReal B * ∫⁻ w,
              Ψ w * ∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ := by
            congr 1; refine lintegral_congr fun w ↦ ?_
            have hΨw : Ψ w ≠ ⊤ := ENNReal.add_ne_top.mpr
              ⟨ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top,
                ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top⟩
            rw [lintegral_mul_const' _ _ hΨw, mul_comm]
    have hdom_tendsto : Tendsto (fun n ↦
        ∫⁻ w, Ψ w * ∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ) atTop (𝓝 0) := by
      set g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        fun n w ↦ Ψ w * ∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ
      set M1 : ℝ≥0∞ := 2 * ∫⁻ y in cthickening 1 K, ‖u y‖ₑ
      have hM1_fin : M1 ≠ ⊤ :=
        ENNReal.mul_ne_top (by simp) (hu.integrableOn_isCompact hK.cthickening).2.ne
      set dom : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w ↦ Ψ w * M1
      have hdom_fin : ∫⁻ w, dom w ≠ ⊤ := by
        rw [lintegral_mul_const _ hΨ_meas]
        exact ENNReal.mul_ne_top hΨ_int hM1_fin
      have hle_dom : ∀ n, ∀ᵐ w ∂volume, g n w ≤ dom w := fun n ↦ ae_of_all _ fun w ↦ by
        by_cases hw : ‖w‖ ≤ 1
        · dsimp only [g, dom, M1]; gcongr
          have hεw : ‖mollifierScale n • w‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mollifierScale_pos n).le]
            nlinarith [mollifierScale_le_one n, norm_nonneg w]
          have htri : ∀ x, ‖u (x - mollifierScale n • w) - u x‖ₑ ≤
              ‖u (x - mollifierScale n • w)‖ₑ + ‖u x‖ₑ := fun x ↦ eNorm_sub_le
          have htr_le : ∫⁻ x in K, ‖u (x - mollifierScale n • w)‖ₑ ≤
              ∫⁻ y in cthickening 1 K, ‖u y‖ₑ := by
            have h1 := eLpNorm_comp_sub_le_cthickening (K := K) (r := 1) hεw 1
              hu.aestronglyMeasurable
            have hm1 : AEStronglyMeasurable (fun x ↦ u (x - mollifierScale n • w))
                (volume.restrict K) :=
              hu.aestronglyMeasurable.comp_quasiMeasurePreserving
                (quasiMeasurePreserving_sub_right_restrict (mollifierScale n • w) K)
            rwa [eLpNorm_one_eq_lintegral_eNorm hm1,
              eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable.restrict] at h1
          have hid_le : ∫⁻ x in K, ‖u x‖ₑ ≤ ∫⁻ y in cthickening 1 K, ‖u y‖ₑ :=
            lintegral_mono_set (self_subset_cthickening K)
          calc ∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ
              ≤ ∫⁻ x in K, (‖u (x - mollifierScale n • w)‖ₑ + ‖u x‖ₑ) := lintegral_mono htri
            _ = (∫⁻ x in K, ‖u (x - mollifierScale n • w)‖ₑ) + ∫⁻ x in K, ‖u x‖ₑ :=
                lintegral_add_left' (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
                  (quasiMeasurePreserving_sub_right_restrict (mollifierScale n • w) K)).eNorm _
            _ ≤ (∫⁻ y in cthickening 1 K, ‖u y‖ₑ) + ∫⁻ y in cthickening 1 K, ‖u y‖ₑ :=
                add_le_add htr_le hid_le
            _ = 2 * ∫⁻ y in cthickening 1 K, ‖u y‖ₑ := (two_mul _).symm
        · obtain ⟨h2, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall zero_lt_one
            (by simpa [mem_closedBall_zero_iff] using hw)
          simp [g, Ψ, ρ₁, h1, h2]
      have hpt_lim : ∀ᵐ w ∂volume, Tendsto (fun n ↦ g n w) atTop (𝓝 0) :=
        ae_of_all _ fun w ↦ by
          by_cases hw : ‖w‖ ≤ 1
          · have htrans : Tendsto (fun n ↦ eLpNorm (fun x ↦
                uK (x + -(mollifierScale n • w)) - uK x) 1 volume) atTop (𝓝 0) :=
              (huK_mem.tendsto_eLpNorm_comp_add_sub ENNReal.one_ne_top).comp
                (by simpa using (tendsto_mollifierScale.smul_const w).neg)
            have hinner_lim : Tendsto (fun n ↦
                ∫⁻ x in K, ‖u (x - mollifierScale n • w) - u x‖ₑ) atTop (𝓝 0) := by
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htrans
                (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
              have hmem_sub : ∀ x ∈ K, x - mollifierScale n • w ∈ cthickening 1 K := fun x hx ↦ by
                refine mem_cthickening_of_dist_le _ x 1 _ hx ?_
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
                  abs_of_nonneg (mollifierScale_pos n).le]
                nlinarith [mollifierScale_le_one n, norm_nonneg w]
              have hle_eq : ∀ x ∈ K,
                  ‖u (x - mollifierScale n • w) - u x‖ₑ =
                    ‖uK (x + -(mollifierScale n • w)) - uK x‖ₑ := fun x hx ↦ by
                simp only [uK, ← sub_eq_add_neg, Set.indicator_of_mem (hmem_sub x hx),
                  Set.indicator_of_mem (self_subset_cthickening K hx)]
              rw [setLIntegral_congr_fun hK.measurableSet hle_eq]
              refine (setLIntegral_le_lintegral _ _).trans ?_
              have hmeas_diff : AEStronglyMeasurable
                  (fun x ↦ uK (x + -(mollifierScale n • w)) - uK x) volume :=
                (huK_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
                  (measurePreserving_add_right volume _).quasiMeasurePreserving).sub
                  huK_mem.aestronglyMeasurable
              rw [eLpNorm_one_eq_lintegral_eNorm hmeas_diff]
            have hΨw_fin : Ψ w ≠ ⊤ := ENNReal.add_ne_top.mpr
              ⟨ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top,
                ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top⟩
            simpa [g] using ENNReal.Tendsto.const_mul hinner_lim (Or.inr hΨw_fin)
          · obtain ⟨h2, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall zero_lt_one
              (by simpa [mem_closedBall_zero_iff] using hw)
            simp [g, Ψ, ρ₁, h1, h2]
      have hg_aemeas : ∀ n, AEMeasurable (g n) volume := fun n ↦ by
        have hm_prod : AEMeasurable
            (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              ‖u (q.1 - mollifierScale n • q.2) - u q.1‖ₑ)
            ((volume.restrict K).prod volume) :=
          ((hu.aestronglyMeasurable.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_fst_sub_smul (mollifierScale n) K)).sub
            (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
              (quasiMeasurePreserving_fst_restrict K))).eNorm
        exact hΨ_meas.aemeasurable.mul hm_prod.lintegral_prod_left'
      simpa using
        tendsto_lintegral_of_dominated_convergence' dom hg_aemeas hle_dom hdom_fin hpt_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hdom_tendsto (Or.inr ENNReal.ofReal_ne_top))
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall hI1_le)
  have hlim2 : Tendsto (fun n ↦ ∫⁻ x in K, ‖I₂ n x‖ₑ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]; intro η hη
    set uInt : ℝ≥0∞ := ∫⁻ y in cthickening 1 K, ‖u y‖ₑ
    have huInt_fin : uInt ≠ ⊤ := (hu.integrableOn_isCompact hK.cthickening).2.ne
    set cConst := contCommutatorConst d
    set M := (uInt.toReal + 1) * (cConst + 1)
    have hM_pos : 0 < M := by
      have := contCommutatorConst_nonneg d
      positivity
    set δ : ℝ := min 1 (if η = ⊤ then 1 else η.toReal / M)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by
      split_ifs with htop
      · exact zero_lt_one
      · exact div_pos (ENNReal.toReal_pos hη.ne' htop) hM_pos)
    have huc : UniformContinuousOn (fderiv ℝ b) (cthickening 1 K) :=
      hK.cthickening.uniformContinuousOn_of_continuous hfd_cont.continuousOn
    obtain ⟨r, hr, huc_r⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ_pos
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_mollifierScale.eventually (gt_mem_nhds hr))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hrn : mollifierScale n < r := hN n hn
    have hpt2 : ∀ x ∈ K, ‖I₂ n x‖ₑ ≤
        ENNReal.ofReal δ * ∫⁻ w, ‖u (x - mollifierScale n • w)‖ₑ * (‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) :=
      fun x hxK ↦ by
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun w ↦ ?_
        by_cases hw1 : ‖w‖ ≤ 1
        · have hx_in : x ∈ cthickening 1 K := self_subset_cthickening K hxK
          have hclose : ∀ s ∈ Icc (0 : ℝ) 1,
              ‖fderiv ℝ b (x - (1 - s) • (mollifierScale n • w)) - fderiv ℝ b x‖ ≤ δ := by
            intro s hs
            have hnorm_step : ‖(1 - s) • (mollifierScale n • w)‖ =
                (1 - s) * (mollifierScale n * ‖w‖) := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2), norm_smul,
                Real.norm_eq_abs, abs_of_nonneg (mollifierScale_pos n).le]
            have hdist : dist (x - (1 - s) • (mollifierScale n • w)) x < r := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm_step]
              have hsw : mollifierScale n * ‖w‖ ≤ mollifierScale n :=
                mul_le_of_le_one_right (mollifierScale_pos n).le hw1
              exact (show (1 - s) * (mollifierScale n * ‖w‖) ≤ mollifierScale n by
                nlinarith [hs.1, hs.2, mollifierScale_pos n]).trans_lt hrn
            have hmem_s : x - (1 - s) • (mollifierScale n • w) ∈ cthickening 1 K := by
              refine mem_cthickening_of_dist_le _ x 1 _ hxK ?_
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm_step]
              have hsw : mollifierScale n * ‖w‖ ≤ 1 := by
                nlinarith [mollifierScale_pos n, mollifierScale_le_one n, norm_nonneg w]
              nlinarith [hs.1, hs.2, mollifierScale_pos n, norm_nonneg w]
            simpa [dist_eq_norm] using (huc_r _ hmem_s _ hx_in hdist).le
          have hdq : ‖(mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w)) -
              fderiv ℝ b x w‖ ≤ δ * ‖w‖ := by
            set ε := mollifierScale n; have hε : 0 < ε := mollifierScale_pos n
            set γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x - (1 - s) • (ε • w)
            have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (ε • w) s := fun s ↦ by
              simpa [γ] using
                (((hasDerivAt_id s).const_sub 1).smul_const (ε • w)).const_sub x
            have hcont_int : Continuous (fun s : ℝ ↦ fderiv ℝ b (γ s) (ε • w)) :=
              (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (ε • w)).continuous.comp
                (hfd_cont.comp (continuous_const.sub ((continuous_const.sub continuous_id).smul
                  continuous_const)))
            have hcont_w : Continuous (fun s : ℝ ↦ fderiv ℝ b (γ s) w) :=
              (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) w).continuous.comp
                (hfd_cont.comp (continuous_const.sub ((continuous_const.sub continuous_id).smul
                  continuous_const)))
            have hftc : ∫ s in (0 : ℝ)..1, fderiv ℝ b (γ s) (ε • w) = b x - b (x - ε • w) := by
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun s _ ↦ (hb.differentiable one_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s
                  (hγ_deriv s)) (hcont_int.intervalIntegrable 0 1)]
              simp [γ]
            have hsub_eq : ε⁻¹ • (b x - b (x - ε • w)) - fderiv ℝ b x w =
                ∫ s in Icc (0 : ℝ) 1, (fderiv ℝ b (γ s) - fderiv ℝ b x) w := by
              have h1 : ε⁻¹ • (b x - b (x - ε • w)) =
                  ∫ s in Icc (0 : ℝ) 1, fderiv ℝ b (γ s) w := by
                rw [← hftc, intervalIntegral.integral_of_le zero_le_one,
                  ← integral_Icc_eq_integral_Ioc, ← integral_smul]
                exact integral_congr_ae (ae_of_all _ fun s ↦ by
                  dsimp only; rw [← map_smul, smul_smul, inv_mul_cancel₀ hε.ne', one_smul])
              have h2 : fderiv ℝ b x w = ∫ _ in Icc (0 : ℝ) 1, fderiv ℝ b x w := by
                simp [Measure.real, Real.volume_Icc]
              rw [h1, h2, ← integral_sub hcont_w.integrableOn_Icc
                (integrableOn_const measure_Icc_lt_top.ne)]; rfl
            rw [hsub_eq]
            refine (norm_integral_le_of_norm_le (integrableOn_const (C := δ * ‖w‖)
              measure_Icc_lt_top.ne) ?_).trans_eq (by simp [Measure.real, Real.volume_Icc])
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact ((fderiv ℝ b (γ s) - fderiv ℝ b x).le_opNorm w).trans
              (mul_le_mul_of_nonneg_right (hclose s hs) (norm_nonneg w))
          rw [eNorm_mul]
          calc ‖u (x - mollifierScale n • w)‖ₑ *
                ‖⟪(mollifierScale n)⁻¹ • (b x - b (x - mollifierScale n • w)) -
                    fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ‖ₑ
              ≤ ‖u (x - mollifierScale n • w)‖ₑ * (ENNReal.ofReal δ * (‖w‖ₑ * ‖∇ ρ₁ w‖ₑ)) := by
                gcongr
                rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
                  ← ENNReal.ofReal_mul (norm_nonneg w), ← ENNReal.ofReal_mul hδ_pos.le]
                refine ENNReal.ofReal_mono ((norm_inner_le_norm _ _).trans ?_)
                exact (mul_le_mul_of_nonneg_right hdq (norm_nonneg _)).trans_eq
                  (mul_assoc _ _ _)
            _ = ENNReal.ofReal δ *
                  (‖u (x - mollifierScale n • w)‖ₑ * (‖w‖ₑ * ‖∇ ρ₁ w‖ₑ)) := by ring
        · obtain ⟨_, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall zero_lt_one
            (by simpa [mem_closedBall_zero_iff] using hw1)
          simp [ρ₁, h1]
    have hm_prod : AEMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖u (q.1 - mollifierScale n • q.2)‖ₑ * (‖q.2‖ₑ * ‖∇ ρ₁ q.2‖ₑ))
        ((volume.restrict K).prod volume) :=
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_fst_sub_smul (mollifierScale n) K)).eNorm.mul
        ((continuous_snd.measurable.eNorm.mul
          (hgrad_cont.comp continuous_snd).measurable.eNorm).aemeasurable)
    have hsw : ∀ w : EuclideanSpace ℝ (Fin d),
        (∫⁻ x in K, ‖u (x - mollifierScale n • w)‖ₑ * (‖w‖ₑ * ‖∇ ρ₁ w‖ₑ)) ≤
          uInt * (‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) := fun w ↦ by
      by_cases hw1 : ‖w‖ ≤ 1
      · rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)]
        gcongr
        have hεw : ‖mollifierScale n • w‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mollifierScale_pos n).le]
          nlinarith [mollifierScale_le_one n, norm_nonneg w]
        have h1 := eLpNorm_comp_sub_le_cthickening (K := K) (r := 1) hεw 1
          hu.aestronglyMeasurable
        have hm1 : AEStronglyMeasurable (fun x ↦ u (x - mollifierScale n • w))
            (volume.restrict K) :=
          hu.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_right_restrict (mollifierScale n • w) K)
        rwa [eLpNorm_one_eq_lintegral_eNorm hm1,
          eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable.restrict] at h1
      · obtain ⟨_, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall zero_lt_one
          (by simpa [mem_closedBall_zero_iff] using hw1)
        simp [ρ₁, h1]
    have hbound : ∫⁻ x in K, ‖I₂ n x‖ₑ ≤
        ENNReal.ofReal δ * uInt * ENNReal.ofReal cConst := by
      calc ∫⁻ x in K, ‖I₂ n x‖ₑ
          ≤ ∫⁻ x in K, ENNReal.ofReal δ *
              ∫⁻ w, ‖u (x - mollifierScale n • w)‖ₑ * (‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) :=
            setLIntegral_mono_ae' hK.measurableSet (ae_of_all _ hpt2)
        _ = ENNReal.ofReal δ * ∫⁻ x in K,
              ∫⁻ w, ‖u (x - mollifierScale n • w)‖ₑ * (‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal δ * ∫⁻ w,
              ∫⁻ x in K, ‖u (x - mollifierScale n • w)‖ₑ * (‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) := by
            rw [lintegral_lintegral_swap hm_prod]
        _ ≤ ENNReal.ofReal δ * ∫⁻ w, uInt * (‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) :=
            mul_le_mul_right (lintegral_mono hsw) _
        _ = ENNReal.ofReal δ * (uInt * ∫⁻ w, ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) := by
            rw [lintegral_const_mul' _ _ huInt_fin]
        _ ≤ ENNReal.ofReal δ * (uInt * ((∫⁻ w, ‖w‖ₑ * ‖∇ ρ₁ w‖ₑ) + trNorm)) := by
            gcongr; exact le_self_add
        _ = ENNReal.ofReal δ * uInt * ENNReal.ofReal cConst := by
            dsimp only [trNorm, cConst]; rw [lintegral_commutatorConst_eq, mul_assoc]
    refine hbound.trans ?_
    by_cases htop : η = ⊤
    · rw [htop]; exact le_top
    · rw [← ENNReal.ofReal_toReal huInt_fin, ← ENNReal.ofReal_mul hδ_pos.le,
        ← ENNReal.ofReal_mul (mul_nonneg hδ_pos.le ENNReal.toReal_nonneg),
        ← ENNReal.ofReal_toReal htop]
      refine ENNReal.ofReal_le_ofReal ?_
      have hδ_le : δ ≤ η.toReal / M := by
        simp [δ, htop]
      have hC_nn := contCommutatorConst_nonneg d
      have hprod_le : uInt.toReal * cConst ≤ M := by
        dsimp only [M, cConst]; nlinarith [ENNReal.toReal_nonneg (a := uInt)]
      calc δ * uInt.toReal * cConst
          = δ * (uInt.toReal * cConst) := by ring
        _ ≤ (η.toReal / M) * M := mul_le_mul hδ_le hprod_le (by positivity) (by positivity)
        _ = η.toReal := div_mul_cancel₀ _ hM_pos.ne'
  have hmeas_I1 : ∀ n, AEMeasurable (fun x ↦ ‖I₁ n x‖ₑ) (volume.restrict K) := fun n ↦ by
    set u' := hu.aestronglyMeasurable.mk u
    have hae_x : I₁ n =ᵐ[volume.restrict K] fun x ↦
        ∫ w, (u' (x - mollifierScale n • w) - u' x) *
          (⟪fderiv ℝ b x w, ∇ ρ₁ w⟫_ℝ +
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ b x) * ρ₁ w) := by
      filter_upwards [ae_restrict_of_ae hu.aestronglyMeasurable.ae_eq_mk] with x hx
      refine integral_congr_ae ?_
      filter_upwards [(quasiMeasurePreserving_sub_smul_left (mollifierScale_pos n) x).ae
        hu.aestronglyMeasurable.ae_eq_mk] with w hw
      rw [hx, hw]
    refine (AEStronglyMeasurable.congr ?_ hae_x.symm).eNorm
    have hsm : StronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u' (q.1 - mollifierScale n • q.2) - u' q.1) *
            (⟪fderiv ℝ b q.1 q.2, ∇ ρ₁ q.2⟫_ℝ +
              LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ b q.1) * ρ₁ q.2)) := by
      have hm1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          q.1 - mollifierScale n • q.2) := by
        fun_prop
      have h1 : StronglyMeasurable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            u' (q.1 - mollifierScale n • q.2)) :=
        hu.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable hm1
      have h2 : StronglyMeasurable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ u' q.1) :=
        hu.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_fst
      have h3 : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ⟪fderiv ℝ b q.1 q.2, ∇ ρ₁ q.2⟫_ℝ) :=
        continuous_inner.comp (((hfd_cont.comp continuous_fst).clm_apply continuous_snd).prodMk
          (hgrad_cont.comp continuous_snd))
      have h4 : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ b q.1) * ρ₁ q.2) := by
        simp_rw [← TauCeti.traceCLM_apply]
        exact ((TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp
          (hfd_cont.comp continuous_fst)).mul (hρ₁_cont.comp continuous_snd)
      exact (h1.sub h2).mul (h3.add h4).stronglyMeasurable
    exact hsm.integral_prod_right'.aestronglyMeasurable
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlim1.add hlim2) (Eventually.of_forall fun _ ↦ zero_le)
    (Eventually.of_forall fun n ↦ ?_)
  calc ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
          b (fderiv ℝ b) u x‖ₑ
      ≤ ∫⁻ x in K, (‖I₁ n x‖ₑ + ‖I₂ n x‖ₑ) :=
        lintegral_mono fun x ↦ by rw [hsplit n x]; exact eNorm_add_le _ _
    _ = (∫⁻ x in K, ‖I₁ n x‖ₑ) + ∫⁻ x in K, ‖I₂ n x‖ₑ := lintegral_add_left' (hmeas_I1 n) _

/-- Spatial `L¹(K)` convergence of `contFriedrichsCommutator` for `b ∈ W^{1,p}_loc` and
`u ∈ L^{p'}` with conjugate exponents `(p, p')`. -/
lemma tendsto_setLIntegral_contFriedrichsCommutator {d : ℕ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) b Db)
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      eLpNorm b p (volume.restrict K) < ⊤)
    (hDb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      eLpNorm Db p (volume.restrict K) < ⊤)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u p' volume)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    Tendsto (fun n : ℕ ↦
        ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
          b Db u x‖ₑ)
      atTop (𝓝 0) := by
  have hp1 : 1 ≤ p := hpp'.one_le
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp'1 : 1 ≤ p' := hpp'.symm.one_le
  have hu_loc : LocallyIntegrable u volume := hu.locallyIntegrable hp'1
  have hb_loc : LocallyIntegrable b volume := locallyIntegrableOn_univ.mp hb.locallyIntegrableOn
  have hDb_loc : LocallyIntegrable Db volume :=
    locallyIntegrableOn_univ.mp hb.locallyIntegrableOn_deriv
  have : ENNReal.HolderTriple p' p 1 :=
    ⟨by simpa [add_comm] using hpp'.inv_add_inv_eq_one⟩
  set cConst := contCommutatorConst d
  have hint_pt : ∀ (n : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (Dg : EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      MemLp v p' volume →
      (∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
        eLpNorm g p (volume.restrict L) < ⊤) →
      ∀ x : EuclideanSpace ℝ (Fin d),
        Integrable (fun y ↦ v y *
          (⟪g x - g y, ∇ ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed
              volume) (x - y)⟫_ℝ +
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg x) *
              (mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed volume (x - y)))
          volume := fun n v g Dg hv hg_lp x ↦ by
    set ρ := (mollifierBump (E := EuclideanSpace ℝ (Fin d))
      (mollifierScale n) (mollifierScale_pos n)).normed volume
    set L : Set (EuclideanSpace ℝ (Fin d)) := closedBall x (mollifierScale n)
    have hL : IsCompact L := isCompact_closedBall x (mollifierScale n)
    have hsupp : Function.support (fun y ↦ v y *
        (⟪g x - g y, ∇ ρ (x - y)⟫_ℝ +
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg x) * ρ (x - y))) ⊆ L := fun y hy ↦ by
      by_contra hnot
      have hnot0 : x - y ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (mollifierScale n) := by
        simpa [L, mem_closedBall, dist_eq_norm, norm_sub_rev] using hnot
      obtain ⟨h2, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall
        (mollifierScale_pos n) hnot0
      exact hy (by simp [ρ, h1, h2])
    refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
    have hρ_c : Continuous (fun y ↦ ρ (x - y)) :=
      (mollifierBump _ _).continuous_normed.comp (continuous_const.sub continuous_id)
    have hgr_c : Continuous (fun y ↦ ∇ ρ (x - y)) :=
      (continuous_gradient_mollifierBump_normed _ _).comp (continuous_const.sub continuous_id)
    obtain ⟨Cρ, hCρ⟩ := hL.exists_bound_of_continuousOn hρ_c.continuousOn
    obtain ⟨Cg, hCg⟩ := hL.exists_bound_of_continuousOn hgr_c.continuousOn
    have hvL : MemLp v p' (volume.restrict L) := hv.restrict L
    have hgL : MemLp g p (volume.restrict L) :=
      (memLp_iff_eLpNorm_of_ne_zero hp0).mpr (hg_lp L hL)
    have hgx_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ g x) p (volume.restrict L) := by
      have : IsFiniteMeasure (volume.restrict L) := ⟨by simpa using hL.measure_lt_top⟩
      exact memLp_const (g x)
    have hdiff_mem : MemLp (fun y ↦ g x - g y) p (volume.restrict L) := hgx_mem.sub hgL
    have hv_diff_int : IntegrableOn (fun y ↦ ‖v y‖ * ‖g x - g y‖) L volume := by
      have hm : AEStronglyMeasurable (fun y ↦ ‖v y‖ * ‖g x - g y‖) (volume.restrict L) :=
        hvL.aestronglyMeasurable.norm.mul hdiff_mem.aestronglyMeasurable.norm
      have hH := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun a b ↦ ‖a‖ * ‖b‖) 1
        (μ := volume.restrict L) (p := p') (q := p) (r := 1)
        (fun _ _ ↦ hm) hvL.aestronglyMeasurable hdiff_mem.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, one_mul])
      refine ⟨hm, ?_⟩
      rw [HasFiniteIntegral, ← eLpNorm_one_eq_lintegral_eNorm hm]
      exact (by simpa using hH : eLpNorm _ 1 _ ≤ _).trans_lt
        (ENNReal.mul_lt_top hvL.eLpNorm_lt_top hdiff_mem.eLpNorm_lt_top)
    have hv_intL : IntegrableOn (fun y ↦ ‖v y‖) L volume :=
      ((hv.locallyIntegrable hp'1).integrableOn_isCompact hL).norm
    have hdom : IntegrableOn (fun y ↦
        max Cg 0 * (‖v y‖ * ‖g x - g y‖) +
          (‖LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg x)‖ * max Cρ 0) * ‖v y‖)
        L volume :=
      (hv_diff_int.const_mul _).add (hv_intL.const_mul _)
    refine hdom.mono' (hvL.aestronglyMeasurable.mul
      ((continuous_inner.comp_aestronglyMeasurable
        (hdiff_mem.aestronglyMeasurable.prodMk hgr_c.aestronglyMeasurable)).add
        (aestronglyMeasurable_const.mul hρ_c.aestronglyMeasurable))) ?_
    filter_upwards [ae_restrict_mem hL.measurableSet] with y hy
    rw [norm_mul]
    have htr : ‖⟪g x - g y, ∇ ρ (x - y)⟫_ℝ +
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg x) * ρ (x - y)‖ ≤
        max Cg 0 * ‖g x - g y‖ +
          ‖LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg x)‖ * max Cρ 0 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_inner_le_norm _ _).trans (by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right ((hCg y hy).trans (le_max_left _ _)) (norm_nonneg _))
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hCρ y hy).trans (le_max_left _ _)) (norm_nonneg _)
    calc ‖v y‖ * ‖⟪g x - g y, ∇ ρ (x - y)⟫_ℝ +
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg x) * ρ (x - y)‖
        ≤ ‖v y‖ * (max Cg 0 * ‖g x - g y‖ +
            ‖LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg x)‖ * max Cρ 0) :=
          mul_le_mul_of_nonneg_left htr (norm_nonneg _)
      _ = max Cg 0 * (‖v y‖ * ‖g x - g y‖) +
            (‖LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg x)‖ * max Cρ 0) * ‖v y‖ := by ring
  have hmeas_comm : ∀ (n : ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (Dg : EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
      AEStronglyMeasurable v volume → AEStronglyMeasurable g volume →
      AEStronglyMeasurable Dg volume →
      AEMeasurable (fun x ↦
        ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n) g Dg v x‖ₑ)
        (volume.restrict K) := fun n v g Dg hv hg hDg ↦ by
    set v' := hv.mk v; set g' := hg.mk g; set Dg' := hDg.mk Dg
    have hae_x :
        contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n) g Dg v =ᵐ[
          volume.restrict K]
        contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n) g' Dg' v' := by
      filter_upwards [ae_restrict_of_ae hg.ae_eq_mk,
        ae_restrict_of_ae hDg.ae_eq_mk] with x hxg hxD
      refine integral_congr_ae ?_
      filter_upwards [hv.ae_eq_mk, hg.ae_eq_mk] with y hyv hyg
      rw [hxg, hxD, hyv, hyg]
    refine (AEStronglyMeasurable.congr ?_ hae_x.symm).eNorm
    have hsm : StronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v' q.2 * (⟪g' q.1 - g' q.2,
              ∇ ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed volume)
                (q.1 - q.2)⟫_ℝ +
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg' q.1) *
              (mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed volume
                (q.1 - q.2))) := by
      have hc_sub : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          q.1 - q.2) := continuous_fst.sub continuous_snd
      have h1 : StronglyMeasurable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ v' q.2) :=
        hv.stronglyMeasurable_mk.comp_measurable measurable_snd
      have h2 : StronglyMeasurable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g' q.1 - g' q.2) :=
        (hg.stronglyMeasurable_mk.comp_measurable measurable_fst).sub
          (hg.stronglyMeasurable_mk.comp_measurable measurable_snd)
      have h3 := (continuous_gradient_mollifierBump_normed (μ := volume)
        (mollifierScale n) (mollifierScale_pos n)).comp hc_sub
      have h4 : StronglyMeasurable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg' q.1)) := by
        simp_rw [← TauCeti.traceCLM_apply]
        exact (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_stronglyMeasurable
          (hDg.stronglyMeasurable_mk.comp_measurable measurable_fst)
      have h5 := ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).continuous_normed
        (μ := volume)).comp hc_sub
      exact h1.mul ((continuous_inner.comp_stronglyMeasurable
        (h2.prodMk h3.stronglyMeasurable)).add (h4.mul h5.stronglyMeasurable))
    exact hsm.integral_prod_right'.aestronglyMeasurable
  by_cases hptop : p = ⊤
  · have hp'1_eq : p' = 1 := by
      have hinv := hpp'.inv_add_inv_eq_one
      rw [hptop, ENNReal.inv_top, zero_add, ENNReal.inv_eq_one] at hinv
      exact hinv
    subst hptop hp'1_eq
    have hDb_lt : eLpNorm Db ⊤ (volume.restrict (cthickening 2 K)) < ⊤ := hDb_lp _ hK.cthickening
    set u_m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m x ↦
      max (-(m : ℝ)) (min (m : ℝ) (u x))
    have hu_m_meas : ∀ m, AEStronglyMeasurable (u_m m) volume := fun m ↦
      aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hu.aestronglyMeasurable)
    have hu_m_le : ∀ m x, ‖u_m m x‖ ≤ (m : ℝ) := fun m x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _,
        max_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) (min_le_left _ _)⟩
    have hu_m_bound : ∀ m x, ‖u_m m x‖ ≤ ‖u x‖ := fun m x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      constructor
      · refine le_max_iff.mpr ?_
        by_cases h1 : -(m : ℝ) ≤ -|u x|
        · exact Or.inr (le_min (by linarith [abs_nonneg (u x)]) (neg_abs_le (u x)))
        · exact Or.inl (le_of_not_ge h1)
      · exact max_le (by linarith [abs_nonneg (u x)])
          ((min_le_right _ _).trans (le_abs_self (u x)))
    have hu_m_memLp : ∀ m, MemLp (u_m m) 1 volume := fun m ↦
      hu.mono (hu_m_meas m) (ae_of_all _ fun x ↦ hu_m_bound m x)
    have hu_m_top : ∀ m, MemLp (u_m m) ⊤ volume := fun m ↦
      memLp_top_of_bound (hu_m_meas m) m (ae_of_all _ (hu_m_le m))
    have hlim_um : Tendsto (fun m ↦ eLpNorm (u - u_m m) 1 volume) atTop (𝓝 0) := by
      have heq : ∀ m, eLpNorm (u - u_m m) 1 volume = ∫⁻ x, ‖u x - u_m m x‖ₑ := fun m ↦
        eLpNorm_one_eq_lintegral_eNorm (hu.aestronglyMeasurable.sub (hu_m_meas m))
      simp_rw [heq]
      have hdom_fin : ∫⁻ x, (2 : ℝ≥0∞) * ‖u x‖ₑ ≠ ⊤ := by
        rw [lintegral_const_mul' _ _ (by simp)]
        refine ENNReal.mul_ne_top (by simp) ?_
        rw [← eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable]
        exact hu.eLpNorm_lt_top.ne
      have hlim_d := tendsto_lintegral_of_dominated_convergence' (fun x ↦ (2 : ℝ≥0∞) * ‖u x‖ₑ)
        (F := fun m x ↦ ‖u x - u_m m x‖ₑ) (f := fun _ ↦ 0)
        (fun m ↦ (hu.aestronglyMeasurable.sub (hu_m_meas m)).eNorm)
        (fun m ↦ ae_of_all _ fun x ↦ by
          calc ‖u x - u_m m x‖ₑ ≤ ‖u x‖ₑ + ‖u_m m x‖ₑ := eNorm_sub_le
            _ ≤ ‖u x‖ₑ + ‖u x‖ₑ := add_le_add le_rfl (by
                rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_mono (hu_m_bound m x))
            _ = 2 * ‖u x‖ₑ := (two_mul _).symm)
        hdom_fin
        (ae_of_all _ fun x ↦ by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop (Nat.ceil |u x|)] with m hm
          have hle : |u x| ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
          have h1 : u_m m x = u x := by
            dsimp only [u_m]
            rw [min_eq_right (le_abs_self (u x) |>.trans hle),
              max_eq_right (by linarith [(abs_le.mp hle).1])]
          simp [h1])
      simpa using hlim_d
    have hlim_bounded : ∀ m : ℕ, Tendsto (fun n ↦
        ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
          b Db (u_m m) x‖ₑ) atTop (𝓝 0) := fun m ↦ by
      set φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
        ContDiffBump.shrinking zero_lt_one
      have hφ : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) :=
        ContDiffBump.tendsto_rOut_shrinking zero_lt_one
      set b_k : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun k ↦ (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b
      set Db_k : ℕ → EuclideanSpace ℝ (Fin d) →
          (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
        fun k ↦ (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Db
      have hbk_eq : ∀ k, b_k k =
          b ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ k).normed volume :=
        fun k ↦ (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)).symm
      have hDbk_eq : ∀ k, Db_k k =
          Db ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ k).normed volume :=
        fun k ↦ (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)).symm
      have hbk_cd : ∀ k, ContDiff ℝ 1 (b_k k) := fun k ↦
        hbk_eq k ▸ (φ k).hasCompactSupport_normed.contDiff_convolution_right _ hb_loc
          ((φ k).contDiff_normed (n := 1))
      have hbk_fd : ∀ k, fderiv ℝ (b_k k) = Db_k k := fun k ↦ funext fun x ↦ by
        rw [hbk_eq k, hDbk_eq k]
        exact hb.fderiv_convolution_right hb_loc hDb_loc _ (φ k).contDiff_normed
          (φ k).hasCompactSupport_normed x fun _ _ ↦ trivial
      have hbk_wf : ∀ k, TauCeti.HasWeakFDerivOn volume
          (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (b_k k) (Db_k k) := fun k ↦ by
        rw [← hbk_fd k]
        exact TauCeti.hasWeakFDerivOn_of_differentiableOn
          (((hbk_cd k).continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
          fun x _ ↦ (hbk_cd k).differentiable one_ne_zero x
      rw [ENNReal.tendsto_atTop_zero]; intro η hη
      by_cases hηtop : η = ⊤
      · exact ⟨0, fun _ _ ↦ hηtop ▸ le_top⟩
      have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by simp)
      have hlim_Db := TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ hDb_loc
        (hK.cthickening (r := 2))
      have hConst_ne : ENNReal.ofReal cConst * eLpNorm (u_m m) ⊤ volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hu_m_top m).eLpNorm_lt_top.ne
      have hlim_err : Tendsto (fun k ↦
          ENNReal.ofReal cConst * eLpNorm (u_m m) ⊤ volume *
            ∫⁻ y in cthickening 2 K, ‖Db_k k y - Db y‖ₑ) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul hlim_Db (Or.inr hConst_ne)
      obtain ⟨k, hk⟩ := (hlim_err.eventually (gt_mem_nhds hη2)).exists
      have hsm_lim := tendsto_setLIntegral_contFriedrichsCommutator_of_contDiff
        (hbk_cd k) ((hu_m_memLp m).locallyIntegrable le_rfl) hK
      rw [hbk_fd k] at hsm_lim
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hsm_lim.eventually (gt_mem_nhds hη2))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hDbk_loc : LocallyIntegrable (Db_k k) volume :=
        hbk_fd k ▸ ((hbk_cd k).continuous_fderiv one_ne_zero).locallyIntegrable
      have hint_um : ∀ (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (Dg : EuclideanSpace ℝ (Fin d) →
            (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))),
          LocallyIntegrable g volume → LocallyIntegrable Dg volume →
          ∀ x : EuclideanSpace ℝ (Fin d),
            Integrable (fun y ↦ u_m m y *
              (⟪g x - g y, ∇ ((mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed
                  volume) (x - y)⟫_ℝ +
                LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg x) *
                  (mollifierBump (mollifierScale n) (mollifierScale_pos n)).normed
                    volume (x - y)))
              volume := fun g Dg hg hDg x ↦ by
        set ρ := (mollifierBump (E := EuclideanSpace ℝ (Fin d))
          (mollifierScale n) (mollifierScale_pos n)).normed volume
        set L : Set (EuclideanSpace ℝ (Fin d)) := closedBall x (mollifierScale n)
        have hL : IsCompact L := isCompact_closedBall x (mollifierScale n)
        have hsupp : Function.support (fun y ↦ u_m m y *
            (⟪g x - g y, ∇ ρ (x - y)⟫_ℝ +
              LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg x) * ρ (x - y))) ⊆ L :=
          fun y hy ↦ by
            by_contra hnot
            have hnot0 :
                x - y ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (mollifierScale n) := by
              simpa [L, mem_closedBall, dist_eq_norm, norm_sub_rev] using hnot
            obtain ⟨h2, h1⟩ := mollifierBump_normed_eq_zero_of_notMem_closedBall
              (mollifierScale_pos n) hnot0
            exact hy (by simp [ρ, h1, h2])
        refine (integrableOn_iff_integrable_of_support_subset hsupp).mp ?_
        have hρ_c : Continuous (fun y ↦ ρ (x - y)) :=
          (mollifierBump _ _).continuous_normed.comp (continuous_const.sub continuous_id)
        have hgr_c : Continuous (fun y ↦ ∇ ρ (x - y)) :=
          (continuous_gradient_mollifierBump_normed _ _).comp (continuous_const.sub continuous_id)
        obtain ⟨Cρ, hCρ⟩ := hL.exists_bound_of_continuousOn hρ_c.continuousOn
        obtain ⟨Cg, hCg⟩ := hL.exists_bound_of_continuousOn hgr_c.continuousOn
        have hg_int : IntegrableOn (fun y ↦ ‖g x - g y‖) L volume :=
          ((integrableOn_const hL.measure_lt_top.ne).sub (hg.integrableOn_isCompact hL)).norm
        have hdom : IntegrableOn (fun y ↦
            (m : ℝ) * (max Cg 0 * ‖g x - g y‖ +
              ‖LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Dg x)‖ * max Cρ 0)) L volume :=
          ((hg_int.const_mul _).add (integrableOn_const hL.measure_lt_top.ne)).const_mul _
        refine hdom.mono' ((hu_m_meas m).restrict.mul
          ((continuous_inner.comp_aestronglyMeasurable
            ((aestronglyMeasurable_const.sub hg.aestronglyMeasurable.restrict).prodMk
              hgr_c.aestronglyMeasurable)).add
            (aestronglyMeasurable_const.mul hρ_c.aestronglyMeasurable))) ?_
        filter_upwards [ae_restrict_mem hL.measurableSet] with y hy
        rw [norm_mul]
        refine mul_le_mul (hu_m_le m y) ?_ (norm_nonneg _) (Nat.cast_nonneg m)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_inner_le_norm _ _).trans (by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right ((hCg y hy).trans (le_max_left _ _)) (norm_nonneg _))
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((hCρ y hy).trans (le_max_left _ _)) (norm_nonneg _)
      have hsplit_k : ∀ x : EuclideanSpace ℝ (Fin d),
          contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n) b Db (u_m m) x =
            contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              (b_k k) (Db_k k) (u_m m) x +
            contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              (b - b_k k) (Db - Db_k k) (u_m m) x := fun x ↦ by
        simp only [contFriedrichsCommutator_apply]
        rw [← integral_add
          (hint_um (b_k k) (Db_k k) (hbk_cd k).continuous.locallyIntegrable hDbk_loc x)
          (hint_um (b - b_k k) (Db - Db_k k)
            (hb_loc.sub (hbk_cd k).continuous.locallyIntegrable) (hDb_loc.sub hDbk_loc) x)]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by
          simp only [Pi.sub_apply, ContinuousLinearMap.toLinearMap_sub, map_sub, inner_sub_left]
          ring)
      have h1 := setLIntegral_enorm_contFriedrichsCommutator_le
        (show (1 : ℝ≥0∞).HolderConjugate ⊤ from ⟨by simp⟩)
        (hb.sub (hbk_wf k)) (hu_m_meas m) hK (mollifierScale_pos n) (mollifierScale_le_one n)
      have hDb_diff_eq : eLpNorm (Db - Db_k k) 1 (volume.restrict (cthickening 2 K)) =
          ∫⁻ y in cthickening 2 K, ‖Db_k k y - Db y‖ₑ := by
        rw [eLpNorm_one_eq_lintegral_eNorm
          ((hDb_loc.aestronglyMeasurable.sub hDbk_loc.aestronglyMeasurable).restrict)]
        exact lintegral_congr fun y ↦ eNorm_sub_rev (Db y) (Db_k k y)
      have h1' : ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
          (b - b_k k) (Db - Db_k k) (u_m m) x‖ₑ ≤ η / 2 := by
        rw [hDb_diff_eq] at h1
        exact h1.trans hk.le
      have h2' : ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
          (b_k k) (Db_k k) (u_m m) x‖ₑ ≤ η / 2 := (hN n hn).le
      calc ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              b Db (u_m m) x‖ₑ
          ≤ ∫⁻ x in K, (‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
                (b_k k) (Db_k k) (u_m m) x‖ₑ +
              ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
                (b - b_k k) (Db - Db_k k) (u_m m) x‖ₑ) :=
            lintegral_mono fun x ↦ by rw [hsplit_k x]; exact eNorm_add_le _ _
        _ = (∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
                (b_k k) (Db_k k) (u_m m) x‖ₑ) +
              ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
                (b - b_k k) (Db - Db_k k) (u_m m) x‖ₑ :=
            lintegral_add_left' (hmeas_comm n (u_m m) (b_k k) (Db_k k) (hu_m_meas m)
              (hbk_cd k).continuous.aestronglyMeasurable hDbk_loc.aestronglyMeasurable) _
        _ ≤ η / 2 + η / 2 := add_le_add h2' h1'
        _ = η := ENNReal.add_halves η
    rw [ENNReal.tendsto_atTop_zero]; intro η hη
    by_cases hηtop : η = ⊤
    · exact ⟨0, fun _ _ ↦ hηtop ▸ le_top⟩
    have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by simp)
    have hlim_err : Tendsto (fun m ↦
        (ENNReal.ofReal cConst * eLpNorm Db ⊤ (volume.restrict (cthickening 2 K))) *
          eLpNorm (u - u_m m) 1 volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hlim_um
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDb_lt.ne))
    obtain ⟨m, hm⟩ := (hlim_err.eventually (gt_mem_nhds hη2)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlim_bounded m).eventually (gt_mem_nhds hη2))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsplit_u : ∀ x : EuclideanSpace ℝ (Fin d),
        contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n) b Db u x =
          contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n) b Db (u_m m) x +
          contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n) b Db
            (u - u_m m) x := fun x ↦ by
      simp only [contFriedrichsCommutator_apply]
      rw [← integral_add (hint_pt n (u_m m) b Db (hu_m_memLp m) hb_lp x)
        (hint_pt n (u - u_m m) b Db (hu.sub (hu_m_memLp m)) hb_lp x)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [Pi.sub_apply]; ring)
    have h1 := setLIntegral_enorm_contFriedrichsCommutator_le hpp' hb
      (hu.aestronglyMeasurable.sub (hu_m_meas m)) hK
      (mollifierScale_pos n) (mollifierScale_le_one n)
    have h1_rew : ENNReal.ofReal cConst * eLpNorm (u - u_m m) 1 volume *
        eLpNorm Db ⊤ (volume.restrict (cthickening 2 K)) =
        (ENNReal.ofReal cConst * eLpNorm Db ⊤ (volume.restrict (cthickening 2 K))) *
          eLpNorm (u - u_m m) 1 volume := by ring
    have h1' : ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
        b Db (u - u_m m) x‖ₑ ≤ η / 2 :=
      h1.trans (h1_rew.le.trans hm.le)
    have h2' : ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
        b Db (u_m m) x‖ₑ ≤ η / 2 := (hN n hn).le
    calc ∫⁻ x in K,
            ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n) b Db u x‖ₑ
        ≤ ∫⁻ x in K, (‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              b Db (u_m m) x‖ₑ +
            ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              b Db (u - u_m m) x‖ₑ) :=
          lintegral_mono fun x ↦ by rw [hsplit_u x]; exact eNorm_add_le _ _
      _ = (∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              b Db (u_m m) x‖ₑ) +
            ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              b Db (u - u_m m) x‖ₑ :=
          lintegral_add_left' (hmeas_comm n (u_m m) b Db (hu_m_meas m)
            hb_loc.aestronglyMeasurable hDb_loc.aestronglyMeasurable) _
      _ ≤ η / 2 + η / 2 := add_le_add h2' h1'
      _ = η := ENNReal.add_halves η
  · have : Fact (1 ≤ p) := ⟨hp1⟩
    set φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
      ContDiffBump.shrinking zero_lt_one
    have hφ : Tendsto (fun m ↦ (φ m).rOut) atTop (𝓝 0) :=
      ContDiffBump.tendsto_rOut_shrinking zero_lt_one
    have hφ_le : ∀ m : ℕ, (φ m).rOut ≤ 1 := fun m ↦ by
      rw [ContDiffBump.rOut_shrinking]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    set b_m : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun m ↦ (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] b
    set Db_m : ℕ → EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun m ↦ (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Db
    have hbm_eq : ∀ m, b_m m =
        b ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ m).normed volume :=
      fun m ↦ (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)).symm
    have hDbm_eq : ∀ m, Db_m m =
        Db ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ m).normed volume :=
      fun m ↦ (convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)).symm
    have hbm_cd : ∀ m, ContDiff ℝ 1 (b_m m) := fun m ↦
      hbm_eq m ▸ (φ m).hasCompactSupport_normed.contDiff_convolution_right _ hb_loc
        ((φ m).contDiff_normed (n := 1))
    have hbm_fd : ∀ m, fderiv ℝ (b_m m) = Db_m m := fun m ↦ funext fun x ↦ by
      rw [hbm_eq m, hDbm_eq m]
      exact hb.fderiv_convolution_right hb_loc hDb_loc _ (φ m).contDiff_normed
        (φ m).hasCompactSupport_normed x fun _ _ ↦ trivial
    have hbm_wf : ∀ m, TauCeti.HasWeakFDerivOn volume
        (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (b_m m) (Db_m m) := fun m ↦ by
      rw [← hbm_fd m]
      exact TauCeti.hasWeakFDerivOn_of_differentiableOn
        (((hbm_cd m).continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
        fun x _ ↦ (hbm_cd m).differentiable one_ne_zero x
    set Db3 := (cthickening 3 K).indicator Db
    have hDb3_mem : MemLp Db3 p volume := by
      rw [memLp_iff_eLpNorm_of_ne_zero hp0, eLpNorm_indicator_eq_eLpNorm_restrict
        (isClosed_cthickening (δ := 3) (E := K)).measurableSet.nullMeasurableSet]
      exact hDb_lp _ hK.cthickening
    have hDb_conv_lim : Tendsto (fun m ↦
        eLpNorm (Db - Db_m m) p (volume.restrict (cthickening 2 K))) atTop (𝓝 0) := by
      have hglob := TauCeti.tendsto_eLpNorm_normed_convolution_sub hptop hφ hDb3_mem
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hglob
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun m ↦ ?_)
      have hagree : ∀ x ∈ cthickening 2 K,
          Db x - Db_m m x =
            Db3 x - ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Db3) x :=
        fun x hx ↦ by
          have hx3 : x ∈ cthickening 3 K :=
            cthickening_mono (by norm_num : (2 : ℝ) ≤ 3) K hx
          rw [show Db3 x = Db x from Set.indicator_of_mem hx3 Db]
          congr 1
          simp only [Db_m, convolution_def, ContinuousLinearMap.lsmul_apply]
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          by_cases ht : t ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (φ m).rOut
          · have hmem : x - t ∈ cthickening 3 K := by
              have hsub3 : cthickening 1 (cthickening 2 K) ⊆ cthickening 3 K := by
                have h := cthickening_cthickening_subset (ε := 1) (δ := 2)
                  (by norm_num) (by norm_num) K
                rwa [show (1 : ℝ) + 2 = 3 by norm_num] at h
              refine hsub3 (mem_cthickening_of_dist_le (x - t) x 1 (cthickening 2 K) hx ?_)
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact (mem_closedBall_zero_iff.mp ht).trans (hφ_le m)
            simp [Db3, Set.indicator_of_mem hmem]
          · have h0 : (φ m).normed volume t = 0 := by
              have hts : tsupport ((φ m).normed (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
                  closedBall 0 (φ m).rOut := by
                simpa using (φ m).tsupport_normed_eq (μ := volume)
              exact image_eq_zero_of_notMem_tsupport (hts ▸ ht)
            dsimp only
            rw [h0, zero_smul, zero_smul]
      have heq : eLpNorm (Db - Db_m m) p (volume.restrict (cthickening 2 K)) =
          eLpNorm (fun x ↦
              ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Db3) x - Db3 x)
            p (volume.restrict (cthickening 2 K)) := by
        rw [← eLpNorm_neg]
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem isClosed_cthickening.measurableSet] with x hx
        simp only [Pi.sub_apply, Pi.neg_apply, hagree x hx, neg_sub]
      rw [heq]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    rw [ENNReal.tendsto_atTop_zero]; intro η hη
    by_cases hηtop : η = ⊤
    · exact ⟨0, fun _ _ ↦ hηtop ▸ le_top⟩
    have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' (by simp)
    have hConst_ne : ENNReal.ofReal cConst * eLpNorm u p' volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.eLpNorm_lt_top.ne
    have hlim_err : Tendsto (fun m ↦
        ENNReal.ofReal cConst * eLpNorm u p' volume *
          eLpNorm (Db - Db_m m) p (volume.restrict (cthickening 2 K))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hDb_conv_lim (Or.inr hConst_ne)
    obtain ⟨m, hm⟩ := (hlim_err.eventually (gt_mem_nhds hη2)).exists
    have hsm_lim := tendsto_setLIntegral_contFriedrichsCommutator_of_contDiff
      (hbm_cd m) hu_loc hK
    rw [hbm_fd m] at hsm_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsm_lim.eventually (gt_mem_nhds hη2))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hDbm_loc : LocallyIntegrable (Db_m m) volume :=
      hbm_fd m ▸ ((hbm_cd m).continuous_fderiv one_ne_zero).locallyIntegrable
    have hbm_lp : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
        eLpNorm (b_m m) p (volume.restrict L) < ⊤ := fun L hL ↦ by
      have : IsFiniteMeasure (volume.restrict L) := ⟨by simpa using hL.measure_lt_top⟩
      obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (hbm_cd m).continuous.continuousOn
      exact ((memLp_top_of_bound (hbm_cd m).continuous.aestronglyMeasurable C
        ((ae_restrict_mem hL.measurableSet).mono hC)).mono_exponent le_top).eLpNorm_lt_top
    have hdiff_lp : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
        eLpNorm (b - b_m m) p (volume.restrict L) < ⊤ := fun L hL ↦
      (((memLp_iff_eLpNorm_of_ne_zero hp0).mpr (hb_lp L hL)).sub
        ((memLp_iff_eLpNorm_of_ne_zero hp0).mpr (hbm_lp L hL))).eLpNorm_lt_top
    have hsplit_m : ∀ x : EuclideanSpace ℝ (Fin d),
        contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n) b Db u x =
          contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
            (b_m m) (Db_m m) u x +
          contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
            (b - b_m m) (Db - Db_m m) u x := fun x ↦ by
      simp only [contFriedrichsCommutator_apply]
      rw [← integral_add (hint_pt n u (b_m m) (Db_m m) hu hbm_lp x)
        (hint_pt n u (b - b_m m) (Db - Db_m m) hu hdiff_lp x)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        simp only [Pi.sub_apply, ContinuousLinearMap.toLinearMap_sub, map_sub, inner_sub_left]
        ring)
    have h1 := setLIntegral_enorm_contFriedrichsCommutator_le hpp'
      (hb.sub (hbm_wf m)) hu.aestronglyMeasurable hK
      (mollifierScale_pos n) (mollifierScale_le_one n)
    have h1' : ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
        (b - b_m m) (Db - Db_m m) u x‖ₑ ≤ η / 2 := h1.trans hm.le
    have h2' : ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
        (b_m m) (Db_m m) u x‖ₑ ≤ η / 2 := (hN n hn).le
    calc ∫⁻ x in K,
            ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n) b Db u x‖ₑ
        ≤ ∫⁻ x in K, (‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              (b_m m) (Db_m m) u x‖ₑ +
            ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              (b - b_m m) (Db - Db_m m) u x‖ₑ) :=
          lintegral_mono fun x ↦ by rw [hsplit_m x]; exact eNorm_add_le _ _
      _ = (∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              (b_m m) (Db_m m) u x‖ₑ) +
            ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
              (b - b_m m) (Db - Db_m m) u x‖ₑ :=
          lintegral_add_left' (hmeas_comm n u (b_m m) (Db_m m) hu.aestronglyMeasurable
            (hbm_cd m).continuous.aestronglyMeasurable hDbm_loc.aestronglyMeasurable) _
      _ ≤ η / 2 + η / 2 := add_le_add h2' h1'
      _ = η := ENNReal.add_halves η

/-- Joint spacetime strong measurability of `contFriedrichsCommutator`. -/
lemma stronglyMeasurable_contFriedrichsCommutator_spacetime {d : ℕ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hu_meas : Measurable (Function.uncurry u))
    (ε : ℝ) (hε : 0 < ε) :
    StronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      contFriedrichsCommutator ε hε (b q.1) (Db q.1) (u q.1) q.2) := by
  have hsm : StronglyMeasurable
      (fun r : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        u r.1.1 r.2 * (⟪b r.1.1 r.1.2 - b r.1.1 r.2,
            ∇ ((mollifierBump ε hε).normed volume) (r.1.2 - r.2)⟫_ℝ +
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db r.1.1 r.1.2) *
            (mollifierBump ε hε).normed volume (r.1.2 - r.2))) := by
    have hm_t2 : Measurable
        (fun r : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ (r.1.1, r.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hc_sub : Continuous
        (fun r : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ r.1.2 - r.2) :=
      (continuous_snd.comp continuous_fst).sub continuous_snd
    have h1 := (hu_meas.comp hm_t2).stronglyMeasurable
    have h2 := ((hb_meas.comp measurable_fst).sub (hb_meas.comp hm_t2)).stronglyMeasurable
    have h3 := ((continuous_gradient_mollifierBump_normed (μ := volume) ε hε).comp
      hc_sub).stronglyMeasurable
    have h4 : StronglyMeasurable
        (fun r : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Db r.1.1 r.1.2)) := by
      simp_rw [← TauCeti.traceCLM_apply]
      exact (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_stronglyMeasurable
        (hDb_meas.comp measurable_fst).stronglyMeasurable
    have h5 := (((mollifierBump ε hε).continuous_normed (μ := volume)).comp
      hc_sub).stronglyMeasurable
    exact h1.mul ((continuous_inner.comp_stronglyMeasurable (h2.prodMk h3)).add (h4.mul h5))
  exact hsm.integral_prod_right'

/-- Spacetime `L¹((0, T) × K)` integrability of `contFriedrichsCommutator` for `0 < ε ≤ 1`. -/
lemma integrableOn_contFriedrichsCommutator_spacetime {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hbwf : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (b t) (Db t))
    (hDb_lp : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict L) < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        contFriedrichsCommutator ε hε (b q.1) (Db q.1) (u q.1) q.2)
      (Set.Ioo 0 T ×ˢ K) volume := by
  obtain ⟨M, hM0, hMt⟩ := hu_bound
  have hsm := stronglyMeasurable_contFriedrichsCommutator_spacetime hb_meas hDb_meas hu_meas ε hε
  set cConst := contCommutatorConst d
  rw [IntegrableOn, volume_prod_restrict_Ioo_compact]
  refine ⟨hsm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hsm.aestronglyMeasurable.eNorm]
  have hbound : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∫⁻ x in K, ‖contFriedrichsCommutator ε hε (b t) (Db t) (u t) x‖ₑ ≤
        (ENNReal.ofReal cConst * ENNReal.ofReal M) *
          eLpNorm (Db t) p (volume.restrict (cthickening 2 K)) := by
    filter_upwards [hbwf, hMt] with t htw htu
    have h1 := setLIntegral_enorm_contFriedrichsCommutator_le hpp' htw
      (hu_meas.comp (measurable_prodMk_left (x := t))).aestronglyMeasurable hK hε hε1
    refine h1.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left htu _) _
  have hDb_fin : ∫⁻ t in Set.Ioo 0 T,
      eLpNorm (Db t) p (volume.restrict (cthickening 2 K)) < ⊤ :=
    hDb_lp (cthickening 2 K) hK.cthickening
  calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖contFriedrichsCommutator ε hε (b t) (Db t) (u t) x‖ₑ
      ≤ ∫⁻ t in Set.Ioo 0 T, (ENNReal.ofReal cConst * ENNReal.ofReal M) *
            eLpNorm (Db t) p (volume.restrict (cthickening 2 K)) := lintegral_mono_ae hbound
    _ = (ENNReal.ofReal cConst * ENNReal.ofReal M) *
          ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict (cthickening 2 K)) :=
        lintegral_const_mul _ (measurable_eLpNorm_of_measurable p hDb_meas)
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        hDb_fin

/-- **Spacetime $L^p \times L^{p'}$ Continuity Friedrichs Commutator Lemma**:
`contFriedrichsCommutator` converges to `0` in `L¹((0, T) × K)` as `ε_n = (n + 1)⁻¹ → 0⁺`. -/
lemma tendsto_integral_norm_contFriedrichsCommutator_spacetime {d : ℕ} {T : ℝ} {p p' : ℝ≥0∞}
    (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_meas : Measurable (Function.uncurry b))
    (hDb_meas : Measurable (Function.uncurry Db))
    (hbwf : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (b t) (Db t))
    (hb_lp_int : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict L) < ⊤)
    (hDb_lp_int : ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (Db t) p (volume.restrict L) < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    Tendsto (fun n : ℕ ↦
        ∫ q in Set.Ioo 0 T ×ˢ K,
          ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
            (b q.1) (Db q.1) (u q.1) q.2‖)
      atTop (𝓝 0) := by
  obtain ⟨M, hM0, hMt⟩ :=
    ae_slice_memLp_and_eLpNorm_le (zero_lt_one.trans_le hpp'.symm.one_le).ne' hu_bound
  set cConst := contCommutatorConst d
  have hb_lp_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
        eLpNorm (b t) p (volume.restrict L) < ⊤ := by
    have hall : ∀ k : ℕ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        eLpNorm (b t) p (volume.restrict (closedBall 0 (k + 1 : ℝ))) < ⊤ := fun k ↦
      ae_eLpNorm_lt_top_of_lintegral_lt_top p hb_meas
        (hb_lp_int _ (isCompact_closedBall 0 (k + 1)))
    refine (ae_all_iff.mpr hall).mono fun t ht L hL ↦ ?_
    obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
    obtain ⟨k, hk⟩ := exists_nat_gt R
    have hsub : L ⊆ closedBall 0 (k + 1 : ℝ) :=
      hR.trans (closedBall_subset_closedBall (by linarith))
    exact (eLpNorm_mono_measure (b t) (Measure.restrict_mono hsub le_rfl)).trans_lt (ht k)
  have hDb_lp_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∀ L : Set (EuclideanSpace ℝ (Fin d)), IsCompact L →
        eLpNorm (Db t) p (volume.restrict L) < ⊤ := by
    have hall : ∀ k : ℕ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        eLpNorm (Db t) p (volume.restrict (closedBall 0 (k + 1 : ℝ))) < ⊤ := fun k ↦
      ae_eLpNorm_lt_top_of_lintegral_lt_top p hDb_meas
        (hDb_lp_int _ (isCompact_closedBall 0 (k + 1)))
    refine (ae_all_iff.mpr hall).mono fun t ht L hL ↦ ?_
    obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
    obtain ⟨k, hk⟩ := exists_nat_gt R
    have hsub : L ⊆ closedBall 0 (k + 1 : ℝ) :=
      hR.trans (closedBall_subset_closedBall (by linarith))
    exact (eLpNorm_mono_measure (Db t) (Measure.restrict_mono hsub le_rfl)).trans_lt (ht k)
  set F : ℕ → ℝ → ℝ≥0∞ := fun n t ↦
    ∫⁻ x in K, ‖contFriedrichsCommutator (mollifierScale n) (mollifierScale_pos n)
      (b t) (Db t) (u t) x‖ₑ
  set G : ℝ → ℝ≥0∞ := fun t ↦
    (ENNReal.ofReal cConst * ENNReal.ofReal M) *
      eLpNorm (Db t) p (volume.restrict (cthickening 2 K))
  have hF_meas : ∀ n, AEMeasurable (F n) (volume.restrict (Set.Ioo 0 T)) := fun n ↦ by
    have hsm := stronglyMeasurable_contFriedrichsCommutator_spacetime hb_meas hDb_meas hu_meas
      (mollifierScale n) (mollifierScale_pos n)
    exact (hsm.measurable.eNorm.lintegral_prod_right' (ν := volume.restrict K)).aemeasurable
  have hF_le : ∀ n, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), F n t ≤ G t := fun n ↦ by
    filter_upwards [hbwf, hMt] with t htw ⟨_, htu⟩
    have h1 := setLIntegral_enorm_contFriedrichsCommutator_le hpp' htw
      (hu_meas.comp (measurable_prodMk_left (x := t))).aestronglyMeasurable hK
      (mollifierScale_pos n) (mollifierScale_le_one n)
    refine h1.trans ?_
    dsimp only [G, cConst]
    exact mul_le_mul_left (mul_le_mul_right htu _) _
  have hG_fin : ∫⁻ t in Set.Ioo 0 T, G t ≠ ⊤ := by
    rw [lintegral_const_mul _ (measurable_eLpNorm_of_measurable p hDb_meas)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (hDb_lp_int (cthickening 2 K) hK.cthickening).ne
  have hF_lim : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), Tendsto (fun n ↦ F n t) atTop (𝓝 0) := by
    filter_upwards [hbwf, hb_lp_ae, hDb_lp_ae, hMt] with t htw htb htDb ⟨htu, _⟩
    exact tendsto_setLIntegral_contFriedrichsCommutator hpp' htw htb htDb htu hK
  have hlint_lim : Tendsto (fun n ↦ ∫⁻ t in Set.Ioo 0 T, F n t) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence' G hF_meas hF_le hG_fin hF_lim
  have hreal_lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlint_lim
  simp only [ENNReal.toReal_zero, Function.comp_def] at hreal_lim
  refine hreal_lim.congr fun n ↦ ?_
  have hint := integrableOn_contFriedrichsCommutator_spacetime hpp' hb_meas hDb_meas hbwf
    hDb_lp_int hu_meas ⟨M, hM0, hMt.mono fun _ h ↦ h.2⟩ hK
    (mollifierScale_pos n) (mollifierScale_le_one n)
  rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]; congr 1
  rw [IntegrableOn, volume_prod_restrict_Ioo_compact] at hint
  rw [volume_prod_restrict_Ioo_compact]
  exact (lintegral_prod _ hint.aestronglyMeasurable.eNorm).symm

end ContCommutatorConvergence

end MeasureTheory.ContinuityTransportProof
