/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Spectral.TitchmarshWeyl.WeylDisks

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Limit-Point Criteria, Holomorphy, and Riccati Equation

Establishes sufficient limit-point criteria at $\\pm\\infty$ (the Reed–Simon comparison criterion,
quadratic lower bounds, semiboundedness, and $L^\\infty(\\mathbb{R})$ potentials), holomorphy of the
Titchmarsh–Weyl $m$-functions $m_\\pm(x_0, \\lambda)$ on $\\mathbb{C} \\setminus \\mathbb{R}$, and
the logarithmic-derivative identity and Riccati differential and integral equations in $x_0$.

## Main declarations

* `TitchmarshWeyl.isLimitPointPos_of_bound_below_pos_deriv`,
  `TitchmarshWeyl.isLimitPointNeg_of_bound_below_neg_deriv`: Reed–Simon limit-point criteria at
  $+\\infty$ and $-\\infty$ for potentials bounded below by $-M(x)$ with $\\int M^{-1/2} = \\infty$
  and $|M'| / M^{3/2}$ bounded.
* `TitchmarshWeyl.isLimitPointPos_of_quad_lower_bound`,
  `TitchmarshWeyl.isLimitPointNeg_of_quad_lower_bound`,
  `TitchmarshWeyl.isLimitPointPos_of_bddBelow_on`,
  `TitchmarshWeyl.isLimitPointNeg_of_bddBelow_on`,
  `TitchmarshWeyl.isLimitPointPos_of_memLp_top`,
  `TitchmarshWeyl.isLimitPointNeg_of_memLp_top`: quadratic lower-bound ($V(x) \\ge -k x^2$),
  semibounded, and $L^\\infty(\\mathbb{R})$ limit-point corollaries.
* `TitchmarshWeyl.tendstoLocallyUniformlyOn_dirichletM_weylMPlus`,
  `TitchmarshWeyl.differentiableOn_weylMPlus`, `TitchmarshWeyl.differentiableOn_weylMMinus`:
  locally uniform convergence of finite-interval Dirichlet $m$-functions and holomorphy of
  $m_\\pm(x_0, \\cdot)$ on $\\mathbb{C} \\setminus \\mathbb{R}$ in the limit-point case.
* `TitchmarshWeyl.weylSolPlus_ne_zero`, `TitchmarshWeyl.eq_weylMPlus_of_weylSolPlus`,
  `TitchmarshWeyl.weylSolMinus_ne_zero`, `TitchmarshWeyl.eq_weylMMinus_of_weylSolMinus`,
  `TitchmarshWeyl.riccati_integral_weylMPlus`, `TitchmarshWeyl.hasDerivAt_weylMPlus`:
  non-vanishing of Weyl solutions, $m_\\pm(x, \\lambda) = \\psi'_\\pm(x) / \\psi_\\pm(x)$, and the
  integral and differential Riccati equations in $x$.

## References

* Matthias Ehrhardt, Chunxiong Zheng, *Absorbing Boundary Conditions for Variable Potential
  Schr\"odinger Equations via Titchmarsh-Weyl Theory*, arXiv:2408.00671 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace TitchmarshWeyl

/-! ### 0. Shared Measure-Theoretic and Differential Helpers -/

section Helpers

private lemma continuous_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ (f t : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩

private lemma intervalIntegrable_ofReal_of_loc {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (a b : ℝ) : IntervalIntegrable (fun t : ℝ ↦ (V t : ℂ)) volume a b :=
  intervalIntegrable_ofReal
    (IntegrableOn.intervalIntegrable (hV.integrableOn_isCompact isCompact_uIcc))

private lemma re_intervalIntegral_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, (f t : ℂ)).re = ∫ t in a..b, f t :=
  (Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_ofReal hf)).symm

private lemma integrableOn_norm_sq_of_memLp {u : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    (hu_c : ContinuousOn u s) (hu : MemLp u 2 (volume.restrict s)) :
    IntegrableOn (fun t : ℝ ↦ ‖u t‖ ^ 2) s volume :=
  (memLp_two_iff_integrable_sq_norm (hu_c.aestronglyMeasurable hs)).mp hu

private lemma locallyIntegrable_reflect_center {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (x₀ : ℝ) : LocallyIntegrable (fun y ↦ V (2 * x₀ - y)) volume := fun x ↦ by
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  have hpre : (fun y ↦ 2 * x₀ - y) ⁻¹' Icc (2 * x₀ - (x + 1)) (2 * x₀ - (x - 1)) =
      Icc (x - 1) (x + 1) := by
    ext y; simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * x₀)).restrict_preimage
    (s := Icc (2 * x₀ - (x + 1)) (2 * x₀ - (x - 1))) measurableSet_Icc
  rw [hpre] at hmp
  exact hmp.integrable_comp_of_integrable (hV.integrableOn_isCompact isCompact_Icc)

private lemma memLp_Ici_iff_of_cont {u : ℝ → ℂ} (hu : Continuous u) (x₀ x₁ : ℝ) :
    MemLp u 2 (volume.restrict (Ici x₀)) ↔ MemLp u 2 (volume.restrict (Ici x₁)) := by
  have hle : ∀ {a b : ℝ}, a ≤ b →
      (MemLp u 2 (volume.restrict (Ici a)) ↔ MemLp u 2 (volume.restrict (Ici b))) := by
    intro a b hab
    have hiff (c : ℝ) :=
      memLp_two_iff_integrable_sq_norm (μ := volume.restrict (Ici c)) hu.aestronglyMeasurable
    rw [hiff a, hiff b]
    refine ⟨fun h ↦ IntegrableOn.mono_set (h : IntegrableOn _ (Ici a) volume)
      (Ici_subset_Ici.mpr hab), fun h ↦ ?_⟩
    change IntegrableOn _ (Ici a) volume
    rw [← Icc_union_Ici_eq_Ici hab, integrableOn_union]
    exact ⟨((continuous_norm.pow 2).comp hu).continuousOn.integrableOn_compact isCompact_Icc, h⟩
  rcases le_total x₀ x₁ with h | h
  · exact hle h
  · exact (hle h).symm

private lemma memLp_Ici_shift_add {u : ℝ → ℂ} (x₀ c : ℝ) :
    MemLp (fun y ↦ u (y + c)) 2 (volume.restrict (Ici x₀)) ↔
      MemLp u 2 (volume.restrict (Ici (x₀ + c))) := by
  have hmp : MeasurePreserving (fun y ↦ y + c)
      (volume.restrict (Ici x₀)) (volume.restrict (Ici (x₀ + c))) := by
    have hadd : (fun y : ℝ ↦ y + c) = (fun z ↦ c - z) ∘ (fun y ↦ 0 - y) :=
      funext fun y ↦ by dsimp; ring
    have hp₁ : (fun y : ℝ ↦ 0 - y) ⁻¹' Iic (-x₀) = Ici x₀ := by
      ext y; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
    have hp₂ : (fun z : ℝ ↦ c - z) ⁻¹' Ici (x₀ + c) = Iic (-x₀) := by
      ext z; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
    have hm₁ := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 0).restrict_preimage
      (s := Iic (-x₀)) measurableSet_Iic
    have hm₂ := (Measure.measurePreserving_sub_left (volume : Measure ℝ) c).restrict_preimage
      (s := Ici (x₀ + c)) measurableSet_Ici
    rw [hp₁] at hm₁; rw [hp₂] at hm₂; simpa only [hadd] using hm₂.comp hm₁
  rw [← hmp.map_eq, (measurableEmbedding_addRight c).memLp_map_measure_iff]; rfl

private lemma ae_abs_le_toReal_eLpNorm_top {V : ℝ → ℝ} (hV : MemLp V ∞ volume) :
    ∀ᵐ t ∂volume, |V t| ≤ (eLpNorm V ∞ volume).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := V) (μ := volume)] with t ht
  rw [← eLpNorm_exponent_top (hf := hV.aestronglyMeasurable), Real.eNorm_eq_ofReal_abs] at ht
  exact (ENNReal.ofReal_le_iff_le_toReal hV.eLpNorm_lt_top.ne).mp ht

private lemma ac_and_ae_deriv_of_eq_integral {f f' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf' : IntervalIntegrable f' volume a b)
    (heq : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, f' s) :
    AbsolutelyContinuousOnInterval f a b ∧ ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t := by
  obtain ⟨hac, hae⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf')).mpr heq
  refine ⟨hac, ?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with t ht hmem
  exact ht (uIcc_of_le hab ▸ uIoc_subset_uIcc hmem)

private lemma ac_of_hasDerivAt {f f' : ℝ → ℂ}
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf' : Continuous f') (a b : ℝ) :
    AbsolutelyContinuousOnInterval f a b :=
  ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (continuous_of_hasDerivAt hd).continuousOn countable_empty (fun t _ ↦ hd t)
    hf'.continuousOn.intervalIntegrable

private lemma integral_mul_add_mul_of_hasDerivAt {f f' g g' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hg : IntervalIntegrable g' volume a b) (heq : ∀ t ∈ Icc a b, g t = g a + ∫ s in a..t, g' s) :
    IntervalIntegrable (fun t : ℝ ↦ f t * g' t + f' t * g t) volume a b ∧
      (∫ t in a..b, (f t * g' t + f' t * g t)) = f b * g b - f a * g a := by
  obtain ⟨hg_ac, hg_ae⟩ := ac_and_ae_deriv_of_eq_integral hab hg heq
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ f t * g' t) volume a b :=
    hg.continuousOn_mul (continuous_of_hasDerivAt hf).continuousOn
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ f' t * g t) volume a b :=
    (uIcc_of_le hab ▸ (hf'.continuousOn.mul hg_ac.continuousOn) :
      ContinuousOn _ (Icc a b)).intervalIntegrable_of_Icc hab
  refine ⟨hi1.add hi2, ?_⟩
  rw [intervalIntegral.integral_add hi1 hi2,
    (ac_of_hasDerivAt hf hf' a b).integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg_ac
      (Eventually.of_forall fun t _ ↦ hf t) hg_ae]; ring

end Helpers

/-! ### 1. Reed–Simon Limit-Point Criterion at $+\infty$ -/

section ReedSimonPos

private lemma isSchrodingerSolOn_Ici_congr_pot {V₁ V₂ : ℝ → ℝ} {x₀ : ℝ}
    (hV : EqOn V₁ V₂ (Ici x₀)) {lam : ℂ} {u u' : ℝ → ℂ} :
    IsSchrodingerSolOn V₁ lam u u' (Ici x₀) ↔ IsSchrodingerSolOn V₂ lam u u' (Ici x₀) := by
  have hdir : ∀ (W₁ W₂ : ℝ → ℝ), EqOn W₁ W₂ (Ici x₀) →
      IsSchrodingerSolOn W₁ lam u u' (Ici x₀) → IsSchrodingerSolOn W₂ lam u u' (Ici x₀) := by
    intro W₁ W₂ hW hu
    rw [isSchrodingerSolOn_iff] at hu ⊢
    refine ⟨hu.1, hu.2.1, fun a ha b hb hab ↦ ?_⟩
    obtain ⟨hint, heq⟩ := hu.2.2 a ha b hb hab
    have hcongr_icc : EqOn (fun t ↦ ((W₁ t : ℂ) - lam) * u t)
        (fun t ↦ ((W₂ t : ℂ) - lam) * u t) (uIcc a b) := fun t ht ↦ by
      rw [uIcc_of_le hab] at ht; dsimp only; rw [hW (show x₀ ≤ t by linarith [ha.out, ht.1])]
    exact ⟨hint.congr fun t ht ↦ hcongr_icc (uIoc_subset_uIcc ht),
      heq.trans (intervalIntegral.integral_congr hcongr_icc)⟩
  exact ⟨hdir V₁ V₂ hV, hdir V₂ V₁ hV.symm⟩

private lemma isLimitPointPos_iff_of_eventually_eq {V₁ V₂ : ℝ → ℝ} {a₀ : ℝ}
    (hV : EqOn V₁ V₂ (Ici a₀)) :
    IsLimitPointPos V₁ ↔ IsLimitPointPos V₂ := by
  have hdir : ∀ (W₁ W₂ : ℝ → ℝ), EqOn W₁ W₂ (Ici a₀) →
      IsLimitPointPos W₁ → IsLimitPointPos W₂ := by
    intro W₁ W₂ hW hlp
    rw [isLimitPointPos_def] at hlp ⊢
    obtain ⟨x₁, hx₁⟩ := hlp
    refine ⟨max x₁ a₀, fun x₀ hx₀ {lam} hlam {u₁ u₂ u₁' u₂'} hu₁ hu₂ h10 h20 hLp₁ hLp₂ ↦ ?_⟩
    have hsub : EqOn W₁ W₂ (Ici x₀) := hW.mono (Ici_subset_Ici.mpr (le_of_max_le_right hx₀))
    exact hx₁ x₀ (le_of_max_le_left hx₀) hlam
      ((isSchrodingerSolOn_Ici_congr_pot hsub).mpr hu₁)
      ((isSchrodingerSolOn_Ici_congr_pot hsub).mpr hu₂) h10 h20 hLp₁ hLp₂
  exact ⟨hdir V₁ V₂ hV, hdir V₂ V₁ hV.symm⟩

private lemma bddAbove_intervalIntegral_of_energy_bound {x₁ : ℝ} {g h d_deriv d_bd : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici x₁)) (hh_cont : Continuous h)
    (hh_int : IntegrableOn (fun x : ℝ ↦ h x ^ 2) (Ici x₁) volume)
    (hh_sq_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ h s ^ 2) (2 * d_deriv t) t)
    (hd_sign : ∀ b ≥ x₁, 0 < d_bd b → 0 < d_deriv b)
    {c K : ℝ} (hc_pos : 0 < c)
    (henergy : ∀ b ≥ x₁, c * (∫ x in x₁..b, g x ^ 2) ≤ K + d_bd b) :
    BddAbove { r : ℝ | ∃ b ≥ x₁, r = ∫ x in x₁..b, g x ^ 2 } := by
  set J_inf : ℝ := ∫ x in Ici x₁, h x ^ 2
  have hJ_nn : 0 ≤ J_inf := setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _
  by_contra hnot_bdd
  have hdiv : Tendsto (fun b ↦ ∫ x in x₁..b, g x ^ 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      by_contra! hlt
      refine hnot_bdd ⟨B, fun _ ⟨b, hb, hr⟩ ↦ hr ▸ ?_⟩
      obtain ⟨b', hb', hlt'⟩ := hlt b
      exact (intervalIntegral.integral_mono_interval le_rfl hb hb'
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (((hg_cont.pow 2).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
          (hb.trans hb'))).trans hlt'.le
  obtain ⟨b₀, hb₀_big, hb₀_ge⟩ :=
    (((Filter.Tendsto.const_mul_atTop hc_pos hdiv).eventually (Ici_mem_atTop (K + 1))).and
      (Ici_mem_atTop x₁)).exists
  have hd_pos : ∀ b ≥ b₀, 0 < d_deriv b := fun b hb ↦ by
    have hb_x₁ : x₁ ≤ b := hb₀_ge.trans hb
    have hmono : (∫ x in x₁..b₀, g x ^ 2) ≤ ∫ x in x₁..b, g x ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hb₀_ge hb
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (((hg_cont.pow 2).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb_x₁)
    exact hd_sign b hb_x₁ (by linarith [henergy b hb_x₁, mul_le_mul_of_nonneg_left hmono hc_pos.le])
  have hhsq_mono : MonotoneOn (fun t : ℝ ↦ h t ^ 2) (Ici b₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici b₀) (hh_cont.pow 2).continuousOn
      (fun t _ ↦ (hh_sq_d t).differentiableAt.differentiableWithinAt) fun t hx ↦ by
      rw [interior_Ici] at hx; rw [(hh_sq_d t).deriv]; linarith [hd_pos t hx.le]
  have hhb₀_pos : 0 < h b₀ ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by
    have hmin : IsLocalMin (fun s : ℝ ↦ h s ^ 2) b₀ :=
      Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [h0]; norm_num; exact sq_nonneg (h s)
    linarith [hmin.hasDerivAt_eq_zero (hh_sq_d b₀), hd_pos b₀ le_rfl]
  let b₁ : ℝ := b₀ + (J_inf + 1) / h b₀ ^ 2
  have hb₀_le_b₁ : b₀ ≤ b₁ :=
    le_add_of_nonneg_right (div_nonneg (add_nonneg hJ_nn zero_le_one) hhb₀_pos.le)
  have hint_lower : (b₁ - b₀) * h b₀ ^ 2 ≤ ∫ x in b₀..b₁, h x ^ 2 := by
    rw [← show (∫ _ in b₀..b₁, h b₀ ^ 2) = (b₁ - b₀) * h b₀ ^ 2 by simp]
    exact intervalIntegral.integral_mono_on hb₀_le_b₁ intervalIntegrable_const
      ((hh_cont.pow 2).intervalIntegrable b₀ b₁) fun x hx ↦ hhsq_mono self_mem_Ici hx.1 hx.1
  have hint_upper : (∫ x in b₀..b₁, h x ^ 2) ≤ J_inf := by
    rw [intervalIntegral.integral_of_le hb₀_le_b₁]
    exact setIntegral_mono_set hh_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hb₀_ge)).trans
        Ioi_subset_Ici_self).eventuallySubset
  have hcancel : (b₁ - b₀) * h b₀ ^ 2 = J_inf + 1 := by
    dsimp [b₁]; rw [add_sub_cancel_left, div_mul_cancel₀ _ hhb₀_pos.ne']
  linarith

private lemma real_sol_re_sq_and_deriv_sq_div_integrable {V M : ℝ → ℝ} {x₀ x₁ C : ℝ}
    (hV_cont : Continuous V) (hx₀_lt : x₀ < x₁)
    (hM_diff : DifferentiableOn ℝ M (Ioi x₀))
    (hM_pos : ∀ x ∈ Ioi x₀, 0 < M x)
    (hV_ge : ∀ x ∈ Ici x₁, -M x ≤ V x)
    (hC_nn : 0 ≤ C)
    (hM_deriv : ∀ x ≥ x₁, |deriv M x| / (M x) ^ (3 / 2 : ℝ) ≤ C)
    {u u' : ℝ → ℂ} (hu_sol : IsSchrodingerSolOn V 0 u u' Set.univ)
    (hu_real : ∀ x : ℝ, (u x).im = 0)
    (hu_Lp : MemLp u 2 (volume.restrict (Ici x₁))) :
    IntegrableOn (fun x : ℝ ↦ (u x).re ^ 2) (Ici x₁) volume ∧
      IntegrableOn (fun x : ℝ ↦ ((u' x).re / Real.sqrt (M x)) ^ 2) (Ici x₁) volume := by
  let f : ℝ → ℝ := fun x ↦ (u x).re
  let f' : ℝ → ℝ := fun x ↦ (u' x).re
  have hf_d : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hu_sol.hasDerivAt x)
  have hf'_d : ∀ x : ℝ, HasDerivAt f' (V x * f x) x := fun x ↦ by
    have hc : Continuous (fun t : ℝ ↦ (V t : ℂ) * u t) :=
      (Complex.continuous_ofReal.comp hV_cont).mul hu_sol.continuous
    have heq_fn : (fun s : ℝ ↦ u' 0 + ∫ t in (0 : ℝ)..s, (V t : ℂ) * u t) = u' := funext fun s ↦ by
      have h := hu_sol.deriv_sub_eq_integral (mem_univ 0) (mem_univ s)
      simp only [sub_zero] at h; linear_combination -h
    have hu'_d := ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (u' 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ congrFun heq_fn.symm s)
    simpa [f, f', Function.comp_def, Complex.mul_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hu'_d
  have hf_cont : Continuous f := continuous_of_hasDerivAt hf_d
  have hf'_cont : Continuous f' := continuous_of_hasDerivAt hf'_d
  have hf_sq_int : IntegrableOn (fun x : ℝ ↦ f x ^ 2) (Ici x₁) volume :=
    (integrableOn_norm_sq_of_memLp measurableSet_Ici hu_sol.continuous.continuousOn
      hu_Lp).congr_fun (fun x _ ↦ by
        dsimp only; rw [show u x = (f x : ℂ) from Complex.ext rfl (hu_real x),
          Complex.norm_real, Real.norm_eq_abs, sq_abs]) measurableSet_Ici
  refine ⟨hf_sq_int, ?_⟩
  set J_inf : ℝ := ∫ x in Ici x₁, f x ^ 2
  have hJ_nn : 0 ≤ J_inf := setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _
  have hM_cont : ContinuousOn M (Ioi x₀) := hM_diff.continuousOn
  let q : ℝ → ℝ := fun x ↦ f' x / Real.sqrt (M x)
  have hq_cont : ContinuousOn q (Ici x₁) :=
    hf'_cont.continuousOn.div
      (Real.continuous_sqrt.comp_continuousOn (hM_cont.mono (Ici_subset_Ioi.mpr hx₀_lt)))
      fun x hx ↦ (Real.sqrt_pos.mpr (hM_pos x (Ici_subset_Ioi.mpr hx₀_lt hx))).ne'
  set K : ℝ := |f x₁ * f' x₁ / M x₁| + (1 + C * (C + 1) / 2) * J_inf + 1
  have hbound_at : ∀ b ≥ x₁, (1 / 2 : ℝ) * (∫ x in x₁..b, q x ^ 2) ≤
      K + f b * f' b / M b := fun b hb ↦ by
    have hsub_ioi : Icc x₁ b ⊆ Ioi x₀ := fun x hx ↦ hx₀_lt.trans_le hx.1
    have hM_pos_on : ∀ x ∈ Icc x₁ b, 0 < M x := fun x hx ↦ hM_pos x (hsub_ioi hx)
    have hi_q : IntervalIntegrable (fun x ↦ q x ^ 2) volume x₁ b :=
      ((hq_cont.pow 2).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb
    have hi_V : IntervalIntegrable (fun x ↦ (V x / M x) * f x ^ 2) volume x₁ b :=
      (((hV_cont.continuousOn.div (hM_cont.mono hsub_ioi)
        fun x hx ↦ (hM_pos_on x hx).ne').mul
        (hf_cont.pow 2).continuousOn)).intervalIntegrable_of_Icc hb
    have hi_dM : IntervalIntegrable (fun x ↦ (deriv M x / M x ^ 2) * f x * f' x) volume x₁ b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb]
      obtain ⟨B_M, hB_M⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hM_cont.mono hsub_ioi).rpow_const fun x hx ↦ Or.inl (hM_pos_on x hx).ne')
      refine (((((continuousOn_const (c := C * B_M)).div ((hM_cont.mono hsub_ioi).pow 2)
        fun x hx ↦ pow_ne_zero 2 (hM_pos_on x hx).ne').mul
        hf_cont.abs.continuousOn).mul hf'_cont.abs.continuousOn).integrableOn_compact
        isCompact_Icc (μ := volume)).mono'
        ((((measurable_deriv M).aemeasurable.mul
          (((hM_cont.mono hsub_ioi).pow 2).aemeasurable
            measurableSet_Icc).inv).aestronglyMeasurable.mul
          (hf_cont.continuousOn.aestronglyMeasurable measurableSet_Icc)).mul
          (hf'_cont.continuousOn.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hMx_pos : 0 < M x := hM_pos_on x hx
      have hd1 : |deriv M x| ≤ C * (M x) ^ (3 / 2 : ℝ) := by
        have := hM_deriv x hx.1; rwa [div_le_iff₀ (Real.rpow_pos_of_pos hMx_pos _)] at this
      have hd2 : (M x) ^ (3 / 2 : ℝ) ≤ B_M :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB_M x hx)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hMx_pos)]
      dsimp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      gcongr; exact hd1.trans (mul_le_mul_of_nonneg_left hd2 hC_nn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ by
        rw [uIcc_of_le hb] at hx
        have hMx : M x ≠ 0 := (hM_pos_on x hx).ne'
        refine (((hf_d x).fun_mul (hf'_d x)).fun_div
          ((hM_diff x (hsub_ioi hx)).differentiableAt (Ioi_mem_nhds (hsub_ioi hx))).hasDerivAt
          hMx).congr_deriv ?_
        dsimp [q]; rw [div_pow, Real.sq_sqrt (hM_pos_on x hx).le]; field_simp [hMx])
      ((hi_q.add hi_V).sub hi_dM)
    rw [intervalIntegral.integral_sub (hi_q.add hi_V) hi_dM,
      intervalIntegral.integral_add hi_q hi_V] at hftc
    have hJb : (∫ x in x₁..b, f x ^ 2) ≤ J_inf := by
      rw [intervalIntegral.integral_of_le hb]
      exact setIntegral_mono_set hf_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self).eventuallySubset
    have hV_term : -(∫ x in x₁..b, (V x / M x) * f x ^ 2) ≤ J_inf := by
      rw [← intervalIntegral.integral_neg]
      refine (intervalIntegral.integral_mono_on hb hi_V.neg
        ((hf_cont.pow 2).intervalIntegrable x₁ b) fun x hx ↦ ?_).trans hJb
      have hdiv_le : -V x / M x ≤ 1 :=
        (div_le_one (hM_pos_on x hx)).mpr (by linarith [hV_ge x hx.1])
      calc -(V x / M x * f x ^ 2) = (-V x / M x) * f x ^ 2 := by ring
        _ ≤ 1 * f x ^ 2 := mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)
        _ = f x ^ 2 := one_mul _
    have hdM_term : (∫ x in x₁..b, (deriv M x / M x ^ 2) * f x * f' x) ≤
        (C * (C + 1) / 2) * J_inf + (1 / 2 : ℝ) * (∫ x in x₁..b, q x ^ 2) := by
      have hi_c1 :=
        ((hf_cont.pow 2).intervalIntegrable (μ := volume) x₁ b).const_mul (C * (C + 1) / 2)
      refine (intervalIntegral.integral_mono_on hb hi_dM
        (hi_c1.add (hi_q.const_mul (1 / 2 : ℝ))) fun x hx ↦ ?_).trans ?_
      · have hMx_pos : 0 < M x := hM_pos_on x hx
        have hpow_split : (M x) ^ (3 / 2 : ℝ) * Real.sqrt (M x) = M x ^ 2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hMx_pos]; norm_num
        calc (deriv M x / M x ^ 2) * f x * f' x
            ≤ |(deriv M x / M x ^ 2) * f x * f' x| := le_abs_self _
          _ = (|deriv M x| / (M x) ^ (3 / 2 : ℝ)) * (|f x| * |q x|) := by
              rw [abs_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hMx_pos)]
              dsimp [q]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hMx_pos), ← hpow_split]; ring
          _ ≤ C * (|f x| * |q x|) := mul_le_mul_of_nonneg_right (hM_deriv x hx.1)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ ≤ (C * (C + 1) / 2) * f x ^ 2 + (1 / 2 : ℝ) * q x ^ 2 := by
              nlinarith [sq_nonneg (C * |f x| - |q x|), show C ^ 2 ≤ C * (C + 1) by nlinarith,
                sq_abs (f x), sq_abs (q x), sq_nonneg (f x)]
      · rw [intervalIntegral.integral_add hi_c1 (hi_q.const_mul (1 / 2 : ℝ)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        exact add_le_add_left
          (mul_le_mul_of_nonneg_left hJb
            (div_nonneg (mul_nonneg hC_nn (add_nonneg hC_nn zero_le_one)) zero_le_two)) _
    dsimp only [K]; simp only [mul_assoc] at hftc hdM_term
    linarith [neg_le_abs (f x₁ * f' x₁ / M x₁), hftc, hV_term, hdM_term]
  have hfreq_nonpos : ∀ B ≥ x₁, ∃ b ≥ B, f b * f' b / M b ≤ 0 := fun B hB ↦ by
    by_contra! hall_pos
    have hff'_pos : ∀ b ≥ B, 0 < f b * f' b := fun b hb ↦ by
      have hMb : 0 < M b := hM_pos b (hx₀_lt.trans_le (hB.trans hb))
      exact (mul_pos (hall_pos b hb) hMb).trans_eq (div_mul_cancel₀ _ hMb.ne')
    have hf_sq_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f s ^ 2) (2 * (f t * f' t)) t := fun t ↦
      ((hf_d t).fun_pow 2).congr_deriv (by norm_num; ring)
    have hmono : MonotoneOn (fun t : ℝ ↦ f t ^ 2) (Ici B) :=
      monotoneOn_of_deriv_nonneg (convex_Ici B) (hf_cont.pow 2).continuousOn
        (fun t _ ↦ (hf_sq_d t).differentiableAt.differentiableWithinAt) fun t hx ↦ by
        rw [interior_Ici] at hx; rw [(hf_sq_d t).deriv]; linarith [hff'_pos t hx.le]
    have hfB_pos : 0 < f B ^ 2 := sq_pos_of_ne_zero fun h0 ↦ by
      have h00 := hff'_pos B le_rfl; rw [h0, zero_mul] at h00; exact lt_irrefl 0 h00
    let b₁ : ℝ := B + (J_inf + 1) / f B ^ 2
    have hB_le : B ≤ b₁ :=
      le_add_of_nonneg_right (div_nonneg (add_nonneg hJ_nn zero_le_one) hfB_pos.le)
    have hlow : (b₁ - B) * f B ^ 2 ≤ ∫ x in B..b₁, f x ^ 2 := by
      rw [← show (∫ _ in B..b₁, f B ^ 2) = (b₁ - B) * f B ^ 2 by simp]
      exact intervalIntegral.integral_mono_on hB_le intervalIntegrable_const
        ((hf_cont.pow 2).intervalIntegrable B b₁) fun x hx ↦ hmono self_mem_Ici hx.1 hx.1
    have hup : (∫ x in B..b₁, f x ^ 2) ≤ J_inf := by
      rw [intervalIntegral.integral_of_le hB_le]
      exact setIntegral_mono_set hf_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hB)).trans Ioi_subset_Ici_self).eventuallySubset
    have hcan : (b₁ - B) * f B ^ 2 = J_inf + 1 := by
      dsimp [b₁]; rw [add_sub_cancel_left, div_mul_cancel₀ _ hfB_pos.ne']
    linarith
  have hbdd : BddAbove { r : ℝ | ∃ b ≥ x₁, r = ∫ x in x₁..b, q x ^ 2 } := by
    refine ⟨2 * K, fun _ ⟨b, hb, hr⟩ ↦ hr ▸ ?_⟩
    obtain ⟨b', hb', hnonpos⟩ := hfreq_nonpos b hb
    have hmono : (∫ x in x₁..b, q x ^ 2) ≤ ∫ x in x₁..b', q x ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hb hb'
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (((hq_cont.pow 2).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (hb.trans hb'))
    linarith [hbound_at b' (hb.trans hb')]
  let qc : ℝ → ℂ := fun x ↦ (q x : ℂ)
  have hqc_cont : ContinuousOn qc (Ici x₁) := Complex.continuous_ofReal.comp_continuousOn hq_cont
  have hLp_qc : MemLp qc 2 (volume.restrict (Ici x₁)) := by
    rw [memLp_two_Ici_iff_bddAbove_integral hqc_cont]
    obtain ⟨B, hB⟩ := hbdd
    exact ⟨B, fun r ⟨b, hb, hr⟩ ↦ hB ⟨b, hb, hr.trans (intervalIntegral.integral_congr
      fun x _ ↦ by simp [qc, q, f', Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs])⟩⟩
  exact (integrableOn_norm_sq_of_memLp measurableSet_Ici hqc_cont hLp_qc).congr_fun
    (fun x _ ↦ by simp [qc, q, f', Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs])
    measurableSet_Ici

private lemma integrableOn_of_abs_mul_add_le {x₁ : ℝ} {f₁ f₂ g₁ g₂ w : ℝ → ℝ}
    (hf₁ : IntegrableOn (fun x ↦ f₁ x ^ 2) (Ici x₁) volume)
    (hf₂ : IntegrableOn (fun x ↦ f₂ x ^ 2) (Ici x₁) volume)
    (hg₁ : IntegrableOn (fun x ↦ g₁ x ^ 2) (Ici x₁) volume)
    (hg₂ : IntegrableOn (fun x ↦ g₂ x ^ 2) (Ici x₁) volume)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi x₁)))
    (hw_bound : ∀ x ∈ Ioi x₁, ‖w x‖ ≤ |f₁ x| * |f₂ x| + |g₁ x| * |g₂ x|) :
    IntegrableOn w (Ioi x₁) volume := by
  refine ((((hf₁.add hf₂).add (hg₁.add hg₂)).mono_set Ioi_subset_Ici_self).const_mul
    (1 / 2 : ℝ)).mono' hw_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  dsimp only [Pi.add_apply]
  refine (hw_bound x hx).trans ?_
  nlinarith [sq_nonneg (|f₁ x| - |f₂ x|), sq_nonneg (|g₁ x| - |g₂ x|),
    sq_abs (f₁ x), sq_abs (f₂ x), sq_abs (g₁ x), sq_abs (g₂ x)]

/-- **Reed–Simon limit-point criterion at `+∞`**: if `V` is continuous on `Ioi x₀` and bounded
below by `-M x` where `M > 0` is differentiable on `Ioi x₀`, `(M x)^(-1/2)` is not integrable at
`+∞`, and `|deriv M x| / (M x)^(3/2)` is eventually bounded, then `IsLimitPointPos V`. -/
theorem isLimitPointPos_of_bound_below_pos_deriv {V M : ℝ → ℝ} {x₀ : ℝ}
    (hV : ContinuousOn V (Ioi x₀))
    (hM_diff : DifferentiableOn ℝ M (Ioi x₀))
    (hM_pos : ∀ x ∈ Ioi x₀, 0 < M x)
    (hV_ge : ∀ x ∈ Ioi x₀, -M x ≤ V x)
    (hM_nint : ∀ x₁ > x₀, ¬ IntegrableOn (fun x : ℝ ↦ (M x) ^ (-(1 / 2 : ℝ))) (Ioi x₁))
    (hM_deriv : ∃ C x₂ : ℝ, x₀ < x₂ ∧ ∀ x ≥ x₂, |deriv M x| / (M x) ^ (3 / 2 : ℝ) ≤ C) :
    IsLimitPointPos V := by
  let a₀ : ℝ := x₀ + 1
  have hx₀_lt_a₀ : x₀ < a₀ := by dsimp [a₀]; linarith
  let V' : ℝ → ℝ := fun x ↦ V (max x a₀)
  have hV'_cont : Continuous V' :=
    hV.comp_continuous (continuous_id.max continuous_const) fun x ↦
      hx₀_lt_a₀.trans_le (le_max_right x a₀)
  have hV'_eq : EqOn V' V (Ici a₀) := fun x hx ↦ by dsimp [V']; rw [max_eq_left hx]
  rw [← isLimitPointPos_iff_of_eventually_eq hV'_eq]
  by_contra hnot_lp
  obtain ⟨C₀, x₂, hx₀_lt_x₂, hM_d_bound⟩ := hM_deriv
  let x₁ : ℝ := max a₀ x₂
  have hx₀_lt_x₁ : x₀ < x₁ := hx₀_lt_a₀.trans_le (le_max_left a₀ x₂)
  have hV'_loc : LocallyIntegrable V' volume := hV'_cont.locallyIntegrable
  have hboth_Lp : ∀ (y₀ : ℝ) (lam₀ : ℂ),
      MemLp (thetaSol V' y₀ lam₀) 2 (volume.restrict (Ici y₀)) ∧
      MemLp (phiSol V' y₀ lam₀) 2 (volume.restrict (Ici y₀)) := fun y₀ lam₀ ↦ by
    by_contra hnot; exact hnot_lp (isLimitPointPos_of_exists_not_memLp hV'_loc ⟨y₀, lam₀, hnot⟩)
  obtain ⟨hθ_Lp, hφ_Lp⟩ := hboth_Lp x₁ 0
  have hV'_ge : ∀ x ∈ Ici x₁, -M x ≤ V' x := fun x hx ↦ by
    rw [hV'_eq ((le_max_left a₀ x₂).trans hx)]; exact hV_ge x (hx₀_lt_x₁.trans_le hx)
  have hM'_d : ∀ x ≥ x₁, |deriv M x| / (M x) ^ (3 / 2 : ℝ) ≤ max C₀ 0 := fun x hx ↦
    (hM_d_bound x ((le_max_right a₀ x₂).trans hx)).trans (le_max_left C₀ 0)
  obtain ⟨hθ_int, hθ'_int⟩ := real_sol_re_sq_and_deriv_sq_div_integrable hV'_cont hx₀_lt_x₁
    hM_diff hM_pos hV'_ge (le_max_right C₀ 0) hM'_d
    (isSchrodingerSolOn_thetaSol hV'_loc x₁ 0) (im_thetaSol_ofReal hV'_loc x₁ 0) hθ_Lp
  obtain ⟨hφ_int, hφ'_int⟩ := real_sol_re_sq_and_deriv_sq_div_integrable hV'_cont hx₀_lt_x₁
    hM_diff hM_pos hV'_ge (le_max_right C₀ 0) hM'_d
    (isSchrodingerSolOn_phiSol hV'_loc x₁ 0) (im_phiSol_ofReal hV'_loc x₁ 0) hφ_Lp
  refine hM_nint x₁ hx₀_lt_x₁ (integrableOn_of_abs_mul_add_le hθ_int hφ'_int hθ'_int hφ_int
    (((hM_diff.continuousOn.mono (Ioi_subset_Ioi hx₀_lt_x₁.le)).rpow_const
      fun x hx ↦ Or.inl (hM_pos x (hx₀_lt_x₁.trans hx)).ne').aestronglyMeasurable
      measurableSet_Ioi) fun x hx ↦ ?_)
  have hMx_pos : 0 < M x := hM_pos x (hx₀_lt_x₁.trans hx)
  have hwronsk : (thetaSol V' x₁ 0 x).re * (phiDeriv V' x₁ 0 x).re -
      (thetaDeriv V' x₁ 0 x).re * (phiSol V' x₁ 0 x).re = 1 := by
    have hw := congrArg Complex.re
      (thetaSol_mul_phiDeriv_sub_thetaDeriv_mul_phiSol hV'_loc x₁ ((0 : ℝ) : ℂ) x)
    rw [Complex.sub_re, Complex.mul_re, Complex.mul_re,
      im_thetaSol_ofReal hV'_loc, im_phiDeriv_ofReal hV'_loc,
      im_thetaDeriv_ofReal hV'_loc, im_phiSol_ofReal hV'_loc] at hw
    simp only [Complex.ofReal_zero] at hw; linarith [Complex.one_re]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hMx_pos.le _), Real.rpow_neg hMx_pos.le,
    ← Real.sqrt_eq_rpow]
  have hsplit : (Real.sqrt (M x))⁻¹ =
      (thetaSol V' x₁ 0 x).re * ((phiDeriv V' x₁ 0 x).re / Real.sqrt (M x)) -
        ((thetaDeriv V' x₁ 0 x).re / Real.sqrt (M x)) * (phiSol V' x₁ 0 x).re := by
    field_simp [(Real.sqrt_pos.mpr hMx_pos).ne']; exact hwronsk.symm
  rw [← abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hMx_pos)), hsplit]
  exact (abs_sub _ _).trans (by rw [abs_mul, abs_mul])

end ReedSimonPos

/-! ### 2. Reed–Simon Limit-Point Criterion at $-\infty$ -/

section ReedSimonNeg

/-- **Reed–Simon limit-point criterion at `-∞`**: symmetric analogue of
`isLimitPointPos_of_bound_below_pos_deriv` on `Iio x₀`. -/
theorem isLimitPointNeg_of_bound_below_neg_deriv {V M : ℝ → ℝ} {x₀ : ℝ}
    (hV : ContinuousOn V (Iio x₀))
    (hM_diff : DifferentiableOn ℝ M (Iio x₀))
    (hM_pos : ∀ x ∈ Iio x₀, 0 < M x)
    (hV_ge : ∀ x ∈ Iio x₀, -M x ≤ V x)
    (hM_nint : ∀ x₁ < x₀, ¬ IntegrableOn (fun x : ℝ ↦ (M x) ^ (-(1 / 2 : ℝ))) (Iio x₁))
    (hM_deriv : ∃ C x₂ : ℝ, x₂ < x₀ ∧ ∀ x ≤ x₂, |deriv M x| / (M x) ^ (3 / 2 : ℝ) ≤ C) :
    IsLimitPointNeg V := by
  rw [isLimitPointNeg_iff_reflect V x₀]
  let ref : ℝ → ℝ := fun y ↦ 2 * x₀ - y
  have href_d : ∀ y : ℝ, HasDerivAt ref (-1) y := fun y ↦ by
    simpa [ref] using (hasDerivAt_const y (2 * x₀)).fun_sub (hasDerivAt_id y)
  have hmaps : MapsTo ref (Ioi x₀) (Iio x₀) := fun y hy ↦ by
    change 2 * x₀ - y < x₀; linarith [show x₀ < y from hy]
  refine isLimitPointPos_of_bound_below_pos_deriv
    (hV.comp (continuous_const.sub continuous_id).continuousOn hmaps)
    (fun y hy ↦ ((hM_diff (ref y) (hmaps hy)).differentiableAt
      (Iio_mem_nhds (hmaps hy))).comp y (href_d y).differentiableAt |>.differentiableWithinAt)
    (fun y hy ↦ hM_pos (ref y) (hmaps hy)) (fun y hy ↦ hV_ge (ref y) (hmaps hy))
    (fun y₁ hy₁ hint ↦ ?_) ?_
  · refine hM_nint (ref y₁) (by dsimp [ref]; linarith) ?_
    have hpre : ref ⁻¹' Iio (ref y₁) = Ioi y₁ := by
      ext y; simp only [mem_preimage, mem_Iio, mem_Ioi, ref]; constructor <;> intro h <;> linarith
    exact (hpre ▸ (Measure.measurePreserving_sub_left (volume : Measure ℝ)
        (2 * x₀)).restrict_preimage (s := Iio (ref y₁)) measurableSet_Iio).integrable_comp_emb
      (measurableEmbedding_subLeft (2 * x₀)) |>.mp hint
  · obtain ⟨C, x₂, hx₂, hbound⟩ := hM_deriv
    refine ⟨C, ref x₂, by dsimp [ref]; linarith, fun y hy ↦ ?_⟩
    have hy_gt : x₀ < y := by dsimp [ref] at hy; linarith
    have hMd : HasDerivAt (M ∘ ref) (-deriv M (ref y)) y := by
      simpa [mul_neg_one] using (((hM_diff (ref y) (hmaps hy_gt)).differentiableAt
        (Iio_mem_nhds (hmaps hy_gt))).hasDerivAt).comp y (href_d y)
    rw [Function.comp_apply, hMd.deriv, abs_neg]
    exact hbound (ref y) (by dsimp [ref] at hy ⊢; linarith)

end ReedSimonNeg

/-! ### 3. Quadratic Lower-Bound, Bounded-Below, and $L^\infty$ Corollaries -/

section Corollaries

private lemma not_integrableOn_Ioi_inv {a : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioi a) volume := fun hint ↦ by
  refine not_tendsto_atTop_of_tendsto_nhds
    (intervalIntegral_tendsto_integral_Ioi a hint tendsto_id) ?_
  rw [tendsto_congr' (by
    filter_upwards [Ioi_mem_atTop a] with b hb
    have hb_gt : a < b := hb
    exact (integral_inv_of_pos ha (ha.trans hb_gt)).trans
      (Real.log_div (ha.trans hb_gt).ne' ha.ne'))]
  exact Real.tendsto_log_atTop.atTop_add tendsto_const_nhds

/-- **Quadratic lower-bound limit-point criterion at `+∞`**: if `V` is continuous on `Ioi x₀` and
`V x ≥ -k * x ^ 2` for all sufficiently large `x`, then `IsLimitPointPos V`. -/
theorem isLimitPointPos_of_quad_lower_bound {V : ℝ → ℝ} {x₀ : ℝ}
    (hV : ContinuousOn V (Ioi x₀))
    (hquad : ∃ k x₁ : ℝ, x₀ < x₁ ∧ ∀ x ≥ x₁, -k * x ^ 2 ≤ V x) :
    IsLimitPointPos V := by
  obtain ⟨k, x₁, hx₀_lt_x₁, hk⟩ := hquad
  let a : ℝ := max k 1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right k 1)
  let y₀ : ℝ := max (max x₀ 1) x₁
  have hx₀_lt_y₀ : x₀ < y₀ := lt_of_lt_of_le hx₀_lt_x₁ (le_max_right _ x₁)
  have h1_le_y₀ : 1 ≤ y₀ := (le_max_right x₀ 1).trans (le_max_left _ x₁)
  let M : ℝ → ℝ := fun x ↦ a * x ^ 2
  have hM_d : ∀ x : ℝ, HasDerivAt M (2 * a * x) x := fun x ↦ by
    simpa [M, mul_comm, mul_left_comm] using ((hasDerivAt_id x).fun_pow 2).const_mul a
  refine isLimitPointPos_of_bound_below_pos_deriv (hV.mono (Ioi_subset_Ioi hx₀_lt_y₀.le))
    (fun x _ ↦ (hM_d x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ mul_pos ha_pos (sq_pos_of_pos (by linarith [h1_le_y₀, show y₀ < x from hx])))
    (fun x hx ↦ ?_) (fun y₁ hy₁ hint ↦ ?_)
    ⟨2 / Real.sqrt a, y₀ + 1, by linarith, fun x hx ↦ ?_⟩
  · calc -M x = -a * x ^ 2 := by dsimp [M]; ring
      _ ≤ -k * x ^ 2 := mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left k 1)) (sq_nonneg x)
      _ ≤ V x := hk x ((le_max_right _ x₁).trans (le_of_lt hx))
  · have hy₁_pos : 0 < y₁ := by linarith
    refine not_integrableOn_Ioi_inv hy₁_pos
      (IntegrableOn.congr_fun (hint.const_mul (Real.sqrt a)) (fun x hx ↦ ?_) measurableSet_Ioi)
    have hx_pos : 0 < x := hy₁_pos.trans hx
    dsimp only [M]
    rw [Real.rpow_neg (mul_nonneg ha_pos.le (sq_nonneg x)), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul ha_pos.le, Real.sqrt_sq hx_pos.le, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr ha_pos).ne', one_mul]
  · have hx_gt_one : 1 < x := by linarith
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt_one
    rw [(hM_d x).deriv, abs_of_pos (by positivity)]
    dsimp only [M]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (mul_pos ha_pos (sq_pos_of_pos hx_pos)), Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul ha_pos.le, Real.sqrt_sq hx_pos.le]
    exact (show 2 * a * x / (a * x ^ 2 * (Real.sqrt a * x)) = 2 / Real.sqrt a / x ^ 2 by
      field_simp [ha_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne', hx_pos.ne']) ▸
      div_le_self (by positivity) (one_le_pow₀ hx_gt_one.le)

/-- **Quadratic lower-bound limit-point criterion at `-∞`**: if `V` is continuous on `Iio x₀` and
`V x ≥ -k * x ^ 2` for all sufficiently negative `x`, then `IsLimitPointNeg V`. -/
theorem isLimitPointNeg_of_quad_lower_bound {V : ℝ → ℝ} {x₀ : ℝ}
    (hV : ContinuousOn V (Iio x₀))
    (hquad : ∃ k x₁ : ℝ, x₁ < x₀ ∧ ∀ x ≤ x₁, -k * x ^ 2 ≤ V x) :
    IsLimitPointNeg V := by
  rw [isLimitPointNeg_iff_reflect V x₀]
  obtain ⟨k, x₁, hx₁_lt_x₀, hk⟩ := hquad
  have hmaps : MapsTo (fun y : ℝ ↦ 2 * x₀ - y) (Ioi x₀) (Iio x₀) :=
    fun y hy ↦ by change 2 * x₀ - y < x₀; linarith [show x₀ < y from hy]
  refine isLimitPointPos_of_quad_lower_bound
    (hV.comp (continuous_const.sub continuous_id).continuousOn hmaps)
    ⟨max k 0 * (2 + 8 * x₀ ^ 2), max (2 * x₀ - x₁) 1,
      lt_of_lt_of_le (by linarith) (le_max_left _ 1), fun y hy ↦ ?_⟩
  have h1 : 1 ≤ y ^ 2 := one_le_pow₀ ((le_max_right (2 * x₀ - x₁) 1).trans hy)
  have hsq_le : (2 * x₀ - y) ^ 2 ≤ (2 + 8 * x₀ ^ 2) * y ^ 2 := by
    nlinarith [sq_nonneg (y + 2 * x₀), sq_nonneg x₀]
  calc -(max k 0 * (2 + 8 * x₀ ^ 2)) * y ^ 2
      = -(max k 0 * ((2 + 8 * x₀ ^ 2) * y ^ 2)) := by ring
    _ ≤ -(max k 0 * (2 * x₀ - y) ^ 2) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hsq_le (le_max_right k 0))
    _ ≤ -k * (2 * x₀ - y) ^ 2 := by nlinarith [le_max_left k 0, sq_nonneg (2 * x₀ - y)]
    _ ≤ V (2 * x₀ - y) := hk (2 * x₀ - y) (by linarith [le_max_left (2 * x₀ - x₁) 1])

/-- **Bounded-below limit-point criterion at `+∞`**: any continuous potential bounded below on
`Ioi x₀` is in the limit-point case at `+∞`. -/
theorem isLimitPointPos_of_bddBelow_on {V : ℝ → ℝ} {x₀ : ℝ}
    (hV : ContinuousOn V (Ioi x₀)) (hbdd : BddBelow (V '' Ioi x₀)) :
    IsLimitPointPos V := by
  obtain ⟨m, hm⟩ := hbdd
  refine isLimitPointPos_of_quad_lower_bound hV ⟨max (-m) 0, max (x₀ + 1) 1,
    lt_of_lt_of_le (by linarith) (le_max_left _ 1), fun x hx ↦ ?_⟩
  have h1_le_sq : 1 ≤ x ^ 2 := one_le_pow₀ ((le_max_right (x₀ + 1) 1).trans hx)
  have hm_le : m ≤ V x := hm ⟨x, lt_of_lt_of_le (by linarith) ((le_max_left _ 1).trans hx), rfl⟩
  nlinarith [le_max_left (-m) 0, le_max_right (-m) 0]

/-- **Bounded-below limit-point criterion at `-∞`**: any continuous potential bounded below on
`Iio x₀` is in the limit-point case at `-∞`. -/
theorem isLimitPointNeg_of_bddBelow_on {V : ℝ → ℝ} {x₀ : ℝ}
    (hV : ContinuousOn V (Iio x₀)) (hbdd : BddBelow (V '' Iio x₀)) :
    IsLimitPointNeg V := by
  obtain ⟨m, hm⟩ := hbdd
  refine isLimitPointNeg_of_quad_lower_bound hV ⟨max (-m) 0, min (x₀ - 1) (-1),
    lt_of_le_of_lt (min_le_left _ (-1)) (by linarith), fun x hx ↦ ?_⟩
  have hx_le_neg1 : x ≤ -1 := hx.trans (min_le_right (x₀ - 1) (-1))
  have h1_le_sq : 1 ≤ x ^ 2 := by nlinarith
  have hm_le : m ≤ V x := hm ⟨x, lt_of_le_of_lt (hx.trans (min_le_left _ (-1))) (by linarith), rfl⟩
  nlinarith [le_max_left (-m) 0, le_max_right (-m) 0]

/-- **Bounded ($L^\infty$) limit-point criterion at `+∞`**: every `V ∈ L^∞(ℝ)` is in the
limit-point case at `+∞`. -/
theorem isLimitPointPos_of_memLp_top {V : ℝ → ℝ} (hV : MemLp V ∞ volume) :
    IsLimitPointPos V := by
  have hV_loc : LocallyIntegrable V volume := hV.locallyIntegrable le_top
  by_contra hnot_lp
  have hboth : ∀ (x₀ : ℝ) (lam₀ : ℂ),
      MemLp (thetaSol V x₀ lam₀) 2 (volume.restrict (Ici x₀)) ∧
      MemLp (phiSol V x₀ lam₀) 2 (volume.restrict (Ici x₀)) := fun x₀ lam₀ ↦ by
    by_contra hnot; exact hnot_lp (isLimitPointPos_of_exists_not_memLp hV_loc ⟨x₀, lam₀, hnot⟩)
  obtain ⟨hθ_Lp, hφ_Lp⟩ := hboth 0 0
  set C : ℝ := (eLpNorm V ∞ volume).toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hV_ae : ∀ᵐ t ∂volume, |V t| ≤ C := ae_abs_le_toReal_eLpNorm_top hV
  have hderiv_Lp : ∀ {u u' : ℝ → ℂ},
      IsSchrodingerSolOn V 0 u u' Set.univ →
      MemLp u 2 (volume.restrict (Ici 0)) →
      MemLp u' 2 (volume.restrict (Ici 0)) := by
    intro u u' hu hu_Lp
    rw [memLp_two_Ici_iff_bddAbove_integral hu.continuous_deriv.continuousOn]
    set J_inf : ℝ := ∫ t in Ici (0 : ℝ), ‖u t‖ ^ 2
    have hJ_nn : 0 ≤ J_inf := setIntegral_nonneg measurableSet_Ici fun _ _ ↦ sq_nonneg _
    set K : ℝ := ‖u 0‖ * ‖u' 0‖ + C * J_inf + 1
    have hu_int := integrableOn_norm_sq_of_memLp measurableSet_Ici hu.continuous.continuousOn hu_Lp
    refine bddAbove_intervalIntegral_of_energy_bound
      ((continuous_norm.comp hu.continuous_deriv).continuousOn)
      (continuous_norm.comp hu.continuous) hu_int
      (fun t ↦ by
        have hnorm_sq : (fun s : ℝ ↦ ((fun a : ℂ ↦ ‖a‖) ∘ u) s ^ 2) =
            fun s ↦ (u s).re ^ 2 + (u s).im ^ 2 :=
          funext fun s ↦ by dsimp; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hnorm_sq]
        have hd_re : HasDerivAt (fun s : ℝ ↦ (u s).re ^ 2) (2 * (u t).re * (u' t).re) t := by
          simpa [Nat.cast_ofNat] using
            ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hu.hasDerivAt t)).fun_pow 2)
        have hd_im : HasDerivAt (fun s : ℝ ↦ (u s).im ^ 2) (2 * (u t).im * (u' t).im) t := by
          simpa [Nat.cast_ofNat] using
            ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hu.hasDerivAt t)).fun_pow 2)
        have hre_eq : (u t).re * (u' t).re + (u t).im * (u' t).im =
            (starRingEnd ℂ (u t) * u' t).re := by
          rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        exact (hd_re.add hd_im).congr_deriv
          (show 2 * (u t).re * (u' t).re + 2 * (u t).im * (u' t).im =
            2 * (starRingEnd ℂ (u t) * u' t).re by rw [← hre_eq]; ring))
      (fun _ _ h ↦ h) zero_lt_one (K := K) fun b hb ↦ ?_
    rw [one_mul]
    have hgreen := congrArg Complex.re (conj_mul_deriv_sub hu hb (subset_univ _))
    simp only [Complex.sub_re, Complex.add_re, sub_zero] at hgreen
    have hi_Vu : IntervalIntegrable (fun t : ℝ ↦ V t * ‖u t‖ ^ 2) volume 0 b :=
      (IntegrableOn.intervalIntegrable
        (hV_loc.integrableOn_isCompact isCompact_uIcc)).mul_continuousOn
        ((continuous_norm.pow 2).comp hu.continuous).continuousOn
    have hu'_c := hu.continuous_deriv
    rw [show (fun t : ℝ ↦ ((‖u' t‖ : ℂ) ^ 2)) = fun t : ℝ ↦ ((‖u' t‖ ^ 2 : ℝ) : ℂ) by
        ext t; push_cast; rfl,
      show (fun t : ℝ ↦ (V t : ℂ) * (‖u t‖ : ℂ) ^ 2) = fun t : ℝ ↦ ((V t * ‖u t‖ ^ 2 : ℝ) : ℂ) by
        ext t; push_cast; rfl,
      re_intervalIntegral_ofReal
        ((by fun_prop : Continuous fun t : ℝ ↦ ‖u' t‖ ^ 2).intervalIntegrable 0 b),
      re_intervalIntegral_ofReal hi_Vu] at hgreen
    have hV_bound : -(∫ t in (0 : ℝ)..b, V t * ‖u t‖ ^ 2) ≤ C * J_inf := by
      rw [← intervalIntegral.integral_neg]
      refine (intervalIntegral.integral_mono_ae_restrict hb hi_Vu.neg
        ((((continuous_norm.pow 2).comp hu.continuous).intervalIntegrable 0 b).const_mul C)
        ?_).trans ?_
      · filter_upwards [ae_restrict_of_ae hV_ae] with t ht
        dsimp only [Pi.neg_apply, Function.comp_apply, Pi.pow_apply]
        nlinarith [neg_abs_le (V t), sq_nonneg ‖u t‖]
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hb]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hu_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self).eventuallySubset) hC_nn
    have h0_bound : -((starRingEnd ℂ (u 0) * u' 0).re) ≤ ‖u 0‖ * ‖u' 0‖ :=
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq
        (by rw [norm_mul, Complex.norm_conj]))
    dsimp only [K]; linarith [hgreen, hV_bound, h0_bound]
  have hθ_sol := isSchrodingerSolOn_thetaSol hV_loc 0 0
  have hφ_sol := isSchrodingerSolOn_phiSol hV_loc 0 0
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) volume :=
    integrableOn_of_abs_mul_add_le
      (integrableOn_norm_sq_of_memLp measurableSet_Ici hθ_sol.continuous.continuousOn hθ_Lp)
      (integrableOn_norm_sq_of_memLp measurableSet_Ici hφ_sol.continuous_deriv.continuousOn
        (hderiv_Lp hφ_sol hφ_Lp))
      (integrableOn_norm_sq_of_memLp measurableSet_Ici hθ_sol.continuous_deriv.continuousOn
        (hderiv_Lp hθ_sol hθ_Lp))
      (integrableOn_norm_sq_of_memLp measurableSet_Ici hφ_sol.continuous.continuousOn hφ_Lp)
      aestronglyMeasurable_const fun t _ ↦ by
    have hw := thetaSol_mul_phiDeriv_sub_thetaDeriv_mul_phiSol hV_loc 0 0 t
    rw [Real.norm_of_nonneg zero_le_one, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    calc (1 : ℝ) = ‖thetaSol V 0 0 t * phiDeriv V 0 0 t -
          thetaDeriv V 0 0 t * phiSol V 0 0 t‖ := by rw [hw]; simp
      _ ≤ ‖thetaSol V 0 0 t * phiDeriv V 0 0 t‖ +
            ‖thetaDeriv V 0 0 t * phiSol V 0 0 t‖ := norm_sub_le _ _
      _ = ‖thetaSol V 0 0 t‖ * ‖phiDeriv V 0 0 t‖ +
            ‖thetaDeriv V 0 0 t‖ * ‖phiSol V 0 0 t‖ := by rw [norm_mul, norm_mul]
  have hid_eq : (fun i : ℝ ↦ ∫ _ in (0 : ℝ)..id i, (1 : ℝ)) = id := funext fun b ↦ by simp
  have hten := intervalIntegral_tendsto_integral_Ioi 0 h1_int tendsto_id
  rw [hid_eq] at hten
  exact not_tendsto_atTop_of_tendsto_nhds hten tendsto_id

/-- **Bounded ($L^\infty$) limit-point criterion at `-∞`**: every `V ∈ L^∞(ℝ)` is in the
limit-point case at `-∞`. -/
theorem isLimitPointNeg_of_memLp_top {V : ℝ → ℝ} (hV : MemLp V ∞ volume) :
    IsLimitPointNeg V := by
  rw [isLimitPointNeg_def]
  have hmap : MemLp V ∞ (volume.map (fun y : ℝ ↦ -y)) := by
    rwa [(Measure.measurePreserving_neg volume).map_eq]
  exact isLimitPointPos_of_memLp_top ((measurableEmbedding_neg.memLp_map_measure_iff).mp hmap)

end Corollaries

/-! ### 4. Holomorphy of `weylMPlus` and `weylMMinus` on $\mathbb{C} \setminus \mathbb{R}$ -/

section Holomorphy

private lemma norm_thetaSol_phiSol_le_on_closedBall {V : ℝ → ℝ}
    (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam₀ : ℂ) {lam : ℂ}
    (hlam : lam ∈ Metric.closedBall lam₀ 1) {t : ℝ} (ht : t ∈ Icc x₀ (x₀ + 1)) :
    ‖thetaSol V x₀ lam t‖ ≤
      Real.exp (Real.sqrt (‖lam₀‖ + 2) + ∫ τ in x₀..(x₀ + 1), |V τ|) ∧
    ‖phiSol V x₀ lam t‖ ≤
      Real.exp (Real.sqrt (‖lam₀‖ + 2) + ∫ τ in x₀..(x₀ + 1), |V τ|) := by
  have hI_V : IntervalIntegrable (fun τ : ℝ ↦ |V τ|) volume x₀ (x₀ + 1) :=
    (IntegrableOn.intervalIntegrable (hV.integrableOn_isCompact isCompact_uIcc)).norm
  have hlam_le : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
    have hd := Metric.mem_closedBall.mp hlam; rw [dist_eq_norm] at hd
    calc ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by ring_nf
      _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
      _ ≤ ‖lam₀‖ + 1 := (add_le_add_left hd ‖lam₀‖).trans_eq (add_comm _ _)
  have hexp_le : |t - x₀| * Real.sqrt (‖lam‖ + 1) + ∫ τ in uIcc x₀ t, |V τ| ≤
      Real.sqrt (‖lam₀‖ + 2) + ∫ τ in x₀..(x₀ + 1), |V τ| := by
    have ht_dist : |t - x₀| ≤ 1 := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    have hV_le : (∫ τ in uIcc x₀ t, |V τ|) ≤ ∫ τ in x₀..(x₀ + 1), |V τ| := by
      rw [uIcc_of_le ht.1, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht.1]
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ abs_nonneg _) hI_V
    exact add_le_add ((mul_le_mul ht_dist (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)) hV_le
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (‖lam‖ + 1) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith [norm_nonneg lam]))
  exact ⟨(norm_thetaSol_le_exp_sqrt hV x₀ lam t).trans (Real.exp_le_exp.mpr hexp_le),
    (norm_phiSol_le_inv_sqrt_mul_exp_sqrt hV x₀ lam t).trans
      ((mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ h1_le_sqrt)).trans
        (Real.exp_le_exp.mpr hexp_le))⟩

private lemma continuous_intervalIntegral_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b) (F : ℂ → ℝ → E)
    (hmeas : ∀ lam : ℂ, AEStronglyMeasurable (F lam) (volume.restrict (uIoc a b)))
    (hcont : ∀ t : ℝ, Continuous (fun lam : ℂ ↦ F lam t))
    (hdom : ∀ lam₀ : ℂ, ∃ C : ℝ, ∀ lam ∈ Metric.closedBall lam₀ 1,
      ∀ t ∈ Icc a b, ‖F lam t‖ ≤ C) :
    Continuous (fun lam : ℂ ↦ ∫ t in a..b, F lam t) := by
  refine continuous_iff_continuousAt.mpr fun lam₀ ↦ ?_
  obtain ⟨C, hC⟩ := hdom lam₀
  have hcon : ContinuousOn (fun lam : ℂ ↦ ∫ t in a..b, F lam t) (Metric.closedBall lam₀ 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact intervalIntegral.continuous_of_dominated_interval (fun lam ↦ hmeas lam.val)
      (fun lam ↦ Eventually.of_forall fun t ht ↦ by
        rw [uIoc_of_le hab] at ht; exact hC lam.val lam.property t ⟨ht.1.le, ht.2⟩)
      (intervalIntegrable_const (c := C))
      (Eventually.of_forall fun t _ ↦ (hcont t).comp continuous_subtypeVal)
  exact hcon.continuousAt (Metric.closedBall_mem_nhds lam₀ zero_lt_one)

private lemma continuousOn_weylCenter_weylRadius {V : ℝ → ℝ}
    (hV : LocallyIntegrable V volume) (x₀ : ℝ) :
    ContinuousOn (weylCenter V x₀ (x₀ + 1)) {lam : ℂ | lam.im ≠ 0} ∧
      ContinuousOn (weylRadius V x₀ (x₀ + 1)) {lam : ℂ | lam.im ≠ 0} := by
  have hb : x₀ < x₀ + 1 := by linarith
  have hcont_num : Continuous (fun lam : ℂ ↦
      ∫ t in x₀..(x₀ + 1), starRingEnd ℂ (phiSol V x₀ lam t) * thetaSol V x₀ lam t) :=
    continuous_intervalIntegral_closedBall hb.le _
      (fun lam ↦ (((Complex.continuous_conj.comp
        (isSchrodingerSolOn_phiSol hV x₀ lam).continuous).mul
        (isSchrodingerSolOn_thetaSol hV x₀ lam).continuous).aestronglyMeasurable))
      (fun t ↦ (Complex.continuous_conj.comp (differentiable_phiSol hV x₀ t).continuous).mul
        (differentiable_thetaSol hV x₀ t).continuous)
      (fun lam₀ ↦ ⟨(Real.exp (Real.sqrt (‖lam₀‖ + 2) + ∫ τ in x₀..(x₀ + 1), |V τ|)) ^ 2,
        fun lam hlam t ht ↦ by
          obtain ⟨hθ_le, hφ_le⟩ := norm_thetaSol_phiSol_le_on_closedBall hV x₀ lam₀ hlam ht
          rw [norm_mul, Complex.norm_conj, sq]
          exact mul_le_mul hφ_le hθ_le (norm_nonneg _) (Real.exp_nonneg _)⟩)
  have hcont_den : Continuous (fun lam : ℂ ↦ ∫ t in x₀..(x₀ + 1), ‖phiSol V x₀ lam t‖ ^ 2) :=
    continuous_intervalIntegral_closedBall hb.le _
      (fun lam ↦ (((continuous_norm.pow 2).comp
        (isSchrodingerSolOn_phiSol hV x₀ lam).continuous).aestronglyMeasurable))
      (fun t ↦ (continuous_norm.pow 2).comp (differentiable_phiSol hV x₀ t).continuous)
      (fun lam₀ ↦ ⟨(Real.exp (Real.sqrt (‖lam₀‖ + 2) + ∫ τ in x₀..(x₀ + 1), |V τ|)) ^ 2,
        fun lam hlam t ht ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_thetaSol_phiSol_le_on_closedBall hV x₀ lam₀ hlam ht).2 2⟩)
  have hden_ne : ∀ lam ∈ {lam : ℂ | lam.im ≠ 0},
      (∫ t in x₀..(x₀ + 1), ‖phiSol V x₀ lam t‖ ^ 2) ≠ 0 := fun lam _ ↦
    (integral_norm_sq_phiSol_pos hV lam hb).ne'
  refine ⟨?_, ?_⟩
  · refine ContinuousOn.congr ?_ fun lam _ ↦ weylCenter_def V x₀ (x₀ + 1) lam
    have hden_c := Complex.continuous_ofReal.comp hcont_den
    refine (hcont_num.neg.continuousOn.div hden_c.continuousOn fun lam hlam ↦
      Complex.ofReal_ne_zero.mpr (hden_ne lam hlam)).add
      (continuousOn_const.div ((continuous_const.mul (Complex.continuous_ofReal.comp
        Complex.continuous_im)).mul hden_c).continuousOn fun lam hlam ↦
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hlam))
          (Complex.ofReal_ne_zero.mpr (hden_ne lam hlam)))
  · refine ContinuousOn.congr ?_ fun lam _ ↦ weylRadius_def V x₀ (x₀ + 1) lam
    refine ((continuous_const.mul (continuous_abs.comp Complex.continuous_im)).mul
      hcont_den).continuousOn.inv₀ fun lam hlam ↦
      mul_ne_zero (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hlam)) (hden_ne lam hlam)

/-- Under `IsLimitPointPos V`, the sequence of finite-interval Dirichlet $m$-functions
`dirichletM V x₀ (x₀ + n + 1)` converges locally uniformly on `ℂ \ ℝ` to `weylMPlus V x₀`. -/
theorem tendstoLocallyUniformlyOn_dirichletM_weylMPlus {V : ℝ → ℝ}
    (hV : LocallyIntegrable V volume) (hlp : IsLimitPointPos V) (x₀ : ℝ) :
    TendstoLocallyUniformlyOn (fun n : ℕ ↦ dirichletM V x₀ (x₀ + n + 1))
      (weylMPlus V x₀) atTop {lam : ℂ | lam.im ≠ 0} := by
  let U : Set ℂ := {lam : ℂ | lam.im ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun Complex.continuous_im continuous_const
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro lam₀ hlam₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hlam₀)
  let r' : ℝ := r / 2
  have hr'_pos : 0 < r' := half_pos hr_pos
  have hr'_sub : Metric.closedBall lam₀ r' ⊆ Metric.closedBall lam₀ r :=
    Metric.closedBall_subset_closedBall (half_le_self hr_pos.le)
  obtain ⟨hc_cont, hr_cont⟩ := continuousOn_weylCenter_weylRadius hV x₀
  obtain ⟨B, hB⟩ := (isCompact_closedBall lam₀ r).exists_bound_of_continuousOn
    ((hc_cont.norm.add hr_cont).mono hr_sub)
  let M : ℝ := max B 0
  have hF_bound : ∀ (n : ℕ), ∀ lam ∈ Metric.closedBall lam₀ r,
      ‖dirichletM V x₀ (x₀ + n + 1) lam‖ ≤ M := by
    intro n lam hlam
    have hlam_U : lam.im ≠ 0 := hr_sub hlam
    have hmem := weylDisk_anti hV (b₁ := x₀ + 1) (b₂ := x₀ + n + 1)
      (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n]) lam
      (dirichletM_mem_weylDisk hV hlam_U (b := x₀ + n + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    rw [weylDisk_eq_closedBall hV hlam_U (b := x₀ + 1) (by linarith),
      Metric.mem_closedBall, dist_eq_norm] at hmem
    have h1 : ‖dirichletM V x₀ (x₀ + n + 1) lam‖ ≤
        ‖weylCenter V x₀ (x₀ + 1) lam‖ + weylRadius V x₀ (x₀ + 1) lam := by
      calc ‖dirichletM V x₀ (x₀ + n + 1) lam‖
          = ‖(dirichletM V x₀ (x₀ + n + 1) lam - weylCenter V x₀ (x₀ + 1) lam) +
              weylCenter V x₀ (x₀ + 1) lam‖ := by ring_nf
        _ ≤ ‖dirichletM V x₀ (x₀ + n + 1) lam - weylCenter V x₀ (x₀ + 1) lam‖ +
              ‖weylCenter V x₀ (x₀ + 1) lam‖ := norm_add_le _ _
        _ ≤ ‖weylCenter V x₀ (x₀ + 1) lam‖ + weylRadius V x₀ (x₀ + 1) lam :=
              (add_le_add_left hmem _).trans_eq (add_comm _ _)
    exact h1.trans (((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB lam hlam)).trans
      (le_max_left B 0))
  have hequi : EquicontinuousOn (fun n : ℕ ↦ dirichletM V x₀ (x₀ + n + 1))
      (Metric.closedBall lam₀ r') := by
    intro z hz u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
    refine Filter.mem_of_superset
      (inter_mem_nhdsWithin (Metric.closedBall lam₀ r')
        (Metric.ball_mem_nhds z (by positivity : 0 < ε / (M / r' + 1))))
      fun w ⟨hw_ball, hw_mem⟩ n ↦ hεu ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw_mem
    rw [dist_eq_norm]
    have hlip : ‖dirichletM V x₀ (x₀ + n + 1) w - dirichletM V x₀ (x₀ + n + 1) z‖ ≤
        (M / r') * ‖w - z‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le
        (fun ξ hξ ↦ (differentiableOn_dirichletM hV (b := x₀ + n + 1)
          (by linarith [Nat.cast_nonneg (α := ℝ) n])).differentiableAt
          (hU.mem_nhds (hr_sub (hr'_sub hξ))))
        (fun ξ hξ ↦ ?_) (convex_closedBall lam₀ r') hz hw_ball
      have hball_sub : Metric.closedBall ξ r' ⊆ Metric.closedBall lam₀ r := by
        intro ζ hζ; rw [Metric.mem_closedBall] at hξ hζ ⊢
        dsimp only [r'] at hξ hζ
        linarith [dist_triangle ζ ξ lam₀, add_halves r]
      have hd := (differentiableOn_dirichletM hV (b := x₀ + n + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])).mono (hball_sub.trans hr_sub)
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr'_pos
        ⟨hd.mono Metric.ball_subset_closedBall,
          by rw [closure_ball ξ hr'_pos.ne']; exact hd.continuousOn⟩
        fun ζ hζ ↦ hF_bound n ζ (hball_sub (Metric.sphere_subset_closedBall hζ))
    have hM_nn : 0 ≤ M := le_max_right B 0
    have hlt := mul_lt_mul_of_pos_left hw_mem (by positivity : 0 < M / r' + 1)
    rw [mul_div_cancel₀ ε (by positivity)] at hlt
    rw [norm_sub_rev] at hlip
    nlinarith [norm_nonneg (w - z)]
  have hunif := hequi.tendstoUniformlyOn_of_tendsto (isCompact_closedBall lam₀ r') fun z hz ↦
    (tendsto_dirichletM_weylMPlus hV hlp (hr_sub (hr'_sub hz)) x₀).comp
      ((tendsto_atTop_add_const_left atTop x₀ tendsto_natCast_atTop_atTop).atTop_add
        tendsto_const_nhds)
  intro u hu
  exact Filter.mem_of_superset
    (Filter.prod_mem_prod (hunif u hu)
      (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds lam₀ hr'_pos)))
    fun ⟨n, z⟩ ⟨h1, h2⟩ ↦ h1 z h2

/-- **Holomorphy of `weylMPlus` on `ℂ \ ℝ`** in the limit-point case at `+∞`. -/
theorem differentiableOn_weylMPlus {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointPos V) (x₀ : ℝ) :
    DifferentiableOn ℂ (weylMPlus V x₀) {lam : ℂ | lam.im ≠ 0} :=
  (tendstoLocallyUniformlyOn_dirichletM_weylMPlus hV hlp x₀).differentiableOn
    (Eventually.of_forall fun n ↦ differentiableOn_dirichletM hV (b := x₀ + n + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (isOpen_ne_fun Complex.continuous_im continuous_const)

/-- **Holomorphy of `weylMMinus` on `ℂ \ ℝ`** in the limit-point case at `-∞`. -/
theorem differentiableOn_weylMMinus {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointNeg V) (x₀ : ℝ) :
    DifferentiableOn ℂ (weylMMinus V x₀) {lam : ℂ | lam.im ≠ 0} :=
  DifferentiableOn.congr
    (differentiableOn_weylMPlus (locallyIntegrable_reflect_center hV x₀)
      ((isLimitPointNeg_iff_reflect V x₀).mp hlp) x₀).neg
    fun lam _ ↦ weylMMinus_def V x₀ lam

end Holomorphy

/-! ### 5. Logarithmic Derivative Along Weyl Solutions and Riccati Equation -/

section Riccati

/-- Under `IsLimitPointPos V`, the right Weyl solution `weylSolPlus V x₀ lam x` never vanishes
at any `x : ℝ` for `lam.im ≠ 0`. -/
theorem weylSolPlus_ne_zero {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointPos V) {lam : ℂ} (hlam : lam.im ≠ 0) (x₀ x : ℝ) :
    weylSolPlus V x₀ lam x ≠ 0 := by
  intro hzero
  have hψ_sol := isSchrodingerSolOn_weylSolPlus hV x₀ lam
  have hψ_Lp : MemLp (weylSolPlus V x₀ lam) 2 (volume.restrict (Ici x)) :=
    (memLp_Ici_iff_of_cont hψ_sol.continuous x₀ x).mp (memLp_weylSolPlus hV hlam x₀)
  have hlin : ∀ y : ℝ, weylSolPlus V x₀ lam y =
      weylSolPlusDeriv V x₀ lam x * phiSol V x lam y := fun y ↦ by
    have h1 := (eq_linear_comb_theta_phi hV hψ_sol (subset_univ (uIcc x y))).1
    rw [hzero, zero_mul, zero_add] at h1; exact h1
  have hc_ne : weylSolPlusDeriv V x₀ lam x ≠ 0 := fun hc0 ↦ by
    have h1 := hlin x₀; rw [weylSolPlus_self, hc0, zero_mul] at h1; exact one_ne_zero h1
  have hφ_Lp : MemLp (phiSol V x lam) 2 (volume.restrict (Ici x)) := by
    have hsmul := hψ_Lp.const_smul (weylSolPlusDeriv V x₀ lam x)⁻¹
    rwa [show (weylSolPlusDeriv V x₀ lam x)⁻¹ • weylSolPlus V x₀ lam = phiSol V x lam from
      funext fun y ↦ by simp only [Pi.smul_apply, smul_eq_mul, hlin y, inv_mul_cancel_left₀ hc_ne]]
      at hsmul
  exact not_memLp_phiSol_of_isLimitPointPos hV hlp hlam x hφ_Lp

/-- Under `IsLimitPointPos V`, `weylMPlus V x lam` equals the logarithmic derivative
`weylSolPlusDeriv V x₀ lam x / weylSolPlus V x₀ lam x` at every `x : ℝ` (`lam.im ≠ 0`). -/
theorem eq_weylMPlus_of_weylSolPlus {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointPos V) {lam : ℂ} (hlam : lam.im ≠ 0) (x₀ x : ℝ) :
    weylMPlus V x lam = weylSolPlusDeriv V x₀ lam x / weylSolPlus V x₀ lam x := by
  have hψ_sol := isSchrodingerSolOn_weylSolPlus hV x₀ lam
  exact (eq_weylMPlus_of_memLp hV hlp hlam (hψ_sol.mono (subset_univ _))
    (weylSolPlus_ne_zero hV hlp hlam x₀ x)
    ((memLp_Ici_iff_of_cont hψ_sol.continuous x₀ x).mp (memLp_weylSolPlus hV hlam x₀))).symm

/-- Under `IsLimitPointNeg V`, the left Weyl solution `weylSolMinus V x₀ lam x` never vanishes
at any `x : ℝ` for `lam.im ≠ 0`. -/
theorem weylSolMinus_ne_zero {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointNeg V) {lam : ℂ} (hlam : lam.im ≠ 0) (x₀ x : ℝ) :
    weylSolMinus V x₀ lam x ≠ 0 := by
  have href := weylSolMinus_reflect_eq_weylSolPlus hV x₀ lam (2 * x₀ - x)
  rw [show 2 * x₀ - (2 * x₀ - x) = x by ring] at href; rw [href]
  exact weylSolPlus_ne_zero (locallyIntegrable_reflect_center hV x₀)
    ((isLimitPointNeg_iff_reflect V x₀).mp hlp) hlam x₀ (2 * x₀ - x)

/-- Under `IsLimitPointNeg V`, `weylMMinus V x lam` equals the logarithmic derivative
`weylSolMinusDeriv V x₀ lam x / weylSolMinus V x₀ lam x` at every `x : ℝ` (`lam.im ≠ 0`). -/
theorem eq_weylMMinus_of_weylSolMinus {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointNeg V) {lam : ℂ} (hlam : lam.im ≠ 0) (x₀ x : ℝ) :
    weylMMinus V x lam = weylSolMinusDeriv V x₀ lam x / weylSolMinus V x₀ lam x := by
  have hψ_sol := isSchrodingerSolOn_weylSolMinus hV x₀ lam
  have hψ_Lp : MemLp (weylSolMinus V x₀ lam) 2 (volume.restrict (Iic x)) := by
    rw [memLp_two_Iic_iff_reflect x,
      show (fun y ↦ weylSolMinus V x₀ lam (2 * x - y)) =
        fun y ↦ weylSolMinus V x₀ lam (2 * x₀ - (y + 2 * (x₀ - x))) from
        funext fun y ↦ by congr 1; ring]
    simp_rw [weylSolMinus_reflect_eq_weylSolPlus hV x₀ lam]
    rw [memLp_Ici_shift_add]
    exact (memLp_Ici_iff_of_cont
      (isSchrodingerSolOn_weylSolPlus (locallyIntegrable_reflect_center hV x₀) x₀ lam).continuous
      x₀ (x + 2 * (x₀ - x))).mp
      (memLp_weylSolPlus (locallyIntegrable_reflect_center hV x₀) hlam x₀)
  exact (eq_weylMMinus_of_memLp hV hlp hlam (hψ_sol.mono (subset_univ _))
    (weylSolMinus_ne_zero hV hlp hlam x₀ x) hψ_Lp).symm

/-- **Integral Riccati equation for `weylMPlus`**: under `IsLimitPointPos V` and `lam.im ≠ 0`,
`weylMPlus V b lam - weylMPlus V a lam = ∫ t in a..b, (-weylMPlus V t lam ^ 2 + (V t : ℂ) - lam)`
for all `a, b : ℝ`. -/
theorem riccati_integral_weylMPlus {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointPos V) {lam : ℂ} (hlam : lam.im ≠ 0) (a b : ℝ) :
    weylMPlus V b lam - weylMPlus V a lam =
      ∫ t in a..b, (-weylMPlus V t lam ^ 2 + (V t : ℂ) - lam) := by
  have hψ_sol := isSchrodingerSolOn_weylSolPlus hV 0 lam
  have hψ_ne : ∀ t : ℝ, weylSolPlus V 0 lam t ≠ 0 := weylSolPlus_ne_zero hV hlp hlam 0
  have hm_eq : ∀ t : ℝ, weylMPlus V t lam = weylSolPlusDeriv V 0 lam t / weylSolPlus V 0 lam t :=
    eq_weylMPlus_of_weylSolPlus hV hlp hlam 0
  have hric_of_le : ∀ {c d : ℝ}, c ≤ d →
      weylMPlus V d lam - weylMPlus V c lam =
        ∫ t in c..d, (-weylMPlus V t lam ^ 2 + (V t : ℂ) - lam) := by
    intro c d hcd
    have hibp := (integral_mul_add_mul_of_hasDerivAt hcd
      (fun t ↦ by simpa [neg_div] using ((hψ_sol.hasDerivAt t).fun_inv (hψ_ne t)))
      (hψ_sol.continuous_deriv.neg.div (hψ_sol.continuous.pow 2)
        fun t ↦ pow_ne_zero 2 (hψ_ne t))
      (hψ_sol.intervalIntegrable_of_le (mem_univ c) (mem_univ d) hcd)
      fun t ht ↦ eq_add_of_sub_eq'
        (hψ_sol.deriv_sub_eq_integral_of_le (mem_univ c) (mem_univ t) ht.1)).2
    have hcongr : EqOn (fun t : ℝ ↦
        (weylSolPlus V 0 lam t)⁻¹ * (((V t : ℂ) - lam) * weylSolPlus V 0 lam t) +
          (-weylSolPlusDeriv V 0 lam / weylSolPlus V 0 lam ^ 2) t * weylSolPlusDeriv V 0 lam t)
        (fun t : ℝ ↦ -weylMPlus V t lam ^ 2 + (V t : ℂ) - lam) (uIcc c d) := fun t _ ↦ by
      dsimp only [Pi.div_apply, Pi.neg_apply, Pi.pow_apply]
      rw [hm_eq t]; field_simp [hψ_ne t]; ring
    rw [intervalIntegral.integral_congr hcongr] at hibp
    rw [hibp, hm_eq d, hm_eq c]; field_simp [hψ_ne d, hψ_ne c]
  rcases le_total a b with hab | hba
  · exact hric_of_le hab
  · rw [intervalIntegral.integral_symm, ← hric_of_le hba]; ring

/-- **Differential Riccati equation for `weylMPlus`**: under `IsLimitPointPos V` and
`lam.im ≠ 0`, at every continuity point `x` of `V`, `t ↦ weylMPlus V t lam` is differentiable
with derivative `-weylMPlus V x lam ^ 2 + (V x : ℂ) - lam`. -/
theorem hasDerivAt_weylMPlus {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointPos V) {lam : ℂ} (hlam : lam.im ≠ 0) {x : ℝ}
    (hVx : ContinuousAt V x) :
    HasDerivAt (fun t ↦ weylMPlus V t lam)
      (-weylMPlus V x lam ^ 2 + (V x : ℂ) - lam) x := by
  have hψ_sol := isSchrodingerSolOn_weylSolPlus hV 0 lam
  have hm_cont : Continuous (fun t : ℝ ↦ weylMPlus V t lam) := by
    rw [show (fun t : ℝ ↦ weylMPlus V t lam) =
      fun t : ℝ ↦ weylSolPlusDeriv V 0 lam t / weylSolPlus V 0 lam t from
      funext (eq_weylMPlus_of_weylSolPlus hV hlp hlam 0)]
    exact hψ_sol.continuous_deriv.div hψ_sol.continuous (weylSolPlus_ne_zero hV hlp hlam 0)
  let g : ℝ → ℂ := fun t ↦ -weylMPlus V t lam ^ 2 + (V t : ℂ) - lam
  have heq_fn : (fun s : ℝ ↦ weylMPlus V 0 lam + ∫ t in (0 : ℝ)..s, g t) =
      fun s : ℝ ↦ weylMPlus V s lam := by
    ext s; rw [← riccati_integral_weylMPlus hV hlp hlam 0 s]; ring
  exact ((intervalIntegral.integral_hasDerivAt_right
    ((((hm_cont.pow 2).neg.intervalIntegrable 0 x).add
      ((intervalIntegrable_ofReal_of_loc hV 0 x).sub intervalIntegrable_const)).congr
      fun t _ ↦ by dsimp [g]; ring)
    (((hm_cont.pow 2).neg.aestronglyMeasurable.add
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hV.aestronglyMeasurable)).sub
      aestronglyMeasurable_const).stronglyMeasurableAtFilter
    ((((hm_cont.pow 2).neg.continuousAt).add
      (Complex.continuous_ofReal.continuousAt.comp hVx)).sub continuousAt_const)).const_add
    (weylMPlus V 0 lam)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ congrFun heq_fn.symm s)

end Riccati


end TitchmarshWeyl
