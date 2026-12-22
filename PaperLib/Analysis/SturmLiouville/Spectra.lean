module

public import PaperLib.Analysis.SturmLiouville.SpectralAsymptotics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.LinearCombination
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Regular Sturm–Liouville Boundary-Value Spectra

Boundary-value eigenpairs and spectra for the regular Sturm–Liouville equation
$-y'' + q(x) y = \lambda y$ on $[0, L]$ with real-valued potential $q \in L^2(0, L)$ under
Dirichlet–Dirichlet and Neumann–Dirichlet boundary conditions, proved under standard Lean axioms.

## Main declarations

* Reality of derivatives for real $\rho^2$:
  `SturmLiouville.cauchySolDeriv_im_eq_zero_of_sq_im_eq_zero`,
  `SturmLiouville.phiDeriv_im_eq_zero_of_sq_im_eq_zero`,
  `SturmLiouville.sinDeriv_im_eq_zero_of_sq_im_eq_zero`,
  `SturmLiouville.termDeriv_im_eq_zero_of_sq_im_eq_zero`.
* Regular boundary-value spectra:
  `SturmLiouville.IsDirichletDirichletEigenpair`,
  `SturmLiouville.IsDirichletDirichletEigenvalue`,
  `SturmLiouville.IsNeumannDirichletEigenpair`,
  `SturmLiouville.IsNeumannDirichletEigenvalue`.
* Characteristic-function equivalences and eigenspace simplicity:
  `SturmLiouville.isDirichletDirichletEigenpair_sinSol`,
  `SturmLiouville.eq_smul_sinSol_of_isDirichletDirichletEigenpair`,
  `SturmLiouville.isDirichletDirichletEigenvalue_iff_sinSol_eq_zero`,
  `SturmLiouville.isDirichletDirichletEigenvalue_iff_termSol_zero_eq_zero`,
  `SturmLiouville.isNeumannDirichletEigenpair_phiSol`,
  `SturmLiouville.eq_smul_phiSol_of_isNeumannDirichletEigenpair`,
  `SturmLiouville.isNeumannDirichletEigenvalue_iff_phiSol_eq_zero`.
* Reality of eigenvalues and endpoint non-vanishing:
  `SturmLiouville.im_eq_zero_of_isDirichletDirichletEigenvalue`,
  `SturmLiouville.im_eq_zero_of_isNeumannDirichletEigenvalue`,
  `SturmLiouville.im_sq_eq_zero_of_sinSol_end_eq_zero`,
  `SturmLiouville.im_sq_eq_zero_of_phiSol_end_eq_zero`,
  `SturmLiouville.sinDeriv_end_ne_zero_of_sinSol_end_eq_zero`,
  `SturmLiouville.phiDeriv_end_ne_zero_of_phiSol_end_eq_zero`,
  `SturmLiouville.sinSol_end_ne_zero_of_phiSol_end_eq_zero`.
* Right-endpoint normalization and spectral multiplier:
  `SturmLiouville.isCaratheodorySol_with_termDeriv`,
  `SturmLiouville.phiSol_eq_phiDeriv_end_mul_termSol`,
  `SturmLiouville.inv_phiDeriv_end_eq_termSol_zero`,
  `SturmLiouville.termSol_zero_ne_zero_of_phiSol_end_eq_zero`,
  `SturmLiouville.phiDeriv_end_im_eq_zero_of_phiSol_end_eq_zero`.

## References

* Sergei A. Avdonin, Kira V. Khmelnytskaya, Vladislav V. Kravchenko, *Recovery of a potential on
  a quantum star graph from Weyl's matrix*, arXiv:2210.15536 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace SturmLiouville

/-! ### Private integration, reflection, and Carathéodory derivative helpers -/

private lemma measurePreserving_sub_left_Ioo {L : ℝ} :
    MeasurePreserving (fun u : ℝ ↦ L - u) (volume.restrict (Ioo 0 L))
      (volume.restrict (Ioo 0 L)) := by
  have hpre : (fun u : ℝ ↦ L - u) ⁻¹' Ioo 0 L = Ioo 0 L := by
    ext u; simp [mem_Ioo]
  have hsub : Measure.map (fun u : ℝ ↦ L - u) volume = volume :=
    (Measure.measurePreserving_sub_left volume L).map_eq
  have hmeas : Measurable (fun u : ℝ ↦ L - u) := measurable_const.sub measurable_id
  have hrm := Measure.restrict_map hmeas (measurableSet_Ioo (a := (0 : ℝ)) (b := L)) (μ := volume)
  refine ⟨hmeas, ?_⟩
  nth_rw 1 [← hpre]
  rw [← hrm, hsub]

private lemma memLp_reflect {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    MemLp (fun u : ℝ ↦ q (L - u)) 2 (volume.restrict (Ioo 0 L)) :=
  hq.comp_measurePreserving measurePreserving_sub_left_Ioo

private lemma integrableOn_Icc_of_memLp_two {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    IntegrableOn q (Icc 0 L) volume := by
  have hfin : Fact (volume (Ioo 0 L) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have h1 : IntegrableOn q (Ioo 0 L) volume := hq.integrable one_le_two
  rwa [integrableOn_Icc_iff_integrableOn_Ioo]

private lemma intervalIntegrable_q {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable q volume a b := by
  have hIcc : IntegrableOn q (Icc 0 L) volume := integrableOn_Icc_of_memLp_two hq
  rw [intervalIntegrable_iff]
  exact hIcc.mono_set (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb))

private lemma intervalIntegrable_q_complex {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable (fun t ↦ (q t : ℂ)) volume a b := by
  have h := intervalIntegrable_q hq ha hb
  exact ⟨Complex.ofRealCLM.integrable_comp h.1, Complex.ofRealCLM.integrable_comp h.2⟩

private lemma cosh_le_cosh_of_abs_le {a b : ℝ} (h : |a| ≤ |b|) : Real.cosh a ≤ Real.cosh b := by
  have h1 : 0 ≤ (Real.exp |b| - Real.exp |a|) * (1 - Real.exp (-(|a| + |b|))) :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have h_exp (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : (Real.exp |b| - Real.exp |a|) * (1 - Real.exp (-(|a| + |b|))) =
      (Real.exp |b| + Real.exp (-|b|)) - (Real.exp |a| + Real.exp (-|a|)) := by
    rw [neg_add, Real.exp_add]
    linear_combination -Real.exp (-|a|) * h_exp |b| + Real.exp (-|b|) * h_exp |a|
  rw [← Real.cosh_abs a, ← Real.cosh_abs b, Real.cosh_eq, Real.cosh_eq]
  linarith

private lemma hasDerivWithinAt_integral_zero {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) :
    HasDerivWithinAt (fun x ↦ ∫ t in (0 : ℝ)..x, f t) (f 0) (Icc 0 L) 0 := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hf_int : IntervalIntegrable f volume 0 L :=
    (hf.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf 0 h0L) (ε / 2) (half_pos hε)
  have hmem : (Icc 0 L \ {0}) ∩ Metric.ball 0 δ ∈ 𝓝[Icc 0 L \ {0}] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ0))
  filter_upwards [hmem] with x hx
  rcases hx with ⟨⟨hxIcc, hxne⟩, hxball⟩
  have hx_pos : 0 < x := lt_of_le_of_ne hxIcc.1 (Ne.symm hxne)
  rw [slope_def_module, intervalIntegral.integral_same, sub_zero, sub_zero, dist_eq_norm]
  have hsub_eq : x⁻¹ • (∫ t in (0 : ℝ)..x, f t) - f 0 =
      x⁻¹ • (∫ t in (0 : ℝ)..x, (f t - f 0)) := by
    have hfx_int : IntervalIntegrable f volume 0 x :=
      hf_int.mono_set (uIcc_subset_Icc (mem_uIcc_of_le h0L.1 h0L.2)
        (mem_uIcc_of_le hxIcc.1 hxIcc.2))
    rw [intervalIntegral.integral_sub hfx_int intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
      inv_mul_cancel₀ hx_pos.ne', one_smul]
  rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos]
  have hbound : ‖∫ t in (0 : ℝ)..x, (f t - f 0)‖ ≤ (ε / 2) * |x - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hx_pos.le] at ht
    have htIcc : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.trans hxIcc.2⟩
    have htdist : dist t 0 < δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hxball
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_lt hxball
    rw [← dist_eq_norm]
    exact (hδ htIcc htdist).le
  rw [sub_zero, abs_of_pos hx_pos] at hbound
  have hle : x⁻¹ * ‖∫ t in (0 : ℝ)..x, (f t - f 0)‖ ≤ ε / 2 := by
    calc x⁻¹ * ‖∫ t in (0 : ℝ)..x, (f t - f 0)‖
        ≤ x⁻¹ * ((ε / 2) * x) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hx_pos.le)
      _ = ε / 2 := by field_simp [hx_pos.ne']
  linarith

private lemma isCaratheodorySol_with_cauchySolDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) :
    ContinuousOn (cauchySolDeriv q ρ a b) (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, cauchySol q ρ a b x =
        cauchySol q ρ a b 0 + ∫ t in (0 : ℝ)..x, cauchySolDeriv q ρ a b t) ∧
      (∀ x ∈ Icc 0 L, cauchySolDeriv q ρ a b x =
        cauchySolDeriv q ρ a b 0 +
          ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t) := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  rcases isCaratheodorySol_cauchySol hL hq ρ a b with ⟨y', hy'_cont, hy_int, hy'_int⟩
  have hy'0 : y' 0 = b := by
    have hderiv_int : HasDerivWithinAt (cauchySol q ρ a b) (y' 0) (Icc 0 L) 0 := by
      have h1 : HasDerivWithinAt (fun x ↦ cauchySol q ρ a b 0 + ∫ t in (0 : ℝ)..x, y' t)
          (0 + y' 0) (Icc 0 L) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Icc 0 L) _).add
          (hasDerivWithinAt_integral_zero hL hy'_cont)
      rw [zero_add] at h1
      exact h1.congr (fun x hx ↦ hy_int x hx) (hy_int 0 h0L)
    have hderiv_base : HasDerivWithinAt (cauchyBase ρ a b) b (Icc 0 L) 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ a * cos (ρ * x)) 0 0 := by
        have h1C : HasDerivAt (fun z : ℂ ↦ a * cos (ρ * z)) 0 0 := by
          have hc : HasDerivAt (fun z : ℂ ↦ ρ * z) ρ 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_mul ρ
          have hcos := (Complex.hasDerivAt_cos (ρ * 0)).comp (0 : ℂ) hc
          simpa using hcos.const_mul a
        simpa using h1C.comp_ofReal
      have h2 : HasDerivAt (fun x : ℝ ↦ b * (x : ℂ) * sphericalBesselJ 0 (ρ * x)) b 0 := by
        have h2C : HasDerivAt (fun z : ℂ ↦ b * z * sphericalBesselJ 0 (ρ * z)) b 0 := by
          have hz : HasDerivAt (fun z : ℂ ↦ b * z) b 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_mul b
          have hj : HasDerivAt (fun z : ℂ ↦ sphericalBesselJ 0 (ρ * z)) 0 0 := by
            have hlin : HasDerivAt (fun z : ℂ ↦ ρ * z) ρ 0 := by
              simpa using (hasDerivAt_id (0 : ℂ)).const_mul ρ
            have hj0 : HasDerivAt (sphericalBesselJ 0) 0 (ρ * 0) := by
              simpa using Complex.hasDerivAt_sphericalBesselJ_zero 0
            have hcomp := hj0.comp (0 : ℂ) hlin
            simpa [Function.comp_def] using hcomp
          have hprod := hz.fun_mul hj
          simpa [Complex.sphericalBesselJ_zero_arg] using hprod
        simpa using h2C.comp_ofReal
      have hadd : HasDerivAt (cauchyBase ρ a b) (0 + b) 0 := by
        convert h1.add h2 using 1
        ext x; simp [cauchyBase_def]
      rw [zero_add] at hadd
      exact hadd.hasDerivWithinAt
    have hderiv_duh :
        HasDerivWithinAt (duhamelStep q ρ (cauchySol q ρ a b)) 0 (Icc 0 L) 0 := by
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hduh0 : duhamelStep q ρ (cauchySol q ρ a b) 0 = 0 := by simp [duhamelStep_def]
      have hy_cont : ContinuousOn (cauchySol q ρ a b) (Icc 0 L) :=
        continuousOn_cauchySol hL hq ρ a b
      obtain ⟨C_y, hC_y⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
      let M_y : ℝ := max C_y 0
      let M_K : ℝ := Real.cosh (|ρ.im| * L)
      have hqabs_int : IntervalIntegrable (fun s ↦ |q s|) volume 0 L :=
        (intervalIntegrable_q hq h0L hLL).abs
      have hQ_cont : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, |q s|) (Icc 0 L) := by
        rw [← uIcc_of_le hL.le]
        exact (hqabs_int.absolutelyContinuousOnInterval_intervalIntegral'
          left_mem_uIcc).continuousOn
      have hQ_tend : Tendsto (fun x ↦ (M_K * M_y) * ∫ s in (0 : ℝ)..x, |q s|)
          (𝓝[Icc 0 L \ {0}] (0 : ℝ)) (𝓝 0) := by
        have ht : Tendsto (fun x ↦ ∫ s in (0 : ℝ)..x, |q s|)
            (𝓝[Icc 0 L \ {0}] (0 : ℝ)) (𝓝 (∫ s in (0 : ℝ)..(0 : ℝ), |q s|)) :=
          (hQ_cont 0 h0L).tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
        simpa using ht.const_mul (M_K * M_y)
      refine squeeze_zero_norm' ?_ hQ_tend
      filter_upwards [self_mem_nhdsWithin] with x hx
      rcases hx with ⟨hxIcc, hxne⟩
      have hx_pos : 0 < x := lt_of_le_of_ne hxIcc.1 (Ne.symm hxne)
      rw [slope_def_module, hduh0, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hx_pos, duhamelStep_def]
      have hbound : ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) *
          sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ)) * (q s : ℂ) * cauchySol q ρ a b s‖ ≤
          x * (M_K * M_y) * ∫ s in (0 : ℝ)..x, |q s| := by
        calc ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) *
                sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ)) * (q s : ℂ) * cauchySol q ρ a b s‖
            ≤ ∫ s in (0 : ℝ)..x, ‖((x - s : ℝ) : ℂ) *
                sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ)) * (q s : ℂ) * cauchySol q ρ a b s‖ :=
              intervalIntegral.norm_integral_le_integral_norm hx_pos.le
          _ ≤ ∫ s in (0 : ℝ)..x, (x * (M_K * M_y)) * |q s| := by
              refine intervalIntegral.integral_mono_on hx_pos.le ?_ ?_ fun s hs ↦ ?_
              · have h_int : IntervalIntegrable (fun s ↦ ((x - s : ℝ) : ℂ) *
                    sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ)) * (q s : ℂ) *
                      cauchySol q ρ a b s) volume 0 x := by
                  have hcont_k : ContinuousOn (fun s : ℝ ↦ ((x - s : ℝ) : ℂ) *
                      sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ)) * cauchySol q ρ a b s)
                      (uIcc 0 x) := by
                    refine ContinuousOn.mul ?_ (hy_cont.mono (uIcc_subset_Icc h0L hxIcc))
                    have h1 : Continuous (fun s : ℝ ↦ ((x - s : ℝ) : ℂ)) :=
                      Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)
                    have h2 : Continuous (fun s : ℝ ↦
                        sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ))) :=
                      (Complex.differentiable_sphericalBesselJ 0).continuous.comp
                        (continuous_const.mul h1)
                    exact (h1.mul h2).continuousOn
                  have hmul := (intervalIntegrable_q_complex hq h0L hxIcc).mul_continuousOn hcont_k
                  exact hmul.congr fun s _ ↦ by ring
                exact h_int.norm
              · exact (hqabs_int.mono_set (uIcc_subset_Icc (mem_uIcc_of_le h0L.1 h0L.2)
                  (mem_uIcc_of_le hxIcc.1 hxIcc.2))).const_mul _
              · have hsIcc : s ∈ Icc 0 L := ⟨hs.1, hs.2.trans hxIcc.2⟩
                have hu : (x - s) / x ∈ Icc (-1 : ℝ) 1 := by
                  refine ⟨?_, (div_le_one hx_pos).mpr (by linarith [hs.1])⟩
                  have : 0 ≤ (x - s) / x := div_nonneg (sub_nonneg.mpr hs.2) hx_pos.le
                  linarith
                have hker := Complex.norm_mul_sphericalBesselJ_zero_le_cosh (ρ * (x : ℂ)) hu
                have harg : ρ * (x : ℂ) * (((x - s) / x : ℝ) : ℂ) = ρ * ((x - s : ℝ) : ℂ) := by
                  push_cast; field_simp [hx_pos.ne']
                rw [harg] at hker
                have hker_x : ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ))‖ ≤
                    x * M_K := by
                  have hrew : ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ)) =
                      (x : ℂ) * ((((x - s) / x : ℝ) : ℂ) *
                        sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ))) := by
                    push_cast; field_simp [hx_pos.ne']
                  rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
                  refine mul_le_mul_of_nonneg_left (hker.trans ?_) hx_pos.le
                  refine cosh_le_cosh_of_abs_le ?_
                  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
                    abs_mul, abs_of_pos hx_pos, abs_of_nonneg (mul_nonneg (abs_nonneg _) hL.le)]
                  exact mul_le_mul_of_nonneg_left hxIcc.2 (abs_nonneg _)
                have hy_le : ‖cauchySol q ρ a b s‖ ≤ M_y :=
                  (hC_y s hsIcc).trans (le_max_left _ _)
                have hMK_nn : 0 ≤ M_K := (Real.cosh_pos _).le
                have hMy_nn : 0 ≤ M_y := le_max_right _ _
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
                calc ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x - s : ℝ) : ℂ))‖ * |q s| *
                        ‖cauchySol q ρ a b s‖
                    ≤ (x * M_K) * |q s| * M_y := mul_le_mul
                      (mul_le_mul_of_nonneg_right hker_x (abs_nonneg _)) hy_le (norm_nonneg _)
                      (mul_nonneg (mul_nonneg hx_pos.le hMK_nn) (abs_nonneg _))
                  _ = x * (M_K * M_y) * |q s| := by ring
          _ = x * (M_K * M_y) * ∫ s in (0 : ℝ)..x, |q s| :=
              intervalIntegral.integral_const_mul _ _
      simp only [Complex.ofReal_sub] at hbound ⊢
      calc x⁻¹ * ‖∫ s in (0 : ℝ)..x, ((x : ℂ) - (s : ℂ)) *
              sphericalBesselJ 0 (ρ * ((x : ℂ) - (s : ℂ))) * (q s : ℂ) * cauchySol q ρ a b s‖
          ≤ x⁻¹ * (x * (M_K * M_y) * ∫ s in (0 : ℝ)..x, |q s|) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hx_pos.le)
        _ = (M_K * M_y) * ∫ s in (0 : ℝ)..x, |q s| := by field_simp [hx_pos.ne']
    have hderiv_duh_sum : HasDerivWithinAt (cauchySol q ρ a b) b (Icc 0 L) 0 := by
      have hadd := hderiv_base.add hderiv_duh
      rw [add_zero] at hadd
      exact hadd.congr (fun x hx ↦ cauchySol_eq_duhamel hL hq ρ a b hx)
        (cauchySol_eq_duhamel hL hq ρ a b h0L)
    exact UniqueDiffWithinAt.eq_deriv (Icc 0 L) (uniqueDiffOn_Icc hL 0 h0L)
      hderiv_int hderiv_duh_sum
  have heq : EqOn (cauchySolDeriv q ρ a b) y' (Icc 0 L) := fun x hx ↦ by
    rw [hy'_int x hx, hy'0, cauchySolDeriv_def]
  refine ⟨hy'_cont.congr heq, ?_, ?_⟩
  · intro x hx
    rw [hy_int x hx]
    congr 1
    exact intervalIntegral.integral_congr fun t ht ↦ (heq (uIcc_subset_Icc h0L hx ht)).symm
  · intro x hx
    rw [heq hx, hy'_int x hx, hy'0, cauchySolDeriv_zero_point]

private lemma isCaratheodorySol_with_phiDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    ContinuousOn (phiDeriv q ρ) (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, phiSol q ρ x = phiSol q ρ 0 + ∫ t in (0 : ℝ)..x, phiDeriv q ρ t) ∧
      (∀ x ∈ Icc 0 L, phiDeriv q ρ x =
        phiDeriv q ρ 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * phiSol q ρ t) :=
  isCaratheodorySol_with_cauchySolDeriv hL hq ρ 1 0

private lemma isCaratheodorySol_with_sinDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    ContinuousOn (sinDeriv q ρ) (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, sinSol q ρ x = sinSol q ρ 0 + ∫ t in (0 : ℝ)..x, sinDeriv q ρ t) ∧
      (∀ x ∈ Icc 0 L, sinDeriv q ρ x =
        sinDeriv q ρ 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * sinSol q ρ t) :=
  isCaratheodorySol_with_cauchySolDeriv hL hq ρ 0 1

private lemma cauchySol_smul {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ c a b : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    cauchySol q ρ (c * a) (c * b) x = c * cauchySol q ρ a b x := by
  rcases isCaratheodorySol_with_cauchySolDeriv hL hq ρ a b with ⟨hy'_cont, hy_int, hy'_int⟩
  have h1 : ContinuousOn (fun t ↦ c * cauchySolDeriv q ρ a b t) (Icc 0 L) :=
    continuousOn_const.mul hy'_cont
  have h2 : ∀ z ∈ Icc 0 L, c * cauchySol q ρ a b z =
      c * cauchySol q ρ a b 0 + ∫ t in (0 : ℝ)..z, c * cauchySolDeriv q ρ a b t := by
    intro z hz
    rw [intervalIntegral.integral_const_mul, ← mul_add, ← hy_int z hz]
  have h3 : ∀ z ∈ Icc 0 L, c * cauchySolDeriv q ρ a b z =
      c * cauchySolDeriv q ρ a b 0 +
        ∫ t in (0 : ℝ)..z, ((q t : ℂ) - ρ ^ 2) * (c * cauchySol q ρ a b t) := by
    intro z hz
    have hcongr : (∫ t in (0 : ℝ)..z, ((q t : ℂ) - ρ ^ 2) * (c * cauchySol q ρ a b t)) =
        ∫ t in (0 : ℝ)..z, c * (((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_const_mul, ← mul_add, ← hy'_int z hz]
  have huniq := eq_cauchySol_of_isCaratheodorySol hL hq ρ h1 h2 h3 x hx
  simpa [cauchySol_zero_point, cauchySolDeriv_zero_point] using huniq.symm

/-! ### Part 1: Reality of derivatives for real $\rho^2$ -/

/-- Reality of the derivative $y'(\rho, a, b; x)$ when $\rho^2 \in \mathbb{R}$ and
$a, b \in \mathbb{R}$. -/
theorem cauchySolDeriv_im_eq_zero_of_sq_im_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ a b : ℂ}
    (hρ : (ρ ^ 2).im = 0) (ha : a.im = 0) (hb : b.im = 0) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (cauchySolDeriv q ρ a b x).im = 0 := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hy_cont : ContinuousOn (cauchySol q ρ a b) (Icc 0 L) :=
    continuousOn_cauchySol hL hq ρ a b
  have hint : IntervalIntegrable
      (fun t ↦ ((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t) volume 0 x :=
    ((intervalIntegrable_q_complex hq h0L hx).sub intervalIntegrable_const).mul_continuousOn
      (hy_cont.mono (uIcc_subset_Icc h0L hx))
  have hcomm : (∫ t in (0 : ℝ)..x, (((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t).im) =
      (∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t).im :=
    Complex.imCLM.intervalIntegral_comp_comm hint
  rw [cauchySolDeriv_def, add_im, hb, zero_add, ← hcomm]
  have hzero : (∫ t in (0 : ℝ)..x, (((q t : ℂ) - ρ ^ 2) * cauchySol q ρ a b t).im) =
      ∫ t in (0 : ℝ)..x, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have htL : t ∈ Icc 0 L := uIcc_subset_Icc h0L hx ht
    have hyt : (cauchySol q ρ a b t).im = 0 :=
      cauchySol_im_eq_zero_of_sq_im_eq_zero hL hq hρ ha hb htL
    simp [Complex.mul_im, hρ, hyt]
  rw [hzero, intervalIntegral.integral_zero]

/-- Reality of $\varphi'(\rho, x)$ when $\rho^2 \in \mathbb{R}$. -/
theorem phiDeriv_im_eq_zero_of_sq_im_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (hρ : (ρ ^ 2).im = 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    (phiDeriv q ρ x).im = 0 := by
  rw [phiDeriv_def]
  exact cauchySolDeriv_im_eq_zero_of_sq_im_eq_zero hL hq hρ (by simp) (by simp) hx

/-- Reality of $S'(\rho, x)$ when $\rho^2 \in \mathbb{R}$. -/
theorem sinDeriv_im_eq_zero_of_sq_im_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (hρ : (ρ ^ 2).im = 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    (sinDeriv q ρ x).im = 0 := by
  rw [sinDeriv_def]
  exact cauchySolDeriv_im_eq_zero_of_sq_im_eq_zero hL hq hρ (by simp) (by simp) hx

/-- Reality of $T'(\rho, x)$ when $\rho^2 \in \mathbb{R}$. -/
theorem termDeriv_im_eq_zero_of_sq_im_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (hρ : (ρ ^ 2).im = 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    (termDeriv q L ρ x).im = 0 := by
  rw [termDeriv_def]
  exact sinDeriv_im_eq_zero_of_sq_im_eq_zero hL (memLp_reflect hq) hρ
    ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩

/-! ### Part 2: Regular Dirichlet–Dirichlet and Neumann–Dirichlet boundary-value spectra -/

/-- A regular Dirichlet–Dirichlet eigenpair $(\lambda, y)$ for $-y'' + q(x) y = \lambda y$ on
$[0, L]$: $y$ is a nontrivial Carathéodory solution satisfying $y(0) = 0$ and $y(L) = 0$. -/
def IsDirichletDirichletEigenpair (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) (y : ℝ → ℂ) : Prop :=
  (∃ y' : ℝ → ℂ, ContinuousOn y' (Icc 0 L) ∧
    (∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t) ∧
    (∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t)) ∧
    (∃ x ∈ Icc 0 L, y x ≠ 0) ∧ y 0 = 0 ∧ y L = 0

/-- Unapplied definitional equality for `IsDirichletDirichletEigenpair`. -/
theorem isDirichletDirichletEigenpair_def :
    IsDirichletDirichletEigenpair = fun (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) (y : ℝ → ℂ) ↦
      (∃ y' : ℝ → ℂ, ContinuousOn y' (Icc 0 L) ∧
        (∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t) ∧
        (∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t)) ∧
        (∃ x ∈ Icc 0 L, y x ≠ 0) ∧ y 0 = 0 ∧ y L = 0 := by
  rfl

/-- Characterization of `IsDirichletDirichletEigenpair`. -/
@[simp] theorem isDirichletDirichletEigenpair_iff (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) (y : ℝ → ℂ) :
    IsDirichletDirichletEigenpair q L lam y ↔
      (∃ y' : ℝ → ℂ, ContinuousOn y' (Icc 0 L) ∧
        (∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t) ∧
        (∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t)) ∧
        (∃ x ∈ Icc 0 L, y x ≠ 0) ∧ y 0 = 0 ∧ y L = 0 :=
  Iff.rfl

/-- A regular Dirichlet–Dirichlet eigenvalue $\lambda \in \mathbb{C}$ of $-y'' + q(x) y = \lambda y$
on $[0, L]$. -/
def IsDirichletDirichletEigenvalue (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) : Prop :=
  ∃ y : ℝ → ℂ, IsDirichletDirichletEigenpair q L lam y

/-- Unapplied definitional equality for `IsDirichletDirichletEigenvalue`. -/
theorem isDirichletDirichletEigenvalue_def :
    IsDirichletDirichletEigenvalue = fun (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) ↦
      ∃ y : ℝ → ℂ, IsDirichletDirichletEigenpair q L lam y := by
  rfl

/-- Characterization of `IsDirichletDirichletEigenvalue`. -/
@[simp] theorem isDirichletDirichletEigenvalue_iff (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) :
    IsDirichletDirichletEigenvalue q L lam ↔
      ∃ y : ℝ → ℂ, IsDirichletDirichletEigenpair q L lam y :=
  Iff.rfl

/-- A regular Neumann–Dirichlet eigenpair $(\lambda, y)$ for $-y'' + q(x) y = \lambda y$ on
$[0, L]$: $y$ is a nontrivial Carathéodory solution satisfying $y'(0) = 0$ and $y(L) = 0$. -/
def IsNeumannDirichletEigenpair (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) (y : ℝ → ℂ) : Prop :=
  (∃ y' : ℝ → ℂ, ContinuousOn y' (Icc 0 L) ∧
    (∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t) ∧
    (∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t) ∧
    y' 0 = 0) ∧
    (∃ x ∈ Icc 0 L, y x ≠ 0) ∧ y L = 0

/-- Unapplied definitional equality for `IsNeumannDirichletEigenpair`. -/
theorem isNeumannDirichletEigenpair_def :
    IsNeumannDirichletEigenpair = fun (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) (y : ℝ → ℂ) ↦
      (∃ y' : ℝ → ℂ, ContinuousOn y' (Icc 0 L) ∧
        (∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t) ∧
        (∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t) ∧
        y' 0 = 0) ∧
        (∃ x ∈ Icc 0 L, y x ≠ 0) ∧ y L = 0 := by
  rfl

/-- Characterization of `IsNeumannDirichletEigenpair`. -/
@[simp] theorem isNeumannDirichletEigenpair_iff (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) (y : ℝ → ℂ) :
    IsNeumannDirichletEigenpair q L lam y ↔
      (∃ y' : ℝ → ℂ, ContinuousOn y' (Icc 0 L) ∧
        (∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t) ∧
        (∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t) ∧
        y' 0 = 0) ∧
        (∃ x ∈ Icc 0 L, y x ≠ 0) ∧ y L = 0 :=
  Iff.rfl

/-- A regular Neumann–Dirichlet eigenvalue $\lambda \in \mathbb{C}$ of $-y'' + q(x) y = \lambda y$
on $[0, L]$. -/
def IsNeumannDirichletEigenvalue (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) : Prop :=
  ∃ y : ℝ → ℂ, IsNeumannDirichletEigenpair q L lam y

/-- Unapplied definitional equality for `IsNeumannDirichletEigenvalue`. -/
theorem isNeumannDirichletEigenvalue_def :
    IsNeumannDirichletEigenvalue = fun (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) ↦
      ∃ y : ℝ → ℂ, IsNeumannDirichletEigenpair q L lam y := by
  rfl

/-- Characterization of `IsNeumannDirichletEigenvalue`. -/
@[simp] theorem isNeumannDirichletEigenvalue_iff (q : ℝ → ℝ) (L : ℝ) (lam : ℂ) :
    IsNeumannDirichletEigenvalue q L lam ↔
      ∃ y : ℝ → ℂ, IsNeumannDirichletEigenpair q L lam y :=
  Iff.rfl

/-! ### Part 3: Characteristic-function equivalences and eigenspace simplicity -/

/-- Whenever $S(\rho, L) = 0$, the fundamental solution $S(\rho, \cdot)$ is a
Dirichlet–Dirichlet eigenfunction with eigenvalue $\rho^2$. -/
theorem isDirichletDirichletEigenpair_sinSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (h0 : sinSol q ρ L = 0) :
    IsDirichletDirichletEigenpair q L (ρ ^ 2) (sinSol q ρ) := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  rcases isCaratheodorySol_with_sinDeriv hL hq ρ with ⟨hs'_cont, hs_int, hs'_int⟩
  refine ⟨⟨sinDeriv q ρ, hs'_cont, hs_int, hs'_int⟩, ?_, sinSol_zero q ρ, h0⟩
  by_contra htriv
  push Not at htriv
  have hderiv_zero : HasDerivWithinAt (sinSol q ρ) 0 (Icc 0 L) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc 0 L) (0 : ℂ)).congr (fun x hx ↦ htriv x hx)
      (htriv 0 h0L)
  have hderiv_one : HasDerivWithinAt (sinSol q ρ) 1 (Icc 0 L) 0 := by
    have h1 : HasDerivWithinAt (fun x ↦ sinSol q ρ 0 + ∫ t in (0 : ℝ)..x, sinDeriv q ρ t)
        (0 + sinDeriv q ρ 0) (Icc 0 L) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Icc 0 L) _).add (hasDerivWithinAt_integral_zero hL hs'_cont)
    rw [zero_add, sinDeriv_zero] at h1
    exact h1.congr (fun x hx ↦ hs_int x hx) (hs_int 0 h0L)
  exact zero_ne_one (UniqueDiffWithinAt.eq_deriv (Icc 0 L) (uniqueDiffOn_Icc hL 0 h0L)
    hderiv_zero hderiv_one)

/-- Every Dirichlet–Dirichlet eigenfunction with eigenvalue $\rho^2$ is a nonzero scalar multiple
of $S(\rho, \cdot)$ on $[0, L]$. -/
theorem eq_smul_sinSol_of_isDirichletDirichletEigenpair {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} {y : ℝ → ℂ}
    (hy : IsDirichletDirichletEigenpair q L (ρ ^ 2) y) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ Icc 0 L, y x = c * sinSol q ρ x := by
  rcases hy with ⟨⟨y', hy'_cont, hy_int, hy'_int⟩, ⟨x₀, hx₀, hyx₀⟩, hy0, _⟩
  refine ⟨y' 0, ?_, fun x hx ↦ ?_⟩
  · intro hc
    have hval := eq_cauchySol_of_isCaratheodorySol hL hq ρ hy'_cont hy_int hy'_int x₀ hx₀
    rw [hy0, hc] at hval
    have hzero : cauchySol q ρ 0 0 x₀ = 0 := by
      simpa using cauchySol_smul hL hq ρ 0 0 0 hx₀
    exact hyx₀ (hval.trans hzero)
  · have hval := eq_cauchySol_of_isCaratheodorySol hL hq ρ hy'_cont hy_int hy'_int x hx
    rw [hy0] at hval
    have hsmul := cauchySol_smul hL hq ρ (y' 0) 0 1 hx
    simp only [mul_zero, mul_one] at hsmul
    simpa [sinSol_def] using hval.trans hsmul

/-- $\rho^2$ is a Dirichlet–Dirichlet eigenvalue on $[0, L]$ if and only if $S(\rho, L) = 0$. -/
theorem isDirichletDirichletEigenvalue_iff_sinSol_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    IsDirichletDirichletEigenvalue q L (ρ ^ 2) ↔ sinSol q ρ L = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    rcases eq_smul_sinSol_of_isDirichletDirichletEigenpair hL hq hy with ⟨c, hc, hmul⟩
    have hLval := hmul L ⟨hL.le, le_rfl⟩
    rw [hy.2.2.2] at hLval
    exact (mul_eq_zero.mp hLval.symm).resolve_left hc
  · intro h0
    exact ⟨sinSol q ρ, isDirichletDirichletEigenpair_sinSol hL hq h0⟩

/-- $\rho^2$ is a Dirichlet–Dirichlet eigenvalue on $[0, L]$ if and only if $T(\rho, 0) = 0$. -/
theorem isDirichletDirichletEigenvalue_iff_termSol_zero_eq_zero {q : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    IsDirichletDirichletEigenvalue q L (ρ ^ 2) ↔ termSol q L ρ 0 = 0 := by
  rw [isDirichletDirichletEigenvalue_iff_sinSol_eq_zero hL hq ρ,
    termSol_zero_eq_neg_sinSol_right hL hq ρ, neg_eq_zero]

/-- Whenever $\varphi(\rho, L) = 0$, the fundamental solution $\varphi(\rho, \cdot)$ is a
Neumann–Dirichlet eigenfunction with eigenvalue $\rho^2$. -/
theorem isNeumannDirichletEigenpair_phiSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (h0 : phiSol q ρ L = 0) :
    IsNeumannDirichletEigenpair q L (ρ ^ 2) (phiSol q ρ) := by
  rcases isCaratheodorySol_with_phiDeriv hL hq ρ with ⟨hp'_cont, hp_int, hp'_int⟩
  refine ⟨⟨phiDeriv q ρ, hp'_cont, hp_int, hp'_int, phiDeriv_zero q ρ⟩, ?_, h0⟩
  exact ⟨0, ⟨le_rfl, hL.le⟩, by simp [phiSol_zero]⟩

/-- Every Neumann–Dirichlet eigenfunction with eigenvalue $\rho^2$ is a nonzero scalar multiple
of $\varphi(\rho, \cdot)$ on $[0, L]$. -/
theorem eq_smul_phiSol_of_isNeumannDirichletEigenpair {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} {y : ℝ → ℂ}
    (hy : IsNeumannDirichletEigenpair q L (ρ ^ 2) y) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ Icc 0 L, y x = c * phiSol q ρ x := by
  rcases hy with ⟨⟨y', hy'_cont, hy_int, hy'_int, hy'0⟩, ⟨x₀, hx₀, hyx₀⟩, _⟩
  refine ⟨y 0, ?_, fun x hx ↦ ?_⟩
  · intro hc
    have hval := eq_cauchySol_of_isCaratheodorySol hL hq ρ hy'_cont hy_int hy'_int x₀ hx₀
    rw [hc, hy'0] at hval
    have hzero : cauchySol q ρ 0 0 x₀ = 0 := by
      simpa using cauchySol_smul hL hq ρ 0 0 0 hx₀
    exact hyx₀ (hval.trans hzero)
  · have hval := eq_cauchySol_of_isCaratheodorySol hL hq ρ hy'_cont hy_int hy'_int x hx
    rw [hy'0] at hval
    have hsmul := cauchySol_smul hL hq ρ (y 0) 1 0 hx
    simp only [mul_one, mul_zero] at hsmul
    simpa [phiSol_def] using hval.trans hsmul

/-- $\rho^2$ is a Neumann–Dirichlet eigenvalue on $[0, L]$ if and only if
$\varphi(\rho, L) = 0$. -/
theorem isNeumannDirichletEigenvalue_iff_phiSol_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    IsNeumannDirichletEigenvalue q L (ρ ^ 2) ↔ phiSol q ρ L = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    rcases eq_smul_phiSol_of_isNeumannDirichletEigenpair hL hq hy with ⟨c, hc, hmul⟩
    have hLval := hmul L ⟨hL.le, le_rfl⟩
    rw [hy.2.2] at hLval
    exact (mul_eq_zero.mp hLval.symm).resolve_left hc
  · intro h0
    exact ⟨phiSol q ρ, isNeumannDirichletEigenpair_phiSol hL hq h0⟩

/-! ### Part 4: Lagrange identity, reality of eigenvalues, and endpoint non-vanishing -/

private lemma lagrange_boundary_identity {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {lam : ℂ} {y y' : ℝ → ℂ}
    (hy'_cont : ContinuousOn y' (Icc 0 L))
    (hy_int : ∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t)
    (hy'_int : ∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t) :
    lam * ∫ t in (0 : ℝ)..L, y t * star (y t) =
      (∫ t in (0 : ℝ)..L, (y' t * star (y' t) + (q t : ℂ) * (y t * star (y t)))) +
        y' 0 * star (y 0) - y' L * star (y L) := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hy'_int_L : IntervalIntegrable y' volume 0 L :=
    (hy'_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
  have hy_cont : ContinuousOn y (Icc 0 L) := by
    refine (continuousOn_const.add ?_).congr fun x hx ↦ hy_int x hx
    rw [← uIcc_of_le hL.le]
    exact (hy'_int_L.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hz'_int_L : IntervalIntegrable (fun t ↦ star (y' t)) volume 0 L :=
    ((continuous_star.comp_continuousOn hy'_cont).mono
      (by rw [uIcc_of_le hL.le])).intervalIntegrable
  have hqy_int_L : IntervalIntegrable (fun t ↦ ((q t : ℂ) - lam) * y t) volume 0 L :=
    ((intervalIntegrable_q_complex hq h0L hLL).sub intervalIntegrable_const).mul_continuousOn
      (hy_cont.mono (by rw [uIcc_of_le hL.le]))
  let Y'₀ : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, ((q s : ℂ) - lam) * y s
  let Z₀ : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..t, star (y' s)
  have hY'₀_ac : AbsolutelyContinuousOnInterval Y'₀ 0 L :=
    hqy_int_L.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hZ₀_ac : AbsolutelyContinuousOnInterval Z₀ 0 L :=
    hz'_int_L.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hY'₀_ae : ∀ᵐ t, t ∈ uIoc 0 L → HasDerivAt Y'₀ (((q t : ℂ) - lam) * y t) t :=
    hqy_int_L.ae_hasDerivAt_integral.mono fun _ ht hm ↦ ht (uIoc_subset_uIcc hm) 0 left_mem_uIcc
  have hZ₀_ae : ∀ᵐ t, t ∈ uIoc 0 L → HasDerivAt Z₀ (star (y' t)) t :=
    hz'_int_L.ae_hasDerivAt_integral.mono fun _ ht hm ↦ ht (uIoc_subset_uIcc hm) 0 left_mem_uIcc
  have hibp := hY'₀_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hZ₀_ac hY'₀_ae hZ₀_ae
  have hY'₀_eq : ∀ t ∈ Icc 0 L, Y'₀ t = y' t - y' 0 := fun t ht ↦
    (sub_eq_iff_eq_add'.mpr (hy'_int t ht)).symm
  have hZ₀_eq : ∀ t ∈ Icc 0 L, Z₀ t = star (y t) - star (y 0) := by
    intro t ht
    have h1 : IntervalIntegrable y' volume 0 t :=
      (hy'_cont.mono (uIcc_subset_Icc h0L ht)).intervalIntegrable
    have hcomm : Z₀ t = starRingEnd ℂ (∫ s in (0 : ℝ)..t, y' s) :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm h1
    have hint : (∫ s in (0 : ℝ)..t, y' s) = y t - y 0 :=
      (sub_eq_iff_eq_add'.mpr (hy_int t ht)).symm
    rw [hcomm, hint, map_sub]
    rfl
  have hY'₀_0 : Y'₀ 0 = 0 := by simp [Y'₀]
  have hZ₀_0 : Z₀ 0 = 0 := by simp [Z₀]
  rw [hY'₀_eq L hLL, hZ₀_eq L hLL, hY'₀_0, hZ₀_0, zero_mul, sub_zero] at hibp
  have hys_cont : ContinuousOn (fun t ↦ y t * star (y t)) (Icc 0 L) :=
    hy_cont.mul (continuous_star.comp_continuousOn hy_cont)
  have hys_int : IntervalIntegrable (fun t ↦ y t * star (y t)) volume 0 L :=
    (hys_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
  have hprod_int : IntervalIntegrable (fun t ↦ y' t * star (y' t)) volume 0 L :=
    hy'_int_L.mul_continuousOn
      ((continuous_star.comp_continuousOn hy'_cont).mono (by rw [uIcc_of_le hL.le]))
  have hqys_int : IntervalIntegrable (fun t ↦ (q t : ℂ) * (y t * star (y t))) volume 0 L :=
    (intervalIntegrable_q_complex hq h0L hLL).mul_continuousOn
      (hys_cont.mono (by rw [uIcc_of_le hL.le]))
  have hlhs : (∫ t in (0 : ℝ)..L, Y'₀ t * star (y' t)) =
      (∫ t in (0 : ℝ)..L, y' t * star (y' t)) - y' 0 * (star (y L) - star (y 0)) := by
    have hcongr : (∫ t in (0 : ℝ)..L, Y'₀ t * star (y' t)) =
        ∫ t in (0 : ℝ)..L, (y' t * star (y' t) - y' 0 * star (y' t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hL.le] at ht
      rw [hY'₀_eq t ht]; ring
    rw [hcongr, intervalIntegral.integral_sub hprod_int (hz'_int_L.const_mul _),
      intervalIntegral.integral_const_mul]
    change (∫ t in (0 : ℝ)..L, y' t * star (y' t)) - y' 0 * Z₀ L = _
    rw [hZ₀_eq L hLL]
  have hrhs : (∫ t in (0 : ℝ)..L, (((q t : ℂ) - lam) * y t) * Z₀ t) =
      (∫ t in (0 : ℝ)..L, (q t : ℂ) * (y t * star (y t))) -
        lam * (∫ t in (0 : ℝ)..L, y t * star (y t)) -
        star (y 0) * (y' L - y' 0) := by
    have hcongr : (∫ t in (0 : ℝ)..L, (((q t : ℂ) - lam) * y t) * Z₀ t) =
        ∫ t in (0 : ℝ)..L,
          (((q t : ℂ) * (y t * star (y t)) - lam * (y t * star (y t))) -
            star (y 0) * (((q t : ℂ) - lam) * y t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hL.le] at ht
      rw [hZ₀_eq t ht]; ring
    rw [hcongr,
      intervalIntegral.integral_sub (hqys_int.sub (hys_int.const_mul lam))
        (hqy_int_L.const_mul (star (y 0))),
      intervalIntegral.integral_sub hqys_int (hys_int.const_mul lam),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change _ - _ - star (y 0) * Y'₀ L = _
    rw [hY'₀_eq L hLL]
  rw [hlhs, hrhs] at hibp
  rw [intervalIntegral.integral_add hprod_int hqys_int]
  linear_combination -hibp

private lemma im_eq_zero_of_selfAdjoint_boundary {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {lam : ℂ} {y y' : ℝ → ℂ}
    (hy'_cont : ContinuousOn y' (Icc 0 L))
    (hy_int : ∀ x ∈ Icc 0 L, y x = y 0 + ∫ t in (0 : ℝ)..x, y' t)
    (hy'_int : ∀ x ∈ Icc 0 L, y' x = y' 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - lam) * y t)
    (hne : ∃ x ∈ Icc 0 L, y x ≠ 0)
    (hb0 : y' 0 * star (y 0) = 0) (hbL : y' L * star (y L) = 0) :
    lam.im = 0 := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hy'_int_L : IntervalIntegrable y' volume 0 L :=
    (hy'_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
  have hy_cont : ContinuousOn y (Icc 0 L) := by
    refine (continuousOn_const.add ?_).congr fun x hx ↦ hy_int x hx
    rw [← uIcc_of_le hL.le]
    exact (hy'_int_L.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hlag := lagrange_boundary_identity hL hq hy'_cont hy_int hy'_int
  rw [hb0, hbL, add_zero, sub_zero] at hlag
  have hmul_conj (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
    change z * (starRingEnd ℂ) z = (Complex.normSq z : ℂ)
    exact Complex.mul_conj z
  have hys_cont : ContinuousOn (fun t ↦ y t * star (y t)) (Icc 0 L) :=
    hy_cont.mul (continuous_star.comp_continuousOn hy_cont)
  have hprod_int : IntervalIntegrable (fun t ↦ y' t * star (y' t)) volume 0 L :=
    hy'_int_L.mul_continuousOn
      ((continuous_star.comp_continuousOn hy'_cont).mono (by rw [uIcc_of_le hL.le]))
  have hqys_int : IntervalIntegrable (fun t ↦ (q t : ℂ) * (y t * star (y t))) volume 0 L :=
    (intervalIntegrable_q_complex hq h0L hLL).mul_continuousOn
      (hys_cont.mono (by rw [uIcc_of_le hL.le]))
  have hrhs_im : (∫ t in (0 : ℝ)..L,
      (y' t * star (y' t) + (q t : ℂ) * (y t * star (y t)))).im = 0 := by
    have hcomm : (∫ t in (0 : ℝ)..L,
        (y' t * star (y' t) + (q t : ℂ) * (y t * star (y t))).im) =
        (∫ t in (0 : ℝ)..L, (y' t * star (y' t) + (q t : ℂ) * (y t * star (y t)))).im :=
      Complex.imCLM.intervalIntegral_comp_comm (hprod_int.add hqys_int)
    rw [← hcomm]
    have hzero : (∫ t in (0 : ℝ)..L,
        (y' t * star (y' t) + (q t : ℂ) * (y t * star (y t))).im) =
        ∫ t in (0 : ℝ)..L, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hmul_conj, hmul_conj]
      simp
    rw [hzero, intervalIntegral.integral_zero]
  have hlhs_int : (∫ t in (0 : ℝ)..L, y t * star (y t)) =
      ((∫ t in (0 : ℝ)..L, Complex.normSq (y t) : ℝ) : ℂ) := by
    have hns_cont : ContinuousOn (fun t ↦ Complex.normSq (y t)) (Icc 0 L) :=
      Complex.continuous_normSq.comp_continuousOn hy_cont
    have hns_int : IntervalIntegrable (fun t ↦ Complex.normSq (y t)) volume 0 L :=
      (hns_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
    have hcomm : (∫ t in (0 : ℝ)..L, (Complex.normSq (y t) : ℂ)) =
        ((∫ t in (0 : ℝ)..L, Complex.normSq (y t) : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm hns_int
    rw [← hcomm]
    exact intervalIntegral.integral_congr fun t _ ↦ hmul_conj (y t)
  have him := congr_arg Complex.im hlag
  rw [hlhs_int, hrhs_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add] at him
  rcases hne with ⟨x₀, hx₀, hyx₀⟩
  have hnorm_pos : 0 < ∫ t in (0 : ℝ)..L, Complex.normSq (y t) :=
    intervalIntegral.integral_pos hL (Complex.continuous_normSq.comp_continuousOn hy_cont)
      (fun _ _ ↦ Complex.normSq_nonneg _) ⟨x₀, hx₀, Complex.normSq_pos.mpr hyx₀⟩
  exact (mul_eq_zero.mp him).resolve_right (ne_of_gt hnorm_pos)

/-- Every Dirichlet–Dirichlet eigenvalue of $-y'' + q(x) y = \lambda y$ for real $q \in L^2(0, L)$
is real. -/
theorem im_eq_zero_of_isDirichletDirichletEigenvalue {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {lam : ℂ}
    (h : IsDirichletDirichletEigenvalue q L lam) :
    lam.im = 0 := by
  rcases h with ⟨y, ⟨y', hy'_cont, hy_int, hy'_int⟩, hne, hy0, hyL⟩
  exact im_eq_zero_of_selfAdjoint_boundary hL hq hy'_cont hy_int hy'_int hne
    (by simp [hy0]) (by simp [hyL])

/-- Every Neumann–Dirichlet eigenvalue of $-y'' + q(x) y = \lambda y$ for real $q \in L^2(0, L)$
is real. -/
theorem im_eq_zero_of_isNeumannDirichletEigenvalue {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {lam : ℂ}
    (h : IsNeumannDirichletEigenvalue q L lam) :
    lam.im = 0 := by
  rcases h with ⟨y, ⟨y', hy'_cont, hy_int, hy'_int, hy'0⟩, hne, hyL⟩
  exact im_eq_zero_of_selfAdjoint_boundary hL hq hy'_cont hy_int hy'_int hne
    (by simp [hy'0]) (by simp [hyL])

/-- Every zero $\rho$ of $S(\rho, L)$ has real square $\rho^2 \in \mathbb{R}$. -/
theorem im_sq_eq_zero_of_sinSol_end_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (h : sinSol q ρ L = 0) :
    (ρ ^ 2).im = 0 :=
  im_eq_zero_of_isDirichletDirichletEigenvalue hL hq
    ((isDirichletDirichletEigenvalue_iff_sinSol_eq_zero hL hq ρ).mpr h)

/-- Every zero $\rho$ of $\varphi(\rho, L)$ has real square $\rho^2 \in \mathbb{R}$. -/
theorem im_sq_eq_zero_of_phiSol_end_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (h : phiSol q ρ L = 0) :
    (ρ ^ 2).im = 0 :=
  im_eq_zero_of_isNeumannDirichletEigenvalue hL hq
    ((isNeumannDirichletEigenvalue_iff_phiSol_eq_zero hL hq ρ).mpr h)

/-- If $S(\rho, L) = 0$, then $S'(\rho, L) \ne 0$. -/
theorem sinDeriv_end_ne_zero_of_sinSol_end_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (h : sinSol q ρ L = 0) :
    sinDeriv q ρ L ≠ 0 := by
  intro hd
  have hw := phiSol_mul_sinDeriv_sub_phiDeriv_mul_sinSol hL hq ρ ⟨hL.le, le_rfl⟩
  rw [h, hd] at hw
  norm_num at hw

/-- If $\varphi(\rho, L) = 0$, then $\varphi'(\rho, L) \ne 0$. -/
theorem phiDeriv_end_ne_zero_of_phiSol_end_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (h : phiSol q ρ L = 0) :
    phiDeriv q ρ L ≠ 0 := by
  intro hd
  have hw := phiSol_mul_sinDeriv_sub_phiDeriv_mul_sinSol hL hq ρ ⟨hL.le, le_rfl⟩
  rw [h, hd] at hw
  norm_num at hw

/-- If $\varphi(\rho, L) = 0$, then $S(\rho, L) \ne 0$ (disjointness of the DD and ND spectra). -/
theorem sinSol_end_ne_zero_of_phiSol_end_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (h : phiSol q ρ L = 0) :
    sinSol q ρ L ≠ 0 := by
  intro hs
  have hw := phiSol_mul_sinDeriv_sub_phiDeriv_mul_sinSol hL hq ρ ⟨hL.le, le_rfl⟩
  rw [h, hs] at hw
  norm_num at hw

/-! ### Part 5: Right-endpoint normalization and spectral multiplier -/

/-- The right-endpoint Dirichlet solution $T(\rho, \cdot)$ with explicit derivative
$T'(\rho, \cdot)$ solves the Carathéodory Sturm–Liouville system on $[0, L]$. -/
theorem isCaratheodorySol_with_termDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) :
    ContinuousOn (termDeriv q L ρ) (Icc 0 L) ∧
      (∀ x ∈ Icc 0 L, termSol q L ρ x =
        termSol q L ρ 0 + ∫ t in (0 : ℝ)..x, termDeriv q L ρ t) ∧
      (∀ x ∈ Icc 0 L, termDeriv q L ρ x =
        termDeriv q L ρ 0 + ∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * termSol q L ρ t) := by
  let qR : ℝ → ℝ := fun u ↦ q (L - u)
  have hqR : MemLp qR 2 (volume.restrict (Ioo 0 L)) := memLp_reflect hq
  rcases isCaratheodorySol_with_sinDeriv hL hqR ρ with ⟨hs'_cont, hs_int, hs'_int⟩
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  have hmap : MapsTo (fun x : ℝ ↦ L - x) (Icc 0 L) (Icc 0 L) := fun x hx ↦
    ⟨sub_nonneg.mpr hx.2, sub_le_self L hx.1⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hs'_cont.comp (continuous_const.sub continuous_id).continuousOn hmap
  · intro x hx
    have hx' : L - x ∈ Icc 0 L := hmap hx
    have hint_L : IntervalIntegrable (sinDeriv qR ρ) volume 0 L :=
      (hs'_cont.mono (by rw [uIcc_of_le hL.le])).intervalIntegrable
    have hint_Lx : IntervalIntegrable (sinDeriv qR ρ) volume 0 (L - x) :=
      hint_L.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx'.1 hx'.2))
    have hint_sub : IntervalIntegrable (sinDeriv qR ρ) volume (L - x) L :=
      hint_L.mono_set (uIcc_subset_Icc (mem_uIcc_of_le hx'.1 hx'.2) right_mem_uIcc)
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := x) (sinDeriv qR ρ) L
    rw [sub_zero] at hcomp
    have h1 := hs_int L hLL
    have h2 := hs_int (L - x) hx'
    have h3 := intervalIntegral.integral_add_adjacent_intervals hint_Lx hint_sub
    simp only [termSol_def, termDeriv_def, sub_zero]
    rw [hcomp]
    change -sinSol qR ρ (L - x) = -sinSol qR ρ L + ∫ u in (L - x)..L, sinDeriv qR ρ u
    rw [h1, h2, ← h3]; ring
  · intro x hx
    have hx' : L - x ∈ Icc 0 L := hmap hx
    have hs_cont : ContinuousOn (sinSol qR ρ) (Icc 0 L) := continuousOn_cauchySol hL hqR ρ 0 1
    have hode_L : IntervalIntegrable (fun u ↦ ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u) volume 0 L :=
      ((intervalIntegrable_q_complex hqR h0L hLL).sub intervalIntegrable_const).mul_continuousOn
        (hs_cont.mono (by rw [uIcc_of_le hL.le]))
    have hode_Lx : IntervalIntegrable (fun u ↦ ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u)
        volume 0 (L - x) :=
      hode_L.mono_set (uIcc_subset_Icc left_mem_uIcc (mem_uIcc_of_le hx'.1 hx'.2))
    have hode_sub : IntervalIntegrable (fun u ↦ ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u)
        volume (L - x) L :=
      hode_L.mono_set (uIcc_subset_Icc (mem_uIcc_of_le hx'.1 hx'.2) right_mem_uIcc)
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := x)
      (fun u ↦ ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u) L
    rw [sub_zero] at hcomp
    have hcongr : (∫ t in (0 : ℝ)..x, ((q t : ℂ) - ρ ^ 2) * termSol q L ρ t) =
        -(∫ u in (L - x)..L, ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u) := by
      rw [← hcomp, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [termSol_def]
      change ((q t : ℂ) - ρ ^ 2) * (-sinSol qR ρ (L - t)) =
        -(((qR (L - t) : ℂ) - ρ ^ 2) * sinSol qR ρ (L - t))
      dsimp only [qR]
      rw [sub_sub_cancel]; ring
    have h1 : sinDeriv qR ρ L =
        sinDeriv qR ρ 0 + ∫ u in (0 : ℝ)..L, ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u :=
      hs'_int L hLL
    have h2 : sinDeriv qR ρ (L - x) =
        sinDeriv qR ρ 0 + ∫ u in (0 : ℝ)..(L - x), ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u :=
      hs'_int (L - x) hx'
    have h3 : (∫ u in (0 : ℝ)..(L - x), ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u) +
        ∫ u in (L - x)..L, ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u =
        ∫ u in (0 : ℝ)..L, ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u :=
      intervalIntegral.integral_add_adjacent_intervals hode_Lx hode_sub
    rw [termDeriv_def, termDeriv_def, sub_zero, hcongr, ← sub_eq_add_neg]
    change sinDeriv qR ρ (L - x) =
      sinDeriv qR ρ L - ∫ u in (L - x)..L, ((qR u : ℂ) - ρ ^ 2) * sinSol qR ρ u
    linear_combination -h1 + h2 + h3

private lemma phiDeriv_end_mul_termSol_zero_eq_one {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ν : ℂ} (hν : phiSol q ν L = 0) :
    phiDeriv q ν L * termSol q L ν 0 = 1 := by
  have hw := phiSol_mul_sinDeriv_sub_phiDeriv_mul_sinSol hL hq ν ⟨hL.le, le_rfl⟩
  rw [hν, zero_mul, zero_sub] at hw
  rw [termSol_zero_eq_neg_sinSol_right hL hq ν, mul_neg]
  exact hw

/-- At a Neumann–Dirichlet spectral root $\varphi(\nu, L) = 0$, the multiplier identity
$\varphi'(\nu, L)^{-1} = T(\nu, 0)$ holds. -/
theorem inv_phiDeriv_end_eq_termSol_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ν : ℂ} (hν : phiSol q ν L = 0) :
    (phiDeriv q ν L)⁻¹ = termSol q L ν 0 :=
  inv_eq_of_mul_eq_one_right (phiDeriv_end_mul_termSol_zero_eq_one hL hq hν)

/-- At a Neumann–Dirichlet spectral root $\varphi(\nu, L) = 0$, the left-endpoint value
$T(\nu, 0)$ is nonzero. -/
theorem termSol_zero_ne_zero_of_phiSol_end_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ν : ℂ} (hν : phiSol q ν L = 0) :
    termSol q L ν 0 ≠ 0 := by
  intro h0
  have h1 := phiDeriv_end_mul_termSol_zero_eq_one hL hq hν
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-- At a Neumann–Dirichlet spectral root $\varphi(\nu, L) = 0$, the endpoint derivative
$\varphi'(\nu, L)$ is real. -/
theorem phiDeriv_end_im_eq_zero_of_phiSol_end_eq_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ν : ℂ} (hν : phiSol q ν L = 0) :
    (phiDeriv q ν L).im = 0 :=
  phiDeriv_im_eq_zero_of_sq_im_eq_zero hL hq (im_sq_eq_zero_of_phiSol_end_eq_zero hL hq hν)
    ⟨hL.le, le_rfl⟩

/-- At a Neumann–Dirichlet spectral root $\varphi(\nu, L) = 0$, the fundamental solutions satisfy
$\varphi(\nu, x) = \varphi'(\nu, L) T(\nu, x)$ for all $x \in [0, L]$. -/
theorem phiSol_eq_phiDeriv_end_mul_termSol {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ν : ℂ} (hν : phiSol q ν L = 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    phiSol q ν x = phiDeriv q ν L * termSol q L ν x := by
  rcases isCaratheodorySol_with_phiDeriv hL hq ν with ⟨hp'_cont, hp_int, hp'_int⟩
  rcases isCaratheodorySol_with_termDeriv hL hq ν with ⟨ht'_cont, ht_int, ht'_int⟩
  have hw := wronskian_isCaratheodorySol_const hL hq ν hp'_cont hp_int hp'_int
    ht'_cont ht_int ht'_int ⟨hL.le, le_rfl⟩
  simp only [phiSol_zero, phiDeriv_zero, termSol_right, termDeriv_right, hν,
    one_mul, zero_mul, mul_one, mul_zero, sub_zero] at hw
  have ht_eq : termSol q L ν x = termSol q L ν 0 * phiSol q ν x := by
    have huniq := eq_cauchySol_of_isCaratheodorySol hL hq ν ht'_cont ht_int ht'_int x hx
    rw [← hw] at huniq
    have hsmul := cauchySol_smul hL hq ν (termSol q L ν 0) 1 0 hx
    simp only [mul_one, mul_zero] at hsmul
    simpa [phiSol_def] using huniq.trans hsmul
  have hmul := phiDeriv_end_mul_termSol_zero_eq_one hL hq hν
  calc phiSol q ν x = (phiDeriv q ν L * termSol q L ν 0) * phiSol q ν x := by rw [hmul, one_mul]
    _ = phiDeriv q ν L * (termSol q L ν 0 * phiSol q ν x) := by ring
    _ = phiDeriv q ν L * termSol q L ν x := by rw [← ht_eq]

end SturmLiouville
