/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Analysis.Calculus.DSlope.Continuous
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Holomorphic Grunsky Kernel and Matrix Coefficients on the Bidisc

This module develops the holomorphic Grunsky difference-quotient kernel $Q_f(z, w)$ and
logarithmic Grunsky kernel $F_f(z, w)$ on the unit bidisc $\mathbb{D} \times \mathbb{D}$,
proves joint complex analyticity and mixed-partial symmetry for bidisc Taylor expansions, and
defines the Grunsky matrix coefficients $\gamma_{n,k}(f)$ including their Koebe evaluation.

## Main declarations

* `Complex.grunskyQuotient`, `Complex.grunskyQuotient_def`, `Complex.grunskyKernel`,
  `Complex.grunskyKernel_def`, `Complex.grunskyQuotient_ne_zero`, `Complex.grunskyQuotient_comm`,
  `Complex.grunskyQuotient_zero_left`, `Complex.grunskyQuotient_zero_right`,
  `Complex.analyticOnNhd_grunskyQuotient`, `Complex.analyticOnNhd_grunskyKernel`,
  `Complex.hasDerivAt_grunskyKernel_left`, `Complex.exp_grunskyKernel_eq`,
  `Complex.grunskyKernel_zero_left`, `Complex.grunskyKernel_zero_right`,
  `Complex.grunskyKernel_comm`, `Complex.grunskyQuotient_koebeFun`,
  `Complex.grunskyKernel_koebeFun`.
* `Complex.analyticOnNhd_bidisc_iteratedDeriv`, `Complex.iteratedDeriv_bidisc_comm`,
  `Complex.summable_bidisc_taylor_col`, `Complex.hasSum_bidisc_iteratedTaylor`.
* `Complex.grunskyMatrixCoeff`, `Complex.grunskyMatrixCoeff_def`,
  `Complex.grunskyMatrixCoeff_zero_left`, `Complex.grunskyMatrixCoeff_zero_right`,
  `Complex.grunskyMatrixCoeff_comm`, `Complex.hasSum_grunskyMatrixCoeff_grunskyKernel`,
  `Complex.hasSum_iterated_grunskyMatrixCoeff_grunskyKernel`,
  `Complex.grunskyMatrixCoeff_koebeFun`.

## References

* Jianjun Jin, *Sharp multiplier estimates for the higher-order Schwarzian derivatives of the
  Koebe function*, arXiv:2604.20326 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-! ### Holomorphic Grunsky quotient and kernel on the unit bidisc -/

/-- The Grunsky difference-quotient kernel
$Q_f(z, w) = \mathrm{dslope}\,f\,w\,z / (\mathrm{dslope}\,f\,0\,z \cdot \mathrm{dslope}\,f\,0\,w)$
on `ℂ × ℂ`. -/
noncomputable def grunskyQuotient (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  dslope f w z / (dslope f 0 z * dslope f 0 w)

/-- Definitional formula for `Complex.grunskyQuotient`. -/
theorem grunskyQuotient_def (f : ℂ → ℂ) (z w : ℂ) :
    grunskyQuotient f z w = dslope f w z / (dslope f 0 z * dslope f 0 w) := by
  rw [grunskyQuotient]

/-- The logarithmic Grunsky kernel $F_f(z, w) = \int_0^1 z\,\frac{\partial_u Q_f(t z, w)}
{Q_f(t z, w)}\,\mathrm{d}t$, a distinguished holomorphic branch of $\log Q_f(z, w)$ on
$\mathbb{D} \times \mathbb{D}$. -/
noncomputable def grunskyKernel (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    z * (deriv (fun u ↦ grunskyQuotient f u w) ((t : ℂ) * z) / grunskyQuotient f ((t : ℂ) * z) w)

/-- Definitional formula for `Complex.grunskyKernel`. -/
theorem grunskyKernel_def (f : ℂ → ℂ) (z w : ℂ) :
    grunskyKernel f z w = ∫ t in (0 : ℝ)..1, z *
      (deriv (fun u ↦ grunskyQuotient f u w) ((t : ℂ) * z) /
        grunskyQuotient f ((t : ℂ) * z) w) := by
  rw [grunskyKernel]

private lemma dslope_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    dslope f w z ≠ 0 := by
  rcases eq_or_ne z w with rfl | hzw
  · rw [dslope_same]
    exact TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hw
  · rw [dslope_of_ne _ hzw, slope_def_field]
    exact div_ne_zero (sub_ne_zero.mpr fun hfz ↦ hzw (hf.injOn hz hw hfz)) (sub_ne_zero.mpr hzw)

/-- For $f \in \mathcal{S}$ and $z, w \in \mathbb{D}$, `grunskyQuotient f z w ≠ 0`. -/
theorem grunskyQuotient_ne_zero {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    grunskyQuotient f z w ≠ 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [grunskyQuotient_def]
  exact div_ne_zero (dslope_ne_zero_of_isSchlicht hf hz hw)
    (mul_ne_zero (dslope_ne_zero_of_isSchlicht hf hz h0) (dslope_ne_zero_of_isSchlicht hf hw h0))

/-- Symmetry of `Complex.grunskyQuotient`: $Q_f(z, w) = Q_f(w, z)$. -/
theorem grunskyQuotient_comm (f : ℂ → ℂ) (z w : ℂ) :
    grunskyQuotient f z w = grunskyQuotient f w z := by
  rw [grunskyQuotient_def, grunskyQuotient_def, TauCeti.dslope_comm f w z, mul_comm]

/-- Left boundary normalization $Q_f(0, w) = 1$ for $f \in \mathcal{S}$ and $w \in \mathbb{D}$. -/
theorem grunskyQuotient_zero_left {f : ℂ → ℂ} (hf : IsSchlicht f)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : grunskyQuotient f 0 w = 1 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [grunskyQuotient_def, TauCeti.dslope_comm f w 0, dslope_same, hf.deriv_zero, one_mul,
    div_self (dslope_ne_zero_of_isSchlicht hf hw h0)]

/-- Right boundary normalization $Q_f(z, 0) = 1$ for $f \in \mathcal{S}$ and $z \in \mathbb{D}$. -/
theorem grunskyQuotient_zero_right {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : grunskyQuotient f z 0 = 1 := by
  rw [grunskyQuotient_comm, grunskyQuotient_zero_left hf hz]

private lemma analyticOnNhd_dslope_prod {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ dslope f p.2 p.1) (U ×ˢ U) := by
  let e : (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ :=
    { toFun := fun v ↦ (v 0, v 1), invFun := fun p ↦ ![p.1, p.2],
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1),
      continuous_invFun := continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_fst; exact continuous_snd] }
  have hcont_S : ContinuousOn (fun v : Fin 2 → ℂ ↦ dslope f (v 1) (v 0)) (e ⁻¹' (U ×ˢ U)) :=
    ((TauCeti.continuousOn_dslope_prod hU (hf.contDiffOn hU)).comp continuous_swap.continuousOn
      fun ⟨z, w⟩ ⟨hz, hw⟩ ↦ ⟨hw, hz⟩).comp e.continuous.continuousOn (mapsTo_preimage _ _)
  have hd_S : ∀ v ∈ e ⁻¹' (U ×ˢ U), ∀ i : Fin 2, DifferentiableAt ℂ
      (fun x ↦ dslope f ((Function.update v i x) 1) ((Function.update v i x) 0)) (v i) := by
    intro v hv i
    have hv0 : v 0 ∈ U := hv.1
    have hv1 : v 1 ∈ U := hv.2
    fin_cases i
    · have hds := ((differentiableOn_dslope (hU.mem_nhds hv1)).mpr hf).differentiableAt
        (hU.mem_nhds hv0)
      simpa [Function.update] using hds
    · have hcomm : (fun x ↦ dslope f x (v 0)) = dslope f (v 0) :=
        funext fun x ↦ TauCeti.dslope_comm f x (v 0)
      have hds := ((differentiableOn_dslope (hU.mem_nhds hv0)).mpr hf).differentiableAt
        (hU.mem_nhds hv1)
      simpa [Function.update, hcomm] using hds
  have han_S := hcont_S.analyticOnNhd_of_differentiableAt_update
    ((hU.prod hU).preimage e.continuous) hd_S
  exact fun p hp ↦ ((han_S (e.symm p) hp).comp (e.symm.analyticAt p)).congr
    (Eventually.of_forall fun _ ↦ rfl)

/-- Joint complex analyticity of `Complex.grunskyQuotient f` on `ball 0 1 ×ˢ ball 0 1`. -/
theorem analyticOnNhd_grunskyQuotient {f : ℂ → ℂ} (hf : IsSchlicht f) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ grunskyQuotient f p.1 p.2)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd_0 : AnalyticOnNhd ℂ (dslope f 0) (Metric.ball (0 : ℂ) 1) :=
    ((differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hf.differentiableOn).analyticOnNhd
      isOpen_ball
  intro p hp
  have hd1 := (hd_0 p.1 hp.1).comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p)
  have hd2 := (hd_0 p.2 hp.2).comp ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p)
  exact (analyticOnNhd_dslope_prod isOpen_ball hf.differentiableOn p hp).div (hd1.mul hd2)
    (mul_ne_zero (dslope_ne_zero_of_isSchlicht hf hp.1 h0)
      (dslope_ne_zero_of_isSchlicht hf hp.2 h0))

private lemma deriv_grunskyQuotient_eq_fderiv {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun u ↦ grunskyQuotient f u w) z =
      fderiv ℂ (fun p : ℂ × ℂ ↦ grunskyQuotient f p.1 p.2) (z, w) (1, 0) := by
  have han := analyticOnNhd_grunskyQuotient hf (z, w) ⟨hz, hw⟩
  simpa [Function.comp_def] using ((han.differentiableAt.hasFDerivAt.comp z
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const w z))).hasDerivAt).deriv

private lemma ofReal_mul_mem_ball {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)

private noncomputable def unitRayClamp (t : ℝ) : ℂ := ((max 0 (min 1 t) : ℝ) : ℂ)

private lemma continuous_unitRayClamp : Continuous unitRayClamp :=
  Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))

private lemma unitRayClamp_mem (t : ℝ) : unitRayClamp t ∈ Complex.ofReal '' Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩

private lemma unitRayClamp_eq_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    unitRayClamp t = (t : ℂ) := by
  simp [unitRayClamp, min_eq_right ht.2, max_eq_right ht.1]

/-- Joint complex analyticity of `Complex.grunskyKernel f` on `ball 0 1 ×ˢ ball 0 1`. -/
theorem analyticOnNhd_grunskyKernel {f : ℂ → ℂ} (hf : IsSchlicht f) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ grunskyKernel f p.1 p.2)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) := by
  let Q : ℂ × ℂ → ℂ := fun p ↦ grunskyQuotient f p.1 p.2
  have hQ_an := analyticOnNhd_grunskyQuotient hf
  let Φ : (ℂ × ℂ) × ℂ → ℂ := fun q ↦
    q.1.1 * (fderiv ℂ Q (q.2 * q.1.1, q.1.2) (1, 0) / Q (q.2 * q.1.1, q.1.2))
  have hK : IsCompact (Complex.ofReal '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hg : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  intro p₀ hp₀
  have hΦ_an : ∀ s ∈ Complex.ofReal '' Icc (0 : ℝ) 1, AnalyticAt ℂ Φ (p₀, s) := by
    rintro s ⟨t, ht, rfl⟩
    have hmem : ((t : ℂ) * p₀.1, p₀.2) ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 :=
      ⟨ofReal_mul_mem_ball ht hp₀.1, hp₀.2⟩
    have hp1 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ q.1.1) (p₀, (t : ℂ)) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
        (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)).analyticAt _
    have hp2 : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ q.1.2) (p₀, (t : ℂ)) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
        (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)).analyticAt _
    have hs_an : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ q.2) (p₀, (t : ℂ)) :=
      (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ).analyticAt _
    have hDf := ((ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ℂ × ℂ)).analyticAt _).comp
      (f := fun q : (ℂ × ℂ) × ℂ ↦ fderiv ℂ Q (q.2 * q.1.1, q.1.2))
      ((hQ_an.fderiv _ hmem).comp₂ (hs_an.fun_mul hp1) hp2)
    exact hp1.fun_mul (hDf.fun_div ((hQ_an _ hmem).comp₂ (hs_an.fun_mul hp1) hp2)
      (grunskyQuotient_ne_zero hf hmem.1 hmem.2))
  refine (TauCeti.analyticAt_integral_smul hK continuous_unitRayClamp unitRayClamp_mem
    hΦ_an hg).congr ?_
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hp₀] with p hp
  rw [grunskyKernel_def, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have htc := Ioc_subset_Icc_self ht
  simp only [one_smul, Φ, unitRayClamp_eq_of_mem htc, Q]
  rw [deriv_grunskyQuotient_eq_fderiv hf (ofReal_mul_mem_ball htc hp.1) hp.2]

private lemma analyticAt_grunskyQuotient_left {f : ℂ → ℂ} (hf : IsSchlicht f)
    {u w : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ (fun x ↦ grunskyQuotient f x w) u :=
  (analyticOnNhd_grunskyQuotient hf (u, w) ⟨hu, hw⟩).comp₂ analyticAt_id analyticAt_const

/-- Radial-integral differentiation identity for `Complex.grunskyKernel`:
$\partial_z F_f(z, w) = \partial_z Q_f(z, w) / Q_f(z, w)$ for $f \in \mathcal{S}$ and
$z, w \in \mathbb{D}$. -/
theorem hasDerivAt_grunskyKernel_left {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun u ↦ grunskyKernel f u w)
      (deriv (fun u ↦ grunskyQuotient f u w) z / grunskyQuotient f z w) z := by
  let g : ℂ → ℂ := fun u ↦ deriv (fun x ↦ grunskyQuotient f x w) u / grunskyQuotient f u w
  have hQ_an : AnalyticOnNhd ℂ (fun u ↦ grunskyQuotient f u w) (Metric.ball 0 1) :=
    fun u hu ↦ analyticAt_grunskyQuotient_left hf hu hw
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) := fun u hu ↦
    (hQ_an.deriv u hu).div (hQ_an u hu) (grunskyQuotient_ne_zero hf hu hw)
  let Φ : ℂ × ℂ → ℂ := fun q ↦ q.1 * g (q.2 * q.1)
  have hK : IsCompact (Complex.ofReal '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hΦ_an : ∀ s ∈ Complex.ofReal '' Icc (0 : ℝ) 1, AnalyticAt ℂ Φ (z, s) := by
    rintro s ⟨t, ht, rfl⟩
    have hp1 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.1) (z, (t : ℂ)) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
    have hp2 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.2) (z, (t : ℂ)) :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
    have hprod : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.2 * q.1) (z, (t : ℂ)) := hp2.fun_mul hp1
    have hg_pt : AnalyticAt ℂ g ((t : ℂ) * z) := hg_an _ (ofReal_mul_mem_ball ht hz)
    exact hp1.fun_mul (hg_pt.comp_of_eq hprod rfl)
  have hint_base : Integrable (fun t : ℝ ↦
      (fderiv ℂ Φ (z, unitRayClamp t)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hc_base : Continuous (fun t : ℝ ↦
        (fderiv ℂ Φ (z, unitRayClamp t)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ)) :=
      continuous_iff_continuousAt.mpr fun t ↦
        ((hΦ_an _ (unitRayClamp_mem t)).fderiv.continuousAt.comp_of_eq
          (continuousAt_const.prodMk continuous_unitRayClamp.continuousAt) rfl).clm_comp
          continuousAt_const
    exact hc_base.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hg : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hd1 := (TauCeti.hasFDerivAt_integral_smul_of_analyticAt hK continuous_unitRayClamp
    unitRayClamp_mem hΦ_an hg).hasDerivAt
  simp only [one_smul, ← intervalIntegral.integral_of_le zero_le_one] at hd1
  have hderiv_int : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..1, Φ (u, unitRayClamp t))
      (∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) + (t : ℂ) * z * deriv g ((t : ℂ) * z)) z := by
    refine hd1.congr_deriv ?_
    rw [intervalIntegral.integral_of_le zero_le_one,
      ContinuousLinearMap.integral_apply hint_base 1,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have htc := Ioc_subset_Icc_self ht
    have hg_d := ((hg_an _ (ofReal_mul_mem_ball htc hz)).differentiableAt.hasDerivAt).comp z
      (by simpa using (hasDerivAt_id z).const_mul (t : ℂ))
    have hf_d := ((hΦ_an _ (unitRayClamp_mem t)).differentiableAt.hasFDerivAt.comp z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (unitRayClamp t) z))).hasDerivAt
    rw [unitRayClamp_eq_of_mem htc] at hf_d ⊢
    exact hf_d.unique
      (by simpa [Φ, Function.comp_def] using
        ((hasDerivAt_id z).fun_mul hg_d).congr_deriv (by simp; ring))
  have hftc : ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) + (t : ℂ) * z * deriv g ((t : ℂ) * z) = g z := by
    have htd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ (s : ℂ) * g ((s : ℂ) * z))
        (g ((t : ℂ) * z) + (t : ℂ) * z * deriv g ((t : ℂ) * z)) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using h1.mul_const z
      have h2 : HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) * z)) (z * deriv g ((t : ℂ) * z)) t := by
        simpa [Function.comp_def, smul_eq_mul] using
          (hg_an _ (ofReal_mul_mem_ball ht hz)).differentiableAt.hasDerivAt.scomp t hlin
      exact (h1.fun_mul h2).congr_deriv (by ring)
    have hray : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.mul continuous_const).continuousOn
    have hmap : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) (Metric.ball 0 1) :=
      fun t ht ↦ ofReal_mul_mem_ball ht hz
    have hcont : ContinuousOn (fun t : ℝ ↦ g ((t : ℂ) * z) + (t : ℂ) * z * deriv g ((t : ℂ) * z))
        (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (hg_an.continuousOn.comp hray hmap).add
        (hray.mul ((hg_an.deriv).continuousOn.comp hray hmap))
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt htd hcont.intervalIntegrable
  rw [hftc] at hderiv_int
  refine hderiv_int.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with u hu
  exact intervalIntegral.integral_congr fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht; simp [Φ, g, unitRayClamp_eq_of_mem ht]

/-- Exponential recovery of the Grunsky quotient:
$\exp(F_f(z, w)) = Q_f(z, w)$ for all $f \in \mathcal{S}$ and $z, w \in \mathbb{D}$. -/
theorem exp_grunskyKernel_eq {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Complex.exp (grunskyKernel f z w) = grunskyQuotient f z w := by
  let ψ : ℂ → ℂ := fun u ↦ grunskyQuotient f u w * Complex.exp (-grunskyKernel f u w)
  have hψ_d : ∀ u ∈ Metric.ball (0 : ℂ) 1, HasDerivAt ψ 0 u := fun u hu ↦ by
    have hQ := (analyticAt_grunskyQuotient_left hf hu hw).differentiableAt.hasDerivAt
    have hexp := (hasDerivAt_grunskyKernel_left hf hu hw).neg.cexp
    refine (hQ.fun_mul hexp).congr_deriv ?_
    have hne := grunskyQuotient_ne_zero hf hu hw
    field_simp [hne]; ring
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun u hu ↦ (hψ_d u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hψ_d u hu).deriv) hz (mem_ball_self one_pos)
  have h0 : ψ 0 = 1 := by simp [ψ, grunskyQuotient_zero_left hf hw, grunskyKernel_def]
  rw [h0] at hconst
  calc Complex.exp (grunskyKernel f z w)
      = 1 * Complex.exp (grunskyKernel f z w) := (one_mul _).symm
    _ = ψ z * Complex.exp (grunskyKernel f z w) := by rw [hconst]
    _ = grunskyQuotient f z w := by
      dsimp [ψ]; rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Left vanishing of the Grunsky kernel: $F_f(0, w) = 0$. -/
@[simp] theorem grunskyKernel_zero_left (f : ℂ → ℂ) (w : ℂ) : grunskyKernel f 0 w = 0 := by
  simp [grunskyKernel_def]

/-- Right vanishing of the Grunsky kernel: $F_f(z, 0) = 0$ for $f \in \mathcal{S}$ and
$z \in \mathbb{D}$. -/
theorem grunskyKernel_zero_right {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : grunskyKernel f z 0 = 0 := by
  rw [grunskyKernel_def]
  have heq : ∀ t ∈ uIcc (0 : ℝ) 1,
      z * (deriv (fun u ↦ grunskyQuotient f u 0) ((t : ℂ) * z) /
        grunskyQuotient f ((t : ℂ) * z) 0) = 0 := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have hev : (fun u ↦ grunskyQuotient f u 0) =ᶠ[𝓝 ((t : ℂ) * z)] fun _ ↦ (1 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds (ofReal_mul_mem_ball ht hz)] with u hu
      exact grunskyQuotient_zero_right hf hu
    rw [hev.deriv_eq, deriv_const', zero_div, mul_zero]
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]

/-- Symmetry of the Grunsky kernel: $F_f(z, w) = F_f(w, z)$ for $f \in \mathcal{S}$ and
$z, w \in \mathbb{D}$. -/
theorem grunskyKernel_comm {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    grunskyKernel f z w = grunskyKernel f w z := by
  let g : ℂ → ℂ := fun u ↦ grunskyKernel f u w - grunskyKernel f w u
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 1) := fun u hu ↦
    ((analyticOnNhd_grunskyKernel hf (u, w) ⟨hu, hw⟩).comp₂ analyticAt_id analyticAt_const).sub
      ((analyticOnNhd_grunskyKernel hf (w, u) ⟨hw, hu⟩).comp₂ analyticAt_const analyticAt_id)
  have hg_deriv : ∀ u ∈ Metric.ball (0 : ℂ) 1, deriv g u = 0 := fun u hu ↦ by
    have hexp_ev : (fun x ↦ Complex.exp (g x)) =ᶠ[𝓝 u] fun _ ↦ (1 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hu] with x hx
      rw [Complex.exp_sub, exp_grunskyKernel_eq hf hx hw, exp_grunskyKernel_eq hf hw hx,
        grunskyQuotient_comm, div_self (grunskyQuotient_ne_zero hf hw hx)]
    have h1 := ((hg_an u hu).differentiableAt.hasDerivAt.cexp).deriv
    rw [hexp_ev.deriv_eq, deriv_const'] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Complex.exp_ne_zero _)
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    hg_an.differentiableOn hg_deriv hz (mem_ball_self one_pos)
  have hg0 : g 0 = 0 := by simp [g, grunskyKernel_zero_left, grunskyKernel_zero_right hf hw]
  exact sub_eq_zero.mp (hconst.trans hg0)

private lemma dslope_zero_koebeFun {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope koebeFun 0 z = (1 - z)⁻¹ ^ 2 := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := mem_ball_zero_iff.mp hz; rw [← h] at this; norm_num at this
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [dslope_same, isSchlicht_koebeFun.deriv_zero]; norm_num
  · rw [dslope_of_ne _ hz0, slope_def_field, koebeFun_zero, sub_zero, sub_zero, koebeFun_apply]
    field_simp [hz0, h1z]

private lemma dslope_koebeFun {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    dslope koebeFun w z = (1 - z * w) / ((1 - z) ^ 2 * (1 - w) ^ 2) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := mem_ball_zero_iff.mp hz; rw [← h] at this; norm_num at this
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := mem_ball_zero_iff.mp hw; rw [← h] at this; norm_num at this
  rcases eq_or_ne z w with rfl | hzw
  · rw [dslope_same]
    have hd := hasDerivAt_rotatedKoebeFun 0 (by simpa using h1z)
    rw [funext rotatedKoebeFun_zero] at hd
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hd
    rw [hd.deriv]; field_simp [h1z]; ring
  · rw [dslope_of_ne _ hzw, slope_def_field, koebeFun_apply, koebeFun_apply]
    field_simp [hzw, h1z, h1w]; ring

/-- Closed form of the Grunsky quotient for the Koebe function:
$Q_k(z, w) = 1 - z w$ for all $z, w \in \mathbb{D}$. -/
theorem grunskyQuotient_koebeFun {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    grunskyQuotient koebeFun z w = 1 - z * w := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := mem_ball_zero_iff.mp hz; rw [← h] at this; norm_num at this
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := mem_ball_zero_iff.mp hw; rw [← h] at this; norm_num at this
  rw [grunskyQuotient_def, dslope_koebeFun hz hw, dslope_zero_koebeFun hz,
    dslope_zero_koebeFun hw]
  field_simp [h1z, h1w]

/-- Closed form of the Grunsky kernel for the Koebe function:
$F_k(z, w) = \log(1 - z w)$ for all $z, w \in \mathbb{D}$. -/
theorem grunskyKernel_koebeFun {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    grunskyKernel koebeFun z w = Complex.log (1 - z * w) := by
  let g : ℂ → ℂ := fun u ↦ grunskyKernel koebeFun u w - Complex.log (1 - u * w)
  have hslit : ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 - u * w ∈ Complex.slitPlane := fun u hu ↦ by
    refine Complex.ball_one_subset_slitPlane (mem_ball_iff_norm.mpr ?_)
    rw [show (1 - u * w) - 1 = -(u * w) by ring, norm_neg, norm_mul]
    nlinarith [mem_ball_zero_iff.mp hu, mem_ball_zero_iff.mp hw, norm_nonneg u, norm_nonneg w]
  have hgd : ∀ u ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g 0 u := fun u hu ↦ by
    have hk := hasDerivAt_grunskyKernel_left isSchlicht_koebeFun hu hw
    have hev : (fun x ↦ grunskyQuotient koebeFun x w) =ᶠ[𝓝 u] fun x ↦ 1 - x * w := by
      filter_upwards [isOpen_ball.mem_nhds hu] with x hx using grunskyQuotient_koebeFun hx hw
    have hq : deriv (fun x ↦ grunskyQuotient koebeFun x w) u = -w := by rw [hev.deriv_eq]; simp
    have hlog := (Complex.hasDerivAt_log (hslit u hu)).comp u
      (by simpa using ((hasDerivAt_id u).mul_const w).const_sub 1)
    rw [hq, grunskyQuotient_koebeFun hu hw] at hk
    exact (hk.sub hlog).congr_deriv (by ring)
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    (fun u hu ↦ (hgd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hgd u hu).deriv) hz (mem_ball_self one_pos)
  have hg0 : g 0 = 0 := by simp [g, grunskyKernel_zero_left]
  exact sub_eq_zero.mp (hconst.trans hg0)

/-! ### Generic bidisc derivative and Taylor series toolkit -/

private lemma iteratedDeriv_add_index (m n : ℕ) (g : ℂ → ℂ) :
    iteratedDeriv m (iteratedDeriv n g) = iteratedDeriv (m + n) g := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

private lemma analyticOnNhd_swap {G : ℂ × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ G (p.2, p.1))
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) := fun p hp ↦
  (hG (p.2, p.1) ⟨hp.2, hp.1⟩).comp₂ ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p)
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p)

private lemma analyticOnNhd_deriv_fst {H : ℂ × ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ deriv (fun u ↦ H (u, p.2)) p.1)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) := fun p hp ↦ by
  refine (((ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ℂ × ℂ)).analyticAt _).comp
    (hH.fderiv p hp)).congr ?_
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hp] with q hq
  simpa [Function.comp_def] using (((hH q hq).differentiableAt.hasFDerivAt.comp q.1
    ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))).hasDerivAt).deriv.symm

private lemma analyticOnNhd_iteratedDeriv_fst {G : ℂ × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1)) (m : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ iteratedDeriv m (fun u ↦ G (u, p.2)) p.1)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) := by
  induction m generalizing G with
  | zero => simpa using hG
  | succ m ih => simpa only [iteratedDeriv_succ'] using ih (analyticOnNhd_deriv_fst hG)

private lemma analyticOnNhd_iteratedDeriv_snd {G : ℂ × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1)) (n : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ iteratedDeriv n (fun v ↦ G (p.1, v)) p.2)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) :=
  analyticOnNhd_swap (analyticOnNhd_iteratedDeriv_fst (analyticOnNhd_swap hG) n)

/-- Joint analyticity of mixed iterated partial derivatives on the unit bidisc
`Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_bidisc_iteratedDeriv {G : ℂ × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1)) (m n : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
        iteratedDeriv m (fun u ↦ iteratedDeriv n (fun v ↦ G (u, v)) p.2) p.1)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) :=
  analyticOnNhd_iteratedDeriv_fst (analyticOnNhd_iteratedDeriv_snd hG n) m

private lemma deriv_swap_bidisc {H : ℂ × ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1))
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun u ↦ deriv (fun v ↦ H (u, v)) w) z =
      deriv (fun v ↦ deriv (fun u ↦ H (u, v)) z) w := by
  have hp : (z, w) ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 := ⟨hz, hw⟩
  have hB : Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 ∈ 𝓝 (z, w) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds hp
  have hd1 : ∀ {K : ℂ × ℂ → ℂ} {p : ℂ × ℂ}, AnalyticAt ℂ K p →
      deriv (fun u ↦ K (u, p.2)) p.1 = fderiv ℂ K p (1, 0) := fun {K p} hK ↦ by
    simpa [Function.comp_def] using ((hK.differentiableAt.hasFDerivAt.comp p.1
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).hasDerivAt).deriv
  have hd2 : ∀ {K : ℂ × ℂ → ℂ} {p : ℂ × ℂ}, AnalyticAt ℂ K p →
      deriv (fun v ↦ K (p.1, v)) p.2 = fderiv ℂ K p (0, 1) := fun {K p} hK ↦ by
    simpa [Function.comp_def] using ((hK.differentiableAt.hasFDerivAt.comp p.2
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).hasDerivAt).deriv
  have he2 : (fun q : ℂ × ℂ ↦ deriv (fun v ↦ H (q.1, v)) q.2) =ᶠ[𝓝 (z, w)]
      fun q ↦ fderiv ℂ H q (0, 1) := by filter_upwards [hB] with q hq using hd2 (hH q hq)
  have he1 : (fun q : ℂ × ℂ ↦ deriv (fun u ↦ H (u, q.2)) q.1) =ᶠ[𝓝 (z, w)]
      fun q ↦ fderiv ℂ H q (1, 0) := by filter_upwards [hB] with q hq using hd1 (hH q hq)
  have hf2 : HasFDerivAt (fun q ↦ fderiv ℂ H q (0, 1))
      ((fderiv ℂ (fderiv ℂ H) (z, w)).flip (0, 1)) (z, w) := by
    simpa using ((hH.fderiv (z, w) hp).differentiableAt.hasFDerivAt).clm_apply
      (hasFDerivAt_const ((0, 1) : ℂ × ℂ) (z, w))
  have hf1 : HasFDerivAt (fun q ↦ fderiv ℂ H q (1, 0))
      ((fderiv ℂ (fderiv ℂ H) (z, w)).flip (1, 0)) (z, w) := by
    simpa using ((hH.fderiv (z, w) hp).differentiableAt.hasFDerivAt).clm_apply
      (hasFDerivAt_const ((1, 0) : ℂ × ℂ) (z, w))
  have hA1 := analyticOnNhd_deriv_fst hH (z, w) hp
  have hA2 := analyticOnNhd_swap (analyticOnNhd_deriv_fst (analyticOnNhd_swap hH)) (z, w) hp
  rw [hd1 hA2, he2.fderiv_eq, hf2.fderiv, hd2 hA1, he1.fderiv_eq, hf1.fderiv]
  exact (hH (z, w) hp).contDiffAt.isSymmSndFDerivAt_of_omega.eq (1, 0) (0, 1)

private lemma deriv_iteratedDeriv_snd_swap {G : ℂ × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1)) (q : ℕ)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun u ↦ iteratedDeriv q (fun v ↦ G (u, v)) w) z =
      iteratedDeriv q (fun v ↦ deriv (fun u ↦ G (u, v)) z) w := by
  induction q generalizing w with
  | zero => simp
  | succ q ih =>
    simp only [iteratedDeriv_succ]
    rw [deriv_swap_bidisc (analyticOnNhd_iteratedDeriv_snd hG q) hz hw]
    have hev : (fun v ↦ deriv (fun u ↦ iteratedDeriv q (fun y ↦ G (u, y)) v) z) =ᶠ[𝓝 w]
        fun v ↦ iteratedDeriv q (fun y ↦ deriv (fun u ↦ G (u, y)) z) v := by
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv using ih hv
    exact hev.deriv_eq

/-- Mixed partial derivative symmetry for holomorphic functions on the unit bidisc. -/
theorem iteratedDeriv_bidisc_comm {G : ℂ × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1)) (p q : ℕ)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv p (fun u ↦ iteratedDeriv q (fun v ↦ G (u, v)) w) z =
      iteratedDeriv q (fun v ↦ iteratedDeriv p (fun u ↦ G (u, v)) z) w := by
  induction p generalizing G z with
  | zero => simp
  | succ p ih =>
    have hev : (fun u ↦ deriv (fun x ↦ iteratedDeriv q (fun v ↦ G (x, v)) w) u) =ᶠ[𝓝 z]
        fun u ↦ iteratedDeriv q (fun v ↦ deriv (fun x ↦ G (x, v)) u) w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu
      exact deriv_iteratedDeriv_snd_swap hG q hu hw
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, ih (analyticOnNhd_deriv_fst hG) hz]
    congr 1; ext v; dsimp only
    exact congrFun (iteratedDeriv_succ' (n := p) (f := fun u ↦ G (u, v))).symm z

private lemma hasSum_taylor_bidisc {G : ℂ × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1))
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun p : ℕ × ℕ ↦ ((p.1.factorial * p.2.factorial : ℂ)⁻¹ *
        iteratedDeriv p.2 (fun u ↦ iteratedDeriv p.1 (fun v ↦ G (u, v)) 0) 0) *
        z ^ p.2 * w ^ p.1) (G (z, w)) := by
  let r : ℝ := (1 + max ‖z‖ ‖w‖) / 2
  have hzr : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hwr : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hz_lt : ‖z‖ < r := by dsimp [r]; linarith [le_max_left ‖z‖ ‖w‖]
  have hw_lt : ‖w‖ < r := by dsimp [r]; linarith [le_max_right ‖z‖ ‖w‖]
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hz_lt
  have hr_lt : r < 1 := by dsimp [r]; linarith [max_lt hzr hwr]
  let R : Fin 2 → ℝ := fun _ ↦ r
  let w' : Fin 2 → ℂ := ![z, w]
  have hsub : ∀ x ∈ univ.pi fun _ : Fin 2 ↦ closedBall (0 : ℂ) r,
      (x 0, x 1) ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 := fun x hx ↦
    ⟨mem_ball_zero_iff.mpr ((by simpa using hx 0 trivial : ‖x 0‖ ≤ r).trans_lt hr_lt),
     mem_ball_zero_iff.mpr ((by simpa using hx 1 trivial : ‖x 1‖ ≤ r).trans_lt hr_lt)⟩
  have hcont : ContinuousOn (fun x : Fin 2 → ℂ ↦ G (x 0, x 1))
      (univ.pi fun _ : Fin 2 ↦ closedBall (0 : ℂ) r) :=
    hG.continuousOn.comp ((continuous_apply 0).prodMk (continuous_apply 1)).continuousOn hsub
  have hd : ∀ x ∈ univ.pi (fun _ : Fin 2 ↦ closedBall (0 : ℂ) r), ∀ i : Fin 2,
      x i ∈ Metric.ball (0 : ℂ) r →
      DifferentiableAt ℂ (fun t ↦ G (Function.update x i t 0, Function.update x i t 1)) (x i) :=
    fun x hx i _ ↦ by
      fin_cases i
      · simpa [Function.comp_def, Function.update] using ((hG (x 0, x 1)
          (hsub x hx)).differentiableAt.hasFDerivAt.comp (x 0)
          ((hasFDerivAt_id (x 0)).prodMk (hasFDerivAt_const (x 1) (x 0)))).differentiableAt
      · simpa [Function.comp_def, Function.update] using ((hG (x 0, x 1)
          (hsub x hx)).differentiableAt.hasFDerivAt.comp (x 1)
          ((hasFDerivAt_const (x 0) (x 1)).prodMk (hasFDerivAt_id (x 1)))).differentiableAt
  have hsum := ContinuousOn.hasSum_torusIntegral_cauchyCoeff (c := 0) (w := w') hcont hd fun i ↦ by
    fin_cases i <;> [exact hz_lt; exact hw_lt]
  simp only [zero_add, Pi.zero_apply] at hsum
  have heval : ∀ α : Fin 2 → ℕ, (2 * Real.pi * I : ℂ)⁻¹ ^ 2 •
      (∯ x in T(0, R), (∏ i : Fin 2, (x i - 0) ^ (α i + 1))⁻¹ • G (x 0, x 1)) =
      ((α 1).factorial * (α 0).factorial : ℂ)⁻¹ *
        iteratedDeriv (α 0) (fun u ↦ iteratedDeriv (α 1) (fun v ↦ G (u, v)) 0) 0 := by
    intro α
    have hti : TorusIntegrable (fun x : Fin 2 → ℂ ↦
        (∏ i : Fin 2, (x i - 0) ^ (α i + 1))⁻¹ • G (x 0, x 1)) 0 R := by
      refine Continuous.integrableOn_Icc (Continuous.smul ((continuous_finsetProd _ fun i _ ↦
        (((continuous_apply i).comp (TauCeti.continuous_torusMap 0 R)).sub
          continuous_const).pow _).inv₀ fun θ ↦
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (by
          simpa [torusMap, R] using circleMap_ne_center (c := (0 : ℂ)) (θ := θ i) hr_pos.ne')) ?_)
      refine hG.continuousOn.comp_continuous (((continuous_apply 0).comp
        (TauCeti.continuous_torusMap 0 R)).prodMk
        ((continuous_apply 1).comp (TauCeti.continuous_torusMap 0 R))) fun θ ↦ ⟨?_, ?_⟩
      · exact mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp
          (TauCeti.torusMap_mem_pi_sphere (fun _ ↦ hr_pos.le) θ 0 trivial)).trans_lt hr_lt)
      · exact mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp
          (TauCeti.torusMap_mem_pi_sphere (fun _ ↦ hr_pos.le) θ 1 trivial)).trans_lt hr_lt)
    rw [torusIntegral_succ hti]
    have hC0 : (0 : Fin 2 → ℂ) 0 = 0 := rfl
    have hR0 : R 0 = r := rfl
    rw [hC0, hR0]
    have hinner : ∀ x₀ ∈ sphere (0 : ℂ) r,
        (∯ (y : Fin 1 → ℂ) in T((0 : Fin 2 → ℂ) ∘ Fin.succ, R ∘ Fin.succ),
          (∏ i : Fin 2, (Fin.cons (α := fun _ : Fin 2 ↦ ℂ) x₀ y i - 0) ^ (α i + 1))⁻¹ •
            G (Fin.cons (α := fun _ : Fin 2 ↦ ℂ) x₀ y 0,
              Fin.cons (α := fun _ : Fin 2 ↦ ℂ) x₀ y 1)) =
        (x₀ ^ (α 0 + 1))⁻¹ *
        ((2 * Real.pi * I / (α 1).factorial) * iteratedDeriv (α 1) (fun v ↦ G (x₀, v)) 0) := by
      intro x₀ hx₀
      have hx₀_ball : x₀ ∈ Metric.ball 0 1 :=
        mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hx₀).trans_lt hr_lt)
      rw [torusIntegral_dim1]
      have hC1 : ((0 : Fin 2 → ℂ) ∘ Fin.succ) 0 = 0 := rfl
      have hR1 : (R ∘ Fin.succ) 0 = r := rfl
      rw [hC1, hR1]
      have hcongr : (∮ x₁ in C(0, r),
          (∏ i : Fin 2,
            (Fin.cons (α := fun _ : Fin 2 ↦ ℂ) x₀ (fun _ : Fin 1 ↦ x₁) i - 0) ^
              (α i + 1))⁻¹ •
            G (Fin.cons (α := fun _ : Fin 2 ↦ ℂ) x₀ (fun _ : Fin 1 ↦ x₁) 0,
              Fin.cons (α := fun _ : Fin 2 ↦ ℂ) x₀ (fun _ : Fin 1 ↦ x₁) 1)) =
          (x₀ ^ (α 0 + 1))⁻¹ • ∮ x₁ in C(0, r), (1 / (x₁ - 0) ^ (α 1 + 1)) • G (x₀, x₁) := by
        rw [← circleIntegral.integral_smul]
        refine circleIntegral.integral_congr hr_pos.le fun x₁ _ ↦ ?_
        have h1 : Fin.cons (α := fun _ : Fin 2 ↦ ℂ) x₀ (fun _ : Fin 1 ↦ x₁) 1 = x₁ := rfl
        simp only [Fin.prod_univ_two, Fin.cons_zero, h1, sub_zero, mul_inv,
          smul_eq_mul, one_div]; ring
      have hdiff_v : DifferentiableOn ℂ (fun v ↦ G (x₀, v)) (closedBall (0 : ℂ) r) := fun v hv ↦
        ((hG (x₀, v) ⟨hx₀_ball, mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp hv).trans_lt hr_lt)⟩).differentiableAt.hasFDerivAt.comp v
          ((hasFDerivAt_const x₀ v).prodMk (hasFDerivAt_id v))).differentiableAt
          |>.differentiableWithinAt
      rw [hcongr, hdiff_v.circleIntegral_one_div_sub_center_pow_smul hr_pos (α 1)]
      simp [smul_eq_mul]
    rw [circleIntegral.integral_congr hr_pos.le hinner]
    have hpull : (∮ x₀ in C(0, r), (x₀ ^ (α 0 + 1))⁻¹ *
        ((2 * Real.pi * I / (α 1).factorial) * iteratedDeriv (α 1) (fun v ↦ G (x₀, v)) 0)) =
        (2 * Real.pi * I / (α 1).factorial) * ∮ x₀ in C(0, r),
          (1 / (x₀ - 0) ^ (α 0 + 1)) • iteratedDeriv (α 1) (fun v ↦ G (x₀, v)) 0 := by
      rw [← smul_eq_mul (2 * Real.pi * I / (α 1).factorial), ← circleIntegral.integral_smul]
      refine circleIntegral.integral_congr hr_pos.le fun x₀ _ ↦ ?_
      simp only [sub_zero, one_div, smul_eq_mul]; ring
    have hdiff_u : DifferentiableOn ℂ (fun u ↦ iteratedDeriv (α 1) (fun v ↦ G (u, v)) 0)
        (closedBall (0 : ℂ) r) := fun u hu ↦ by
      have han := analyticOnNhd_iteratedDeriv_snd hG (α 1) (u, 0)
        ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt hr_lt),
         mem_ball_self one_pos⟩
      have hm : DifferentiableAt ℂ (fun x : ℂ ↦ (x, (0 : ℂ))) u :=
        (differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const (0 : ℂ))
      exact (han.differentiableAt.comp u hm).differentiableWithinAt
    rw [hpull, hdiff_u.circleIntegral_one_div_sub_center_pow_smul hr_pos (α 0)]
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hf0 : ((α 0).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf1 : ((α 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [smul_eq_mul]; field_simp [hpi, hf0, hf1]
  let e : (ℕ × ℕ) ≃ (Fin 2 → ℕ) :=
    { toFun := fun p ↦ ![p.2, p.1], invFun := fun α ↦ (α 1, α 0),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun α ↦ by ext i; fin_cases i <;> rfl }
  refine ((e.hasSum_iff).mpr hsum).congr_fun fun p ↦ ?_
  simp only [Function.comp_def, e, Equiv.coe_fn_mk]
  change ((p.1.factorial * p.2.factorial : ℂ)⁻¹ *
      iteratedDeriv p.2 (fun u ↦ iteratedDeriv p.1 (fun v ↦ G (u, v)) 0) 0) * z ^ p.2 * w ^ p.1 =
    (∏ i : Fin 2, w' i ^ ![p.2, p.1] i) • ((2 * Real.pi * I : ℂ)⁻¹ ^ 2 •
      ∯ x in T(0, R), (∏ i : Fin 2, (x i - 0) ^ (![p.2, p.1] i + 1))⁻¹ • G (x 0, x 1))
  rw [heval ![p.2, p.1]]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, w', Fin.prod_univ_two]; ring

/-- Columnwise summability of the Taylor expansion of a holomorphic function on the bidisc. -/
theorem summable_bidisc_taylor_col {G : ℂ × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (k : ℕ) :
    Summable fun n : ℕ ↦ ((n.factorial * k.factorial : ℂ)⁻¹ *
      iteratedDeriv k (fun u ↦ iteratedDeriv n (fun v ↦ G (u, v)) 0) 0) * w ^ n := by
  have h12 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hfull := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (hasSum_taylor_bidisc hG h12 hw)).summable
  have hs := hfull.comp_injective (show Function.Injective (fun n : ℕ ↦ (k, n)) from
    fun _ _ h ↦ (Prod.ext_iff.mp h).2)
  refine (hs.mul_right ((1 / 2 : ℂ) ^ k)⁻¹).congr fun n ↦ ?_
  have hne : (1 / 2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  dsimp [Function.comp_def]; field_simp [hne]

/-- Iterated power-series expansion of a holomorphic function on the unit bidisc. -/
theorem hasSum_bidisc_iteratedTaylor {G : ℂ × ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1))
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ (∑' n : ℕ, ((n.factorial * k.factorial : ℂ)⁻¹ *
        iteratedDeriv k (fun u ↦ iteratedDeriv n (fun v ↦ G (u, v)) 0) 0) * w ^ n) * z ^ k)
      (G (z, w)) := by
  have hfull := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (hasSum_taylor_bidisc hG hz hw)
  exact hfull.prod_fiberwise fun k ↦ by
    simpa [mul_right_comm] using (summable_bidisc_taylor_col hG hw k).hasSum.mul_right (z ^ k)

/-! ### Grunsky matrix coefficients and power series expansion -/

/-- The Grunsky matrix coefficient $\gamma_{n, k}(f) = \frac{1}{n! k!}
\partial_z^k \partial_w^n F_f(0, 0)$ of $f$, so that $F_f(z, w) = \sum_{n, k \ge 0}
\gamma_{n, k}(f) z^k w^n$. -/
noncomputable def grunskyMatrixCoeff (f : ℂ → ℂ) (n k : ℕ) : ℂ :=
  (n.factorial * k.factorial : ℂ)⁻¹ *
    iteratedDeriv k (fun u ↦ iteratedDeriv n (fun v ↦ grunskyKernel f u v) 0) 0

/-- Definitional formula for `Complex.grunskyMatrixCoeff`. -/
theorem grunskyMatrixCoeff_def (f : ℂ → ℂ) (n k : ℕ) :
    grunskyMatrixCoeff f n k = (n.factorial * k.factorial : ℂ)⁻¹ *
      iteratedDeriv k (fun u ↦ iteratedDeriv n (fun v ↦ grunskyKernel f u v) 0) 0 := by
  rw [grunskyMatrixCoeff]

/-- Zero-row vanishing $\gamma_{0, k}(f) = 0$ for $f \in \mathcal{S}$. -/
theorem grunskyMatrixCoeff_zero_left {f : ℂ → ℂ} (hf : IsSchlicht f) (k : ℕ) :
    grunskyMatrixCoeff f 0 k = 0 := by
  rw [grunskyMatrixCoeff_def]
  have hev : (fun u ↦ iteratedDeriv 0 (fun v ↦ grunskyKernel f u v) 0) =ᶠ[𝓝 (0 : ℂ)]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with u hu
    rw [iteratedDeriv_zero, grunskyKernel_zero_right hf hu]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_const_zero, mul_zero]

/-- Zero-column vanishing $\gamma_{n, 0}(f) = 0$. -/
@[simp] theorem grunskyMatrixCoeff_zero_right (f : ℂ → ℂ) (n : ℕ) :
    grunskyMatrixCoeff f n 0 = 0 := by
  rw [grunskyMatrixCoeff_def, iteratedDeriv_zero]
  have h0 : (fun v ↦ grunskyKernel f 0 v) = fun _ ↦ (0 : ℂ) :=
    funext fun v ↦ grunskyKernel_zero_left f v
  rw [h0, iteratedDeriv_fun_const_zero, mul_zero]

/-- Symmetry of the Grunsky matrix: $\gamma_{n, k}(f) = \gamma_{k, n}(f)$ for
$f \in \mathcal{S}$. -/
theorem grunskyMatrixCoeff_comm {f : ℂ → ℂ} (hf : IsSchlicht f) (n k : ℕ) :
    grunskyMatrixCoeff f n k = grunskyMatrixCoeff f k n := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hswap := iteratedDeriv_bidisc_comm (analyticOnNhd_grunskyKernel hf) k n h0 h0
  have hev_out : (fun v ↦ iteratedDeriv k (fun u ↦ grunskyKernel f u v) 0) =ᶠ[𝓝 (0 : ℂ)]
      fun v ↦ iteratedDeriv k (fun u ↦ grunskyKernel f v u) 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with v hv
    have hev : (fun u ↦ grunskyKernel f u v) =ᶠ[𝓝 (0 : ℂ)] fun u ↦ grunskyKernel f v u := by
      filter_upwards [isOpen_ball.mem_nhds h0] with u hu using grunskyKernel_comm hf hu hv
    exact hev.iteratedDeriv_eq k
  rw [grunskyMatrixCoeff_def, grunskyMatrixCoeff_def, hswap, hev_out.iteratedDeriv_eq,
    mul_comm (k.factorial : ℂ)]

/-- Double Taylor expansion of the Grunsky kernel on $\mathbb{D} \times \mathbb{D}$:
$F_f(z, w) = \sum_{(n, k)} \gamma_{n, k}(f) z^k w^n$. -/
theorem hasSum_grunskyMatrixCoeff_grunskyKernel {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun p : ℕ × ℕ ↦ grunskyMatrixCoeff f p.1 p.2 * z ^ p.2 * w ^ p.1)
      (grunskyKernel f z w) :=
  hasSum_taylor_bidisc (analyticOnNhd_grunskyKernel hf) hz hw

/-- Iterated power-series expansion of the Grunsky kernel on $\mathbb{D} \times \mathbb{D}$:
$F_f(z, w) = \sum_{k=0}^\infty \left(\sum_{n=0}^\infty \gamma_{n, k}(f) w^n\right) z^k$. -/
theorem hasSum_iterated_grunskyMatrixCoeff_grunskyKernel {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ (∑' n : ℕ, grunskyMatrixCoeff f n k * w ^ n) * z ^ k)
      (grunskyKernel f z w) :=
  hasSum_bidisc_iteratedTaylor (analyticOnNhd_grunskyKernel hf) hz hw


private lemma hasLaurentSeriesOnAnnulus_of_ball_hasSum {g : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (hR : 0 < R) (ha : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ a n * z ^ n) (g z)) :
    TauCeti.HasLaurentSeriesOnAnnulus g (fun n : ℤ ↦ if 0 ≤ n then a n.toNat else 0)
      0 0 (ENNReal.ofReal R) := by
  refine ⟨le_rfl, by rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hR, fun {z} hz ↦ ?_⟩
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
    have he := hz.1
    rw [mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR] at he
    exact mem_ball_zero_iff.mpr he
  have hp : HasSum (fun n : ℕ ↦ (z - 0) ^ (n : ℤ) •
      (if 0 ≤ (n : ℤ) then a (n : ℤ).toNat else 0)) (g z) :=
    (ha z hz_ball).congr_fun fun n ↦ by
      simp only [sub_zero, zpow_natCast, smul_eq_mul, Nat.cast_nonneg, ↓reduceIte,
        Int.toNat_natCast]; ring
  have hn : HasSum (fun n : ℕ ↦ (z - 0) ^ (-((n : ℤ) + 1)) •
      (if 0 ≤ -((n : ℤ) + 1) then a (-((n : ℤ) + 1)).toNat else 0)) 0 := by
    simp_rw [show ∀ n : ℕ, ¬(0 : ℤ) ≤ -((n : ℤ) + 1) by omega, ite_false, smul_zero]
    exact hasSum_zero
  have htot := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ ↦ (z - 0) ^ n • (if 0 ≤ n then a n.toNat else 0)) hp hn
  simpa only [add_zero] using htot

private lemma powerSeries_coeff_unique_ball {g : ℂ → ℂ} {a b : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ a n * z ^ n) (g z))
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ b n * z ^ n) (g z)) : a = b := by
  have heq := (hasLaurentSeriesOnAnnulus_of_ball_hasSum hR ha).coeff_unique
    (hasLaurentSeriesOnAnnulus_of_ball_hasSum hR hb)
  ext n; simpa using congrFun heq (n : ℤ)

/-- Exact Grunsky matrix coefficients of the Koebe function:
$\gamma_{n, k}(k) = -1 / n$ if $n = k \ge 1$, and $0$ otherwise. -/
theorem grunskyMatrixCoeff_koebeFun (n k : ℕ) :
    grunskyMatrixCoeff koebeFun n k = if n = k ∧ 1 ≤ n then -((n : ℂ)⁻¹) else 0 := by
  have hcol : ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ m : ℕ,
      (∑' j : ℕ, grunskyMatrixCoeff koebeFun j m * w ^ j) = -((m : ℂ)⁻¹) * w ^ m := fun w hw ↦ by
    have ha : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦ (∑' j : ℕ, grunskyMatrixCoeff koebeFun j m * w ^ j) * z ^ m)
          (grunskyKernel koebeFun z w) := fun z hz ↦
      hasSum_iterated_grunskyMatrixCoeff_grunskyKernel isSchlicht_koebeFun hz hw
    have hb : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun m : ℕ ↦ (-((m : ℂ)⁻¹) * w ^ m) * z ^ m) (grunskyKernel koebeFun z w) := by
      intro z hz
      have hzw : ‖z * w‖ < 1 := by
        rw [norm_mul]
        nlinarith [mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hw, norm_nonneg z, norm_nonneg w]
      have hlog := (Complex.hasSum_taylorSeries_neg_log hzw).neg
      rw [neg_neg, ← grunskyKernel_koebeFun hz hw] at hlog
      exact hlog.congr_fun fun m ↦ by rw [mul_pow, div_eq_mul_inv]; ring
    exact funext_iff.mp (powerSeries_coeff_unique_ball one_pos ha hb)
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [grunskyMatrixCoeff_zero_right, ite_eq_right (by omega : ¬(n = 0 ∧ 1 ≤ n))]
  · have ha : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun j : ℕ ↦ grunskyMatrixCoeff koebeFun j k * w ^ j) (-((k : ℂ)⁻¹) * w ^ k) :=
      fun w hw ↦ by
        rw [← hcol w hw k]
        exact (summable_bidisc_taylor_col (analyticOnNhd_grunskyKernel isSchlicht_koebeFun)
          hw k).hasSum
    have hb : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun j : ℕ ↦ (if j = k ∧ 1 ≤ j then -((j : ℂ)⁻¹) else 0) * w ^ j)
          (-((k : ℂ)⁻¹) * w ^ k) := fun w _ ↦
      (hasSum_ite_eq k (-((k : ℂ)⁻¹) * w ^ k)).congr_fun fun j ↦ by
        by_cases hjk : j = k
        · subst hjk
          have hk1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hk0
          simp [hk1]
        · simp [hjk]
    exact congrFun (powerSeries_coeff_unique_ball one_pos ha hb) n

end Complex
