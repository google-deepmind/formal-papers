module

public import PaperLib.Analysis.UnivalentFunctions.Grunsky

import PaperLib.Analysis.UnivalentFunctions.FaberGrunsky
import PaperLib.NumberTheory.ModularForms.FaberPolynomial
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Stability
import TauCeti.Analysis.Contour.Winding.Number.Affine
import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.Fourier.AreaEnergy
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Green.Examples.CurveArea.Winding
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# The Grunsky Inequalities

This module establishes the finite and $\ell^2$ Grunsky inequalities for normalized schlicht
functions $f \in \mathcal{S}$ on `Metric.ball (0 : ℂ) 1` via Faber polynomial test functions,
winding-weighted signed area (`TauCeti.signedArea_eq_integral_windingWeight`), and Parseval's
identity (`TauCeti.hasSum_mul_sq_fourierCoeffOn_signedArea`), together with the column square-sum
bound.

## Main declarations

* `Complex.summable_grunsky_ineq_finite_of_isSchlicht`,
  `Complex.tsum_grunsky_ineq_finite_le_of_isSchlicht`: finite Grunsky inequality
  $\sum_{q=1}^\infty q |\sum_{p=1}^M \omega_{p,q} x_p|^2 \le \sum_{p=1}^M |x_p|^2 / p$.
* `Complex.summable_grunsky_col_sq_of_isSchlicht`,
  `Complex.tsum_grunsky_col_sq_le_of_isSchlicht`: column square-sum bound
  $\sum_{q=1}^\infty q |\omega_{p,q}|^2 \le 1 / p$.
* `Complex.summable_grunsky_row_mul_of_isSchlicht`,
  `Complex.summable_grunsky_ineq_of_isSchlicht`,
  `Complex.tsum_grunsky_ineq_le_of_isSchlicht`: full $\ell^2$ Grunsky inequality
  $\sum_{q=1}^\infty q |\sum_{p=1}^\infty \omega_{p,q} x_p|^2 \le \sum_{p=1}^\infty |x_p|^2 / p$.

## References

* Milutin Obradović, Nikola Tuneski, *Improvements of certain results of the class $\mathcal{S}$
  of univalent functions*, arXiv:2411.13102 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-! ### Basic univalent helpers -/

private lemma dslope_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {t z : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f z t ≠ 0 :=
  exp_grunskyLog_eq_dslope hf ht hz ▸ Complex.exp_ne_zero _

private lemma isSchlicht_map_ne_zero {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : f z ≠ 0 :=
  fun h ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (h.trans hf.map_zero.symm))

private lemma circleMap_zero_ne_zero {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    circleMap 0 r θ ≠ 0 := by
  simp [circleMap, hr, Complex.exp_ne_zero]

private lemma dslope_comm_complex (f : ℂ → ℂ) (x y : ℂ) : dslope f x y = dslope f y x := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · rw [dslope_of_ne _ hxy.symm, dslope_of_ne _ hxy, slope_comm]

private lemma analyticOnNhd_dslope_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    AnalyticOnNhd ℂ (dslope f 0) (Metric.ball 0 1) := by
  intro z hz
  have han : AnalyticAt ℂ (fun w ↦ Complex.exp (grunskyLog f w 0)) z :=
    ((analyticOnNhd_grunskyLog hf (z, 0) ⟨hz, mem_ball_self one_pos⟩).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl).cexp
  refine han.congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact exp_grunskyLog_eq_dslope hf hw (mem_ball_self one_pos)

/-! ### Winding number and signed area of polynomial images of `1 / f(r e^{iθ})` -/

private lemma windingNumber_mul {u v : ℝ → ℂ} {a b : ℝ}
    (hu_cont : ContinuousOn u (Set.uIcc a b)) (hv_cont : ContinuousOn v (Set.uIcc a b))
    (hu0 : ∀ t ∈ Set.uIcc a b, u t ≠ 0) (hv0 : ∀ t ∈ Set.uIcc a b, v t ≠ 0)
    (hu_diff : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ u t)
    (hv_diff : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ v t)
    (hu_int : IntervalIntegrable (fun t ↦ (u t)⁻¹ * deriv u t) volume a b)
    (hv_int : IntervalIntegrable (fun t ↦ (v t)⁻¹ * deriv v t) volume a b) :
    TauCeti.Contour.windingNumber (fun t ↦ u t * v t) a b 0 =
      TauCeti.Contour.windingNumber u a b 0 + TauCeti.Contour.windingNumber v a b 0 := by
  have huv_cont : ContinuousOn (fun t ↦ u t * v t) (Set.uIcc a b) := hu_cont.mul hv_cont
  have huv0 : ∀ t ∈ Set.uIcc a b, u t * v t ≠ 0 := fun t ht ↦ mul_ne_zero (hu0 t ht) (hv0 t ht)
  have heq : EqOn (fun t ↦ ((u t * v t) - 0)⁻¹ * deriv (fun s ↦ u s * v s) t)
      (fun t ↦ (u t)⁻¹ * deriv u t + (v t)⁻¹ * deriv v t) (Set.uIcc a b) := by
    intro t ht
    dsimp only
    rw [sub_zero, deriv_fun_mul (hu_diff t ht) (hv_diff t ht)]
    have hut := hu0 t ht
    have hvt := hv0 t ht
    field_simp [hut, hvt]
  have huv_int : IntervalIntegrable
      (fun t ↦ ((u t * v t) - 0)⁻¹ * deriv (fun s ↦ u s * v s) t) volume a b :=
    (hu_int.add hv_int).congr fun t ht ↦ (heq (Set.uIoc_subset_uIcc ht)).symm
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance huv_cont huv0 huv_int,
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance hu_cont
      (fun t ht ↦ hu0 t ht) (by simpa only [sub_zero] using hu_int),
    TauCeti.Contour.windingNumber_eq_integral_of_avoidance hv_cont
      (fun t ht ↦ hv0 t ht) (by simpa only [sub_zero] using hv_int),
    intervalIntegral.integral_congr heq,
    intervalIntegral.integral_add hu_int hv_int, mul_add]
  simp only [sub_zero]

private lemma windingNumber_inv_circleMap_zero {r : ℝ} (hr : 0 < r) :
    TauCeti.Contour.windingNumber (fun θ : ℝ ↦ (circleMap 0 r θ)⁻¹) 0 (2 * Real.pi) 0 = -1 := by
  let γ : ℝ → ℂ := fun θ ↦ (circleMap 0 r θ)⁻¹
  have hcont : ContinuousOn γ (Set.uIcc 0 (2 * Real.pi)) :=
    ((continuous_circleMap 0 r).inv₀ (circleMap_zero_ne_zero hr.ne')).continuousOn
  have havoid : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi), γ θ ≠ 0 := fun θ _ ↦
    inv_ne_zero (circleMap_zero_ne_zero hr.ne' θ)
  have hderiv : ∀ θ : ℝ, HasDerivAt γ (-I * γ θ) θ := by
    intro θ
    have hd := (hasDerivAt_circleMap 0 r θ).inv (circleMap_zero_ne_zero hr.ne' θ)
    refine hd.congr_deriv ?_
    have hc0 : circleMap 0 r θ ≠ 0 := circleMap_zero_ne_zero hr.ne' θ
    dsimp [γ]
    field_simp [hc0]
  have hint_eq : ∀ θ : ℝ, (γ θ - 0)⁻¹ * deriv γ θ = -I := by
    intro θ
    rw [sub_zero, (hderiv θ).deriv]
    have hg0 : γ θ ≠ 0 := inv_ne_zero (circleMap_zero_ne_zero hr.ne' θ)
    field_simp [hg0]
  have hint : IntervalIntegrable (fun θ ↦ (γ θ - 0)⁻¹ * deriv γ θ) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_const (c := -I)).congr fun θ _ ↦ (hint_eq θ).symm
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hcont havoid hint,
    intervalIntegral.integral_congr fun θ _ ↦ hint_eq θ, intervalIntegral.integral_const]
  simp only [sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp [hpi]

private lemma inv_schlicht_circleMap_props {f : ℂ → ℂ} (hf : IsSchlicht f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let σ : ℝ → ℂ := fun θ ↦ (f (circleMap 0 r θ))⁻¹
    AbsolutelyContinuousOnInterval σ 0 (2 * Real.pi) ∧
      σ 0 = σ (2 * Real.pi) ∧
      Set.InjOn σ (Set.Ico 0 (2 * Real.pi)) ∧
      (∀ θ : ℝ, DifferentiableAt ℝ σ θ) ∧
      Continuous (deriv σ) ∧
      Continuous σ := by
  intro σ
  have hopen : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) :=
    isOpen_ball.sdiff isClosed_singleton
  have hg_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ (f z)⁻¹) (Metric.ball 0 1 \ {0}) := by
    intro z hz
    have hfz : f z ≠ 0 := isSchlicht_map_ne_zero hf hz.1 hz.2
    exact ((hf.differentiableOn.analyticOnNhd isOpen_ball) z hz.1).inv hfz
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
    intro θ
    refine ⟨?_, circleMap_zero_ne_zero hr0.ne' θ⟩
    simp [norm_circleMap_zero, abs_of_pos hr0, hr1]
  have hg_cd : ContDiffOn ℝ 1 (fun z : ℂ ↦ (f z)⁻¹) (Metric.ball 0 1 \ {0}) :=
    ContDiffOn.restrict_scalars (𝕜 := ℝ) (hg_an.contDiffOn hopen.uniqueDiffOn)
  have hAC : AbsolutelyContinuousOnInterval σ 0 (2 * Real.pi) :=
    (TauCeti.absolutelyContinuousOnInterval_circleMap 0 r 0 (2 * Real.pi)).comp_of_contDiffAt
      (φ := fun z : ℂ ↦ (f z)⁻¹) fun _ ⟨θ, _, hθ⟩ ↦
        hg_cd.contDiffAt (hopen.mem_nhds (hθ ▸ hmem θ))
  have hclosed : σ 0 = σ (2 * Real.pi) := by
    dsimp [σ]
    rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, (periodic_circleMap 0 r) 0]
  have hinj : Set.InjOn σ (Set.Ico 0 (2 * Real.pi)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hfeq : f (circleMap 0 r θ₁) = f (circleMap 0 r θ₂) := inv_injective heq
    have hceq := hf.injOn (hmem θ₁).1 (hmem θ₂).1 hfeq
    exact injOn_circleMap_of_abs_sub_le' hr0.ne' (by linarith) hθ₁ hθ₂ hceq
  have hdiff : ∀ θ : ℝ, DifferentiableAt ℝ σ θ := by
    intro θ
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (f z)⁻¹) (circleMap 0 r θ) :=
      (hg_an _ (hmem θ)).differentiableAt
    exact (hd1.restrictScalars ℝ).comp θ (hasDerivAt_circleMap 0 r θ).differentiableAt
  have hcont_deriv : Continuous (deriv σ) := by
    have heq : deriv σ = fun θ : ℝ ↦
        deriv (fun z : ℂ ↦ (f z)⁻¹) (circleMap 0 r θ) * (circleMap 0 r θ * I) := by
      ext θ
      have hd1 := ((hg_an _ (hmem θ)).differentiableAt).hasDerivAt
      change deriv ((fun z ↦ (f z)⁻¹) ∘ circleMap 0 r) θ = _
      simpa [smul_eq_mul, mul_comm] using
        (hd1.scomp θ (hasDerivAt_circleMap 0 r θ)).deriv
    rw [heq]
    have hcont1 : ContinuousOn (deriv (fun z : ℂ ↦ (f z)⁻¹)) (Metric.ball 0 1 \ {0}) :=
      ((hg_an.differentiableOn).deriv hopen).continuousOn
    exact (hcont1.comp_continuous (continuous_circleMap 0 r) hmem).mul
      ((continuous_circleMap 0 r).mul continuous_const)
  have hcont_σ : Continuous σ :=
    (hg_an.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem)
  exact ⟨hAC, hclosed, hinj, hdiff, hcont_deriv, hcont_σ⟩

private lemma jordanSign_inv_schlicht_circleMap {f : ℂ → ℂ} (hf : IsSchlicht f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.Contour.jordanSign (fun θ : ℝ ↦ (f (circleMap 0 r θ))⁻¹) 0 (2 * Real.pi) = -1 := by
  let σ : ℝ → ℂ := fun θ ↦ (f (circleMap 0 r θ))⁻¹
  obtain ⟨hAC, hclosed, hinj, _, _, _⟩ := inv_schlicht_circleMap_props hf hr0 hr1
  have hw0 : TauCeti.Contour.windingNumber σ 0 (2 * Real.pi) 0 = -1 := by
    let H : ℝ → ℝ → ℂ := fun s θ ↦
      (circleMap 0 r θ * dslope f 0 ((s : ℂ) * circleMap 0 r θ))⁻¹
    have hmem_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ,
        (s : ℂ) * circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := by
      intro s hs θ
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1,
        norm_circleMap_zero, abs_of_pos hr0]
      nlinarith [hs.2]
    have hd_an : AnalyticOnNhd ℂ (dslope f 0) (Metric.ball 0 1) :=
      analyticOnNhd_dslope_zero hf
    have hH_cont : ContinuousOn (Function.uncurry H)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
      have harg : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * circleMap 0 r p.2) :=
        (Complex.continuous_ofReal.comp continuous_fst).mul
          ((continuous_circleMap 0 r).comp continuous_snd)
      have hd_comp : ContinuousOn (fun p : ℝ × ℝ ↦
          dslope f 0 ((p.1 : ℂ) * circleMap 0 r p.2))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
        hd_an.continuousOn.comp harg.continuousOn fun p hp ↦ hmem_ball p.1 hp.1 p.2
      have hprod : ContinuousOn (fun p : ℝ × ℝ ↦
          circleMap 0 r p.2 * dslope f 0 ((p.1 : ℂ) * circleMap 0 r p.2))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
        ((continuous_circleMap 0 r).comp continuous_snd).continuousOn.mul hd_comp
      exact hprod.inv₀ fun p hp ↦ mul_ne_zero (circleMap_zero_ne_zero hr0.ne' p.2)
        (dslope_ne_zero_of_isSchlicht hf (hmem_ball p.1 hp.1 p.2) (mem_ball_self one_pos))
    have hpw : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        AbsolutelyContinuousOnInterval (H s) 0 (2 * Real.pi) := by
      intro s hs
      have hcd : ContDiff ℝ 1 (H s) := by
        have harg : ContDiff ℝ 1 (fun θ : ℝ ↦ (s : ℂ) * circleMap 0 r θ) :=
          contDiff_const.mul (contDiff_circleMap 0 r)
        have hd_cd : ContDiffOn ℝ 1 (dslope f 0) (Metric.ball 0 1) :=
          ContDiffOn.restrict_scalars (𝕜 := ℝ) (hd_an.contDiffOn isOpen_ball.uniqueDiffOn)
        have hd_comp : ContDiff ℝ 1 (fun θ : ℝ ↦ dslope f 0 ((s : ℂ) * circleMap 0 r θ)) :=
          hd_cd.comp_contDiff harg (fun θ ↦ hmem_ball s hs θ)
        exact ((contDiff_circleMap 0 r).mul hd_comp).inv fun θ ↦
          mul_ne_zero (circleMap_zero_ne_zero hr0.ne' θ)
            (dslope_ne_zero_of_isSchlicht hf (hmem_ball s hs θ) (mem_ball_self one_pos))
      exact hcd.contDiffOn.absolutelyContinuousOnInterval
    have hH_closed : ∀ s ∈ Set.Icc (0 : ℝ) 1, H s 0 = H s (2 * Real.pi) := by
      intro s _
      dsimp [H]
      rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, (periodic_circleMap 0 r) 0]
    have havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.uIcc 0 (2 * Real.pi), H s θ ≠ 0 := by
      intro s hs θ _
      exact inv_ne_zero (mul_ne_zero (circleMap_zero_ne_zero hr0.ne' θ)
        (dslope_ne_zero_of_isSchlicht hf (hmem_ball s hs θ) (mem_ball_self one_pos)))
    have hhom := TauCeti.Contour.windingNumber_eq_of_continuousOn_uncurry
      isPreconnected_Icc hH_cont hpw hH_closed havoid
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    have hH1 : H 1 = σ := by
      ext θ
      dsimp [H, σ]
      simp only [one_mul]
      rw [dslope_of_ne _ (circleMap_zero_ne_zero hr0.ne' θ),
        slope_def_field, hf.map_zero, sub_zero, sub_zero,
        mul_div_cancel₀ _ (circleMap_zero_ne_zero hr0.ne' θ)]
    have hH0 : H 0 = fun θ : ℝ ↦ (circleMap 0 r θ)⁻¹ := by
      ext θ
      dsimp [H]
      simp only [zero_mul]
      rw [dslope_same, hf.deriv_zero, mul_one]
    rw [hH1, hH0, windingNumber_inv_circleMap_zero hr0] at hhom
    exact hhom
  have hnot_trace : (0 : ℂ) ∉ σ '' Set.uIcc 0 (2 * Real.pi) := by
    rintro ⟨θ, _, hθ⟩
    exact inv_ne_zero (isSchlicht_map_ne_zero hf
      (by simp [norm_circleMap_zero, abs_of_pos hr0, hr1]) (circleMap_zero_ne_zero hr0.ne' θ)) hθ
  have hmem_hull : (0 : ℂ) ∈ TauCeti.filledHull (σ '' Set.uIcc 0 (2 * Real.pi)) := by
    by_contra hnot
    have h0 := hAC.windingNumber_eq_zero_of_notMem_filledHull hclosed hnot
    rw [hw0] at h0
    norm_num at h0
  have hjs := hAC.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff
    Real.two_pi_pos hclosed hinj ⟨hmem_hull, hnot_trace⟩
  rw [hw0] at hjs
  exact_mod_cast hjs.symm

private lemma multiset_prod_sub_props {σ : ℝ → ℂ} (hσ_cont : Continuous σ)
    (hdiff_σ : ∀ θ : ℝ, DifferentiableAt ℝ σ θ) (hcont_deriv_σ : Continuous (deriv σ))
    (s : Multiset ℂ) :
    Continuous (fun θ : ℝ ↦ (s.map fun α ↦ σ θ - α).prod) ∧
    (∀ θ : ℝ, DifferentiableAt ℝ (fun t ↦ (s.map fun α ↦ σ t - α).prod) θ) ∧
    Continuous (deriv (fun x ↦ (s.map fun α ↦ σ x - α).prod)) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨?_, ?_, ?_⟩
    · simpa using continuous_const
    · intro θ; simp
    · have h0 : deriv (fun _ : ℝ ↦ (1 : ℂ)) = fun _ ↦ 0 := by ext x; simp
      simpa [h0] using continuous_const
  | @cons β t iht =>
    obtain ⟨hc_t, hd_t, hcd_t⟩ := iht
    have heq_f : (fun x : ℝ ↦ ((β ::ₘ t).map fun δ ↦ σ x - δ).prod) =
        fun x : ℝ ↦ (σ x - β) * (t.map fun δ ↦ σ x - δ).prod := by
      ext x; simp
    refine ⟨?_, ?_, ?_⟩
    · rw [heq_f]; exact (hσ_cont.sub continuous_const).mul hc_t
    · intro θ
      rw [heq_f]
      exact ((hdiff_σ θ).sub (differentiableAt_const β)).mul (hd_t θ)
    · have heq_d : deriv (fun x : ℝ ↦ (σ x - β) * (t.map fun δ ↦ σ x - δ).prod) =
          fun x : ℝ ↦ deriv (fun y ↦ σ y - β) x * (t.map fun δ ↦ σ x - δ).prod +
            (σ x - β) * deriv (fun y ↦ (t.map fun δ ↦ σ y - δ).prod) x := by
        ext x
        exact deriv_fun_mul ((hdiff_σ x).sub (differentiableAt_const β)) (hd_t x)
      rw [heq_f, heq_d]
      have hd1 : Continuous (deriv (fun y ↦ σ y - β)) := by
        have : deriv (fun y ↦ σ y - β) = deriv σ := by ext y; simp
        rw [this]; exact hcont_deriv_σ
      exact (hd1.mul hc_t).add ((hσ_cont.sub continuous_const).mul hcd_t)

private lemma signedArea_poly_inv_schlicht_circleMap_nonpos {f : ℂ → ℂ} (hf : IsSchlicht f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (P : Polynomial ℂ) :
    TauCeti.signedArea (fun θ : ℝ ↦ P.eval (f (circleMap 0 r θ))⁻¹) 0 (2 * Real.pi) ≤ 0 := by
  let σ : ℝ → ℂ := fun θ ↦ (f (circleMap 0 r θ))⁻¹
  let γ : ℝ → ℂ := fun θ ↦ P.eval (σ θ)
  obtain ⟨hAC_σ, hclosed_σ, hinj_σ, hdiff_σ, hcont_deriv_σ, hσ_cont⟩ :=
    inv_schlicht_circleMap_props hf hr0 hr1
  have hjs := jordanSign_inv_schlicht_circleMap hf hr0 hr1
  have hP_cd : ContDiff ℝ 1 (fun z : ℂ ↦ P.eval z) :=
    ContDiff.restrict_scalars (𝕜 := ℝ) (P.differentiable.contDiff (n := 1))
  have hAC_γ : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
    hAC_σ.comp_of_contDiffAt (φ := fun z : ℂ ↦ P.eval z) fun _ _ ↦ hP_cd.contDiffAt
  have hclosed_γ : γ 0 = γ (2 * Real.pi) := by
    change P.eval ((fun θ ↦ (f (circleMap 0 r θ))⁻¹) 0) =
      P.eval ((fun θ ↦ (f (circleMap 0 r θ))⁻¹) (2 * Real.pi))
    rw [hclosed_σ]
  rw [TauCeti.signedArea_eq_integral_windingWeight hAC_γ hclosed_γ]
  refine MeasureTheory.integral_nonpos fun w ↦ ?_
  by_cases hw_trace : w ∈ γ '' Set.uIcc 0 (2 * Real.pi)
  · rw [TauCeti.Green.windingWeight_eq_zero_of_mem hw_trace]
    exact le_rfl
  · rw [TauCeti.Green.windingWeight_eq_of_notMem hw_trace]
    have hw_avoid : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi), γ θ ≠ w := fun θ hθ heq ↦
      hw_trace ⟨θ, hθ, heq⟩
    let Q : Polynomial ℂ := P - Polynomial.C w
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have h0 : Q.eval (σ 0) = 0 := by simp [hQ0]
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at h0
      exact hw_avoid 0 (Set.left_mem_uIcc) h0
    have hsplits : Q.Splits := IsAlgClosed.splits Q
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    have hroots_avoid : ∀ α ∈ Q.roots, ∀ θ ∈ Set.uIcc 0 (2 * Real.pi), σ θ - α ≠ 0 := by
      intro α hα θ hθ hzero
      have hroot : Q.IsRoot α := (Polynomial.mem_roots hQ_ne).mp hα
      have hσ : σ θ = α := sub_eq_zero.mp hzero
      have hval : Q.eval (σ θ) = 0 := by rw [hσ]; exact hroot
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hval
      exact hw_avoid θ hθ hval
    have hmultiset_wn : ∀ s : Multiset ℂ,
        (∀ α ∈ s, ∀ θ ∈ Set.uIcc 0 (2 * Real.pi), σ θ - α ≠ 0) →
        (TauCeti.Contour.windingNumber
          (fun θ : ℝ ↦ (s.map fun α ↦ σ θ - α).prod) 0 (2 * Real.pi) 0).re ≤ 0 := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _
        simp [TauCeti.Contour.windingNumber_const]
      | @cons α s ih =>
        intro hs_avoid
        have hα_avoid : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi), σ θ - α ≠ 0 :=
          fun θ hθ ↦ hs_avoid α (Multiset.mem_cons_self α s) θ hθ
        have hs'_avoid : ∀ β ∈ s, ∀ θ ∈ Set.uIcc 0 (2 * Real.pi), σ θ - β ≠ 0 :=
          fun β hβ θ hθ ↦ hs_avoid β (Multiset.mem_cons_of_mem hβ) θ hθ
        have h_eq : (fun θ : ℝ ↦ ((α ::ₘ s).map fun β ↦ σ θ - β).prod) =
            fun θ : ℝ ↦ (σ θ - α) * (s.map fun β ↦ σ θ - β).prod := by
          ext θ; simp
        rw [h_eq]
        obtain ⟨hv_cont0, hv_diff0, hv_cderiv⟩ :=
          multiset_prod_sub_props hσ_cont hdiff_σ hcont_deriv_σ s
        have hu_cont : ContinuousOn (fun θ ↦ σ θ - α) (Set.uIcc 0 (2 * Real.pi)) :=
          (hAC_σ.continuousOn).sub continuousOn_const
        have hv_avoid : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi),
            (s.map fun β ↦ σ θ - β).prod ≠ 0 := by
          intro θ hθ h0
          rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
          rcases h0 with ⟨β, hβ, hβ0⟩
          exact hs'_avoid β hβ θ hθ hβ0
        have hu_diff : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi),
            DifferentiableAt ℝ (fun t ↦ σ t - α) θ :=
          fun θ _ ↦ (hdiff_σ θ).sub (differentiableAt_const α)
        have hu_int : IntervalIntegrable (fun t ↦ (σ t - α)⁻¹ * deriv (fun x ↦ σ x - α) t)
            volume 0 (2 * Real.pi) := by
          have hd_eq : deriv (fun x ↦ σ x - α) = deriv σ := by ext x; simp
          simpa only [sub_zero] using TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv
            hu_cont hα_avoid
            (by simpa [hd_eq] using hcont_deriv_σ.intervalIntegrable 0 (2 * Real.pi))
        have hv_int : IntervalIntegrable
            (fun t ↦ ((s.map fun β ↦ σ t - β).prod)⁻¹ *
              deriv (fun x ↦ (s.map fun β ↦ σ x - β).prod) t) volume 0 (2 * Real.pi) := by
          simpa only [sub_zero] using TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv
            hv_cont0.continuousOn hv_avoid
            (hv_cderiv.intervalIntegrable 0 (2 * Real.pi))
        rw [windingNumber_mul hu_cont hv_cont0.continuousOn hα_avoid hv_avoid
          hu_diff (fun θ _ ↦ hv_diff0 θ) hu_int hv_int, Complex.add_re]
        have hα_wn :
            (TauCeti.Contour.windingNumber (fun t ↦ σ t - α) 0 (2 * Real.pi) 0).re ≤ 0 := by
          have hshift := TauCeti.Contour.windingNumber_affine (γ := σ) (a := 0) (b := 2 * Real.pi)
            (c := 1) (d := -α) (z₀ := α) one_ne_zero
          simp only [one_mul, ← sub_eq_add_neg, sub_self] at hshift
          rw [hshift]
          by_cases hmem_α : α ∈ TauCeti.filledHull (σ '' Set.uIcc 0 (2 * Real.pi))
          · have hnot_tr : α ∉ σ '' Set.uIcc 0 (2 * Real.pi) := fun ⟨θ, hθ, heq⟩ ↦
              hα_avoid θ hθ (sub_eq_zero.mpr heq)
            rw [hAC_σ.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff
              Real.two_pi_pos hclosed_σ hinj_σ ⟨hmem_α, hnot_tr⟩, hjs]
            norm_num
          · rw [hAC_σ.windingNumber_eq_zero_of_notMem_filledHull hclosed_σ hmem_α]
            simp
        exact add_nonpos hα_wn (ih hs'_avoid)
    have hγ_sub : (fun θ : ℝ ↦ γ θ - w) =
        fun θ : ℝ ↦ Q.leadingCoeff * (Q.roots.map fun α ↦ σ θ - α).prod := by
      ext θ
      have hev := hsplits.eval_eq_prod_roots (σ θ)
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_C] at hev
      simpa [γ, Q] using hev
    have hshift_w := TauCeti.Contour.windingNumber_affine (γ := γ) (a := 0) (b := 2 * Real.pi)
      (c := 1) (d := -w) (z₀ := w) one_ne_zero
    simp only [one_mul, ← sub_eq_add_neg, sub_self] at hshift_w
    have hcm := TauCeti.Contour.windingNumber_const_mul
      (γ := fun θ : ℝ ↦ (Q.roots.map fun α ↦ σ θ - α).prod)
      (a := 0) (b := 2 * Real.pi) (z₀ := 0) hlc
    simp only [mul_zero] at hcm
    rw [← hshift_w, hγ_sub, hcm]
    exact hmultiset_wn Q.roots hroots_avoid

/-! ### Finite Grunsky inequality -/

private lemma fourierCoeffOn_const_smul_2pi (c : ℂ) (g : ℝ → ℂ) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ c • g θ) n =
      c • AddCircle.fourierCoeffOn Real.two_pi_pos g n := by
  simp only [AddCircle.fourierCoeffOn_eq_integral, smul_comm _ c, intervalIntegral.integral_smul]

private lemma fourierCoeffOn_sub_2pi {g₁ g₂ : ℝ → ℂ}
    (hg₁ : IntervalIntegrable g₁ volume 0 (2 * Real.pi))
    (hg₂ : IntervalIntegrable g₂ volume 0 (2 * Real.pi)) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ g₁ θ - g₂ θ) n =
      AddCircle.fourierCoeffOn Real.two_pi_pos g₁ n -
        AddCircle.fourierCoeffOn Real.two_pi_pos g₂ n := by
  have h1 : IntervalIntegrable (fun θ : ℝ ↦
      AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) • g₁ θ) volume 0 (2 * Real.pi) :=
    hg₁.continuousOn_smul
      ((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).continuousOn
  have h2 : IntervalIntegrable (fun θ : ℝ ↦
      AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) • g₂ θ) volume 0 (2 * Real.pi) :=
    hg₂.continuousOn_smul
      ((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).continuousOn
  simp only [AddCircle.fourierCoeffOn_eq_integral, smul_sub, intervalIntegral.integral_sub h1 h2]

private lemma fourierCoeffOn_grunskyTestPoly {f : ℂ → ℂ} (hf : IsSchlicht f)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (M : ℕ) (x : ℕ → ℂ) :
    let c := invSchlichtLaurentCoeff f
    let P : Polynomial ℂ := ∑ p ∈ Finset.Icc 1 M,
      Polynomial.C (x p / (p : ℂ)) * Polynomial.faberPoly c p
    let γ : ℝ → ℂ := fun θ ↦ P.eval (f (circleMap 0 r θ))⁻¹
    (∀ n : ℤ,
      AddCircle.fourierCoeffOn Real.two_pi_pos γ n =
        if n < -(M : ℤ) then 0
        else if n < 0 then (x (-n).toNat / ((-n).toNat : ℂ)) * (r : ℂ) ^ n
        else if n = 0 then 0
        else -((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p n.toNat * x p) * (r : ℂ) ^ n)) := by
  intro c P γ n
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    simp [norm_circleMap_zero, abs_of_pos hr0, hr1]
  have hne0 : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := circleMap_zero_ne_zero hr0.ne'
  have hγ_hasSum : ∀ θ : ℝ, HasSum
      (fun q' : ℕ ↦ -((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q' + 1) * x p) *
        circleMap 0 r θ ^ (q' + 1)))
      (γ θ - ∑ p ∈ Finset.Icc 1 M, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) := by
    intro θ
    have hP_eval : γ θ = ∑ p ∈ Finset.Icc 1 M,
        (x p / (p : ℂ)) * (Polynomial.faberPoly c p).eval (f (circleMap 0 r θ))⁻¹ := by
      dsimp [γ, P]
      induction (Finset.Icc 1 M) using Finset.induction_on with
      | empty => simp
      | @insert a s has ih => simp [Finset.sum_insert has, ih]
    rw [hP_eval, ← Finset.sum_sub_distrib]
    have hterm : ∀ p ∈ Finset.Icc 1 M, HasSum
        (fun q' : ℕ ↦ -((grunskyCoeff f p (q' + 1) * x p) * circleMap 0 r θ ^ (q' + 1)))
        ((x p / (p : ℂ)) * (Polynomial.faberPoly c p).eval (f (circleMap 0 r θ))⁻¹ -
          (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) := by
      intro p hp
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs := (faberPoly_inv_schlicht_hasSum hf hp1 (hmem θ) (hne0 θ)).mul_left
        (-(x p / (p : ℂ)))
      have hval : -(x p / (p : ℂ)) * ((circleMap 0 r θ)⁻¹ ^ p -
            (Polynomial.faberPoly c p).eval (f (circleMap 0 r θ))⁻¹) =
          (x p / (p : ℂ)) * (Polynomial.faberPoly c p).eval (f (circleMap 0 r θ))⁻¹ -
            (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p := by ring
      rw [hval] at hs
      refine hs.congr_fun fun q' ↦ ?_
      field_simp [hp0]
    have hsum_fin := hasSum_sum hterm
    refine hsum_fin.congr_fun fun q' ↦ ?_
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul]
  let R : ℝ := (r + 1) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR0 : 0 < R := hr0.trans hrR
  have hR_mem : (R : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    exact hR1
  have hdom_summable : Summable (fun q' : ℕ ↦
      ∑ p ∈ Finset.Icc 1 M, ‖grunskyCoeff f p (q' + 1) * x p‖ * r ^ (q' + 1)) := by
    refine summable_sum fun p _ ↦ ?_
    have hrow := (hasSum_grunskyCoeff_row hf hR_mem p).summable
    have hshift := (summable_nat_add_iff 1).mpr hrow
    have hnorm : Summable (fun q' : ℕ ↦ ‖grunskyCoeff f p (q' + 1) * (R : ℂ) ^ (q' + 1)‖) :=
      hshift.norm
    have hscaled := hnorm.mul_left ‖x p‖
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q' ↦ ?_) hscaled
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    have hle : r ^ (q' + 1) ≤ R ^ (q' + 1) := pow_le_pow_left₀ hr0.le hrR.le _
    calc ‖grunskyCoeff f p (q' + 1)‖ * ‖x p‖ * r ^ (q' + 1)
        = ‖x p‖ * (‖grunskyCoeff f p (q' + 1)‖ * r ^ (q' + 1)) := by ring
      _ ≤ ‖x p‖ * (‖grunskyCoeff f p (q' + 1)‖ * R ^ (q' + 1)) := by gcongr
  have hint_series : HasSum
      (fun q' : ℕ ↦ AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ -((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q' + 1) * x p) *
          circleMap 0 r θ ^ (q' + 1))) n)
      (AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ γ θ - ∑ p ∈ Finset.Icc 1 M, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) n) := by
    simp only [AddCircle.fourierCoeffOn_eq_integral]
    have hmul_const := intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := 0) (b := 2 * Real.pi)
      (bound := fun q' : ℕ ↦ fun _ : ℝ ↦
        ∑ p ∈ Finset.Icc 1 M, ‖grunskyCoeff f p (q' + 1) * x p‖ * r ^ (q' + 1))
      (F := fun q' : ℕ ↦ fun θ : ℝ ↦
        AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) •
          (-((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q' + 1) * x p) *
            circleMap 0 r θ ^ (q' + 1))))
      (fun q' ↦ (Continuous.aestronglyMeasurable
        (((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).smul
          (continuous_const.mul ((continuous_circleMap 0 r).pow (q' + 1))).neg)))
      (fun q' ↦ Eventually.of_forall fun θ _ ↦ ?_)
      (Eventually.of_forall fun _ _ ↦ hdom_summable)
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun θ _ ↦ (hγ_hasSum θ).const_smul _)
    · simpa [smul_eq_mul, Finset.mul_sum] using hmul_const.mul_left ((1 : ℂ) / (2 * Real.pi - 0))
    · rw [smul_eq_mul, norm_mul]
      have hf_norm : ‖AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0))‖ = 1 := by
        rw [AddCircle.fourier_coe_apply]
        have harg : 2 * ↑Real.pi * I * ↑(-n) * ↑θ / ↑(2 * Real.pi - (0 : ℝ)) =
            (((2 * Real.pi * (-n : ℤ) * θ / (2 * Real.pi - 0)) : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hf_norm, one_mul, norm_neg, norm_mul, norm_pow, norm_circleMap_zero, abs_of_pos hr0]
      exact (mul_le_mul_of_nonneg_right
        (norm_sum_le (Finset.Icc 1 M) (fun p ↦ grunskyCoeff f p (q' + 1) * x p))
        (pow_nonneg hr0.le (q' + 1))).trans_eq (Finset.sum_mul _ _ _)
  have hterm_fc : ∀ q' : ℕ,
      AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ -((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q' + 1) * x p) *
          circleMap 0 r θ ^ (q' + 1))) n =
      if n = ((q' + 1 : ℕ) : ℤ) then
        -((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q' + 1) * x p) * (r : ℂ) ^ (q' + 1))
      else 0 := by
    intro q'
    have hfun : (fun θ : ℝ ↦ -((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q' + 1) * x p) *
        circleMap 0 r θ ^ (q' + 1))) =
        fun θ : ℝ ↦ (-((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q' + 1) * x p) *
          (r : ℂ) ^ (q' + 1))) •
          (AddCircle.fourier ((q' + 1 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi - 0)) : ℂ) := by
      ext θ
      rw [AddCircle.fourier_coe_apply]
      simp only [sub_zero, circleMap, zero_add, mul_pow, ← Complex.exp_natCast_mul, smul_eq_mul]
      have hexp : Complex.exp (2 * ↑Real.pi * I * ↑((q' + 1 : ℕ) : ℤ) * ↑θ / ↑(2 * Real.pi)) =
          Complex.exp (↑(q' + 1) * (↑θ * I)) := by
        have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
        congr 1; push_cast; field_simp [hpi]
      rw [hexp]; push_cast; ring
    rw [hfun, fourierCoeffOn_const_smul_2pi, TauCeti.fourierCoeffOn_fourier]
    simp [Pi.single_apply]
  have hneg_fc : ∀ p ∈ Finset.Icc 1 M,
      AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) n =
      if n = -((p : ℕ) : ℤ) then (x p / (p : ℂ)) * (r : ℂ) ^ (-((p : ℕ) : ℤ)) else 0 := by
    intro p _
    have hfun : (fun θ : ℝ ↦ (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) =
        fun θ : ℝ ↦ ((x p / (p : ℂ)) * (r : ℂ) ^ (-((p : ℕ) : ℤ))) •
          (AddCircle.fourier (-((p : ℕ) : ℤ)) (θ : AddCircle (2 * Real.pi - 0)) : ℂ) := by
      ext θ
      rw [AddCircle.fourier_coe_apply]
      simp only [sub_zero, circleMap, zero_add, mul_inv_rev, mul_pow, inv_pow,
        ← Complex.exp_natCast_mul, ← Complex.exp_neg, zpow_neg, zpow_natCast, smul_eq_mul]
      have hexp : Complex.exp (2 * ↑Real.pi * I * ↑(-((p : ℕ) : ℤ)) * ↑θ / ↑(2 * Real.pi)) =
          Complex.exp (-(↑p * (↑θ * I))) := by
        have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
        congr 1; push_cast; field_simp [hpi]
      rw [hexp]; ring_nf
    rw [hfun, fourierCoeffOn_const_smul_2pi, TauCeti.fourierCoeffOn_fourier]
    simp [Pi.single_apply]
  have hγ_int : IntervalIntegrable γ volume 0 (2 * Real.pi) :=
    ((P.continuous.comp ((hf.differentiableOn.continuousOn.comp_continuous
      (continuous_circleMap 0 r) hmem).inv₀ fun θ ↦
        isSchlicht_map_ne_zero hf (hmem θ) (hne0 θ))).intervalIntegrable 0 (2 * Real.pi))
  have hsing_cont : Continuous
      (fun θ : ℝ ↦ ∑ p ∈ Finset.Icc 1 M, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) := by
    have hcont_on : ContinuousOn
        (fun θ : ℝ ↦ ∑ p ∈ Finset.Icc 1 M, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) Set.univ :=
      continuousOn_finsetSum _ fun p _ ↦ continuousOn_const.mul
        (((continuous_circleMap 0 r).inv₀ (circleMap_zero_ne_zero hr0.ne')).continuousOn.pow p)
    exact continuousOn_univ.mp hcont_on
  have hsing_int : IntervalIntegrable
      (fun θ : ℝ ↦ ∑ p ∈ Finset.Icc 1 M, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p)
      volume 0 (2 * Real.pi) :=
    hsing_cont.intervalIntegrable 0 (2 * Real.pi)
  have hsplit := fourierCoeffOn_sub_2pi hγ_int hsing_int n
  have hsing_fc : AddCircle.fourierCoeffOn Real.two_pi_pos
      (fun θ : ℝ ↦ ∑ p ∈ Finset.Icc 1 M, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) n =
      if n < -(M : ℤ) then 0
      else if n < 0 then (x (-n).toNat / ((-n).toNat : ℂ)) * (r : ℂ) ^ n
      else 0 := by
    have hsum_fc : ∀ s : Finset ℕ,
        AddCircle.fourierCoeffOn Real.two_pi_pos
          (fun θ : ℝ ↦ ∑ p ∈ s, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) n =
        ∑ p ∈ s, AddCircle.fourierCoeffOn Real.two_pi_pos
          (fun θ : ℝ ↦ (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) n := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp [AddCircle.fourierCoeffOn_eq_integral]
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        have ha_int : IntervalIntegrable
            (fun θ : ℝ ↦ (x a / (a : ℂ)) * (circleMap 0 r θ)⁻¹ ^ a) volume 0 (2 * Real.pi) :=
          (Continuous.intervalIntegrable (continuous_const.mul
            (((continuous_circleMap 0 r).inv₀ (circleMap_zero_ne_zero hr0.ne')).pow a)) _ _)
        have hs_int : IntervalIntegrable
            (fun θ : ℝ ↦ ∑ p ∈ s, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p)
            volume 0 (2 * Real.pi) :=
          (continuousOn_univ.mp (continuousOn_finsetSum _ fun p _ ↦ continuousOn_const.mul
            (((continuous_circleMap 0 r).inv₀ (circleMap_zero_ne_zero hr0.ne')).continuousOn.pow
              p))).intervalIntegrable 0 (2 * Real.pi)
        have hadd : AddCircle.fourierCoeffOn Real.two_pi_pos
            (fun θ : ℝ ↦ (x a / (a : ℂ)) * (circleMap 0 r θ)⁻¹ ^ a +
              ∑ p ∈ s, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) n =
            AddCircle.fourierCoeffOn Real.two_pi_pos
              (fun θ : ℝ ↦ (x a / (a : ℂ)) * (circleMap 0 r θ)⁻¹ ^ a) n +
            AddCircle.fourierCoeffOn Real.two_pi_pos
              (fun θ : ℝ ↦ ∑ p ∈ s, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) n := by
          have hi1 : IntervalIntegrable (fun θ : ℝ ↦
              AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) •
                ((x a / (a : ℂ)) * (circleMap 0 r θ)⁻¹ ^ a)) volume 0 (2 * Real.pi) :=
            ha_int.continuousOn_smul
              ((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).continuousOn
          have hi2 : IntervalIntegrable (fun θ : ℝ ↦
              AddCircle.fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) •
                ∑ p ∈ s, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) volume 0 (2 * Real.pi) :=
            hs_int.continuousOn_smul
              ((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).continuousOn
          simp only [AddCircle.fourierCoeffOn_eq_integral, smul_add,
            intervalIntegral.integral_add hi1 hi2]
        rw [hadd, ih]
    rw [hsum_fc (Finset.Icc 1 M), Finset.sum_congr rfl hneg_fc]
    split_ifs with hltM hlt0
    · refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpM := (Finset.mem_Icc.mp hp).2
      rw [ite_eq_right (by omega)]
    · have hk_mem : (-n).toNat ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (-n).toNat]
      · have hnk : n = -(((-n).toNat : ℕ) : ℤ) := by omega
        rw [ite_eq_left hnk, ← hnk]
      · intro p _ hpne
        rw [ite_eq_right (by omega)]
      · intro hnot; exact False.elim (hnot hk_mem)
    · refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp1 := (Finset.mem_Icc.mp hp).1
      rw [ite_eq_right (by omega)]
  have hpos_fc : AddCircle.fourierCoeffOn Real.two_pi_pos
      (fun θ : ℝ ↦ γ θ - ∑ p ∈ Finset.Icc 1 M, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) n =
      if 0 < n then -((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p n.toNat * x p) * (r : ℂ) ^ n)
      else 0 := by
    split_ifs with hpos
    · have hsingle : HasSum
          (fun q' : ℕ ↦ AddCircle.fourierCoeffOn Real.two_pi_pos
            (fun θ : ℝ ↦ -((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q' + 1) * x p) *
              circleMap 0 r θ ^ (q' + 1))) n)
          (-((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p n.toNat * x p) * (r : ℂ) ^ n)) := by
        refine (hasSum_ite_eq (n.toNat - 1)
          (-((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p n.toNat * x p) * (r : ℂ) ^ n))).congr_fun
          fun q' ↦ ?_
        rw [hterm_fc]
        by_cases hq : q' = n.toNat - 1
        · subst hq
          have hnq : n = ((n.toNat - 1 + 1 : ℕ) : ℤ) := by omega
          have hnat : n.toNat - 1 + 1 = n.toNat := by omega
          rw [ite_eq_left hnq, ite_eq_left rfl, hnat]
          have hrpow : (r : ℂ) ^ n = (r : ℂ) ^ n.toNat := by
            rw [← zpow_natCast, Int.toNat_of_nonneg hpos.le]
          rw [hrpow]
        · rw [ite_eq_right (by omega), ite_eq_right hq]
      exact hint_series.unique hsingle
    · have hzero : HasSum
          (fun q' : ℕ ↦ AddCircle.fourierCoeffOn Real.two_pi_pos
            (fun θ : ℝ ↦ -((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q' + 1) * x p) *
              circleMap 0 r θ ^ (q' + 1))) n) 0 := by
        have h0 : HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0 := hasSum_zero
        refine h0.congr_fun fun q' ↦ ?_
        rw [hterm_fc, ite_eq_right (by omega)]
      exact hint_series.unique hzero
  rw [hsplit] at hpos_fc
  have hsub := congrArg (· + AddCircle.fourierCoeffOn Real.two_pi_pos
      (fun θ : ℝ ↦ ∑ p ∈ Finset.Icc 1 M, (x p / (p : ℂ)) * (circleMap 0 r θ)⁻¹ ^ p) n)
    hpos_fc
  simp only [sub_add_cancel] at hsub
  rw [hsub, hsing_fc]
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · by_cases hnM : n < -(M : ℤ)
    · simp [not_lt.mpr hn_neg.le, hnM]
    · simp [not_lt.mpr hn_neg.le, hnM, hn_neg]
  · simp
  · have hn_not_neg : ¬ n < 0 := not_lt.mpr hn_pos.le
    have hn_not_ltM : ¬ n < -(M : ℤ) := by omega
    simp [hn_pos, hn_not_neg, hn_not_ltM, hn_pos.ne']

private lemma grunsky_ineq_finite_core {f : ℂ → ℂ} (hf : IsSchlicht f)
    (M : ℕ) (x : ℕ → ℂ) :
    Summable (fun q : ℕ ↦
      ((q + 1 : ℕ) : ℝ) * ‖∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q + 1) * x p‖ ^ 2) ∧
    (∑' q : ℕ, ((q + 1 : ℕ) : ℝ) * ‖∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q + 1) * x p‖ ^ 2) ≤
      ∑ p ∈ Finset.Icc 1 M, ‖x p‖ ^ 2 / (p : ℝ) := by
  generalize hP_def : (∑ p ∈ Finset.Icc 1 M,
    Polynomial.C (x p / (p : ℂ)) * Polynomial.faberPoly (invSchlichtLaurentCoeff f) p) = P
  have hfin_le : ∀ N : ℕ,
      ∑ q ∈ Finset.range N,
        ((q + 1 : ℕ) : ℝ) * ‖∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q + 1) * x p‖ ^ 2 ≤
        ∑ p ∈ Finset.Icc 1 M, ‖x p‖ ^ 2 / (p : ℝ) := by
    intro N
    have hlim_lhs : Tendsto (fun r : ℝ ↦
        ∑ q ∈ Finset.range N,
          ((q + 1 : ℕ) : ℝ) * ‖∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q + 1) * x p‖ ^ 2 *
            r ^ (2 * (q + 1)))
        (𝓝[<] 1) (𝓝 (∑ q ∈ Finset.range N,
          ((q + 1 : ℕ) : ℝ) * ‖∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q + 1) * x p‖ ^ 2)) := by
      have hc : Continuous (fun r : ℝ ↦ ∑ q ∈ Finset.range N,
          ((q + 1 : ℕ) : ℝ) * ‖∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q + 1) * x p‖ ^ 2 *
            r ^ (2 * (q + 1))) :=
        continuousOn_univ.mp (continuousOn_finsetSum _ fun q _ ↦
          continuousOn_const.mul (continuousOn_pow _))
      have h1 : Tendsto (fun r : ℝ ↦ ∑ q ∈ Finset.range N,
          ((q + 1 : ℕ) : ℝ) * ‖∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q + 1) * x p‖ ^ 2 *
            r ^ (2 * (q + 1)))
          (𝓝[<] 1) (𝓝 (∑ q ∈ Finset.range N,
            ((q + 1 : ℕ) : ℝ) * ‖∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q + 1) * x p‖ ^ 2 *
              (1 : ℝ) ^ (2 * (q + 1)))) :=
        (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [one_pow, mul_one] using h1
    have hlim_rhs : Tendsto (fun r : ℝ ↦
        ∑ p ∈ Finset.Icc 1 M, ‖x p‖ ^ 2 / (p : ℝ) * (r ^ (2 * p))⁻¹)
        (𝓝[<] 1) (𝓝 (∑ p ∈ Finset.Icc 1 M, ‖x p‖ ^ 2 / (p : ℝ))) := by
      have hc : ContinuousAt (fun r : ℝ ↦
          ∑ p ∈ Finset.Icc 1 M, ‖x p‖ ^ 2 / (p : ℝ) * (r ^ (2 * p))⁻¹) 1 :=
        (continuousOn_finsetSum _ fun p _ ↦ continuousOn_const.mul
          ((continuousOn_pow (2 * p)).inv₀ fun r hr ↦ pow_ne_zero _ hr)).continuousAt
          (isOpen_ne.mem_nhds one_ne_zero)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    obtain ⟨hr0, hr1⟩ := hr
    let γ : ℝ → ℂ := fun θ ↦ P.eval (f (circleMap 0 r θ))⁻¹
    obtain ⟨hAC_σ, hclosed_σ, _, hdiff_σ, hcont_deriv_σ, hσ_cont⟩ :=
      inv_schlicht_circleMap_props hf hr0 hr1
    have hP_cd : ContDiff ℝ 1 (fun z : ℂ ↦ P.eval z) :=
      ContDiff.restrict_scalars (𝕜 := ℝ) (P.differentiable.contDiff (n := 1))
    have hAC : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
      hAC_σ.comp_of_contDiffAt (φ := fun z : ℂ ↦ P.eval z) fun _ _ ↦ hP_cd.contDiffAt
    have hclosed : γ 0 = γ (2 * Real.pi) := by
      change P.eval ((fun θ ↦ (f (circleMap 0 r θ))⁻¹) 0) =
        P.eval ((fun θ ↦ (f (circleMap 0 r θ))⁻¹) (2 * Real.pi))
      rw [hclosed_σ]
    have hderiv : ∀ θ : ℝ, HasDerivAt γ
        (Polynomial.eval (f (circleMap 0 r θ))⁻¹ (Polynomial.derivative P) *
          deriv (fun t : ℝ ↦ (f (circleMap 0 r t))⁻¹) θ) θ := by
      intro θ
      change HasDerivAt ((fun x ↦ P.eval x) ∘ fun t : ℝ ↦ (f (circleMap 0 r t))⁻¹) _ θ
      simpa [smul_eq_mul, mul_comm] using
        (P.hasDerivAt (f (circleMap 0 r θ))⁻¹).scomp θ (hdiff_σ θ).hasDerivAt
    have hcont_d : Continuous (fun θ : ℝ ↦
        Polynomial.eval (f (circleMap 0 r θ))⁻¹ (Polynomial.derivative P) *
          deriv (fun t : ℝ ↦ (f (circleMap 0 r t))⁻¹) θ) :=
      ((P.derivative.continuous).comp hσ_cont).mul hcont_deriv_σ
    have harea := TauCeti.hasSum_mul_sq_fourierCoeffOn_signedArea Real.two_pi_pos hAC
      (Eventually.of_forall fun θ _ ↦ hderiv θ) hclosed
      ((hcont_d.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
        Ioc_subset_Icc_self).mono_exponent le_top)
    have hfc : ∀ n : ℤ, AddCircle.fourierCoeffOn Real.two_pi_pos γ n =
        if n < -(M : ℤ) then 0
        else if n < 0 then (x (-n).toNat / ((-n).toNat : ℂ)) * (r : ℂ) ^ n
        else if n = 0 then 0
        else -((∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p n.toNat * x p) * (r : ℂ) ^ n) := by
      intro n
      have h0 := fourierCoeffOn_grunskyTestPoly hf hr0 hr1 M x n
      rw [hP_def] at h0
      exact h0
    have hneg_sum : Summable (fun n : ℕ ↦ Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((n : ℤ) + 1))‖ ^ 2) :=
      harea.summable.comp_injective fun _ _ hmn ↦ by omega
    have hpos_sum : Summable (fun n : ℕ ↦ Real.pi * ((n : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2) :=
      harea.summable.comp_injective fun _ _ hmn ↦ by omega
    have heq := harea.unique (HasSum.of_nat_of_neg_add_one
      (f := fun n : ℤ ↦ Real.pi * (n : ℝ) * ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ n‖ ^ 2)
      hpos_sum.hasSum hneg_sum.hasSum)
    have hneg_val : (∑' n : ℕ, Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((n : ℤ) + 1))‖ ^ 2) =
        -(Real.pi * ∑ p ∈ Finset.Icc 1 M, ‖x p‖ ^ 2 / (p : ℝ) * (r ^ (2 * p))⁻¹) := by
      have hfin : (∑' n : ℕ, Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) *
          ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((n : ℤ) + 1))‖ ^ 2) =
          ∑ n ∈ Finset.range M, Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) *
            ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((n : ℤ) + 1))‖ ^ 2 := by
        refine tsum_eq_sum fun n hn ↦ ?_
        have hnM : M ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
        rw [hfc (-((n : ℤ) + 1)), ite_eq_left (by omega)]
        simp
      rw [hfin, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
      · intro n hn; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩
      · intro _ _ _ _ h; omega
      · intro p hp
        obtain ⟨hp1, hpM⟩ := Finset.mem_Icc.mp hp
        refine ⟨p - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro n hn
        have hnM : n < M := Finset.mem_range.mp hn
        have hp1 : 1 ≤ n + 1 := by omega
        have hp0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hneg_ltM : ¬ -((n : ℤ) + 1) < -(M : ℤ) := by omega
        have hneg_lt0 : -((n : ℤ) + 1) < 0 := by omega
        have htoNat : (-(-((n : ℤ) + 1))).toNat = n + 1 := by omega
        rw [hfc (-((n : ℤ) + 1)), ite_eq_right hneg_ltM, ite_eq_left hneg_lt0, htoNat]
        simp only [norm_mul, norm_div, Complex.norm_natCast, norm_zpow, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
          mul_pow, div_pow]
        have hpow : (r ^ (-((n : ℤ) + 1))) ^ 2 = (r ^ (2 * (n + 1)))⁻¹ := by
          rw [← zpow_natCast, ← zpow_mul,
            show (-((n : ℤ) + 1)) * (2 : ℕ) = -((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring,
            zpow_neg, zpow_natCast]
        rw [hpow]; field_simp [hp0]; push_cast; ring
    have hpos_shifted := (hasSum_nat_add_iff' 1).mpr hpos_sum.hasSum
    rw [Finset.sum_range_one, Nat.cast_zero, Int.cast_zero, mul_zero, zero_mul, sub_zero]
      at hpos_shifted
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hSA_nonpos := signedArea_poly_inv_schlicht_circleMap_nonpos hf hr0 hr1 P
    have hpart_le : ∑ q ∈ Finset.range N, Real.pi * (((q + 1 : ℕ) : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ ((q + 1 : ℕ) : ℤ)‖ ^ 2 ≤
        Real.pi * ∑ p ∈ Finset.Icc 1 M, ‖x p‖ ^ 2 / (p : ℝ) * (r ^ (2 * p))⁻¹ := by
      have hle1 := hpos_shifted.summable.sum_le_tsum (Finset.range N) (fun q _ ↦ by positivity)
      rw [hpos_shifted.tsum_eq] at hle1
      linarith
    have hpart_div := div_le_div_of_nonneg_right hpart_le Real.pi_pos.le
    rw [mul_div_cancel_left₀ _ hpi, Finset.sum_div] at hpart_div
    refine le_trans ?_ hpart_div
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have htoNat : (((q + 1 : ℕ) : ℤ)).toNat = q + 1 := by omega
    rw [hfc ((q + 1 : ℕ) : ℤ), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), htoNat]
    have hznorm : ‖(r : ℂ) ^ ((q + 1 : ℕ) : ℤ)‖ ^ 2 = r ^ (2 * (q + 1)) := by
      rw [zpow_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, ← pow_mul]
      congr 1; ring
    simp only [norm_neg, norm_mul, Int.cast_natCast, mul_pow, hznorm]
    field_simp [hpi]
    ring_nf
    exact le_rfl
  have hsum := summable_of_sum_range_le (fun q ↦ by positivity) hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hfin_le⟩

/-- **Finite Grunsky inequality (summability):** for any normalized schlicht function
$f \in \mathcal{S}$, $M \ge 1$, and vector $x_1, \dots, x_M \in \mathbb{C}$, the series
$\sum_{q=1}^\infty q \left|\sum_{p=1}^M \omega_{p,q} x_p\right|^2$ is summable. -/
theorem summable_grunsky_ineq_finite_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    (M : ℕ) (x : ℕ → ℂ) :
    Summable (fun q : ℕ ↦
      ((q + 1 : ℕ) : ℝ) * ‖∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q + 1) * x p‖ ^ 2) :=
  (grunsky_ineq_finite_core hf M x).1

/-- **Finite Grunsky inequality:** for any normalized schlicht function $f \in \mathcal{S}$,
$M \ge 1$, and vector $x_1, \dots, x_M \in \mathbb{C}$,
$\sum_{q=1}^\infty q \left|\sum_{p=1}^M \omega_{p,q} x_p\right|^2 \le \sum_{p=1}^M |x_p|^2 / p$. -/
theorem tsum_grunsky_ineq_finite_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    (M : ℕ) (x : ℕ → ℂ) :
    (∑' q : ℕ, ((q + 1 : ℕ) : ℝ) * ‖∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q + 1) * x p‖ ^ 2) ≤
      ∑ p ∈ Finset.Icc 1 M, ‖x p‖ ^ 2 / (p : ℝ) :=
  (grunsky_ineq_finite_core hf M x).2

/-! ### Column square-sum bound and full $\ell^2$ Grunsky inequality -/

/-- **Grunsky column square-sum summability:** for $f \in \mathcal{S}$ and $p \ge 1$,
$\sum_{q=1}^\infty q |\omega_{p,q}|^2$ is summable. -/
theorem summable_grunsky_col_sq_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {p : ℕ} (hp : 1 ≤ p) :
    Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * ‖grunskyCoeff f p (q + 1)‖ ^ 2) := by
  have hs := summable_grunsky_ineq_finite_of_isSchlicht hf p (Pi.single p (1 : ℂ))
  refine hs.congr fun q ↦ ?_
  have hp_mem : p ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hp, le_rfl⟩
  rw [Finset.sum_eq_single p]
  · simp
  · intro i _ hip; simp [Pi.single_eq_of_ne hip]
  · intro hnot; exact False.elim (hnot hp_mem)

/-- **Grunsky column square-sum inequality:** for $f \in \mathcal{S}$ and $p \ge 1$,
$\sum_{q=1}^\infty q |\omega_{p,q}|^2 \le 1 / p$. -/
theorem tsum_grunsky_col_sq_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {p : ℕ} (hp : 1 ≤ p) :
    (∑' q : ℕ, ((q + 1 : ℕ) : ℝ) * ‖grunskyCoeff f p (q + 1)‖ ^ 2) ≤ (p : ℝ)⁻¹ := by
  have hs := tsum_grunsky_ineq_finite_le_of_isSchlicht hf p (Pi.single p (1 : ℂ))
  have hp_mem : p ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hp, le_rfl⟩
  have hlhs : (∑' q : ℕ, ((q + 1 : ℕ) : ℝ) *
      ‖∑ i ∈ Finset.Icc 1 p, grunskyCoeff f i (q + 1) *
        (Pi.single (M := fun _ ↦ ℂ) p (1 : ℂ) i)‖ ^ 2) =
      ∑' q : ℕ, ((q + 1 : ℕ) : ℝ) * ‖grunskyCoeff f p (q + 1)‖ ^ 2 := by
    refine tsum_congr fun q ↦ ?_
    rw [Finset.sum_eq_single p]
    · simp
    · intro i _ hip; simp [Pi.single_eq_of_ne hip]
    · intro hnot; exact False.elim (hnot hp_mem)
  have hrhs : (∑ i ∈ Finset.Icc 1 p,
      ‖(Pi.single (M := fun _ ↦ ℂ) p (1 : ℂ) i)‖ ^ 2 / (i : ℝ)) = (p : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single p]
    · simp [one_div]
    · intro i _ hip; simp [Pi.single_eq_of_ne hip]
    · intro hnot; exact False.elim (hnot hp_mem)
  rwa [hlhs, hrhs] at hs

/-- Summability of the inner Grunsky series $\sum_{p=1}^\infty \omega_{p,q} x_p$ whenever
$\sum_{p=1}^\infty |x_p|^2 / p < \infty$. -/
theorem summable_grunsky_row_mul_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {x : ℕ → ℂ} (hx : Summable (fun p : ℕ ↦ ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)))
    {q : ℕ} (hq : 1 ≤ q) :
    Summable (fun p : ℕ ↦ grunskyCoeff f (p + 1) q * x (p + 1)) := by
  have hcol : Summable (fun p : ℕ ↦ ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) q‖ ^ 2) := by
    have hs := summable_grunsky_col_sq_of_isSchlicht hf hq
    refine hs.congr fun p ↦ ?_
    rw [grunskyCoeff_comm hf]
  refine Summable.of_norm_bounded (g := fun p : ℕ ↦
      (((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) q‖ ^ 2 +
        ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) / 2)
    ((hcol.add hx).div_const 2) fun p ↦ ?_
  have hp_pos : (0 : ℝ) < (p + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos p)
  have h2ab : 2 * (Real.sqrt ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) q‖) *
      (‖x (p + 1)‖ / Real.sqrt ((p + 1 : ℕ) : ℝ)) ≤
      (Real.sqrt ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) q‖) ^ 2 +
        (‖x (p + 1)‖ / Real.sqrt ((p + 1 : ℕ) : ℝ)) ^ 2 :=
    two_mul_le_add_sq _ _
  have hsq1 : (Real.sqrt ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) q‖) ^ 2 =
      ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) q‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp_pos.le]
  have hsq2 : (‖x (p + 1)‖ / Real.sqrt ((p + 1 : ℕ) : ℝ)) ^ 2 =
      ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) := by
    rw [div_pow, Real.sq_sqrt hp_pos.le]
  have hcancel : 2 * (Real.sqrt ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) q‖) *
      (‖x (p + 1)‖ / Real.sqrt ((p + 1 : ℕ) : ℝ)) =
      2 * ‖grunskyCoeff f (p + 1) q * x (p + 1)‖ := by
    rw [norm_mul]
    have hsr : Real.sqrt ((p + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
    field_simp [hsr]
  rw [hsq1, hsq2, hcancel] at h2ab
  linarith

private lemma tsum_mul_le_sqrt_mul_sqrt {a b : ℕ → ℝ}
    (ha2 : Summable (fun n ↦ a n ^ 2)) (hb2 : Summable (fun n ↦ b n ^ 2))
    (hab : Summable (fun n ↦ a n * b n)) :
    (∑' n : ℕ, a n * b n) ≤ Real.sqrt (∑' n : ℕ, a n ^ 2) * Real.sqrt (∑' n : ℕ, b n ^ 2) := by
  have hlim : Tendsto (fun M : ℕ ↦
      Real.sqrt (∑ n ∈ Finset.range M, a n ^ 2) * Real.sqrt (∑ n ∈ Finset.range M, b n ^ 2))
      atTop (𝓝 (Real.sqrt (∑' n : ℕ, a n ^ 2) * Real.sqrt (∑' n : ℕ, b n ^ 2))) :=
    ((Real.continuous_sqrt.tendsto _).comp ha2.tendsto_sum_tsum_nat).mul
      ((Real.continuous_sqrt.tendsto _).comp hb2.tendsto_sum_tsum_nat)
  refine le_of_tendsto_of_tendsto hab.tendsto_sum_tsum_nat hlim ?_
  filter_upwards with M
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) a b
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun n _ ↦ sq_nonneg (a n))]
  exact Real.le_sqrt_of_sq_le hcs

private lemma grunsky_ineq_l2_core {f : ℂ → ℂ} (hf : IsSchlicht f)
    {x : ℕ → ℂ} (hx : Summable (fun p : ℕ ↦ ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ))) :
    Summable (fun q : ℕ ↦
      ((q + 1 : ℕ) : ℝ) * ‖∑' p : ℕ, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) ∧
    (∑' q : ℕ, ((q + 1 : ℕ) : ℝ) * ‖∑' p : ℕ, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) ≤
      ∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) := by
  have hfin_le : ∀ N : ℕ, ∑ q ∈ Finset.range N,
      ((q + 1 : ℕ) : ℝ) * ‖∑' p : ℕ, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2 ≤
      ∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) := by
    intro N
    have hlim_rhs : Tendsto (fun M : ℕ ↦
        (Real.sqrt (∑ p ∈ Finset.range M, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) +
          Real.sqrt (N : ℝ) *
            Real.sqrt (∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ))) ^ 2)
        atTop (𝓝 (∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ))) := by
      have h1 : Tendsto (fun M : ℕ ↦
          ∑ p ∈ Finset.range M, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ))
          atTop (𝓝 (∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ))) :=
        hx.tendsto_sum_tsum_nat
      have htail : Tendsto (fun M : ℕ ↦
          ∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hsub_eq : ∀ M : ℕ,
            (∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ)) =
            (∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) -
              ∑ p ∈ Finset.range M, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) := by
          intro M
          have hs := hx.sum_add_tsum_nat_add M
          have hs' : (∑ p ∈ Finset.range M, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) +
              (∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ)) =
              ∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) := by
            convert hs using 2
          linarith
        simp_rw [hsub_eq]
        have hlim_sub : Tendsto (fun M : ℕ ↦
            (∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) -
              ∑ p ∈ Finset.range M, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ))
            atTop (𝓝 ((∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) -
              ∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ))) :=
          tendsto_const_nhds.sub hx.tendsto_sum_tsum_nat
        rwa [sub_self] at hlim_sub
      have hcomb := ((Real.continuous_sqrt.tendsto _).comp h1).add
        ((tendsto_const_nhds (x := Real.sqrt (N : ℝ))).mul
          ((Real.continuous_sqrt.tendsto _).comp htail))
      have hsq := hcomb.pow 2
      have hval : (Real.sqrt (∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) +
          Real.sqrt (N : ℝ) * Real.sqrt 0) ^ 2 =
          ∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_zero, mul_zero, add_zero,
          Real.sq_sqrt (tsum_nonneg fun p ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
      rwa [hval] at hsq
    refine ge_of_tendsto' hlim_rhs fun M ↦ ?_
    let S_head : ℝ := ∑ q ∈ Finset.range N,
      ((q + 1 : ℕ) : ℝ) * ‖∑ p ∈ Finset.range M, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2
    let S_tail : ℝ := ∑ q ∈ Finset.range N,
      ((q + 1 : ℕ) : ℝ) *
        ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2
    have hsplit_q : ∀ q : ℕ,
        (∑' p : ℕ, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)) =
        (∑ p ∈ Finset.range M, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)) +
          ∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1) := by
      intro q
      rw [← (summable_grunsky_row_mul_of_isSchlicht hf hx (Nat.succ_pos q)).sum_add_tsum_nat_add M]
    have hmink : ∑ q ∈ Finset.range N,
        ((q + 1 : ℕ) : ℝ) * ‖∑' p : ℕ, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2 ≤
        (Real.sqrt S_head + Real.sqrt S_tail) ^ 2 := by
      have hnorm_q : ∀ q : ℕ,
          ((q + 1 : ℕ) : ℝ) * ‖∑' p : ℕ, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2 ≤
          (Real.sqrt (((q + 1 : ℕ) : ℝ) *
            ‖∑ p ∈ Finset.range M, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) +
            Real.sqrt (((q + 1 : ℕ) : ℝ) *
              ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2)) ^ 2 := by
        intro q
        have hq0 : (0 : ℝ) ≤ (q + 1 : ℕ) := Nat.cast_nonneg _
        have htri : ‖∑' p : ℕ, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ≤
            ‖∑ p ∈ Finset.range M, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ +
              ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ := by
          rw [hsplit_q q]; exact norm_add_le _ _
        rw [Real.sqrt_mul hq0, Real.sqrt_mul hq0, Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (norm_nonneg _), ← mul_add, mul_pow, Real.sq_sqrt hq0]
        gcongr
      have h1 : ∑ q ∈ Finset.range N,
          ((q + 1 : ℕ) : ℝ) * ‖∑' p : ℕ, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2 ≤
          S_head + S_tail + 2 * ∑ q ∈ Finset.range N,
            Real.sqrt (((q + 1 : ℕ) : ℝ) *
              ‖∑ p ∈ Finset.range M, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) *
            Real.sqrt (((q + 1 : ℕ) : ℝ) *
              ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2) := by
        calc ∑ q ∈ Finset.range N,
              ((q + 1 : ℕ) : ℝ) * ‖∑' p : ℕ, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2
            ≤ ∑ q ∈ Finset.range N,
                (Real.sqrt (((q + 1 : ℕ) : ℝ) *
                  ‖∑ p ∈ Finset.range M, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) +
                  Real.sqrt (((q + 1 : ℕ) : ℝ) *
                    ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2)) ^ 2 :=
              Finset.sum_le_sum fun q _ ↦ hnorm_q q
          _ = S_head + S_tail + 2 * ∑ q ∈ Finset.range N,
                Real.sqrt (((q + 1 : ℕ) : ℝ) *
                  ‖∑ p ∈ Finset.range M, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) *
                Real.sqrt (((q + 1 : ℕ) : ℝ) *
                  ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2) := by
              have hsq_term : ∀ q ∈ Finset.range N,
                  (Real.sqrt (((q + 1 : ℕ) : ℝ) *
                    ‖∑ p ∈ Finset.range M, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) +
                    Real.sqrt (((q + 1 : ℕ) : ℝ) *
                      ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2)) ^ 2 =
                  ((q + 1 : ℕ) : ℝ) *
                    ‖∑ p ∈ Finset.range M, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2 +
                  ((q + 1 : ℕ) : ℝ) *
                    ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2 +
                  2 * (Real.sqrt (((q + 1 : ℕ) : ℝ) *
                    ‖∑ p ∈ Finset.range M, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) *
                    Real.sqrt (((q + 1 : ℕ) : ℝ) *
                      ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2)) := by
                intro q _
                rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
                ring
              rw [Finset.sum_congr rfl hsq_term, Finset.sum_add_distrib, Finset.sum_add_distrib,
                ← Finset.mul_sum]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun q ↦ Real.sqrt (((q + 1 : ℕ) : ℝ) *
          ‖∑ p ∈ Finset.range M, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2))
        (fun q ↦ Real.sqrt (((q + 1 : ℕ) : ℝ) *
          ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2))
      simp only [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))] at hcs
      have hcs_sqrt : ∑ q ∈ Finset.range N,
          Real.sqrt (((q + 1 : ℕ) : ℝ) *
            ‖∑ p ∈ Finset.range M, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) *
          Real.sqrt (((q + 1 : ℕ) : ℝ) *
            ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2) ≤
          Real.sqrt S_head * Real.sqrt S_tail := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.le_sqrt_of_sq_le hcs
      have hsq_exp : (Real.sqrt S_head + Real.sqrt S_tail) ^ 2 =
          S_head + S_tail + 2 * (Real.sqrt S_head * Real.sqrt S_tail) := by
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
      linarith
    have hS_head_le : S_head ≤ ∑ p ∈ Finset.range M, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) := by
      have hfin := tsum_grunsky_ineq_finite_le_of_isSchlicht hf M x
      have hpart := (summable_grunsky_ineq_finite_of_isSchlicht hf M x).sum_le_tsum
        (Finset.range N) (fun q _ ↦ by positivity)
      have hrhs_eq : (∑ p ∈ Finset.Icc 1 M, ‖x p‖ ^ 2 / (p : ℝ)) =
          ∑ p ∈ Finset.range M, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun p _ ↦ p - 1) ?_ ?_ ?_ ?_
        · intro p hp
          obtain ⟨hp1, hpM⟩ := Finset.mem_Icc.mp hp
          exact Finset.mem_range.mpr (by omega)
        · intro p₁ hp₁ p₂ hp₂ h
          obtain ⟨hp1, _⟩ := Finset.mem_Icc.mp hp₁
          obtain ⟨hp2, _⟩ := Finset.mem_Icc.mp hp₂
          omega
        · intro k hk
          refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega,
            by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
        · intro p hp
          have hp1 : p - 1 + 1 = p := by have := (Finset.mem_Icc.mp hp).1; omega
          rw [hp1]
      have hlhs_eq : S_head = ∑ q ∈ Finset.range N,
          ((q + 1 : ℕ) : ℝ) * ‖∑ p ∈ Finset.Icc 1 M, grunskyCoeff f p (q + 1) * x p‖ ^ 2 := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        congr 3
        refine Finset.sum_bij (fun p _ ↦ p + 1) ?_ ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hp; omega⟩
        · intro p₁ _ p₂ _ h; omega
        · intro p hp
          obtain ⟨hp1, hpM⟩ := Finset.mem_Icc.mp hp
          refine ⟨p - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hlhs_eq]
      exact hpart.trans (hfin.trans hrhs_eq.le)
    have hS_tail_le : S_tail ≤
        (N : ℝ) * ∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ) := by
      have hterm_q : ∀ q ∈ Finset.range N,
          ((q + 1 : ℕ) : ℝ) *
            ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2 ≤
          ∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ) := by
        intro q _
        have hq_pos : (0 : ℝ) < (q + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos q)
        have hrow_tail : Summable (fun k : ℕ ↦
            grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)) := by
          have hs := (summable_nat_add_iff M).mpr
            (summable_grunsky_row_mul_of_isSchlicht hf hx (Nat.succ_pos q))
          refine hs.congr fun k ↦ ?_; rw [Nat.add_right_comm]
        have hcol_tail : Summable (fun k : ℕ ↦
            ((k + M + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (k + M + 1) (q + 1)‖ ^ 2) := by
          have hcol := summable_grunsky_col_sq_of_isSchlicht hf (Nat.succ_pos q)
          have hcol' : Summable (fun p : ℕ ↦
              ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) (q + 1)‖ ^ 2) :=
            hcol.congr fun p ↦ by rw [grunskyCoeff_comm hf]
          have hs := (summable_nat_add_iff M).mpr hcol'
          refine hs.congr fun k ↦ ?_; rw [Nat.add_right_comm]
        have hx_tail : Summable (fun k : ℕ ↦
            ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ)) := by
          have hs := (summable_nat_add_iff M).mpr hx
          refine hs.congr fun k ↦ ?_; rw [Nat.add_right_comm]
        let a : ℕ → ℝ := fun k ↦
          Real.sqrt ((k + M + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (k + M + 1) (q + 1)‖
        let b : ℕ → ℝ := fun k ↦ ‖x (k + M + 1)‖ / Real.sqrt ((k + M + 1 : ℕ) : ℝ)
        have hab_summ : Summable (fun k : ℕ ↦ a k * b k) := by
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
            ((hcol_tail.add hx_tail).div_const 2)
          have hk_pos : (0 : ℝ) < (k + M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
          have h2ab := two_mul_le_add_sq (a k) (b k)
          have ha2 :
              a k ^ 2 = ((k + M + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (k + M + 1) (q + 1)‖ ^ 2 := by
            dsimp [a]; rw [mul_pow, Real.sq_sqrt hk_pos.le]
          have hb2 : b k ^ 2 = ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ) := by
            dsimp [b]; rw [div_pow, Real.sq_sqrt hk_pos.le]
          rw [ha2, hb2] at h2ab
          linarith
        have hcs_tail : ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2 ≤
            (∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (k + M + 1) (q + 1)‖ ^ 2) *
              (∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ)) := by
          have hnorm_le : ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ≤
              ∑' k : ℕ, a k * b k := by
            refine (norm_tsum_le_tsum_norm hrow_tail.norm).trans ?_
            refine Summable.tsum_le_tsum (fun k ↦ ?_) hrow_tail.norm hab_summ
            have hk_pos : (0 : ℝ) < (k + M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
            have hsr : Real.sqrt ((k + M + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
            dsimp [a, b]
            rw [norm_mul]
            field_simp [hsr]
            exact le_rfl
          have hcs_series := tsum_mul_le_sqrt_mul_sqrt
            (hcol_tail.congr fun k ↦ by
              have hk_pos : (0 : ℝ) < (k + M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
              dsimp [a]; rw [mul_pow, Real.sq_sqrt hk_pos.le])
            (hx_tail.congr fun k ↦ by
              have hk_pos : (0 : ℝ) < (k + M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
              dsimp [b]; rw [div_pow, Real.sq_sqrt hk_pos.le])
            hab_summ
          have hcs_sq := pow_le_pow_left₀ (norm_nonneg _) (hnorm_le.trans hcs_series) 2
          rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity),
            Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)] at hcs_sq
          refine hcs_sq.trans_eq ?_
          congr 1 <;> refine tsum_congr fun k ↦ ?_
          · have hk_pos : (0 : ℝ) < (k + M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
            dsimp [a]; rw [mul_pow, Real.sq_sqrt hk_pos.le]
          · have hk_pos : (0 : ℝ) < (k + M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
            dsimp [b]; rw [div_pow, Real.sq_sqrt hk_pos.le]
        have hcol_bound : (∑' k : ℕ,
            ((k + M + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (k + M + 1) (q + 1)‖ ^ 2) ≤
            ((q + 1 : ℕ) : ℝ)⁻¹ := by
          have hfull := tsum_grunsky_col_sq_le_of_isSchlicht hf (Nat.succ_pos q)
          have hcol := summable_grunsky_col_sq_of_isSchlicht hf (Nat.succ_pos q)
          have hcol' : Summable (fun p : ℕ ↦
              ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) (q + 1)‖ ^ 2) :=
            hcol.congr fun p ↦ by rw [grunskyCoeff_comm hf]
          have hsplit := hcol'.sum_add_tsum_nat_add M
          have htsum_eq : (∑' p : ℕ,
              ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) (q + 1)‖ ^ 2) =
              ∑' p : ℕ, ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (q + 1) (p + 1)‖ ^ 2 :=
            tsum_congr fun p ↦ by rw [grunskyCoeff_comm hf]
          have hnonneg : 0 ≤ ∑ p ∈ Finset.range M,
              ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) (q + 1)‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have hpart_tsum : (∑' k : ℕ,
              ((k + M + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (k + M + 1) (q + 1)‖ ^ 2) ≤
              ∑' p : ℕ, ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) (q + 1)‖ ^ 2 := by
            calc (∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (k + M + 1) (q + 1)‖ ^ 2)
                ≤ (∑ p ∈ Finset.range M,
                    ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) (q + 1)‖ ^ 2) +
                    ∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) *
                      ‖grunskyCoeff f (k + M + 1) (q + 1)‖ ^ 2 := le_add_of_nonneg_left hnonneg
              _ = ∑' p : ℕ, ((p + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (p + 1) (q + 1)‖ ^ 2 := by
                  rw [← hsplit]
          rw [htsum_eq] at hpart_tsum
          exact hpart_tsum.trans hfull
        calc ((q + 1 : ℕ) : ℝ) *
              ‖∑' k : ℕ, grunskyCoeff f (k + M + 1) (q + 1) * x (k + M + 1)‖ ^ 2
            ≤ ((q + 1 : ℕ) : ℝ) *
                ((∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) * ‖grunskyCoeff f (k + M + 1) (q + 1)‖ ^ 2) *
                  (∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ))) := by gcongr
          _ ≤ ((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ)⁻¹ *
                (∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ))) := by gcongr
          _ = ∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ) := by
              rw [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul]
      calc S_tail ≤ ∑ _ ∈ Finset.range N,
            ∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm_q
        _ = (N : ℝ) * ∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ) := by simp
    have hsqrt_le : Real.sqrt S_head + Real.sqrt S_tail ≤
        Real.sqrt (∑ p ∈ Finset.range M, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) +
          Real.sqrt (N : ℝ) *
            Real.sqrt (∑' k : ℕ, ‖x (k + M + 1)‖ ^ 2 / ((k + M + 1 : ℕ) : ℝ)) := by
      have h2 := Real.sqrt_le_sqrt hS_tail_le
      rw [Real.sqrt_mul (Nat.cast_nonneg N)] at h2
      exact add_le_add (Real.sqrt_le_sqrt hS_head_le) h2
    exact hmink.trans (pow_le_pow_left₀ (by positivity) hsqrt_le 2)
  have hsum := summable_of_sum_range_le (fun q ↦ by positivity) hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hfin_le⟩

/-- **Full $\ell^2$ Grunsky inequality (summability):** for any normalized schlicht function
$f \in \mathcal{S}$ and sequence $x$ with $\sum_{p=1}^\infty |x_p|^2 / p < \infty$, the series
$\sum_{q=1}^\infty q \left|\sum_{p=1}^\infty \omega_{p,q} x_p\right|^2$ is summable. -/
theorem summable_grunsky_ineq_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {x : ℕ → ℂ} (hx : Summable (fun p : ℕ ↦ ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ))) :
    Summable (fun q : ℕ ↦
      ((q + 1 : ℕ) : ℝ) * ‖∑' p : ℕ, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) :=
  (grunsky_ineq_l2_core hf hx).1

/-- **Full $\ell^2$ Grunsky inequality:** for any normalized schlicht function $f \in \mathcal{S}$
and sequence $x$ with $\sum_{p=1}^\infty |x_p|^2 / p < \infty$,
$\sum_{q=1}^\infty q \left|\sum_{p=1}^\infty \omega_{p,q} x_p\right|^2 \le
\sum_{p=1}^\infty |x_p|^2 / p$. -/
theorem tsum_grunsky_ineq_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {x : ℕ → ℂ} (hx : Summable (fun p : ℕ ↦ ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ))) :
    (∑' q : ℕ, ((q + 1 : ℕ) : ℝ) * ‖∑' p : ℕ, grunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) ≤
      ∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) :=
  (grunsky_ineq_l2_core hf hx).2

end Complex
