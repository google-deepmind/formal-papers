module

public import PaperLib.Analysis.Fourier.BeurlingFrame.Basic
public import PaperLib.Analysis.Fourier.BochnerPlancherel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Beurling's Multidimensional Exponential Frame Theorem

Establishes Beurling's multidimensional nonharmonic exponential frame theorem on subsets of the
closed unit ball in `EuclideanSpace ℝ (Fin d)`: if `Λ` is uniformly discrete and has covering
radius `ρ < π / 2`, then for every measurable subset `E ⊆ closedBall 0 1`,
`{expBasisLp E _ ((2π)⁻¹ • λ)}` (`λ ∈ Λ`, corresponding to the angular exponentials
`ξ ↦ exp(i ⟪λ, ξ⟫)`) is a Hilbert frame for `L²(E)` with uniform bounds `0 < A ≤ B` depending
only on `(d, ρ, Λ)`.

## Main declarations

* `InnerProductSpace.exists_isBesselFamily_expBasisLp_closedBall`
* `MeasureTheory.szego_phase_ineq_of_bandlimited_integral`
* `MeasureTheory.norm_bandlimited_integral_le_div_cos_of_hasCoveringRadiusLe`
* `MeasureTheory.iSup_norm_bandlimited_integral_le_div_cos`
* `InnerProductSpace.exists_isHilbertFrame_expBasisLp_closedBall_one`
* `InnerProductSpace.exists_isHilbertFrame_expBasisLp_of_hasCoveringRadiusLe`

## References

* Benjamin Aaron Bailey, *Sampling and Recovery of Multidimensional Bandlimited Functions via
  Frames*, arXiv:1009.2043 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise RealInnerProductSpace

/-! ### 1. Ball-averaging Plancherel Bessel bound -/

namespace InnerProductSpace

section ClosedBallBessel

private lemma cos_one_pos_aux : 0 < Real.cos 1 := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith [Real.pi_gt_three]

private lemma norm_two_pi_half_mul_sq {d : ℕ} (w : ℂ) :
    ‖(((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * w‖ ^ 2 = (2 * Real.pi) ^ d * ‖w‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast ((2 * Real.pi) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity),
    show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma star_expBasisFun_inv_two_pi_smul {d : ℕ} (z ξ : EuclideanSpace ℝ (Fin d)) :
    star (MeasureTheory.expBasisFun ((2 * Real.pi)⁻¹ • z) ξ) =
      Complex.exp (-((⟪z, ξ⟫_ℝ : ℂ) * Complex.I)) := by
  rw [MeasureTheory.expBasisFun_eq_exp, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  rw [real_inner_smul_left]
  simp only [map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

private lemma inner_expBasisLp_inv_two_pi_smul {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (hE : volume E ≠ ⊤)
    (z : EuclideanSpace ℝ (Fin d)) (u : Lp ℂ 2 (volume.restrict E)) :
    ⟪MeasureTheory.expBasisLp E hE ((2 * Real.pi)⁻¹ • z), u⟫_ℂ =
      ∫ ξ in E, Complex.exp (-((⟪z, ξ⟫_ℝ : ℂ) * Complex.I)) * (u : _) ξ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.coeFn_expBasisLp E hE ((2 * Real.pi)⁻¹ • z)] with ξ hξ
  rw [hξ, RCLike.inner_apply, ← RCLike.star_def, star_expBasisFun_inv_two_pi_smul, mul_comm]

private lemma scale_bochnerFourier_indicator_eq {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E)
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (z : EuclideanSpace ℝ (Fin d)) :
    (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        MeasureTheory.bochnerFourier (E.indicator g) z =
      ∫ ξ in E, Complex.exp (-((⟪z, ξ⟫_ℝ : ℂ) * Complex.I)) * g ξ := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [MeasureTheory.bochnerFourier_apply, hfin, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.rpow_add (by positivity),
    show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_mul]
  have heq : (fun ξ ↦ Complex.exp (-(⟪ξ, z⟫_ℝ : ℂ) * Complex.I) • E.indicator g ξ) =
      E.indicator (fun ξ ↦ Complex.exp (-((⟪z, ξ⟫_ℝ : ℂ) * Complex.I)) * g ξ) := by
    ext ξ
    rw [real_inner_comm z ξ, neg_mul]
    by_cases hξ : ξ ∈ E <;> simp [hξ, smul_eq_mul]
  rw [heq, integral_indicator hE]

private lemma sq_setIntegral_le_volume_mul_setIntegral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hS_top : μ S ≠ ⊤)
    {f : α → ℝ} (hf : IntegrableOn f S μ) (hf2 : IntegrableOn (fun z ↦ f z ^ 2) S μ) :
    (∫ z in S, f z ∂μ) ^ 2 ≤ (μ S).toReal * ∫ z in S, f z ^ 2 ∂μ := by
  let V : ℝ := (μ S).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hV_nn with hV0 | hV_pos
  · have hμS : μ S = 0 :=
      (ENNReal.toReal_eq_zero_iff (μ S)).mp hV0.symm |>.resolve_right hS_top
    have hres : μ.restrict S = 0 := Measure.restrict_eq_zero.mpr hμS
    simp [hres]
  · have : IsFiniteMeasure (μ.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hS_top⟩
    let I₁ : ℝ := ∫ z in S, f z ∂μ
    let a : ℝ := I₁ / V
    have hint_sub : IntegrableOn (fun z ↦ f z ^ 2 - 2 * a * f z) S μ :=
      hf2.sub (hf.const_mul (2 * a))
    have hint_const : IntegrableOn (fun _ : α ↦ a ^ 2) S μ := integrable_const (a ^ 2)
    have hnonneg : 0 ≤ ∫ z in S, (f z - a) ^ 2 ∂μ :=
      integral_nonneg fun z ↦ sq_nonneg (f z - a)
    have hexpand : (fun z : α ↦ (f z - a) ^ 2) = fun z ↦ (f z ^ 2 - 2 * a * f z) + a ^ 2 := by
      ext z; ring
    rw [hexpand, integral_add hint_sub hint_const, integral_sub hf2 (hf.const_mul (2 * a)),
      integral_const_mul, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
      at hnonneg
    change 0 ≤ (∫ z in S, f z ^ 2 ∂μ) - 2 * a * I₁ + V * a ^ 2 at hnonneg
    have halg : 2 * a * I₁ - V * a ^ 2 = I₁ ^ 2 / V := by
      dsimp only [a]
      field_simp [hV_pos.ne']
      ring
    have hdiv : I₁ ^ 2 / V ≤ ∫ z in S, f z ^ 2 ∂μ := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ hV_pos).mp hdiv

private lemma norm_sq_Lp_restrict_eq_setIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (u : Lp ℂ 2 (μ.restrict S)) :
    ‖u‖ ^ 2 = ∫ x in S, ‖(u : α → ℂ) x‖ ^ 2 ∂μ := by
  have hre : ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u x))

/-- **Ball-Averaging Plancherel Bessel Bound**:
for any `d : ℕ`, `R > 0`, and uniformly discrete subset `Λ ⊆ EuclideanSpace ℝ (Fin d)`, there
exists `B > 0` such that `{expBasisLp (closedBall 0 R) _ ((2π)⁻¹ • x)}_{x ∈ Λ}` is a `B`-Bessel
family in `L²(closedBall 0 R)`. -/
theorem exists_isBesselFamily_expBasisLp_closedBall {d : ℕ} {R : ℝ} (hR : 0 < R)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : Metric.IsUniformlyDiscrete Λ) :
    ∃ B : ℝ, 0 < B ∧ IsBesselFamily ℂ
      (fun x : Λ ↦ MeasureTheory.expBasisLp (Metric.closedBall 0 R)
        (MeasureTheory.volume_closedBall_ne_top d 0 R)
        ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d)))) B := by
  have : Countable Λ := hΛ.countable.to_subtype
  obtain ⟨δ, hδ, hpair⟩ := hΛ
  let r₀ : ℝ := min (δ / 2) R⁻¹
  have hr₀ : 0 < r₀ := lt_min (half_pos hδ) (inv_pos.mpr hR)
  have hr₀_δ : r₀ ≤ δ / 2 := min_le_left _ _
  have hr₀_R : r₀ ≤ R⁻¹ := min_le_right _ _
  let U₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r₀
  let B_R : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  have hU₀_meas : MeasurableSet U₀ := measurableSet_ball
  have hBR_meas : MeasurableSet B_R := measurableSet_closedBall
  have hU₀_top : volume U₀ ≠ ⊤ := MeasureTheory.volume_ball_ne_top d 0 r₀
  have hBR_top : volume B_R ≠ ⊤ := MeasureTheory.volume_closedBall_ne_top d 0 R
  have : IsFiniteMeasure (volume.restrict U₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hU₀_top⟩
  have : IsFiniteMeasure (volume.restrict B_R) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hBR_top⟩
  let V₀ : ℝ := (volume U₀).toReal
  have hV₀_pos : 0 < V₀ :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr₀)).ne' hU₀_top
  let m : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun ξ ↦ ∫ w in U₀, Complex.exp (-((⟪w, ξ⟫_ℝ : ℂ) * Complex.I))
  have hm_cont : Continuous m := by
    refine continuous_of_dominated
      (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (fun ξ ↦ .of_forall fun w ↦ ?_)
      (integrable_const (1 : ℝ))
      (.of_forall fun _ ↦ by fun_prop)
    have heq : -((⟪w, ξ⟫_ℝ : ℂ) * Complex.I) = ((-⟪w, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  let c₀ : ℝ := Real.cos 1 * V₀
  have hc₀_pos : 0 < c₀ := mul_pos cos_one_pos_aux hV₀_pos
  have hm_ge : ∀ ξ ∈ B_R, c₀ ≤ ‖m ξ‖ := by
    intro ξ hξ
    have hξ_norm : ‖ξ‖ ≤ R := by simpa [B_R, Metric.mem_closedBall, dist_zero_right] using hξ
    have hint_exp : IntegrableOn
        (fun w : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (-((⟪w, ξ⟫_ℝ : ℂ) * Complex.I)))
        U₀ volume := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun w ↦ ?_)
      have heq : -((⟪w, ξ⟫_ℝ : ℂ) * Complex.I) = ((-⟪w, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    have hre_eq : (m ξ).re = ∫ w in U₀, Real.cos ⟪w, ξ⟫_ℝ := by
      change Complex.reCLM (∫ w in U₀, Complex.exp (-((⟪w, ξ⟫_ℝ : ℂ) * Complex.I))) = _
      rw [← Complex.reCLM.integral_comp_comm hint_exp]
      refine setIntegral_congr_fun hU₀_meas fun w _ ↦ ?_
      have heq : -((⟪w, ξ⟫_ℝ : ℂ) * Complex.I) = ((-⟪w, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      change (Complex.exp (-((⟪w, ξ⟫_ℝ : ℂ) * Complex.I))).re = _
      rw [heq, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hcos_ge : ∀ w ∈ U₀, Real.cos 1 ≤ Real.cos ⟪w, ξ⟫_ℝ := by
      intro w hw
      have hw_norm : ‖w‖ < r₀ := by simpa [U₀, Metric.mem_ball, dist_zero_right] using hw
      have habs : |⟪w, ξ⟫_ℝ| ≤ 1 := by
        calc |⟪w, ξ⟫_ℝ| ≤ ‖w‖ * ‖ξ‖ := abs_real_inner_le_norm w ξ
          _ ≤ r₀ * R := mul_le_mul hw_norm.le hξ_norm (norm_nonneg _) hr₀.le
          _ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_right hr₀_R hR.le
          _ = 1 := inv_mul_cancel₀ hR.ne'
      rw [← Real.cos_abs ⟪w, ξ⟫_ℝ]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_gt_three])⟩
        ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩ habs
    have hint_cos :
        IntegrableOn (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.cos ⟪w, ξ⟫_ℝ) U₀ volume :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hconst_le : c₀ ≤ (m ξ).re := by
      rw [hre_eq]
      have h1 : (∫ _ in U₀, Real.cos 1) ≤ ∫ w in U₀, Real.cos ⟪w, ξ⟫_ℝ :=
        setIntegral_mono_on (integrable_const _) hint_cos hU₀_meas hcos_ge
      simpa [c₀, V₀, Measure.real, mul_comm] using h1
    exact hconst_le.trans (Complex.re_le_norm (m ξ))
  let B_const : ℝ := (2 * Real.pi) ^ d / (Real.cos 1 ^ 2 * V₀)
  have hB_pos : 0 < B_const := by
    have hcos_pos := cos_one_pos_aux
    positivity
  refine ⟨B_const, hB_pos, isBesselFamily_iff.mpr ⟨hB_pos.le, fun u ↦ ?_⟩⟩
  let v : EuclideanSpace ℝ (Fin d) → ℂ :=
    B_R.indicator fun ξ ↦ (u : EuclideanSpace ℝ (Fin d) → ℂ) ξ / m ξ
  have hv_aesm : AEStronglyMeasurable v volume := by
    rw [aestronglyMeasurable_indicator_iff hBR_meas]
    refine ((Lp.aestronglyMeasurable u).mul hm_cont.measurable.inv.aestronglyMeasurable).congr
      (.of_forall fun ξ ↦ ?_)
    simp [div_eq_mul_inv]
  have hu_ind_mem : MemLp (B_R.indicator (u : EuclideanSpace ℝ (Fin d) → ℂ)) 2 volume := by
    rw [memLp_indicator_iff_restrict hBR_meas.nullMeasurableSet]
    exact Lp.memLp u
  have hv_le_u : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖v ξ‖ ≤ c₀⁻¹ * ‖B_R.indicator (u : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ := by
    intro ξ
    by_cases hξ : ξ ∈ B_R
    · simp only [v, Set.indicator_of_mem hξ, norm_div]
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀_pos (hm_ge ξ hξ)) (norm_nonneg _)
    · simp [v, Set.indicator_of_notMem hξ]
  have hv_mem2 : MemLp v 2 volume :=
    (hu_ind_mem.norm.const_mul c₀⁻¹).mono' hv_aesm (.of_forall hv_le_u)
  have hv_int_on :
      IntegrableOn (fun ξ ↦ (u : EuclideanSpace ℝ (Fin d) → ℂ) ξ / m ξ) B_R volume := by
    have hm_res : MemLp (fun ξ ↦ (u : EuclideanSpace ℝ (Fin d) → ℂ) ξ / m ξ) 2
        (volume.restrict B_R) := by
      rwa [← memLp_indicator_iff_restrict hBR_meas.nullMeasurableSet]
    exact hm_res.integrable one_le_two
  have hv_int : Integrable v volume := (integrable_indicator_iff hBR_meas).mpr hv_int_on
  have hv_sq_le : (∫ ξ, ‖v ξ‖ ^ 2) ≤ c₀⁻¹ ^ 2 * ‖u‖ ^ 2 := by
    have hv_sq_int : Integrable (fun ξ ↦ ‖v ξ‖ ^ 2) volume :=
      hv_mem2.integrable_norm_pow two_ne_zero
    have hu_sq_int : Integrable (fun ξ ↦ ‖B_R.indicator (u : _) ξ‖ ^ 2) volume :=
      hu_ind_mem.integrable_norm_pow two_ne_zero
    have hpt_sq : ∀ ξ, ‖v ξ‖ ^ 2 ≤ c₀⁻¹ ^ 2 * ‖B_R.indicator (u : _) ξ‖ ^ 2 := fun ξ ↦ by
      calc ‖v ξ‖ ^ 2 ≤ (c₀⁻¹ * ‖B_R.indicator (u : _) ξ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hv_le_u ξ) 2
        _ = c₀⁻¹ ^ 2 * ‖B_R.indicator (u : _) ξ‖ ^ 2 := by ring
    calc (∫ ξ, ‖v ξ‖ ^ 2)
        ≤ ∫ ξ, c₀⁻¹ ^ 2 * ‖B_R.indicator (u : _) ξ‖ ^ 2 :=
          integral_mono hv_sq_int (hu_sq_int.const_mul _) hpt_sq
      _ = c₀⁻¹ ^ 2 * ∫ ξ, ‖B_R.indicator (u : _) ξ‖ ^ 2 := integral_const_mul _ _
      _ = c₀⁻¹ ^ 2 * ∫ ξ in B_R, ‖(u : _) ξ‖ ^ 2 := by
          congr 1
          have hind_eq : (fun ξ ↦ ‖B_R.indicator (u : _) ξ‖ ^ 2) =
              B_R.indicator (fun ξ ↦ ‖(u : _) ξ‖ ^ 2) := by
            ext ξ; by_cases hξ : ξ ∈ B_R <;> simp [hξ]
          rw [hind_eq, integral_indicator hBR_meas]
      _ = c₀⁻¹ ^ 2 * ‖u‖ ^ 2 := by rw [norm_sq_Lp_restrict_eq_setIntegral u]
  have hbf_mem2 : MemLp (MeasureTheory.bochnerFourier v) 2 volume :=
    hv_int.memLp_bochnerFourier_two hv_mem2
  have hbf_sq_int : Integrable (fun z ↦ ‖MeasureTheory.bochnerFourier v z‖ ^ 2) volume :=
    hbf_mem2.integrable_norm_pow two_ne_zero
  have hterm_le : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖⟪MeasureTheory.expBasisLp B_R hBR_top ((2 * Real.pi)⁻¹ • x), u⟫_ℂ‖ ^ 2 ≤
        (2 * Real.pi) ^ d * V₀ *
          ∫ z in Metric.ball x r₀, ‖MeasureTheory.bochnerFourier v z‖ ^ 2 := by
    intro x
    have hball_vol : volume (Metric.ball x r₀) = volume U₀ := by
      have hpre : (fun z ↦ z - x) ⁻¹' U₀ = Metric.ball x r₀ := by
        ext z; simp [U₀, Metric.mem_ball, dist_eq_norm]
      rw [← hpre,
        (measurePreserving_sub_right volume x).measure_preimage hU₀_meas.nullMeasurableSet]
    have hball_top : volume (Metric.ball x r₀) ≠ ⊤ := hball_vol ▸ hU₀_top
    have hfub : (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        (∫ z in Metric.ball x r₀, MeasureTheory.bochnerFourier v z) =
        ⟪MeasureTheory.expBasisLp B_R hBR_top ((2 * Real.pi)⁻¹ • x), u⟫_ℂ := by
      have hshift : (∫ z in Metric.ball x r₀, MeasureTheory.bochnerFourier v z) =
          ∫ w in U₀, MeasureTheory.bochnerFourier v (w + x) := by
        rw [← integral_indicator measurableSet_ball, ← integral_indicator hU₀_meas,
          ← (measurePreserving_add_right volume x).integral_comp
            (Homeomorph.addRight x).measurableEmbedding]
        refine integral_congr_ae (.of_forall fun w ↦ ?_)
        have hmem_iff : w + x ∈ Metric.ball x r₀ ↔ w ∈ U₀ := by
          simp [U₀, Metric.mem_ball, dist_eq_norm]
        by_cases hw : w ∈ U₀
        · simp [Set.indicator_of_mem hw, Set.indicator_of_mem (hmem_iff.mpr hw)]
        · have hnot : w + x ∉ Metric.ball x r₀ := fun hm ↦ hw (hmem_iff.mp hm)
          simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hnot]
      rw [hshift, ← integral_const_mul]
      have hpoint : ∀ w : EuclideanSpace ℝ (Fin d),
          (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * MeasureTheory.bochnerFourier v (w + x) =
            ∫ ξ in B_R,
              Complex.exp (-((⟪w + x, ξ⟫_ℝ : ℂ) * Complex.I)) * ((u : _) ξ / m ξ) := fun w ↦
        scale_bochnerFourier_indicator_eq hBR_meas _ (w + x)
      simp_rw [hpoint]
      let K : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℂ :=
        fun p ↦ Complex.exp (-((⟪p.1 + x, p.2⟫_ℝ : ℂ) * Complex.I)) * ((u : _) p.2 / m p.2)
      have hK_int : Integrable K ((volume.restrict U₀).prod (volume.restrict B_R)) := by
        have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (1 : ℝ) * ‖(u : _) p.2 / m p.2‖)
            ((volume.restrict U₀).prod (volume.restrict B_R)) :=
          (integrable_const (1 : ℝ)).mul_prod hv_int_on.norm
        have hK_aesm : AEStronglyMeasurable K
            ((volume.restrict U₀).prod (volume.restrict B_R)) :=
          (Continuous.aestronglyMeasurable (by fun_prop)).mul
            hv_int_on.aestronglyMeasurable.comp_snd
        refine hdom.mono' hK_aesm (.of_forall fun p ↦ ?_)
        dsimp only [K]
        rw [norm_mul, one_mul]
        have heq : -((⟪p.1 + x, p.2⟫_ℝ : ℂ) * Complex.I) =
            ((-⟪p.1 + x, p.2⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hfub_eq := (MeasureTheory.integral_prod_symm K hK_int).symm.trans
        (MeasureTheory.integral_prod K hK_int)
      rw [hfub_eq.symm, inner_expBasisLp_inv_two_pi_smul B_R hBR_top x u]
      refine setIntegral_congr_fun hBR_meas fun ξ hξ_mem ↦ ?_
      have hm_ne : m ξ ≠ 0 := fun h0 ↦ by
        have := hm_ge ξ hξ_mem; rw [h0, norm_zero] at this; linarith
      have hw_split : (∫ w in U₀, K (w, ξ)) =
          (Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) * ((u : _) ξ / m ξ)) * m ξ := by
        dsimp only [K, m]
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hU₀_meas fun w _ ↦ ?_
        rw [inner_add_left, Complex.ofReal_add, add_mul, neg_add, Complex.exp_add]
        ring
      rw [hw_split, mul_assoc, div_mul_cancel₀ _ hm_ne]
    have hbf_norm_int : IntegrableOn (fun z ↦ ‖MeasureTheory.bochnerFourier v z‖)
        (Metric.ball x r₀) volume := by
      have : IsFiniteMeasure (volume.restrict (Metric.ball x r₀)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hball_top⟩
      exact (hbf_mem2.restrict (Metric.ball x r₀)).norm.integrable one_le_two
    have hcs := sq_setIntegral_le_volume_mul_setIntegral_sq hball_top
      hbf_norm_int hbf_sq_int.integrableOn
    rw [hball_vol] at hcs
    have hnorm_le : ‖∫ z in Metric.ball x r₀, MeasureTheory.bochnerFourier v z‖ ^ 2 ≤
        V₀ * ∫ z in Metric.ball x r₀, ‖MeasureTheory.bochnerFourier v z‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans hcs
    rw [← hfub, norm_two_pi_half_mul_sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hnorm_le (by positivity)
  have hfinset_le : ∀ F : Finset Λ,
      ∑ x ∈ F,
        ‖⟪MeasureTheory.expBasisLp B_R hBR_top
          ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d))), u⟫_ℂ‖ ^ 2 ≤
        B_const * ‖u‖ ^ 2 := by
    intro F
    have hdisj : (F : Set Λ).PairwiseDisjoint
        (fun x : Λ ↦ Metric.ball (x : EuclideanSpace ℝ (Fin d)) r₀) := by
      intro x _ y _ hxy
      have hne : (x : EuclideanSpace ℝ (Fin d)) ≠ y := Subtype.coe_ne_coe.mpr hxy
      exact Metric.ball_disjoint_ball (by linarith [hpair x.property y.property hne])
    have hsum_balls : ∑ x ∈ F,
        (∫ z in Metric.ball (x : EuclideanSpace ℝ (Fin d)) r₀,
          ‖MeasureTheory.bochnerFourier v z‖ ^ 2) ≤ ∫ ξ, ‖v ξ‖ ^ 2 := by
      rw [← integral_biUnion_finset F (fun _ _ ↦ measurableSet_ball) hdisj
        (fun _ _ ↦ hbf_sq_int.integrableOn)]
      exact (setIntegral_le_integral hbf_sq_int
        (.of_forall fun _ ↦ sq_nonneg _)).trans_eq
        (hv_int.integral_norm_sq_bochnerFourier_eq hv_mem2)
    calc ∑ x ∈ F,
            ‖⟪MeasureTheory.expBasisLp B_R hBR_top
              ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d))), u⟫_ℂ‖ ^ 2
        ≤ ∑ x ∈ F, (2 * Real.pi) ^ d * V₀ *
            ∫ z in Metric.ball (x : EuclideanSpace ℝ (Fin d)) r₀,
              ‖MeasureTheory.bochnerFourier v z‖ ^ 2 :=
          Finset.sum_le_sum fun x _ ↦ hterm_le x
      _ = (2 * Real.pi) ^ d * V₀ *
            ∑ x ∈ F, ∫ z in Metric.ball (x : EuclideanSpace ℝ (Fin d)) r₀,
              ‖MeasureTheory.bochnerFourier v z‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (2 * Real.pi) ^ d * V₀ * (c₀⁻¹ ^ 2 * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hsum_balls.trans hv_sq_le) (by positivity)
      _ = B_const * ‖u‖ ^ 2 := by
          dsimp only [B_const, c₀]
          have hcos_ne : Real.cos 1 ≠ 0 := cos_one_pos_aux.ne'
          field_simp [hcos_ne, hV₀_pos.ne']
  have hsummable : Summable fun x : Λ ↦
      ‖⟪MeasureTheory.expBasisLp B_R hBR_top
        ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d))), u⟫_ℂ‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfinset_le
  exact ⟨hsummable, hsummable.tsum_le_of_sum_le hfinset_le⟩

end ClosedBallBessel

end InnerProductSpace

/-! ### 2. Szegő's phase inequality and multidimensional cosine sampling bound -/

namespace MeasureTheory

section SzegoCosineBound

private noncomputable def szegoPeriodFun (α v : ℝ) : ℂ :=
  (Real.cos α + 2 * Complex.I * (v : ℂ) * Real.sin α) *
    Complex.exp (-2 * Complex.I * (α : ℂ) * (v : ℂ))

private lemma szegoPeriodFun_neg_half (α : ℝ) : szegoPeriodFun α (-1 / 2) = 1 := by
  dsimp only [szegoPeriodFun]
  have h1 : (Real.cos α : ℂ) + 2 * Complex.I * ((-1 / 2 : ℝ) : ℂ) * Real.sin α =
      Complex.exp (-((α : ℂ) * Complex.I)) := by
    have he := Complex.exp_mul_I (-(α : ℂ))
    rw [neg_mul] at he
    rw [he, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    push_cast; ring
  have h2 : -2 * Complex.I * (α : ℂ) * ((-1 / 2 : ℝ) : ℂ) = (α : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma szegoPeriodFun_pos_half (α : ℝ) : szegoPeriodFun α (1 / 2) = 1 := by
  dsimp only [szegoPeriodFun]
  have h1 : (Real.cos α : ℂ) + 2 * Complex.I * ((1 / 2 : ℝ) : ℂ) * Real.sin α =
      Complex.exp ((α : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    push_cast; ring
  have h2 : -2 * Complex.I * (α : ℂ) * ((1 / 2 : ℝ) : ℂ) = -((α : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h1, h2, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private noncomputable def szegoCircleMap (α : ℝ) : C(UnitAddCircle, ℂ) where
  toFun := AddCircle.liftIoc (1 : ℝ) (-1 / 2) (szegoPeriodFun α)
  continuous_toFun := by
    refine AddCircle.liftIoc_continuous ?_
      (Continuous.continuousOn (by unfold szegoPeriodFun; fun_prop))
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      szegoPeriodFun_neg_half, szegoPeriodFun_pos_half]

private lemma szego_beta_ne_zero {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (k : ℤ) :
    α + (k : ℝ) * Real.pi ≠ 0 := by
  obtain ⟨hα0, hαpi⟩ := hα
  rcases le_or_gt 0 k with hk | hk
  · have hnn : 0 ≤ (k : ℝ) * Real.pi :=
      mul_nonneg (by exact_mod_cast hk) Real.pi_pos.le
    linarith
  · have hk1 : k ≤ -1 := Int.le_sub_one_of_lt hk
    have hle : (k : ℝ) * Real.pi ≤ (-1 : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk1) Real.pi_pos.le
    linarith

private lemma exp_int_pi_I (k : ℤ) :
    Complex.exp ((k : ℂ) * Real.pi * Complex.I) = (-1 : ℂ) ^ k := by
  rw [mul_assoc, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma fourierCoeff_szegoCircleMap {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) (k : ℤ) :
    AddCircle.fourierCoeff (szegoCircleMap α) k =
      (-1 : ℂ) ^ k * (((Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ) := by
  let β : ℝ := α + (k : ℝ) * Real.pi
  have hβ : β ≠ 0 := szego_beta_ne_zero hα k
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  change AddCircle.fourierCoeff (AddCircle.liftIoc (1 : ℝ) (-1 / 2) (szegoPeriodFun α)) k = _
  rw [AddCircle.fourierCoeff_liftIoc_eq, AddCircle.fourierCoeffOn_eq_integral]
  have hlen : (-1 / 2 + (1 : ℝ)) - (-1 / 2) = 1 := by norm_num
  have hend : (-1 / 2 : ℝ) + (1 : ℝ) = 1 / 2 := by norm_num
  rw [hlen, div_one, one_smul, hend]
  let A_c : ℂ := (Complex.I / (2 * (β : ℂ))) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) / (β : ℂ))
  let B_c : ℂ := -((Real.sin α : ℂ) / (β : ℂ))
  let F : ℝ → ℂ := fun v ↦
    (A_c + B_c * (v : ℂ)) * Complex.exp (-2 * Complex.I * (β : ℂ) * (v : ℂ))
  let f : ℝ → ℂ := fun v ↦
    ((Real.cos α : ℂ) + 2 * Complex.I * (v : ℂ) * (Real.sin α : ℂ)) *
      Complex.exp (-2 * Complex.I * (β : ℂ) * (v : ℂ))
  have hint_eq : ∀ v : ℝ,
      AddCircle.fourier (-k) (v : UnitAddCircle) • szegoPeriodFun α v = f v := by
    intro v
    rw [AddCircle.fourier_coe_apply, smul_eq_mul]
    dsimp only [szegoPeriodFun, f, β]
    rw [Complex.ofReal_one, div_one, ← mul_assoc (Complex.exp _),
      mul_comm (Complex.exp _) (_ + _), mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hderiv : ∀ v ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt F (f v) v := by
    intro v _
    have hd1 : HasDerivAt (fun x : ℝ ↦ A_c + B_c * (x : ℂ)) B_c v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul B_c |>.const_add A_c
    have hd2 : HasDerivAt (fun x : ℝ ↦ -2 * Complex.I * (β : ℂ) * (x : ℂ))
        (-2 * Complex.I * (β : ℂ)) v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (-2 * Complex.I * (β : ℂ))
    refine (hd1.mul hd2.cexp).congr_deriv ?_
    dsimp only [f, A_c, B_c]
    field_simp [hβc]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hf_int : IntervalIntegrable f volume (-1 / 2) (1 / 2) :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  refine ((intervalIntegral.integral_congr fun v _ ↦ hint_eq v).trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf_int)).trans ?_
  have hexp_pos : Complex.exp (-2 * Complex.I * (β : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
      ((-1 : ℂ) ^ k) * ((Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ)) := by
    have he1 : -2 * Complex.I * (β : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        -((α : ℂ) * Complex.I) + ((-k : ℤ) : ℂ) * Real.pi * Complex.I := by
      dsimp only [β]; push_cast; ring
    rw [he1, Complex.exp_add, exp_int_pi_I (-k), neg_one_zpow_neg k, mul_comm]
    congr 1
    have he := Complex.exp_mul_I (-(α : ℂ))
    rw [neg_mul] at he
    rw [he, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hexp_neg : Complex.exp (-2 * Complex.I * (β : ℂ) * ((-1 / 2 : ℝ) : ℂ)) =
      ((-1 : ℂ) ^ k) * ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ)) := by
    have he1 : -2 * Complex.I * (β : ℂ) * ((-1 / 2 : ℝ) : ℂ) =
        (α : ℂ) * Complex.I + (k : ℂ) * Real.pi * Complex.I := by
      dsimp only [β]; push_cast; ring
    rw [he1, Complex.exp_add, exp_int_pi_I k, mul_comm]
    congr 1
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  dsimp only [F]
  rw [hexp_pos, hexp_neg]
  have hrhs_cast : (((Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ) =
      ((Real.sin α : ℂ) / (β : ℂ)) ^ 2 := by
    dsimp only [β]
    simp only [Complex.ofReal_pow, Complex.ofReal_div]
  rw [hrhs_cast]
  dsimp only [A_c, B_c]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  field_simp [hβc]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma summable_szego_weight {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    Summable fun k : ℤ ↦ (Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 := by
  obtain ⟨hα0, hαpi⟩ := hα
  rw [summable_int_iff_summable_nat_and_neg]
  have hp2 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  constructor
  · rw [← summable_nat_add_iff 1]
    refine hp2.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have hden_pos : ((n + 1 : ℕ) : ℝ) ≤ α + ((n + 1 : ℕ) : ℝ) * Real.pi := by
      have h2 : ((n + 1 : ℕ) : ℝ) * 1 ≤ ((n + 1 : ℕ) : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) (Nat.cast_nonneg _)
      linarith
    have hquot :
        |Real.sin α / (α + ((n + 1 : ℕ) : ℝ) * Real.pi)| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < α + ((n + 1 : ℕ) : ℝ) * Real.pi)]
      exact div_le_div₀ zero_le_one (Real.abs_sin_le_one α) (by positivity) hden_pos
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hquot 2
  · rw [← summable_nat_add_iff 2]
    refine hp2.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    have hden_le : ((n + 1 : ℕ) : ℝ) ≤ |α + ((-(n + 2 : ℕ) : ℤ) : ℝ) * Real.pi| := by
      have hneg : α + ((-(n + 2 : ℕ) : ℤ) : ℝ) * Real.pi < 0 := by
        have h1 : ((n + 2 : ℕ) : ℝ) * Real.pi ≥ 2 * Real.pi := by
          have h2le : (2 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast Nat.le_add_left 2 n
          exact mul_le_mul_of_nonneg_right h2le Real.pi_pos.le
        push_cast at h1 ⊢; linarith
      rw [abs_of_neg hneg]
      have h2 : ((n + 1 : ℕ) : ℝ) * 1 ≤ ((n + 1 : ℕ) : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) (Nat.cast_nonneg _)
      push_cast at h2 ⊢; linarith
    have hquot :
        |Real.sin α / (α + ((-(n + 2 : ℕ) : ℤ) : ℝ) * Real.pi)| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [abs_div]
      exact div_le_div₀ zero_le_one (Real.abs_sin_le_one α) (by positivity) hden_le
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hquot 2

private lemma summable_fourierCoeff_szegoCircleMap {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    Summable (AddCircle.fourierCoeff (szegoCircleMap α)) := by
  refine .of_norm ((summable_szego_weight hα).congr fun k ↦ ?_)
  rw [fourierCoeff_szegoCircleMap hα k, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    one_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

private lemma hasSum_szego_weight {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    HasSum (fun k : ℤ ↦ (Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2) 1 := by
  have hp := AddCircle.hasSum_fourier_series_apply_of_summable
    (summable_fourierCoeff_szegoCircleMap hα) ((1 / 2 : ℝ) : UnitAddCircle)
  have hval : szegoCircleMap α ((1 / 2 : ℝ) : UnitAddCircle) = 1 := by
    change AddCircle.liftIoc (1 : ℝ) (-1 / 2) (szegoPeriodFun α) ((1 / 2 : ℝ) : UnitAddCircle) = 1
    rw [AddCircle.liftIoc_coe_apply ⟨by norm_num, by norm_num⟩, szegoPeriodFun_pos_half]
  rw [hval] at hp
  have hp' : HasSum (fun k : ℤ ↦ (((Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ)) 1 := by
    refine hp.congr_fun fun k ↦ ?_
    rw [fourierCoeff_szegoCircleMap hα k, AddCircle.fourier_coe_apply, smul_eq_mul,
      Complex.ofReal_one, div_one]
    have he : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
        (-1 : ℂ) ^ k := by
      have harg : 2 * Real.pi * Complex.I * (k : ℂ) * ((1 / 2 : ℝ) : ℂ) =
          (k : ℂ) * Real.pi * Complex.I := by push_cast; ring
      rw [harg, exp_int_pi_I k]
    rw [he]
    calc (((Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ)
        = ((-1 : ℂ) * (-1 : ℂ)) ^ k *
            (((Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ) := by norm_num
      _ = (-1 : ℂ) ^ k * (((Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ) *
            (-1 : ℂ) ^ k := by rw [mul_zpow]; ring
  exact (Complex.reCLM.hasSum hp').congr_fun fun k ↦ Complex.ofReal_re _

private lemma hasSum_szego_kernel {σ α s : ℝ} (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 Real.pi)
    (hs : |s| ≤ σ) :
    HasSum (fun k : ℤ ↦
      ((-1 : ℂ) ^ k * (σ : ℂ) * (((Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((α + (k : ℝ) * Real.pi) / σ : ℝ) : ℂ) * (s : ℂ)))
      ((σ : ℂ) * (Real.cos α : ℂ) + Complex.I * (s : ℂ) * (Real.sin α : ℂ)) := by
  let v : ℝ := s / (2 * σ)
  have hv_mem : v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hs
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  have hval : szegoCircleMap α (v : UnitAddCircle) = szegoPeriodFun α v := by
    change AddCircle.liftIoc (1 : ℝ) (-1 / 2) (szegoPeriodFun α) (v : UnitAddCircle) = _
    rcases eq_or_lt_of_le hv_mem.1 with hv_eq | hv_gt
    · rw [← hv_eq]
      have hper : ((-1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
        simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
          (AddCircle.coe_add_period (1 : ℝ) (-1 / 2)).symm
      rw [hper, AddCircle.liftIoc_coe_apply ⟨by norm_num, by norm_num⟩,
        szegoPeriodFun_pos_half, szegoPeriodFun_neg_half]
    · exact AddCircle.liftIoc_coe_apply ⟨hv_gt, by linarith [hv_mem.2]⟩
  have hp := AddCircle.hasSum_fourier_series_apply_of_summable
    (summable_fourierCoeff_szegoCircleMap hα) (v : UnitAddCircle)
  rw [hval] at hp
  have hmul := hp.mul_left ((σ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * (v : ℂ)))
  have hrhs : ((σ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * (v : ℂ))) * szegoPeriodFun α v =
      (σ : ℂ) * (Real.cos α : ℂ) + Complex.I * (s : ℂ) * (Real.sin α : ℂ) := by
    dsimp only [szegoPeriodFun, v]
    have hexp1 : Complex.exp (2 * Complex.I * (α : ℂ) * ((s / (2 * σ) : ℝ) : ℂ)) *
        Complex.exp (-2 * Complex.I * (α : ℂ) * ((s / (2 * σ) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : 2 * Complex.I * (α : ℂ) * ((s / (2 * σ) : ℝ) : ℂ) +
          -2 * Complex.I * (α : ℂ) * ((s / (2 * σ) : ℝ) : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    calc (σ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * ((s / (2 * σ) : ℝ) : ℂ)) *
            (((Real.cos α : ℂ) + 2 * Complex.I * ((s / (2 * σ) : ℝ) : ℂ) * (Real.sin α : ℂ)) *
              Complex.exp (-2 * Complex.I * (α : ℂ) * ((s / (2 * σ) : ℝ) : ℂ)))
        = (σ : ℂ) * ((Real.cos α : ℂ) + 2 * Complex.I * ((s / (2 * σ) : ℝ) : ℂ) *
            (Real.sin α : ℂ)) *
          (Complex.exp (2 * Complex.I * (α : ℂ) * ((s / (2 * σ) : ℝ) : ℂ)) *
            Complex.exp (-2 * Complex.I * (α : ℂ) * ((s / (2 * σ) : ℝ) : ℂ))) := by ring
      _ = (σ : ℂ) * ((Real.cos α : ℂ) +
            2 * Complex.I * ((s / (2 * σ) : ℝ) : ℂ) * (Real.sin α : ℂ)) := by
          rw [hexp1, mul_one]
      _ = (σ : ℂ) * (Real.cos α : ℂ) + Complex.I * (s : ℂ) * (Real.sin α : ℂ) := by
          have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
          push_cast; field_simp [hσc]
  rw [hrhs] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [fourierCoeff_szegoCircleMap hα k, AddCircle.fourier_coe_apply, smul_eq_mul,
    Complex.ofReal_one, div_one]
  have hexp_eq : Complex.exp (2 * Complex.I * (α : ℂ) * (v : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (v : ℂ)) =
      Complex.exp (Complex.I * (((α + (k : ℝ) * Real.pi) / σ : ℝ) : ℂ) * (s : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp only [v]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    push_cast; field_simp [hσc]
  calc ((-1 : ℂ) ^ k * (σ : ℂ) * (((Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((α + (k : ℝ) * Real.pi) / σ : ℝ) : ℂ) * (s : ℂ))
      = ((-1 : ℂ) ^ k * (σ : ℂ) * (((Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ)) *
          (Complex.exp (2 * Complex.I * (α : ℂ) * (v : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (v : ℂ))) := by rw [← hexp_eq]
    _ = (σ : ℂ) * Complex.exp (2 * Complex.I * (α : ℂ) * (v : ℂ)) *
          ((-1 : ℂ) ^ k * (((Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (v : ℂ))) := by ring

private lemma sq_add_sq_le_of_pos_sin {X Y R : ℝ} (hY : 0 < Y)
    (h : ∀ α ∈ Set.Ioo 0 Real.pi, |X * Real.cos α + Y * Real.sin α| ≤ R) :
    X ^ 2 + Y ^ 2 ≤ R ^ 2 := by
  let r : ℝ := Real.sqrt (X ^ 2 + Y ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = X ^ 2 + Y ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |X| < r := by
    have hlt := sq_lt_sq.mp (show X ^ 2 < r ^ 2 by rw [hr_sq]; nlinarith)
    rwa [abs_of_pos hr_pos] at hlt
  have hlt1 : X / r < 1 := (div_lt_one hr_pos).mpr (abs_lt.mp habs).2
  have hgt1 : -1 < X / r := by rw [lt_div_iff₀ hr_pos]; linarith [(abs_lt.mp habs).1]
  let α : ℝ := Real.arccos (X / r)
  have hα_mem : α ∈ Set.Ioo 0 Real.pi := ⟨Real.arccos_pos.mpr hlt1, Real.arccos_lt_pi.mpr hgt1⟩
  have hcos : Real.cos α = X / r := Real.cos_arccos hgt1.le hlt1.le
  have hsin : Real.sin α = Y / r := by
    rw [Real.sin_arccos, show 1 - (X / r) ^ 2 = (Y / r) ^ 2 by
      field_simp [hr_pos.ne']; linarith [hr_sq], Real.sqrt_sq (div_nonneg hY.le hr_pos.le)]
  have hval := h α hα_mem
  have heq : X * Real.cos α + Y * Real.sin α = r := by
    rw [hcos, hsin]; field_simp [hr_pos.ne']; linarith [hr_sq]
  rw [heq, abs_of_pos hr_pos] at hval
  exact hr_sq.symm.trans_le (pow_le_pow_left₀ hr_pos.le hval 2)

private lemma sq_add_sq_le_of_forall_Ioo_cos_sin {X Y R : ℝ}
    (h : ∀ α ∈ Set.Ioo 0 Real.pi, |X * Real.cos α + Y * Real.sin α| ≤ R) :
    X ^ 2 + Y ^ 2 ≤ R ^ 2 := by
  rcases lt_trichotomy Y 0 with hY_neg | rfl | hY_pos
  · have h' := sq_add_sq_le_of_pos_sin (X := -X) (Y := -Y) (R := R) (neg_pos.mpr hY_neg)
      fun α hα ↦ by
        rw [show (-X) * Real.cos α + (-Y) * Real.sin α = -(X * Real.cos α + Y * Real.sin α) by
          ring, abs_neg]
        exact h α hα
    linarith [show (-X) ^ 2 + (-Y) ^ 2 = X ^ 2 + Y ^ 2 by ring]
  · have hlim : Tendsto (fun n : ℕ ↦ |X * Real.cos (1 / ((n : ℝ) + 1))|) atTop (𝓝 |X|) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ((Real.continuous_cos.tendsto 0).comp hinv |>.const_mul X).abs
    have hle_n : ∀ n : ℕ, |X * Real.cos (1 / ((n : ℝ) + 1))| ≤ R := fun n ↦ by
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have hlt_pi : (1 : ℝ) / ((n : ℝ) + 1) < Real.pi :=
        h1.trans_lt (by linarith [Real.pi_gt_three])
      have hval := h ((1 : ℝ) / ((n : ℝ) + 1)) ⟨by positivity, hlt_pi⟩
      rwa [zero_mul, add_zero] at hval
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg X) (le_of_tendsto hlim (.of_forall hle_n)) 2
  · exact sq_add_sq_le_of_pos_sin hY_pos h

/-- **Szegő's Phase Inequality for Bandlimited Integrals**:
let `A ∈ L¹(P, ν)`, `σ > 0`, and `s : P → ℝ` be measurable with `|s p| ≤ σ` everywhere. Define
`g(t) = ∫ p, A p * exp(i t s p) ∂ν`. If `‖g t‖ ≤ M` (`0 ≤ M`) for all `t ∈ ℝ`, then `g` is
differentiable everywhere with `g'(t) = ∫ p, i s(p) A(p) exp(i t s(p)) ∂ν` and its real part
`h(t) = (g t).re` satisfies `σ^2 * h(t)^2 + (g'(t)).re^2 ≤ σ^2 * M^2`. -/
theorem szego_phase_ineq_of_bandlimited_integral {P : Type*} [MeasurableSpace P] {ν : Measure P}
    {σ M : ℝ} (hσ : 0 < σ) (_hM_nn : 0 ≤ M)
    {s : P → ℝ} (hs_meas : Measurable s) (hs_bound : ∀ p : P, |s p| ≤ σ)
    {A : P → ℂ} (hA : Integrable A ν)
    (hM : ∀ τ : ℝ, ‖∫ p, A p * Complex.exp (Complex.I * (τ : ℂ) * (s p : ℂ)) ∂ν‖ ≤ M)
    (t : ℝ) :
    let g : ℝ → ℂ := fun τ ↦ ∫ p, A p * Complex.exp (Complex.I * (τ : ℂ) * (s p : ℂ)) ∂ν
    let g' : ℂ := ∫ p, Complex.I * (s p : ℂ) * A p *
      Complex.exp (Complex.I * (t : ℂ) * (s p : ℂ)) ∂ν
    HasDerivAt g g' t ∧ HasDerivAt (fun τ ↦ (g τ).re) g'.re t ∧
      σ ^ 2 * (g t).re ^ 2 + (g'.re) ^ 2 ≤ σ ^ 2 * M ^ 2 := by
  intro g g'
  let F : ℝ → P → ℂ := fun τ p ↦ A p * Complex.exp (Complex.I * (τ : ℂ) * (s p : ℂ))
  let F' : ℝ → P → ℂ := fun τ p ↦
    Complex.I * (s p : ℂ) * A p * Complex.exp (Complex.I * (τ : ℂ) * (s p : ℂ))
  have hF_meas : ∀ τ : ℝ, AEStronglyMeasurable (F τ) ν := fun τ ↦ by
    have hexp_meas : Measurable (fun p : P ↦ Complex.exp (Complex.I * (τ : ℂ) * (s p : ℂ))) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable.comp hs_meas
    exact hA.aestronglyMeasurable.mul hexp_meas.aestronglyMeasurable
  have hF'_meas : ∀ τ : ℝ, AEStronglyMeasurable (F' τ) ν := fun τ ↦ by
    have hlin_meas : Measurable (fun p : P ↦ Complex.I * (s p : ℂ)) :=
      (continuous_const.mul Complex.continuous_ofReal).measurable.comp hs_meas
    refine (hlin_meas.aestronglyMeasurable.mul (hF_meas τ)).congr (.of_forall fun p ↦ ?_)
    dsimp only [F, F']; simp only [Pi.mul_apply]; ring
  have hnorm_exp : ∀ (τ : ℝ) (p : P), ‖Complex.exp (Complex.I * (τ : ℂ) * (s p : ℂ))‖ = 1 := by
    intro τ p
    have heq : Complex.I * (τ : ℂ) * (s p : ℂ) = ((τ * s p : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hF_int : ∀ τ : ℝ, Integrable (F τ) ν := fun τ ↦
    hA.norm.mono' (hF_meas τ) (.of_forall fun p ↦ by
      dsimp only [F]; rw [norm_mul, hnorm_exp τ p, mul_one])
  obtain ⟨hF'_int, hg_deriv⟩ : Integrable (F' t) ν ∧ HasDerivAt g g' t := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
      (.of_forall hF_meas) (hF_int t) (hF'_meas t)
      (.of_forall fun p τ _ ↦ ?_) (hA.norm.const_mul σ)
      (.of_forall fun p τ _ ↦ ?_)
    · dsimp only [F']
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hnorm_exp τ p, mul_one]
      exact mul_le_mul_of_nonneg_right (hs_bound p) (norm_nonneg (A p))
    · have hd := (((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul Complex.I).mul_const
        (s p : ℂ)).cexp.const_mul (A p)
      exact hd.congr_deriv (by
        dsimp only [F']; simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring)
  have hh_deriv : HasDerivAt (fun τ ↦ (g τ).re) g'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg_deriv
  refine ⟨hg_deriv, hh_deriv, ?_⟩
  have hdir : ∀ α ∈ Set.Ioo 0 Real.pi,
      |(σ * (g t).re) * Real.cos α + g'.re * Real.sin α| ≤ σ * M := by
    intro α hα
    let w : ℤ → ℝ := fun k ↦ σ * (Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2
    let c : ℤ → ℂ := fun k ↦ (-1 : ℂ) ^ k * (w k : ℂ)
    let τ_k : ℤ → ℝ := fun k ↦ t + (α + (k : ℝ) * Real.pi) / σ
    have hw_nn : ∀ k : ℤ, 0 ≤ w k := fun k ↦ mul_nonneg hσ.le (sq_nonneg _)
    have hw_sum : HasSum w σ := by
      simpa [w, mul_one] using (hasSum_szego_weight hα).mul_left σ
    let K : ℤ → P → ℂ := fun k p ↦ c k * F (τ_k k) p
    let k_lim : P → ℂ := fun p ↦ (σ : ℂ) * (Real.cos α : ℂ) * F t p + (Real.sin α : ℂ) * F' t p
    have hK_int_sum : HasSum (fun k : ℤ ↦ ∫ p, K k p ∂ν) (∫ p, k_lim p ∂ν) := by
      refine hasSum_integral_of_dominated_convergence
        (fun k p ↦ w k * ‖A p‖)
        (fun k ↦ (hF_meas (τ_k k)).const_mul (c k))
        (fun k ↦ .of_forall fun p ↦ ?_)
        (.of_forall fun p ↦ hw_sum.summable.mul_right ‖A p‖)
        ?_
        (.of_forall fun p ↦ ?_)
      · dsimp only [K, c, F]
        rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (hw_nn k), norm_mul, hnorm_exp, mul_one]
      · have htsum_eq : (fun p : P ↦ ∑' k : ℤ, w k * ‖A p‖) = fun p ↦ σ * ‖A p‖ := by
          ext p; rw [tsum_mul_right, hw_sum.tsum_eq]
        rw [htsum_eq]
        exact hA.norm.const_mul σ
      · have hk_p := (hasSum_szego_kernel hσ hα (hs_bound p)).mul_left (F t p)
        have hrhs : F t p * ((σ : ℂ) * (Real.cos α : ℂ) +
            Complex.I * (s p : ℂ) * (Real.sin α : ℂ)) = k_lim p := by
          dsimp only [F, F', k_lim]; ring
        rw [hrhs] at hk_p
        refine hk_p.congr_fun fun k ↦ ?_
        dsimp only [K, c, w, F, τ_k]
        have hexp_add : Complex.exp (Complex.I * (t : ℂ) * (s p : ℂ)) *
            Complex.exp (Complex.I * (((α + (k : ℝ) * Real.pi) / σ : ℝ) : ℂ) * (s p : ℂ)) =
            Complex.exp (Complex.I *
              ((t + (α + (k : ℝ) * Real.pi) / σ : ℝ) : ℂ) * (s p : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc (-1 : ℂ) ^ k * (((σ * (Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ)) *
                (A p * Complex.exp (Complex.I *
                  ((t + (α + (k : ℝ) * Real.pi) / σ : ℝ) : ℂ) * (s p : ℂ)))
            = (-1 : ℂ) ^ k * (((σ * (Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ)) *
                (A p * (Complex.exp (Complex.I * (t : ℂ) * (s p : ℂ)) *
                  Complex.exp (Complex.I *
                    (((α + (k : ℝ) * Real.pi) / σ : ℝ) : ℂ) * (s p : ℂ)))) := by
              rw [← hexp_add]
          _ = A p * Complex.exp (Complex.I * (t : ℂ) * (s p : ℂ)) *
                ((-1 : ℂ) ^ k * (σ : ℂ) *
                  (((Real.sin α / (α + (k : ℝ) * Real.pi)) ^ 2 : ℝ) : ℂ) *
                  Complex.exp (Complex.I *
                    (((α + (k : ℝ) * Real.pi) / σ : ℝ) : ℂ) * (s p : ℂ))) := by
              push_cast; ring
    have hint_klim : (∫ p, k_lim p ∂ν) =
        (σ : ℂ) * (Real.cos α : ℂ) * g t + (Real.sin α : ℂ) * g' := by
      dsimp only [k_lim]
      rw [integral_add ((hF_int t).const_mul _) (hF'_int.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hint_klim] at hK_int_sum
    have hK_term : ∀ k : ℤ, (∫ p, K k p ∂ν) = c k * g (τ_k k) := fun k ↦
      integral_const_mul (c k) (F (τ_k k))
    simp_rw [hK_term] at hK_int_sum
    have hnorm_sum : Summable fun k : ℤ ↦ ‖c k * g (τ_k k)‖ := by
      refine (hw_sum.summable.mul_right M).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      dsimp only [c]
      rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (hw_nn k)]
      exact mul_le_mul_of_nonneg_left (hM (τ_k k)) (hw_nn k)
    have hre_eq : (((σ : ℂ) * (Real.cos α : ℂ) * g t + (Real.sin α : ℂ) * g').re) =
        (σ * (g t).re) * Real.cos α + g'.re * Real.sin α := by
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    calc |(σ * (g t).re) * Real.cos α + g'.re * Real.sin α|
        = |(((σ : ℂ) * (Real.cos α : ℂ) * g t + (Real.sin α : ℂ) * g').re)| := by rw [hre_eq]
      _ ≤ ‖(σ : ℂ) * (Real.cos α : ℂ) * g t + (Real.sin α : ℂ) * g'‖ := Complex.abs_re_le_norm _
      _ = ‖∑' k : ℤ, c k * g (τ_k k)‖ := by rw [hK_int_sum.tsum_eq]
      _ ≤ ∑' k : ℤ, ‖c k * g (τ_k k)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℤ, w k * M := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_sum (hw_sum.summable.mul_right M)
          dsimp only [c]
          rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (hw_nn k)]
          exact mul_le_mul_of_nonneg_left (hM (τ_k k)) (hw_nn k)
      _ = σ * M := by rw [tsum_mul_right, hw_sum.tsum_eq]
  have hsq := sq_add_sq_le_of_forall_Ioo_cos_sin hdir
  linarith [show (σ * (g t).re) ^ 2 = σ ^ 2 * (g t).re ^ 2 by ring,
    show (σ * M) ^ 2 = σ ^ 2 * M ^ 2 by ring]

private lemma norm_bandlimited_integral_le_l1 {d : ℕ} {P : Type*} [MeasurableSpace P]
    {ν : Measure P} {Ξ : P → EuclideanSpace ℝ (Fin d)} (_hΞ_meas : Measurable Ξ)
    {A : P → ℂ} (_hA : Integrable A ν) (z : EuclideanSpace ℝ (Fin d)) :
    ‖∫ p, A p * Complex.exp (Complex.I * (⟪z, Ξ p⟫_ℝ : ℂ)) ∂ν‖ ≤ ∫ p, ‖A p‖ ∂ν := by
  have hnorm_eq : ∀ p : P, ‖A p * Complex.exp (Complex.I * (⟪z, Ξ p⟫_ℝ : ℂ))‖ = ‖A p‖ := fun p ↦ by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (integral_congr_ae (.of_forall hnorm_eq)).le

/-- **Multidimensional Cosine Sampling Bound for Bandlimited Integrals**:
if `Λ ⊆ EuclideanSpace ℝ (Fin d)` has covering radius at most `ρ` with `σ * ρ < π / 2` (`σ > 0`),
`Ξ : P → EuclideanSpace ℝ (Fin d)` is measurable with `‖Ξ p‖ ≤ σ` everywhere, `A ∈ L¹(P, ν)`, and
`‖G x‖ ≤ C` (`0 ≤ C`) for all `x ∈ Λ` where `G(y) = ∫ p, A p * exp(i ⟪y, Ξ p⟫) ∂ν`, then
`‖G y‖ ≤ C / Real.cos (σ * ρ)` for all `y ∈ EuclideanSpace ℝ (Fin d)`. -/
theorem norm_bandlimited_integral_le_div_cos_of_hasCoveringRadiusLe {d : ℕ}
    {P : Type*} [MeasurableSpace P] {ν : Measure P}
    {σ ρ C : ℝ} (hσ : 0 < σ) (hσρ : σ * ρ < Real.pi / 2) (hC_nn : 0 ≤ C)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : Metric.HasCoveringRadiusLe ρ Λ)
    {Ξ : P → EuclideanSpace ℝ (Fin d)} (hΞ_meas : Measurable Ξ)
    (hΞ_bound : ∀ p : P, ‖Ξ p‖ ≤ σ)
    {A : P → ℂ} (hA : Integrable A ν)
    (hΛ_bound : ∀ x ∈ Λ,
      ‖∫ p, A p * Complex.exp (Complex.I * (⟪x, Ξ p⟫_ℝ : ℂ)) ∂ν‖ ≤ C)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖∫ p, A p * Complex.exp (Complex.I * (⟪y, Ξ p⟫_ℝ : ℂ)) ∂ν‖ ≤ C / Real.cos (σ * ρ) := by
  have hρ_nn : 0 ≤ ρ := hΛ.nonneg
  have hcos_pos : 0 < Real.cos (σ * ρ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg hσ.le hρ_nn], hσρ⟩
  let G : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun z ↦ ∫ p, A p * Complex.exp (Complex.I * (⟪z, Ξ p⟫_ℝ : ℂ)) ∂ν
  have hbdd : BddAbove (Set.range fun z ↦ ‖G z‖) :=
    ⟨∫ p, ‖A p‖ ∂ν, by rintro _ ⟨z, rfl⟩; exact norm_bandlimited_integral_le_l1 hΞ_meas hA z⟩
  let M_G : ℝ := ⨆ z : EuclideanSpace ℝ (Fin d), ‖G z‖
  have hMG_nn : 0 ≤ M_G := Real.iSup_nonneg fun z ↦ norm_nonneg (G z)
  have hle_MG : ∀ z : EuclideanSpace ℝ (Fin d), ‖G z‖ ≤ M_G := fun z ↦ le_ciSup hbdd z
  rcases eq_or_lt_of_le hMG_nn with hMG0 | hMG_pos
  · calc ‖G y‖ ≤ M_G := hle_MG y
      _ = 0 := hMG0.symm
      _ ≤ C / Real.cos (σ * ρ) := div_nonneg hC_nn hcos_pos.le
  · suffices hmain : M_G * Real.cos (σ * ρ) ≤ C from
      (hle_MG y).trans ((le_div_iff₀ hcos_pos).mpr hmain)
    let η_seq : ℕ → ℝ := fun n ↦ M_G / ((n : ℝ) + 2)
    let q_seq : ℕ → ℝ := fun n ↦ (M_G - η_seq n) / (M_G + η_seq n)
    have hη_lim : Tendsto η_seq atTop (𝓝 0) := by
      have h1 :=
        ((tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat).const_mul M_G
      rw [mul_zero] at h1
      exact h1.congr fun n ↦ by dsimp only [η_seq]; push_cast; ring
    have hq_lim : Tendsto q_seq atTop (𝓝 1) := by
      have hnum : Tendsto (fun n : ℕ ↦ M_G - η_seq n) atTop (𝓝 M_G) := by
        simpa using tendsto_const_nhds.sub hη_lim
      have hden : Tendsto (fun n : ℕ ↦ M_G + η_seq n) atTop (𝓝 M_G) := by
        simpa using tendsto_const_nhds.add hη_lim
      have hdiv := hnum.div hden hMG_pos.ne'
      rw [div_self hMG_pos.ne'] at hdiv
      exact hdiv.congr fun _ ↦ rfl
    have harccos_lim : Tendsto (fun n : ℕ ↦ Real.arccos (q_seq n)) atTop (𝓝 0) := by
      have hcomp := (Real.continuous_arccos.tendsto 1).comp hq_lim
      rw [Real.arccos_one] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    have hlhs_lim : Tendsto
        (fun n : ℕ ↦ (M_G + η_seq n) * Real.cos (Real.arccos (q_seq n) + σ * ρ))
        atTop (𝓝 (M_G * Real.cos (σ * ρ))) := by
      have hadd1 : Tendsto (fun n : ℕ ↦ M_G + η_seq n) atTop (𝓝 M_G) := by
        simpa using tendsto_const_nhds.add hη_lim
      have hcos_lim : Tendsto (fun n : ℕ ↦ Real.cos (Real.arccos (q_seq n) + σ * ρ))
          atTop (𝓝 (Real.cos (σ * ρ))) := by
        have harg : Tendsto (fun n : ℕ ↦ Real.arccos (q_seq n) + σ * ρ) atTop (𝓝 (σ * ρ)) := by
          simpa using harccos_lim.add tendsto_const_nhds
        exact (Real.continuous_cos.tendsto (σ * ρ)).comp harg
      exact hadd1.mul hcos_lim
    have hev_angle : ∀ᶠ n : ℕ in atTop, Real.arccos (q_seq n) + σ * ρ < Real.pi / 2 :=
      (harccos_lim.add tendsto_const_nhds).eventually
        (Iio_mem_nhds (by simpa using hσρ))
    refine le_of_tendsto hlhs_lim (hev_angle.mono fun n hn_lt ↦ ?_)
    have hη_pos : 0 < η_seq n := by dsimp only [η_seq]; positivity
    have hη_lt_MG : η_seq n < M_G := by
      dsimp only [η_seq]
      exact div_lt_self hMG_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let M₁ : ℝ := M_G + η_seq n
    have hM₁_pos : 0 < M₁ := add_pos hMG_pos hη_pos
    have hMG_lt_M₁ : M_G < M₁ := lt_add_of_pos_right M_G hη_pos
    have hqn_pos : 0 < q_seq n := div_pos (sub_pos.mpr hη_lt_MG) hM₁_pos
    have hqn_lt1 : q_seq n < 1 := (div_lt_one hM₁_pos).mpr (by linarith)
    obtain ⟨x₀, hx₀⟩ := (lt_ciSup_iff hbdd).mp (sub_lt_self M_G hη_pos)
    have hx₀_pos : 0 < ‖G x₀‖ := (sub_pos.mpr hη_lt_MG).trans hx₀
    obtain ⟨x₁, hx₁_mem, hdist⟩ := hΛ.2 x₀
    let L : ℝ := ‖x₁ - x₀‖
    have hL_le : L ≤ ρ := by
      rw [dist_comm, dist_eq_norm] at hdist
      exact hdist
    rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₀)) with hL0 | hL_pos
    · have hx_eq : x₁ = x₀ := sub_eq_zero.mp (norm_eq_zero.mp hL0.symm)
      have hcos_anti :
          Real.cos (Real.arccos (q_seq n) + σ * ρ) ≤ Real.cos (Real.arccos (q_seq n)) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
          ⟨by linarith [Real.arccos_nonneg (q_seq n), mul_nonneg hσ.le hρ_nn],
            hn_lt.le.trans (by linarith [Real.pi_pos])⟩
          (le_add_of_nonneg_right (mul_nonneg hσ.le hρ_nn))
      calc M₁ * Real.cos (Real.arccos (q_seq n) + σ * ρ)
          ≤ M₁ * Real.cos (Real.arccos (q_seq n)) :=
            mul_le_mul_of_nonneg_left hcos_anti hM₁_pos.le
        _ = M₁ * q_seq n := by rw [Real.cos_arccos (by linarith) hqn_lt1.le]
        _ = M_G - η_seq n := mul_div_cancel₀ _ hM₁_pos.ne'
        _ ≤ ‖G x₀‖ := hx₀.le
        _ = ‖G x₁‖ := by rw [hx_eq]
        _ ≤ C := hΛ_bound x₁ hx₁_mem
    · let ω : EuclideanSpace ℝ (Fin d) := L⁻¹ • (x₁ - x₀)
      have hω_norm : ‖ω‖ = 1 := by
        dsimp only [ω, L]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), inv_mul_cancel₀ hL_pos.ne']
      have hx₁_eq : x₀ + L • ω = x₁ := by
        dsimp only [ω]; rw [smul_inv_smul₀ hL_pos.ne', add_sub_cancel]
      let θ : ℂ := star (G x₀) / (‖G x₀‖ : ℂ)
      have hθ_norm : ‖θ‖ = 1 := by
        dsimp only [θ]
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le,
          div_self hx₀_pos.ne']
      have hθ_G0 : θ * G x₀ = (‖G x₀‖ : ℂ) := by
        dsimp only [θ]
        have hcz : star (G x₀) * G x₀ = ((‖G x₀‖ : ℂ) ^ 2) := by
          rw [RCLike.star_def, Complex.conj_mul', sq]
        rw [div_mul_eq_mul_div, hcz, sq, mul_div_cancel_right₀ _
          (Complex.ofReal_ne_zero.mpr hx₀_pos.ne')]
      let s_fn : P → ℝ := fun p ↦ ⟪ω, Ξ p⟫_ℝ
      have hs_meas : Measurable s_fn :=
        (continuous_const.inner continuous_id).measurable.comp hΞ_meas
      have hs_bound : ∀ p : P, |s_fn p| ≤ σ := fun p ↦ by
        calc |⟪ω, Ξ p⟫_ℝ| ≤ ‖ω‖ * ‖Ξ p‖ := abs_real_inner_le_norm ω (Ξ p)
          _ = ‖Ξ p‖ := by rw [hω_norm, one_mul]
          _ ≤ σ := hΞ_bound p
      let A_θ : P → ℂ := fun p ↦ θ * A p * Complex.exp (Complex.I * (⟪x₀, Ξ p⟫_ℝ : ℂ))
      have hAθ_int : Integrable A_θ ν := by
        have hexp_m : Measurable (fun p : P ↦ Complex.exp (Complex.I * (⟪x₀, Ξ p⟫_ℝ : ℂ))) :=
          (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_id)))).measurable.comp hΞ_meas
        refine hA.norm.mono'
          ((hA.aestronglyMeasurable.const_mul θ).mul hexp_m.aestronglyMeasurable)
          (.of_forall fun p ↦ ?_)
        dsimp only [A_θ]
        rw [norm_mul, norm_mul, hθ_norm, one_mul, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      let g : ℝ → ℂ := fun τ ↦ ∫ p, A_θ p * Complex.exp (Complex.I * (τ : ℂ) * (s_fn p : ℂ)) ∂ν
      have hg_eq : ∀ τ : ℝ, g τ = θ * G (x₀ + τ • ω) := fun τ ↦ by
        dsimp only [g, G, A_θ, s_fn]
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only
        rw [mul_assoc, mul_assoc, ← Complex.exp_add]
        congr 3
        rw [inner_add_left, real_inner_smul_left ω (Ξ p) τ, Complex.ofReal_add,
          Complex.ofReal_mul]
        ring
      have hg_norm : ∀ τ : ℝ, ‖g τ‖ ≤ M_G := fun τ ↦ by
        rw [hg_eq τ, norm_mul, hθ_norm, one_mul]
        exact hle_MG _
      let h : ℝ → ℝ := fun τ ↦ (g τ).re
      let φ : ℝ → ℝ := fun τ ↦ Real.arccos (h τ / M₁)
      have hh_abs : ∀ τ : ℝ, |h τ| < M₁ := fun τ ↦
        (Complex.abs_re_le_norm (g τ)).trans_lt ((hg_norm τ).trans_lt hMG_lt_M₁)
      have hφ_deriv : ∀ τ : ℝ, DifferentiableAt ℝ φ τ ∧ ‖deriv φ τ‖ ≤ σ := fun τ ↦ by
        obtain ⟨_, hh_d, hsz⟩ := szego_phase_ineq_of_bandlimited_integral hσ hMG_nn hs_meas
          hs_bound hAθ_int hg_norm τ
        have hquo_lt : |h τ / M₁| < 1 := by
          rw [abs_div, abs_of_pos hM₁_pos]
          exact (div_lt_one hM₁_pos).mpr (hh_abs τ)
        have hne1 : h τ / M₁ ≠ -1 := fun heq ↦ by
          rw [heq, abs_neg, abs_one] at hquo_lt; exact lt_irrefl 1 hquo_lt
        have hne2 : h τ / M₁ ≠ 1 := fun heq ↦ by
          rw [heq, abs_one] at hquo_lt; exact lt_irrefl 1 hquo_lt
        have hd_φ : HasDerivAt φ
            (-(1 / Real.sqrt (1 - (h τ / M₁) ^ 2)) * (deriv (fun s ↦ (g s).re) τ / M₁)) τ := by
          have hh_d' : HasDerivAt (fun s ↦ h s / M₁) (deriv (fun s ↦ (g s).re) τ / M₁) τ :=
            (hh_d.deriv ▸ hh_d).div_const M₁
          exact (Real.hasDerivAt_arccos hne1 hne2).comp (h₂ := Real.arccos) τ hh_d'
        refine ⟨hd_φ.differentiableAt, ?_⟩
        rw [hd_φ.deriv, Real.norm_eq_abs]
        have h1_pos : 0 < M₁ ^ 2 - h τ ^ 2 := by
          nlinarith [(abs_lt.mp (hh_abs τ)).1, (abs_lt.mp (hh_abs τ)).2]
        have hsqrt_eq : Real.sqrt (1 - (h τ / M₁) ^ 2) * M₁ = Real.sqrt (M₁ ^ 2 - h τ ^ 2) := by
          have hnn : 0 ≤ 1 - (h τ / M₁) ^ 2 := by
            nlinarith [(abs_lt.mp hquo_lt).1, (abs_lt.mp hquo_lt).2]
          calc Real.sqrt (1 - (h τ / M₁) ^ 2) * M₁
              = Real.sqrt (1 - (h τ / M₁) ^ 2) * Real.sqrt (M₁ ^ 2) := by
                rw [Real.sqrt_sq hM₁_pos.le]
            _ = Real.sqrt ((1 - (h τ / M₁) ^ 2) * M₁ ^ 2) := (Real.sqrt_mul hnn _).symm
            _ = Real.sqrt (M₁ ^ 2 - h τ ^ 2) := by congr 1; field_simp [hM₁_pos.ne']
        have hsimp : |-(1 / Real.sqrt (1 - (h τ / M₁) ^ 2)) *
            (deriv (fun s ↦ (g s).re) τ / M₁)| =
            |deriv (fun s ↦ (g s).re) τ| / Real.sqrt (M₁ ^ 2 - h τ ^ 2) := by
          rw [abs_mul, abs_neg, abs_div, abs_one, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_div, abs_of_pos hM₁_pos, one_div_mul_eq_div, div_div, mul_comm M₁, hsqrt_eq]
        rw [hsimp, div_le_iff₀ (Real.sqrt_pos.mpr h1_pos)]
        have hsz' : (deriv (fun s ↦ (g s).re) τ) ^ 2 ≤ (σ * Real.sqrt (M₁ ^ 2 - h τ ^ 2)) ^ 2 := by
          rw [hh_d.deriv, mul_pow, Real.sq_sqrt h1_pos.le]
          have hMG_M₁ : M_G ^ 2 ≤ M₁ ^ 2 := pow_le_pow_left₀ hMG_nn hMG_lt_M₁.le 2
          nlinarith
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa [sq_abs] using hsz')
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (𝕜 := ℝ) (s := Set.univ) (fun τ _ ↦ (hφ_deriv τ).1) (fun τ _ ↦ (hφ_deriv τ).2)
        convex_univ (mem_univ 0) (mem_univ L)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hL_pos] at hmvt
      have hφL_le : φ L ≤ φ 0 + σ * ρ := by
        have hL_σ : σ * L ≤ σ * ρ := mul_le_mul_of_nonneg_left hL_le hσ.le
        linarith [le_abs_self (φ L - φ 0), hmvt, hL_σ]
      have hh0 : h 0 = ‖G x₀‖ := by
        dsimp only [h]
        rw [hg_eq 0, zero_smul, add_zero, hθ_G0, Complex.ofReal_re]
      have hφ0_le : φ 0 ≤ Real.arccos (q_seq n) := by
        dsimp only [φ]
        rw [hh0]
        have hnn0 : 0 ≤ ‖G x₀‖ / M₁ := by positivity
        exact Real.strictAntiOn_arccos.antitoneOn
          ⟨by linarith, hqn_lt1.le⟩
          ⟨by linarith, (div_le_one hM₁_pos).mpr ((hle_MG x₀).trans hMG_lt_M₁.le)⟩
          (div_le_div_of_nonneg_right hx₀.le hM₁_pos.le)
      have hφL_lt : φ L ≤ Real.arccos (q_seq n) + σ * ρ := by linarith
      have hcos_le : Real.cos (Real.arccos (q_seq n) + σ * ρ) ≤ Real.cos (φ L) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨Real.arccos_nonneg _, hφL_lt.trans (hn_lt.le.trans (by linarith [Real.pi_pos]))⟩
          ⟨by linarith [Real.arccos_nonneg (q_seq n), mul_nonneg hσ.le hρ_nn],
            hn_lt.le.trans (by linarith [Real.pi_pos])⟩
          hφL_lt
      have hcos_φL : Real.cos (φ L) = h L / M₁ := by
        dsimp only [φ]
        have habsL := abs_lt.mp (hh_abs L)
        exact Real.cos_arccos ((le_div_iff₀ hM₁_pos).mpr (by linarith))
          ((div_le_one hM₁_pos).mpr habsL.2.le)
      have hhL_le : h L ≤ C := by
        dsimp only [h]
        calc (g L).re ≤ ‖g L‖ := Complex.re_le_norm (g L)
          _ = ‖G x₁‖ := by rw [hg_eq L, hx₁_eq, norm_mul, hθ_norm, one_mul]
          _ ≤ C := hΛ_bound x₁ hx₁_mem
      calc M₁ * Real.cos (Real.arccos (q_seq n) + σ * ρ)
          ≤ M₁ * Real.cos (φ L) := mul_le_mul_of_nonneg_left hcos_le hM₁_pos.le
        _ = M₁ * (h L / M₁) := by rw [hcos_φL]
        _ = h L := mul_div_cancel₀ _ hM₁_pos.ne'
        _ ≤ C := hhL_le

/-- Supremum formulation of the multidimensional cosine sampling bound
( (ii)). -/
theorem iSup_norm_bandlimited_integral_le_div_cos {d : ℕ}
    {P : Type*} [MeasurableSpace P] {ν : Measure P}
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ * ρ < Real.pi / 2)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : Metric.HasCoveringRadiusLe ρ Λ)
    {Ξ : P → EuclideanSpace ℝ (Fin d)} (hΞ_meas : Measurable Ξ)
    (hΞ_bound : ∀ p : P, ‖Ξ p‖ ≤ σ)
    {A : P → ℂ} (hA : Integrable A ν) :
    let G : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun z ↦ ∫ p, A p * Complex.exp (Complex.I * (⟪z, Ξ p⟫_ℝ : ℂ)) ∂ν
    (⨆ x : EuclideanSpace ℝ (Fin d), ‖G x‖) ≤
      (⨆ x : Λ, ‖G (x : EuclideanSpace ℝ (Fin d))‖) / Real.cos (σ * ρ) := by
  intro G
  have : Nonempty Λ := hΛ.nonempty.to_subtype
  have hbdd_Λ : BddAbove (Set.range fun x : Λ ↦ ‖G (x : EuclideanSpace ℝ (Fin d))‖) :=
    ⟨∫ p, ‖A p‖ ∂ν, by rintro _ ⟨x, rfl⟩; exact norm_bandlimited_integral_le_l1 hΞ_meas hA x⟩
  let C : ℝ := ⨆ x : Λ, ‖G (x : EuclideanSpace ℝ (Fin d))‖
  have hC_nn : 0 ≤ C := Real.iSup_nonneg fun x ↦ norm_nonneg _
  have hΛ_le : ∀ x ∈ Λ, ‖G x‖ ≤ C := fun x hx ↦ le_ciSup hbdd_Λ ⟨x, hx⟩
  refine ciSup_le fun y ↦ ?_
  exact norm_bandlimited_integral_le_div_cos_of_hasCoveringRadiusLe hσ hσρ hC_nn hΛ hΞ_meas
    hΞ_bound hA hΛ_le y

end SzegoCosineBound

end MeasureTheory

/-! ### 3. Beurling's multidimensional exponential frame theorem -/

namespace InnerProductSpace

section BeurlingMultidimFrame

/-- **Beurling's Multidimensional Exponential Frame Theorem on the Closed Unit Ball**
:
if `Λ ⊆ EuclideanSpace ℝ (Fin d)` is uniformly discrete and has covering radius `ρ < π / 2`, then
`{expBasisLp (closedBall 0 1) _ ((2π)⁻¹ • x)}_{x ∈ Λ}` is a Hilbert frame for
`L²(closedBall 0 1)`. -/
theorem exists_isHilbertFrame_expBasisLp_closedBall_one {d : ℕ} {ρ : ℝ}
    (hρ_lt : ρ < Real.pi / 2) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ_ud : Metric.IsUniformlyDiscrete Λ) (hΛ_cov : Metric.HasCoveringRadiusLe ρ Λ) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ IsHilbertFrame ℂ
      (fun x : Λ ↦ MeasureTheory.expBasisLp (Metric.closedBall 0 1)
        (MeasureTheory.volume_closedBall_ne_top d 0 1)
        ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d)))) A B := by
  have : Countable Λ := hΛ_ud.countable.to_subtype
  have hρ_nn : 0 ≤ ρ := hΛ_cov.nonneg
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hB₁_meas : MeasurableSet B₁ := measurableSet_closedBall
  have hB₁_top : volume B₁ ≠ ⊤ := MeasureTheory.volume_closedBall_ne_top d 0 1
  have : IsFiniteMeasure (volume.restrict B₁) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hB₁_top⟩
  obtain ⟨B₀, hB₀_pos, hv₀⟩ := exists_isBesselFamily_expBasisLp_closedBall zero_lt_one hΛ_ud
  let ρ₁ : ℝ := max ρ (Real.pi / 4)
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le (by positivity) (le_max_right ρ (Real.pi / 4))
  have hρ₁_lt : ρ₁ < Real.pi / 2 := max_lt hρ_lt (by linarith [Real.pi_pos])
  let η : ℝ := (Real.pi / (2 * ρ₁) - 1) / 2
  have hη_pos : 0 < η := by
    have hgt1 : 1 < Real.pi / (2 * ρ₁) := (one_lt_div (by positivity)).mpr (by linarith)
    dsimp only [η]; linarith
  let σ : ℝ := 1 + η
  have hσ_pos : 0 < σ := by dsimp only [σ]; linarith
  have hσρ_lt : σ * ρ < Real.pi / 2 := by
    have h1 : σ * ρ ≤ σ * ρ₁ := mul_le_mul_of_nonneg_left (le_max_left _ _) hσ_pos.le
    have h2 : σ * ρ₁ < Real.pi / 2 := by
      dsimp only [σ, η]
      have hcalc : (1 + (Real.pi / (2 * ρ₁) - 1) / 2) * ρ₁ = (Real.pi / 2 + ρ₁) / 2 := by
        field_simp [hρ₁_pos.ne']; ring
      rw [hcalc]; linarith
    exact h1.trans_lt h2
  have hcos_pos : 0 < Real.cos (σ * ρ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg hσ_pos.le hρ_nn], hσρ_lt⟩
  let U_η : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 η
  have hUη_meas : MeasurableSet U_η := measurableSet_closedBall
  have hUη_top : volume U_η ≠ ⊤ := MeasureTheory.volume_closedBall_ne_top d 0 η
  have : IsFiniteMeasure (volume.restrict U_η) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hUη_top⟩
  let V_η : ℝ := (volume U_η).toReal
  have hVη_pos : 0 < V_η := by
    have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) η) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hη_pos)
    exact ENNReal.toReal_pos
      (hball_pos.trans_le (measure_mono Metric.ball_subset_closedBall)).ne' hUη_top
  let ind_Uη : EuclideanSpace ℝ (Fin d) → ℂ := U_η.indicator fun _ ↦ 1
  have hind_int : Integrable ind_Uη volume :=
    (integrable_indicator_iff hUη_meas).mpr (integrable_const (1 : ℂ))
  have hind_mem2 : MemLp ind_Uη 2 volume := by
    rw [memLp_indicator_iff_restrict hUη_meas.nullMeasurableSet]
    exact memLp_const (1 : ℂ)
  let W : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun z ↦ (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * MeasureTheory.bochnerFourier ind_Uη z
  have hW_int_eq : ∀ z : EuclideanSpace ℝ (Fin d),
      W z = ∫ ζ in U_η, Complex.exp (-((⟪z, ζ⟫_ℝ : ℂ) * Complex.I)) := fun z ↦ by
    simpa [W, ind_Uη] using scale_bochnerFourier_indicator_eq hUη_meas (fun _ ↦ (1 : ℂ)) z
  have hW0 : W 0 = (V_η : ℂ) := by
    rw [hW_int_eq 0]
    simp [V_η, Measure.real]
  have hW_bound : ∀ z : EuclideanSpace ℝ (Fin d), ‖W z‖ ≤ V_η := fun z ↦ by
    rw [hW_int_eq z]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 : ∀ ζ : EuclideanSpace ℝ (Fin d),
        ‖Complex.exp (-((⟪z, ζ⟫_ℝ : ℂ) * Complex.I))‖ = 1 := fun ζ ↦ by
      have harg : -((⟪z, ζ⟫_ℝ : ℂ) * Complex.I) = ((-⟪z, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    exact (by simp [h1, V_η, Measure.real] :
      (∫ ζ in U_η, ‖Complex.exp (-((⟪z, ζ⟫_ℝ : ℂ) * Complex.I))‖) = V_η).le
  have hW_cont : Continuous W := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∫ ζ in U_η, Complex.exp (-((⟪z, ζ⟫_ℝ : ℂ) * Complex.I))) := by
      refine continuous_of_dominated
        (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
        (fun z ↦ .of_forall fun ζ ↦ ?_)
        (integrable_const (1 : ℝ))
        (.of_forall fun _ ↦ by fun_prop)
      have harg : -((⟪z, ζ⟫_ℝ : ℂ) * Complex.I) = ((-⟪z, ζ⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    exact hcont.congr fun z ↦ (hW_int_eq z).symm
  have hW_sq_int : Integrable (fun z ↦ ‖W z‖ ^ 2) volume := by
    have hbf_sq := (hind_int.memLp_bochnerFourier_two hind_mem2).integrable_norm_pow two_ne_zero
    exact (hbf_sq.const_mul ((2 * Real.pi) ^ d)).congr
      (.of_forall fun z ↦ (norm_two_pi_half_mul_sq _).symm)
  have hW_sq_val : (∫ z, ‖W z‖ ^ 2) = (2 * Real.pi) ^ d * V_η := by
    have hpt : (fun z ↦ ‖W z‖ ^ 2) =
        fun z ↦ (2 * Real.pi) ^ d * ‖MeasureTheory.bochnerFourier ind_Uη z‖ ^ 2 := by
      ext z; exact norm_two_pi_half_mul_sq _
    rw [hpt, integral_const_mul, hind_int.integral_norm_sq_bochnerFourier_eq hind_mem2]
    congr 1
    have hind_sq : (fun ζ ↦ ‖ind_Uη ζ‖ ^ 2) = U_η.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ζ; by_cases hζ : ζ ∈ U_η <;> simp [ind_Uη, hζ]
    rw [hind_sq, integral_indicator hUη_meas]
    simp [V_η, Measure.real]
  let A_const : ℝ := V_η * Real.cos (σ * ρ) ^ 2
  have hA_pos : 0 < A_const := by dsimp only [A_const]; positivity
  let B_const : ℝ := max A_const B₀
  refine ⟨A_const, B_const, hA_pos, le_max_left _ _,
    isHilbertFrame_iff.mpr ⟨hA_pos, le_max_left _ _, fun u ↦ ?_⟩⟩
  have hu_sum : Summable fun x : Λ ↦
      ‖⟪MeasureTheory.expBasisLp B₁ hB₁_top
        ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d))), u⟫_ℂ‖ ^ 2 :=
    hv₀.summable u
  have hu_upper : (∑' x : Λ,
      ‖⟪MeasureTheory.expBasisLp B₁ hB₁_top
        ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d))), u⟫_ℂ‖ ^ 2) ≤
      B_const * ‖u‖ ^ 2 :=
    (hv₀.tsum_le u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖u‖))
  refine ⟨hu_sum, ?_, hu_upper⟩
  let u_ext : EuclideanSpace ℝ (Fin d) → ℂ := B₁.indicator (u : EuclideanSpace ℝ (Fin d) → ℂ)
  have hu_ext_mem2 : MemLp u_ext 2 volume := by
    rw [memLp_indicator_iff_restrict hB₁_meas.nullMeasurableSet]
    exact Lp.memLp u
  have hu_on_int : IntegrableOn (u : EuclideanSpace ℝ (Fin d) → ℂ) B₁ volume :=
    (Lp.memLp u).integrable one_le_two
  have hu_ext_int : Integrable u_ext volume :=
    (integrable_indicator_iff hB₁_meas).mpr hu_on_int
  let F : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun z ↦ (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * MeasureTheory.bochnerFourier u_ext z
  have hF_eq_inner : ∀ z : EuclideanSpace ℝ (Fin d),
      F z = ⟪MeasureTheory.expBasisLp B₁ hB₁_top ((2 * Real.pi)⁻¹ • z), u⟫_ℂ := fun z ↦
    (scale_bochnerFourier_indicator_eq hB₁_meas (u : _) z).trans
      (inner_expBasisLp_inv_two_pi_smul B₁ hB₁_top z u).symm
  have hF_sq_int : Integrable (fun z ↦ ‖F z‖ ^ 2) volume := by
    have hbf_sq :=
      (hu_ext_int.memLp_bochnerFourier_two hu_ext_mem2).integrable_norm_pow two_ne_zero
    exact (hbf_sq.const_mul ((2 * Real.pi) ^ d)).congr
      (.of_forall fun z ↦ (norm_two_pi_half_mul_sq _).symm)
  have hF_sq_val : (∫ z, ‖F z‖ ^ 2) = (2 * Real.pi) ^ d * ‖u‖ ^ 2 := by
    have hpt : (fun z ↦ ‖F z‖ ^ 2) =
        fun z ↦ (2 * Real.pi) ^ d * ‖MeasureTheory.bochnerFourier u_ext z‖ ^ 2 := by
      ext z; exact norm_two_pi_half_mul_sq _
    rw [hpt, integral_const_mul, hu_ext_int.integral_norm_sq_bochnerFourier_eq hu_ext_mem2]
    congr 1
    have hind_sq : (fun ξ ↦ ‖u_ext ξ‖ ^ 2) = B₁.indicator (fun ξ ↦ ‖(u : _) ξ‖ ^ 2) := by
      ext ξ; by_cases hξ : ξ ∈ B₁ <;> simp [u_ext, hξ]
    rw [hind_sq, integral_indicator hB₁_meas, ← norm_sq_Lp_restrict_eq_setIntegral u]
  let P_type := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let ν_prod : Measure P_type := (volume.restrict B₁).prod (volume.restrict U_η)
  let Ξ_map : P_type → EuclideanSpace ℝ (Fin d) := fun p ↦ by
    classical exact if p.1 ∈ B₁ ∧ p.2 ∈ U_η then -(p.1 + p.2) else 0
  have hΞ_meas : Measurable Ξ_map := by
    classical
    exact Measurable.ite (hB₁_meas.prod hUη_meas) (by fun_prop) measurable_const
  have hΞ_bound : ∀ p : P_type, ‖Ξ_map p‖ ≤ σ := fun p ↦ by
    classical
    dsimp only [Ξ_map, σ]
    split_ifs with hp
    · rw [norm_neg]
      have h1 : ‖p.1‖ ≤ 1 := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hp.1
      have h2 : ‖p.2‖ ≤ η := by simpa [U_η, Metric.mem_closedBall, dist_zero_right] using hp.2
      exact (norm_add_le p.1 p.2).trans (add_le_add h1 h2)
    · rw [norm_zero]; exact hσ_pos.le
  have hpt_y : ∀ y : EuclideanSpace ℝ (Fin d),
      V_η ^ 2 * ‖F y‖ ^ 2 ≤ (Real.cos (σ * ρ))⁻¹ ^ 2 *
        ∑' x : Λ, ‖F (x : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
          ‖W ((x : EuclideanSpace ℝ (Fin d)) - y)‖ ^ 2 := by
    intro y
    let A_y : P_type → ℂ := fun p ↦
      (u : EuclideanSpace ℝ (Fin d) → ℂ) p.1 * Complex.exp ((⟪y, p.2⟫_ℝ : ℂ) * Complex.I)
    have hexp_y_int : IntegrableOn
        (fun ζ : EuclideanSpace ℝ (Fin d) ↦ Complex.exp ((⟪y, ζ⟫_ℝ : ℂ) * Complex.I))
        U_η volume :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (Continuous.aestronglyMeasurable (by fun_prop))
        (.of_forall fun ζ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    have hAy_int : Integrable A_y ν_prod := hu_on_int.mul_prod hexp_y_int
    have hGy_eq : ∀ z : EuclideanSpace ℝ (Fin d),
        (∫ p, A_y p * Complex.exp (Complex.I * (⟪z, Ξ_map p⟫_ℝ : ℂ)) ∂ν_prod) =
          F z * W (z - y) := by
      intro z
      let g₁ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
        Complex.exp (-((⟪z, ξ⟫_ℝ : ℂ) * Complex.I)) * (u : _) ξ
      let g₂ : EuclideanSpace ℝ (Fin d) → ℂ := fun ζ ↦
        Complex.exp (-((⟪z - y, ζ⟫_ℝ : ℂ) * Complex.I))
      have hsplit : (fun p : P_type ↦
          A_y p * Complex.exp (Complex.I * (⟪z, Ξ_map p⟫_ℝ : ℂ))) =ᵐ[ν_prod]
          fun p ↦ g₁ p.1 * g₂ p.2 := by
        have hmem_prod : ∀ᶠ p : P_type in ae ν_prod, p.1 ∈ B₁ ∧ p.2 ∈ U_η := by
          dsimp only [ν_prod]
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (hB₁_meas.prod hUη_meas)
        filter_upwards [hmem_prod] with p hp
        dsimp only [A_y, Ξ_map, g₁, g₂]
        simp only [hp, and_self, ↓reduceIte]
        rw [mul_assoc, ← Complex.exp_add, mul_comm (Complex.exp _) ((u : _) p.1),
          mul_assoc, ← Complex.exp_add]
        congr 2
        rw [inner_neg_right, inner_add_right, inner_sub_left]
        push_cast; ring
      rw [integral_congr_ae hsplit, MeasureTheory.integral_prod_mul g₁ g₂,
        ← inner_expBasisLp_inv_two_pi_smul B₁ hB₁_top z u, ← hF_eq_inner z, ← hW_int_eq (z - y)]
    have hsum_y : Summable fun x : Λ ↦
        ‖F (x : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
          ‖W ((x : EuclideanSpace ℝ (Fin d)) - y)‖ ^ 2 := by
      refine (hu_sum.mul_right (V_η ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun x ↦ ?_
      rw [hF_eq_inner]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hW_bound _) 2) (sq_nonneg _)
    let C_y : ℝ := Real.sqrt (∑' x : Λ,
      ‖F (x : EuclideanSpace ℝ (Fin d))‖ ^ 2 * ‖W ((x : EuclideanSpace ℝ (Fin d)) - y)‖ ^ 2)
    have hCy_nn : 0 ≤ C_y := Real.sqrt_nonneg _
    have hΛ_le : ∀ z ∈ Λ,
        ‖∫ p, A_y p * Complex.exp (Complex.I * (⟪z, Ξ_map p⟫_ℝ : ℂ)) ∂ν_prod‖ ≤ C_y := by
      intro z hz
      rw [hGy_eq z, norm_mul]
      have hsq_le : (‖F z‖ * ‖W (z - y)‖) ^ 2 ≤ C_y ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)]
        exact hsum_y.le_tsum ⟨z, hz⟩ fun _ _ ↦ by positivity
      exact (sq_le_sq₀ (by positivity) hCy_nn).mp hsq_le
    have hbound_y := MeasureTheory.norm_bandlimited_integral_le_div_cos_of_hasCoveringRadiusLe
      hσ_pos hσρ_lt hCy_nn hΛ_cov hΞ_meas hΞ_bound hAy_int hΛ_le y
    rw [hGy_eq y, sub_self, hW0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hVη_pos.le,
      mul_comm ‖F y‖ V_η] at hbound_y
    have hsq := pow_le_pow_left₀ (by positivity) hbound_y 2
    rwa [mul_pow, div_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity), div_eq_inv_mul,
      ← inv_pow] at hsq
  have hlint_lhs : (∫⁻ y, ENNReal.ofReal (V_η ^ 2 * ‖F y‖ ^ 2)) =
      ENNReal.ofReal (V_η ^ 2 * ((2 * Real.pi) ^ d * ‖u‖ ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_sq_int.const_mul _)
      (.of_forall fun _ ↦ by positivity), integral_const_mul, hF_sq_val]
  have hlint_le : (∫⁻ y, ENNReal.ofReal (V_η ^ 2 * ‖F y‖ ^ 2)) ≤
      ∫⁻ y, ∑' x : Λ, ENNReal.ofReal ((Real.cos (σ * ρ))⁻¹ ^ 2 *
        (‖F (x : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
          ‖W ((x : EuclideanSpace ℝ (Fin d)) - y)‖ ^ 2)) := by
    refine lintegral_mono fun y ↦ ?_
    have hsum_y : Summable fun x : Λ ↦
        (Real.cos (σ * ρ))⁻¹ ^ 2 *
          (‖F (x : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
            ‖W ((x : EuclideanSpace ℝ (Fin d)) - y)‖ ^ 2) := by
      refine ((hu_sum.mul_right (V_η ^ 2)).mul_left ((Real.cos (σ * ρ))⁻¹ ^ 2)).of_nonneg_of_le
        (fun _ ↦ by positivity) fun x ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hF_eq_inner]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hW_bound _) 2) (sq_nonneg _)
    calc ENNReal.ofReal (V_η ^ 2 * ‖F y‖ ^ 2)
        ≤ ENNReal.ofReal ((Real.cos (σ * ρ))⁻¹ ^ 2 *
            ∑' x : Λ, ‖F (x : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
              ‖W ((x : EuclideanSpace ℝ (Fin d)) - y)‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal (hpt_y y)
      _ = ENNReal.ofReal (∑' x : Λ, (Real.cos (σ * ρ))⁻¹ ^ 2 *
            (‖F (x : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
              ‖W ((x : EuclideanSpace ℝ (Fin d)) - y)‖ ^ 2)) := by rw [← tsum_mul_left]
      _ = _ := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_y
  have hlint_rhs : (∫⁻ y, ∑' x : Λ, ENNReal.ofReal ((Real.cos (σ * ρ))⁻¹ ^ 2 *
      (‖F (x : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
        ‖W ((x : EuclideanSpace ℝ (Fin d)) - y)‖ ^ 2))) =
      ENNReal.ofReal ((Real.cos (σ * ρ))⁻¹ ^ 2 * ((2 * Real.pi) ^ d * V_η) *
        ∑' x : Λ,
          ‖⟪MeasureTheory.expBasisLp B₁ hB₁_top
            ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d))), u⟫_ℂ‖ ^ 2) := by
    rw [MeasureTheory.lintegral_tsum fun x ↦ by
      refine Measurable.aemeasurable ?_
      exact ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_const.mul
          (((continuous_norm.pow 2).comp
            (hW_cont.comp (continuous_const.sub continuous_id))).measurable)))]
    have hterm : ∀ x : Λ,
        (∫⁻ y, ENNReal.ofReal ((Real.cos (σ * ρ))⁻¹ ^ 2 *
          (‖F (x : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
            ‖W ((x : EuclideanSpace ℝ (Fin d)) - y)‖ ^ 2))) =
        ENNReal.ofReal (((Real.cos (σ * ρ))⁻¹ ^ 2 * ((2 * Real.pi) ^ d * V_η)) *
          ‖⟪MeasureTheory.expBasisLp B₁ hB₁_top
            ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d))), u⟫_ℂ‖ ^ 2) := by
      intro x
      have hshift_int : Integrable
          (fun y ↦ ‖W ((x : EuclideanSpace ℝ (Fin d)) - y)‖ ^ 2) volume :=
        hW_sq_int.comp_sub_left (x : EuclideanSpace ℝ (Fin d))
      have hshift_val : (∫ y, ‖W ((x : EuclideanSpace ℝ (Fin d)) - y)‖ ^ 2) =
          (2 * Real.pi) ^ d * V_η :=
        (integral_sub_left_eq_self (fun z ↦ ‖W z‖ ^ 2) volume
          (x : EuclideanSpace ℝ (Fin d))).trans hW_sq_val
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((hshift_int.const_mul _).const_mul _) (.of_forall fun _ ↦ by positivity),
        integral_const_mul, integral_const_mul, hshift_val, hF_eq_inner]
      congr 1; ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hu_sum.mul_left _),
      tsum_mul_left]
  rw [hlint_lhs, hlint_rhs] at hlint_le
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le
  have hpos_2pi : 0 < (2 * Real.pi) ^ d * V_η := by positivity
  have hcos_ne : Real.cos (σ * ρ) ≠ 0 := hcos_pos.ne'
  have hmul : ((2 * Real.pi) ^ d * V_η) * (V_η * Real.cos (σ * ρ) ^ 2 * ‖u‖ ^ 2) ≤
      ((2 * Real.pi) ^ d * V_η) *
        ∑' x : Λ,
          ‖⟪MeasureTheory.expBasisLp B₁ hB₁_top
            ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d))), u⟫_ℂ‖ ^ 2 := by
    have hrew : (Real.cos (σ * ρ))⁻¹ ^ 2 * ((2 * Real.pi) ^ d * V_η) *
        (∑' x : Λ,
          ‖⟪MeasureTheory.expBasisLp B₁ hB₁_top
            ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d))), u⟫_ℂ‖ ^ 2) *
        Real.cos (σ * ρ) ^ 2 =
        ((2 * Real.pi) ^ d * V_η) *
          ∑' x : Λ,
            ‖⟪MeasureTheory.expBasisLp B₁ hB₁_top
              ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d))), u⟫_ℂ‖ ^ 2 := by
      field_simp [hcos_ne]
    have hmul_cos := mul_le_mul_of_nonneg_right hreal_le (sq_nonneg (Real.cos (σ * ρ)))
    rw [hrew] at hmul_cos
    linarith
  exact le_of_mul_le_mul_left hmul hpos_2pi

/-- **Beurling's Multidimensional Exponential Frame Theorem**
:
if `Λ ⊆ EuclideanSpace ℝ (Fin d)` is uniformly discrete and has covering radius `ρ < π / 2`, then
there exist uniform constants `0 < A ≤ B` depending only on `(d, ρ, Λ)` such that for every
measurable subset `E ⊆ Metric.closedBall 0 1`, `{expBasisLp E _ ((2π)⁻¹ • x)}_{x ∈ Λ}` is an
`(A, B)`-Hilbert frame for `L²(E)`. -/
theorem exists_isHilbertFrame_expBasisLp_of_hasCoveringRadiusLe {d : ℕ} {ρ : ℝ}
    (hρ_lt : ρ < Real.pi / 2) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ_ud : Metric.IsUniformlyDiscrete Λ) (hΛ_cov : Metric.HasCoveringRadiusLe ρ Λ) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧
      ∀ (E : Set (EuclideanSpace ℝ (Fin d))) (_hE_meas : MeasurableSet E)
        (hE_sub : E ⊆ Metric.closedBall 0 1),
        IsHilbertFrame ℂ
          (fun x : Λ ↦ MeasureTheory.expBasisLp E
            (ne_top_of_le_ne_top (MeasureTheory.volume_closedBall_ne_top d 0 1)
              (measure_mono hE_sub))
            ((2 * Real.pi)⁻¹ • (x : EuclideanSpace ℝ (Fin d)))) A B := by
  obtain ⟨A, B, hA, hAB, hframe⟩ :=
    exists_isHilbertFrame_expBasisLp_closedBall_one hρ_lt hΛ_ud hΛ_cov
  exact ⟨A, B, hA, hAB, fun E hE_meas hE_sub ↦ hframe.expBasisLp_mono hE_sub hE_meas⟩

end BeurlingMultidimFrame

end InnerProductSpace
