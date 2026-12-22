module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.PoissonRepresentation
public import PaperLib.Analysis.UpperHalfSpaceCarleson.QSpaceHardy
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint

/-!
# Poisson Approximate Identity, Boundary Behavior, and Derivative Commutation

This module develops the `L^p` (`1 ≤ p ≤ ∞`), uniform, and `C_0` approximate-identity theory for
the Euclidean Poisson kernel `poissonKernel` on finite-dimensional real inner product spaces, along
with differentiation under the integral sign for spatial Laplacians and second time derivatives,
boundary continuity/uniqueness in `C_0`, and the exact `L^2(ℝ^3)` norm of `poissonKernel t`.

## Main declarations

* `MeasureTheory.poissonExtension_eq_convolution`, `MeasureTheory.integrable_tail_of_memLp`.
* `MeasureTheory.tendsto_setIntegral_compl_ball_poissonKernel`,
  `MeasureTheory.eLpNorm_poissonKernel_convolution_le`,
  `MeasureTheory.tendsto_eLpNorm_poissonKernel_convolution_sub`,
  `MeasureTheory.tendsto_eLpNorm_toReal_poissonKernel_convolution_sub`,
  `MeasureTheory.norm_poissonKernel_convolution_le`,
  `MeasureTheory.norm_poissonKernel_convolution_sub_le`,
  `MeasureTheory.tendstoUniformly_poissonKernel_convolution`.
* `MeasureTheory.closedUpperHalfSpaceSet`, `MeasureTheory.poissonExtensionClosed`,
  `MeasureTheory.continuousOn_poissonExtensionClosed`,
  `MeasureTheory.tendsto_cocompact_poissonExtensionClosed`,
  `MeasureTheory.eq_poissonExtension_of_isHarmonicOnUpperHalfSpace_cocompact`.
* `MeasureTheory.laplacian_upperHalfSpace_eq_spatial_add_time`,
  `MeasureTheory.laplacian_poissonKernel_add_timeDeriv2`,
  `MeasureTheory.integrable_smul_fderiv_fderiv_poissonKernel_of_tail`,
  `MeasureTheory.hasFDerivAt_fderiv_poissonExtension_of_tail`,
  `MeasureTheory.contDiff_two_poissonKernel_convolution`,
  `MeasureTheory.hasDerivAt_timeDeriv_poissonExtension_of_tail`,
  `MeasureTheory.laplacian_poissonKernel_convolution_apply`,
  `MeasureTheory.laplacian_poissonExtension_add_timeDeriv2_of_tail`.
* `MeasureTheory.integral_sq_poissonKernel_fin_three`,
  `MeasureTheory.memLp_two_poissonKernel_fin_three`,
  `MeasureTheory.eLpNorm_two_poissonKernel_fin_three`.

## References

* Richard A. Zalik, *On the Hartree-Fock Eigenvalue Problem*, arXiv:2408.07708 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped Convolution ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section TailAndApproximateIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma withLp_ext_pai {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma one_add_norm_le_const_mul_norm_add {x₀ x y : E} {t R : ℝ}
    (hx : x ∈ closedBall x₀ R) (ht : 0 < t) :
    1 + ‖y‖ ≤ (1 + ‖x₀‖ + R) * (1 + t⁻¹) * (‖x - y‖ + t) := by
  have hx0 : ‖x - x₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hx
  have h1y : 1 + ‖y‖ ≤ (1 + ‖x₀‖ + R) * (1 + ‖x - y‖) := by
    have hy : ‖y‖ ≤ ‖x - y‖ + ‖x - x₀‖ + ‖x₀‖ := by
      have heq : y = -(x - y) + (x - x₀) + x₀ := by abel
      calc ‖y‖ = ‖-(x - y) + (x - x₀) + x₀‖ := by rw [← heq]
        _ ≤ ‖-(x - y) + (x - x₀)‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖-(x - y)‖ + ‖x - x₀‖ + ‖x₀‖ := by linarith [norm_add_le (-(x - y)) (x - x₀)]
        _ = ‖x - y‖ + ‖x - x₀‖ + ‖x₀‖ := by rw [norm_neg]
    nlinarith [norm_nonneg (x - y), norm_nonneg x₀, norm_nonneg (x - x₀),
      show 0 ≤ R by linarith [norm_nonneg (x - x₀)]]
  have h2y : 1 + ‖x - y‖ ≤ (1 + t⁻¹) * (‖x - y‖ + t) := by
    have ht1 : 1 = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
    nlinarith [norm_nonneg (x - y), inv_nonneg.mpr ht.le]
  calc 1 + ‖y‖ ≤ (1 + ‖x₀‖ + R) * (1 + ‖x - y‖) := h1y
    _ ≤ (1 + ‖x₀‖ + R) * ((1 + t⁻¹) * (‖x - y‖ + t)) :=
        mul_le_mul_of_nonneg_left h2y (by linarith [norm_nonneg x₀, norm_nonneg (x - x₀)])
    _ = (1 + ‖x₀‖ + R) * (1 + t⁻¹) * (‖x - y‖ + t) := by ring

/-- Express `poissonExtension f x t` as the Bochner convolution `(poissonKernel t ⋆ f) x`. -/
theorem poissonExtension_eq_convolution (f : E → ℝ) (x : E) (t : ℝ) :
    poissonExtension f x t = (poissonKernel t ⋆ f) x := by
  rw [poissonExtension_def, convolution_lsmul_swap]
  simp only [smul_eq_mul]

/-- Any `f ∈ L^p(E)` (`1 ≤ p ≤ ∞`) satisfies the Poisson tail integrability condition. -/
theorem integrable_tail_of_memLp {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E → F} (hf : MemLp f p volume) :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * ‖f y‖) volume := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set w : E → ℝ := fun y ↦ (1 + ‖y‖) ^ (-(n + 1))
  have hw_cont : Continuous w :=
    (continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (by change (1 : ℝ) + ‖y‖ ≠ 0; positivity)
  have hw_int : Integrable w volume := by
    simpa only [w, add_comm] using integrable_norm_add_rpow_neg (E := E) one_pos
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact (memLp_one_iff_integrable.2 hw_int).integrable_mul hf.norm
  · rcases eq_or_ne p 1 with rfl | hp1
    · refine (memLp_one_iff_integrable.1 hf.norm).bdd_mul (c := 1) hw_cont.aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y])
        (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
    · have hp_gt : 1 < p := lt_of_le_of_ne hp hp1.symm
      have hp_r : 1 < p.toReal := by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_strict_mono hp_top hp_gt
      set q : ℝ := Real.conjExponent p.toReal
      have hq_gt : 1 < q := (Real.holderConjugate_iff.mp
        (Real.HolderConjugate.conjExponent hp_r).symm).1
      have hconj_nn : ENNReal.HolderConjugate p (ENNReal.ofReal q) := by
        rw [ENNReal.holderConjugate_iff]
        have hpr0 : 0 < p.toReal := by linarith
        have hqr0 : 0 < q := by linarith
        have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
        rw [← hp_eq, ← ENNReal.ofReal_inv_of_pos hpr0, ← ENNReal.ofReal_inv_of_pos hqr0,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          (Real.holderConjugate_iff.mp (Real.HolderConjugate.conjExponent hp_r)).2,
          ENNReal.ofReal_one]
      have hw_rpow : Integrable (fun y : E ↦ ‖w y‖ ^ (ENNReal.ofReal q).toReal) volume := by
        rw [ENNReal.toReal_ofReal (by linarith)]
        have hw_meas : AEStronglyMeasurable (fun y : E ↦ ‖w y‖ ^ q) volume :=
          (hw_cont.norm.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable
        refine hw_int.mono' hw_meas (.of_forall fun y ↦ ?_)
        have hw_nn : 0 ≤ w y := Real.rpow_nonneg (by positivity) _
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg hw_nn,
          ← Real.rpow_mul (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y])
          (by nlinarith [show (0 : ℝ) < n + 1 by positivity])
      have hw_mem : MemLp w (ENNReal.ofReal q) volume :=
        (integrable_norm_rpow_iff hw_cont.aestronglyMeasurable
          (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top).1 hw_rpow
      exact hw_mem.integrable_mul hf.norm

/-- **Concentration of the Poisson kernel**: as `t → 0⁺`, the mass of `poissonKernel t` outside
any ball about the origin tends to zero. -/
theorem tendsto_setIntegral_compl_ball_poissonKernel {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ ∫ z in (ball (0 : E) r)ᶜ, poissonKernel t z) (𝓝[>] 0) (𝓝 0) := by
  have heq : ∀ t : ℝ, 0 < t →
      ∫ z in (ball (0 : E) r)ᶜ, poissonKernel t z =
        ∫ w in (ball (0 : E) (r / t))ᶜ, poissonKernel 1 w := fun t ht ↦ by
    rw [← integral_indicator measurableSet_ball.compl,
      ← integral_indicator measurableSet_ball.compl]
    have hfun : (ball (0 : E) r)ᶜ.indicator (poissonKernel t) =
        fun z ↦ t ^ (-(finrank ℝ E : ℝ)) •
          ((ball (0 : E) (r / t))ᶜ.indicator (poissonKernel 1) (t⁻¹ • z)) := by
      ext z
      by_cases hz : z ∈ (ball (0 : E) r)ᶜ
      · have hz' : t⁻¹ • z ∈ (ball (0 : E) (r / t))ᶜ := by
          rw [Set.mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hz ⊢
          rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ht.le)
        simp [hz, hz', poissonKernel_scaling ht, smul_eq_mul]
      · have hz' : t⁻¹ • z ∉ (ball (0 : E) (r / t))ᶜ := by
          rw [Set.mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hz
          rw [Set.mem_compl_iff, mem_ball, dist_zero_right, not_lt]
          push Not at hz ⊢
          rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, div_eq_inv_mul]
          exact mul_lt_mul_of_pos_left hz (inv_pos.mpr ht)
        simp [hz, hz']
    rw [hfun, integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast t (finrank ℝ E), ← Real.rpow_add ht,
      neg_add_cancel, Real.rpow_zero, one_mul]
  have hR_lim : Tendsto (fun R : ℝ ↦ ∫ w in (ball (0 : E) R)ᶜ, poissonKernel 1 w) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : E, (0 : ℝ) := (MeasureTheory.integral_zero E ℝ).symm
    rw [h0]
    simp_rw [← integral_indicator measurableSet_ball.compl]
    refine tendsto_integral_filter_of_dominated_convergence (poissonKernel 1) ?_ ?_
      (integrable_poissonKernel one_pos) ?_
    · exact .of_forall fun R ↦
        (continuous_poissonKernel one_pos).aestronglyMeasurable.indicator measurableSet_ball.compl
    · exact .of_forall fun R ↦ .of_forall fun w ↦ by
        by_cases hw : w ∈ (ball (0 : E) R)ᶜ
        · rw [indicator_of_mem hw, Real.norm_of_nonneg (poissonKernel_pos one_pos w).le]
        · rw [indicator_of_notMem hw, norm_zero]
          exact (poissonKernel_pos one_pos w).le
    · refine .of_forall fun w ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ‖w‖] with R hR
      have hw : w ∉ (ball (0 : E) R)ᶜ := by simpa [mem_ball, dist_zero_right] using hR
      rw [indicator_of_notMem hw]
  have hdiv : Tendsto (fun t : ℝ ↦ r / t) (𝓝[>] 0) atTop :=
    tendsto_const_nhds.pos_mul_atTop hr tendsto_inv_nhdsGT_zero
  exact (hR_lim.comp hdiv).congr'
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ (heq t ht).symm)

/-- **`L^p` contraction of the Poisson semigroup**: `‖P_t ⋆ f‖_p ≤ ‖f‖_p` for `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_poissonKernel_convolution_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (poissonKernel t ⋆ f) p volume ≤ eLpNorm f p volume := by
  have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ ≤ 1 := by
    rw [← eNorm_one (G := ℝ)]
    exact eNorm_le_iff_norm_le.mpr
      ((ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℝ) (R := ℝ) (E := F)).trans_eq
        (norm_one (α := ℝ)).symm)
  have hK1 : eLpNorm (poissonKernel t : E → ℝ) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (continuous_poissonKernel ht).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_poissonKernel ht)]
    have hint : ∫ x : E, ‖poissonKernel t x‖ = 1 := by
      simpa [Real.norm_of_nonneg (poissonKernel_pos ht _).le] using
        integral_poissonKernel (E := E) ht
    rw [hint, ENNReal.ofReal_one]
  calc eLpNorm (poissonKernel t ⋆ f) p volume
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F)‖ₑ *
          eLpNorm (poissonKernel t : E → ℝ) 1 volume * eLpNorm f p volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
          (continuous_poissonKernel ht).aestronglyMeasurable hf hp
    _ ≤ 1 * 1 * eLpNorm f p volume := by rw [hK1]; gcongr
    _ = eLpNorm f p volume := by simp

/-- **`L^p` approximate identity** for the Poisson kernel (`1 ≤ p < ∞`):
`eLpNorm (P_t ⋆ f - f) p → 0` as `t → 0⁺`. -/
theorem tendsto_eLpNorm_poissonKernel_convolution_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : E → F} (hf : MemLp f p volume) :
    Tendsto (fun t : ℝ ↦ eLpNorm (poissonKernel t ⋆ f - f) p volume) (𝓝[>] 0) (𝓝 0) := by
  have _ : Fact (1 ≤ p) := ⟨hp1⟩
  let FLp : Lp F p volume := hf.toLp f
  have hnorm_eq : ∀ {t : ℝ}, 0 < t →
      eLpNorm (poissonKernel t ⋆ f - f) p volume =
        ENNReal.ofReal ‖TauCeti.convolutionLp hp_top (poissonKernel t) volume FLp - FLp‖ :=
    fun {t} ht ↦ by
      have hconv := (TauCeti.convolutionLp_ae_eq_convolution hp_top
        (integrable_poissonKernel (E := E) ht) hf).symm
      have hsub : poissonKernel t ⋆ f - f =ᵐ[volume]
          ⇑(TauCeti.convolutionLp hp_top (poissonKernel t) volume FLp - FLp) :=
        (hconv.sub (hf.coeFn_toLp.symm)).trans (Lp.coeFn_sub _ _).symm
      rw [eLpNorm_congr_ae hsub, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · subst hε_top
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hnorm_eq ht]
    exact le_top
  · set δ : ℝ := ε.toReal
    have hδ : 0 < δ := ENNReal.toReal_pos hε.ne' hε_top
    have htr : Continuous fun y : E ↦ (volume : Measure E).translateLp p (-y) FLp :=
      (Measure.continuous_translateLp hp_top FLp).comp continuous_neg
    have htr0 : Tendsto (fun y : E ↦ ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖)
        (𝓝 0) (𝓝 0) := by
      have h0 := (htr.sub (continuous_const (y := FLp))).norm.continuousAt (x := (0 : E))
      simpa using h0.tendsto
    obtain ⟨r, hr, hr_ball⟩ := Metric.tendsto_nhds_nhds.1 htr0 (δ / 2) (half_pos hδ)
    have htail := (tendsto_setIntegral_compl_ball_poissonKernel (E := E) hr).const_mul
      (2 * ‖FLp‖ + 1)
    rw [mul_zero] at htail
    filter_upwards [htail.eventually (gt_mem_nhds (half_pos hδ)), self_mem_nhdsWithin]
      with t ht_tail (ht : 0 < t)
    rw [hnorm_eq ht, ← ENNReal.ofReal_toReal hε_top]
    refine ENNReal.ofReal_le_ofReal ?_
    have hF : FLp = ∫ y : E, poissonKernel t y • FLp := by
      rw [integral_smul_const, integral_poissonKernel ht, one_smul]
    have hdiff : TauCeti.convolutionLp hp_top (poissonKernel t) volume FLp - FLp =
        ∫ y : E, poissonKernel t y • ((volume : Measure E).translateLp p (-y) FLp - FLp) := by
      rw [TauCeti.convolutionLp_apply hp_top (integrable_poissonKernel ht) FLp]
      conv_lhs => rhs; rw [hF]
      rw [← integral_sub (TauCeti.integrable_smul_translateLp hp_top
        (integrable_poissonKernel ht) FLp) ((integrable_poissonKernel ht).smul_const FLp)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [smul_sub]
    have hint_bound : Integrable (fun y : E ↦
        poissonKernel t y * ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖) volume := by
      refine ((integrable_poissonKernel ht).mul_const (2 * ‖FLp‖)).mono'
        (((continuous_poissonKernel ht).mul
          (htr.sub (continuous_const (y := FLp))).norm).aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      have htri : ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖ ≤ 2 * ‖FLp‖ := by
        calc ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖
            ≤ ‖(volume : Measure E).translateLp p (-y) FLp‖ + ‖FLp‖ := norm_sub_le _ _
          _ = ‖FLp‖ + ‖FLp‖ := by rw [LinearIsometryEquiv.norm_map]
          _ = 2 * ‖FLp‖ := by ring
      rw [Real.norm_of_nonneg (mul_nonneg (poissonKernel_pos ht y).le (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left htri (poissonKernel_pos ht y).le
    have hsplit : ∫ y : E, poissonKernel t y * ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖ =
        (∫ y in ball (0 : E) r, poissonKernel t y *
          ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖) +
        (∫ y in (ball (0 : E) r)ᶜ, poissonKernel t y *
          ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖) :=
      (integral_add_compl measurableSet_ball hint_bound).symm
    have hnear : ∫ y in ball (0 : E) r,
        poissonKernel t y * ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖ ≤ δ / 2 := by
      calc ∫ y in ball (0 : E) r,
            poissonKernel t y * ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖
          ≤ ∫ y in ball (0 : E) r, poissonKernel t y * (δ / 2) := by
            refine setIntegral_mono_on hint_bound.integrableOn
              ((integrable_poissonKernel ht).mul_const (δ / 2)).integrableOn measurableSet_ball
              fun y hy ↦ ?_
            have h1 := hr_ball (by simpa [mem_ball, dist_zero_right] using hy)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
            exact mul_le_mul_of_nonneg_left h1.le (poissonKernel_pos ht y).le
        _ ≤ ∫ y : E, poissonKernel t y * (δ / 2) :=
            setIntegral_le_integral ((integrable_poissonKernel ht).mul_const (δ / 2))
              (.of_forall fun y ↦ mul_nonneg (poissonKernel_pos ht y).le (half_pos hδ).le)
        _ = δ / 2 := by rw [integral_mul_const, integral_poissonKernel ht, one_mul]
    have hfar : ∫ y in (ball (0 : E) r)ᶜ,
        poissonKernel t y * ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖ ≤
        (2 * ‖FLp‖ + 1) * ∫ z in (ball (0 : E) r)ᶜ, poissonKernel t z := by
      calc ∫ y in (ball (0 : E) r)ᶜ,
            poissonKernel t y * ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖
          ≤ ∫ y in (ball (0 : E) r)ᶜ, poissonKernel t y * (2 * ‖FLp‖ + 1) := by
            refine setIntegral_mono_on hint_bound.integrableOn
              ((integrable_poissonKernel ht).mul_const _).integrableOn measurableSet_ball.compl
              fun y _ ↦ ?_
            have htri : ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖ ≤ 2 * ‖FLp‖ + 1 := by
              calc ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖
                  ≤ ‖(volume : Measure E).translateLp p (-y) FLp‖ + ‖FLp‖ := norm_sub_le _ _
                _ = 2 * ‖FLp‖ := by rw [LinearIsometryEquiv.norm_map]; ring
                _ ≤ 2 * ‖FLp‖ + 1 := by linarith
            exact mul_le_mul_of_nonneg_left htri (poissonKernel_pos ht y).le
        _ = (2 * ‖FLp‖ + 1) * ∫ z in (ball (0 : E) r)ᶜ, poissonKernel t z := by
            rw [integral_mul_const, mul_comm]
    calc ‖TauCeti.convolutionLp hp_top (poissonKernel t) volume FLp - FLp‖
        ≤ ∫ y : E, ‖poissonKernel t y • ((volume : Measure E).translateLp p (-y) FLp - FLp)‖ := by
          rw [hdiff]; exact norm_integral_le_integral_norm _
      _ = ∫ y : E, poissonKernel t y * ‖(volume : Measure E).translateLp p (-y) FLp - FLp‖ := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (poissonKernel_pos ht y).le]
      _ ≤ δ / 2 + (2 * ‖FLp‖ + 1) * ∫ z in (ball (0 : E) r)ᶜ, poissonKernel t z := by
          rw [hsplit]; linarith
      _ ≤ δ := by linarith

/-- Real-valued `L^p` approximate identity: `(eLpNorm (P_t ⋆ f - f) p).toReal → 0` as `t → 0⁺`. -/
theorem tendsto_eLpNorm_toReal_poissonKernel_convolution_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : E → F} (hf : MemLp f p volume) :
    Tendsto (fun t : ℝ ↦ (eLpNorm (poissonKernel t ⋆ f - f) p volume).toReal) (𝓝[>] 0) (𝓝 0) :=
  by
    simpa [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_eLpNorm_poissonKernel_convolution_sub hp1 hp_top hf)

/-- Pointwise `L^∞` bound for Poisson convolution: `‖(P_t ⋆ g) x‖ ≤ M` when `‖g‖ ≤ M` a.e. -/
theorem norm_poissonKernel_convolution_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (ht : 0 < t) {g : E → F} {M : ℝ} (hM : ∀ᵐ y : E, ‖g y‖ ≤ M) (x : E) :
    ‖(poissonKernel t ⋆ g) x‖ ≤ M := by
  have hg : ∀ᵐ z : E, ‖g (x - z)‖ ≤ M :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae hM
  calc ‖(poissonKernel t ⋆ g) x‖ ≤ ∫ z : E, poissonKernel t z * M := by
        rw [convolution_def]
        refine norm_integral_le_of_norm_le ((integrable_poissonKernel ht).mul_const M) ?_
        filter_upwards [hg] with z hz
        rw [ContinuousLinearMap.lsmul_apply, norm_smul,
          Real.norm_of_nonneg (poissonKernel_pos ht z).le]
        exact mul_le_mul_of_nonneg_left hz (poissonKernel_pos ht z).le
    _ = M := by rw [integral_mul_const, integral_poissonKernel ht, one_mul]

/-- Approximate-identity estimate for the Poisson kernel (`L^∞` data). -/
theorem norm_poissonKernel_convolution_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {t : ℝ} (ht : 0 < t) {g : E → F} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hM : ∀ᵐ y : E, ‖g y‖ ≤ M) (x : E) (a : F) {r ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε : ∀ z ∈ ball (0 : E) r, ‖g (x - z) - a‖ ≤ ε) :
    ‖(poissonKernel t ⋆ g) x - a‖ ≤
      ε + (M + ‖a‖) * ∫ z in (ball (0 : E) r)ᶜ, poissonKernel t z := by
  have hP := integrable_poissonKernel (E := E) ht
  have hP₀ : ∀ z : E, 0 ≤ poissonKernel t z := fun z ↦ (poissonKernel_pos ht z).le
  have hqmp := quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x
  have hg' : ∀ᵐ z : E, ‖g (x - z)‖ ≤ M := hqmp.ae hM
  have hint : Integrable fun z : E ↦ poissonKernel t z • g (x - z) :=
    hP.smul_of_top_left (memLp_top_of_bound (hg.comp_quasiMeasurePreserving hqmp) M hg')
  have hPr : Integrable ((ball (0 : E) r)ᶜ.indicator (poissonKernel t)) :=
    hP.indicator measurableSet_ball.compl
  have hdiff : (poissonKernel t ⋆ g) x - a = ∫ z : E, poissonKernel t z • (g (x - z) - a) := by
    simp_rw [smul_sub]
    rw [integral_sub hint (hP.smul_const a), integral_smul_const, integral_poissonKernel ht,
      one_smul, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
  rw [hdiff]
  refine (norm_integral_le_of_norm_le ((hP.const_mul ε).add (hPr.const_mul (M + ‖a‖)))
    ?_).trans_eq ?_
  · filter_upwards [hg'] with z hz
    rw [norm_smul, Real.norm_of_nonneg (hP₀ z), Pi.add_apply]
    by_cases hzr : z ∈ ball (0 : E) r
    · rw [indicator_of_notMem (Set.notMem_compl_iff.2 hzr), mul_zero, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (hε z hzr) (hP₀ z)
    · rw [indicator_of_mem (Set.mem_compl hzr)]
      calc poissonKernel t z * ‖g (x - z) - a‖ ≤ poissonKernel t z * (M + ‖a‖) :=
            mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (hP₀ z)
        _ ≤ ε * poissonKernel t z + (M + ‖a‖) * poissonKernel t z := by
            nlinarith [mul_nonneg hε₀ (hP₀ z)]
  · rw [Pi.add_def, integral_add (hP.const_mul ε) (hPr.const_mul (M + ‖a‖)), integral_const_mul,
      integral_const_mul, integral_poissonKernel ht, mul_one,
      integral_indicator measurableSet_ball.compl]

/-- **Uniform convergence of Poisson convolution** for bounded uniformly continuous functions. -/
theorem tendstoUniformly_poissonKernel_convolution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} (hf_top : MemLp f ∞ volume)
    (hf_u : UniformContinuous f) :
    TendstoUniformly (fun t : ℝ ↦ poissonKernel t ⋆ f) f (𝓝[>] 0) := by
  set M : ℝ := (eLpNorm f ∞ volume).toReal
  have hM : ∀ᵐ y : E, ‖f y‖ ≤ M := by
    have h1 : ∀ᵐ y : E, ‖f y‖ₑ ≤ eLpNormEssSup f volume := ae_le_eLpNormEssSup
    filter_upwards [h1] with y hy
    rw [← eLpNorm_exponent_top hf_u.continuous.aestronglyMeasurable] at hy
    have hle := ENNReal.toReal_mono hf_top.eLpNorm_ne_top hy
    simpa [M] using hle
  have hM_all : ∀ y : E, ‖f y‖ ≤ M := fun y ↦ by
    by_contra hy
    push Not at hy
    have hopen : IsOpen {z : E | M < ‖f z‖} :=
      isOpen_lt continuous_const (continuous_norm.comp hf_u.continuous)
    have hne : Set.Nonempty {z : E | M < ‖f z‖} := ⟨y, hy⟩
    have hpos : 0 < volume {z : E | M < ‖f z‖} := hopen.measure_pos volume hne
    have hnull : volume {z : E | M < ‖f z‖} = 0 := by
      rw [ae_iff] at hM
      exact measure_mono_null (fun z hz ↦ by simpa using hz) hM
    exact hpos.ne' hnull
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1 hf_u (ε / 2) (half_pos hε)
  have htail := (tendsto_setIntegral_compl_ball_poissonKernel (E := E) hδ).const_mul (2 * M + 1)
  rw [mul_zero] at htail
  filter_upwards [htail.eventually (gt_mem_nhds (half_pos hε)), self_mem_nhdsWithin]
    with t htx (ht : 0 < t) x
  have htail₀ : 0 ≤ ∫ z in (ball (0 : E) δ)ᶜ, poissonKernel t z :=
    setIntegral_nonneg measurableSet_ball.compl fun z _ ↦ (poissonKernel_pos ht z).le
  rw [dist_comm, dist_eq_norm]
  refine (norm_poissonKernel_convolution_sub_le (r := δ) ht hf_u.continuous.aestronglyMeasurable
    hM x (f x) (half_pos hε).le fun z hz ↦ ?_).trans_lt ?_
  · rw [← dist_eq_norm]
    refine (hfδ ?_).le
    rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg, ← mem_ball_zero_iff]
  · have hx_le : ‖f x‖ ≤ M := hM_all x
    nlinarith

end TailAndApproximateIdentity

section ClosedHalfSpaceAndUniqueness

section ClosedSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed upper half-space `E × [0, ∞)` inside `WithLp 2 (E × ℝ)`. -/
@[expose] def closedUpperHalfSpaceSet (E : Type*) : Set (WithLp 2 (E × ℝ)) := {z | 0 ≤ z.snd}

theorem isClosed_closedUpperHalfSpaceSet : IsClosed (closedUpperHalfSpaceSet E) :=
  isClosed_le continuous_const (WithLp.sndL 2 ℝ E ℝ).continuous

end ClosedSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Poisson extension extended to `E × [0, ∞)` by `f x` at `t = 0`. -/
@[expose] def poissonExtensionClosed (f : E → ℝ) (z : WithLp 2 (E × ℝ)) : ℝ :=
  if 0 < z.snd then poissonExtension f z.fst z.snd else f z.fst

theorem poissonExtensionClosed_def (f : E → ℝ) :
    poissonExtensionClosed f =
      fun z : WithLp 2 (E × ℝ) ↦
        if 0 < z.snd then poissonExtension f z.fst z.snd else f z.fst := (rfl)

theorem poissonExtensionClosed_apply (f : E → ℝ) (z : WithLp 2 (E × ℝ)) :
    poissonExtensionClosed f z =
      if 0 < z.snd then poissonExtension f z.fst z.snd else f z.fst := (rfl)

theorem poissonExtensionClosed_of_pos {f : E → ℝ} {z : WithLp 2 (E × ℝ)} (hz : 0 < z.snd) :
    poissonExtensionClosed f z = poissonExtension f z.fst z.snd := by
  simp [poissonExtensionClosed_apply, hz]

theorem poissonExtensionClosed_of_nonpos {f : E → ℝ} {z : WithLp 2 (E × ℝ)} (hz : ¬ 0 < z.snd) :
    poissonExtensionClosed f z = f z.fst := by
  simp [poissonExtensionClosed_apply, hz]

@[simp]
theorem poissonExtensionClosed_pos {f : E → ℝ} {x : E} {t : ℝ} (ht : 0 < t) :
    poissonExtensionClosed f (WithLp.toLp 2 (x, t)) = poissonExtension f x t := by
  simp [poissonExtensionClosed, ht]

@[simp]
theorem poissonExtensionClosed_zero {f : E → ℝ} (x : E) :
    poissonExtensionClosed f (WithLp.toLp 2 (x, (0 : ℝ))) = f x := by
  simp [poissonExtensionClosed]

/-- For bounded continuous `f : E → ℝ`, `poissonExtensionClosed f` is continuous on the closed
upper half-space `E × [0, ∞)`. -/
theorem continuousOn_poissonExtensionClosed {f : E → ℝ} (hf_cont : Continuous f)
    (hf_top : MemLp f ∞ volume) :
    ContinuousOn (poissonExtensionClosed f) (closedUpperHalfSpaceSet E) := by
  have hf_tail := integrable_tail_of_memLp le_top hf_top
  intro z₀ hz₀
  rcases lt_or_eq_of_le (show 0 ≤ z₀.snd from hz₀) with ht₀ | ht₀
  · have hopen : upperHalfSpaceSet E ∈ 𝓝 z₀ := (isOpen_upperHalfSpaceSet E).mem_nhds ht₀
    have hev : poissonExtensionClosed f =ᶠ[𝓝 z₀] toUpperHalfSpace (poissonExtension f) :=
      eventually_of_mem hopen fun z hz ↦ by
        simp [poissonExtensionClosed, show 0 < z.snd from hz, toUpperHalfSpace_apply]
    exact ((continuousOn_poissonExtension_of_tail hf_cont.aestronglyMeasurable hf_tail).continuousAt
      hopen).congr hev.symm |>.continuousWithinAt
  · have hz₀_eq : z₀ = WithLp.toLp 2 (z₀.fst, (0 : ℝ)) := by
      apply (WithLp.equiv 2 (E × ℝ)).injective; ext <;> simp [← ht₀]
    have hbdry := tendsto_poissonExtension_of_continuousAt_of_tail hf_cont.aestronglyMeasurable
      hf_tail (hf_cont.continuousAt (x := z₀.fst))
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hbdry ε hε
    have hc_fst : ContinuousAt (fun z : WithLp 2 (E × ℝ) ↦ f z.fst) z₀ :=
      hf_cont.continuousAt.comp ((WithLp.fstL 2 ℝ E ℝ).continuous.continuousAt (x := z₀))
    obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.mp hc_fst ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz_mem hz_dist ↦ ?_⟩
    have hz_val : poissonExtensionClosed f z₀ = f z₀.fst := by
      conv_lhs => rw [hz₀_eq]
      rw [poissonExtensionClosed_zero]
    rw [hz_val]
    by_cases hzt : 0 < z.snd
    · simp only [poissonExtensionClosed, hzt, ↓reduceIte]
      have hz1 : dist z (WithLp.toLp 2 (z₀.fst, (0 : ℝ))) < δ₁ := by
        rw [← hz₀_eq]; exact hz_dist.trans_le (min_le_left _ _)
      simpa [toUpperHalfSpace_apply] using hδ₁_bd hzt hz1
    · have hz_eq0 : z.snd = 0 := le_antisymm (not_lt.mp hzt) hz_mem
      simp only [poissonExtensionClosed, hzt, ↓reduceIte]
      exact hδ₂_bd (hz_dist.trans_le (min_le_right _ _))

/-- Vanishing at infinity of `poissonExtensionClosed f` for `f ∈ C_0(E)` when `dim E ≥ 1`. -/
theorem tendsto_cocompact_poissonExtensionClosed [Nontrivial E] {f : E → ℝ}
    (hf_cont : Continuous f) (hf_c0 : Tendsto f (cocompact E) (𝓝 0)) :
    Tendsto (poissonExtensionClosed f)
      (cocompact (WithLp 2 (E × ℝ)) ⊓ 𝓟 (closedUpperHalfSpaceSet E)) (𝓝 0) := by
  have hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E, |f y| ≤ M := by
    rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds] at hf_c0
    obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.1
      (hf_c0 1 one_pos)
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) (max R 0)).bddAbove_image
      hf_cont.abs.continuousOn
    refine ⟨max M₀ 1, le_trans zero_le_one (le_max_right _ _), fun y ↦ ?_⟩
    by_cases hy : y ∈ closedBall (0 : E) (max R 0)
    · exact (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
    · have hy' : y ∈ (closedBall (0 : E) R)ᶜ := fun h ↦ hy <| by
        rw [mem_closedBall, dist_zero_right] at h ⊢; exact h.trans (le_max_left _ _)
      have h1 := hR hy'
      rw [Real.dist_eq, sub_zero] at h1
      exact h1.le.trans (le_max_right _ _)
  rcases hf_bdd with ⟨M, hM, hM_bd⟩
  rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_inf_principal]
  rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds] at hf_c0
  obtain ⟨R₀, -, hR₀⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.1
    (hf_c0 (ε / 2) (half_pos hε))
  set R_ball : ℝ := max R₀ 0
  set V₀ : ℝ := volume.real (closedBall (0 : E) R_ball)
  set C_n : ℝ := ProbabilityTheory.cauchyPoissonConst (finrank ℝ E)
  have hCn : 0 < C_n := ProbabilityTheory.cauchyPoissonConst_pos _
  set T₀ : ℝ := max 1 (2 * (C_n * M * V₀ + 1) / ε)
  have hT₀ : 1 ≤ T₀ := le_max_left _ _
  have hn1 : (1 : ℝ) ≤ (finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  set R₁ : ℝ := max 1 (2 * (C_n * T₀ * M * V₀ + 1) / ε)
  have hR₁ : 1 ≤ R₁ := le_max_left _ _
  set R_tot : ℝ := T₀ + (R_ball + R₁)
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : WithLp 2 (E × ℝ))).eventually_iff]
  refine ⟨R_tot, trivial, fun z hz_out hz_mem ↦ ?_⟩
  have hz_norm : R_tot < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz_out
  have hfst_snd : ‖z‖ ≤ ‖z.fst‖ + z.snd := by
    have hz_eq : z = WithLp.toLp 2 (z.fst, (0 : ℝ)) + WithLp.toLp 2 ((0 : E), z.snd) :=
      withLp_ext_pai (by simp) (by simp)
    have h1 : ‖z‖ ≤ ‖WithLp.toLp 2 (z.fst, (0 : ℝ))‖ + ‖WithLp.toLp 2 ((0 : E), z.snd)‖ := by
      conv_lhs => rw [hz_eq]
      exact norm_add_le _ _
    simpa [WithLp.prod_norm_eq_of_L2, Real.norm_of_nonneg (show 0 ≤ z.snd from hz_mem)] using h1
  rw [Real.dist_eq, sub_zero]
  by_cases hzt : 0 < z.snd
  · set x : E := z.fst
    set t : ℝ := z.snd
    have hpe : poissonExtensionClosed f z = poissonExtension f x t := by
      simp [poissonExtensionClosed, hzt, x, t]
    rw [hpe, poissonExtension_def]
    have hint : Integrable (fun y : E ↦ poissonKernel t (x - y) * f y) volume := by
      refine (((integrable_poissonKernel hzt).comp_sub_left x).mul_const M).mono'
        (((continuous_poissonKernel hzt).comp (continuous_const.sub continuous_id)).mul
          hf_cont).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos hzt _)]
      exact mul_le_mul_of_nonneg_left (hM_bd y) (poissonKernel_pos hzt _).le
    have hint_abs : Integrable (fun y : E ↦ poissonKernel t (x - y) * |f y|) volume := by
      refine hint.norm.congr (.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos hzt _)]
    have hsplit : ∫ y : E, poissonKernel t (x - y) * |f y| =
        (∫ y in closedBall (0 : E) R_ball, poissonKernel t (x - y) * |f y|) +
        (∫ y in (closedBall (0 : E) R_ball)ᶜ, poissonKernel t (x - y) * |f y|) :=
      (integral_add_compl measurableSet_closedBall hint_abs).symm
    have hout : ∫ y in (closedBall (0 : E) R_ball)ᶜ, poissonKernel t (x - y) * |f y| ≤
        ε / 2 := by
      have hint_dom : Integrable (fun y : E ↦ poissonKernel t (x - y) * (ε / 2)) volume :=
        ((integrable_poissonKernel hzt).comp_sub_left x).mul_const (ε / 2)
      calc ∫ y in (closedBall (0 : E) R_ball)ᶜ, poissonKernel t (x - y) * |f y|
          ≤ ∫ y in (closedBall (0 : E) R_ball)ᶜ, poissonKernel t (x - y) * (ε / 2) := by
            refine setIntegral_mono_on hint_abs.integrableOn hint_dom.integrableOn
              measurableSet_closedBall.compl fun y hy ↦ ?_
            have hy₀ : y ∈ (closedBall (0 : E) R₀)ᶜ := fun h ↦ hy <| by
              rw [mem_closedBall, dist_zero_right] at h ⊢; exact h.trans (le_max_left _ _)
            have hfy := hR₀ hy₀
            rw [Real.dist_eq, sub_zero] at hfy
            exact mul_le_mul_of_nonneg_left hfy.le (poissonKernel_pos hzt _).le
        _ ≤ ∫ y : E, poissonKernel t (x - y) * (ε / 2) :=
            setIntegral_le_integral hint_dom (.of_forall fun y ↦
              mul_nonneg (poissonKernel_pos hzt _).le (half_pos hε).le)
        _ = ε / 2 := by
            rw [integral_mul_const, integral_sub_left_eq_self (poissonKernel t) volume x,
              integral_poissonKernel hzt, one_mul]
    have hin : ∫ y in closedBall (0 : E) R_ball, poissonKernel t (x - y) * |f y| < ε / 2 := by
      have hV₀ : 0 ≤ V₀ := measureReal_nonneg
      by_cases htT : T₀ ≤ t
      · have hker : ∀ y ∈ closedBall (0 : E) R_ball,
            poissonKernel t (x - y) * |f y| ≤ C_n * M * T₀⁻¹ := fun y _ ↦ by
          have h1 : poissonKernel t (x - y) ≤ C_n * t ^ (-(finrank ℝ E : ℝ)) :=
            poissonKernel_le_onDiag hzt (x - y)
          have h2 : t ^ (-(finrank ℝ E : ℝ)) ≤ T₀⁻¹ := by
            calc t ^ (-(finrank ℝ E : ℝ)) ≤ t ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = t⁻¹ := Real.rpow_neg_one t
              _ ≤ T₀⁻¹ := inv_anti₀ (by linarith) htT
          calc poissonKernel t (x - y) * |f y|
              ≤ (C_n * T₀⁻¹) * M :=
                mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 hCn.le))
                  (hM_bd y) (abs_nonneg _) (by positivity)
            _ = C_n * M * T₀⁻¹ := by ring
        have hbd := setIntegral_mono_on hint_abs.integrableOn
          (integrableOn_const (C := C_n * M * T₀⁻¹)
            (hs := isCompact_closedBall (0 : E) R_ball |>.measure_lt_top.ne))
          measurableSet_closedBall hker
        rw [setIntegral_const, smul_eq_mul] at hbd
        have hfrac : V₀ * (C_n * M * T₀⁻¹) < ε / 2 := by
          have hTpos : 0 < T₀ := by linarith
          have hnum : C_n * M * V₀ < (ε / 2) * T₀ := by
            have hT1 : 2 * (C_n * M * V₀ + 1) / ε ≤ T₀ := le_max_right _ _
            have hT2 : C_n * M * V₀ + 1 ≤ (ε / 2) * T₀ := by
              calc C_n * M * V₀ + 1 = (ε / 2) * (2 * (C_n * M * V₀ + 1) / ε) := by
                    field_simp
                _ ≤ (ε / 2) * T₀ := mul_le_mul_of_nonneg_left hT1 (half_pos hε).le
            linarith
          calc V₀ * (C_n * M * T₀⁻¹) = (C_n * M * V₀) / T₀ := by ring
            _ < ε / 2 := (div_lt_iff₀ hTpos).2 hnum
        exact hbd.trans_lt hfrac
      · push Not at htT
        have hx_gt : R_ball + R₁ < ‖x‖ := by linarith
        have hker : ∀ y ∈ closedBall (0 : E) R_ball,
            poissonKernel t (x - y) * |f y| ≤ C_n * T₀ * M * R₁⁻¹ := fun y hy ↦ by
          have hy_le : ‖y‖ ≤ R_ball := by simpa [mem_closedBall, dist_zero_right] using hy
          have hxy : R₁ < ‖x - y‖ := by
            have htri := norm_add_le (x - y) y
            rw [sub_add_cancel] at htri
            linarith
          have hsq : R₁ ^ 2 ≤ ‖x - y‖ ^ 2 + t ^ 2 := by
            nlinarith [sq_nonneg t, show 0 ≤ R₁ by linarith, show ‖x - y‖ ≥ R₁ by linarith]
          have hrpow : (‖x - y‖ ^ 2 + t ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) ≤ R₁⁻¹ := by
            have h1 : (‖x - y‖ ^ 2 + t ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) ≤
                (R₁ ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) :=
              Real.rpow_le_rpow_of_nonpos (pow_pos (by linarith) 2) hsq
                (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
            have h2 : (R₁ ^ 2) ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) =
                R₁ ^ (-((finrank ℝ E : ℝ) + 1)) := by
              rw [← Real.rpow_natCast R₁ 2, ← Real.rpow_mul (by linarith)]
              congr 1; push_cast; ring
            have h3 : R₁ ^ (-((finrank ℝ E : ℝ) + 1)) ≤ R₁ ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith)
            exact h1.trans (h2.symm ▸ h3.trans_eq (Real.rpow_neg_one R₁))
          have hP : poissonKernel t (x - y) ≤ C_n * T₀ * R₁⁻¹ := by
            have hCn_eq : Real.Gamma (((finrank ℝ E : ℝ) + 1) / 2) *
                Real.pi ^ (-(((finrank ℝ E : ℝ) + 1) / 2)) = C_n := by
              simp [C_n, ProbabilityTheory.cauchyPoissonConst_def,
                Real.rpow_neg Real.pi_pos.le, div_eq_mul_inv]
            rw [poissonKernel_def, hCn_eq]
            exact mul_le_mul (mul_le_mul_of_nonneg_left htT.le hCn.le) hrpow
              (Real.rpow_nonneg (by positivity) _) (by positivity)
          calc poissonKernel t (x - y) * |f y|
              ≤ (C_n * T₀ * R₁⁻¹) * M := mul_le_mul hP (hM_bd y) (abs_nonneg _) (by positivity)
            _ = C_n * T₀ * M * R₁⁻¹ := by ring
        have hbd := setIntegral_mono_on hint_abs.integrableOn
          (integrableOn_const (C := C_n * T₀ * M * R₁⁻¹)
            (hs := isCompact_closedBall (0 : E) R_ball |>.measure_lt_top.ne))
          measurableSet_closedBall hker
        rw [setIntegral_const, smul_eq_mul] at hbd
        have hfrac : V₀ * (C_n * T₀ * M * R₁⁻¹) < ε / 2 := by
          have hRpos : 0 < R₁ := by linarith
          have hnum : C_n * T₀ * M * V₀ < (ε / 2) * R₁ := by
            have hR1' : 2 * (C_n * T₀ * M * V₀ + 1) / ε ≤ R₁ := le_max_right _ _
            have hR2' : C_n * T₀ * M * V₀ + 1 ≤ (ε / 2) * R₁ := by
              calc C_n * T₀ * M * V₀ + 1 = (ε / 2) * (2 * (C_n * T₀ * M * V₀ + 1) / ε) := by
                    field_simp
                _ ≤ (ε / 2) * R₁ := mul_le_mul_of_nonneg_left hR1' (half_pos hε).le
            linarith
          calc V₀ * (C_n * T₀ * M * R₁⁻¹) = (C_n * T₀ * M * V₀) / R₁ := by ring
            _ < ε / 2 := (div_lt_iff₀ hRpos).2 hnum
        exact hbd.trans_lt hfrac
    have habs : |∫ y : E, poissonKernel t (x - y) * f y| ≤
        ∫ y : E, poissonKernel t (x - y) * |f y| := by
      refine (abs_integral_le_integral_abs).trans_eq (integral_congr_ae (.of_forall fun y ↦ ?_))
      dsimp only
      rw [abs_mul, abs_of_pos (poissonKernel_pos hzt _)]
    linarith
  · have hz_eq0 : z.snd = 0 := le_antisymm (not_lt.mp hzt) hz_mem
    have hpe : poissonExtensionClosed f z = f z.fst := by
      simp [poissonExtensionClosed, hzt]
    rw [hpe]
    have hR0_lt : R₀ < ‖z.fst‖ := by
      have h1 : R₀ ≤ R_ball := le_max_left _ _
      linarith
    have hmem : z.fst ∈ (closedBall (0 : E) R₀)ᶜ := by
      simpa [mem_closedBall, dist_zero_right] using hR0_lt
    have hfz := hR₀ hmem
    rw [Real.dist_eq, sub_zero] at hfz
    linarith

/-- **Uniqueness in `C_0`** for the upper half-space Dirichlet problem: any harmonic function `u`
on `E × (0, ∞)` tending continuously to `f ∈ C_0(E)` on `t = 0` and vanishing at infinity on
`E × (0, ∞)` equals `poissonExtension f`. -/
theorem eq_poissonExtension_of_isHarmonicOnUpperHalfSpace_cocompact
    {f : E → ℝ} (hf_cont : Continuous f) (hf_c0 : Tendsto f (cocompact E) (𝓝 0))
    {u : E → ℝ → ℝ} (hu_harm : IsHarmonicOnUpperHalfSpace u)
    (hu_bdry : ∀ x₀ : E, Tendsto (toUpperHalfSpace u)
      (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 (f x₀)))
    (hu_c0 : Tendsto (toUpperHalfSpace u)
      (cocompact (WithLp 2 (E × ℝ)) ⊓ 𝓟 (upperHalfSpaceSet E)) (𝓝 0))
    (x : E) {t : ℝ} (ht : 0 < t) :
    u x t = poissonExtension f x t := by
  have hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E, |f y| ≤ M := by
    rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds] at hf_c0
    obtain ⟨R, -, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.1
      (hf_c0 1 one_pos)
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E) (max R 0)).bddAbove_image
      hf_cont.abs.continuousOn
    refine ⟨max M₀ 1, le_trans zero_le_one (le_max_right _ _), fun y ↦ ?_⟩
    by_cases hy : y ∈ closedBall (0 : E) (max R 0)
    · exact (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
    · have hy' : y ∈ (closedBall (0 : E) R)ᶜ := fun h ↦ hy <| by
        rw [mem_closedBall, dist_zero_right] at h ⊢; exact h.trans (le_max_left _ _)
      have h1 := hR hy'
      rw [Real.dist_eq, sub_zero] at h1
      exact h1.le.trans (le_max_right _ _)
  rcases hf_bdd with ⟨Mf, hMf, hMf_bd⟩
  have hf_top : MemLp f ∞ volume := memLp_top_of_bound hf_cont.aestronglyMeasurable Mf
    (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hMf_bd y)
  have hf_tail := integrable_tail_of_memLp le_top hf_top
  let uExt : WithLp 2 (E × ℝ) → ℝ := fun z ↦ if 0 < z.snd then u z.fst z.snd else f z.fst
  have hu_cont : ContinuousOn uExt (closedUpperHalfSpaceSet E) := by
    intro z₀ hz₀
    rcases lt_or_eq_of_le (show 0 ≤ z₀.snd from hz₀) with ht₀ | ht₀
    · have hopen : upperHalfSpaceSet E ∈ 𝓝 z₀ := (isOpen_upperHalfSpaceSet E).mem_nhds ht₀
      have hev : uExt =ᶠ[𝓝 z₀] toUpperHalfSpace u :=
        eventually_of_mem hopen fun z hz ↦ by
          simp [uExt, show 0 < z.snd from hz, toUpperHalfSpace_apply]
      exact (hu_harm.continuousOn.continuousAt hopen).congr hev.symm |>.continuousWithinAt
    · have hz₀_eq : z₀ = WithLp.toLp 2 (z₀.fst, (0 : ℝ)) :=
        withLp_ext_pai rfl ht₀.symm
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hu_bdry z₀.fst) ε hε
      obtain ⟨δ₂, hδ₂, hδ₂_bd⟩ := Metric.continuousAt_iff.mp
        (hf_cont.continuousAt.comp
          ((WithLp.fstL 2 ℝ E ℝ).continuous.continuousAt (x := z₀))) ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz_mem hz_dist ↦ ?_⟩
      have hz_val : uExt z₀ = f z₀.fst := by simp [uExt, ← ht₀]
      rw [hz_val]
      by_cases hzt : 0 < z.snd
      · simp only [uExt, hzt, ↓reduceIte]
        have hz1 : dist z (WithLp.toLp 2 (z₀.fst, (0 : ℝ))) < δ₁ := by
          rw [← hz₀_eq]; exact hz_dist.trans_le (min_le_left _ _)
        simpa [toUpperHalfSpace_apply] using hδ₁_bd hzt hz1
      · simp only [uExt, hzt, ↓reduceIte]
        exact hδ₂_bd (hz_dist.trans_le (min_le_right _ _))
  have hu_bdd : ∃ Mu : ℝ, 0 ≤ Mu ∧ ∀ (y : E) {s : ℝ}, 0 < s → |u y s| ≤ Mu := by
    rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds] at hu_c0
    obtain ⟨Ru, -, hRu⟩ := (Metric.hasBasis_cobounded_compl_closedBall
      (0 : WithLp 2 (E × ℝ))).eventually_iff.1 (Filter.eventually_inf_principal.1 (hu_c0 1 one_pos))
    have hK : IsCompact
        (closedBall (0 : WithLp 2 (E × ℝ)) (max Ru 0) ∩ closedUpperHalfSpaceSet E) :=
      (isCompact_closedBall _ _).inter_right isClosed_closedUpperHalfSpaceSet
    obtain ⟨Mu₀, hMu₀⟩ := hK.bddAbove_image (hu_cont.abs.mono Set.inter_subset_right)
    refine ⟨max Mu₀ 1, le_trans zero_le_one (le_max_right _ _), fun y {s} hs ↦ ?_⟩
    set z : WithLp 2 (E × ℝ) := WithLp.toLp 2 (y, s)
    have hzu : u y s = uExt z := by simp [uExt, hs, z]
    rw [hzu]
    by_cases hz : z ∈ closedBall (0 : WithLp 2 (E × ℝ)) (max Ru 0)
    · have hmem : z ∈ closedBall (0 : WithLp 2 (E × ℝ)) (max Ru 0) ∩ closedUpperHalfSpaceSet E :=
        ⟨hz, hs.le⟩
      exact (hMu₀ ⟨z, hmem, rfl⟩).trans (le_max_left _ _)
    · have hz' : z ∈ (closedBall (0 : WithLp 2 (E × ℝ)) Ru)ᶜ := fun h ↦ hz <| by
        rw [mem_closedBall, dist_zero_right] at h ⊢; exact h.trans (le_max_left _ _)
      have h1 := hRu hz' hs
      rw [Real.dist_eq, sub_zero, toUpperHalfSpace_apply] at h1
      simpa [uExt, hs, z] using h1.le.trans (le_max_right _ _)
  rcases hu_bdd with ⟨Mu, hMu, hMu_bd⟩
  have hv_harm : IsHarmonicOnUpperHalfSpace (u - poissonExtension f) :=
    hu_harm.sub (isHarmonicOnUpperHalfSpace_poissonExtension_of_tail
      hf_cont.aestronglyMeasurable hf_tail)
  have hv_bdd : ∀ (y : E) {s : ℝ}, 0 < s → |(u - poissonExtension f) y s| ≤ Mu + Mf :=
    fun y {s} hs ↦ by
      have hp_bd : |poissonExtension f y s| ≤ Mf := by
        rw [poissonExtension_eq_convolution]
        have hbd := norm_poissonKernel_convolution_le hs (g := f) (M := Mf)
          (.of_forall fun w ↦ by simpa [Real.norm_eq_abs] using hMf_bd w) y
        simpa [Real.norm_eq_abs] using hbd
      calc |u y s - poissonExtension f y s|
          ≤ |u y s| + |poissonExtension f y s| := abs_sub _ _
        _ ≤ Mu + Mf := add_le_add (hMu_bd y hs) hp_bd
  have hv_bdry : ∀ x₀ : E, Tendsto (toUpperHalfSpace (u - poissonExtension f))
      (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 0) := fun x₀ ↦ by
    have hp_b := tendsto_poissonExtension_of_continuousAt_of_tail
      hf_cont.aestronglyMeasurable hf_tail (hf_cont.continuousAt (x := x₀))
    have hsub : Tendsto (fun z : WithLp 2 (E × ℝ) ↦
        toUpperHalfSpace u z - toUpperHalfSpace (poissonExtension f) z)
        (𝓝[upperHalfSpaceSet E] WithLp.toLp 2 (x₀, (0 : ℝ))) (𝓝 0) := by
      simpa [sub_self] using (hu_bdry x₀).sub hp_b
    exact hsub
  have hv_zero := eq_zero_of_isHarmonicOnUpperHalfSpace_bdd_tendsto_zero (add_nonneg hMu hMf)
    hv_harm hv_bdd hv_bdry x ht
  exact sub_eq_zero.mp hv_zero

end ClosedHalfSpaceAndUniqueness

section LaplacianSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def upperHalfSpaceONB :
    OrthonormalBasis (Fin (finrank ℝ E) ⊕ Unit) ℝ (WithLp 2 (E × ℝ)) :=
  OrthonormalBasis.mk
    (v := Sum.elim (fun i ↦ WithLp.toLp 2 (stdOrthonormalBasis ℝ E i, (0 : ℝ)))
      (fun _ ↦ WithLp.toLp 2 ((0 : E), (1 : ℝ))))
    (by
      rw [orthonormal_iff_ite]
      rintro (i | ⟨⟩) (j | ⟨⟩)
      · simp [WithLp.prod_inner_apply,
          orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ E).orthonormal i j]
      · simp [WithLp.prod_inner_apply]
      · simp [WithLp.prod_inner_apply]
      · simp)
    (by
      intro z _
      let v : Fin (finrank ℝ E) ⊕ Unit → WithLp 2 (E × ℝ) :=
        Sum.elim (fun i ↦ WithLp.toLp 2 (stdOrthonormalBasis ℝ E i, (0 : ℝ)))
          (fun _ ↦ WithLp.toLp 2 ((0 : E), (1 : ℝ)))
      have hz : z =
          (∑ i : Fin (finrank ℝ E), ⟪stdOrthonormalBasis ℝ E i, z.fst⟫_ℝ • v (Sum.inl i)) +
            z.snd • v (Sum.inr ()) := by
        apply withLp_ext_pai
        · change z.fst = (WithLp.fstL 2 ℝ E ℝ) _ + (z.snd • v (Sum.inr ())).fst
          rw [map_sum]
          simp [v, (stdOrthonormalBasis ℝ E).sum_repr' z.fst]
        · change z.snd = (WithLp.sndL 2 ℝ E ℝ) _ + (z.snd • v (Sum.inr ())).snd
          rw [map_sum]
          simp [v]
      rw [hz]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (), rfl⟩))

/-- **Space-time Laplacian splitting**: for `C²` functions `u : E → ℝ → ℝ` at `(x, t)`,
`Δ_{x, t} u(x, t) = Δ_x u(·, t)(x) + ∂_t² u(x, ·)(t)`. -/
theorem laplacian_upperHalfSpace_eq_spatial_add_time {u : E → ℝ → ℝ} {x : E} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (toUpperHalfSpace u) (WithLp.toLp 2 (x, t))) :
    Δ (toUpperHalfSpace u) (WithLp.toLp 2 (x, t)) =
      Δ (fun y : E ↦ u y t) x + deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ u x τ) s) t := by
  set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, t)
  set B := upperHalfSpaceONB (E := E)
  set b := stdOrthonormalBasis ℝ E
  have hfd : DifferentiableAt ℝ (fderiv ℝ (toUpperHalfSpace u)) z₀ :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply B hfd, Fintype.sum_sum_type]
  conv_lhs => rhs; rw [Fintype.sum_unique]
  have hB_inl (i : Fin (finrank ℝ E)) : B (Sum.inl i) = WithLp.toLp 2 (b i, (0 : ℝ)) := by
    simp [B, upperHalfSpaceONB, b]
  have hB_inr : B (Sum.inr ()) = WithLp.toLp 2 ((0 : E), (1 : ℝ)) := by
    simp [B, upperHalfSpaceONB]
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  have hjx_map (y : E) : HasFDerivAt (fun w : E ↦ WithLp.toLp 2 (w, t)) jx y := by
    have h1 := (jx.hasFDerivAt (x := y)).fun_add
      (hasFDerivAt_const (WithLp.toLp 2 ((0 : E), t)) y)
    rw [show (fun w : E ↦ jx w + WithLp.toLp 2 ((0 : E), t)) = fun w ↦ WithLp.toLp 2 (w, t) from
      funext fun w ↦ withLp_ext_pai (by simp [jx]) (by simp [jx])] at h1
    simpa using h1
  have hslice_x_c2 : ContDiffAt ℝ 2 (fun y : E ↦ u y t) x := by
    have h2 : ContDiffAt ℝ 2 (fun w : E ↦ WithLp.toLp 2 (w, t)) x := by
      rw [show (fun w : E ↦ WithLp.toLp 2 (w, t)) =
          fun w ↦ jx w + WithLp.toLp 2 ((0 : E), t) from
        funext fun w ↦ withLp_ext_pai (by simp [jx]) (by simp [jx])]
      exact jx.contDiff.contDiffAt.add contDiffAt_const
    exact hu.comp x h2
  have hfd_x : DifferentiableAt ℝ (fderiv ℝ (fun y : E ↦ u y t)) x :=
    (hslice_x_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hspat : Δ (fun y : E ↦ u y t) x =
      ∑ i : Fin (finrank ℝ E),
        fderiv ℝ (fun z ↦ fderiv ℝ (toUpperHalfSpace u) z (B (Sum.inl i))) z₀ (B (Sum.inl i)) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : (fun y ↦ fderiv ℝ (fun w ↦ u w t) y (b i)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (y, t)) (B (Sum.inl i)) := by
      have hnh : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 (toUpperHalfSpace u) z := hu.eventually (by simp)
      have hcont_m : ContinuousAt (fun y : E ↦ WithLp.toLp 2 (y, t)) x :=
        (hjx_map x).continuousAt
      refine (hcont_m.eventually (by simpa [z₀] using hnh)).mono fun y hy ↦ ?_
      have hd := hy.differentiableAt (by simp)
      have hcomp := (hd.hasFDerivAt.comp y (hjx_map y)).fderiv
      change fderiv ℝ (toUpperHalfSpace u ∘ fun w ↦ WithLp.toLp 2 (w, t)) y (b i) = _
      rw [hcomp, ContinuousLinearMap.comp_apply]
      congr 1
      rw [hB_inl]
      exact withLp_ext_pai (by simp [jx]) (by simp [jx])
    have hdiff_F : DifferentiableAt ℝ
        (fun z ↦ fderiv ℝ (toUpperHalfSpace u) z (B (Sum.inl i))) z₀ :=
      hfd.clm_apply (differentiableAt_const _)
    have hcomp2 := (hdiff_F.hasFDerivAt.comp x (hjx_map x)).fderiv
    rw [hev.fderiv_eq]
    change fderiv ℝ ((fun z ↦ fderiv ℝ (toUpperHalfSpace u) z (B (Sum.inl i))) ∘
      fun w ↦ WithLp.toLp 2 (w, t)) x (b i) = _
    rw [hcomp2, ContinuousLinearMap.comp_apply]
    congr 1
    rw [hB_inl]
    exact withLp_ext_pai (by simp [jx]) (by simp [jx])
  let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E ℝ)
  have hjt_map (s : ℝ) : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (x, τ)) (B (Sum.inr ())) s := by
    have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (x, (0 : ℝ))) s).fun_add
      (jt.hasFDerivAt (x := s))).hasDerivAt
    rw [show (fun τ : ℝ ↦ WithLp.toLp 2 (x, (0 : ℝ)) + jt τ) = fun τ ↦ WithLp.toLp 2 (x, τ) from
      funext fun τ ↦ withLp_ext_pai (by simp [jt]) (by simp [jt])] at h1
    simpa [jt, hB_inr] using h1
  have htime : deriv (fun s ↦ deriv (fun τ ↦ u x τ) s) t =
      fderiv ℝ (fun z ↦ fderiv ℝ (toUpperHalfSpace u) z (B (Sum.inr ()))) z₀ (B (Sum.inr ())) := by
    have hev : (fun s ↦ deriv (fun τ ↦ u x τ) s) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ (toUpperHalfSpace u) (WithLp.toLp 2 (x, s)) (B (Sum.inr ())) := by
      have hnh : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ 2 (toUpperHalfSpace u) z := hu.eventually (by simp)
      have hcont_m : ContinuousAt (fun s : ℝ ↦ WithLp.toLp 2 (x, s)) t := (hjt_map t).continuousAt
      refine (hcont_m.eventually (by simpa [z₀] using hnh)).mono fun s hs ↦ ?_
      have hd := hs.differentiableAt (by simp)
      change deriv (toUpperHalfSpace u ∘ fun τ ↦ WithLp.toLp 2 (x, τ)) s = _
      exact (hd.hasFDerivAt.comp_hasDerivAt s (hjt_map s)).deriv
    have hdiff_F : DifferentiableAt ℝ
        (fun z ↦ fderiv ℝ (toUpperHalfSpace u) z (B (Sum.inr ()))) z₀ :=
      hfd.clm_apply (differentiableAt_const _)
    rw [hev.deriv_eq]
    exact (hdiff_F.hasFDerivAt.comp_hasDerivAt t (hjt_map t)).deriv
  rw [hspat, htime]

/-- For `t > 0`, the Poisson kernel satisfies `Δ_x P_t(x) + ∂_t² P_t(x) = 0`. -/
theorem laplacian_poissonKernel_add_timeDeriv2 (x : E) {t : ℝ} (ht : 0 < t) :
    Δ (fun y : E ↦ poissonKernel t y) x +
      deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ x) s) t = 0 := by
  have hh := isHarmonicOnUpperHalfSpace_poissonKernel (E := E) (WithLp.toLp 2 (x, t)) ht
  have hsp := laplacian_upperHalfSpace_eq_spatial_add_time (u := fun y s ↦ poissonKernel s y) hh.1
  rw [← hsp]
  exact hh.2.eq_of_nhds

end LaplacianSplitting

section DerivativeCommutation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma local_ball_second_deriv_dom (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {z : WithLp 2 (E × ℝ)} (hz : z ∈ ball (WithLp.toLp 2 (x₀, t₀)) (t₀ / 2)) (y : E) :
    t₀ / 2 < z.snd ∧
      (‖z.fst - y‖ + z.snd) ^ (-((finrank ℝ E : ℝ) + 2)) ≤
        (t₀ / 2)⁻¹ * ((1 + ‖x₀‖ + t₀ / 2) * (1 + (t₀ / 2)⁻¹)) ^ ((finrank ℝ E : ℝ) + 1) *
          (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := by
  rw [mem_ball, dist_eq_norm] at hz
  have hfst : z.fst ∈ closedBall x₀ (t₀ / 2) := by
    rw [mem_closedBall, dist_eq_norm]
    exact ((WithLp.norm_fst_le (p := 2) (x := z - WithLp.toLp 2 (x₀, t₀))).trans_lt hz).le
  have hsnd : |z.snd - t₀| < t₀ / 2 := by
    simpa [Real.norm_eq_abs] using
      (WithLp.norm_snd_le (p := 2) (x := z - WithLp.toLp 2 (x₀, t₀))).trans_lt hz
  have hzt : t₀ / 2 < z.snd := by linarith [(abs_lt.mp hsnd).1]
  have hzt_pos : 0 < z.snd := (half_pos ht₀).trans hzt
  refine ⟨hzt, ?_⟩
  set K : ℝ := (1 + ‖x₀‖ + t₀ / 2) * (1 + (t₀ / 2)⁻¹)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have h1y : 1 + ‖y‖ ≤ K * (‖z.fst - y‖ + z.snd) := by
    have hbase := one_add_norm_le_const_mul_norm_add hfst hzt_pos (y := y)
    have hinv : 1 + z.snd⁻¹ ≤ 1 + (t₀ / 2)⁻¹ := by
      gcongr
    have hnonneg : 0 ≤ ‖z.fst - y‖ + z.snd := by positivity
    calc 1 + ‖y‖ ≤ (1 + ‖x₀‖ + t₀ / 2) * (1 + z.snd⁻¹) * (‖z.fst - y‖ + z.snd) := hbase
      _ ≤ (1 + ‖x₀‖ + t₀ / 2) * (1 + (t₀ / 2)⁻¹) * (‖z.fst - y‖ + z.snd) := by
          gcongr
  have hn1_nn : 0 ≤ (finrank ℝ E : ℝ) + 1 := by positivity
  have hpow1 : (‖z.fst - y‖ + z.snd) ^ (-((finrank ℝ E : ℝ) + 1)) ≤
      K ^ ((finrank ℝ E : ℝ) + 1) * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := by
    have hinv_le : (1 + ‖y‖) * K⁻¹ ≤ ‖z.fst - y‖ + z.snd := by
      rw [mul_comm]
      exact (inv_mul_le_iff₀ hK_pos).2 h1y
    have hpos : 0 < (1 + ‖y‖) * K⁻¹ :=
      mul_pos (by linarith [norm_nonneg y]) (inv_pos.mpr hK_pos)
    have h1 := Real.rpow_le_rpow_of_nonpos (z := -((finrank ℝ E : ℝ) + 1)) hpos hinv_le
      (by linarith [hn1_nn])
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hK_pos.le,
      ← Real.rpow_neg hK_pos.le, neg_neg, mul_comm] at h1
    exact h1
  have hpow2 : (‖z.fst - y‖ + z.snd) ^ (-1 : ℝ) ≤ (t₀ / 2)⁻¹ := by
    rw [Real.rpow_neg_one]
    exact inv_anti₀ (half_pos ht₀) (by linarith [norm_nonneg (z.fst - y)])
  have hsplit : (‖z.fst - y‖ + z.snd) ^ (-((finrank ℝ E : ℝ) + 2)) =
      (‖z.fst - y‖ + z.snd) ^ (-1 : ℝ) * (‖z.fst - y‖ + z.snd) ^ (-((finrank ℝ E : ℝ) + 1)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  rw [hsplit]
  calc (‖z.fst - y‖ + z.snd) ^ (-1 : ℝ) * (‖z.fst - y‖ + z.snd) ^ (-((finrank ℝ E : ℝ) + 1))
      ≤ (t₀ / 2)⁻¹ * (K ^ ((finrank ℝ E : ℝ) + 1) * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1))) :=
        mul_le_mul hpow2 hpow1 (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = (t₀ / 2)⁻¹ * K ^ ((finrank ℝ E : ℝ) + 1) * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := by
        ring

/-- Integrability of `y ↦ f y • D²_{x, t} P_t(x - y)` under Poisson tail integrability. -/
theorem integrable_smul_fderiv_fderiv_poissonKernel_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : E ↦ f y • fderiv ℝ (fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
      (WithLp.toLp 2 (x - y, t))) volume := by
  obtain ⟨C₂, hC₂, hbd⟩ := exists_norm_fderiv_fderiv_poissonKernel_le (E := E)
  set K₀ : ℝ := (t / 2)⁻¹ * ((1 + ‖x‖ + t / 2) * (1 + (t / 2)⁻¹)) ^ ((finrank ℝ E : ℝ) + 1)
  have hcont_f1 : ContinuousOn
      (fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
      (upperHalfSpaceSet E) :=
    contDiffOn_poissonKernel.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by simp)
  have hcd_f1 : ContDiffOn ℝ ⊤
      (fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
      (upperHalfSpaceSet E) :=
    contDiffOn_poissonKernel.fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by simp)
  have hcont_f2 : Continuous fun y : E ↦ fderiv ℝ (fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
      (WithLp.toLp 2 (x - y, t)) :=
    (hcd_f1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
      (by simp)).comp_continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)) fun _ ↦ ht
  refine (hf_tail.const_mul (C₂ * K₀)).mono' (hf_meas.smul hcont_f2.aestronglyMeasurable)
    (.of_forall fun y ↦ ?_)
  have hloc := local_ball_second_deriv_dom x ht (mem_ball_self (half_pos ht)) y
  rw [norm_smul, Real.norm_eq_abs]
  calc |f y| * ‖fderiv ℝ (fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
          (WithLp.toLp 2 (x - y, t))‖
      ≤ |f y| * (C₂ * (K₀ * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left ((hbd (x - y) ht).trans
          (mul_le_mul_of_nonneg_left hloc.2 hC₂.le)) (abs_nonneg _)
    _ = C₂ * K₀ * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) := by ring

/-- Second-order differentiation under the integral sign for `toUpperHalfSpace (poissonExtension f)`
under Poisson tail integrability. -/
theorem hasFDerivAt_fderiv_poissonExtension_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt (fderiv ℝ (toUpperHalfSpace (poissonExtension f)))
      (∫ y : E, f y • fderiv ℝ (fderiv ℝ
        (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
        (WithLp.toLp 2 (x - y, t))) (WithLp.toLp 2 (x, t)) := by
  obtain ⟨C₂, hC₂, hbd⟩ := exists_norm_fderiv_fderiv_poissonKernel_le (E := E)
  set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, t)
  set K₀ : ℝ := (t / 2)⁻¹ * ((1 + ‖x‖ + t / 2) * (1 + (t / 2)⁻¹)) ^ ((finrank ℝ E : ℝ) + 1)
  have hcd_f1 : ContDiffOn ℝ ⊤
      (fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
      (upperHalfSpaceSet E) :=
    contDiffOn_poissonKernel.fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by simp)
  have hcont_f1 : ContinuousOn
      (fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
      (upperHalfSpaceSet E) := hcd_f1.continuousOn
  have hcont_f2 : Continuous fun y : E ↦ fderiv ℝ (fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
      (WithLp.toLp 2 (x - y, t)) :=
    (hcd_f1.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
      (by simp)).comp_continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)) fun _ ↦ ht
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun (z : WithLp 2 (E × ℝ)) (y : E) ↦ f y • fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
      (WithLp.toLp 2 (z.fst - y, z.snd)))
    (F' := fun (z : WithLp 2 (E × ℝ)) (y : E) ↦ f y • fderiv ℝ (fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
      (WithLp.toLp 2 (z.fst - y, z.snd)))
    (bound := fun y ↦ (C₂ * K₀) * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|))
    (Metric.ball_mem_nhds z₀ (half_pos ht)) ?_
    (integrable_smul_fderiv_poissonKernel_of_tail hf_meas hf_tail x ht)
    (hf_meas.smul hcont_f2.aestronglyMeasurable) ?_ (hf_tail.const_mul (C₂ * K₀)) ?_
  · have hev : fderiv ℝ (toUpperHalfSpace (poissonExtension f)) =ᶠ[𝓝 z₀]
        fun z : WithLp 2 (E × ℝ) ↦ ∫ y : E, f y • fderiv ℝ
          (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
          (WithLp.toLp 2 (z.fst - y, z.snd)) := by
      refine eventually_of_mem (Metric.ball_mem_nhds z₀ (half_pos ht)) fun z hz ↦ ?_
      have hzt := (half_pos ht).trans (local_ball_second_deriv_dom x ht hz 0).1
      have hz_eq : z = WithLp.toLp 2 (z.fst, z.snd) := withLp_ext_pai rfl rfl
      conv_lhs => rw [hz_eq]
      exact fderiv_poissonExtension_of_tail hf_meas hf_tail z.fst hzt
    exact hderiv.congr_of_eventuallyEq hev
  · refine eventually_of_mem (Metric.ball_mem_nhds z₀ (half_pos ht)) fun z hz ↦ ?_
    have hzt := (half_pos ht).trans (local_ball_second_deriv_dom x ht hz 0).1
    have hc : Continuous fun y : E ↦ fderiv ℝ
        (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (z.fst - y, z.snd)) :=
      hcont_f1.comp_continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)) fun _ ↦ hzt
    exact hf_meas.smul hc.aestronglyMeasurable
  · refine .of_forall fun y z hz ↦ ?_
    have hloc := local_ball_second_deriv_dom x ht hz y
    have hzt := (half_pos ht).trans hloc.1
    rw [norm_smul, Real.norm_eq_abs]
    calc |f y| * ‖fderiv ℝ (fderiv ℝ
            (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
            (WithLp.toLp 2 (z.fst - y, z.snd))‖
        ≤ |f y| * (C₂ * (K₀ * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left ((hbd (z.fst - y) hzt).trans
            (mul_le_mul_of_nonneg_left hloc.2 hC₂.le)) (abs_nonneg _)
      _ = C₂ * K₀ * ((1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) := by ring
  · refine .of_forall fun y z hz ↦ ?_
    have hzt := (half_pos ht).trans (local_ball_second_deriv_dom x ht hz 0).1
    have htr : HasFDerivAt (fun w : WithLp 2 (E × ℝ) ↦ w + WithLp.toLp 2 (-y, (0 : ℝ)))
        (ContinuousLinearMap.id ℝ (WithLp 2 (E × ℝ))) z :=
      (hasFDerivAt_id z).add_const (WithLp.toLp 2 (-y, (0 : ℝ)))
    have hdiff := (hcd_f1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show z + WithLp.toLp 2 (-y, (0 : ℝ)) ∈ upperHalfSpaceSet E by simpa using hzt)))
      |>.differentiableAt (by simp)
    have hpt : (fun w : WithLp 2 (E × ℝ) ↦ f y • fderiv ℝ
        (toUpperHalfSpace (fun (u : E) (s : ℝ) ↦ poissonKernel s u))
        (WithLp.toLp 2 (w.fst - y, w.snd))) =
        fun w ↦ f y • fderiv ℝ (toUpperHalfSpace (fun (u : E) (s : ℝ) ↦ poissonKernel s u))
          (w + WithLp.toLp 2 (-y, (0 : ℝ))) := by
      ext w v
      have hw_eq : WithLp.toLp 2 (w.fst - y, w.snd) = w + WithLp.toLp 2 (-y, (0 : ℝ)) :=
        withLp_ext_pai (by dsimp; rw [sub_eq_add_neg]) (by simp)
      rw [hw_eq]
    rw [hpt]
    have heq : z + WithLp.toLp 2 (-y, (0 : ℝ)) = WithLp.toLp 2 (z.fst - y, z.snd) :=
      withLp_ext_pai (by dsimp; rw [sub_eq_add_neg]) (by simp)
    have hcomp_deriv := ((hdiff.hasFDerivAt.comp z htr).const_smul (f y))
    rw [heq, ContinuousLinearMap.comp_id] at hcomp_deriv
    exact hcomp_deriv

/-- For any tail-integrable `f : E → ℝ` and `t > 0`, `poissonKernel t ⋆ f` is `C²` on `E`. -/
theorem contDiff_two_poissonKernel_convolution {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (poissonKernel t ⋆ f) := by
  have heq : poissonKernel t ⋆ f = fun x : E ↦ poissonExtension f x t :=
    funext fun x ↦ (poissonExtension_eq_convolution f x t).symm
  rw [heq, contDiff_iff_contDiffAt]
  intro x
  have hh := isHarmonicOnUpperHalfSpace_poissonExtension_of_tail hf_meas hf_tail
    (WithLp.toLp 2 (x, t)) ht
  let jx : E →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  have h2 : ContDiffAt ℝ 2 (fun w : E ↦ WithLp.toLp 2 (w, t)) x := by
    rw [show (fun w : E ↦ WithLp.toLp 2 (w, t)) =
        fun w ↦ jx w + WithLp.toLp 2 ((0 : E), t) from
      funext fun w ↦ withLp_ext_pai (by simp [jx]) (by simp [jx])]
    exact jx.contDiff.contDiffAt.add contDiffAt_const
  have hcomp : ContDiffAt ℝ 2
      (toUpperHalfSpace (poissonExtension f) ∘ fun w : E ↦ WithLp.toLp 2 (w, t)) x :=
    ContDiffAt.comp x hh.1 h2
  simpa [Function.comp_def, toUpperHalfSpace_apply] using hcomp

/-- Second-order time derivative commutation: `∂_t² (poissonExtension f x t) = (f ⋆ ∂_t² P_t)(x)`
under Poisson tail integrability. -/
theorem hasDerivAt_timeDeriv_poissonExtension_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonExtension f x τ) s)
      (∫ y : E, f y * deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ (x - y)) s) t) t := by
  set v_t : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((0 : E), (1 : ℝ))
  let jt : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E ℝ)
  have hjt_map (s : ℝ) : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (x, τ)) v_t s := by
    have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (x, (0 : ℝ))) s).fun_add
      (jt.hasFDerivAt (x := s))).hasDerivAt
    rw [show (fun τ : ℝ ↦ WithLp.toLp 2 (x, (0 : ℝ)) + jt τ) = fun τ ↦ WithLp.toLp 2 (x, τ) from
      funext fun τ ↦ withLp_ext_pai (by simp [jt]) (by simp [jt])] at h1
    simpa [jt, v_t] using h1
  have hcomp := (hasFDerivAt_fderiv_poissonExtension_of_tail hf_meas hf_tail x ht).comp_hasDerivAt t
    (hjt_map t)
  have hderiv_apply := (ContinuousLinearMap.apply ℝ ℝ v_t).hasFDerivAt.comp_hasDerivAt t hcomp
  have hfn_eq : (fun s : ℝ ↦ fderiv ℝ (toUpperHalfSpace (poissonExtension f))
      (WithLp.toLp 2 (x, s)) v_t) =ᶠ[𝓝 t]
      fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonExtension f x τ) s := by
    refine eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ ?_
    have hdiff := ((isHarmonicOnUpperHalfSpace_poissonExtension_of_tail hf_meas hf_tail
      (WithLp.toLp 2 (x, s)) hs).1).differentiableAt (by simp)
    exact ((hdiff.hasFDerivAt.comp_hasDerivAt s (hjt_map s)).deriv).symm
  have hres := hderiv_apply.congr_of_eventuallyEq hfn_eq.symm
  have hint2 := integrable_smul_fderiv_fderiv_poissonKernel_of_tail hf_meas hf_tail x ht
  have hint_ev : Integrable (fun y : E ↦ (f y • fderiv ℝ (fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
      (WithLp.toLp 2 (x - y, t))) v_t) volume :=
    (ContinuousLinearMap.apply ℝ (WithLp 2 (E × ℝ) →L[ℝ] ℝ) v_t).integrable_comp hint2
  have hpt : (ContinuousLinearMap.apply ℝ ℝ v_t)
      ((∫ y : E, f y • fderiv ℝ (fderiv ℝ
        (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
        (WithLp.toLp 2 (x - y, t))) v_t) =
      ∫ y : E, f y * deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ (x - y)) s) t := by
    change ((∫ y : E, f y • fderiv ℝ (fderiv ℝ
        (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
        (WithLp.toLp 2 (x - y, t))) v_t) v_t = _
    rw [ContinuousLinearMap.integral_apply hint2 v_t,
      ContinuousLinearMap.integral_apply hint_ev v_t]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    simp only [smul_apply, smul_eq_mul]
    congr 1
    have hP_cd : ContDiffOn ℝ ⊤
        (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)) (upperHalfSpaceSet E) :=
      contDiffOn_poissonKernel
    have hP_f1_cd : ContDiffOn ℝ 1
        (fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
        (upperHalfSpaceSet E) :=
      hP_cd.fderiv_of_isOpen (isOpen_upperHalfSpaceSet E) (by simp)
    have hP_f1 : DifferentiableAt ℝ
        (fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)))
        (WithLp.toLp 2 (x - y, t)) :=
      (hP_f1_cd.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
        (show 0 < t from ht))).differentiableAt one_ne_zero
    have hjt_y (s : ℝ) : HasDerivAt (fun τ : ℝ ↦ WithLp.toLp 2 (x - y, τ)) v_t s := by
      have h1 := ((hasFDerivAt_const (WithLp.toLp 2 (x - y, (0 : ℝ))) s).fun_add
        (jt.hasFDerivAt (x := s))).hasDerivAt
      rw [show (fun τ : ℝ ↦ WithLp.toLp 2 (x - y, (0 : ℝ)) + jt τ) =
          fun τ ↦ WithLp.toLp 2 (x - y, τ) from
        funext fun τ ↦ withLp_ext_pai (by simp [jt]) (by simp [jt])] at h1
      simpa [jt, v_t] using h1
    have hP_ev : (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ (x - y)) s) =ᶠ[𝓝 t]
        fun s : ℝ ↦ fderiv ℝ (toUpperHalfSpace (fun (w : E) (τ : ℝ) ↦ poissonKernel τ w))
          (WithLp.toLp 2 (x - y, s)) v_t := by
      refine eventually_of_mem (Ioi_mem_nhds ht) fun s (hs : 0 < s) ↦ ?_
      have hd := (hP_cd.contDiffAt (x := WithLp.toLp 2 (x - y, s))
        ((isOpen_upperHalfSpaceSet E).mem_nhds
          (show WithLp.toLp 2 (x - y, s) ∈ upperHalfSpaceSet E from hs))).differentiableAt
        (by simp)
      exact (hd.hasFDerivAt.comp_hasDerivAt s (hjt_y s)).deriv
    rw [hP_ev.deriv_eq]
    have happ := ((ContinuousLinearMap.apply ℝ ℝ v_t).hasFDerivAt.comp_hasDerivAt t
      (hP_f1.hasFDerivAt.comp_hasDerivAt t (hjt_y t))).deriv
    simpa [Function.comp_def, ContinuousLinearMap.apply_apply] using happ.symm
  simpa [hpt] using hres

/-- Spatial Laplacian commutes with Poisson convolution:
`Δ (poissonKernel t ⋆ f) x = (f ⋆ Δ (poissonKernel t)) x` under Poisson tail integrability. -/
theorem laplacian_poissonKernel_convolution_apply {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    Δ (poissonKernel t ⋆ f) x = (f ⋆ Δ (fun w : E ↦ poissonKernel t w)) x := by
  have heq : poissonKernel t ⋆ f = fun w : E ↦ poissonExtension f w t :=
    funext fun w ↦ (poissonExtension_eq_convolution f w t).symm
  rw [heq]
  have hh := isHarmonicOnUpperHalfSpace_poissonExtension_of_tail hf_meas hf_tail
    (WithLp.toLp 2 (x, t)) ht
  have hsplit := laplacian_upperHalfSpace_eq_spatial_add_time
    (u := fun w s ↦ poissonExtension f w s) hh.1
  have hharm0 : Δ (toUpperHalfSpace (poissonExtension f)) (WithLp.toLp 2 (x, t)) = 0 :=
    hh.2.eq_of_nhds
  have htime := (hasDerivAt_timeDeriv_poissonExtension_of_tail hf_meas hf_tail x ht).deriv
  have hspat_neg : Δ (fun w : E ↦ poissonExtension f w t) x =
      -(∫ y : E, f y * deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonKernel τ (x - y)) s) t) := by
    linarith
  rw [hspat_neg, ← integral_neg, convolution_def]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hk := laplacian_poissonKernel_add_timeDeriv2 (x - y) ht
  linear_combination -(f y * hk)

/-- Sum of spatial Laplacian and second time derivative of `poissonExtension f` vanishes:
`Δ_x (P_t ⋆ f)(x) + ∂_t² (P_t ⋆ f)(x) = 0`. -/
theorem laplacian_poissonExtension_add_timeDeriv2_of_tail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (x : E) {t : ℝ} (ht : 0 < t) :
    Δ (fun w : E ↦ poissonExtension f w t) x +
      deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ poissonExtension f x τ) s) t = 0 := by
  have hh := isHarmonicOnUpperHalfSpace_poissonExtension_of_tail hf_meas hf_tail
    (WithLp.toLp 2 (x, t)) ht
  rw [← laplacian_upperHalfSpace_eq_spatial_add_time (u := fun w s ↦ poissonExtension f w s) hh.1]
  exact hh.2.eq_of_nhds

end DerivativeCommutation

section L2NormFinThree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact squared `L²` integral of `poissonKernel t` in dimension `3`:
`∫ x : E, (poissonKernel t x) ^ 2 = (8 * π ^ 2 * t ^ 3)⁻¹`. -/
theorem integral_sq_poissonKernel_fin_three (hdim : finrank ℝ E = 3) {t : ℝ} (ht : 0 < t) :
    ∫ x : E, (poissonKernel t x) ^ 2 = (8 * Real.pi ^ 2 * t ^ 3)⁻¹ := by
  have hscale : (fun x : E ↦ (poissonKernel t x) ^ 2) =
      fun x : E ↦ t ^ (-6 : ℝ) * (poissonKernel 1 (t⁻¹ • x)) ^ 2 := by
    ext x
    rw [poissonKernel_scaling ht x, mul_pow, hdim]
    congr 1
    rw [← Real.rpow_natCast (t ^ (-((3 : ℕ) : ℝ))) 2, ← Real.rpow_mul ht.le]
    congr 1; norm_num
  rw [hscale, integral_const_mul]
  change t ^ (-6 : ℝ) * ∫ x : E, (fun y : E ↦ (poissonKernel 1 y) ^ 2) (t⁻¹ • x) = _
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun y : E ↦ (poissonKernel 1 y) ^ 2) ht.le,
    smul_eq_mul, hdim]
  have htpow : t ^ (-6 : ℝ) * (t ^ (3 : ℕ) : ℝ) = t ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast t 3, ← Real.rpow_add ht]
    congr 1; norm_num
  rw [← mul_assoc, htpow]
  have hker1 : (fun y : E ↦ (poissonKernel 1 y) ^ 2) =
      fun y : E ↦ Real.pi ^ (-4 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-(8 : ℝ) / 2) := by
    ext y
    rw [poissonKernel_def, hdim]
    have harg : (((3 : ℕ) : ℝ) + 1) / 2 = (2 : ℝ) := by norm_num
    rw [harg, show Real.Gamma 2 = 1 from by
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 1]
      norm_num]
    rw [one_mul, mul_one, mul_pow, one_pow, add_comm (‖y‖ ^ 2) 1,
      ← Real.rpow_natCast (Real.pi ^ (-2 : ℝ)) 2, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_natCast ((1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    congr 1 <;> norm_num
  rw [hker1, integral_const_mul]
  have hint1 := TauCeti.integral_rpow_neg_one_add_norm_sq (V := E) (r := (8 : ℝ))
    (by rw [hdim]; norm_num)
  rw [hdim] at hint1
  have hgam4 : Real.Gamma ((8 : ℝ) / 2) = 6 := by
    rw [show (8 : ℝ) / 2 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 3]
    norm_num
  have hgam52 : Real.Gamma (((8 : ℝ) - ((3 : ℕ) : ℝ)) / 2) = 3 / 4 * Real.sqrt Real.pi := by
    have h1 : (((8 : ℝ) - ((3 : ℕ) : ℝ)) / 2) = 3 / 2 + 1 := by norm_num
    have h2 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpi2 : Real.pi ^ (((3 : ℕ) : ℝ) / 2) * Real.sqrt Real.pi = Real.pi ^ (2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1; norm_num
  rw [hgam4, hgam52] at hint1
  have hint_eq : ∫ y : E, (1 + ‖y‖ ^ 2) ^ (-(8 : ℝ) / 2) = Real.pi ^ 2 / 8 := by
    rw [hint1]
    calc Real.pi ^ (((3 : ℕ) : ℝ) / 2) * (3 / 4 * Real.sqrt Real.pi) / 6
        = (3 / 4) * (Real.pi ^ (((3 : ℕ) : ℝ) / 2) * Real.sqrt Real.pi) / 6 := by ring
      _ = (3 / 4) * (Real.pi ^ (2 : ℝ)) / 6 := by rw [hpi2]
      _ = Real.pi ^ 2 / 8 := by
          rw [Real.rpow_two]; ring
  rw [hint_eq]
  have hpi4 : Real.pi ^ (-4 : ℝ) * (Real.pi ^ 2 / 8) = (8 * Real.pi ^ 2)⁻¹ := by
    rw [show Real.pi ^ (-4 : ℝ) = (Real.pi ^ 4)⁻¹ from by
      rw [← Real.rpow_natCast Real.pi 4, ← Real.rpow_neg Real.pi_pos.le]; norm_num]
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hpi4, show t ^ (-3 : ℝ) = (t ^ 3)⁻¹ from by
    rw [← Real.rpow_natCast t 3, ← Real.rpow_neg ht.le]; norm_num]
  ring

/-- `L^2` membership of `poissonKernel t` in dimension `3`. -/
theorem memLp_two_poissonKernel_fin_three (hdim : finrank ℝ E = 3) {t : ℝ} (ht : 0 < t) :
    MemLp (poissonKernel t : E → ℝ) 2 volume := by
  refine (memLp_two_iff_integrable_sq (continuous_poissonKernel ht).aestronglyMeasurable).2 ?_
  have hpow : (fun x : E ↦ (poissonKernel t x) ^ 2) =
      fun x : E ↦ Real.pi ^ (-4 : ℝ) * t ^ 2 * (t ^ 2 + ‖x‖ ^ 2) ^ (-(8 : ℝ) / 2) := by
    ext x
    rw [poissonKernel_def, hdim, show (((3 : ℕ) : ℝ) + 1) / 2 = (2 : ℝ) by norm_num,
      show Real.Gamma 2 = 1 from by
        rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 1]
        norm_num,
      one_mul, mul_pow, mul_pow, ← Real.rpow_natCast (Real.pi ^ (-2 : ℝ)) 2,
      ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_natCast ((‖x‖ ^ 2 + t ^ 2) ^ (-2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity), add_comm (‖x‖ ^ 2) (t ^ 2)]
    congr 2 <;> norm_num
  rw [hpow]
  exact (TauCeti.integrable_rpow_neg_sq_add_norm_sq volume ht.ne'
    (r := (8 : ℝ)) (by rw [hdim]; norm_num : (finrank ℝ E : ℝ) < 8)).const_mul _

/-- Exact `L^2` norm of `poissonKernel t` when `finrank ℝ E = 3`:
`‖P_t‖_2 = (2 √2 π t^{3/2})⁻¹`. -/
theorem eLpNorm_two_poissonKernel_fin_three (hdim : finrank ℝ E = 3) {t : ℝ} (ht : 0 < t) :
    (eLpNorm (poissonKernel t : E → ℝ) 2 volume).toReal =
      (2 * Real.sqrt 2 * Real.pi * t ^ (3 / 2 : ℝ))⁻¹ := by
  have hmem := memLp_two_poissonKernel_fin_three hdim ht
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [show (2 : ℝ≥0∞).toReal = 2 from rfl]
  have hint_nn : 0 ≤ ∫ x : E, ‖poissonKernel t x‖ ^ (2 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]
  have heq : (fun x : E ↦ ‖poissonKernel t x‖ ^ (2 : ℝ)) = fun x : E ↦ (poissonKernel t x) ^ 2 := by
    ext x; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [heq, integral_sq_poissonKernel_fin_three hdim ht,
    show (2 : ℝ)⁻¹ = 1 / 2 from (one_div 2).symm, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  have h8 : Real.sqrt (8 * Real.pi ^ 2 * t ^ 3) = 2 * Real.sqrt 2 * Real.pi * t ^ (3 / 2 : ℝ) := by
    have h8eq : 8 * Real.pi ^ 2 * t ^ 3 = (2 * Real.pi * t ^ (3 / 2 : ℝ)) ^ 2 * 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (t ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul ht.le]
      norm_num; ring
    rw [h8eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [h8]

end L2NormFinThree

end MeasureTheory
