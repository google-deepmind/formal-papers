module

public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
public import TauCeti.Analysis.Fourier.L2Multiplier.L1
public import TauCeti.Analysis.Fourier.L2Multiplier.Operator
public import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.PDE.HeatKernel.Derivatives
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
public import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
public import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Heat Resolvent Kernels, `L¹` Bounds, and Space-Time Fourier Multipliers

For `λ > 0` and directions `v, w ∈ E`, this module defines the causal heat resolvent kernel
`G_λ(x, t) = 1_{t > 0} e^{-λ t} K_t(x)`, its gradient and Hessian kernels, and time-truncated
Hessian kernels `K_{v,w,λ,ε}(x, t) = 1_{t > ε} K_{v,w,λ}(x, t)`. It establishes:
1. Measurability and `L¹` bounds for `G_λ`, `∇ G_λ`, and `K_{v,w,λ,ε}`.
2. Space-time Fourier transforms of `G_λ` and `K_{v,w,λ,ε}`.
3. The `L²` Fourier multiplier operator `heatResolventHessOpL2`, strong `L²` approximation by
   truncated convolutions, and preservation of real-valued functions.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set TauCeti Real
open scoped ComplexInnerProductSpace Convolution ContDiff ENNReal FourierTransform
  NNReal RealInnerProductSpace SchwartzMap Topology

/-! ### Heat resolvent kernels and `L¹` bounds -/

section Kernels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Causal heat resolvent kernel `G_λ(x, t) = 1_{t > 0} e^{-λ t} K_t(x)`. -/
def heatResolventKernel (lam : ℝ) (p : E × ℝ) : ℝ :=
  if 0 < p.2 then Real.exp (-lam * p.2) * heatKernel p.2 p.1 else 0

/-- Causal heat resolvent directional gradient kernel `1_{t > 0} e^{-λ t} D K_t(x) v`. -/
def heatResolventGradKernel (lam : ℝ) (v : E) (p : E × ℝ) : ℝ :=
  if 0 < p.2 then Real.exp (-lam * p.2) * fderiv ℝ (heatKernel p.2) p.1 v else 0

/-- Causal heat resolvent spatial Hessian kernel `1_{t > 0} e^{-λ t} D² K_t(x)(v, w)`. -/
def heatResolventHessKernel (lam : ℝ) (v w : E) (p : E × ℝ) : ℝ :=
  if 0 < p.2 then
    Real.exp (-lam * p.2) * iteratedFDeriv ℝ 2 (heatKernel p.2) p.1 ![v, w]
  else 0

/-- Time-truncated Hessian kernel `1_{t > ε} e^{-λ t} D² K_t(x)(v, w)`. -/
def heatResolventHessKernelTrunc (lam eps : ℝ) (v w : E) (p : E × ℝ) : ℝ :=
  if eps < p.2 then
    Real.exp (-lam * p.2) * iteratedFDeriv ℝ 2 (heatKernel p.2) p.1 ![v, w]
  else 0

theorem heatResolventKernel_nonneg (lam : ℝ) (p : E × ℝ) :
    0 ≤ heatResolventKernel lam p := by
  unfold heatResolventKernel
  split_ifs with h
  · exact mul_nonneg (Real.exp_pos _).le (heatKernel_pos h _).le
  · exact le_rfl


@[simp]
theorem heatResolventKernel_apply (lam : ℝ) (p : E × ℝ) :
    heatResolventKernel lam p =
      if 0 < p.2 then Real.exp (-lam * p.2) * heatKernel p.2 p.1 else 0 := by rfl

@[simp]
theorem heatResolventGradKernel_apply (lam : ℝ) (v : E) (p : E × ℝ) :
    heatResolventGradKernel lam v p =
      if 0 < p.2 then Real.exp (-lam * p.2) * fderiv ℝ (heatKernel p.2) p.1 v else 0 := by rfl

@[simp]
theorem heatResolventHessKernel_apply (lam : ℝ) (v w : E) (p : E × ℝ) :
    heatResolventHessKernel lam v w p =
      if 0 < p.2 then
        Real.exp (-lam * p.2) * iteratedFDeriv ℝ 2 (heatKernel p.2) p.1 ![v, w]
      else 0 := by rfl

@[simp]
theorem heatResolventHessKernelTrunc_apply (lam eps : ℝ) (v w : E) (p : E × ℝ) :
    heatResolventHessKernelTrunc lam eps v w p =
      if eps < p.2 then
        Real.exp (-lam * p.2) * iteratedFDeriv ℝ 2 (heatKernel p.2) p.1 ![v, w]
      else 0 := by rfl

/-- Joint continuity of `(x, t) ↦ iteratedFDeriv ℝ m (heatKernel t) x` on `E × (0, ∞)`. -/
private lemma continuousOn_iteratedFDeriv_heatKernel (m : ℕ) :
    ContinuousOn (fun p : E × ℝ => iteratedFDeriv ℝ m (heatKernel p.2) p.1)
      {p : E × ℝ | 0 < p.2} := by
  have hscale : ∀ p ∈ {p : E × ℝ | 0 < p.2},
      iteratedFDeriv ℝ m (heatKernel p.2) p.1 =
        p.2 ^ (-(Module.finrank ℝ E + m : ℝ) / 2) •
          iteratedFDeriv ℝ m (heatKernel 1) (p.2 ^ (-1 / 2 : ℝ) • p.1) :=
    fun p hp => iteratedFDeriv_heatKernel_eq_rpow_smul hp.le m p.1
  refine ContinuousOn.congr ?_ hscale
  have hpos : ∀ p ∈ {p : E × ℝ | 0 < p.2}, p.2 ≠ 0 := fun _ hp => ne_of_gt hp
  have h1 : ContinuousOn (fun p : E × ℝ => p.2 ^ (-(Module.finrank ℝ E + m : ℝ) / 2))
      {p : E × ℝ | 0 < p.2} :=
    continuous_snd.continuousOn.rpow_const fun p hp => Or.inl (hpos p hp)
  have h2 : ContinuousOn (fun p : E × ℝ => p.2 ^ (-1 / 2 : ℝ) • p.1)
      {p : E × ℝ | 0 < p.2} :=
    (continuous_snd.continuousOn.rpow_const fun p hp => Or.inl (hpos p hp)).smul
      continuous_fst.continuousOn
  have h3 : Continuous (iteratedFDeriv ℝ m (heatKernel 1 : E → ℝ)) :=
    (contDiff_heatKernel (E := E) (k := ⊤) 1).continuous_iteratedFDeriv le_top
  exact h1.smul (h3.comp_continuousOn h2)

theorem measurable_heatResolventKernel [MeasurableSpace E]
    [BorelSpace E] (lam : ℝ) : Measurable (heatResolventKernel (E := E) lam) := by
  have hs : MeasurableSet {p : E × ℝ | 0 < p.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  have hexp : Continuous (fun p : E × ℝ => Real.exp (-lam * p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_snd)
  have hc : ContinuousOn (fun p : E × ℝ => Real.exp (-lam * p.2) * heatKernel p.2 p.1)
      {p : E × ℝ | 0 < p.2} := by
    have hK : ContinuousOn (fun p : E × ℝ => heatKernel p.2 p.1) {p : E × ℝ | 0 < p.2} := by
      refine ContinuousOn.congr (f := fun p : E × ℝ =>
          (4 * π * p.2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖p.1‖ ^ 2 / (4 * p.2))) ?_ (fun p _ => heatKernel_apply p.2 p.1)
      refine (ContinuousOn.rpow_const (continuous_const.mul continuous_snd).continuousOn
        fun p (hp : 0 < p.2) =>
          Or.inl (ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) hp))).mul ?_
      refine Real.continuous_exp.comp_continuousOn ?_
      exact (((continuous_norm.comp continuous_fst).pow 2).neg.continuousOn.div
        (continuous_const.mul continuous_snd).continuousOn
        fun p (hp : 0 < p.2) => ne_of_gt (mul_pos (by norm_num) hp))
    exact hexp.continuousOn.mul hK
  have heq : heatResolventKernel (E := E) lam =
      Set.piecewise {p : E × ℝ | 0 < p.2}
        (fun p : E × ℝ => Real.exp (-lam * p.2) * heatKernel p.2 p.1) 0 := by
    ext p; simp [heatResolventKernel, Set.piecewise]
  rw [heq]
  exact hc.measurable_piecewise continuousOn_const hs

theorem measurable_heatResolventGradKernel [MeasurableSpace E] [BorelSpace E] (lam : ℝ) (v : E) :
    Measurable (heatResolventGradKernel (E := E) lam v) := by
  have hs : MeasurableSet {p : E × ℝ | 0 < p.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  have h1 : ContinuousOn (fun p : E × ℝ =>
      Real.exp (-lam * p.2) * (iteratedFDeriv ℝ 1 (heatKernel p.2) p.1 ![v]))
      {p : E × ℝ | 0 < p.2} :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ ![v]).continuous.comp_continuousOn
        (continuousOn_iteratedFDeriv_heatKernel 1))
  have heq : heatResolventGradKernel lam v =
      Set.piecewise {p : E × ℝ | 0 < p.2}
        (fun p : E × ℝ =>
          Real.exp (-lam * p.2) * (iteratedFDeriv ℝ 1 (heatKernel p.2) p.1 ![v])) 0 := by
    ext p
    simp [heatResolventGradKernel, Set.piecewise, iteratedFDeriv_one_apply]
  rw [heq]
  exact h1.measurable_piecewise continuousOn_const hs

theorem measurable_heatResolventHessKernel [MeasurableSpace E] [BorelSpace E] (lam : ℝ) (v w : E) :
    Measurable (heatResolventHessKernel (E := E) lam v w) := by
  have hs : MeasurableSet {p : E × ℝ | 0 < p.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  have h1 : ContinuousOn (fun p : E × ℝ =>
      Real.exp (-lam * p.2) * (iteratedFDeriv ℝ 2 (heatKernel p.2) p.1 ![v, w]))
      {p : E × ℝ | 0 < p.2} :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
        ![v, w]).continuous.comp_continuousOn (continuousOn_iteratedFDeriv_heatKernel 2))
  have heq : heatResolventHessKernel lam v w =
      Set.piecewise {p : E × ℝ | 0 < p.2}
        (fun p : E × ℝ => Real.exp (-lam * p.2) *
          (iteratedFDeriv ℝ 2 (heatKernel p.2) p.1 ![v, w])) 0 := by
    ext p; simp [heatResolventHessKernel, Set.piecewise]
  rw [heq]
  exact h1.measurable_piecewise continuousOn_const hs

theorem measurable_heatResolventHessKernelTrunc [MeasurableSpace E] [BorelSpace E] (lam : ℝ)
    {eps : ℝ} (heps : 0 ≤ eps) (v w : E) :
    Measurable (heatResolventHessKernelTrunc (E := E) lam eps v w) := by
  have hs : MeasurableSet {p : E × ℝ | eps < p.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  have heq : heatResolventHessKernelTrunc lam eps v w =
      Set.indicator {p : E × ℝ | eps < p.2} (heatResolventHessKernel lam v w) := by
    ext p
    simp only [heatResolventHessKernelTrunc, heatResolventHessKernel, Set.indicator,
      Set.mem_ofPred]
    split_ifs with h1 h2
    · rfl
    · exact absurd (heps.trans_lt h1) h2
    · rfl
  rw [heq]
  exact (measurable_heatResolventHessKernel lam v w).indicator hs

/-- The causal heat resolvent kernel is integrable on `E × ℝ` with `L¹` norm `λ⁻¹`. -/
theorem integrable_heatResolventKernel [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {lam : ℝ} (hlam : 0 < lam) :
    Integrable (heatResolventKernel (E := E) lam) (volume : Measure (E × ℝ)) := by
  rw [Measure.volume_eq_prod, integrable_prod_iff'
    (measurable_heatResolventKernel lam).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
  · unfold heatResolventKernel
    by_cases ht : 0 < t
    · simp only [ht, ↓reduceIte]
      exact (integrable_heatKernel ht).const_mul _
    · simp only [ht, ↓reduceIte]; exact integrable_zero _ _ _
  · have heq : (fun t : ℝ => ∫ x : E, ‖heatResolventKernel lam (x, t)‖) =
        Set.indicator (Ioi 0) (fun t => Real.exp (-lam * t)) := by
      ext t
      by_cases ht : 0 < t
      · simp only [heatResolventKernel, ht, ↓reduceIte, Set.indicator_of_mem (mem_Ioi.mpr ht)]
        have hpos : ∀ x : E, ‖Real.exp (-lam * t) * heatKernel t x‖ =
            Real.exp (-lam * t) * heatKernel t x :=
          fun x => Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (heatKernel_pos ht x).le)
        simp_rw [hpos, integral_const_mul, integral_heatKernel ht, mul_one]
      · simp [heatResolventKernel, ht]
    rw [heq, integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0

theorem integral_heatResolventKernel [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {lam : ℝ} (hlam : 0 < lam) :
    ∫ p : E × ℝ, heatResolventKernel lam p = lam⁻¹ := by
  rw [Measure.volume_eq_prod, integral_prod_symm _ (integrable_heatResolventKernel hlam)]
  have heq : (fun t : ℝ => ∫ x : E, heatResolventKernel lam (x, t)) =
      Set.indicator (Ioi 0) (fun t => Real.exp (-lam * t)) := by
    ext t
    by_cases ht : 0 < t
    · simp [heatResolventKernel, ht, integral_const_mul, integral_heatKernel ht]
    · simp [heatResolventKernel, ht]
  rw [heq, integral_indicator measurableSet_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
  simp

theorem integral_norm_heatResolventKernel [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {lam : ℝ} (hlam : 0 < lam) :
    ∫ p : E × ℝ, ‖heatResolventKernel lam p‖ = lam⁻¹ := by
  simp_rw [Real.norm_of_nonneg (heatResolventKernel_nonneg lam _)]
  exact integral_heatResolventKernel (E := E) hlam

private lemma integrableOn_exp_mul_rpow_neg_half {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ)) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ))
      (Ioo 0 (lam⁻¹)) := by
    have hrpow : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioo 0 (lam⁻¹)) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff (inv_pos.mpr hlam)]; norm_num
    refine hrpow.mono' ?_ ?_
    · refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ?_).aestronglyMeasurable measurableSet_Ioo
      exact continuous_id.continuousOn.rpow_const fun t ht => Or.inl (ne_of_gt ht.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (rpow_nonneg ht.1.le _))]
      exact mul_le_of_le_one_left (rpow_nonneg ht.1.le _)
        (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ))
      (Ici (lam⁻¹)) := by
    have hexp : IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * (lam⁻¹) ^ (-1 / 2 : ℝ))
        (Ici (lam⁻¹)) :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) (lam⁻¹)).congr_set_ae
        Ioi_ae_eq_Ici.symm).mul_const _
    refine hexp.mono' ?_ ?_
    · refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ?_).aestronglyMeasurable measurableSet_Ici
      exact continuous_id.continuousOn.rpow_const fun t ht =>
        Or.inl (ne_of_gt ((inv_pos.mpr hlam).trans_le ht))
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht0 : 0 < t := (inv_pos.mpr hlam).trans_le ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (rpow_nonneg ht0.le _))]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos (inv_pos.mpr hlam) ht (by norm_num)) (Real.exp_pos _).le
  have hunion : Ioi (0 : ℝ) = Ioo 0 (lam⁻¹) ∪ Ici (lam⁻¹) := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro ht
      by_cases h : t < lam⁻¹
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (le_of_not_gt h)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact (inv_pos.mpr hlam).trans_le ht
  rw [hunion]
  exact h1.union h2

private lemma integral_exp_mul_rpow_neg_half_le {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ) ≤
      3 * lam ^ (-1 / 2 : ℝ) := by
  have hunion : Ioi (0 : ℝ) = Ioo 0 (lam⁻¹) ∪ Ici (lam⁻¹) := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro ht
      by_cases h : t < lam⁻¹
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (le_of_not_gt h)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact (inv_pos.mpr hlam).trans_le ht
  have hint := integrableOn_exp_mul_rpow_neg_half hlam
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ))
      (Ioo 0 (lam⁻¹)) := hint.mono_set (by rw [hunion]; exact subset_union_left)
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ))
      (Ici (lam⁻¹)) := hint.mono_set (by rw [hunion]; exact subset_union_right)
  have hdisj : Disjoint (Ioo 0 (lam⁻¹)) (Ici (lam⁻¹)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht2 ht1.2
  rw [hunion, setIntegral_union hdisj measurableSet_Ici h1 h2]
  have hb1 : ∫ t in Ioo 0 (lam⁻¹), Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ) ≤
      2 * lam ^ (-1 / 2 : ℝ) := by
    have hrpow : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioo 0 (lam⁻¹)) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff (inv_pos.mpr hlam)]; norm_num
    calc ∫ t in Ioo 0 (lam⁻¹), Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ)
        ≤ ∫ t in Ioo 0 (lam⁻¹), t ^ (-1 / 2 : ℝ) := by
          refine setIntegral_mono_on h1 hrpow measurableSet_Ioo fun t ht => ?_
          exact mul_le_of_le_one_left (rpow_nonneg ht.1.le _)
            (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
      _ = ∫ t in (0 : ℝ)..(lam⁻¹), t ^ (-1 / 2 : ℝ) := by
          rw [intervalIntegral.integral_of_le (inv_pos.mpr hlam).le,
            integral_Ioc_eq_integral_Ioo]
      _ = 2 * lam ^ (-1 / 2 : ℝ) := by
          rw [integral_rpow (Or.inl (by norm_num))]
          rw [zero_rpow (by norm_num), sub_zero, inv_rpow hlam.le]
          have : (lam ^ (1 / 2 : ℝ))⁻¹ = lam ^ (-1 / 2 : ℝ) := by
            rw [← rpow_neg hlam.le]; congr 1; ring
          norm_num [this]; ring
  have hb2 : ∫ t in Ici (lam⁻¹), Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ) ≤
      lam ^ (-1 / 2 : ℝ) := by
    have hexp : IntegrableOn (fun t : ℝ => Real.exp (-lam * t) * (lam⁻¹) ^ (-1 / 2 : ℝ))
        (Ici (lam⁻¹)) :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) (lam⁻¹)).congr_set_ae
        Ioi_ae_eq_Ici.symm).mul_const _
    calc ∫ t in Ici (lam⁻¹), Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ)
        ≤ ∫ t in Ici (lam⁻¹), Real.exp (-lam * t) * (lam⁻¹) ^ (-1 / 2 : ℝ) := by
          refine setIntegral_mono_on h2 hexp measurableSet_Ici fun t ht => ?_
          exact mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos (inv_pos.mpr hlam) ht (by norm_num)) (Real.exp_pos _).le
      _ = (∫ t in Ioi (lam⁻¹), Real.exp (-lam * t)) * (lam⁻¹) ^ (-1 / 2 : ℝ) := by
          rw [integral_Ici_eq_integral_Ioi, integral_mul_const]
      _ = (Real.exp (-1) / lam) * lam ^ (1 / 2 : ℝ) := by
          rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) (lam⁻¹), inv_rpow hlam.le]
          have hneg : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
          rw [hneg, rpow_neg hlam.le, inv_inv]
          have hmul : -lam * lam⁻¹ = -1 := by field_simp
          rw [hmul]; ring
      _ ≤ (1 / lam) * lam ^ (1 / 2 : ℝ) := by
          gcongr
          exact Real.exp_le_one_iff.mpr (by norm_num)
      _ = lam ^ (-1 / 2 : ℝ) := by
          rw [one_div, ← rpow_neg_one lam, ← rpow_add hlam]
          congr 1; ring
  linarith

/-- The causal heat resolvent gradient kernel is integrable on `E × ℝ` with
`L¹` norm `O(‖v‖ λ^{-1/2})` uniformly in `λ > 0`. -/
theorem exists_integral_norm_heatResolventGradKernel_le [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ C > 0, ∀ {lam : ℝ}, 0 < lam → ∀ v : E,
      Integrable (heatResolventGradKernel lam v) (volume : Measure (E × ℝ)) ∧
      ∫ p : E × ℝ, ‖heatResolventGradKernel lam v p‖ ≤
        C * ‖v‖ * lam ^ (-1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  set C := max C₁ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨3 * C, by positivity, fun {lam} hlam v => ?_⟩
  have hslice : ∀ t : ℝ, 0 < t →
      ∫ x : E, ‖heatResolventGradKernel lam v (x, t)‖ ≤
        C * ‖v‖ * (Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ)) := by
    intro t ht
    have hpt : ∀ x : E, ‖heatResolventGradKernel lam v (x, t)‖ ≤
        Real.exp (-lam * t) * ‖v‖ * ‖iteratedFDeriv ℝ 1 (heatKernel t) x‖ := by
      intro x
      simp only [heatResolventGradKernel, ht, ↓reduceIte, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hfd : ‖fderiv ℝ (heatKernel t) x v‖ ≤
          ‖iteratedFDeriv ℝ 1 (heatKernel t) x‖ * ‖v‖ := by
        rw [norm_iteratedFDeriv_one]
        exact ContinuousLinearMap.le_opNorm _ _
      calc Real.exp (-lam * t) * ‖fderiv ℝ (heatKernel t) x v‖
          ≤ Real.exp (-lam * t) * (‖iteratedFDeriv ℝ 1 (heatKernel t) x‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left hfd (Real.exp_pos _).le
        _ = Real.exp (-lam * t) * ‖v‖ * ‖iteratedFDeriv ℝ 1 (heatKernel t) x‖ := by ring
    have hintx : Integrable (fun x : E =>
        Real.exp (-lam * t) * ‖v‖ * ‖iteratedFDeriv ℝ 1 (heatKernel t) x‖) :=
      (integrable_iteratedFDeriv_heatKernel ht 1).norm.const_mul _
    calc ∫ x : E, ‖heatResolventGradKernel lam v (x, t)‖
        ≤ ∫ x : E, Real.exp (-lam * t) * ‖v‖ *
            ‖iteratedFDeriv ℝ 1 (heatKernel t) x‖ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hintx
            (Eventually.of_forall hpt)
      _ = Real.exp (-lam * t) * ‖v‖ * ∫ x : E, ‖iteratedFDeriv ℝ 1 (heatKernel t) x‖ :=
          integral_const_mul _ _
      _ ≤ Real.exp (-lam * t) * ‖v‖ * (C * t ^ (-1 / 2 : ℝ)) := by
          gcongr
          simpa using (hC₁ t ht).trans
            (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity))
      _ = C * ‖v‖ * (Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ)) := by ring
  have hint_prod : Integrable (heatResolventGradKernel lam v) (volume : Measure (E × ℝ)) := by
    rw [Measure.volume_eq_prod, integrable_prod_iff'
      (measurable_heatResolventGradKernel lam v).aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
    · by_cases ht : 0 < t
      · refine ((integrable_iteratedFDeriv_heatKernel ht 1).norm.const_mul
          (Real.exp (-lam * t) * ‖v‖)).mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact ((measurable_heatResolventGradKernel lam v).comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        · simp only [heatResolventGradKernel, ht, ↓reduceIte, norm_mul,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          have := ContinuousLinearMap.le_opNorm (fderiv ℝ (heatKernel t) x) v
          rw [← norm_iteratedFDeriv_one] at this
          nlinarith [Real.exp_pos (-lam * t)]
      · simp only [heatResolventGradKernel, ht, ↓reduceIte]; exact integrable_zero _ _ _
    · have hdom : Integrable (Set.indicator (Ioi (0 : ℝ))
          (fun t => C * ‖v‖ * (Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ)))) :=
        (integrable_indicator_iff measurableSet_Ioi).mpr
          ((integrableOn_exp_mul_rpow_neg_half hlam).const_mul (C * ‖v‖))
      refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
      · exact ((measurable_heatResolventGradKernel
          lam v).norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        by_cases ht : 0 < t
        · rw [Set.indicator_of_mem (mem_Ioi.mpr ht)]
          exact hslice t ht
        · simp [heatResolventGradKernel, ht]
  refine ⟨hint_prod, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint_prod.norm]
  have hdom : Integrable (Set.indicator (Ioi (0 : ℝ))
      (fun t => C * ‖v‖ * (Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ)))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_rpow_neg_half hlam).const_mul (C * ‖v‖))
  calc ∫ t : ℝ, ∫ x : E, ‖heatResolventGradKernel lam v (x, t)‖
      ≤ ∫ t : ℝ, Set.indicator (Ioi (0 : ℝ))
          (fun t => C * ‖v‖ * (Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ))) t := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
          integral_nonneg fun _ => norm_nonneg _) hdom (Eventually.of_forall fun t => ?_)
        by_cases ht : 0 < t
        · rw [Set.indicator_of_mem (mem_Ioi.mpr ht)]; exact hslice t ht
        · simp [heatResolventGradKernel, ht]
    _ = C * ‖v‖ * ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * t ^ (-1 / 2 : ℝ) := by
        rw [integral_indicator measurableSet_Ioi, integral_const_mul]
    _ ≤ C * ‖v‖ * (3 * lam ^ (-1 / 2 : ℝ)) := by
        gcongr; exact integral_exp_mul_rpow_neg_half_le hlam
    _ = 3 * C * ‖v‖ * lam ^ (-1 / 2 : ℝ) := by ring

/-- The time-truncated Hessian kernel `K_{v,w,λ,ε}` is integrable on `E × ℝ` for
`ε > 0`, `λ > 0`. -/
theorem integrable_heatResolventHessKernelTrunc [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (v w : E) :
    Integrable (heatResolventHessKernelTrunc lam eps v w) (volume : Measure (E × ℝ)) := by
  obtain ⟨C₂, hC₂⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 2
  set C := max C₂ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Measure.volume_eq_prod, integrable_prod_iff'
    (measurable_heatResolventHessKernelTrunc lam heps.le v w).aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
  · by_cases ht : eps < t
    · have ht0 : 0 < t := heps.trans ht
      refine ((integrable_iteratedFDeriv_heatKernel ht0 2).norm.const_mul
        (Real.exp (-lam * t) * (‖v‖ * ‖w‖))).mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact ((measurable_heatResolventHessKernelTrunc lam heps.le v w).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      · simp only [heatResolventHessKernelTrunc, ht, ↓reduceIte, norm_mul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have hle := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ 2 (heatKernel t) x) ![v, w]
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
        calc Real.exp (-lam * t) * ‖iteratedFDeriv ℝ 2 (heatKernel t) x ![v, w]‖
            ≤ Real.exp (-lam * t) *
                (‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ * (‖v‖ * ‖w‖)) :=
              mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
          _ = Real.exp (-lam * t) * (‖v‖ * ‖w‖) *
                ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ := by ring
    · simp only [heatResolventHessKernelTrunc, ht, ↓reduceIte]; exact integrable_zero _ _ _
  · have hdom : Integrable (Set.indicator (Ioi eps)
        (fun t => C * (‖v‖ * ‖w‖) * eps⁻¹ * Real.exp (-lam * t))) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) eps).const_mul _)
    refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((measurable_heatResolventHessKernelTrunc
        lam heps.le v w).norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      by_cases ht : eps < t
      · have ht0 : 0 < t := heps.trans ht
        rw [Set.indicator_of_mem (mem_Ioi.mpr ht)]
        have hpt : ∀ x : E, ‖heatResolventHessKernelTrunc lam eps v w (x, t)‖ ≤
            Real.exp (-lam * t) * (‖v‖ * ‖w‖) *
              ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ := by
          intro x
          simp only [heatResolventHessKernelTrunc, ht, ↓reduceIte, norm_mul,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          have hle := ContinuousMultilinearMap.le_opNorm
            (iteratedFDeriv ℝ 2 (heatKernel t) x) ![v, w]
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
          nlinarith [Real.exp_pos (-lam * t)]
        calc ∫ x : E, ‖heatResolventHessKernelTrunc lam eps v w (x, t)‖
            ≤ ∫ x : E, Real.exp (-lam * t) * (‖v‖ * ‖w‖) *
                ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ :=
              integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                ((integrable_iteratedFDeriv_heatKernel ht0 2).norm.const_mul _)
                (Eventually.of_forall hpt)
          _ = Real.exp (-lam * t) * (‖v‖ * ‖w‖) *
                ∫ x : E, ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ :=
              integral_const_mul _ _
          _ ≤ Real.exp (-lam * t) * (‖v‖ * ‖w‖) * (C * t⁻¹) := by
              gcongr
              have hC2' : ∫ x : E, ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ ≤
                  C * t ^ (-(2 : ℕ) / 2 : ℝ) :=
                (hC₂ t ht0).trans
                  (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) (by positivity))
              have hexp : (-(2 : ℕ) / 2 : ℝ) = -1 := by norm_num
              rw [hexp, rpow_neg_one] at hC2'
              exact hC2'
          _ ≤ Real.exp (-lam * t) * (‖v‖ * ‖w‖) * (C * eps⁻¹) := by
              gcongr
          _ = C * (‖v‖ * ‖w‖) * eps⁻¹ * Real.exp (-lam * t) := by ring
      · simp [heatResolventHessKernelTrunc, ht]

end Kernels

/-! ### Space-time Fourier transforms and `L²` Fourier multiplier representation -/

section FourierMultiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The heat kernel at time `t > 0` as a complex-valued Schwartz function. -/
private def heatKernelSchwartz {t : ℝ} (ht : 0 < t) : 𝓢(E, ℂ) where
  toFun x := (heatKernel t x : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp (contDiff_heatKernel (E := E) t)
  decay' k n := by
    obtain ⟨C, hC0, hC⟩ :=
      exists_one_add_norm_pow_mul_norm_iteratedFDeriv_heatKernel_le (E := E) ht n k
    refine ⟨C * (4 * π * (2 * t)) ^ (-(Module.finrank ℝ E : ℝ) / 2), fun x => ?_⟩
    have hfd : ‖iteratedFDeriv ℝ n (fun y : E => (heatKernel t y : ℂ)) x‖ ≤
        ‖iteratedFDeriv ℝ n (heatKernel t) x‖ := by
      have heq : (fun y : E => (heatKernel t y : ℂ)) = Complex.ofRealCLM ∘ heatKernel t := rfl
      rw [heq, Complex.ofRealCLM.iteratedFDeriv_comp_left
        (contDiff_heatKernel (E := E) (k := ⊤) t).contDiffAt (by exact_mod_cast le_top)]
      have hnorm : ‖Complex.ofRealCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by simp
      calc ‖Complex.ofRealCLM.compContinuousMultilinearMap
              (iteratedFDeriv ℝ n (heatKernel t) x)‖
          ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ n (heatKernel t) x‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ n (heatKernel t) x‖ :=
            mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ n (heatKernel t) x‖ := one_mul _
    have hpow : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y : E => (heatKernel t y : ℂ)) x‖
        ≤ (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n (heatKernel t) x‖ :=
          mul_le_mul hpow hfd (norm_nonneg _) (by positivity)
      _ ≤ C * heatKernel (2 * t) x := hC x
      _ ≤ C * (4 * π * (2 * t)) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (heatKernel_le (by positivity) x) hC0.le

/-- Fourier transform of the spatial Hessian `x ↦ D² K_t(x)(v, w)`. -/
theorem fourier_iteratedFDeriv_two_heatKernel {t : ℝ} (ht : 0 < t) (v w ξ : E) :
    𝓕 (fun x : E => (iteratedFDeriv ℝ 2 (heatKernel t) x ![v, w] : ℂ)) ξ =
      ((-(2 * π) ^ 2 * (⟪ξ, v⟫ * ⟪ξ, w⟫) : ℝ) : ℂ) *
        (Real.exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := by
  let u : 𝓢(E, ℂ) := heatKernelSchwartz ht
  have h1 : ∀ x : E, (LineDeriv.lineDerivOp w u : 𝓢(E, ℂ)) x =
      (fderiv ℝ (heatKernel t) x w : ℂ) := fun x => by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hd : DifferentiableAt ℝ (heatKernel t) x :=
      (contDiff_heatKernel (E := E) (k := ⊤) t).differentiable (by simp) x
    have hf := (Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ heatKernel t) x w = _
    rw [hf, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have h2 : ∀ x : E, (LineDeriv.lineDerivOp v (LineDeriv.lineDerivOp w u) : 𝓢(E, ℂ)) x =
      (iteratedFDeriv ℝ 2 (heatKernel t) x ![v, w] : ℂ) := fun x => by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hfun : (⇑(LineDeriv.lineDerivOp w u : 𝓢(E, ℂ)) : E → ℂ) =
        Complex.ofRealCLM ∘ (fun y => fderiv ℝ (heatKernel t) y w) := funext h1
    rw [hfun]
    have hd : DifferentiableAt ℝ (fun y : E => fderiv ℝ (heatKernel t) y w) x :=
      ((contDiff_heatKernel (E := E) (k := ⊤) t).fderiv_right (m := 1) le_top).differentiable
        one_ne_zero x |>.clm_apply (differentiableAt_const w)
    have hf := (Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    rw [hf, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      fderiv_clm_apply_const_apply
        (((contDiff_heatKernel (E := E) (k := ⊤) t).fderiv_right (m := 1) le_top).differentiable
          one_ne_zero x),
      iteratedFDeriv_two_apply]
    simp
  have hF : 𝓕 (fun x : E => (iteratedFDeriv ℝ 2 (heatKernel t) x ![v, w] : ℂ)) ξ =
      𝓕 (LineDeriv.lineDerivOp v (LineDeriv.lineDerivOp w u) : 𝓢(E, ℂ)) ξ := by
    have hfun : (fun x : E => (iteratedFDeriv ℝ 2 (heatKernel t) x ![v, w] : ℂ)) =
        ⇑(LineDeriv.lineDerivOp v (LineDeriv.lineDerivOp w u) : 𝓢(E, ℂ)) :=
      funext fun x => (h2 x).symm
    rw [hfun, ← SchwartzMap.fourier_coe]
  rw [hF, SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply, SchwartzMap.fourier_coe]
  have hu : 𝓕 (⇑u) ξ = (Real.exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) :=
    fourier_heatKernel ht ξ
  rw [hu, Complex.real_smul]

/-- Helper: space-time Fourier integral of an integrable function on `E × ℝ` splits into
time integral of spatial Fourier transform. -/
private lemma fourier_withLp_eq_integral_time {f : E × ℝ → ℂ}
    (hf : Integrable f (volume : Measure (E × ℝ))) (ξ : WithLp 2 (E × ℝ)) :
    𝓕 (fun z : WithLp 2 (E × ℝ) => f (WithLp.ofLp z)) ξ =
      ∫ t : ℝ, Complex.exp (-(2 * π * Complex.I * (t * (WithLp.ofLp ξ).2))) *
        𝓕 (fun x : E => f (x, t)) (WithLp.ofLp ξ).1 := by
  rw [Real.fourier_eq]
  have hmp := WithLp.volume_preserving_ofLp (U := E) (V := ℝ)
  have hmeas : MeasurableEmbedding (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) :=
    (WithLp.homeomorphProd 2 E ℝ).toMeasurableEquiv.measurableEmbedding
  have h1 : ∫ z : WithLp 2 (E × ℝ), 𝐞 (-⟪z, ξ⟫) • f (WithLp.ofLp z) =
      ∫ p : E × ℝ,
        𝐞 (-(⟪p.1, (WithLp.ofLp ξ).1⟫ + p.2 * (WithLp.ofLp ξ).2)) • f p := by
    rw [← hmp.integral_comp hmeas]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [WithLp.prod_inner_apply, mul_comm]
  rw [h1]
  have hint : Integrable (fun p : E × ℝ =>
      𝐞 (-(⟪p.1, (WithLp.ofLp ξ).1⟫ + p.2 * (WithLp.ofLp ξ).2)) • f p)
      (volume : Measure (E × ℝ)) := by
    refine hf.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((Real.continuous_fourierChar.comp
        ((continuous_fst.inner continuous_const).add
          (continuous_snd.mul continuous_const)).neg).aestronglyMeasurable.smul
        hf.aestronglyMeasurable)
    · rw [Circle.norm_smul]
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hsplit : ∀ x : E,
      𝐞 (-(⟪x, (WithLp.ofLp ξ).1⟫ + t * (WithLp.ofLp ξ).2)) • f (x, t) =
      Complex.exp (-(2 * π * Complex.I * (t * (WithLp.ofLp ξ).2))) *
        (𝐞 (-⟪x, (WithLp.ofLp ξ).1⟫) • f (x, t)) := fun x => by
    rw [neg_add, AddChar.map_add_eq_mul, mul_comm, mul_smul, Circle.smul_def,
      Real.fourierChar_apply, smul_eq_mul]
    congr 2; push_cast; ring
  simp_rw [hsplit, integral_const_mul, Real.fourier_eq]

/-- Space-time Fourier transform of the causal heat resolvent kernel `G_λ`. -/
theorem fourier_heatResolventKernel {lam : ℝ} (hlam : 0 < lam) (ξ : WithLp 2 (E × ℝ)) :
    𝓕 (fun z : WithLp 2 (E × ℝ) => (heatResolventKernel lam (WithLp.ofLp z) : ℂ)) ξ =
      ((lam + 4 * π ^ 2 * ‖(WithLp.ofLp ξ).1‖ ^ 2 : ℝ) +
        (2 * π * (WithLp.ofLp ξ).2 : ℝ) * Complex.I)⁻¹ := by
  have hf : Integrable (fun p : E × ℝ => (heatResolventKernel lam p : ℂ))
      (volume : Measure (E × ℝ)) :=
    (integrable_heatResolventKernel hlam).ofReal
  rw [fourier_withLp_eq_integral_time hf ξ]
  set a : ℂ := -(((lam + 4 * π ^ 2 * ‖(WithLp.ofLp ξ).1‖ ^ 2 : ℝ) : ℂ) +
    ((2 * π * (WithLp.ofLp ξ).2 : ℝ) : ℂ) * Complex.I)
  have ha_re : a.re < 0 := by
    simp only [a, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    have hnn : 0 ≤ 4 * π ^ 2 * ‖(WithLp.ofLp ξ).1‖ ^ 2 := by positivity
    linarith
  have hslice : (fun t : ℝ =>
      Complex.exp (-(2 * π * Complex.I * (t * (WithLp.ofLp ξ).2))) *
        𝓕 (fun x : E => (heatResolventKernel lam (x, t) : ℂ)) (WithLp.ofLp ξ).1) =
      Set.indicator (Ioi (0 : ℝ)) (fun t => Complex.exp (a * t)) := by
    ext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (mem_Ioi.mpr ht)]
      have hfx : (fun x : E => (heatResolventKernel lam (x, t) : ℂ)) =
          fun x => (Real.exp (-lam * t) : ℂ) • (heatKernel t x : ℂ) := by
        ext x; simp [heatResolventKernel, ht]
      rw [hfx, Real.fourier_eq]
      simp_rw [smul_comm _ ((Real.exp (-lam * t) : ℝ) : ℂ), integral_smul, ← Real.fourier_eq,
        fourier_heatKernel ht, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp only [a]; push_cast; ring
    · rw [Set.indicator_of_notMem (show t ∉ Ioi 0 from ht)]
      have hfx : (fun x : E => (heatResolventKernel lam (x, t) : ℂ)) = 0 := by
        ext x; simp [heatResolventKernel, ht]
      rw [hfx, Real.fourier_eq]
      simp only [Pi.zero_apply, smul_zero, integral_zero, mul_zero]
  rw [hslice, integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi ha_re 0]
  simp only [a, Complex.ofReal_zero, mul_zero, Complex.exp_zero, div_neg, neg_div, neg_neg, one_div]

/-- The space-time Fourier symbol of `∂_v ∂_w (∂_t + λ - Δ)^{-1}`:
`m_{v,w,λ}(ξ, τ) = -(2π)² ⟪ξ, v⟫ ⟪ξ, w⟫ / (λ + 4π² ‖ξ‖² + 2π i τ)`. -/
def heatResolventHessSymbol (lam : ℝ) (v w : E) (z : WithLp 2 (E × ℝ)) : ℂ :=
  ((-(2 * π) ^ 2 * (⟪(WithLp.ofLp z).1, v⟫ * ⟪(WithLp.ofLp z).1, w⟫) : ℝ) : ℂ) /
    (((lam + 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2 : ℝ) : ℂ) +
      ((2 * π * (WithLp.ofLp z).2 : ℝ) : ℂ) * Complex.I)

/-- Truncated symbol `e^{-ε (λ + 4π² ‖ξ‖² + 2π i τ)} m_{v,w,λ}(ξ, τ)`. -/
def heatResolventHessSymbolTrunc (lam eps : ℝ) (v w : E) (z : WithLp 2 (E × ℝ)) : ℂ :=
  Complex.exp (-(eps : ℂ) * (((lam + 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2 : ℝ) : ℂ) +
      ((2 * π * (WithLp.ofLp z).2 : ℝ) : ℂ) * Complex.I)) *
    heatResolventHessSymbol lam v w z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem heatResolventHessSymbol_apply (lam : ℝ) (v w : E) (z : WithLp 2 (E × ℝ)) :
    heatResolventHessSymbol lam v w z =
      ((-(2 * π) ^ 2 * (⟪(WithLp.ofLp z).1, v⟫ * ⟪(WithLp.ofLp z).1, w⟫) : ℝ) : ℂ) /
        (((lam + 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2 : ℝ) : ℂ) +
          ((2 * π * (WithLp.ofLp z).2 : ℝ) : ℂ) * Complex.I) := by rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem heatResolventHessSymbolTrunc_apply (lam eps : ℝ) (v w : E) (z : WithLp 2 (E × ℝ)) :
    heatResolventHessSymbolTrunc lam eps v w z =
      Complex.exp (-(eps : ℂ) *
        (((lam + 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2 : ℝ) : ℂ) +
          ((2 * π * (WithLp.ofLp z).2 : ℝ) : ℂ) * Complex.I)) *
      heatResolventHessSymbol lam v w z := by rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_heatResolventHessSymbol_le {lam : ℝ} (hlam : 0 < lam) (v w : E)
    (z : WithLp 2 (E × ℝ)) :
    ‖heatResolventHessSymbol lam v w z‖ ≤ ‖v‖ * ‖w‖ := by
  unfold heatResolventHessSymbol
  set d : ℂ := ((lam + 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2 : ℝ) : ℂ) +
      ((2 * π * (WithLp.ofLp z).2 : ℝ) : ℂ) * Complex.I
  have hd_re : d.re = lam + 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2 := by
    simp only [d, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  have hd_pos : 0 < lam + 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2 := by positivity
  have hd_ge : 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2 ≤ ‖d‖ := by
    calc 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2
        ≤ lam + 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2 := by linarith
      _ = |d.re| := by rw [hd_re, abs_of_pos hd_pos]
      _ ≤ ‖d‖ := Complex.abs_re_le_norm d
  have hd_norm_pos : 0 < ‖d‖ := lt_of_lt_of_le hd_pos
    (by rw [← abs_of_pos hd_pos, ← hd_re]; exact Complex.abs_re_le_norm d)
  rw [norm_div, div_le_iff₀ hd_norm_pos, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (sq_nonneg _), abs_mul]
  calc (2 * π) ^ 2 * (|⟪(WithLp.ofLp z).1, v⟫| * |⟪(WithLp.ofLp z).1, w⟫|)
      ≤ (2 * π) ^ 2 *
          ((‖(WithLp.ofLp z).1‖ * ‖v‖) * (‖(WithLp.ofLp z).1‖ * ‖w‖)) := by
        gcongr <;> exact abs_real_inner_le_norm _ _
    _ = ‖v‖ * ‖w‖ * (4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2) := by ring
    _ ≤ ‖v‖ * ‖w‖ * ‖d‖ := by gcongr

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_heatResolventHessSymbolTrunc_le {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 ≤ eps)
    (v w : E) (z : WithLp 2 (E × ℝ)) :
    ‖heatResolventHessSymbolTrunc lam eps v w z‖ ≤ ‖v‖ * ‖w‖ := by
  unfold heatResolventHessSymbolTrunc
  rw [norm_mul, Complex.norm_exp]
  have hre : (-(eps : ℂ) * (((lam + 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2 : ℝ) : ℂ) +
      ((2 * π * (WithLp.ofLp z).2 : ℝ) : ℂ) * Complex.I)).re =
      -eps * (lam + 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2) := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.add_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_im,
      neg_zero, zero_mul]
  rw [hre]
  have hexp : Real.exp (-eps * (lam + 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 < lam + 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2 := by positivity
      nlinarith)
  exact (mul_le_of_le_one_left (norm_nonneg _) hexp).trans
    (norm_heatResolventHessSymbol_le hlam v w z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_heatResolventHessSymbol {lam : ℝ} (hlam : 0 < lam) (v w : E) :
    Continuous (heatResolventHessSymbol lam v w) := by
  unfold heatResolventHessSymbol
  have hof : Continuous (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) :=
    WithLp.prod_continuous_ofLp 2 _ _
  refine Continuous.div ?_ ?_ fun z => ?_
  · exact Complex.continuous_ofReal.comp
      (continuous_const.mul
        (((continuous_fst.comp hof).inner continuous_const).mul
          ((continuous_fst.comp hof).inner continuous_const)))
  · exact (Complex.continuous_ofReal.comp
        (continuous_const.add
          (continuous_const.mul ((continuous_norm.comp (continuous_fst.comp hof)).pow 2)))).add
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_snd.comp hof))).mul continuous_const)
  · intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
    have hnn : 0 ≤ 4 * π ^ 2 * ‖(WithLp.ofLp z).1‖ ^ 2 := by positivity
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_heatResolventHessSymbolTrunc {lam eps : ℝ} (hlam : 0 < lam) (v w : E) :
    Continuous (heatResolventHessSymbolTrunc lam eps v w) := by
  unfold heatResolventHessSymbolTrunc
  have hof : Continuous (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) :=
    WithLp.prod_continuous_ofLp 2 _ _
  refine (Complex.continuous_exp.comp (continuous_const.mul ?_)).mul
    (continuous_heatResolventHessSymbol hlam v w)
  exact (Complex.continuous_ofReal.comp
        (continuous_const.add
          (continuous_const.mul ((continuous_norm.comp (continuous_fst.comp hof)).pow 2)))).add
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_snd.comp hof))).mul continuous_const)

/-- Space-time Fourier transform of the time-truncated Hessian kernel `K_{v,w,λ,ε}`. -/
theorem fourier_heatResolventHessKernelTrunc {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps)
    (v w : E) (ξ : WithLp 2 (E × ℝ)) :
    𝓕 (fun z : WithLp 2 (E × ℝ) =>
        (heatResolventHessKernelTrunc lam eps v w (WithLp.ofLp z) : ℂ)) ξ =
      heatResolventHessSymbolTrunc lam eps v w ξ := by
  have hf : Integrable (fun p : E × ℝ => (heatResolventHessKernelTrunc lam eps v w p : ℂ))
      (volume : Measure (E × ℝ)) :=
    (integrable_heatResolventHessKernelTrunc hlam heps v w).ofReal
  rw [fourier_withLp_eq_integral_time hf ξ]
  set a : ℂ := -(((lam + 4 * π ^ 2 * ‖(WithLp.ofLp ξ).1‖ ^ 2 : ℝ) : ℂ) +
    ((2 * π * (WithLp.ofLp ξ).2 : ℝ) : ℂ) * Complex.I)
  set num : ℂ :=
    ((-(2 * π) ^ 2 * (⟪(WithLp.ofLp ξ).1, v⟫ * ⟪(WithLp.ofLp ξ).1, w⟫) : ℝ) : ℂ)
  have ha_re : a.re < 0 := by
    simp only [a, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    have hnn : 0 ≤ 4 * π ^ 2 * ‖(WithLp.ofLp ξ).1‖ ^ 2 := by positivity
    linarith
  have hslice : (fun t : ℝ =>
      Complex.exp (-(2 * π * Complex.I * (t * (WithLp.ofLp ξ).2))) *
        𝓕 (fun x : E => (heatResolventHessKernelTrunc lam eps v w (x, t) : ℂ))
          (WithLp.ofLp ξ).1) =
      Set.indicator (Ioi eps) (fun t => num * Complex.exp (a * t)) := by
    ext t
    by_cases ht : eps < t
    · have ht0 : 0 < t := heps.trans ht
      rw [Set.indicator_of_mem (mem_Ioi.mpr ht)]
      have hfx : (fun x : E => (heatResolventHessKernelTrunc lam eps v w (x, t) : ℂ)) =
          fun x => (Real.exp (-lam * t) : ℂ) •
            (iteratedFDeriv ℝ 2 (heatKernel t) x ![v, w] : ℂ) := by
        ext x; simp [heatResolventHessKernelTrunc, ht]
      rw [hfx, Real.fourier_eq]
      simp_rw [smul_comm _ ((Real.exp (-lam * t) : ℝ) : ℂ), integral_smul, ← Real.fourier_eq,
        fourier_iteratedFDeriv_two_heatKernel ht0, smul_eq_mul]
      have hexp : Complex.exp (-(2 * π * Complex.I * (t * (WithLp.ofLp ξ).2))) *
          ((Real.exp (-lam * t) : ℂ) *
            (num * (Real.exp (-(4 * π ^ 2 * t * ‖(WithLp.ofLp ξ).1‖ ^ 2)) : ℂ))) =
          num * Complex.exp (a * t) := by
        rw [Complex.ofReal_exp, Complex.ofReal_exp]
        have h1 : Complex.exp (-(2 * π * Complex.I * (t * (WithLp.ofLp ξ).2))) *
            (Complex.exp ((-lam * t : ℝ) : ℂ) *
              (num * Complex.exp ((-(4 * π ^ 2 * t *
                ‖(WithLp.ofLp ξ).1‖ ^ 2) : ℝ) : ℂ))) =
            num * (Complex.exp (-(2 * π * Complex.I * (t * (WithLp.ofLp ξ).2))) *
              Complex.exp ((-lam * t : ℝ) : ℂ) *
              Complex.exp ((-(4 * π ^ 2 * t *
                ‖(WithLp.ofLp ξ).1‖ ^ 2) : ℝ) : ℂ)) := by ring
        rw [h1, ← Complex.exp_add, ← Complex.exp_add]
        congr 2; simp only [a]; push_cast; ring
      exact hexp
    · rw [Set.indicator_of_notMem (show t ∉ Ioi eps from ht)]
      have hfx : (fun x : E => (heatResolventHessKernelTrunc lam eps v w (x, t) : ℂ)) = 0 := by
        ext x; simp [heatResolventHessKernelTrunc, ht]
      rw [hfx, Real.fourier_eq]
      simp only [Pi.zero_apply, smul_zero, integral_zero, mul_zero]
  rw [hslice, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_exp_mul_complex_Ioi ha_re eps]
  unfold heatResolventHessSymbolTrunc heatResolventHessSymbol
  simp only [a, num]
  rw [div_neg, neg_div, neg_neg]
  have harg : -(((lam + 4 * π ^ 2 * ‖(WithLp.ofLp ξ).1‖ ^ 2 : ℝ) : ℂ) +
      ((2 * π * (WithLp.ofLp ξ).2 : ℝ) : ℂ) * Complex.I) * (eps : ℂ) =
      -(eps : ℂ) * (((lam + 4 * π ^ 2 * ‖(WithLp.ofLp ξ).1‖ ^ 2 : ℝ) : ℂ) +
      ((2 * π * (WithLp.ofLp ξ).2 : ℝ) : ℂ) * Complex.I) := by ring
  rw [harg]; ring

/-- Any real `L¹` convolution operator on `L²(Z, ℂ)` equals the `L²` Fourier multiplier
with symbol `𝓕 k`. -/
theorem convolutionLp_eq_fourierMultiplierCLM {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {k : Z → ℝ} (hk : Integrable k (volume : Measure Z))
    {m : Lp ℂ ∞ (volume : Measure Z)}
    (hm : m =ᵐ[volume] 𝓕 (fun z : Z => (k z : ℂ))) :
    convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top k (volume : Measure Z) =
      (Lp.fourierMultiplierCLM ℂ m).restrictScalars ℝ := by
  ext1 f
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := Z) (F := ℂ) (p := 2) (μ := volume)
      ENNReal.ofNat_ne_top) f ?_ fun φ => ?_
  · exact isClosed_eq
      (convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top k (volume : Measure Z)).continuous
      ((Lp.fourierMultiplierCLM ℂ m).restrictScalars ℝ).continuous
  · change convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top k volume (φ.toLp 2) =
      Lp.fourierMultiplierCLM ℂ m (φ.toLp 2)
    refine (Lp.fourierTransformₗᵢ Z ℂ).injective ?_
    change 𝓕 (convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top k volume (φ.toLp 2)) =
      𝓕 (Lp.fourierMultiplierCLM ℂ m (φ.toLp 2))
    rw [Lp.fourier_fourierMultiplierCLM]
    have hconv_ae : (convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top k volume
        (φ.toLp 2) : Z → ℂ) =ᵐ[volume]
        (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ⇑φ) := by
      have := convolutionLp_ae_eq_convolution (F := ℂ) (p := 2) ENNReal.ofNat_ne_top hk
        (φ.memLp 2 two_ne_zero)
      simpa [SchwartzMap.toLp_of_ne_zero φ two_ne_zero] using this
    have hconv_eq : (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ⇑φ) =
        ((fun z => (k z : ℂ)) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume] ⇑φ) := by
      ext x
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, Complex.coe_smul]
    have hconv_L1 : Integrable (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ⇑φ) volume :=
      hk.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) φ.integrable
    have hconv_L2 : MemLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ⇑φ) 2 volume :=
      (Lp.memLp _).ae_eq hconv_ae
    have hclass : convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top k volume (φ.toLp 2) =
        hconv_L2.toLp (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ⇑φ) := by
      apply Lp.ext
      exact hconv_ae.trans hconv_L2.coeFn_toLp.symm
    rw [hclass]
    apply Lp.ext
    filter_upwards [hconv_L1.coeFn_fourier_toLp hconv_L2,
      Lp.coeFn_lpSMul (r := 2) m (𝓕 (φ.toLp 2)), hm,
      (𝓕 φ).coeFn_toLp (p := 2) two_ne_zero volume] with ξ h1 h2 h3 h4
    have hkC : Integrable (fun z : Z => (k z : ℂ)) (volume : Measure Z) :=
      Complex.ofRealCLM.integrable_comp hk
    rw [SchwartzMap.toLp_fourier_eq] at h2 ⊢
    rw [h1, h2, Pi.smul_apply', h3, h4, hconv_eq,
      Real.fourier_smul_convolution_eq hkC φ.integrable ξ, SchwartzMap.fourier_coe]

/-- The `L^∞` class of `heatResolventHessSymbol`. -/
def heatResolventHessSymbolLp {lam : ℝ} (hlam : 0 < lam) (v w : E) :
    Lp ℂ ∞ (volume : Measure (WithLp 2 (E × ℝ))) :=
  (memLp_top_of_bound (continuous_heatResolventHessSymbol hlam v w).aestronglyMeasurable
    (‖v‖ * ‖w‖) (Eventually.of_forall (norm_heatResolventHessSymbol_le hlam v w))).toLp _

/-- The `L^∞` class of `heatResolventHessSymbolTrunc`. -/
def heatResolventHessSymbolTruncLp {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 ≤ eps) (v w : E) :
    Lp ℂ ∞ (volume : Measure (WithLp 2 (E × ℝ))) :=
  (memLp_top_of_bound (continuous_heatResolventHessSymbolTrunc hlam v w).aestronglyMeasurable
    (‖v‖ * ‖w‖)
    (Eventually.of_forall (norm_heatResolventHessSymbolTrunc_le hlam heps v w))).toLp _

/-- The `L²` Fourier multiplier operator `∂_v ∂_w (∂_t + λ - Δ)^{-1}` on
`Lp ℂ 2 (volume : Measure (WithLp 2 (E × ℝ)))`. -/
def heatResolventHessOpL2 {lam : ℝ} (hlam : 0 < lam) (v w : E) :
    Lp ℂ 2 (volume : Measure (WithLp 2 (E × ℝ))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (E × ℝ))) :=
  Lp.fourierMultiplierCLM ℂ (heatResolventHessSymbolLp hlam v w)

theorem heatResolventHessOpL2_eq {lam : ℝ} (hlam : 0 < lam) (v w : E) :
    heatResolventHessOpL2 hlam v w =
      Lp.fourierMultiplierCLM ℂ (heatResolventHessSymbolLp hlam v w) := by rfl

theorem coeFn_heatResolventHessSymbolLp {lam : ℝ} (hlam : 0 < lam) (v w : E) :
    heatResolventHessSymbolLp hlam v w =ᵐ[volume] heatResolventHessSymbol lam v w :=
  (memLp_top_of_bound (continuous_heatResolventHessSymbol hlam v w).aestronglyMeasurable
    (‖v‖ * ‖w‖)
    (Eventually.of_forall (norm_heatResolventHessSymbol_le hlam v w))).coeFn_toLp

theorem coeFn_heatResolventHessSymbolTruncLp {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 ≤ eps)
    (v w : E) :
    heatResolventHessSymbolTruncLp hlam heps v w =ᵐ[volume]
      heatResolventHessSymbolTrunc lam eps v w :=
  (memLp_top_of_bound (continuous_heatResolventHessSymbolTrunc hlam v w).aestronglyMeasurable
    (‖v‖ * ‖w‖)
    (Eventually.of_forall (norm_heatResolventHessSymbolTrunc_le hlam heps v w))).coeFn_toLp

theorem norm_heatResolventHessOpL2_le {lam : ℝ} (hlam : 0 < lam) (v w : E) :
    ‖heatResolventHessOpL2 hlam v w‖ ≤ ‖v‖ * ‖w‖ := by
  refine (Lp.norm_fourierMultiplierCLM_le _).trans ?_
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [coeFn_heatResolventHessSymbolLp hlam v w] with z hz
  rw [hz]; exact norm_heatResolventHessSymbol_le hlam v w z

/-- Strong `L²` convergence of the truncated convolution operators to `heatResolventHessOpL2`. -/
theorem tendsto_convolutionLp_heatResolventHessKernelTrunc {lam : ℝ} (hlam : 0 < lam)
    (v w : E) (f : Lp ℂ 2 (volume : Measure (WithLp 2 (E × ℝ)))) :
    Tendsto (fun n : ℕ =>
      convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
        (fun z : WithLp 2 (E × ℝ) =>
          heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp z))
        (volume : Measure (WithLp 2 (E × ℝ))) f)
      atTop (𝓝 (heatResolventHessOpL2 hlam v w f)) := by
  have hnn : ∀ n : ℕ, (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  have heq : ∀ n : ℕ,
      convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
        (fun z : WithLp 2 (E × ℝ) =>
          heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp z))
        (volume : Measure (WithLp 2 (E × ℝ))) f =
      Lp.fourierMultiplierCLM ℂ
        (heatResolventHessSymbolTruncLp hlam (hnn n) v w) f := by
    intro n
    have hn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hk : Integrable (fun z : WithLp 2 (E × ℝ) =>
        heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp z))
        (volume : Measure (WithLp 2 (E × ℝ))) :=
      (WithLp.volume_preserving_ofLp (U := E) (V := ℝ)).integrable_comp_of_integrable
        (integrable_heatResolventHessKernelTrunc hlam hn v w)
    have hm : heatResolventHessSymbolTruncLp hlam (hnn n) v w =ᵐ[volume]
        𝓕 (fun z : WithLp 2 (E × ℝ) =>
          (heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp z) : ℂ)) := by
      filter_upwards [coeFn_heatResolventHessSymbolTruncLp hlam (hnn n) v w] with ξ hξ
      rw [hξ, fourier_heatResolventHessKernelTrunc hlam hn v w ξ]
    exact congrFun (congrArg DFunLike.coe (convolutionLp_eq_fourierMultiplierCLM hk hm)) f
  simp_rw [heq]
  refine Lp.tendsto_fourierMultiplierCLM_apply (C := ‖v‖ * ‖w‖)
    (Eventually.of_forall fun n => ?_) ?_ f
  · rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [coeFn_heatResolventHessSymbolTruncLp hlam (hnn n) v w] with z hz
    rw [hz]; exact norm_heatResolventHessSymbolTrunc_le hlam (hnn n) v w z
  · have hcoe : ∀ᵐ ξ ∂(volume : Measure (WithLp 2 (E × ℝ))), ∀ n : ℕ,
        heatResolventHessSymbolTruncLp hlam (hnn n) v w ξ =
          heatResolventHessSymbolTrunc lam ((n : ℝ) + 1)⁻¹ v w ξ :=
      ae_all_iff.mpr fun n =>
        coeFn_heatResolventHessSymbolTruncLp hlam (hnn n) v w
    filter_upwards [hcoe, coeFn_heatResolventHessSymbolLp hlam v w] with ξ hξn hξ0
    simp_rw [hξn, hξ0]
    unfold heatResolventHessSymbolTrunc
    have h0 : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hr
    have hexp : Tendsto (fun n : ℕ =>
        Complex.exp (-((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
          (((lam + 4 * π ^ 2 * ‖(WithLp.ofLp ξ).1‖ ^ 2 : ℝ) : ℂ) +
            ((2 * π * (WithLp.ofLp ξ).2 : ℝ) : ℂ) * Complex.I))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ =>
          -((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
            (((lam + 4 * π ^ 2 * ‖(WithLp.ofLp ξ).1‖ ^ 2 : ℝ) : ℂ) +
              ((2 * π * (WithLp.ofLp ξ).2 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
        simpa using (h0.neg.mul_const _)
      have h2 := (Complex.continuous_exp.tendsto 0).comp h1
      simpa only [Function.comp_def, Complex.exp_zero] using h2
    simpa using hexp.mul_const (heatResolventHessSymbol lam v w ξ)

/-- `heatResolventHessOpL2` preserves real-valued functions: if `g ∈ L²(Z, ℝ)`, then
`Im (T (ofReal ∘ g)) = 0` in `L²(Z, ℝ)`. -/
theorem im_heatResolventHessOpL2_ofReal {lam : ℝ} (hlam : 0 < lam) (v w : E)
    (g : Lp ℝ 2 (volume : Measure (WithLp 2 (E × ℝ)))) :
    Complex.imCLM.compLpL 2 (volume : Measure (WithLp 2 (E × ℝ)))
      (heatResolventHessOpL2 hlam v w
        (Complex.ofRealCLM.compLpL 2 (volume : Measure (WithLp 2 (E × ℝ))) g)) = 0 := by
  set Z := WithLp 2 (E × ℝ)
  set gC : Lp ℂ 2 (volume : Measure Z) := Complex.ofRealCLM.compLpL 2 volume g
  have hlim := ((Complex.imCLM.compLpL 2 (volume : Measure Z)).continuous.tendsto _).comp
    (tendsto_convolutionLp_heatResolventHessKernelTrunc hlam v w gC)
  have hzero : ∀ n : ℕ,
      Complex.imCLM.compLpL 2 (volume : Measure Z)
        (convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
          (fun z : Z => heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp z))
          (volume : Measure Z) gC) = 0 := by
    intro n
    have hn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hk : Integrable (fun z : Z =>
        heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp z))
        (volume : Measure Z) :=
      (WithLp.volume_preserving_ofLp (U := E) (V := ℝ)).integrable_comp_of_integrable
        (integrable_heatResolventHessKernelTrunc hlam hn v w)
    apply Lp.ext
    have hconv := convolutionLp_ae_eq_convolution (F := ℂ) (p := 2) ENNReal.ofNat_ne_top hk
      (Lp.memLp gC)
    rw [Lp.toLp_coeFn] at hconv
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) Complex.imCLM _, hconv,
      Lp.coeFn_zero ℝ 2 (volume : Measure Z)] with z h1 h2 h3
    rw [h1, h2, h3, Pi.zero_apply]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, Complex.imCLM_apply]
    have hcongr : (fun y : Z =>
        heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp y) • gC (z - y))
        =ᵐ[volume] fun y : Z =>
          ((heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp y) *
            g (z - y) : ℝ) : ℂ) := by
      have hgC := ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM g
      have hmp := Measure.measurePreserving_sub_left (volume : Measure Z) z
      have hshift := hmp.quasiMeasurePreserving.ae_eq_comp hgC
      filter_upwards [hshift] with y hy
      simp only [Function.comp_apply, Complex.ofRealCLM_apply] at hy
      rw [show gC (z - y) = ((g (z - y) : ℝ) : ℂ) from hy,
        Complex.real_smul, Complex.ofReal_mul]
    rw [integral_congr_ae hcongr, integral_complex_ofReal, Complex.ofReal_im]
  have hconst : Tendsto ((Complex.imCLM.compLpL 2 (volume : Measure Z)) ∘ fun n : ℕ =>
      convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
        (fun z : Z => heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp z))
        (volume : Measure Z) gC) atTop (𝓝 0) := by
    have heq : ((Complex.imCLM.compLpL 2 (volume : Measure Z)) ∘ fun n : ℕ =>
        convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
          (fun z : Z => heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp z))
          (volume : Measure Z) gC) = fun _ => 0 := funext hzero
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hconst

end FourierMultiplier

end TauCeti.PDE
