module

public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.Density
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel

import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Estimates
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Planar Fock–Carleson Measures, Local Oscillation, and Bessel/Interpolating Geometry

Fock–Carleson measures on `ℂ` for the Bargmann–Fock space `Complex.BargmannFockSpace α`, local
holomorphic sub-mean-value and Schwarz oscillation bounds against `Complex.gaussianPlanarMeasure α`,
the three-way characterization of planar Fock–Carleson measures via Berezin transforms and uniform
closed-disk mass bounds, the four-way characterization of Bessel coherent-state families, uniform
Gaussian tail decay, and automatic uniform discreteness and Riesz equivalence for interpolating sets
in `BargmannFockSpace α`.

## Main declarations

- Fock–Carleson measures (`Complex`): `IsFockCarlesonMeasure`, `isFockCarlesonMeasure_volume`,
  `not_isFockCarlesonMeasure_top_smul_dirac`, `isFockCarlesonMeasure_tfae`.
- Local sub-mean-value & oscillation bounds (`Complex`):
  `integrableOn_norm_sq_ball_gaussianPlanarMeasure`, `norm_sq_mul_exp_le_setIntegral_ball`,
  `norm_sq_mul_exp_le_oscillation_ball`.
- Bessel characterization, Gaussian tail decay & interpolating separation (`Complex`):
  `isBesselFamily_fockNormKernel_tfae`, `summable_exp_neg_mul_sq_tail`,
  `tsum_exp_neg_mul_sq_tail_le`, `one_lt_of_isInterpolatingSet_bargmannFock`,
  `sqrt_log_pos_of_isInterpolatingSet_bargmannFock`,
  `sqrt_log_le_norm_sub_of_isInterpolatingSet_bargmannFock`,
  `sqrt_log_le_dist_of_isInterpolatingSet_bargmannFock`,
  `isUniformlyDiscrete_of_isInterpolatingSet_bargmannFock`,
  `exists_isBesselFamily_of_isInterpolatingSet_bargmannFock`,
  `exists_isInterpolatingSet_bargmannFock_iff_exists_isRieszSequence`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate

namespace Complex

/-! ### 1. Fock–Carleson Measures and Non-Vacuity Witnesses -/

section DefsAndWitnesses

/-- A Borel measure `ν` on `ℂ` is a Fock–Carleson measure for `BargmannFockSpace α` if there exists
`C ≥ 0` such that `∫⁻ z, ofReal (‖f z‖ ^ 2 * exp (-α * ‖z‖ ^ 2)) ∂ν ≤ ofReal (C * ‖f‖ ^ 2)` for
every `f : BargmannFockSpace α`. -/
def IsFockCarlesonMeasure (α : ℝ) [Fact (0 < α)] (ν : Measure ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : BargmannFockSpace α,
    (∫⁻ z : ℂ, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) ∂ν) ≤
      ENNReal.ofReal (C * ‖f‖ ^ 2)

/-- Definitional equation for `Complex.IsFockCarlesonMeasure`. -/
theorem isFockCarlesonMeasure_def (α : ℝ) [Fact (0 < α)] (ν : Measure ℂ) :
    IsFockCarlesonMeasure α ν = (∃ C : ℝ, 0 ≤ C ∧ ∀ f : BargmannFockSpace α,
      (∫⁻ z : ℂ, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) ∂ν) ≤
        ENNReal.ofReal (C * ‖f‖ ^ 2)) := by rfl

/-- Characterization of `Complex.IsFockCarlesonMeasure`. -/
@[simp, grind =] theorem isFockCarlesonMeasure_iff {α : ℝ} [Fact (0 < α)] {ν : Measure ℂ} :
    IsFockCarlesonMeasure α ν ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ f : BargmannFockSpace α,
      (∫⁻ z : ℂ, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) ∂ν) ≤
        ENNReal.ofReal (C * ‖f‖ ^ 2) := by rfl

/-- Positive witness: planar Lebesgue `volume` on `ℂ` is a Fock–Carleson measure for
`BargmannFockSpace α` with sharp constant `π / α`. -/
theorem isFockCarlesonMeasure_volume (α : ℝ) [hα : Fact (0 < α)] :
    IsFockCarlesonMeasure α (volume : Measure ℂ) := by
  have hpos : 0 < α := hα.out
  refine ⟨π / α, by positivity, fun f ↦ ?_⟩
  have hint_g : Integrable (fun z : ℂ ↦ ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) • ‖f z‖ ^ 2) volume :=
    (integrable_gaussianPlanarMeasure_iff hpos.le).mp f.integrable_norm_sq
  have heq : (fun z : ℂ ↦ ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) =
      fun z : ℂ ↦ (π / α) * (((α / π) * Real.exp (-α * ‖z‖ ^ 2)) • ‖f z‖ ^ 2) := by
    ext z; rw [smul_eq_mul]; field_simp [hpos.ne', Real.pi_pos.ne']
  have hint : Integrable (fun z : ℂ ↦ ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) volume := by
    rw [heq]; exact hint_g.const_mul (π / α)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
    heq, integral_const_mul, ← integral_gaussianPlanarMeasure hpos.le, ← f.norm_sq_eq_integral]

/-- Negative witness: `(⊤ : ℝ≥0∞) • Measure.dirac 0` is not a Fock–Carleson measure for
`BargmannFockSpace α`. -/
theorem not_isFockCarlesonMeasure_top_smul_dirac (α : ℝ) [Fact (0 < α)] :
    ¬ IsFockCarlesonMeasure α ((⊤ : ℝ≥0∞) • Measure.dirac 0) := by
  rintro ⟨C, _, hf⟩
  have hle := hf (fockNormKernel α 0)
  have hm : Measurable (fun z : ℂ ↦
      ENNReal.ofReal (‖fockNormKernel α 0 z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))) := by
    have hcont := (fockNormKernel α 0).continuous
    fun_prop
  have hval : ENNReal.ofReal (‖fockNormKernel α 0 0‖ ^ 2 * Real.exp (-α * ‖(0 : ℂ)‖ ^ 2)) = 1 := by
    simp [fockNormKernel_apply]
  rw [lintegral_smul_measure, lintegral_dirac' 0 hm, hval, smul_eq_mul, mul_one] at hle
  exact ENNReal.ofReal_ne_top (top_unique hle)

end DefsAndWitnesses

/-! ### 2. Bargmann–Seip Local Sub-Mean-Value and Oscillation Estimates -/

section LocalSubmeanAndOscillation

/-- Continuity on compact disks guarantees `IntegrableOn (fun ζ ↦ ‖f ζ‖ ^ 2) (ball z r) μ_α` for any
entire function `f : ℂ → ℂ` and `α > 0`. -/
theorem integrableOn_norm_sq_ball_gaussianPlanarMeasure {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (z : ℂ) (r : ℝ) :
    IntegrableOn (fun ζ : ℂ ↦ ‖f ζ‖ ^ 2) (Metric.ball z r) (gaussianPlanarMeasure α) := by
  have : IsProbabilityMeasure (gaussianPlanarMeasure α) := ⟨gaussianPlanarMeasure_univ hα⟩
  have hcont : Continuous (fun ζ : ℂ ↦ ‖f ζ‖ ^ 2) := (hf.continuous.norm).pow 2
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
    ball_subset_closedBall

private lemma volume_real_ball_complex {r : ℝ} (hr : 0 < r) (z : ℂ) :
    volume.real (ball z r) = π * r ^ 2 := by
  rw [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]

private lemma entire_norm_zero_sq_le_setIntegral_ball {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {r : ℝ} (hr : 0 < r) :
    ‖g 0‖ ^ 2 ≤ (π * r ^ 2)⁻¹ * ∫ η in ball (0 : ℂ) r, ‖g η‖ ^ 2 := by
  let U : Opens ℂ := ⊤
  have hball : closedBall (0 : ℂ) r ⊆ (U : Set ℂ) := subset_univ _
  have hmv := TauCeti.HolomorphicFunctions.norm_le_ball_integral
    (U := U) hg.differentiableOn hr hball
  rw [volume_real_ball_complex hr 0] at hmv
  set V : ℝ := π * r ^ 2
  have hV : 0 < V := by positivity
  set I₁ : ℝ := ∫ η in ball (0 : ℂ) r, ‖g η‖
  set I₂ : ℝ := ∫ η in ball (0 : ℂ) r, ‖g η‖ ^ 2
  set c : ℝ := V⁻¹ * I₁
  have hint1 : IntegrableOn (fun η : ℂ ↦ ‖g η‖) (ball 0 r) volume :=
    ((hg.continuous.norm).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hint2 : IntegrableOn (fun η : ℂ ↦ ‖g η‖ ^ 2) (ball 0 r) volume :=
    (((hg.continuous.norm).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hintc : IntegrableOn (fun _ : ℂ ↦ c ^ 2) (ball 0 r) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hnonneg : 0 ≤ ∫ η in ball (0 : ℂ) r, (‖g η‖ - c) ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hexp : (∫ η in ball (0 : ℂ) r, (‖g η‖ - c) ^ 2) = I₂ - V⁻¹ * I₁ ^ 2 := by
    have hfun : (fun η : ℂ ↦ (‖g η‖ - c) ^ 2) =
        fun η : ℂ ↦ (‖g η‖ ^ 2 - (2 * c) * ‖g η‖) + c ^ 2 := by ext η; ring
    have hsub_int : IntegrableOn (fun η : ℂ ↦ ‖g η‖ ^ 2 - (2 * c) * ‖g η‖) (ball 0 r) volume :=
      hint2.sub (hint1.const_mul (2 * c))
    rw [hfun, integral_add hsub_int hintc,
      integral_sub hint2 (hint1.const_mul (2 * c)), integral_const_mul, setIntegral_const,
      smul_eq_mul, volume_real_ball_complex hr 0]
    dsimp only [c, V, I₁, I₂]
    field_simp [hV.ne']
    ring
  have hcs : c ^ 2 ≤ V⁻¹ * I₂ := by
    have h1 : V⁻¹ * I₁ ^ 2 ≤ I₂ := by linarith
    calc c ^ 2 = V⁻¹ * (V⁻¹ * I₁ ^ 2) := by dsimp only [c]; ring
      _ ≤ V⁻¹ * I₂ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hV.le)
  exact (pow_le_pow_left₀ (norm_nonneg _) hmv 2).trans hcs

private lemma setIntegral_ball_zero_add_right {F : ℂ → ℝ} (z : ℂ) (r : ℝ) :
    (∫ η in ball (0 : ℂ) r, F (η + z)) = ∫ ζ in ball z r, F ζ := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_right_eq_self ((ball z r).indicator F) z]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only
  by_cases hη : η ∈ ball (0 : ℂ) r
  · have hηz : η + z ∈ ball z r := by simpa [mem_ball, dist_eq_norm] using hη
    rw [indicator_of_mem hη, indicator_of_mem hηz]
  · have hηz : η + z ∉ ball z r := by simpa [mem_ball, dist_eq_norm] using hη
    rw [indicator_of_notMem hη, indicator_of_notMem hηz]

private lemma setIntegral_ball_gaussianPlanarMeasure_eq {α : ℝ} (hα : 0 < α) (F : ℂ → ℝ)
    (z : ℂ) (r : ℝ) :
    (∫ ζ in ball z r, F ζ ∂gaussianPlanarMeasure α) =
      ∫ ζ in ball z r, (α / π) * Real.exp (-α * ‖ζ‖ ^ 2) * F ζ := by
  rw [← integral_indicator measurableSet_ball, integral_gaussianPlanarMeasure hα.le,
    ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  by_cases hζ : ζ ∈ ball z r <;> simp [hζ, smul_eq_mul]

/-- **Gaussian-weighted local sub-mean-value bound**: for any entire `f : ℂ → ℂ`, `α > 0`, `z : ℂ`,
and `r > 0`, `‖f z‖² exp (-α ‖z‖²) ≤ (exp (α r²) / (α r²)) * ∫_{B(z, r)} ‖f‖² dμ_α`. -/
theorem norm_sq_mul_exp_le_setIntegral_ball {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) ≤
      (Real.exp (α * r ^ 2) / (α * r ^ 2)) *
        ∫ ζ in Metric.ball z r, ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α := by
  let g : ℂ → ℂ := fun η ↦ f (η + z) * Complex.exp (-(α : ℂ) * conj z * η)
  have hg : Differentiable ℂ g := by fun_prop
  have hg0 : g 0 = f z := by simp [g]
  have h0 := entire_norm_zero_sq_le_setIntegral_ball hg hr
  rw [hg0] at h0
  have hint_g : IntegrableOn (fun η : ℂ ↦ ‖g η‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) (ball 0 r) volume :=
    ((((hg.continuous.norm).pow 2).mul continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hint_rhs : IntegrableOn
      (fun η : ℂ ↦ Real.exp (α * r ^ 2) * (‖f (η + z)‖ ^ 2 * Real.exp (-α * ‖η + z‖ ^ 2)))
      (ball 0 r) volume := by
    have hcont : Continuous
        (fun η : ℂ ↦ Real.exp (α * r ^ 2) * (‖f (η + z)‖ ^ 2 * Real.exp (-α * ‖η + z‖ ^ 2))) := by
      have hfc := hf.continuous; fun_prop
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have hpoint : ∀ η ∈ ball (0 : ℂ) r,
      ‖g η‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) ≤
        Real.exp (α * r ^ 2) * (‖f (η + z)‖ ^ 2 * Real.exp (-α * ‖η + z‖ ^ 2)) := fun η hη ↦ by
    have hηr : ‖η‖ < r := by simpa [mem_ball_zero_iff] using hη
    have hη_sq : ‖η‖ ^ 2 ≤ r ^ 2 :=
      sq_le_sq.mpr (by rw [abs_norm, abs_of_pos hr]; exact hηr.le)
    dsimp only [g]
    rw [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_natCast_mul, Nat.cast_ofNat, mul_assoc,
      ← Real.exp_add, mul_left_comm (Real.exp (α * r ^ 2)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have hid : 2 * (-(α : ℂ) * conj z * η).re + -α * ‖z‖ ^ 2 =
        α * ‖η‖ ^ 2 + -α * ‖η + z‖ ^ 2 := by
      simp only [Complex.sq_norm, normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hid]; nlinarith
  calc ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)
      ≤ ((π * r ^ 2)⁻¹ * ∫ η in ball (0 : ℂ) r, ‖g η‖ ^ 2) * Real.exp (-α * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h0 (by positivity)
    _ = (π * r ^ 2)⁻¹ * ∫ η in ball (0 : ℂ) r, ‖g η‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) := by
        rw [mul_assoc, ← integral_mul_const]
    _ ≤ (π * r ^ 2)⁻¹ * ∫ η in ball (0 : ℂ) r,
          Real.exp (α * r ^ 2) * (‖f (η + z)‖ ^ 2 * Real.exp (-α * ‖η + z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_g hint_rhs measurableSet_ball hpoint)
          (by positivity)
    _ = (π * r ^ 2)⁻¹ * Real.exp (α * r ^ 2) *
          ∫ ζ in ball z r, ‖f ζ‖ ^ 2 * Real.exp (-α * ‖ζ‖ ^ 2) := by
        rw [integral_const_mul, ← mul_assoc,
          setIntegral_ball_zero_add_right (F := fun ζ ↦ ‖f ζ‖ ^ 2 * Real.exp (-α * ‖ζ‖ ^ 2))]
    _ = (Real.exp (α * r ^ 2) / (α * r ^ 2)) *
          ∫ ζ in ball z r, ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α := by
        rw [setIntegral_ball_gaussianPlanarMeasure_eq hα (fun ζ ↦ ‖f ζ‖ ^ 2) z r]
        have heq : (fun ζ : ℂ ↦ (α / π) * Real.exp (-α * ‖ζ‖ ^ 2) * ‖f ζ‖ ^ 2) =
            fun ζ : ℂ ↦ (α / π) * (‖f ζ‖ ^ 2 * Real.exp (-α * ‖ζ‖ ^ 2)) := by ext ζ; ring
        rw [heq, integral_const_mul, ← mul_assoc]
        congr 1; field_simp [hα.ne', hr.ne', Real.pi_pos.ne']

private lemma norm_sq_mul_exp_le_oscillation_ball_zero {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hεr : ε ≤ r)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ε) :
    ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) ≤
      2 * ‖f 0‖ ^ 2 +
        (8 * Real.exp (2 * α * r ^ 2) / (α * r ^ 4)) * ε ^ 2 *
          ∫ ζ in ball (0 : ℂ) (2 * r), ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α := by
  set I₀ : ℝ := ∫ ζ in ball (0 : ℂ) (2 * r), ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α
  have hI₀ : 0 ≤ I₀ := setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  set M : ℝ := (Real.exp (α * r ^ 2) / (√α * r)) * √I₀
  have hM_nonneg : 0 ≤ M := by positivity
  have hint_2r := integrableOn_norm_sq_ball_gaussianPlanarMeasure hα hf 0 (2 * r)
  have hdisk : ∀ η ∈ closedBall (0 : ℂ) r, ‖f η‖ ≤ M := fun η hη ↦ by
    have hη_norm : ‖η‖ ≤ r := by simpa [mem_closedBall_zero_iff] using hη
    have hη_sq : ‖η‖ ^ 2 ≤ r ^ 2 :=
      sq_le_sq.mpr (by rw [abs_norm, abs_of_pos hr]; exact hη_norm)
    have hsub : ball η r ⊆ ball (0 : ℂ) (2 * r) := fun ζ hζ ↦ by
      rw [mem_ball_zero_iff]
      have hζη : ‖ζ - η‖ < r := by simpa [mem_ball, dist_eq_norm] using hζ
      calc ‖ζ‖ ≤ ‖η‖ + ‖ζ - η‖ := norm_le_insert' ζ η
        _ < r + r := by linarith
        _ = 2 * r := by ring
    have hset : (∫ ζ in ball η r, ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α) ≤ I₀ :=
      setIntegral_mono_set hint_2r (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset
    have hexp_le : Real.exp (-α * r ^ 2) ≤ Real.exp (-α * ‖η‖ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 := (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg ‖f η‖)).trans
      ((norm_sq_mul_exp_le_setIntegral_ball hα hf η hr).trans
        (mul_le_mul_of_nonneg_left hset (by positivity)))
    have hsq : ‖f η‖ ^ 2 ≤ M ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (α * r ^ 2)).le
      have hlhs : Real.exp (α * r ^ 2) * (‖f η‖ ^ 2 * Real.exp (-α * r ^ 2)) = ‖f η‖ ^ 2 := by
        rw [mul_left_comm, ← Real.exp_add]; simp
      have hrhs : Real.exp (α * r ^ 2) * ((Real.exp (α * r ^ 2) / (α * r ^ 2)) * I₀) = M ^ 2 := by
        dsimp only [M]
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hI₀]
        field_simp [hα.ne', hr.ne']
      rwa [hlhs, hrhs] at hmul
    exact (sq_le_sq₀ (norm_nonneg _) hM_nonneg).mp hsq
  have hf0 : ‖f 0‖ ≤ M := hdisk 0 (mem_closedBall_self hr.le)
  have hmaps_cl : MapsTo f (closedBall (0 : ℂ) r) (closedBall (f 0) (2 * M)) := fun η hη ↦ by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖f η - f 0‖ ≤ ‖f η‖ + ‖f 0‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hdisk η hη) hf0
      _ = 2 * M := (two_mul M).symm
  have hz_norm : ‖z‖ ≤ ε := by simpa [mem_closedBall_zero_iff] using hz
  have hosc : ‖f z - f 0‖ ≤ (2 * M / r) * ε := by
    rcases lt_or_eq_of_le (hz_norm.trans hεr) with hlt | heq
    · have hz_ball : z ∈ ball (0 : ℂ) r := by simpa [mem_ball_zero_iff] using hlt
      have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf.differentiableOn
        (hmaps_cl.mono_left ball_subset_closedBall) hz_ball
      rw [dist_eq_norm, dist_zero_right] at hsch
      exact hsch.trans (mul_le_mul_of_nonneg_left hz_norm (by positivity))
    · have hε_eq : ε = r := le_antisymm hεr (heq ▸ hz_norm)
      have hz_cl : z ∈ closedBall (0 : ℂ) r := by simp [heq]
      have hcl : ‖f z - f 0‖ ≤ 2 * M := by simpa [mem_closedBall, dist_eq_norm] using hmaps_cl hz_cl
      simpa [hε_eq, div_mul_cancel₀ _ hr.ne'] using hcl
  have hexp_z : Real.exp (-α * ‖z‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖])
  have htri : ‖f z‖ ^ 2 ≤ 2 * ‖f 0‖ ^ 2 + 2 * ‖f z - f 0‖ ^ 2 := by
    have h1 : ‖f z‖ ≤ ‖f 0‖ + ‖f z - f 0‖ := by simpa using norm_add_le (f 0) (f z - f 0)
    have h2 : ‖f z‖ ^ 2 ≤ (‖f 0‖ + ‖f z - f 0‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖f 0‖ - ‖f z - f 0‖)]
  calc ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)
      ≤ ‖f z‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp_z (sq_nonneg _)
    _ ≤ 2 * ‖f 0‖ ^ 2 + 2 * ((2 * M / r) * ε) ^ 2 := by
        rw [mul_one]
        have hosc2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hosc 2) zero_le_two
        linarith
    _ = 2 * ‖f 0‖ ^ 2 + (8 * Real.exp (2 * α * r ^ 2) / (α * r ^ 4)) * ε ^ 2 * I₀ := by
        congr 1; dsimp only [M]
        rw [mul_pow, div_pow, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hα.le,
          Real.sq_sqrt hI₀, ← Real.exp_natCast_mul, Nat.cast_ofNat]
        have h2a : 2 * (α * r ^ 2) = 2 * α * r ^ 2 := by ring
        rw [h2a]; field_simp [hα.ne', hr.ne']; ring

/-- **Local weighted oscillation bound**: for any entire `f : ℂ → ℂ`, `α > 0`, `w : ℂ`, `r > 0`,
`0 < ε ≤ r`, and `z ∈ closedBall w ε`,
`‖f z‖² e^{-α ‖z‖²} ≤ 2 ‖f w‖² e^{-α ‖w‖²} + (8 e^{2α r²} / (α r⁴)) ε² ∫_{B(w, 2r)} ‖f‖² dμ_α`. -/
theorem norm_sq_mul_exp_le_oscillation_ball {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (w : ℂ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hεr : ε ≤ r)
    {z : ℂ} (hz : z ∈ Metric.closedBall w ε) :
    ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) ≤
      2 * (‖f w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2)) +
        (8 * Real.exp (2 * α * r ^ 2) / (α * r ^ 4)) * ε ^ 2 *
          ∫ ζ in Metric.ball w (2 * r), ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α := by
  let g : ℂ → ℂ := fun η ↦
    f (η + w) * Complex.exp (-(α : ℂ) * conj w * η - ((α / 2 * ‖w‖ ^ 2 : ℝ) : ℂ))
  have hg : Differentiable ℂ g := by fun_prop
  have hweight : ∀ η : ℂ,
      ‖g η‖ ^ 2 * Real.exp (-α * ‖η‖ ^ 2) = ‖f (η + w)‖ ^ 2 * Real.exp (-α * ‖η + w‖ ^ 2) :=
    fun η ↦ by
      dsimp only [g]
      rw [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_natCast_mul, Nat.cast_ofNat, mul_assoc,
        ← Real.exp_add]
      congr 2
      simp only [Complex.sq_norm, normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
  have hg0 : ‖g 0‖ ^ 2 = ‖f w‖ ^ 2 * Real.exp (-α * ‖w‖ ^ 2) := by
    simpa using hweight 0
  have hgz : ‖g (z - w)‖ ^ 2 * Real.exp (-α * ‖z - w‖ ^ 2) =
      ‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) := by
    simpa [sub_add_cancel] using hweight (z - w)
  have hint_eq : (∫ ξ in ball (0 : ℂ) (2 * r), ‖g ξ‖ ^ 2 ∂gaussianPlanarMeasure α) =
      ∫ ζ in ball w (2 * r), ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α := by
    rw [setIntegral_ball_gaussianPlanarMeasure_eq hα (fun ξ ↦ ‖g ξ‖ ^ 2) 0 (2 * r),
      setIntegral_ball_gaussianPlanarMeasure_eq hα (fun ζ ↦ ‖f ζ‖ ^ 2) w (2 * r),
      ← setIntegral_ball_zero_add_right
        (F := fun ζ ↦ (α / π) * Real.exp (-α * ‖ζ‖ ^ 2) * ‖f ζ‖ ^ 2) w (2 * r)]
    refine setIntegral_congr_fun measurableSet_ball fun ξ _ ↦ ?_
    calc (α / π) * Real.exp (-α * ‖ξ‖ ^ 2) * ‖g ξ‖ ^ 2
        = (α / π) * (‖g ξ‖ ^ 2 * Real.exp (-α * ‖ξ‖ ^ 2)) := by ring
      _ = (α / π) * (‖f (ξ + w)‖ ^ 2 * Real.exp (-α * ‖ξ + w‖ ^ 2)) := by rw [hweight ξ]
      _ = (α / π) * Real.exp (-α * ‖ξ + w‖ ^ 2) * ‖f (ξ + w)‖ ^ 2 := by ring
  have hzw : z - w ∈ closedBall (0 : ℂ) ε := by simpa [mem_closedBall, dist_eq_norm] using hz
  have h0 := norm_sq_mul_exp_le_oscillation_ball_zero hα hg hr hε hεr hzw
  rwa [hgz, hg0, hint_eq] at h0

end LocalSubmeanAndOscillation

/-! ### 3. Characterization of Planar Fock–Carleson Measures -/

section CarlesonTFAE

private lemma norm_fockNormKernel_sq_mul_exp {α : ℝ} [Fact (0 < α)] (w z : ℂ) :
    ‖fockNormKernel α w z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) = Real.exp (-α * ‖z - w‖ ^ 2) := by
  have h := congrArg (fun u : ℂ ↦ ‖u‖ ^ 2) (inner_fockNormKernel_left z (fockNormKernel α w))
  rw [norm_inner_fockNormKernel, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul, ←
        Real.exp_natCast_mul,
    Nat.cast_ofNat] at h
  calc ‖fockNormKernel α w z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)
      = ‖fockNormKernel α w z‖ ^ 2 * Real.exp (2 * (-(α / 2) * ‖z‖ ^ 2)) := by congr 2; ring
    _ = Real.exp (2 * (-(α / 2) * ‖z - w‖ ^ 2)) := h.symm
    _ = Real.exp (-α * ‖z - w‖ ^ 2) := by congr 1; ring

/-- **Three-way characterization of planar Fock–Carleson measures** (`List.TFAE`): Fock–Carleson
embedding on `BargmannFockSpace α`, bounded Berezin transform, and uniform closed-disk mass at
any fixed radius `r > 0`. -/
theorem isFockCarlesonMeasure_tfae {α : ℝ} [hα : Fact (0 < α)] {r : ℝ} (hr : 0 < r)
    (ν : Measure ℂ) :
    List.TFAE
      [IsFockCarlesonMeasure α ν,
       ∃ C' : ℝ, 0 ≤ C' ∧ ∀ w : ℂ,
         (∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-α * ‖z - w‖ ^ 2)) ∂ν) ≤ ENNReal.ofReal C',
       ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, ν (Metric.closedBall w r) ≤ ENNReal.ofReal M] := by
  have hpos : 0 < α := hα.out
  tfae_have 1 → 2 := fun ⟨C, hC, hf⟩ ↦ by
    refine ⟨C, hC, fun w ↦ ?_⟩
    have h := hf (fockNormKernel α w)
    simp_rw [norm_fockNormKernel_sq_mul_exp, norm_fockNormKernel, one_pow, mul_one] at h
    exact h
  tfae_have 2 → 3 := fun ⟨C', hC', hw⟩ ↦ by
    refine ⟨C' * Real.exp (α * r ^ 2), by positivity, fun w ↦ ?_⟩
    have hlow : ENNReal.ofReal (Real.exp (-α * r ^ 2)) * ν (closedBall w r) ≤
        ENNReal.ofReal C' := by
      calc ENNReal.ofReal (Real.exp (-α * r ^ 2)) * ν (closedBall w r)
          = ∫⁻ _ in closedBall w r, ENNReal.ofReal (Real.exp (-α * r ^ 2)) ∂ν :=
            (setLIntegral_const (closedBall w r) _).symm
        _ ≤ ∫⁻ z in closedBall w r, ENNReal.ofReal (Real.exp (-α * ‖z - w‖ ^ 2)) ∂ν := by
            refine setLIntegral_mono (by fun_prop) fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
            have hzw : ‖z - w‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
            have hsq : ‖z - w‖ ^ 2 ≤ r ^ 2 :=
              sq_le_sq.mpr (by rw [abs_norm, abs_of_pos hr]; exact hzw)
            exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-α * ‖z - w‖ ^ 2)) ∂ν :=
            setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal C' := hw w
    have hmul := mul_le_mul_of_nonneg_left hlow
      (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (α * r ^ 2)))
    have hcancel : ENNReal.ofReal (Real.exp (α * r ^ 2)) *
        ENNReal.ofReal (Real.exp (-α * r ^ 2)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
      simp
    rw [← mul_assoc, hcancel, one_mul, ← ENNReal.ofReal_mul (by positivity), mul_comm] at hmul
    exact hmul
  tfae_have 3 → 1 := fun ⟨M, hM, hball⟩ ↦ by
    have : IsLocallyFiniteMeasure ν :=
      ⟨fun w ↦ ⟨closedBall w r, closedBall_mem_nhds w hr,
        (hball w).trans_lt ENNReal.ofReal_lt_top⟩⟩
    let c₀ : ℝ := Real.exp (α * r ^ 2) / (α * r ^ 2)
    refine ⟨M * c₀, by positivity, fun f ↦ ?_⟩
    let K : ℂ → ℂ → ℝ≥0∞ := fun z ζ ↦
      (ball z r).indicator (fun ζ ↦ ENNReal.ofReal (‖f ζ‖ ^ 2)) ζ
    have hK_uncurry : Function.uncurry K =
        {p : ℂ × ℂ | dist p.1 p.2 < r}.indicator (fun p ↦ ENNReal.ofReal (‖f p.2‖ ^ 2)) := by
      ext ⟨z, ζ⟩
      by_cases h : dist z ζ < r
      · have h1 : ζ ∈ ball z r := by simpa [mem_ball, dist_comm] using h
        have h2 : (z, ζ) ∈ {p : ℂ × ℂ | dist p.1 p.2 < r} := h
        dsimp only [Function.uncurry_apply_pair, K]
        rw [indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : ζ ∉ ball z r := by simpa [mem_ball, dist_comm] using h
        have h2 : (z, ζ) ∉ {p : ℂ × ℂ | dist p.1 p.2 < r} := h
        dsimp only [Function.uncurry_apply_pair, K]
        rw [indicator_of_notMem h1, indicator_of_notMem h2]
    have hK_meas : Measurable (Function.uncurry K) := by
      rw [hK_uncurry]
      have hopen : IsOpen {p : ℂ × ℂ | dist p.1 p.2 < r} :=
        isOpen_lt continuous_dist continuous_const
      have hf_cont : Continuous (fun p : ℂ × ℂ ↦ ‖f p.2‖ ^ 2) :=
        ((f.continuous.comp continuous_snd).norm).pow 2
      exact (ENNReal.measurable_ofReal.comp hf_cont.measurable).indicator hopen.measurableSet
    have hpoint : ∀ z : ℂ, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) ≤
        ENNReal.ofReal c₀ * ∫⁻ ζ, K z ζ ∂gaussianPlanarMeasure α := fun z ↦ by
      have hsub := norm_sq_mul_exp_le_setIntegral_ball hpos f.differentiable z hr
      have hint_b := integrableOn_norm_sq_ball_gaussianPlanarMeasure hpos f.differentiable z r
      calc ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
          ≤ ENNReal.ofReal (c₀ * ∫ ζ in ball z r, ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α) :=
            ENNReal.ofReal_le_ofReal hsub
        _ = ENNReal.ofReal c₀ *
              ENNReal.ofReal (∫ ζ in ball z r, ‖f ζ‖ ^ 2 ∂gaussianPlanarMeasure α) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal c₀ * ∫⁻ ζ in ball z r, ENNReal.ofReal (‖f ζ‖ ^ 2)
              ∂gaussianPlanarMeasure α := by
            rw [ofReal_integral_eq_lintegral_ofReal hint_b (ae_of_all _ fun _ ↦ sq_nonneg _)]
        _ = ENNReal.ofReal c₀ * ∫⁻ ζ, K z ζ ∂gaussianPlanarMeasure α := by
            rw [lintegral_indicator measurableSet_ball]
    calc (∫⁻ z : ℂ, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) ∂ν)
        ≤ ∫⁻ z : ℂ, ENNReal.ofReal c₀ * ∫⁻ ζ, K z ζ ∂gaussianPlanarMeasure α ∂ν :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal c₀ * ∫⁻ z : ℂ, ∫⁻ ζ, K z ζ ∂gaussianPlanarMeasure α ∂ν :=
          lintegral_const_mul _ (hK_meas.lintegral_prod_right')
      _ = ENNReal.ofReal c₀ * ∫⁻ ζ : ℂ, ∫⁻ z, K z ζ ∂ν ∂gaussianPlanarMeasure α := by
          rw [lintegral_lintegral_swap hK_meas.aemeasurable]
      _ ≤ ENNReal.ofReal c₀ *
            ∫⁻ ζ : ℂ, ENNReal.ofReal (‖f ζ‖ ^ 2) * ENNReal.ofReal M ∂gaussianPlanarMeasure α := by
          gcongr with ζ
          have hslice : (fun z : ℂ ↦ K z ζ) =
              (ball ζ r).indicator (fun _ ↦ ENNReal.ofReal (‖f ζ‖ ^ 2)) := by
            ext z
            by_cases h : z ∈ ball ζ r
            · have h' : ζ ∈ ball z r := by simpa [mem_ball, dist_comm] using h
              dsimp only [K]; rw [indicator_of_mem h', indicator_of_mem h]
            · have h' : ζ ∉ ball z r := by simpa [mem_ball, dist_comm] using h
              dsimp only [K]; rw [indicator_of_notMem h', indicator_of_notMem h]
          rw [hslice, lintegral_indicator measurableSet_ball, setLIntegral_const]
          exact mul_le_mul_of_nonneg_left
            ((measure_mono ball_subset_closedBall).trans (hball ζ)) (by positivity)
      _ = ENNReal.ofReal c₀ *
            ((∫⁻ ζ : ℂ, ENNReal.ofReal (‖f ζ‖ ^ 2) ∂gaussianPlanarMeasure α) *
              ENNReal.ofReal M) := by
          have hf_meas : Measurable (fun ζ : ℂ ↦ ENNReal.ofReal (‖f ζ‖ ^ 2)) :=
            ENNReal.measurable_ofReal.comp (((f.continuous.norm).pow 2).measurable)
          rw [lintegral_mul_const _ hf_meas]
      _ = ENNReal.ofReal ((M * c₀) * ‖f‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal f.integrable_norm_sq
            (ae_of_all _ fun _ ↦ sq_nonneg _), ← f.norm_sq_eq_integral,
            ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  tfae_finish

end CarlesonTFAE

/-! ### 4. Bessel Characterization, Gaussian Tail Decay, and Separation of Interpolating Sets -/

section BesselAndInterpolating

private lemma ennr_tsum_ofReal_le_iff {ι : Type*} {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) {M : ℝ}
    (hM : 0 ≤ M) :
    (∑' i, ENNReal.ofReal (g i)) ≤ ENNReal.ofReal M ↔ Summable g ∧ (∑' i, g i) ≤ M := by
  refine ⟨fun hle ↦ ?_, fun ⟨hs, hsum⟩ ↦ ?_⟩
  · have hfin : ∀ s : Finset ι, ∑ i ∈ s, g i ≤ M := fun s ↦ by
      refine (ENNReal.ofReal_le_ofReal_iff hM).mp ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hg i]
      exact (sum_le_tsum s).trans hle
    have hs := summable_of_sum_le hg hfin
    exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg hg hs]
    exact ENNReal.ofReal_le_ofReal hsum

private lemma countingMeasure_closedBall_le_iff (Λ : Set ℂ) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ,
      Measure.sum (fun x : Λ ↦ Measure.dirac (x : ℂ)) (closedBall w 1) ≤ ENNReal.ofReal M) ↔
      ∃ K : ℕ, ∀ w : ℂ, (Λ ∩ closedBall w 1).Finite ∧ (Λ ∩ closedBall w 1).ncard ≤ K := by
  classical
  let ν : Measure ℂ := Measure.sum (fun x : Λ ↦ Measure.dirac (x : ℂ))
  have hν_apply : ∀ w : ℂ, ν (closedBall w 1) =
      ∑' x : Λ, (closedBall w 1).indicator (1 : ℂ → ℝ≥0∞) (x : ℂ) := fun w ↦ by
    rw [Measure.sum_apply _ measurableSet_closedBall]
    exact tsum_congr fun x ↦ Measure.dirac_apply' (x : ℂ) measurableSet_closedBall
  refine ⟨fun ⟨M, hM, hw⟩ ↦ ⟨⌊M⌋₊, fun w ↦ ?_⟩, fun ⟨K, hK⟩ ↦ ⟨K, Nat.cast_nonneg K, fun w ↦ ?_⟩⟩
  · have hcard : ∀ F : Finset ℂ, (F : Set ℂ) ⊆ Λ ∩ closedBall w 1 → F.card ≤ ⌊M⌋₊ :=
      fun F hF ↦ by
        let emb : {z // z ∈ F} ↪ Λ :=
          ⟨fun z ↦ ⟨z.val, (hF z.property).1⟩,
            fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
        have hsum_eq : (F.card : ℝ≥0∞) =
            ∑ x ∈ F.attach.map emb, (closedBall w 1).indicator (1 : ℂ → ℝ≥0∞) (x : ℂ) := by
          rw [Finset.sum_map]
          have h1 : ∀ z : {z // z ∈ F},
              (closedBall w 1).indicator (1 : ℂ → ℝ≥0∞) (emb z : ℂ) = 1 :=
            fun z ↦ indicator_of_mem (hF z.property).2 _
          simp_rw [h1]
          simp [Finset.card_attach]
        have hsum_le_tsum : ∑ x ∈ F.attach.map emb,
            (closedBall w 1).indicator (1 : ℂ → ℝ≥0∞) (x : ℂ) ≤
            ∑' x : Λ, (closedBall w 1).indicator (1 : ℂ → ℝ≥0∞) (x : ℂ) :=
          sum_le_tsum _
        have hle : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal M :=
          hsum_eq.trans_le (hsum_le_tsum.trans ((hν_apply w).symm.trans_le (hw w)))
        have hreal : (F.card : ℝ) ≤ M :=
          (ENNReal.ofReal_le_ofReal_iff hM).mp (by simpa using hle)
        exact Nat.le_floor hreal
    have hfin : (Λ ∩ closedBall w 1).Finite := by
      by_contra hinf
      obtain ⟨F, hFsub, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊M⌋₊ + 1)
      have := hcard F hFsub
      omega
    exact ⟨hfin, by rw [Set.ncard_eq_toFinset_card _ hfin]; exact hcard hfin.toFinset (by simp)⟩
  · rw [hν_apply w, ENNReal.ofReal_natCast, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let s' : Finset ℂ := (s.filter fun x : Λ ↦ (x : ℂ) ∈ closedBall w 1).image Subtype.val
    have hs'_sub : (s' : Set ℂ) ⊆ Λ ∩ closedBall w 1 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact ⟨x.property, (Finset.mem_filter.mp hx).2⟩
    have hcard_le : s'.card ≤ K := by
      have hsub_fin : s' ⊆ (hK w).1.toFinset := fun z hz ↦ (hK w).1.mem_toFinset.mpr (hs'_sub hz)
      exact (Finset.card_le_card hsub_fin).trans
        (by rw [← Set.ncard_eq_toFinset_card _ (hK w).1]; exact (hK w).2)
    have hsum_eq : (∑ x ∈ s, (closedBall w 1).indicator (1 : ℂ → ℝ≥0∞) (x : ℂ)) = s'.card := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      have hsplit : (∑ x ∈ s, (closedBall w 1).indicator (1 : ℂ → ℝ≥0∞) (x : ℂ)) =
          ∑ x ∈ s.filter (fun x : Λ ↦ (x : ℂ) ∈ closedBall w 1), 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun x : Λ ↦ (x : ℂ) ∈ closedBall w 1)]
        have h1 : ∑ x ∈ s.filter (fun x : Λ ↦ (x : ℂ) ∈ closedBall w 1),
            (closedBall w 1).indicator (1 : ℂ → ℝ≥0∞) (x : ℂ) =
            ∑ _ ∈ s.filter (fun x : Λ ↦ (x : ℂ) ∈ closedBall w 1), 1 :=
          Finset.sum_congr rfl fun x hx ↦ indicator_of_mem (Finset.mem_filter.mp hx).2 _
        have h2 : ∑ x ∈ s.filter (fun x : Λ ↦ (x : ℂ) ∉ closedBall w 1),
            (closedBall w 1).indicator (1 : ℂ → ℝ≥0∞) (x : ℂ) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ indicator_of_notMem (Finset.mem_filter.mp hx).2 _
        rw [h1, h2, add_zero]
      simp [hsplit]
    exact hsum_eq.trans_le (Nat.cast_le.mpr hcard_le)

/-- **Four-way Bessel characterization** (`List.TFAE`) for normalized Bargmann–Fock reproducing
kernels `(fockNormKernel α x)_{x ∈ Λ}`. -/
theorem isBesselFamily_fockNormKernel_tfae {α : ℝ} [Fact (0 < α)] (Λ : Set ℂ) :
    List.TFAE
      [∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ (fun x : Λ ↦ fockNormKernel α x) B,
       ∃ C' : ℝ, 0 ≤ C' ∧ ∀ w : ℂ,
         Summable (fun x : Λ ↦ Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2)) ∧
           (∑' x : Λ, Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2)) ≤ C',
       HasBoundedDiskCounts Λ,
       ∃ (m : ℕ) (S : Fin m → Set ℂ),
         (∀ j, Metric.IsUniformlyDiscrete (S j)) ∧ Λ = ⋃ j, S j] := by
  let ν : Measure ℂ := Measure.sum (fun x : Λ ↦ Measure.dirac (x : ℂ))
  have htfae_carl := isFockCarlesonMeasure_tfae (α := α) zero_lt_one ν
  have htfae_ud := finite_union_uniformlyDiscrete_tfae Λ zero_lt_one
  have h1 : (∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ (fun x : Λ ↦ fockNormKernel α x) B) ↔
      IsFockCarlesonMeasure α ν := by
    rw [isFockCarlesonMeasure_iff]
    refine exists_congr fun B ↦ ?_
    rw [InnerProductSpace.isBesselFamily_iff]
    refine and_congr_right fun hB ↦ forall_congr' fun f ↦ ?_
    have hm : Measurable
        (fun z : ℂ ↦ ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))) :=
      ENNReal.measurable_ofReal.comp
        ((((f.continuous.norm).pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))).measurable)
    rw [lintegral_sum_measure]
    have hdir : (∑' x : Λ, ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
        ∂Measure.dirac (x : ℂ)) =
        ∑' x : Λ, ENNReal.ofReal (‖⟪fockNormKernel α (x : ℂ), f⟫_ℂ‖ ^ 2) := by
      refine tsum_congr fun x ↦ ?_
      rw [lintegral_dirac' _ hm]
      congr 1
      rw [inner_fockNormKernel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
      congr 1; congr 1; ring
    rw [hdir]
    exact (ennr_tsum_ofReal_le_iff (fun _ ↦ sq_nonneg _) (by positivity)).symm
  have h2 : (∃ C' : ℝ, 0 ≤ C' ∧ ∀ w : ℂ,
      Summable (fun x : Λ ↦ Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2)) ∧
        (∑' x : Λ, Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2)) ≤ C') ↔
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ w : ℂ,
        (∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-α * ‖z - w‖ ^ 2)) ∂ν) ≤ ENNReal.ofReal C' := by
    refine exists_congr fun C' ↦ and_congr_right fun hC' ↦ forall_congr' fun w ↦ ?_
    have hm : Measurable (fun z : ℂ ↦ ENNReal.ofReal (Real.exp (-α * ‖z - w‖ ^ 2))) := by fun_prop
    rw [lintegral_sum_measure, show (∑' x : Λ, ∫⁻ z, ENNReal.ofReal (Real.exp (-α * ‖z - w‖ ^ 2))
        ∂Measure.dirac (x : ℂ)) =
        ∑' x : Λ, ENNReal.ofReal (Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2)) from
      tsum_congr fun x ↦ lintegral_dirac' _ hm]
    exact (ennr_tsum_ofReal_le_iff (fun _ ↦ (Real.exp_pos _).le) hC').symm
  have h3_1 : (∃ K : ℕ, ∀ z : ℂ, (Λ ∩ closedBall z 1).Finite ∧ (Λ ∩ closedBall z 1).ncard ≤ K) ↔
      HasBoundedDiskCounts Λ :=
    ⟨fun ⟨K, hK⟩ ↦ ⟨1, zero_lt_one, K, hK⟩, fun hΛ ↦ hΛ.forall_radius zero_lt_one⟩
  tfae_have 1 ↔ 2 := h1.trans ((htfae_carl.out 1 2).trans h2.symm)
  tfae_have 2 ↔ 3 := h2.trans ((htfae_carl.out 2 3).trans
    ((countingMeasure_closedBall_le_iff Λ).trans h3_1))
  tfae_have 3 ↔ 4 := h3_1.symm.trans (htfae_ud.out 2 1)
  tfae_finish

private lemma integral_exp_neg_half_mul_sq_exterior {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (w : ℂ) :
    (∫ ζ in {ζ : ℂ | a ≤ ‖ζ - w‖}, Real.exp (-(α / 2) * ‖ζ - w‖ ^ 2)) =
      (2 * π / α) * Real.exp (-(α / 2) * a ^ 2) := by
  let S : Set ℂ := {z : ℂ | a ≤ ‖z‖}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hSw_meas : MeasurableSet {ζ : ℂ | a ≤ ‖ζ - w‖} :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_sub_right w))).measurableSet
  have htrans : (∫ ζ in {ζ : ℂ | a ≤ ‖ζ - w‖}, Real.exp (-(α / 2) * ‖ζ - w‖ ^ 2)) =
      ∫ z in S, Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
    rw [← integral_indicator hSw_meas, ← integral_indicator hS_meas,
      ← integral_sub_right_eq_self (S.indicator fun z ↦ Real.exp (-(α / 2) * ‖z‖ ^ 2)) w]
    exact integral_congr_ae (ae_of_all _ fun ζ ↦ by simp [S, indicator_apply])
  have hint_full : Integrable (fun z : ℂ ↦ Real.exp (-(α / 2) * ‖z‖ ^ 2)) volume := by
    have h1 := (integrable_gaussianPlanarMeasure_iff (α := α / 2) (by positivity)).mp
      (integrable_norm_pow_gaussianPlanarMeasure (by positivity : 0 < α / 2) 0)
    refine (h1.const_mul (((α / 2) / π)⁻¹)).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [pow_zero, smul_eq_mul, mul_one, inv_mul_cancel_left₀ (by positivity)]
  have hint : Integrable (S.indicator fun z : ℂ ↦ Real.exp (-(α / 2) * ‖z‖ ^ 2)) volume :=
    hint_full.indicator hS_meas
  rw [htrans, ← integral_indicator hS_meas, hint.integral_eq_integral_circleMap 0]
  have hslice : ∀ r > (0 : ℝ),
      r • (∫ θ in -π..π,
          S.indicator (fun z : ℂ ↦ Real.exp (-(α / 2) * ‖z‖ ^ 2)) (circleMap 0 r θ)) =
        (Ici a).indicator (fun r : ℝ ↦ 2 * π * (r * Real.exp (-(α / 2) * r ^ 2))) r :=
    fun r hr ↦ by
      have hn : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by simp [abs_of_pos hr]
      by_cases hra : a ≤ r
      · have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ S := fun θ ↦ by simp [S, hn θ, hra]
        simp_rw [indicator_of_mem (hmem _), hn, intervalIntegral.integral_const,
          show π - -π = 2 * π by ring, smul_eq_mul, indicator_of_mem (mem_Ici.mpr hra)]
        ring
      · have hnmem : ∀ θ : ℝ, circleMap 0 r θ ∉ S := fun θ ↦ by simp [S, hn θ, hra]
        have hra' : r ∉ Ici a := by simpa using hra
        simp [indicator_of_notMem (hnmem _), indicator_of_notMem hra']
  rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ hslice r (mem_Ioi.mp hr),
    setIntegral_indicator measurableSet_Ici,
    show Ioi (0 : ℝ) ∩ Ici a = Ici a from inter_eq_right.mpr (Ici_subset_Ioi.mpr ha),
    integral_Ici_eq_integral_Ioi, integral_const_mul]
  let F : ℝ → ℝ := fun r ↦ -(1 / α) * Real.exp (-(α / 2) * r ^ 2)
  have hderiv : ∀ r ∈ Ici a, HasDerivAt F (r * Real.exp (-(α / 2) * r ^ 2)) r := fun r _ ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ -(α / 2) * x ^ 2) (-(α / 2) * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (-(α / 2))
    convert hd.exp.const_mul (-(1 / α)) using 1
    field_simp [hα.ne']
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ (α / 2) * r ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop (by norm_num))
    have h2 : Tendsto (fun r : ℝ ↦ -(α / 2) * r ^ 2) atTop atBot := by
      simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp h1
    simpa [F] using (Real.tendsto_exp_atBot.comp h2).const_mul (-(1 / α))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun r hr ↦ mul_nonneg (ha.trans (mem_Ioi.mp hr)).le (Real.exp_pos _).le) htend]
  dsimp only [F]; ring

private lemma finset_sum_exp_neg_mul_sq_tail_le {α : ℝ} (hα : 0 < α) {Λ : Set ℂ} {K : ℕ}
    (hK : ∀ z : ℂ, (Λ ∩ closedBall z 1).Finite ∧ Set.ncard (Λ ∩ closedBall z 1) ≤ K)
    (w : ℂ) {ρ : ℝ} (hρ : 2 ≤ ρ) (F : Finset {x : Λ // ρ ≤ ‖(x : ℂ) - w‖}) :
    (∑ x ∈ F, Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2)) ≤
      (2 * (K : ℝ) * Real.exp α / α) * Real.exp (-(α / 2) * (ρ - 1) ^ 2) := by
  classical
  let g : ℂ → ℝ := fun ζ ↦ Real.exp (-(α / 2) * ‖ζ - w‖ ^ 2)
  let A : Set ℂ := {ζ : ℂ | ρ - 1 ≤ ‖ζ - w‖}
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_sub_right w))).measurableSet
  have hg_int : Integrable g volume := by
    have h1 := (integrable_gaussianPlanarMeasure_iff (α := α / 2) (by positivity)).mp
      (integrable_norm_pow_gaussianPlanarMeasure (by positivity : 0 < α / 2) 0)
    have h0 : Integrable (fun z : ℂ ↦ Real.exp (-(α / 2) * ‖z‖ ^ 2)) volume := by
      refine (h1.const_mul (((α / 2) / π)⁻¹)).congr (ae_of_all _ fun z ↦ ?_)
      dsimp only; rw [pow_zero, smul_eq_mul, mul_one, inv_mul_cancel_left₀ (by positivity)]
    exact h0.comp_sub_right w
  have hterm : ∀ x ∈ F, π * Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2) ≤
      Real.exp α * ∫ ζ, (closedBall (x : ℂ) 1).indicator g ζ := fun x _ ↦ by
    have hvol : volume.real (closedBall (x : ℂ) 1) = π := by
      rw [Measure.real_def, Complex.volume_closedBall]
      simp [NNReal.coe_real_pi]
    have hpt : ∀ ζ ∈ closedBall (x : ℂ) 1,
        Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2) ≤ Real.exp α * g ζ := fun ζ hζ ↦ by
      have hd : ‖ζ - (x : ℂ)‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hζ
      have htri : ‖ζ - w‖ ≤ ‖(x : ℂ) - w‖ + 1 := by
        calc ‖ζ - w‖ = ‖(ζ - (x : ℂ)) + ((x : ℂ) - w)‖ := by ring_nf
          _ ≤ ‖ζ - (x : ℂ)‖ + ‖(x : ℂ) - w‖ := norm_add_le _ _
          _ ≤ ‖(x : ℂ) - w‖ + 1 := by linarith
      have hsq : ‖ζ - w‖ ^ 2 ≤ 2 * ‖(x : ℂ) - w‖ ^ 2 + 2 := by
        have h1 : ‖ζ - w‖ ^ 2 ≤ (‖(x : ℂ) - w‖ + 1) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖(x : ℂ) - w‖ - 1)]
      dsimp only [g]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc π * Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2)
        = ∫ _ in closedBall (x : ℂ) 1, Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, hvol]
      _ ≤ ∫ ζ in closedBall (x : ℂ) 1, Real.exp α * g ζ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
            ((hg_int.const_mul _).integrableOn) measurableSet_closedBall hpt
      _ = Real.exp α * ∫ ζ, (closedBall (x : ℂ) 1).indicator g ζ := by
          rw [integral_const_mul, integral_indicator measurableSet_closedBall]
  have hcover : ∀ ζ : ℂ, (∑ x ∈ F, (closedBall (x : ℂ) 1).indicator g ζ) ≤
      (K : ℝ) * A.indicator g ζ := fun ζ ↦ by
    by_cases hζA : ζ ∈ A
    · rw [indicator_of_mem hζA]
      let p : {x : Λ // ρ ≤ ‖(x : ℂ) - w‖} → Prop := fun x ↦ ζ ∈ closedBall (x : ℂ) 1
      let Fζ := F.filter p
      have hsum_eq : (∑ x ∈ F, (closedBall (x : ℂ) 1).indicator g ζ) = (Fζ.card : ℝ) * g ζ := by
        rw [← Finset.sum_filter_add_sum_filter_not F p]
        have h1 : ∑ x ∈ Fζ, (closedBall (x : ℂ) 1).indicator g ζ = ∑ _ ∈ Fζ, g ζ :=
          Finset.sum_congr rfl fun x hx ↦ indicator_of_mem (Finset.mem_filter.mp hx).2 _
        have h2 : ∑ x ∈ F.filter (fun x ↦ ¬ p x),
            (closedBall (x : ℂ) 1).indicator g ζ = 0 :=
          Finset.sum_eq_zero fun x hx ↦ indicator_of_notMem (Finset.mem_filter.mp hx).2 _
        rw [h1, h2, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : Fζ.card ≤ K := by
        let valC : {x : Λ // ρ ≤ ‖(x : ℂ) - w‖} → ℂ := fun x ↦ (x : ℂ)
        let s' : Finset ℂ := Fζ.image valC
        have hinj : Function.Injective valC := Subtype.val_injective.comp Subtype.val_injective
        have hs'_sub : s' ⊆ (hK ζ).1.toFinset := fun z hz ↦ by
          rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
          exact (hK ζ).1.mem_toFinset.mpr ⟨x.val.property,
            mem_closedBall_comm.mp (Finset.mem_filter.mp hx).2⟩
        rw [← Finset.card_image_of_injective Fζ hinj]
        exact (Finset.card_le_card hs'_sub).trans
          (by rw [← Set.ncard_eq_toFinset_card _ (hK ζ).1]; exact (hK ζ).2)
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Real.exp_pos _).le
    · rw [indicator_of_notMem hζA, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun x _ ↦ indicator_of_notMem ?_ _)
      intro hζx
      apply hζA
      rw [mem_closedBall, dist_eq_norm] at hζx
      have hxρ : ρ ≤ ‖(x : ℂ) - w‖ := x.property
      change ρ - 1 ≤ ‖ζ - w‖
      have htri : ‖(x : ℂ) - w‖ ≤ ‖ζ - (x : ℂ)‖ + ‖ζ - w‖ := by
        calc ‖(x : ℂ) - w‖ = ‖((x : ℂ) - ζ) + (ζ - w)‖ := by ring_nf
          _ ≤ ‖(x : ℂ) - ζ‖ + ‖ζ - w‖ := norm_add_le _ _
          _ = ‖ζ - (x : ℂ)‖ + ‖ζ - w‖ := by rw [norm_sub_rev]
      linarith
  have hpi_mul : π * (∑ x ∈ F, Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2)) ≤
      π * ((2 * (K : ℝ) * Real.exp α / α) * Real.exp (-(α / 2) * (ρ - 1) ^ 2)) := by
    calc π * (∑ x ∈ F, Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2))
        = ∑ x ∈ F, π * Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ x ∈ F, Real.exp α * ∫ ζ, (closedBall (x : ℂ) 1).indicator g ζ :=
          Finset.sum_le_sum hterm
      _ = Real.exp α * ∫ ζ, ∑ x ∈ F, (closedBall (x : ℂ) 1).indicator g ζ := by
          rw [← Finset.mul_sum,
            ← integral_finsetSum F fun x _ ↦ hg_int.indicator measurableSet_closedBall]
      _ ≤ Real.exp α * ∫ ζ, (K : ℝ) * A.indicator g ζ :=
          mul_le_mul_of_nonneg_left
            (integral_mono (integrable_finsetSum F fun x _ ↦
                hg_int.indicator measurableSet_closedBall)
              ((hg_int.indicator hA_meas).const_mul _) hcover)
            (Real.exp_pos α).le
      _ = Real.exp α * ((K : ℝ) * ((2 * π / α) * Real.exp (-(α / 2) * (ρ - 1) ^ 2))) := by
          rw [integral_const_mul, integral_indicator hA_meas,
            integral_exp_neg_half_mul_sq_exterior hα (by linarith : 0 < ρ - 1) w]
      _ = π * ((2 * (K : ℝ) * Real.exp α / α) * Real.exp (-(α / 2) * (ρ - 1) ^ 2)) := by ring
  exact le_of_mul_le_mul_left hpi_mul Real.pi_pos

/-- Summability of the Gaussian tail `(exp (-α ‖x - w‖²))_{x ∈ Λ, ‖x - w‖ ≥ ρ}` under unit-disk
multiplicity `≤ K` and `2 ≤ ρ`. -/
theorem summable_exp_neg_mul_sq_tail {α : ℝ} (hα : 0 < α) {Λ : Set ℂ} {K : ℕ}
    (hK : ∀ z : ℂ, (Λ ∩ Metric.closedBall z 1).Finite ∧ Set.ncard (Λ ∩ Metric.closedBall z 1) ≤ K)
    (w : ℂ) {ρ : ℝ} (hρ : 2 ≤ ρ) :
    Summable (fun x : {x : Λ // ρ ≤ ‖(x : ℂ) - w‖} ↦ Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2)) :=
  summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le)
    (finset_sum_exp_neg_mul_sq_tail_le hα hK w hρ)

/-- **Uniform Gaussian tail decay**: if every closed unit disk contains at most `K` points of `Λ`,
then for all `w : ℂ` and `ρ ≥ 2`,
`∑'_{x ∈ Λ, ‖x - w‖ ≥ ρ} exp (-α ‖x - w‖²) ≤ (2 K e^α / α) exp (-(α / 2) (ρ - 1)²)`. -/
theorem tsum_exp_neg_mul_sq_tail_le {α : ℝ} (hα : 0 < α) {Λ : Set ℂ} {K : ℕ}
    (hK : ∀ z : ℂ, (Λ ∩ Metric.closedBall z 1).Finite ∧ Set.ncard (Λ ∩ Metric.closedBall z 1) ≤ K)
    (w : ℂ) {ρ : ℝ} (hρ : 2 ≤ ρ) :
    (∑' x : {x : Λ // ρ ≤ ‖(x : ℂ) - w‖}, Real.exp (-α * ‖(x : ℂ) - w‖ ^ 2)) ≤
      (2 * (K : ℝ) * Real.exp α / α) * Real.exp (-(α / 2) * (ρ - 1) ^ 2) :=
  (summable_exp_neg_mul_sq_tail hα hK w hρ).tsum_le_of_sum_le
    (finset_sum_exp_neg_mul_sq_tail_le hα hK w hρ)

/-! ### 5. Automatic Uniform Discreteness and Riesz Equivalence for Interpolating Sets -/

private lemma exp_neg_mul_norm_sub_sq_le_one_sub_inv_sq {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ}
    {M : ℝ} (hi : RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M) {x y : ℂ}
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) :
    Real.exp (-α * ‖x - y‖ ^ 2) ≤ 1 - M⁻¹ ^ 2 := by
  have hsep := hi.norm_inner_sq_le_one_sub_inv_sq hx hy hxy
  rw [normKerFun_bargmannFockSpace α, normKerFun_bargmannFockSpace α, norm_inner_fockNormKernel,
    ← Real.exp_natCast_mul, Nat.cast_ofNat] at hsep
  exact (show Real.exp (-α * ‖x - y‖ ^ 2) = Real.exp (2 * (-(α / 2) * ‖x - y‖ ^ 2)) by
    congr 1; ring).trans_le hsep

/-- Any `M`-interpolating set `Λ` for `BargmannFockSpace α` containing two distinct points satisfies
strict inequality `1 < M`. -/
theorem one_lt_of_isInterpolatingSet_bargmannFock {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ} {M : ℝ}
    (hi : RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M) {x y : ℂ}
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) : 1 < M := by
  have hM : 0 < M := (RKHS.isInterpolatingSet_iff.mp hi).1
  have hle := exp_neg_mul_norm_sub_sq_le_one_sub_inv_sq hi hx hy hxy
  have hlt : M⁻¹ ^ 2 < 1 := by linarith [Real.exp_pos (-α * ‖x - y‖ ^ 2)]
  rw [inv_pow, inv_lt_one_iff₀] at hlt
  rcases hlt with hnp | h1
  · exfalso; linarith [sq_pos_of_pos hM]
  · nlinarith

/-- Positivity of the Bargmann–Seip separation radius `√((1 / α) * log (M² / (M² - 1)))` whenever an
`M`-interpolating set for `BargmannFockSpace α` has two distinct points. -/
theorem sqrt_log_pos_of_isInterpolatingSet_bargmannFock {α : ℝ} [hα : Fact (0 < α)] {Λ : Set ℂ}
    {M : ℝ} (hi : RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M) {x y : ℂ}
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) :
    0 < Real.sqrt ((1 / α) * Real.log (M ^ 2 / (M ^ 2 - 1))) := by
  have hpos : 0 < α := hα.out
  have hM1 : 1 < M := one_lt_of_isInterpolatingSet_bargmannFock hi hx hy hxy
  have hM2 : 1 < M ^ 2 := by nlinarith
  have hquot : 1 < M ^ 2 / (M ^ 2 - 1) := (one_lt_div (by linarith)).mpr (by linarith)
  have hlog : 0 < Real.log (M ^ 2 / (M ^ 2 - 1)) := Real.log_pos hquot
  exact Real.sqrt_pos.mpr (by positivity)

/-- **Explicit norm separation of interpolating sets** in `BargmannFockSpace α`: distinct points
`x, y ∈ Λ` satisfy `√((1 / α) * log (M² / (M² - 1))) ≤ ‖x - y‖`. -/
theorem sqrt_log_le_norm_sub_of_isInterpolatingSet_bargmannFock {α : ℝ} [hα : Fact (0 < α)]
    {Λ : Set ℂ} {M : ℝ} (hi : RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M) {x y : ℂ}
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) :
    Real.sqrt ((1 / α) * Real.log (M ^ 2 / (M ^ 2 - 1))) ≤ ‖x - y‖ := by
  have hpos : 0 < α := hα.out
  have hM1 : 1 < M := one_lt_of_isInterpolatingSet_bargmannFock hi hx hy hxy
  have hM2_sub : 0 < M ^ 2 - 1 := by nlinarith
  have hle := exp_neg_mul_norm_sub_sq_le_one_sub_inv_sq hi hx hy hxy
  have h1m : 1 - M⁻¹ ^ 2 = (M ^ 2 / (M ^ 2 - 1))⁻¹ := by
    rw [inv_pow, inv_div]; field_simp [show M ≠ 0 by linarith]
  rw [h1m] at hle
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp, Real.log_inv] at hlog
  have hsq : (1 / α) * Real.log (M ^ 2 / (M ^ 2 - 1)) ≤ ‖x - y‖ ^ 2 := by
    rw [one_div, inv_mul_le_iff₀ hpos]; linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- Metric-distance form of `sqrt_log_le_norm_sub_of_isInterpolatingSet_bargmannFock`. -/
theorem sqrt_log_le_dist_of_isInterpolatingSet_bargmannFock {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ}
    {M : ℝ} (hi : RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M) {x y : ℂ}
    (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y) :
    Real.sqrt ((1 / α) * Real.log (M ^ 2 / (M ^ 2 - 1))) ≤ dist x y := by
  rw [dist_eq_norm]
  exact sqrt_log_le_norm_sub_of_isInterpolatingSet_bargmannFock hi hx hy hxy

/-- Every `M`-interpolating set `Λ` for `BargmannFockSpace α` is uniformly discrete in `ℂ`. -/
theorem isUniformlyDiscrete_of_isInterpolatingSet_bargmannFock {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ}
    {M : ℝ} (hi : RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M) :
    Metric.IsUniformlyDiscrete Λ := by
  by_cases hsub : Λ.Subsingleton
  · exact Metric.IsUniformlyDiscrete.of_subsingleton hsub
  · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Set.not_subsingleton_iff.mp hsub
    exact ⟨Real.sqrt ((1 / α) * Real.log (M ^ 2 / (M ^ 2 - 1))),
      sqrt_log_pos_of_isInterpolatingSet_bargmannFock hi hx₀ hy₀ hxy₀,
      fun _ hx _ hy hxy ↦ sqrt_log_le_dist_of_isInterpolatingSet_bargmannFock hi hx hy hxy⟩

/-- For any `M`-interpolating set `Λ` of `BargmannFockSpace α`, the normalized reproducing kernels
`(fockNormKernel α x)_{x ∈ Λ}` form a `B`-Bessel family for some `B ≥ 0`. -/
theorem exists_isBesselFamily_of_isInterpolatingSet_bargmannFock {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ}
    {M : ℝ} (hi : RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M) :
    ∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ (fun x : Λ ↦ fockNormKernel α x) B :=
  ((isBesselFamily_fockNormKernel_tfae (α := α) Λ).out 3 1).mp
    (isUniformlyDiscrete_of_isInterpolatingSet_bargmannFock hi).hasBoundedDiskCounts

/-- **Unconditional Riesz characterization of Bargmann–Fock interpolating sets**: `Λ ⊆ ℂ` is an
`M`-interpolating set for `BargmannFockSpace α` (some `M > 0`) iff `(fockNormKernel α x)_{x ∈ Λ}`
is an `(A, B)`-Riesz sequence in `BargmannFockSpace α` (some `0 < A ≤ B`). -/
theorem exists_isInterpolatingSet_bargmannFock_iff_exists_isRieszSequence {α : ℝ} [Fact (0 < α)]
    (Λ : Set ℂ) :
    (∃ M : ℝ, RKHS.IsInterpolatingSet (BargmannFockSpace α) Λ M) ↔
      ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ (fun x : Λ ↦ fockNormKernel α x) A B := by
  have hfun : (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace α) (x : ℂ)) =
      fun x : Λ ↦ fockNormKernel α x := funext fun x ↦ normKerFun_bargmannFockSpace α x
  have hker : ∀ z ∈ Λ, RKHS.scalarKer (BargmannFockSpace α) z ≠ 0 :=
    fun z _ ↦ scalarKer_bargmannFockSpace_ne_zero α z
  refine ⟨fun ⟨M, hi⟩ ↦ ?_, fun ⟨A, B, hr⟩ ↦ ?_⟩
  · have hM : 0 < M := (RKHS.isInterpolatingSet_iff.mp hi).1
    obtain ⟨B₀, hB₀⟩ := exists_isBesselFamily_of_isInterpolatingSet_bargmannFock hi
    let B := max B₀ (M⁻¹ ^ 2)
    have hB : InnerProductSpace.IsBesselFamily ℂ
        (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace α) x) B := by
      rw [hfun]; exact hB₀.mono (le_max_left _ _)
    have hr := (RKHS.isInterpolatingSet_iff_isRieszSequence hker hB hM (le_max_right _ _)).mp hi
    rw [hfun] at hr
    exact ⟨M⁻¹ ^ 2, B, hr⟩
  · have hA : 0 < A := (InnerProductSpace.isRieszSequence_iff.mp hr).1
    have hAB : A ≤ B := (InnerProductSpace.isRieszSequence_iff.mp hr).2.1
    have hB : InnerProductSpace.IsBesselFamily ℂ
        (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace α) x) B := by
      rw [hfun]; exact hr.isBesselFamily
    let M := (√A)⁻¹
    have hM : 0 < M := inv_pos.mpr (Real.sqrt_pos.mpr hA)
    have hM_inv : M⁻¹ ^ 2 = A := by dsimp only [M]; rw [inv_inv, Real.sq_sqrt hA.le]
    have hr' : InnerProductSpace.IsRieszSequence ℂ
        (fun x : Λ ↦ RKHS.normKerFun (BargmannFockSpace α) x) (M⁻¹ ^ 2) B := by
      rwa [hfun, hM_inv]
    exact ⟨M,
      (RKHS.isInterpolatingSet_iff_isRieszSequence hker hB hM (hM_inv.trans_le hAB)).mpr hr'⟩

end BesselAndInterpolating

end Complex
