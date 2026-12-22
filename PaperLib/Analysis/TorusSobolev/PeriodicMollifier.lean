module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Periodic Friedrichs Spatial Mollifier on `ℝ`

Builds the smooth even compactly supported bump kernel `UnitAddTorus.periodicMollifyKernel`,
the truncated periodic kernel convolution `UnitAddTorus.periodicKernelConv`, and the $1$-periodic
spatial Friedrichs mollifier `UnitAddTorus.realPeriodicMollify` along with its derivative
convolution `UnitAddTorus.realPeriodicMollifyDeriv`, smoothness, self-adjointness, and uniform
convergence.

## Main declarations

* `UnitAddTorus.periodicMollifyKernel`, `UnitAddTorus.contDiff_periodicMollifyKernel`,
  `UnitAddTorus.intervalIntegral_periodicMollifyKernel`,
  `UnitAddTorus.exists_const_integral_abs_mul_deriv_periodicMollifyKernel`,
  `UnitAddTorus.exists_const_integral_sq_periodicMollifyKernel`.
* `UnitAddTorus.periodicKernelConv`, `UnitAddTorus.integrable_periodicKernelConv_prod`,
  `UnitAddTorus.intervalIntegral_periodicKernelConv_mul`.
* `UnitAddTorus.realPeriodicMollify`, `UnitAddTorus.realPeriodicMollifyDeriv`,
  `UnitAddTorus.contDiff_realPeriodicMollify`, `UnitAddTorus.hasDerivAt_realPeriodicMollify`,
  `UnitAddTorus.realPeriodicMollify_deriv`, `UnitAddTorus.realPeriodicMollify_self_adjoint`,
  `UnitAddTorus.tendsto_realPeriodicMollify_uniform`.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *The Cauchy problem and continuation of periodic
  solutions for a generalized Camassa-Holm equation*, arXiv:2202.07110 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval Real

namespace UnitAddTorus

/-! ### 1. Spatial Bump Kernel -/

section BumpKernel

private def unitBump : ContDiffBump (0 : ℝ) :=
  ⟨(2 : ℝ)⁻¹, 1, inv_pos.mpr zero_lt_two, inv_lt_one_of_one_lt₀ one_lt_two⟩

private def baseKernel : ℝ → ℝ := unitBump.normed volume

/-- Compactly supported even smooth mollifier kernel on `ℝ` normalized to integral `1` for
`0 < ε`, supported in `(-ε, ε)`, and identically `0` for `ε ≤ 0`. -/
def periodicMollifyKernel (ε y : ℝ) : ℝ :=
  if 0 < ε then ε⁻¹ * baseKernel (ε⁻¹ * y) else 0

/-- Unfolding identity for `periodicMollifyKernel`. -/
theorem periodicMollifyKernel_def (ε : ℝ) :
    periodicMollifyKernel ε = fun y ↦
      if 0 < ε then
        ε⁻¹ * (⟨(2 : ℝ)⁻¹, 1, inv_pos.mpr zero_lt_two, inv_lt_one_of_one_lt₀ one_lt_two⟩ :
          ContDiffBump (0 : ℝ)).normed volume (ε⁻¹ * y)
      else 0 := by rfl

/-- Pointwise evaluation formula for `periodicMollifyKernel`. -/
@[simp, grind =]
theorem periodicMollifyKernel_apply (ε y : ℝ) :
    periodicMollifyKernel ε y =
      if 0 < ε then
        ε⁻¹ * (⟨(2 : ℝ)⁻¹, 1, inv_pos.mpr zero_lt_two, inv_lt_one_of_one_lt₀ one_lt_two⟩ :
          ContDiffBump (0 : ℝ)).normed volume (ε⁻¹ * y)
      else 0 := by rfl

private theorem periodicMollifyKernel_eq_of_pos {ε : ℝ} (hε : 0 < ε) :
    periodicMollifyKernel ε = fun y ↦ ε⁻¹ * baseKernel (ε⁻¹ * y) :=
  funext fun _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hε hn

/-- Non-negativity of `periodicMollifyKernel`. -/
theorem periodicMollifyKernel_nonneg (ε y : ℝ) : 0 ≤ periodicMollifyKernel ε y := by
  dsimp only [periodicMollifyKernel]; split_ifs with hε
  · exact mul_nonneg (inv_nonneg.mpr hε.le) (unitBump.nonneg_normed _)
  · exact le_rfl

/-- Evenness of `periodicMollifyKernel` in the spatial argument. -/
theorem periodicMollifyKernel_even (ε y : ℝ) :
    periodicMollifyKernel ε (-y) = periodicMollifyKernel ε y := by
  dsimp only [periodicMollifyKernel, baseKernel]; split_ifs
  · rw [mul_neg, unitBump.normed_neg]
  · rfl

/-- Smoothness (`C^∞`) of `periodicMollifyKernel ε`. -/
theorem contDiff_periodicMollifyKernel (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (periodicMollifyKernel ε) := by
  by_cases hε : 0 < ε
  · rw [periodicMollifyKernel_eq_of_pos hε]
    exact contDiff_const.mul ((unitBump.contDiff_normed (n := (⊤ : ℕ∞)) (μ := volume)).comp
      (contDiff_const.mul contDiff_id))
  · rw [show periodicMollifyKernel ε = fun _ ↦ 0 from
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hε]
    exact contDiff_const

private theorem baseKernel_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) : baseKernel u = 0 := by
  refine Function.notMem_support.mp ?_
  rw [baseKernel, unitBump.support_normed_eq, Metric.mem_ball, dist_zero_right,
    Real.norm_eq_abs, not_lt]
  exact hu

/-- Vanishing of `periodicMollifyKernel ε` outside `(-ε, ε)` when `0 < ε`. -/
theorem periodicMollifyKernel_eq_zero_of_le_abs {ε y : ℝ} (hε : 0 < ε) (hy : ε ≤ |y|) :
    periodicMollifyKernel ε y = 0 := by
  rw [periodicMollifyKernel_eq_of_pos hε]; dsimp only
  have h1 : 1 ≤ |ε⁻¹ * y| := by
    rwa [abs_mul, abs_of_pos (inv_pos.mpr hε), ← div_eq_inv_mul, le_div_iff₀ hε, one_mul]
  rw [baseKernel_eq_zero_of_one_le_abs h1, mul_zero]

private theorem iteratedDeriv_eq_zero_of_le_abs {K : ℝ → ℝ}
    (hK : ContDiff ℝ (⊤ : ℕ∞) K) {ε : ℝ} (hε : 0 < ε)
    (hsupp : ∀ z, ε ≤ |z| → K z = 0) (n : ℕ) :
    ∀ z, ε ≤ |z| → iteratedDeriv n K z = 0 := by
  induction n with
  | zero => intro z hz; rw [iteratedDeriv_zero]; exact hsupp z hz
  | succ n ih =>
    intro z hz; rw [iteratedDeriv_succ]
    have hcont : Continuous (deriv (iteratedDeriv n K)) := by
      simpa only [← iteratedDeriv_succ] using
        hK.continuous_iteratedDeriv (n + 1) (mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))
    have h_pos : Set.EqOn (deriv (iteratedDeriv n K)) 0 (Set.Ici ε) := by
      rw [← closure_Ioi (a := ε)]
      refine Set.EqOn.closure (fun w hw ↦ ?_) hcont continuous_const
      have hev : iteratedDeriv n K =ᶠ[𝓝 w] 0 := by
        filter_upwards [Ioi_mem_nhds hw] with y hy
        exact ih y (le_trans (Set.mem_Ioi.mp hy).le (le_abs_self y))
      simpa using hev.deriv_eq
    have h_neg : Set.EqOn (deriv (iteratedDeriv n K)) 0 (Set.Iic (-ε)) := by
      rw [← closure_Iio (a := -ε)]
      refine Set.EqOn.closure (fun w hw ↦ ?_) hcont continuous_const
      have hev : iteratedDeriv n K =ᶠ[𝓝 w] 0 := by
        filter_upwards [Iio_mem_nhds hw] with y hy
        have hlt : y < -ε := Set.mem_Iio.mp hy
        exact ih y (by rw [abs_of_neg (by linarith)]; linarith)
      simpa using hev.deriv_eq
    rcases le_abs.mp hz with h | h
    · exact h_pos h
    · exact h_neg (Set.mem_Iic.mpr (by linarith))

private theorem deriv_periodicMollifyKernel_eq_zero_of_le_abs {ε y : ℝ} (hε : 0 < ε)
    (hy : ε ≤ |y|) : deriv (periodicMollifyKernel ε) y = 0 := by
  simpa only [iteratedDeriv_one] using
    iteratedDeriv_eq_zero_of_le_abs (contDiff_periodicMollifyKernel ε) hε
      (fun z hz ↦ periodicMollifyKernel_eq_zero_of_le_abs hε hz) 1 y hy

/-- Unit mass normalization on `[-ε, ε]` for `0 < ε`. -/
theorem intervalIntegral_periodicMollifyKernel {ε : ℝ} (hε : 0 < ε) :
    ∫ y in (-ε)..ε, periodicMollifyKernel ε y = 1 := by
  have h1 : ∫ u in (-1 : ℝ)..1, baseKernel u = 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_).trans
      unitBump.integral_normed
    apply baseKernel_eq_zero_of_one_le_abs
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
    rcases hu with hu | hu
    · rw [abs_of_nonpos (by linarith)]; linarith
    · exact hu.le.trans (le_abs_self u)
  rw [periodicMollifyKernel_eq_of_pos hε, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := baseKernel) (inv_ne_zero hε.ne'),
    smul_eq_mul, inv_inv, mul_neg, inv_mul_cancel₀ hε.ne', ← mul_assoc,
    inv_mul_cancel₀ hε.ne', one_mul, h1]

/-- Unit mass normalization over `ℝ` for `0 < ε`. -/
theorem integral_periodicMollifyKernel {ε : ℝ} (hε : 0 < ε) :
    ∫ y : ℝ, periodicMollifyKernel ε y = 1 := by
  rw [← intervalIntegral_periodicMollifyKernel hε,
    intervalIntegral.integral_of_le (by linarith : -ε ≤ ε)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
  apply periodicMollifyKernel_eq_zero_of_le_abs hε
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
  rcases hy with hy | hy
  · rw [abs_of_nonpos (by linarith)]; linarith
  · exact hy.le.trans (le_abs_self y)

/-- First moment of the derivative kernel: `∫ z in (-ε)..ε, z * K_ε'(z) = -1`. -/
theorem integral_mul_deriv_periodicMollifyKernel {ε : ℝ} (hε : 0 < ε) :
    ∫ z in (-ε)..ε, z * deriv (periodicMollifyKernel ε) z = -1 := by
  have hK1 : ContDiff ℝ 1 (periodicMollifyKernel ε) :=
    (contDiff_periodicMollifyKernel ε).of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := id) (u' := fun _ ↦ 1) (v := periodicMollifyKernel ε)
    (v' := deriv (periodicMollifyKernel ε)) (fun z _ ↦ hasDerivAt_id z)
    (fun z _ ↦ (hK1.differentiable_one z).hasDerivAt) intervalIntegrable_const
    ((hK1.continuous_deriv le_rfl).intervalIntegrable (-ε) ε)
  simp only [id_eq, one_mul] at hibp
  rw [hibp, periodicMollifyKernel_eq_zero_of_le_abs hε (by rw [abs_of_pos hε]),
    periodicMollifyKernel_eq_zero_of_le_abs hε (by rw [abs_neg, abs_of_pos hε]),
    mul_zero, mul_zero, sub_self, zero_sub, intervalIntegral_periodicMollifyKernel hε]

private theorem deriv_periodicMollifyKernel_eq {ε z : ℝ} (hε : 0 < ε) :
    deriv (periodicMollifyKernel ε) z = ε⁻¹ * (ε⁻¹ * deriv baseKernel (ε⁻¹ * z)) := by
  have hd : HasDerivAt (fun w ↦ ε⁻¹ * baseKernel (ε⁻¹ * w))
      (ε⁻¹ * (deriv baseKernel (ε⁻¹ * z) * ε⁻¹)) z :=
    ((((unitBump.contDiff_normed (n := 1) (μ := volume)).differentiable_one (ε⁻¹ * z)).hasDerivAt
      ).comp z (by simpa using (hasDerivAt_id z).const_mul ε⁻¹)).const_mul ε⁻¹
  rw [periodicMollifyKernel_eq_of_pos hε, hd.deriv]; ring

/-- Scale-invariant $L^1$ bound on `z ↦ z * deriv (periodicMollifyKernel ε) z`. -/
theorem exists_const_integral_abs_mul_deriv_periodicMollifyKernel :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε →
      ∫ z in (-ε)..ε, |z * deriv (periodicMollifyKernel ε) z| ≤ C := by
  let I₀ : ℝ := ∫ u in (-1 : ℝ)..1, |u * deriv baseKernel u|
  refine ⟨max 1 I₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {ε} hε ↦ ?_⟩
  have heq : (fun z ↦ |z * deriv (periodicMollifyKernel ε) z|) =
      fun z ↦ ε⁻¹ * |(ε⁻¹ * z) * deriv baseKernel (ε⁻¹ * z)| := funext fun z ↦ by
    rw [deriv_periodicMollifyKernel_eq hε,
      show z * (ε⁻¹ * (ε⁻¹ * deriv baseKernel (ε⁻¹ * z))) =
        ε⁻¹ * ((ε⁻¹ * z) * deriv baseKernel (ε⁻¹ * z)) by ring,
      abs_mul, abs_of_pos (inv_pos.mpr hε)]
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun u ↦ |u * deriv baseKernel u|)
      (inv_ne_zero hε.ne'), smul_eq_mul, inv_inv, mul_neg, inv_mul_cancel₀ hε.ne', ← mul_assoc,
    inv_mul_cancel₀ hε.ne', one_mul]
  exact le_max_right 1 I₀

/-- Scale-invariant $L^2$ bound `∫ z in (-ε)..ε, K_ε(z)^2 ≤ C * ε⁻¹`. -/
theorem exists_const_integral_sq_periodicMollifyKernel :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε →
      ∫ z in (-ε)..ε, periodicMollifyKernel ε z ^ 2 ≤ C * ε⁻¹ := by
  let I₀ : ℝ := ∫ u in (-1 : ℝ)..1, baseKernel u ^ 2
  refine ⟨max 1 I₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {ε} hε ↦ ?_⟩
  have heq : (fun z ↦ periodicMollifyKernel ε z ^ 2) =
      fun z ↦ (ε⁻¹ * ε⁻¹) * baseKernel (ε⁻¹ * z) ^ 2 := funext fun z ↦ by
    rw [periodicMollifyKernel_eq_of_pos hε]; dsimp only; ring
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun u ↦ baseKernel u ^ 2)
      (inv_ne_zero hε.ne'), smul_eq_mul, inv_inv, mul_neg, inv_mul_cancel₀ hε.ne',
    (by field_simp [hε.ne'] : (ε⁻¹ * ε⁻¹) * (ε * I₀) = I₀ * ε⁻¹)]
  exact mul_le_mul_of_nonneg_right (le_max_right 1 I₀) (inv_nonneg.mpr hε.le)

end BumpKernel

/-! ### 2. Truncated Kernel Convolution and Spatial Friedrichs Mollifier -/

section SpatialMollifier

/-- Truncated kernel convolution `∫ z in (-ε)..ε, K z * f (x - z)`. -/
def periodicKernelConv (K : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in (-ε)..ε, K z * f (x - z)

/-- Unfolding identity for `periodicKernelConv`. -/
theorem periodicKernelConv_def (K : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) :
    periodicKernelConv K ε f = fun x ↦ ∫ z in (-ε)..ε, K z * f (x - z) := by rfl

/-- Pointwise evaluation formula for `periodicKernelConv`. -/
@[simp, grind =]
theorem periodicKernelConv_apply (K : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    periodicKernelConv K ε f x = ∫ z in (-ε)..ε, K z * f (x - z) := by rfl

private theorem cont_ii {F : ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    IntervalIntegrable F volume a b := hF.intervalIntegrable a b

private theorem locallyIntegrable_intervalIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr
    ((hf.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)

private theorem intervalIntegrable_kernel_mul_sub {K f : ℝ → ℝ} (hK : Continuous K)
    (hf : LocallyIntegrable f volume) (a b x : ℝ) :
    IntervalIntegrable (fun z ↦ K z * f (x - z)) volume a b := by
  have hf_sub : IntervalIntegrable (fun z ↦ f (x - z)) volume a b := by
    simpa only [sub_sub_cancel] using
      (locallyIntegrable_intervalIntegrable hf (x - a) (x - b)).comp_sub_left x
  exact hf_sub.continuousOn_mul hK.continuousOn

private theorem quasiMeasurePreserving_sub_prod (A B : Set ℝ) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2)
      ((volume.restrict A).prod (volume.restrict B)) volume := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := measurable_fst.sub measurable_snd
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply hm hs]
  have hle : ((volume.restrict A).prod (volume.restrict B))
      ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s) ≤
      (volume.prod volume) ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s) :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self _
  have hzero : (volume.prod volume) ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s) = 0 := by
    rw [Measure.prod_apply (hm hs)]
    have hfun : (fun x : ℝ ↦ volume (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s))) =
        fun _ ↦ 0 := funext fun x ↦ by
      change volume ((fun y : ℝ ↦ x - y) ⁻¹' s) = 0
      rw [(volume.measurePreserving_sub_left x).measure_preimage hs.nullMeasurableSet, h0]
    rw [hfun]; simp
  exact le_antisymm (hle.trans hzero.le) bot_le

private theorem periodic_shift_integral {h : ℝ → ℝ} (hh : Function.Periodic h 1) (z : ℝ) :
    ∫ x in (0 : ℝ)..1, h (x - z) = ∫ x in (0 : ℝ)..1, h x := by
  have hc := intervalIntegral.integral_comp_sub_right (f := h) z (a := 0) (b := 1)
  simp only [zero_sub] at hc; rw [hc]
  simpa only [neg_add_eq_sub, zero_add] using hh.intervalIntegral_add_eq (-z) 0

/-- Periodicity of `periodicKernelConv K ε f` whenever `f` is `1`-periodic. -/
theorem periodic_periodicKernelConv (K : ℝ → ℝ) (ε : ℝ) {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) : Function.Periodic (periodicKernelConv K ε f) 1 := fun x ↦
  intervalIntegral.integral_congr fun z _ ↦ by
    rw [show x + 1 - z = (x - z) + 1 by ring, hper (x - z)]

/-- Additivity of `periodicKernelConv K ε` on locally integrable functions. -/
theorem periodicKernelConv_add {K : ℝ → ℝ} (hK : Continuous K) (ε : ℝ) {f g : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (x : ℝ) :
    periodicKernelConv K ε (f + g) x =
      periodicKernelConv K ε f x + periodicKernelConv K ε g x := by
  dsimp only [periodicKernelConv]; simp_rw [Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_kernel_mul_sub hK hf (-ε) ε x)
    (intervalIntegrable_kernel_mul_sub hK hg (-ε) ε x)

/-- Almost-everywhere congruence of `periodicKernelConv K ε`. -/
theorem periodicKernelConv_congr_ae (K : ℝ → ℝ) (ε : ℝ) {f g : ℝ → ℝ} (h : f =ᵐ[volume] g)
    (x : ℝ) : periodicKernelConv K ε f x = periodicKernelConv K ε g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp h] with
    z hz _
  exact congrArg (K z * ·) hz

/-- Joint product integrability for `(x, z) ↦ K z * f (x - z) * g x` on `(0, 1] × (-ε, ε]`. -/
theorem integrable_periodicKernelConv_prod {K f g : ℝ → ℝ} (hK : Continuous K)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : ℝ × ℝ ↦ K p.2 * f (p.1 - p.2) * g p.1)
      (((volume : Measure ℝ).restrict (Set.Ioc 0 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (-ε) ε))) := by
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_Icc (a := -ε) (b := ε)).exists_isMaxOn
    ⟨0, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩ hK.abs.continuousOn
  let M_K := |K x₀|
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.2 * f (p.1 - p.2) * g p.1)
      (((volume : Measure ℝ).restrict (Set.Ioc 0 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (-ε) ε))) :=
    ((hK.comp continuous_snd).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_prod (Set.Ioc 0 1) (Set.Ioc (-ε) ε)))).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.mono_left
          (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous))
  refine (MeasureTheory.integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ ?_
    simpa only [mul_assoc] using ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
      (intervalIntegrable_kernel_mul_sub hK hf (-ε) ε x)).mul_const (g x)
  · refine (((hg.integrableOn_isCompact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self).abs.const_mul
        (M_K * ∫ u in Set.Icc (-ε) (1 + ε), |f u|)).mono' hmeas.norm.integral_prod_right' ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hsub_i : IntervalIntegrable (fun z ↦ f (x - z)) volume (-ε) ε := by
      simpa only [show x - (x + ε) = -ε by ring, show x - (x - ε) = ε by ring] using
        (locallyIntegrable_intervalIntegrable hf (x + ε) (x - ε)).comp_sub_left x
    have hf_sub_int := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hsub_i).abs
    have hsub_le : ∫ z in Set.Ioc (-ε) ε, |f (x - z)| ≤ ∫ u in Set.Icc (-ε) (1 + ε), |f u| := by
      have heq : ∫ z in (-ε)..ε, |f (x - z)| = ∫ u in (x - ε)..(x + ε), |f u| := by
        simpa [sub_neg_eq_add] using
          intervalIntegral.integral_comp_sub_left (f := fun u ↦ |f u|) x (a := -ε) (b := ε)
      rw [← intervalIntegral.integral_of_le (by linarith : -ε ≤ ε), heq,
        intervalIntegral.integral_of_le (by linarith : x - ε ≤ x + ε)]
      exact setIntegral_mono_set (hf.integrableOn_isCompact isCompact_Icc).abs
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun u hu ↦ ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩)
    calc ∫ z in Set.Ioc (-ε) ε, ‖K z * f (x - z) * g x‖
        ≤ ∫ z in Set.Ioc (-ε) ε, M_K * |g x| * |f (x - z)| := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hf_sub_int.const_mul (M_K * |g x|))
            (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |K z| * |f (x - z)| * |g x|
              ≤ M_K * |f (x - z)| * |g x| := by gcongr; exact hx₀ (Set.Ioc_subset_Icc_self hz)
            _ = M_K * |g x| * |f (x - z)| := by ring
      _ = M_K * |g x| * ∫ z in Set.Ioc (-ε) ε, |f (x - z)| := integral_const_mul _ _
      _ ≤ M_K * |g x| * ∫ u in Set.Icc (-ε) (1 + ε), |f u| := by gcongr
      _ = (M_K * ∫ u in Set.Icc (-ε) (1 + ε), |f u|) * |g x| := by ring

/-- Fubini exchange for `periodicKernelConv K ε f * g` integrated over `[0, 1]`. -/
theorem intervalIntegral_periodicKernelConv_mul {K f g : ℝ → ℝ} (hK : Continuous K)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in (0 : ℝ)..1, periodicKernelConv K ε f x * g x =
      ∫ z in (-ε)..ε, K z * ∫ x in (0 : ℝ)..1, f (x - z) * g x := by
  have hint := integrable_periodicKernelConv_prod hK hf hg hε
  rw [intervalIntegral.integral_of_le zero_le_one]
  have h1 : (∫ x in Set.Ioc 0 1, periodicKernelConv K ε f x * g x) =
      ∫ x in Set.Ioc 0 1, ∫ z in Set.Ioc (-ε) ε, K z * f (x - z) * g x :=
    setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by
      rw [periodicKernelConv_apply, intervalIntegral.integral_of_le (by linarith : -ε ≤ ε),
        mul_comm _ (g x), ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ by ring
  rw [h1, ← MeasureTheory.integral_prod _ hint, MeasureTheory.integral_prod_symm _ hint,
    intervalIntegral.integral_of_le (by linarith : -ε ≤ ε)]
  refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by ring

/-- Spatial Friedrichs mollifier of `f : ℝ → ℝ` at scale `ε > 0`, defined as the convolution
`∫ z in (-ε)..ε, periodicMollifyKernel ε z * f (x - z)` (and `0` when `ε ≤ 0`). -/
def realPeriodicMollify (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < ε then ∫ z in (-ε)..ε, periodicMollifyKernel ε z * f (x - z) else 0

/-- Unfolding identity for `realPeriodicMollify`. -/
theorem realPeriodicMollify_def (ε : ℝ) (f : ℝ → ℝ) :
    realPeriodicMollify ε f = fun x ↦
      if 0 < ε then ∫ z in (-ε)..ε, periodicMollifyKernel ε z * f (x - z) else 0 := by rfl

/-- Pointwise evaluation formula for `realPeriodicMollify`. -/
@[simp, grind =]
theorem realPeriodicMollify_apply (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    realPeriodicMollify ε f x =
      if 0 < ε then ∫ z in (-ε)..ε, periodicMollifyKernel ε z * f (x - z) else 0 := by rfl

/-- Spatial derivative convolution `∫ z in (-ε)..ε, deriv (periodicMollifyKernel ε) z * f (x - z)`
for `ε > 0` (and `0` when `ε ≤ 0`), matching `deriv (realPeriodicMollify ε f)`. -/
def realPeriodicMollifyDeriv (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < ε then ∫ z in (-ε)..ε, deriv (periodicMollifyKernel ε) z * f (x - z) else 0

/-- Unfolding identity for `realPeriodicMollifyDeriv`. -/
theorem realPeriodicMollifyDeriv_def (ε : ℝ) (f : ℝ → ℝ) :
    realPeriodicMollifyDeriv ε f = fun x ↦
      if 0 < ε then ∫ z in (-ε)..ε, deriv (periodicMollifyKernel ε) z * f (x - z) else 0 := by
  rfl

/-- Pointwise evaluation formula for `realPeriodicMollifyDeriv`. -/
@[simp, grind =]
theorem realPeriodicMollifyDeriv_apply (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    realPeriodicMollifyDeriv ε f x =
      if 0 < ε then ∫ z in (-ε)..ε, deriv (periodicMollifyKernel ε) z * f (x - z) else 0 := by
  rfl

private theorem realPeriodicMollify_eq_conv {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) :
    realPeriodicMollify ε f = periodicKernelConv (periodicMollifyKernel ε) ε f :=
  funext fun _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hε hn

private theorem realPeriodicMollifyDeriv_eq_conv {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) :
    realPeriodicMollifyDeriv ε f = periodicKernelConv (deriv (periodicMollifyKernel ε)) ε f :=
  funext fun _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hε hn

/-- Periodicity of `realPeriodicMollify ε f` whenever `f` is `1`-periodic. -/
theorem periodic_realPeriodicMollify (ε : ℝ) {f : ℝ → ℝ} (hper : Function.Periodic f 1) :
    Function.Periodic (realPeriodicMollify ε f) 1 := by
  by_cases hε : 0 < ε
  · rw [realPeriodicMollify_eq_conv hε]; exact periodic_periodicKernelConv _ ε hper
  · intro x; simp only [realPeriodicMollify_apply, hε, ↓reduceIte]

/-- Periodicity of `realPeriodicMollifyDeriv ε f` whenever `f` is `1`-periodic. -/
theorem periodic_realPeriodicMollifyDeriv (ε : ℝ) {f : ℝ → ℝ} (hper : Function.Periodic f 1) :
    Function.Periodic (realPeriodicMollifyDeriv ε f) 1 := by
  by_cases hε : 0 < ε
  · rw [realPeriodicMollifyDeriv_eq_conv hε]; exact periodic_periodicKernelConv _ ε hper
  · intro x; simp only [realPeriodicMollifyDeriv_apply, hε, ↓reduceIte]

/-- Additivity of `realPeriodicMollify ε` on locally integrable functions. -/
theorem realPeriodicMollify_add (ε : ℝ) {f g : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (x : ℝ) :
    realPeriodicMollify ε (f + g) x = realPeriodicMollify ε f x + realPeriodicMollify ε g x := by
  by_cases hε : 0 < ε
  · simp only [realPeriodicMollify_eq_conv hε]
    exact periodicKernelConv_add (contDiff_periodicMollifyKernel ε).continuous ε hf hg x
  · simp only [realPeriodicMollify_apply, hε, ↓reduceIte, add_zero]

/-- Additivity of `realPeriodicMollifyDeriv ε` on locally integrable functions. -/
theorem realPeriodicMollifyDeriv_add (ε : ℝ) {f g : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (x : ℝ) :
    realPeriodicMollifyDeriv ε (f + g) x =
      realPeriodicMollifyDeriv ε f x + realPeriodicMollifyDeriv ε g x := by
  by_cases hε : 0 < ε
  · simp only [realPeriodicMollifyDeriv_eq_conv hε]
    have hKd : Continuous (deriv (periodicMollifyKernel ε)) :=
      ((contDiff_periodicMollifyKernel ε).of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_deriv
        le_rfl
    exact periodicKernelConv_add hKd ε hf hg x
  · simp only [realPeriodicMollifyDeriv_apply, hε, ↓reduceIte, add_zero]

/-- Scalar homogeneity of `realPeriodicMollify ε`. -/
theorem realPeriodicMollify_smul (ε c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    realPeriodicMollify ε (c • f) x = c * realPeriodicMollify ε f x := by
  dsimp only [realPeriodicMollify]; split_ifs
  · simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact intervalIntegral.integral_const_mul c _
  · simp

/-- Preservation of constants by `realPeriodicMollify ε` when `0 < ε`. -/
theorem realPeriodicMollify_const {ε : ℝ} (hε : 0 < ε) (c x : ℝ) :
    realPeriodicMollify ε (fun _ ↦ c) x = c := by
  simp only [realPeriodicMollify_apply, hε, ↓reduceIte]
  simp_rw [mul_comm _ c]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_periodicMollifyKernel hε, mul_one]

/-- Positivity preservation of `realPeriodicMollify ε`. -/
theorem realPeriodicMollify_nonneg (ε : ℝ) {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (x : ℝ) :
    0 ≤ realPeriodicMollify ε f x := by
  dsimp only [realPeriodicMollify]; split_ifs with hε
  · exact intervalIntegral.integral_nonneg (by linarith) fun z _ ↦
      mul_nonneg (periodicMollifyKernel_nonneg ε z) (hf (x - z))
  · exact le_rfl

/-- Uniform $L^\infty$ contraction bound `|realPeriodicMollify ε f x| ≤ M`. -/
theorem abs_realPeriodicMollify_le (ε : ℝ) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, |f y| ≤ M) (x : ℝ) :
    |realPeriodicMollify ε f x| ≤ M := by
  dsimp only [realPeriodicMollify]; split_ifs with hε
  · have hK : Continuous (periodicMollifyKernel ε) := (contDiff_periodicMollifyKernel ε).continuous
    have hmeas : AEStronglyMeasurable (fun z ↦ periodicMollifyKernel ε z * f (x - z))
        (volume.restrict (Set.Icc (-ε) ε)) :=
      hK.aestronglyMeasurable.mul (hf.comp_quasiMeasurePreserving
        ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.mono_left
          Measure.restrict_le_self.absolutelyContinuous))
    have hint : IntervalIntegrable (fun z ↦ periodicMollifyKernel ε z * f (x - z))
        volume (-ε) ε :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr <|
        Integrable.mono' ((hK.mul_const M).continuousOn.integrableOn_Icc) hmeas
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (periodicMollifyKernel_nonneg ε z)]
            exact mul_le_mul_of_nonneg_left (hb (x - z)) (periodicMollifyKernel_nonneg ε z))
    calc |∫ z in (-ε)..ε, periodicMollifyKernel ε z * f (x - z)|
        ≤ ∫ z in (-ε)..ε, |periodicMollifyKernel ε z * f (x - z)| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ z in (-ε)..ε, periodicMollifyKernel ε z * M :=
          intervalIntegral.integral_mono_on (by linarith) hint.abs
            ((hK.mul_const M).intervalIntegrable (-ε) ε) fun z _ ↦ by
              rw [abs_mul, abs_of_nonneg (periodicMollifyKernel_nonneg ε z)]
              exact mul_le_mul_of_nonneg_left (hb (x - z)) (periodicMollifyKernel_nonneg ε z)
      _ = M := by
          simp_rw [mul_comm (periodicMollifyKernel ε _) M]
          rw [intervalIntegral.integral_const_mul, intervalIntegral_periodicMollifyKernel hε,
            mul_one]
  · simpa using hM

/-- Almost-everywhere congruence of `realPeriodicMollify ε`. -/
theorem realPeriodicMollify_congr_ae (ε : ℝ) {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (x : ℝ) :
    realPeriodicMollify ε f x = realPeriodicMollify ε g x := by
  by_cases hε : 0 < ε
  · simp only [realPeriodicMollify_eq_conv hε]; exact periodicKernelConv_congr_ae _ ε h x
  · simp only [realPeriodicMollify_apply, hε, ↓reduceIte]

/-- Almost-everywhere congruence of `realPeriodicMollifyDeriv ε`. -/
theorem realPeriodicMollifyDeriv_congr_ae (ε : ℝ) {f g : ℝ → ℝ} (h : f =ᵐ[volume] g)
    (x : ℝ) : realPeriodicMollifyDeriv ε f x = realPeriodicMollifyDeriv ε g x := by
  by_cases hε : 0 < ε
  · simp only [realPeriodicMollifyDeriv_eq_conv hε]; exact periodicKernelConv_congr_ae _ ε h x
  · simp only [realPeriodicMollifyDeriv_apply, hε, ↓reduceIte]

/-- $L^2([0, 1])$ self-adjointness of `realPeriodicMollify ε` on `1`-periodic functions. -/
theorem realPeriodicMollify_self_adjoint (ε : ℝ) {f g : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (hpf : Function.Periodic f 1)
    (hpg : Function.Periodic g 1) :
    ∫ x in (0 : ℝ)..1, realPeriodicMollify ε f x * g x =
      ∫ x in (0 : ℝ)..1, f x * realPeriodicMollify ε g x := by
  by_cases hε : 0 < ε
  · simp only [realPeriodicMollify_eq_conv hε]
    have hK : Continuous (periodicMollifyKernel ε) := (contDiff_periodicMollifyKernel ε).continuous
    rw [intervalIntegral_periodicKernelConv_mul hK hf hg hε]
    simp_rw [mul_comm (f _) (periodicKernelConv _ ε g _)]
    rw [intervalIntegral_periodicKernelConv_mul hK hg hf hε]
    have hshift : ∀ z : ℝ, ∫ x in (0 : ℝ)..1, f (x - z) * g x =
        ∫ u in (0 : ℝ)..1, f u * g (u + z) := fun z ↦ by
      have hper : Function.Periodic (fun u ↦ f u * g (u + z)) 1 := fun u ↦ by
        dsimp only; rw [hpf u, show u + 1 + z = (u + z) + 1 by ring, hpg (u + z)]
      have hs := periodic_shift_integral hper z
      simp only [sub_add_cancel] at hs
      exact hs
    simp_rw [hshift, mul_comm (g _) (f _)]
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun z ↦ periodicMollifyKernel ε z * ∫ u in (0 : ℝ)..1, f u * g (u - z))
      (a := -ε) (b := ε)
    simp only [neg_neg] at hneg; rw [← hneg]
    exact intervalIntegral.integral_congr fun z _ ↦ by
      simp only [periodicMollifyKernel_even, sub_neg_eq_add]
  · simp only [realPeriodicMollify_apply, hε, ↓reduceIte, zero_mul, mul_zero]

private theorem hasDerivAt_comp_sub_const {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    HasDerivAt (fun t ↦ f (t - y)) (deriv f (x - y)) x := by
  simpa [Function.comp_def] using (hf (x - y)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const y)

private theorem convK_eq_fixed_interval {K : ℝ → ℝ} (hK : Continuous K) {ε : ℝ} (hε : 0 < ε)
    (hsupp : ∀ z, ε ≤ |z| → K z = 0) {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {x₀ x : ℝ} (hx : x ∈ Set.Ioo (x₀ - 1) (x₀ + 1)) :
    periodicKernelConv K ε f x = ∫ y in (x₀ - 1 - ε)..(x₀ + 1 + ε), K (x - y) * f y := by
  let a := x₀ - 1 - ε; let b := x₀ + 1 + ε
  have hsub := intervalIntegral.integral_comp_sub_left (f := fun y ↦ K (x - y) * f y) x
    (a := -ε) (b := ε)
  simp only [sub_sub_cancel, sub_neg_eq_add] at hsub
  have hF_int : ∀ c d : ℝ, IntervalIntegrable (fun y ↦ K (x - y) * f y) volume c d := fun c d ↦
    (locallyIntegrable_intervalIntegrable hf c d).continuousOn_mul
      (by fun_prop : Continuous fun y ↦ K (x - y)).continuousOn
  have hL : ∫ y in a..(x - ε), K (x - y) * f y = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := x - ε) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by linarith [hx.1]), Set.mem_Icc] at hy
    simp [hsupp (x - y) (le_trans (by linarith [hy.2]) (le_abs_self _))]
  have hR : ∫ y in (x + ε)..b, K (x - y) * f y = 0 := by
    rw [← intervalIntegral.integral_zero (a := x + ε) (b := b) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by linarith [hx.2]), Set.mem_Icc] at hy
    simp [hsupp (x - y) (by rw [abs_of_nonpos (by linarith [hy.1])]; linarith [hy.1])]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hF_int a (x - ε))
    (hF_int (x - ε) (x + ε))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hF_int a (x + ε))
    (hF_int (x + ε) b)
  dsimp only [periodicKernelConv]; rw [hsub, ← h2, ← h1, hL, hR, zero_add, add_zero]

private theorem hasDerivAt_convK {K : ℝ → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K) {ε : ℝ}
    (hε : 0 < ε) (hsupp : ∀ z, ε ≤ |z| → K z = 0) {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (x₀ : ℝ) :
    HasDerivAt (periodicKernelConv K ε f) (periodicKernelConv (deriv K) ε f x₀) x₀ := by
  let a := x₀ - 1 - ε; let b := x₀ + 1 + ε; let s := Set.Ioo (x₀ - 1) (x₀ + 1)
  have hs : s ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hK1 : ContDiff ℝ 1 K := hK.of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hK_diff : Differentiable ℝ K := hK1.differentiable_one
  have hK_cont : Continuous K := hK1.continuous
  have hKd_cont : Continuous (deriv K) := hK1.continuous_deriv le_rfl
  have hKd_supp : ∀ z, ε ≤ |z| → deriv K z = 0 := fun z hz ↦ by
    simpa only [iteratedDeriv_one] using iteratedDeriv_eq_zero_of_le_abs hK hε hsupp 1 z hz
  obtain ⟨w₀, _, hw₀⟩ :=
    (isCompact_Icc (a := (x₀ - 1) - b) (b := (x₀ + 1) - a)).exists_isMaxOn
      ⟨0, Set.mem_Icc.mpr ⟨by dsimp only [a, b]; linarith, by dsimp only [a, b]; linarith⟩⟩
      hKd_cont.abs.continuousOn
  let M := |deriv K w₀|
  have hF_int : ∀ x : ℝ, IntervalIntegrable (fun y ↦ K (x - y) * f y) volume a b := fun x ↦
    (locallyIntegrable_intervalIntegrable hf a b).continuousOn_mul
      (by fun_prop : Continuous fun y ↦ K (x - y)).continuousOn
  have hF'_int : IntervalIntegrable (fun y ↦ deriv K (x₀ - y) * f y) volume a b :=
    (locallyIntegrable_intervalIntegrable hf a b).continuousOn_mul
      (by fun_prop : Continuous fun y ↦ deriv K (x₀ - y)).continuousOn
  have ha_le_b : a ≤ b := by dsimp only [a, b]; linarith
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun y ↦ K (x - y) * f y) (volume.restrict (Ι a b)) :=
    Eventually.of_forall fun x ↦ by
      rw [Set.uIoc_of_le ha_le_b]; exact (hF_int x).1.aestronglyMeasurable
  have hF'_meas :
      AEStronglyMeasurable (fun y ↦ deriv K (x₀ - y) * f y) (volume.restrict (Ι a b)) := by
    rw [Set.uIoc_of_le ha_le_b]; exact hF'_int.1.aestronglyMeasurable
  have h_lip : ∀ᵐ y ∂volume, y ∈ Ι a b →
      LipschitzOnWith (Real.nnabs (M * |f y|)) (fun x ↦ K (x - y) * f y) s := by
    refine Eventually.of_forall fun y hy ↦
      lipschitzOnWith_iff_dist_le_mul.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [Set.uIoc_of_le ha_le_b, Set.mem_Ioc] at hy
    have hmvt := (convex_Ioo (x₀ - 1) (x₀ + 1)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (hasDerivAt_comp_sub_const hK_diff t y).differentiableAt)
      (fun t ht ↦ by
        rw [(hasDerivAt_comp_sub_const hK_diff t y).deriv, Real.norm_eq_abs]
        exact hw₀ (Set.mem_Icc.mpr ⟨by linarith [ht.1, hy.2], by linarith [ht.2, hy.1]⟩))
      hx₂ hx₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)), Real.dist_eq,
      Real.dist_eq, ← sub_mul, abs_mul]
    calc |K (x₁ - y) - K (x₂ - y)| * |f y| ≤ (M * |x₁ - x₂|) * |f y| :=
          mul_le_mul_of_nonneg_right hmvt (abs_nonneg _)
      _ = M * |f y| * |x₁ - x₂| := by ring
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip hs hF_meas (hF_int x₀)
    hF'_meas h_lip ((locallyIntegrable_intervalIntegrable hf a b).abs.const_mul M)
    (Eventually.of_forall fun y _ ↦ (hasDerivAt_comp_sub_const hK_diff x₀ y).mul_const (f y))).2
  rw [(convK_eq_fixed_interval hKd_cont hε hKd_supp hf
    (Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩)).symm] at hmain
  exact hmain.congr_of_eventuallyEq (by
    filter_upwards [hs] with x hx; exact convK_eq_fixed_interval hK_cont hε hsupp hf hx)

private theorem contDiff_nat_convK {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (n : ℕ) :
    ∀ K : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) K → (∀ z, ε ≤ |z| → K z = 0) →
      ContDiff ℝ n (periodicKernelConv K ε f) := by
  induction n with
  | zero =>
    intro K hK hsupp
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x₀ ↦
      (hasDerivAt_convK hK hε hsupp hf x₀).continuousAt
  | succ n ih =>
    intro K hK hsupp
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x₀ ↦ (hasDerivAt_convK hK hε hsupp hf x₀).differentiableAt,
      fun h ↦ absurd h (by simp), ?_⟩
    rw [show deriv (periodicKernelConv K ε f) = periodicKernelConv (deriv K) ε f from
      funext fun x₀ ↦ (hasDerivAt_convK hK hε hsupp hf x₀).deriv]
    exact ih (deriv K) (contDiff_infty_iff_deriv.mp hK).2 fun z hz ↦ by
      simpa only [iteratedDeriv_one] using iteratedDeriv_eq_zero_of_le_abs hK hε hsupp 1 z hz

/-- Smoothness (`C^∞`) of `realPeriodicMollify ε f` for locally integrable `f`. -/
theorem contDiff_realPeriodicMollify (ε : ℝ) {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (realPeriodicMollify ε f) := by
  by_cases hε : 0 < ε
  · rw [realPeriodicMollify_eq_conv hε]
    exact contDiff_infty.mpr fun n ↦ contDiff_nat_convK hε hf n (periodicMollifyKernel ε)
      (contDiff_periodicMollifyKernel ε) (fun z hz ↦ periodicMollifyKernel_eq_zero_of_le_abs hε hz)
  · have hz : realPeriodicMollify ε f = fun _ ↦ 0 :=
      funext fun x ↦ by simp only [realPeriodicMollify_apply, hε, ↓reduceIte]
    rw [hz]; exact contDiff_const

/-- Continuity of `realPeriodicMollifyDeriv ε f` for locally integrable `f`. -/
theorem continuous_realPeriodicMollifyDeriv (ε : ℝ) {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) : Continuous (realPeriodicMollifyDeriv ε f) := by
  by_cases hε : 0 < ε
  · rw [realPeriodicMollifyDeriv_eq_conv hε]
    exact contDiff_zero.mp (contDiff_nat_convK hε hf 0 (deriv (periodicMollifyKernel ε))
      (contDiff_infty_iff_deriv.mp (contDiff_periodicMollifyKernel ε)).2
      (fun z hz ↦ deriv_periodicMollifyKernel_eq_zero_of_le_abs hε hz))
  · have hz : realPeriodicMollifyDeriv ε f = fun _ ↦ 0 :=
      funext fun x ↦ by simp only [realPeriodicMollifyDeriv_apply, hε, ↓reduceIte]
    rw [hz]; exact continuous_const

/-- Pointwise differentiability of `realPeriodicMollify ε f` with derivative
`realPeriodicMollifyDeriv`. -/
theorem hasDerivAt_realPeriodicMollify (ε : ℝ) {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (x : ℝ) : HasDerivAt (realPeriodicMollify ε f) (realPeriodicMollifyDeriv ε f x) x := by
  by_cases hε : 0 < ε
  · rw [realPeriodicMollify_eq_conv hε, realPeriodicMollifyDeriv_eq_conv hε]
    exact hasDerivAt_convK (contDiff_periodicMollifyKernel ε) hε
      (fun z hz ↦ periodicMollifyKernel_eq_zero_of_le_abs hε hz) hf x
  · have hz1 : realPeriodicMollify ε f = fun _ ↦ 0 :=
      funext fun y ↦ by simp only [realPeriodicMollify_apply, hε, ↓reduceIte]
    have hz2 : realPeriodicMollifyDeriv ε f x = 0 := by
      simp only [realPeriodicMollifyDeriv_apply, hε, ↓reduceIte]
    rw [hz1, hz2]; exact hasDerivAt_const x 0

/-- Derivative identity `deriv (realPeriodicMollify ε f) x = realPeriodicMollifyDeriv ε f x`. -/
theorem deriv_realPeriodicMollify (ε : ℝ) {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (x : ℝ) :
    deriv (realPeriodicMollify ε f) x = realPeriodicMollifyDeriv ε f x :=
  (hasDerivAt_realPeriodicMollify ε hf x).deriv

/-- Commutation of mollification and differentiation for `C^1` functions. -/
theorem realPeriodicMollify_deriv (ε : ℝ) {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y)
    (hc' : Continuous f') (x : ℝ) :
    realPeriodicMollifyDeriv ε f x = realPeriodicMollify ε f' x := by
  by_cases hε : 0 < ε
  · simp only [realPeriodicMollifyDeriv_apply, realPeriodicMollify_apply, hε, ↓reduceIte]
    have hK1 : ContDiff ℝ 1 (periodicMollifyKernel ε) :=
      (contDiff_periodicMollifyKernel ε).of_le (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := periodicMollifyKernel ε) (u' := deriv (periodicMollifyKernel ε))
      (v := fun z ↦ f (x - z)) (v' := fun z ↦ -f' (x - z))
      (fun z _ ↦ (hK1.differentiable_one z).hasDerivAt)
      (fun z _ ↦ by
        simpa [Function.comp_def, mul_neg, mul_one] using
          (hf (x - z)).comp z ((hasDerivAt_id z).const_sub x))
      ((hK1.continuous_deriv le_rfl).intervalIntegrable (-ε) ε)
      (cont_ii (by fun_prop) (-ε) ε)
    rw [periodicMollifyKernel_eq_zero_of_le_abs hε (by rw [abs_of_pos hε]),
      periodicMollifyKernel_eq_zero_of_le_abs hε (by rw [abs_neg, abs_of_pos hε]),
      zero_mul, zero_mul, sub_self, zero_sub] at hibp
    simp_rw [mul_neg] at hibp; rw [intervalIntegral.integral_neg] at hibp; linarith
  · simp only [realPeriodicMollifyDeriv_apply, realPeriodicMollify_apply, hε, ↓reduceIte]

private theorem periodic_uniformContinuous {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) :
    ∀ δ > 0, ∃ η > 0, ∀ x y : ℝ, |x - y| < η → |f x - f y| < δ := by
  intro δ hδ
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hc.continuousOn)
    δ hδ
  refine ⟨min (1 / 2 : ℝ) η, lt_min (by norm_num) hη, fun x y hxy ↦ ?_⟩
  let n : ℤ := Int.floor x
  have hn0 : (0 : ℝ) ≤ x - n := sub_nonneg.mpr (Int.floor_le x)
  have hn1 : x - n < 1 := by linarith [Int.lt_floor_add_one x]
  rcases abs_lt.mp (lt_of_lt_of_le hxy (min_le_left _ _)) with ⟨_, _⟩
  have hper_eq : ∀ z : ℝ, f (z - n) = f z := fun z ↦ by
    simpa only [mul_one] using hper.sub_int_mul_eq n
  rw [← hper_eq x, ← hper_eq y, ← Real.dist_eq]
  exact huc (x - n) ⟨by linarith, by linarith⟩ (y - n) ⟨by linarith, by linarith⟩
    (by rw [Real.dist_eq, show (x - n) - (y - n) = x - y by ring]
        exact lt_of_lt_of_le hxy (min_le_right _ _))

/-- Uniform convergence `realPeriodicMollify ε f → f` as `ε → 0⁺` for continuous `1`-periodic
`f`. -/
theorem tendsto_realPeriodicMollify_uniform {f : ℝ → ℝ} (hc : Continuous f)
    (hper : Function.Periodic f 1) :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x, |realPeriodicMollify ε f x - f x| < δ := by
  intro δ hδ
  obtain ⟨η, hη, huc⟩ := periodic_uniformContinuous hc hper (δ / 2) (by positivity)
  refine ⟨η, hη, fun ε hε x ↦ ?_⟩
  simp only [Set.mem_Ioo] at hε
  simp only [realPeriodicMollify_apply, hε.1, ↓reduceIte]
  have hK : Continuous (periodicMollifyKernel ε) := (contDiff_periodicMollifyKernel ε).continuous
  have h1 : f x = ∫ z in (-ε)..ε, periodicMollifyKernel ε z * f x := by
    simp_rw [mul_comm (periodicMollifyKernel ε _) (f x)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_periodicMollifyKernel hε.1, mul_one]
  have heq : (∫ z in (-ε)..ε, periodicMollifyKernel ε z * f (x - z)) - f x =
      ∫ z in (-ε)..ε, periodicMollifyKernel ε z * (f (x - z) - f x) := by
    have hsub := intervalIntegral.integral_sub
      (intervalIntegrable_kernel_mul_sub hK hc.locallyIntegrable (-ε) ε x)
      ((hK.mul_const (f x)).intervalIntegrable (-ε) ε)
    simp_rw [← mul_sub] at hsub; rw [hsub, ← h1]
  rw [heq]
  calc |∫ z in (-ε)..ε, periodicMollifyKernel ε z * (f (x - z) - f x)|
      ≤ ∫ z in (-ε)..ε, |periodicMollifyKernel ε z * (f (x - z) - f x)| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith [hε.1])
    _ ≤ ∫ z in (-ε)..ε, periodicMollifyKernel ε z * (δ / 2) := by
        refine intervalIntegral.integral_mono_on (by linarith [hε.1])
          (cont_ii (by fun_prop) (-ε) ε).abs
          ((hK.mul_const _).intervalIntegrable (-ε) ε) fun z hz ↦ ?_
        rw [abs_mul, abs_of_nonneg (periodicMollifyKernel_nonneg ε z)]
        refine mul_le_mul_of_nonneg_left (huc (x - z) x ?_).le (periodicMollifyKernel_nonneg ε z)
        rw [show (x - z) - x = -z by ring, abs_neg]
        exact lt_of_le_of_lt (abs_le.mpr ⟨hz.1, hz.2⟩) hε.2
    _ = δ / 2 := by
        simp_rw [mul_comm (periodicMollifyKernel ε _) (δ / 2)]
        rw [intervalIntegral.integral_const_mul, intervalIntegral_periodicMollifyKernel hε.1,
          mul_one]
    _ < δ := half_lt_self hδ

end SpatialMollifier

end UnitAddTorus
