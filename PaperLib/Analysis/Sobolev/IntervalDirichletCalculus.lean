module

public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.Spectrum.Interval.Basic
import TauCeti.Analysis.PDE.Spectrum.Interval.SineBasis
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Dirichlet Poincaré, $L^\infty$, Agmon, and Cubic Sobolev Calculus

This module develops sharp first-order Sobolev inequalities and integration-by-parts identities on
bounded open intervals `(a, b)` (`a < b`) in `TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2`:

1. **Sharp 1D Dirichlet Poincaré inequality**: transferring the first Dirichlet eigenvalue
   `(π / (b - a))²` of `-Δ` on `(a, b)` yields `(π / (b - a))² ‖u‖_{L²}² ≤ ‖u'‖_{L²}²` for every
   `u ∈ W^{1,2}_0(a, b)`.
2. **Dirichlet $L^\infty$ and Agmon inequalities**: for `u ∈ W^{1,2}_0(a, b)` with continuous
   representative `ũ`, `‖ũ‖_{C([a,b])} ≤ √(b - a) ‖u'‖_{L²}` and
   `‖ũ‖_{C([a,b])}² ≤ 2 ‖u‖_{L²} ‖u'‖_{L²}`.
3. **One-dimensional `W^{1,2}(a, b)` integration by parts and cubic identities**: bilinear,
   self-pairing, cubic, and affine-weighted cubic integration-by-parts identities on `(a, b)` and
   `(0, L)`.

## Main declarations

* `IntervalSobolev.pi_div_sub_sq_mul_norm_value_sq_le_norm_gradient_sq`,
  `IntervalSobolev.norm_value_sq_le_sub_div_pi_sq_mul_norm_gradient_sq`: sharp 1D Dirichlet Poincaré
  inequality on `w1p0Submodule`.
* `IntervalSobolev.intervalRepresentativeL_left_of_mem_w1p0Submodule`,
  `IntervalSobolev.intervalRepresentativeL_right_of_mem_w1p0Submodule`: boundary trace vanishing
  on `w1p0Submodule`.
* `IntervalSobolev.intervalRepresentativeL_sq_le_sub_mul_norm_gradient_sq`,
  `IntervalSobolev.norm_intervalRepresentativeL_le_sqrt_sub_mul_norm_gradient`,
  `IntervalSobolev.norm_intervalRepresentativeL_le_sqrt_mul_norm_gradient_Ioo_zero`: Dirichlet
  $L^\infty$ bounds on `w1p0Submodule`.
* `IntervalSobolev.intervalRepresentativeL_sq_le_two_mul_norm_value_mul_norm_gradient`,
  `IntervalSobolev.norm_intervalRepresentativeL_sq_le_two_mul_norm_value_mul_norm_gradient`,
`IntervalSobolev.norm_intervalRepresentativeL_sq_le_two_mul_norm_value_mul_norm_gradient_Ioo_zero`:
  Dirichlet Agmon inequalities on `w1p0Submodule`.
* `IntervalSobolev.setIntegral_value_mul_gradient_add_gradient_mul_value`,
  `IntervalSobolev.setIntegral_value_mul_gradient_eq_sub`,
  `IntervalSobolev.setIntegral_value_mul_gradient_eq_half_sub_sq`,
  `IntervalSobolev.three_mul_setIntegral_value_sq_mul_gradient_eq_sub_pow_three`,
  `IntervalSobolev.setIntegral_value_sq_mul_gradient_eq_zero`,
  `IntervalSobolev.three_mul_setIntegral_affine_mul_value_sq_mul_gradient`,
  `IntervalSobolev.three_mul_setIntegral_sub_mul_value_sq_mul_gradient`: 1D `W^{1,2}` integration
  by parts and cubic identities.

## References

* Victor Hugo Gonzalez Martinez, Juan Ricardo Muñoz, *Feedback boundary stabilization for the
  Hirota-Satsuma system with time-delay*, arXiv:2408.15705 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Gradient InnerProductSpace Interval Real Topology
open TauCeti TauCeti.PDE

namespace IntervalSobolev

section

variable {a b L : ℝ}

local instance instIsFiniteMeasureIooIntervalDirichlet :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-- Linear isometry identifying `ℝ` with `EuclideanSpace ℝ (Fin 1)`. -/
private def scalarToEuclid1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private lemma scalarToEuclid1_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    scalarToEuclid1.symm x = x 0 := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i
  exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (x 0) 0).symm

private lemma coe_intervalDomain_eq_preimage_Ioo :
    (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) =
      scalarToEuclid1.symm.toAffineIsometryEquiv ⁻¹'
        ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ) := by
  ext x
  simp only [SetLike.mem_coe, mem_intervalDomain, mem_preimage, Opens.coe_mk,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv, scalarToEuclid1_symm_apply]

/-- Clamped continuous representative extension `t ↦ ũ (projIcc a b hab.le t)`. -/
private def clampedRep (hab : a < b) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : ℝ) : ℝ :=
  W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)

private lemma clampedRep_ac (hab : a < b) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    AbsolutelyContinuousOnInterval (clampedRep hab u) a b :=
  W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u

private lemma clampedRep_ae_hasDerivAt (hab : a < b) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (clampedRep hab u) (W1p.gradient u t) t :=
  W1p.ae_hasDerivAt_intervalRepresentativeL hab u

private lemma clampedRep_left (hab : a < b) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    clampedRep hab u a = W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ := by
  simp only [clampedRep, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)]

private lemma clampedRep_right (hab : a < b) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    clampedRep hab u b = W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ := by
  simp only [clampedRep, projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)]

/-! ### Sharp 1D Dirichlet Poincaré, $L^\infty$, and Agmon inequalities -/

/-- **Sharp 1D Dirichlet Poincaré inequality on `(a, b)`.**
For `a < b` and `u ∈ W^{1,2}_0(a, b)`,
`(π / (b - a)) ^ 2 * ‖W1p.value u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2`. -/
theorem pi_div_sub_sq_mul_norm_value_sq_le_norm_gradient_sq (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    (π / (b - a)) ^ 2 * ‖W1p.value u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
  let U : W1p volume (intervalDomain a b) 2 :=
    W1p.compAffineIsometryEquivL scalarToEuclid1.symm.toAffineIsometryEquiv
      coe_intervalDomain_eq_preimage_Ioo u
  have hU0 : U ∈ w1p0Submodule volume (intervalDomain a b) 2 :=
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule
      scalarToEuclid1.symm.toAffineIsometryEquiv coe_intervalDomain_eq_preimage_Ioo hu
  have hspec := (isGreatest_mul_norm_value_sq_le_energyFormH1_intervalDomain hab).1 ⟨U, hU0⟩
  have hpre : (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) =
      scalarToEuclid1.symm ⁻¹' Ioo a b := by
    ext x
    simp only [SetLike.mem_coe, mem_intervalDomain, mem_preimage, scalarToEuclid1_symm_apply]
  have hmp : MeasurePreserving scalarToEuclid1.symm
      (volume.restrict (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))))
      (volume.restrict (Ioo a b)) := by
    have h1 := scalarToEuclid1.symm.measurePreserving.restrict_preimage
      (measurableSet_Ioo (a := a) (b := b))
    rwa [← hpre] at h1
  have hval : ‖W1p.value U‖ ^ 2 = ‖W1p.value u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value U),
      ← Lp.integral_norm_sq_eq_norm_sq (W1p.value u)]
    have hae : (fun x ↦ ‖W1p.value U x‖ ^ 2) =ᵐ[volume.restrict (intervalDomain a b)]
        fun x ↦ ‖W1p.value u (scalarToEuclid1.symm x)‖ ^ 2 := by
      filter_upwards [W1p.value_compAffineIsometryEquivL_ae
        scalarToEuclid1.symm.toAffineIsometryEquiv coe_intervalDomain_eq_preimage_Ioo u] with x hx
      rw [hx]
      rfl
    rw [integral_congr_ae hae]
    exact hmp.integral_comp scalarToEuclid1.symm.toHomeomorph.measurableEmbedding
      (fun t ↦ ‖W1p.value u t‖ ^ 2)
  have henergy : energyFormH1 (fun _ ↦ 1) 0 0 U U = ‖W1p.gradient u‖ ^ 2 := by
    rw [energyFormH1_zero_zero_eq_setIntegral,
      ← Lp.integral_norm_sq_eq_norm_sq (W1p.gradient u)]
    have hae : (fun x ↦ matrixBilinearForm (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (W1p.gradient U x) (W1p.gradient U x)) =ᵐ[volume.restrict (intervalDomain a b)]
        fun x ↦ ‖W1p.gradient u (scalarToEuclid1.symm x)‖ ^ 2 := by
      filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae
        scalarToEuclid1.symm.toAffineIsometryEquiv coe_intervalDomain_eq_preimage_Ioo u] with x hx
      rw [matrixBilinearForm_one_apply]
      have hdot : (W1p.gradient U x).ofLp ⬝ᵥ (W1p.gradient U x).ofLp = ‖W1p.gradient U x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [hdot, hx, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    rw [integral_congr_ae hae]
    exact hmp.integral_comp scalarToEuclid1.symm.toHomeomorph.measurableEmbedding
      (fun t ↦ ‖W1p.gradient u t‖ ^ 2)
  rwa [hval, henergy] at hspec

/-- **Sharp 1D Dirichlet Poincaré inequality (inverted constant form) on `(a, b)`.**
For `a < b` and `u ∈ W^{1,2}_0(a, b)`,
`‖W1p.value u‖ ^ 2 ≤ ((b - a) / π) ^ 2 * ‖W1p.gradient u‖ ^ 2`. -/
theorem norm_value_sq_le_sub_div_pi_sq_mul_norm_gradient_sq (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖W1p.value u‖ ^ 2 ≤ ((b - a) / π) ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
  have h := pi_div_sub_sq_mul_norm_value_sq_le_norm_gradient_sq hab hu
  have hba : 0 < b - a := sub_pos.2 hab
  have hpi : 0 < π := Real.pi_pos
  have hc : 0 < ((b - a) / π) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hc.le
  have hid : ((b - a) / π) ^ 2 * ((π / (b - a)) ^ 2 * ‖W1p.value u‖ ^ 2) = ‖W1p.value u‖ ^ 2 := by
    field_simp [hba.ne', hpi.ne']
  rwa [hid] at hmul

/-- **Sharp 1D Dirichlet Poincaré inequality on `(0, L)`.** -/
theorem pi_div_sq_mul_norm_value_sq_le_norm_gradient_sq_Ioo_zero (hL : 0 < L)
    {u : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    (π / L) ^ 2 * ‖W1p.value u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
  simpa only [sub_zero] using pi_div_sub_sq_mul_norm_value_sq_le_norm_gradient_sq hL hu

/-- **Sharp 1D Dirichlet Poincaré inequality (inverted constant form) on `(0, L)`.** -/
theorem norm_value_sq_le_div_pi_sq_mul_norm_gradient_sq_Ioo_zero (hL : 0 < L)
    {u : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    ‖W1p.value u‖ ^ 2 ≤ (L / π) ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
  simpa only [sub_zero] using norm_value_sq_le_sub_div_pi_sq_mul_norm_gradient_sq hL hu

/-- Left-endpoint trace vanishing for `u ∈ w1p0Submodule` on `(a, b)`. -/
theorem intervalRepresentativeL_left_of_mem_w1p0Submodule {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
  have h := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hu
  rw [W1p.intervalTraceL_apply] at h
  exact congrArg Prod.fst h

/-- Right-endpoint trace vanishing for `u ∈ w1p0Submodule` on `(a, b)`. -/
theorem intervalRepresentativeL_right_of_mem_w1p0Submodule {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
  have h := W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hu
  rw [W1p.intervalTraceL_apply] at h
  exact congrArg Prod.snd h

/-- **Pointwise Dirichlet squared bound on `W^{1,2}_0(a, b)`.**
For `a < b`, `u ∈ W^{1,2}_0(a, b)`, and `x ∈ [a, b]`,
`(W1p.intervalRepresentativeL hab u x) ^ 2 ≤ (b - a) * ‖W1p.gradient u‖ ^ 2`. -/
theorem intervalRepresentativeL_sq_le_sub_mul_norm_gradient_sq (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (x : Icc a b) :
    (W1p.intervalRepresentativeL hab u x) ^ 2 ≤ (b - a) * ‖W1p.gradient u‖ ^ 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u
    ⟨a, left_mem_Icc.2 hab.le⟩ x
  rw [intervalRepresentativeL_left_of_mem_w1p0Submodule hab hu, sub_zero] at hftc
  have hsub : Ioc a x.val ⊆ Ioc a b := Ioc_subset_Ioc_right x.property.2
  have hgIoo : IntegrableOn (fun s ↦ ‖W1p.gradient u s‖) (Ioo a b) volume :=
    ((Lp.memLp (W1p.gradient u)).integrable (by simp)).norm
  have hgIoc : IntegrableOn (fun s ↦ ‖W1p.gradient u s‖) (Ioc a b) volume := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hL1 : |W1p.intervalRepresentativeL hab u x| ≤ Real.sqrt (b - a) * ‖W1p.gradient u‖ := by
    calc |W1p.intervalRepresentativeL hab u x|
        = ‖∫ s in a..x.val, W1p.gradient u s‖ := by rw [← hftc, Real.norm_eq_abs]
      _ ≤ ∫ s in a..x.val, ‖W1p.gradient u s‖ := norm_integral_le_integral_norm x.property.1
      _ = ∫ s in Ioc a x.val, ‖W1p.gradient u s‖ := integral_of_le x.property.1
      _ ≤ ∫ s in Ioc a b, ‖W1p.gradient u s‖ :=
          setIntegral_mono_set hgIoc (ae_of_all _ fun _ ↦ norm_nonneg _) hsub.eventuallySubset
      _ = ∫ s in Ioo a b, ‖W1p.gradient u s‖ := integral_Ioc_eq_integral_Ioo
      _ ≤ (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal * ‖W1p.gradient u‖ := by
          have h := Lp.integral_norm_le_mul_norm (W1p.gradient u)
          simpa only [Measure.restrict_apply_univ, Opens.coe_mk, Real.volume_Ioo] using h
      _ = Real.sqrt (b - a) * ‖W1p.gradient u‖ := by
          rw [ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
            ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hba.le, Real.sqrt_eq_rpow]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hL1 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt hba.le] at hsq

/-- **Supremum Dirichlet $L^\infty$ bound on `W^{1,2}_0(a, b)`.**
For `a < b` and `u ∈ W^{1,2}_0(a, b)`,
`‖W1p.intervalRepresentativeL hab u‖ ≤ Real.sqrt (b - a) * ‖W1p.gradient u‖`. -/
theorem norm_intervalRepresentativeL_le_sqrt_sub_mul_norm_gradient (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖W1p.intervalRepresentativeL hab u‖ ≤ Real.sqrt (b - a) * ‖W1p.gradient u‖ := by
  have hba : 0 ≤ b - a := sub_nonneg.2 hab.le
  refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 fun x ↦ ?_
  rw [Real.norm_eq_abs]
  have hsq := intervalRepresentativeL_sq_le_sub_mul_norm_gradient_sq hab hu x
  rw [← Real.sq_sqrt hba, ← mul_pow] at hsq
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- **Pointwise Agmon inequality on `W^{1,2}_0(a, b)`.**
For `a < b`, `u ∈ W^{1,2}_0(a, b)`, and `x ∈ [a, b]`,
`(W1p.intervalRepresentativeL hab u x) ^ 2 ≤ 2 * ‖W1p.value u‖ * ‖W1p.gradient u‖`. -/
theorem intervalRepresentativeL_sq_le_two_mul_norm_value_mul_norm_gradient (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (x : Icc a b) :
    (W1p.intervalRepresentativeL hab u x) ^ 2 ≤ 2 * ‖W1p.value u‖ * ‖W1p.gradient u‖ := by
  set w := clampedRep hab u
  have hw_ac : AbsolutelyContinuousOnInterval w a b := clampedRep_ac hab u
  have hw_der : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w (W1p.gradient u t) t :=
    clampedRep_ae_hasDerivAt hab u
  have hsub_uIcc : uIcc a x.val ⊆ uIcc a b := by
    rw [uIcc_of_le x.property.1, uIcc_of_le hab.le]
    exact Icc_subset_Icc_right x.property.2
  have hsub_uIoc : uIoc a x.val ⊆ uIoc a b := by
    rw [uIoc_of_le x.property.1, uIoc_of_le hab.le]
    exact Ioc_subset_Ioc_right x.property.2
  have hw_der_ax : ∀ᵐ τ, τ ∈ uIoc a x.val → HasDerivAt w (W1p.gradient u τ) τ :=
    hw_der.mono fun τ hτ hmem ↦ hτ (hsub_uIoc hmem)
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (hw_ac.mono hsub_uIcc) (hw_ac.mono hsub_uIcc) hw_der_ax hw_der_ax
  rw [intervalIntegral.integral_congr (fun τ _ ↦ mul_comm (W1p.gradient u τ) (w τ))] at hibp
  have hwa : w a = 0 := by
    dsimp only [w]
    rw [clampedRep_left, intervalRepresentativeL_left_of_mem_w1p0Submodule hab hu]
  have hwx : w x.val = W1p.intervalRepresentativeL hab u x := by
    simp only [w, clampedRep, projIcc_of_mem hab.le x.property]
  have hsq_eq : (W1p.intervalRepresentativeL hab u x) ^ 2 =
      2 * ∫ τ in a..x.val, w τ * W1p.gradient u τ := by
    rw [← hwx, sq (w x.val)]
    rw [hwa] at hibp
    linarith [hibp]
  have hval_ae : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioc a b)] w := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact W1p.value_ae_eq_intervalRepresentativeL hab u
  have hsub_Ioc : Ioc a x.val ⊆ Ioc a b := Ioc_subset_Ioc_right x.property.2
  let μΩ := volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)
  have hint_prod : Integrable (fun τ ↦ ‖W1p.value u τ * W1p.gradient u τ‖)
      (volume.restrict (Ioo a b)) := by
    have h := (Lp.memLp (W1p.value u)).norm.integrable_mul (Lp.memLp (W1p.gradient u)).norm
    simpa only [Opens.coe_mk, Pi.mul_def, norm_mul] using h
  have hint_Ioc : IntegrableOn (fun τ ↦ ‖W1p.value u τ * W1p.gradient u τ‖) (Ioc a b) volume := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hcongr : ∫ τ in a..x.val, w τ * W1p.gradient u τ =
      ∫ τ in Ioc a x.val, W1p.value u τ * W1p.gradient u τ := by
    rw [integral_of_le x.property.1]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioc hval_ae] with τ hτ
    rw [hτ]
  have hcs : ∫ τ in Ioo a b, ‖W1p.value u τ * W1p.gradient u τ‖ ≤
      ‖W1p.value u‖ * ‖W1p.gradient u‖ := by
    let f₁ : Lp ℝ 2 μΩ := (Lp.memLp (W1p.value u)).norm.toLp _
    let f₂ : Lp ℝ 2 μΩ := (Lp.memLp (W1p.gradient u)).norm.toLp _
    have hf₁ : ‖W1p.value u‖ = ‖f₁‖ := by
      dsimp only [f₁]
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
    have hf₂ : ‖W1p.gradient u‖ = ‖f₂‖ := by
      dsimp only [f₂]
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def]
    have hinner : ∫ τ in Ioo a b, ‖W1p.value u τ * W1p.gradient u τ‖ = ⟪f₁, f₂⟫_ℝ := by
      rw [L2.inner_def]
      change ∫ τ, ‖W1p.value u τ * W1p.gradient u τ‖ ∂μΩ = ∫ τ, ⟪f₁ τ, f₂ τ⟫_ℝ ∂μΩ
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp (W1p.value u)).norm.coeFn_toLp,
        (Lp.memLp (W1p.gradient u)).norm.coeFn_toLp] with τ h1 h2
      rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      dsimp only [f₁, f₂]
      rw [h1, h2, norm_mul, mul_comm]
    rw [hinner, hf₁, hf₂]
    exact real_inner_le_norm f₁ f₂
  have hbound : ∫ τ in a..x.val, w τ * W1p.gradient u τ ≤ ‖W1p.value u‖ * ‖W1p.gradient u‖ := by
    calc ∫ τ in a..x.val, w τ * W1p.gradient u τ
        = ∫ τ in Ioc a x.val, W1p.value u τ * W1p.gradient u τ := hcongr
      _ ≤ ‖∫ τ in Ioc a x.val, W1p.value u τ * W1p.gradient u τ‖ := le_abs_self _
      _ ≤ ∫ τ in Ioc a x.val, ‖W1p.value u τ * W1p.gradient u τ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioc a b, ‖W1p.value u τ * W1p.gradient u τ‖ :=
          setIntegral_mono_set hint_Ioc (ae_of_all _ fun _ ↦ norm_nonneg _)
            hsub_Ioc.eventuallySubset
      _ = ∫ τ in Ioo a b, ‖W1p.value u τ * W1p.gradient u τ‖ := integral_Ioc_eq_integral_Ioo
      _ ≤ ‖W1p.value u‖ * ‖W1p.gradient u‖ := hcs
  linarith

/-- **Supremum Agmon inequality on `W^{1,2}_0(a, b)`.**
For `a < b` and `u ∈ W^{1,2}_0(a, b)`,
`‖W1p.intervalRepresentativeL hab u‖ ^ 2 ≤ 2 * ‖W1p.value u‖ * ‖W1p.gradient u‖`. -/
theorem norm_intervalRepresentativeL_sq_le_two_mul_norm_value_mul_norm_gradient (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖W1p.intervalRepresentativeL hab u‖ ^ 2 ≤ 2 * ‖W1p.value u‖ * ‖W1p.gradient u‖ := by
  have hnn : 0 ≤ 2 * ‖W1p.value u‖ * ‖W1p.gradient u‖ := by positivity
  have hle : ‖W1p.intervalRepresentativeL hab u‖ ≤
      Real.sqrt (2 * ‖W1p.value u‖ * ‖W1p.gradient u‖) := by
    refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).2 fun x ↦ ?_
    rw [Real.norm_eq_abs]
    have hsq := intervalRepresentativeL_sq_le_two_mul_norm_value_mul_norm_gradient hab hu x
    rw [← Real.sq_sqrt hnn] at hsq
    exact abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  simpa only [Real.sq_sqrt hnn] using pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Supremum Dirichlet $L^\infty$ bound on `W^{1,2}_0(0, L)`.** -/
theorem norm_intervalRepresentativeL_le_sqrt_mul_norm_gradient_Ioo_zero (hL : 0 < L)
    {u : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    ‖W1p.intervalRepresentativeL hL u‖ ≤ Real.sqrt L * ‖W1p.gradient u‖ := by
  simpa only [sub_zero] using norm_intervalRepresentativeL_le_sqrt_sub_mul_norm_gradient hL hu

/-- **Supremum Agmon inequality on `W^{1,2}_0(0, L)`.** -/
theorem norm_intervalRepresentativeL_sq_le_two_mul_norm_value_mul_norm_gradient_Ioo_zero
    (hL : 0 < L) {u : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    ‖W1p.intervalRepresentativeL hL u‖ ^ 2 ≤ 2 * ‖W1p.value u‖ * ‖W1p.gradient u‖ :=
  norm_intervalRepresentativeL_sq_le_two_mul_norm_value_mul_norm_gradient hL hu

/-! ### One-dimensional `W^{1,2}` integration by parts and cubic identities -/

/-- **1D bilinear integration by parts on `W^{1,2}(a, b)`.**
For `a < b` and `u, v ∈ W^{1,2}(a, b)`,
`∫ x in Ioo a b, W1p.value u x * W1p.gradient v x +
  ∫ x in Ioo a b, W1p.gradient u x * W1p.value v x = u(b) v(b) - u(a) v(a)`. -/
theorem setIntegral_value_mul_gradient_add_gradient_mul_value (hab : a < b)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    (∫ x in Ioo a b, W1p.value u x * W1p.gradient v x) +
      (∫ x in Ioo a b, W1p.gradient u x * W1p.value v x) =
      W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab v ⟨b, right_mem_Icc.2 hab.le⟩ -
        W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab v ⟨a, left_mem_Icc.2 hab.le⟩ := by
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab u v
  rw [W1p.intervalTraceL_apply, W1p.intervalTraceL_apply] at hibp
  have h1 : ∫ x in Ioo a b, W1p.value u x * W1p.gradient v x =
      ∫ t in a..b, W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) *
        W1p.gradient v t := by
    rw [integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u] with t ht
    rw [ht]
  have h2 : ∫ x in Ioo a b, W1p.gradient u x * W1p.value v x =
      ∫ t in a..b, W1p.gradient u t *
        W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) := by
    rw [integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab v] with t ht
    rw [ht]
  rw [h1, h2]
  linarith [hibp]

/-- Rearranged 1D integration by parts on `W^{1,2}(a, b)`. -/
theorem setIntegral_value_mul_gradient_eq_sub (hab : a < b)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo a b, W1p.value u x * W1p.gradient v x =
      W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab v ⟨b, right_mem_Icc.2 hab.le⟩ -
        W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab v ⟨a, left_mem_Icc.2 hab.le⟩ -
      ∫ x in Ioo a b, W1p.gradient u x * W1p.value v x := by
  linarith [setIntegral_value_mul_gradient_add_gradient_mul_value hab u v]

/-- **1D self-pairing integration by parts on `W^{1,2}(a, b)`.**
For `a < b` and `u ∈ W^{1,2}(a, b)`,
`∫ x in Ioo a b, W1p.value u x * W1p.gradient u x = (1 / 2) * (u(b) ^ 2 - u(a) ^ 2)`. -/
theorem setIntegral_value_mul_gradient_eq_half_sub_sq (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo a b, W1p.value u x * W1p.gradient u x =
      (1 / 2 : ℝ) *
        ((W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 -
          (W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩) ^ 2) := by
  have h := setIntegral_value_mul_gradient_add_gradient_mul_value hab u u
  have hcomm : ∫ x in Ioo a b, W1p.gradient u x * W1p.value u x =
      ∫ x in Ioo a b, W1p.value u x * W1p.gradient u x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [hcomm] at h
  linarith [h, sq (W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩),
    sq (W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩)]

/-- Self-pairing `∫ u u'` vanishes for `u ∈ W^{1,2}_0(a, b)`. -/
theorem setIntegral_value_mul_gradient_eq_zero_of_mem_w1p0Submodule (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo a b, W1p.value u x * W1p.gradient u x = 0 := by
  rw [setIntegral_value_mul_gradient_eq_half_sub_sq hab u,
    intervalRepresentativeL_left_of_mem_w1p0Submodule hab hu,
    intervalRepresentativeL_right_of_mem_w1p0Submodule hab hu]
  ring

/-- **Cubic fundamental theorem of calculus on `W^{1,2}(a, b)`.**
For `a < b` and `u ∈ W^{1,2}(a, b)`,
`3 * ∫ x in Ioo a b, (W1p.value u x) ^ 2 * W1p.gradient u x = u(b) ^ 3 - u(a) ^ 3`. -/
theorem three_mul_setIntegral_value_sq_mul_gradient_eq_sub_pow_three (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    3 * (∫ x in Ioo a b, (W1p.value u x) ^ 2 * W1p.gradient u x) =
      (W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 3 -
        (W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩) ^ 3 := by
  set w := clampedRep hab u
  have hw_ac : AbsolutelyContinuousOnInterval w a b := clampedRep_ac hab u
  have hw_der : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w (W1p.gradient u t) t :=
    clampedRep_ae_hasDerivAt hab u
  let φ : ℝ → ℝ := fun y ↦ y ^ 3
  have hφ : ContDiff ℝ 1 φ := (contDiff_id.pow 3).of_le le_top
  have hftc := hw_ac.integral_fderiv_apply_eq_sub hw_der hφ
  have hfderiv : ∀ y v : ℝ, fderiv ℝ φ y v = 3 * y ^ 2 * v := fun y v ↦ by
    have hd : HasDerivAt φ (3 * y ^ 2) y := by simpa using (hasDerivAt_pow 3 y)
    rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  simp only [hfderiv, φ] at hftc
  dsimp only [w] at hftc
  rw [clampedRep_left, clampedRep_right] at hftc
  have hcongr : ∫ x in Ioo a b, 3 * (W1p.value u x) ^ 2 * W1p.gradient u x =
      ∫ t in a..b, 3 * clampedRep hab u t ^ 2 * W1p.gradient u t := by
    rw [integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u] with t ht
    rw [ht]; rfl
  have hmul : 3 * (∫ x in Ioo a b, (W1p.value u x) ^ 2 * W1p.gradient u x) =
      ∫ x in Ioo a b, 3 * (W1p.value u x) ^ 2 * W1p.gradient u x := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hmul, hcongr, hftc]

/-- **Cubic integration by parts on `W^{1,2}_0(a, b)`.**
For `a < b` and `u ∈ W^{1,2}_0(a, b)`,
`∫ x in Ioo a b, (W1p.value u x) ^ 2 * W1p.gradient u x = 0`. -/
theorem setIntegral_value_sq_mul_gradient_eq_zero (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo a b, (W1p.value u x) ^ 2 * W1p.gradient u x = 0 := by
  have h := three_mul_setIntegral_value_sq_mul_gradient_eq_sub_pow_three hab u
  rw [intervalRepresentativeL_left_of_mem_w1p0Submodule hab hu,
    intervalRepresentativeL_right_of_mem_w1p0Submodule hab hu] at h
  linarith

/-- **Affine-weighted cubic integration by parts on `W^{1,2}_0(a, b)`.**
For `a < b`, `c₀ c₁ : ℝ`, and `u ∈ W^{1,2}_0(a, b)`,
`3 * ∫ x in Ioo a b, (c₀ + c₁ * x) * (W1p.value u x) ^ 2 * W1p.gradient u x =
  -c₁ * ∫ x in Ioo a b, (W1p.value u x) ^ 3`. -/
theorem three_mul_setIntegral_affine_mul_value_sq_mul_gradient (hab : a < b) (c₀ c₁ : ℝ)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    3 * (∫ x in Ioo a b, (c₀ + c₁ * x) * (W1p.value u x) ^ 2 * W1p.gradient u x) =
      -c₁ * ∫ x in Ioo a b, (W1p.value u x) ^ 3 := by
  set w := clampedRep hab u
  have hw_ac : AbsolutelyContinuousOnInterval w a b := clampedRep_ac hab u
  have hw_der : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w (W1p.gradient u t) t :=
    clampedRep_ae_hasDerivAt hab u
  let φ : ℝ → ℝ := fun t ↦ (c₀ + c₁ * t) * w t ^ 3
  have hφ_ac : AbsolutelyContinuousOnInterval φ a b := by
    let ψ : ℝ × ℝ → ℝ := fun p ↦ (c₀ + c₁ * p.1) * p.2 ^ 3
    have hψ : ContDiff ℝ 1 ψ := by dsimp only [ψ]; fun_prop
    have hid_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) a b :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    exact (AbsolutelyContinuousOnInterval.comp_of_contDiffAt (hid_ac.prodMk hw_ac)
      fun _ _ ↦ hψ.contDiffAt)
  have hφ_der : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt φ (c₁ * w t ^ 3 + (c₀ + c₁ * t) * (3 * w t ^ 2 * W1p.gradient u t)) t := by
    filter_upwards [hw_der] with t ht hmem
    have h1 : HasDerivAt (fun s ↦ c₀ + c₁ * s) c₁ t := by
      simpa using ((hasDerivAt_id t).const_mul c₁).const_add c₀
    have h2 : HasDerivAt (fun s ↦ w s ^ 3) (3 * w t ^ 2 * W1p.gradient u t) t := by
      convert (ht hmem).pow 3 using 1
    exact h1.mul h2
  have hftc := hφ_ac.integral_eq_sub_of_ae_hasDerivAt hφ_der
  have hwa : w a = 0 := by
    dsimp only [w]
    rw [clampedRep_left, intervalRepresentativeL_left_of_mem_w1p0Submodule hab hu]
  have hwb : w b = 0 := by
    dsimp only [w]
    rw [clampedRep_right, intervalRepresentativeL_right_of_mem_w1p0Submodule hab hu]
  have hφ0 : φ b - φ a = 0 := by dsimp only [φ]; rw [hwa, hwb]; ring
  rw [hφ0] at hftc
  have hw_cont : Continuous w :=
    (W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc
  have hint1 : IntervalIntegrable (fun t ↦ c₁ * w t ^ 3) volume a b :=
    (continuous_const.mul (hw_cont.pow 3)).intervalIntegrable a b
  have hint2 : IntervalIntegrable
      (fun t ↦ (c₀ + c₁ * t) * (3 * w t ^ 2 * W1p.gradient u t)) volume a b := by
    have hg : IntervalIntegrable (W1p.gradient u) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
        ((Lp.memLp (W1p.gradient u)).integrable (by simp))
    have hc : Continuous (fun t ↦ (c₀ + c₁ * t) * (3 * w t ^ 2)) := by fun_prop
    exact (hg.continuousOn_mul hc.continuousOn).congr fun t _ ↦ by ring
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hL : 3 * (∫ x in Ioo a b, (c₀ + c₁ * x) * (W1p.value u x) ^ 2 * W1p.gradient u x) =
      ∫ t in a..b, (c₀ + c₁ * t) * (3 * w t ^ 2 * W1p.gradient u t) := by
    rw [← MeasureTheory.integral_const_mul, integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u] with t ht
    rw [ht]
    dsimp only [w, clampedRep]
    ring
  have hR : -c₁ * (∫ x in Ioo a b, (W1p.value u x) ^ 3) = -∫ t in a..b, c₁ * w t ^ 3 := by
    rw [neg_mul, ← MeasureTheory.integral_const_mul, integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u] with t ht
    rw [ht]; rfl
  rw [hL, hR]
  linarith [hftc]

/-- **`(L - x)`-weighted cubic integration by parts on `W^{1,2}_0(0, L)`.**
For `0 < L` and `u ∈ W^{1,2}_0(0, L)`,
`3 * ∫ x in Ioo 0 L, (L - x) * (W1p.value u x) ^ 2 * W1p.gradient u x =
  ∫ x in Ioo 0 L, (W1p.value u x) ^ 3`. -/
theorem three_mul_setIntegral_sub_mul_value_sq_mul_gradient (hL : 0 < L)
    {u : W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    3 * (∫ x in Ioo 0 L, (L - x) * (W1p.value u x) ^ 2 * W1p.gradient u x) =
      ∫ x in Ioo 0 L, (W1p.value u x) ^ 3 := by
  have h := three_mul_setIntegral_affine_mul_value_sq_mul_gradient hL L (-1) hu
  have hcongr : ∫ x in Ioo 0 L, (L - x) * (W1p.value u x) ^ 2 * W1p.gradient u x =
      ∫ x in Ioo 0 L, (L + -1 * x) * (W1p.value u x) ^ 2 * W1p.gradient u x :=
    integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hcongr, h]
  ring

end

end IntervalSobolev

end
