module

public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import PaperLib.Analysis.Sobolev.IntervalComplex
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex One-Dimensional First-Order Sobolev Spaces on Bounded Intervals

Develops the one-dimensional calculus, continuous representatives, endpoint traces, `IsInH1Interval`
bridges, interval restrictions, and piecewise interface gluing for `TauCeti.W12Complex` on bounded
open intervals `(a, b) ⊆ ℝ`.

## Main declarations

* `TauCeti.W12Complex.gradRealL`, `TauCeti.W12Complex.gradL`, `TauCeti.W12Complex.grad`,
  `TauCeti.W12Complex.grad_apply_ae`, `TauCeti.W12Complex.norm_value_sq_eq`,
  `TauCeti.W12Complex.norm_grad_sq_eq`, `TauCeti.W12Complex.norm_sq_eq_value_add_grad`,
  `TauCeti.W12Complex.hasWeakLineDerivOn`, `TauCeti.W12Complex.exists_of_hasWeakLineDerivOn`,
  `TauCeti.W12Complex.conj`, `TauCeti.W12Complex.ofTestFunction`.
* `TauCeti.W12Complex.intervalRepresentativeL`, `TauCeti.W12Complex.intervalRepresentative`,
  `TauCeti.W12Complex.intervalTraceL`, `TauCeti.W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL`,
  `TauCeti.W12Complex.isInH1Interval_intervalRepresentative`,
  `TauCeti.W12Complex.grad_ae_eq_deriv_intervalRepresentative`,
  `TauCeti.W12Complex.integral_grad_eq_intervalRepresentative_sub`,
  `TauCeti.W12Complex.isInH1ZeroInterval_intervalRepresentative`,
  `TauCeti.W12Complex.exists_of_isInH1Interval`,
  `TauCeti.W12Complex.mem_w12ZeroSubmodule_of_exists_isInH1ZeroInterval`,
  `TauCeti.W12Complex.restrictIntervalL`, `TauCeti.W12Complex.exists_of_piecewise`.

## References

* Fathi Hassine, Nadia Souayeh, *Stability for coupled waves with locally disturbed Kelvin-Voigt
  damping*, arXiv:1909.09838 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.W12Complex

open Filter _root_.MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

private lemma lp_norm_sq_add_complex_parts {Ω : Opens ℝ}
    (uRe uIm : Lp ℝ 2 (volume.restrict (Ω : Set ℝ))) :
    ‖W12Complex.ofRealLpCLM volume Ω uRe + W12Complex.iMulOfRealLpCLM volume Ω uIm‖ ^ 2 =
      ‖uRe‖ ^ 2 + ‖uIm‖ ^ 2 := by
  let f : Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) :=
    W12Complex.ofRealLpCLM volume Ω uRe + W12Complex.iMulOfRealLpCLM volume Ω uIm
  rw [← Lp.integral_norm_sq_eq_norm_sq f, ← Lp.integral_norm_sq_eq_norm_sq uRe,
    ← Lp.integral_norm_sq_eq_norm_sq uIm,
    ← integral_add (Lp.memLp uRe).norm.integrable_sq (Lp.memLp uIm).norm.integrable_sq]
  refine integral_congr_ae ?_
  have hre : ⇑(W12Complex.ofRealLpCLM volume Ω uRe) =ᵐ[volume.restrict (Ω : Set ℝ)]
      fun x ↦ (uRe x : ℂ) := Complex.ofRealCLM.coeFn_compLpL uRe
  have him : ⇑(W12Complex.iMulOfRealLpCLM volume Ω uIm) =ᵐ[volume.restrict (Ω : Set ℝ)]
      fun x ↦ Complex.I * (uIm x : ℂ) := by
    filter_upwards [((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL
      (p := 2) (μ := volume.restrict (Ω : Set ℝ)) uIm] with x hx
    change ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2
      (volume.restrict (Ω : Set ℝ)) uIm x = _
    rw [hx]; simp [Complex.real_smul, mul_comm]
  filter_upwards [Lp.coeFn_add (W12Complex.ofRealLpCLM volume Ω uRe)
      (W12Complex.iMulOfRealLpCLM volume Ω uIm), hre, him] with x hadd hr hi
  change ‖(W12Complex.ofRealLpCLM volume Ω uRe +
      W12Complex.iMulOfRealLpCLM volume Ω uIm) x‖ ^ 2 = _
  rw [hadd, Pi.add_apply, hr, hi, Complex.sq_norm, Complex.normSq_apply]
  simp [Real.norm_eq_abs, sq_abs]
  ring

private lemma coeFn_iMulOfRealLpCLM_ae {Ω : Opens ℝ} (g : Lp ℝ 2 (volume.restrict (Ω : Set ℝ))) :
    ⇑(W12Complex.iMulOfRealLpCLM volume Ω g) =ᵐ[volume.restrict (Ω : Set ℝ)]
      fun x ↦ Complex.I * (g x : ℂ) := by
  filter_upwards [((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL
    (p := 2) (μ := volume.restrict (Ω : Set ℝ)) g] with x hx
  change ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2
    (volume.restrict (Ω : Set ℝ)) g x = _
  rw [hx]; simp [Complex.real_smul, mul_comm]

private lemma complex_smul_expand' (c : ℂ) (a b : ℝ) :
    ((c.re * a - c.im * b : ℝ) : ℂ) + Complex.I * ((c.im * a + c.re * b : ℝ) : ℂ) =
      c * ((a : ℂ) + Complex.I * (b : ℂ)) := by
  apply Complex.ext <;> simp; ring

/-! ### 1. Complex weak derivative, conjugation, and constructors on 1D open sets -/

section OneDimComplexW12

/-- Continuous `ℝ`-linear weak derivative map `W^{1,2}(Ω; ℂ) →L[ℝ] L²(Ω; ℂ)` on `Ω ⊆ ℝ`. -/
def gradRealL (Ω : Opens ℝ) : W12Complex volume Ω →L[ℝ] Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) :=
  ((ofRealLpCLM volume Ω).comp gradReL) + ((iMulOfRealLpCLM volume Ω).comp gradImL)

private lemma lp_norm_sq_of_ae_complex {Ω : Opens ℝ}
    {f : Lp ℂ 2 (volume.restrict (Ω : Set ℝ))}
    {fRe fIm : Lp ℝ 2 (volume.restrict (Ω : Set ℝ))}
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ),
      f x = (fRe x : ℂ) + Complex.I * (fIm x : ℂ)) :
    ‖f‖ ^ 2 = ‖fRe‖ ^ 2 + ‖fIm‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq f, ← Lp.integral_norm_sq_eq_norm_sq fRe,
    ← Lp.integral_norm_sq_eq_norm_sq fIm,
    ← integral_add (Lp.memLp fRe).norm.integrable_sq (Lp.memLp fIm).norm.integrable_sq]
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  rw [hx, Complex.sq_norm, Complex.normSq_apply]
  simp [Real.norm_eq_abs, sq_abs]
  ring

private lemma gradRealL_apply_eq {Ω : Opens ℝ} (u : W12Complex volume Ω) :
    gradRealL Ω u = ofRealLpCLM volume Ω (gradRe u) + iMulOfRealLpCLM volume Ω (gradIm u) := by
  simp [gradRealL]

private lemma gradRealL_apply_ae {Ω : Opens ℝ} (u : W12Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝ),
      gradRealL Ω u x = (W1p.gradient u.re x : ℂ) + Complex.I * (W1p.gradient u.im x : ℂ) := by
  rw [gradRealL_apply_eq]
  have hre : ⇑(ofRealLpCLM volume Ω (gradRe u)) =ᵐ[volume.restrict (Ω : Set ℝ)]
      fun x ↦ (W1p.gradient u.re x : ℂ) := by
    rw [gradRe_def]
    exact Complex.ofRealCLM.coeFn_compLpL (p := 2)
      (μ := volume.restrict (Ω : Set ℝ)) (W1p.gradient u.re)
  filter_upwards [Lp.coeFn_add (ofRealLpCLM volume Ω (gradRe u))
      (iMulOfRealLpCLM volume Ω (gradIm u)),
    hre, coeFn_iMulOfRealLpCLM_ae (gradIm u)] with x hadd hr hi
  rw [hadd, Pi.add_apply, hr, hi, gradIm_def]

/-- Continuous `ℂ`-linear weak derivative map `W^{1,2}(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)` on `Ω ⊆ ℝ`. -/
def gradL (Ω : Opens ℝ) : W12Complex volume Ω →L[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) where
  toFun := gradRealL Ω
  map_add' := (gradRealL Ω).map_add
  map_smul' c u := by
    apply Lp.ext
    have hre1 : W1p.gradient (c • u).re =ᵐ[volume.restrict (Ω : Set ℝ)]
        fun x ↦ c.re * W1p.gradient u.re x - c.im * W1p.gradient u.im x := by
      rw [re_smul, map_sub, map_smul, map_smul]
      filter_upwards [Lp.coeFn_sub (c.re • W1p.gradient u.re) (c.im • W1p.gradient u.im),
        Lp.coeFn_smul c.re (W1p.gradient u.re),
        Lp.coeFn_smul c.im (W1p.gradient u.im)] with x hsub hs1 hs2
      rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have him1 : W1p.gradient (c • u).im =ᵐ[volume.restrict (Ω : Set ℝ)]
        fun x ↦ c.im * W1p.gradient u.re x + c.re * W1p.gradient u.im x := by
      rw [im_smul, map_add, map_smul, map_smul]
      filter_upwards [Lp.coeFn_add (c.im • W1p.gradient u.re) (c.re • W1p.gradient u.im),
        Lp.coeFn_smul c.im (W1p.gradient u.re),
        Lp.coeFn_smul c.re (W1p.gradient u.im)] with x hadd hs3 hs4
      rw [hadd, Pi.add_apply, hs3, hs4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    filter_upwards [gradRealL_apply_ae (c • u), Lp.coeFn_smul c (gradRealL Ω u),
      gradRealL_apply_ae u, hre1, him1] with x hcu hsm hu hr hi
    change gradRealL Ω (c • u) x = (c • gradRealL Ω u) x
    rw [hcu, hr, hi, hsm, Pi.smul_apply, smul_eq_mul, hu]
    exact complex_smul_expand' c (W1p.gradient u.re x) (W1p.gradient u.im x)
  cont := (gradRealL Ω).continuous

/-- The complex weak derivative `u_x ∈ L²(Ω; ℂ)` of `u ∈ W^{1,2}(Ω; ℂ)`. -/
def grad {Ω : Opens ℝ} (u : W12Complex volume Ω) : Lp ℂ 2 (volume.restrict (Ω : Set ℝ)) :=
  gradL Ω u

theorem grad_def {Ω : Opens ℝ} (u : W12Complex volume Ω) : grad u = gradL Ω u := rfl

@[simp, grind =] theorem gradL_apply {Ω : Opens ℝ} (u : W12Complex volume Ω) :
    gradL Ω u = grad u := rfl

theorem grad_apply_ae {Ω : Opens ℝ} (u : W12Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝ),
      grad u x = (W1p.gradient u.re x : ℂ) + Complex.I * (W1p.gradient u.im x : ℂ) :=
  gradRealL_apply_ae u

theorem re_grad_apply_ae {Ω : Opens ℝ} (u : W12Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝ), (grad u x).re = W1p.gradient u.re x := by
  filter_upwards [grad_apply_ae u] with x hx; rw [hx]; simp

theorem im_grad_apply_ae {Ω : Opens ℝ} (u : W12Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝ), (grad u x).im = W1p.gradient u.im x := by
  filter_upwards [grad_apply_ae u] with x hx; rw [hx]; simp

/-- Squared `L²` norm decomposition of `value u` into real and imaginary parts. -/
theorem norm_value_sq_eq {Ω : Opens ℝ} (u : W12Complex volume Ω) :
    ‖value u‖ ^ 2 = ‖W1p.value u.re‖ ^ 2 + ‖W1p.value u.im‖ ^ 2 :=
  lp_norm_sq_of_ae_complex (value_apply_ae u)

/-- Squared `L²` norm decomposition of `grad u` into real and imaginary parts. -/
theorem norm_grad_sq_eq {Ω : Opens ℝ} (u : W12Complex volume Ω) :
    ‖grad u‖ ^ 2 = ‖W1p.gradient u.re‖ ^ 2 + ‖W1p.gradient u.im‖ ^ 2 :=
  lp_norm_sq_of_ae_complex (grad_apply_ae u)

/-- Squared `W^{1,2}(Ω; ℂ)` norm decomposition `‖u‖² = ‖value u‖² + ‖grad u‖²`. -/
theorem norm_sq_eq_value_add_grad {Ω : Opens ℝ} (u : W12Complex volume Ω) :
    ‖u‖ ^ 2 = ‖value u‖ ^ 2 + ‖grad u‖ ^ 2 := by
  rw [norm_sq_eq_value_grad, norm_grad_sq_eq, gradRe_def, gradIm_def]
  ring

/-- Norm of `grad u` is at most the `W^{1,2}` norm of `u`. -/
theorem norm_grad_le {Ω : Opens ℝ} (u : W12Complex volume Ω) : ‖grad u‖ ≤ ‖u‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u)
    (by rw [norm_sq_eq_value_add_grad]; exact le_add_of_nonneg_left (sq_nonneg _))

/-- Norm of `value u` is at most the `W^{1,2}` norm of `u`. -/
theorem norm_value_le {Ω : Opens ℝ} (u : W12Complex volume Ω) : ‖value u‖ ≤ ‖u‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u)
    (by rw [norm_sq_eq_value_add_grad]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- On `Ω ⊆ ℝ`, `grad u` is the `1`-directional weak derivative of `value u`. -/
theorem hasWeakLineDerivOn {Ω : Opens ℝ} (u : W12Complex volume Ω) :
    HasWeakLineDerivOn volume Ω (value u) (grad u) 1 := by
  have hre : HasWeakLineDerivOn volume Ω (fun x ↦ (W1p.value u.re x : ℂ))
      (fun x ↦ (W1p.gradient u.re x : ℂ)) 1 :=
    (((W1p.hasWeakFDerivOn u.re).hasWeakLineDerivOn (1 : ℝ)).clm_comp
      Complex.ofRealCLM).congr_ae_deriv (Eventually.of_forall fun x ↦ by simp)
  let T : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
  have him : HasWeakLineDerivOn volume Ω (fun x ↦ Complex.I * (W1p.value u.im x : ℂ))
      (fun x ↦ Complex.I * (W1p.gradient u.im x : ℂ)) 1 :=
    ((((W1p.hasWeakFDerivOn u.im).hasWeakLineDerivOn (1 : ℝ)).clm_comp T).congr_ae
      (Eventually.of_forall fun x ↦ by simp [T, Complex.real_smul, mul_comm])).congr_ae_deriv
        (Eventually.of_forall fun x ↦ by simp [T, Complex.real_smul, mul_comm])
  have hval : (fun x ↦ (W1p.value u.re x : ℂ) + Complex.I * (W1p.value u.im x : ℂ)) =ᵐ[
      volume.restrict (Ω : Set ℝ)] value u := by
    filter_upwards [value_apply_ae u] with x hx; exact hx.symm
  have hgrad : (fun x ↦ (W1p.gradient u.re x : ℂ) + Complex.I * (W1p.gradient u.im x : ℂ)) =ᵐ[
      volume.restrict (Ω : Set ℝ)] grad u := by
    filter_upwards [grad_apply_ae u] with x hx; exact hx.symm
  exact ((hre.add him).congr_ae hval).congr_ae_deriv hgrad

/-- Constructor for `W12Complex volume Ω` from `L²` weak line derivatives in dimension `1`. -/
theorem exists_of_hasWeakLineDerivOn {Ω : Opens ℝ} {u u' : ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Ω : Set ℝ)))
    (hu' : MemLp u' 2 (volume.restrict (Ω : Set ℝ)))
    (h : HasWeakLineDerivOn volume Ω u u' 1) :
    ∃ w : W12Complex volume Ω,
      value w =ᵐ[volume.restrict (Ω : Set ℝ)] u ∧
        grad w =ᵐ[volume.restrict (Ω : Set ℝ)] u' := by
  have hF (f f' : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ω : Set ℝ)))
      (hf' : MemLp f' 2 (volume.restrict (Ω : Set ℝ)))
      (hd : HasWeakLineDerivOn volume Ω f f' 1) :
      ∃ v : W1p volume Ω 2,
        W1p.value v =ᵐ[volume.restrict (Ω : Set ℝ)] f ∧
          W1p.gradient v =ᵐ[volume.restrict (Ω : Set ℝ)] f' := by
    have hF' : HasWeakFDerivOn volume Ω f (fun x ↦ innerSL ℝ (f' x)) := by
      refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
      have hs := hd.smul_direction v
      simp only [smul_eq_mul, mul_one] at hs
      exact hs.congr_ae_deriv (Eventually.of_forall fun x ↦ by
        simp [Pi.smul_apply, smul_eq_mul])
    obtain ⟨v, hv, hg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf
      ((innerSL ℝ (E := ℝ)).comp_memLp' hf') hF'
    refine ⟨v, hv, hg.trans (Eventually.of_forall fun x ↦ ?_)⟩
    change (InnerProductSpace.toDual ℝ ℝ).symm (innerSL ℝ (f' x)) = f' x
    exact ext_inner_right ℝ fun y ↦ by
      rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
  have huRe : MemLp (fun x ↦ (u x).re) 2 (volume.restrict (Ω : Set ℝ)) :=
    Complex.reCLM.comp_memLp' hu
  have huIm : MemLp (fun x ↦ (u x).im) 2 (volume.restrict (Ω : Set ℝ)) :=
    Complex.imCLM.comp_memLp' hu
  have hu'Re : MemLp (fun x ↦ (u' x).re) 2 (volume.restrict (Ω : Set ℝ)) :=
    Complex.reCLM.comp_memLp' hu'
  have hu'Im : MemLp (fun x ↦ (u' x).im) 2 (volume.restrict (Ω : Set ℝ)) :=
    Complex.imCLM.comp_memLp' hu'
  obtain ⟨wRe, hwRe_v, hwRe_g⟩ := hF _ _ huRe hu'Re (h.clm_comp Complex.reCLM)
  obtain ⟨wIm, hwIm_v, hwIm_g⟩ := hF _ _ huIm hu'Im (h.clm_comp Complex.imCLM)
  refine ⟨mk wRe wIm, ?_, ?_⟩
  · filter_upwards [value_apply_ae (mk wRe wIm), hwRe_v, hwIm_v] with x hx hr hi
    rw [hx, re_mk, im_mk, hr, hi, mul_comm Complex.I]; exact Complex.re_add_im (u x)
  · filter_upwards [grad_apply_ae (mk wRe wIm), hwRe_g, hwIm_g] with x hx hr hi
    rw [hx, re_mk, im_mk, hr, hi, mul_comm Complex.I]; exact Complex.re_add_im (u' x)

/-- Complex conjugation involution on `W12Complex mu Omega`. -/
def conj {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (u : W12Complex mu Omega) : W12Complex mu Omega :=
  mk u.re (-u.im)

theorem conj_def {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (u : W12Complex mu Omega) : conj u = mk u.re (-u.im) := rfl

@[simp, grind =] theorem re_conj {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (u : W12Complex mu Omega) : (conj u).re = u.re := rfl

@[simp, grind =] theorem im_conj {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (u : W12Complex mu Omega) : (conj u).im = -u.im := rfl

@[simp, grind =] theorem conj_conj {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (u : W12Complex mu Omega) : conj (conj u) = u := by
  ext <;> simp

theorem conj_mem_w12ZeroSubmodule {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {u : W12Complex mu Omega}
    (hu : u ∈ w12ZeroSubmodule mu Omega) : conj u ∈ w12ZeroSubmodule mu Omega := by
  rw [mem_w12ZeroSubmodule_iff] at hu ⊢
  exact ⟨hu.1, (w1p0Submodule mu Omega 2).neg_mem hu.2⟩

theorem value_conj_ae {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict (Omega : Set E), value (conj u) x = star (value u x) := by
  have hneg : W1p.value (-u.im) = -W1p.value u.im := map_neg _ _
  filter_upwards [value_apply_ae (conj u), value_apply_ae u,
    Lp.coeFn_neg (W1p.value u.im)] with x h1 h2 hn
  rw [h1, re_conj, im_conj, hneg, hn, Pi.neg_apply, h2]
  apply Complex.ext <;> simp

theorem grad_conj_ae {Ω : Opens ℝ} (u : W12Complex volume Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝ), grad (conj u) x = star (grad u x) := by
  have hneg : W1p.gradient (-u.im) = -W1p.gradient u.im := map_neg _ _
  filter_upwards [grad_apply_ae (conj u), grad_apply_ae u,
    Lp.coeFn_neg (W1p.gradient u.im)] with x h1 h2 hn
  rw [h1, re_conj, im_conj, hneg, hn, Pi.neg_apply, h2]
  apply Complex.ext <;> simp

/-- Embed a pair of real test functions `(φ, ψ)` as `φ + i ψ ∈ W^{1,2}_0(Ω; ℂ)`. -/
def ofTestFunction {Ω : Opens ℝ} (φ ψ : 𝓓(Ω, ℝ)) : W12Complex volume Ω :=
  mk (W1p.ofTestFunctionₗ volume Ω 2 φ) (W1p.ofTestFunctionₗ volume Ω 2 ψ)

theorem ofTestFunction_mem_w12ZeroSubmodule {Ω : Opens ℝ} (φ ψ : 𝓓(Ω, ℝ)) :
    ofTestFunction φ ψ ∈ w12ZeroSubmodule volume Ω :=
  (mem_w12ZeroSubmodule_iff _).mpr
    ⟨W1p.ofTestFunctionₗ_mem_w1p0Submodule φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩

theorem value_ofTestFunction_ae {Ω : Opens ℝ} (φ ψ : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝ),
      value (ofTestFunction φ ψ) x = (φ x : ℂ) + Complex.I * (ψ x : ℂ) := by
  filter_upwards [value_apply_ae (ofTestFunction φ ψ),
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ,
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) ψ] with x hx h1 h2
  rw [hx, ofTestFunction, re_mk, im_mk, h1, h2]

theorem grad_ofTestFunction_ae {Ω : Opens ℝ} (φ ψ : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set ℝ),
      grad (ofTestFunction φ ψ) x = ((deriv (φ : ℝ → ℝ) x : ℝ) : ℂ) +
        Complex.I * ((deriv (ψ : ℝ → ℝ) x : ℝ) : ℂ) := by
  have hg (ξ : 𝓓(Ω, ℝ)) :
      W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ξ) =ᵐ[volume.restrict (Ω : Set ℝ)]
        deriv (ξ : ℝ → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ξ] with x hx
    rw [hx, gradient_eq_deriv']
  filter_upwards [grad_apply_ae (ofTestFunction φ ψ), hg φ, hg ψ] with x hx h1 h2
  rw [hx, ofTestFunction, re_mk, im_mk, h1, h2]

end OneDimComplexW12

/-! ### 2. Continuous representatives, endpoint traces, and `IsInH1Interval` bridges -/

section IntervalRepAndTrace

/-- Continuous `ℝ`-linear representative map `W^{1,2}(a, b; ℂ) →L[ℝ] C([a, b], ℂ)` (`a < b`). -/
def intervalRepresentativeRealL {a b : ℝ} (hab : a < b) :
    W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩ →L[ℝ] C(Icc a b, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun t ↦ (W1p.intervalRepresentativeL hab u.re t : ℂ) +
            Complex.I * (W1p.intervalRepresentativeL hab u.im t : ℂ),
          (Complex.continuous_ofReal.comp (W1p.intervalRepresentativeL hab u.re).continuous).add
            (continuous_const.mul
              (Complex.continuous_ofReal.comp (W1p.intervalRepresentativeL hab u.im).continuous))⟩
      map_add' := fun u v ↦ by
        ext t
        simp only [ContinuousMap.coe_mk, add_apply, re_add, im_add, map_add,
          Complex.ofReal_add]
        ring
      map_smul' := fun r u ↦ by
        ext t
        simp only [ContinuousMap.coe_mk, smul_apply, RingHom.id_apply]
        have hre : (r • u).re = r • u.re := by
          rw [show (r • u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) =
            ((r : ℂ) • u) from rfl, re_smul, Complex.ofReal_re, Complex.ofReal_im,
            zero_smul, sub_zero]
        have him : (r • u).im = r • u.im := by
          rw [show (r • u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) =
            ((r : ℂ) • u) from rfl, im_smul, Complex.ofReal_re, Complex.ofReal_im,
            zero_smul, zero_add]
        rw [hre, him, map_smul, map_smul, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, Complex.real_smul]
        push_cast
        ring }
    (2 * (((b - a)⁻¹ + 1) * (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal))
    fun u ↦ by
      set C := ((b - a)⁻¹ + 1) * (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
      change ‖(W1p.intervalRepresentativeL hab u.re t : ℂ) +
          Complex.I * (W1p.intervalRepresentativeL hab u.im t : ℂ)‖ ≤ 2 * C * ‖u‖
      have h1 : ‖(W1p.intervalRepresentativeL hab u.re t : ℂ)‖ ≤ C * ‖u‖ := by
        rw [Complex.norm_real]
        exact ((W1p.intervalRepresentativeL hab u.re).norm_coe_le_norm t).trans <|
          (W1p.norm_intervalRepresentativeL_le hab u.re).trans <|
            mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u)
              (by rw [norm_sq_eq]; exact le_add_of_nonneg_right (sq_nonneg _))) (by positivity)
      have h2 : ‖Complex.I * (W1p.intervalRepresentativeL hab u.im t : ℂ)‖ ≤ C * ‖u‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        exact ((W1p.intervalRepresentativeL hab u.im).norm_coe_le_norm t).trans <|
          (W1p.norm_intervalRepresentativeL_le hab u.im).trans <|
            mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u)
              (by rw [norm_sq_eq]; exact le_add_of_nonneg_left (sq_nonneg _))) (by positivity)
      exact (norm_add_le _ _).trans (by linarith)

private theorem value_ae_eq_intervalRepresentativeRealL {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    value u =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ intervalRepresentativeRealL hab u (projIcc a b hab.le t) := by
  filter_upwards [value_apply_ae u, W1p.value_ae_eq_intervalRepresentativeL hab u.re,
    W1p.value_ae_eq_intervalRepresentativeL hab u.im] with t hv hre him
  change value u t = (W1p.intervalRepresentativeL hab u.re (projIcc a b hab.le t) : ℂ) +
      Complex.I * (W1p.intervalRepresentativeL hab u.im (projIcc a b hab.le t) : ℂ)
  rw [hv, hre, him]

/-- Continuous `ℂ`-linear representative map `W^{1,2}(a, b; ℂ) →L[ℂ] C([a, b], ℂ)` (`a < b`). -/
def intervalRepresentativeL {a b : ℝ} (hab : a < b) :
    W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩ →L[ℂ] C(Icc a b, ℂ) where
  toFun := intervalRepresentativeRealL hab
  map_add' := (intervalRepresentativeRealL hab).map_add
  map_smul' c u := by
    have hae : (fun t ↦ intervalRepresentativeRealL hab (c • u) (projIcc a b hab.le t)) =ᵐ[
        volume.restrict (Ioo a b)]
        fun t ↦ (c • intervalRepresentativeRealL hab u) (projIcc a b hab.le t) := by
      have hsm : value (c • u) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ c * value u t := by
        rw [← valueL_apply, map_smul, valueL_apply]
        filter_upwards [Lp.coeFn_smul c (value u)] with t ht; rw [ht, Pi.smul_apply, smul_eq_mul]
      filter_upwards [value_ae_eq_intervalRepresentativeRealL hab (c • u), hsm,
        value_ae_eq_intervalRepresentativeRealL hab u] with t h1 h2 h3
      rw [← h1, h2, h3]; rfl
    rw [restrict_Ioo_eq_restrict_Icc] at hae
    have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae
      ((intervalRepresentativeRealL hab (c • u)).continuous.comp continuous_projIcc).continuousOn
      (((c • intervalRepresentativeRealL hab u : C(Icc a b, ℂ))).continuous.comp
        continuous_projIcc).continuousOn
    ext t
    have ht := heq t.property
    simp only [projIcc_of_mem hab.le t.property] at ht
    exact ht
  cont := (intervalRepresentativeRealL hab).continuous

/-- Continuous representative on `[a, b]` of `u ∈ W^{1,2}(a, b; ℂ)`. -/
def intervalRepresentative {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) : C(Icc a b, ℂ) :=
  intervalRepresentativeL hab u

@[simp, grind =] theorem intervalRepresentativeL_apply {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    intervalRepresentativeL hab u = intervalRepresentative hab u := rfl

theorem re_intervalRepresentative_apply {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) (t : Icc a b) :
    (intervalRepresentative hab u t).re = W1p.intervalRepresentativeL hab u.re t := by
  change ((W1p.intervalRepresentativeL hab u.re t : ℂ) +
      Complex.I * (W1p.intervalRepresentativeL hab u.im t : ℂ)).re = _
  simp

theorem im_intervalRepresentative_apply {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) (t : Icc a b) :
    (intervalRepresentative hab u t).im = W1p.intervalRepresentativeL hab u.im t := by
  change ((W1p.intervalRepresentativeL hab u.re t : ℂ) +
      Complex.I * (W1p.intervalRepresentativeL hab u.im t : ℂ)).im = _
  simp

theorem value_ae_eq_intervalRepresentative {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    value u =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ intervalRepresentative hab u (projIcc a b hab.le t) :=
  value_ae_eq_intervalRepresentativeRealL hab u

theorem intervalRepresentative_eq_iff {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) (w : C(Icc a b, ℂ)) :
    intervalRepresentative hab u = w ↔
      value u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ w (projIcc a b hab.le t) := by
  refine ⟨fun h ↦ h ▸ value_ae_eq_intervalRepresentative hab u, fun h ↦ ?_⟩
  have hae := (value_ae_eq_intervalRepresentative hab u).symm.trans h
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae
    ((intervalRepresentative hab u).continuous.comp continuous_projIcc).continuousOn
    (w.continuous.comp continuous_projIcc).continuousOn
  ext t
  have ht := heq t.property
  simp only [projIcc_of_mem hab.le t.property] at ht
  exact ht

theorem intervalRepresentative_conj {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) (t : Icc a b) :
    intervalRepresentative hab (conj u) t = star (intervalRepresentative hab u t) := by
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re, re_intervalRepresentative_apply, re_conj]
  · simp only [Complex.star_def, Complex.conj_im, im_intervalRepresentative_apply, im_conj,
      map_neg, neg_apply]

/-- Complex endpoint trace operator `u ↦ (u(a), u(b))` on `W^{1,2}(a, b; ℂ)`. -/
def intervalTraceL {a b : ℝ} (hab : a < b) :
    W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩ →L[ℂ] ℂ × ℂ :=
  ((ContinuousMap.evalCLM ℂ (⟨a, left_mem_Icc.2 hab.le⟩ : Icc a b)).comp
      (intervalRepresentativeL hab)).prod
    ((ContinuousMap.evalCLM ℂ (⟨b, right_mem_Icc.2 hab.le⟩ : Icc a b)).comp
      (intervalRepresentativeL hab))

@[simp, grind =] theorem intervalTraceL_apply {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    intervalTraceL hab u =
      (intervalRepresentative hab u ⟨a, left_mem_Icc.2 hab.le⟩,
        intervalRepresentative hab u ⟨b, right_mem_Icc.2 hab.le⟩) := rfl

/-- Zero endpoint traces characterize `W^{1,2}_0(a, b; ℂ)`. -/
theorem mem_w12ZeroSubmodule_iff_intervalTraceL {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    u ∈ w12ZeroSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩ ↔ intervalTraceL hab u = 0 := by
  rw [mem_w12ZeroSubmodule_iff,
    W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) ENNReal.ofNat_ne_top hab,
    W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) ENNReal.ofNat_ne_top hab,
    intervalTraceL_apply, W1p.intervalTraceL_apply, W1p.intervalTraceL_apply,
    Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, ← re_intervalRepresentative_apply hab u,
    ← im_intervalRepresentative_apply hab u]
  constructor
  · rintro ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩
    exact ⟨Complex.ext hr1 hi1, Complex.ext hr2 hi2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨congrArg Complex.re h1, congrArg Complex.re h2⟩,
      ⟨congrArg Complex.im h1, congrArg Complex.im h2⟩⟩

/-- Every `u ∈ W^{1,2}(a, b; ℂ)` has its clamped continuous representative in `IsInH1Interval a b`.
-/
theorem isInH1Interval_intervalRepresentative {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    IsInH1Interval a b (fun t ↦ intervalRepresentative hab u (projIcc a b hab.le t)) := by
  rw [isInH1Interval_iff]
  refine ⟨((intervalRepresentative hab u).continuous.comp continuous_projIcc).continuousOn,
    ⇑(grad u), ?_, Lp.memLp (grad u)⟩
  exact (hasWeakLineDerivOn u).congr_ae (value_ae_eq_intervalRepresentative hab u)

/-- Almost everywhere on `(a, b)`, `grad u` equals the classical derivative of the continuous
representative of `u`. -/
theorem grad_ae_eq_deriv_intervalRepresentative {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    (grad u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
      deriv (fun t ↦ intervalRepresentative hab u (projIcc a b hab.le t)) :=
  (isInH1Interval_intervalRepresentative hab u).ae_eq_deriv
    ((hasWeakLineDerivOn u).congr_ae (value_ae_eq_intervalRepresentative hab u))

/-- Fundamental theorem of calculus on `[a, b]` for `u ∈ W^{1,2}(a, b; ℂ)`. -/
theorem integral_grad_eq_intervalRepresentative_sub {a b : ℝ} (hab : a < b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) (s t : Icc a b) :
    ∫ r in s.val..t.val, grad u r =
      intervalRepresentative hab u t - intervalRepresentative hab u s := by
  have hw := isInH1Interval_intervalRepresentative hab u
  have hae := grad_ae_eq_deriv_intervalRepresentative hab u
  have hint : ∫ r in s.val..t.val, grad u r =
      ∫ r in s.val..t.val,
        deriv (fun r ↦ intervalRepresentative hab u (projIcc a b hab.le r)) r := by
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : uIoc s.val t.val ⊆ Ioc a b := fun r hr ↦ by
      rcases le_total s.val t.val with hst | hts
      · rw [uIoc_of_le hst] at hr
        exact ⟨s.property.1.trans_lt hr.1, hr.2.trans t.property.2⟩
      · rw [uIoc_of_ge hts] at hr
        exact ⟨t.property.1.trans_lt hr.1, hr.2.trans s.property.2⟩
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae, volume.ae_ne b] with r hr hrb hI
    have hrIoc := hsub hI
    exact hr ⟨hrIoc.1, lt_of_le_of_ne hrIoc.2 hrb⟩
  rw [hint, hw.integral_deriv_eq_sub s.property t.property, projIcc_of_mem hab.le s.property,
    projIcc_of_mem hab.le t.property]

/-- Elements of `W^{1,2}_0(a, b; ℂ)` have clamped continuous representatives in
`IsInH1ZeroInterval a b`. -/
theorem isInH1ZeroInterval_intervalRepresentative {a b : ℝ} (hab : a < b)
    {u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩}
    (hu : u ∈ w12ZeroSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩) :
    IsInH1ZeroInterval a b (fun t ↦ intervalRepresentative hab u (projIcc a b hab.le t)) := by
  have htr := (mem_w12ZeroSubmodule_iff_intervalTraceL hab u).1 hu
  rw [isInH1ZeroInterval_iff]
  refine ⟨isInH1Interval_intervalRepresentative hab u, ?_, ?_⟩
  · simpa [projIcc_of_mem hab.le (left_mem_Icc.2 hab.le)] using congrArg Prod.fst htr
  · simpa [projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)] using congrArg Prod.snd htr

/-- Assemble a `W^{1,2}(a, b; ℂ)` function from any `f ∈ IsInH1Interval a b`. -/
theorem exists_of_isInH1Interval {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : IsInH1Interval a b f) :
    ∃ u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩,
      value u =ᵐ[volume.restrict (Ioo a b)] f ∧
        grad u =ᵐ[volume.restrict (Ioo a b)] deriv f ∧
        ∀ t : Icc a b, intervalRepresentative hab u t = f t := by
  have hf_l2 : MemLp f 2 (volume.restrict (Ioo a b)) := isInL2Interval_iff.mp hf.isInL2Interval
  have hf'_l2 : MemLp (deriv f) 2 (volume.restrict (Ioo a b)) := hf.memLp_deriv
  obtain ⟨u, huv, hug⟩ := exists_of_hasWeakLineDerivOn hf_l2 hf'_l2 hf.hasWeakLineDerivOn_deriv
  have hrep : ∀ t : Icc a b, intervalRepresentative hab u t = f t := by
    have heq : EqOn (fun t ↦ intervalRepresentative hab u (projIcc a b hab.le t)) f (Icc a b) := by
      refine (Measure.eqOn_open_of_ae_eq
        ((value_ae_eq_intervalRepresentative hab u).symm.trans huv) isOpen_Ioo
        (((intervalRepresentative hab u).continuous.comp continuous_projIcc).continuousOn.mono
          Ioo_subset_Icc_self) (hf.continuousOn.mono Ioo_subset_Icc_self)).of_subset_closure
        ((intervalRepresentative hab u).continuous.comp continuous_projIcc).continuousOn
        hf.continuousOn Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
    intro t
    have ht := heq t.property
    simp only [projIcc_of_mem hab.le t.property] at ht
    exact ht
  exact ⟨u, huv, hug, hrep⟩

/-- If `value u` agrees a.e. on `(a, b)` with `f ∈ IsInH1ZeroInterval a b`, then `u ∈ W^{1,2}_0`. -/
theorem mem_w12ZeroSubmodule_of_exists_isInH1ZeroInterval {a b : ℝ} (hab : a < b)
    {u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩} {f : ℝ → ℂ} (hf : IsInH1ZeroInterval a b f)
    (hae : value u =ᵐ[volume.restrict (Ioo a b)] f) :
    u ∈ w12ZeroSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩ := by
  obtain ⟨w, hwv, _, hwr⟩ := exists_of_isInH1Interval hab hf.isInH1Interval
  have huw : u = w := ext_value (Lp.ext (hae.trans hwv.symm))
  rw [huw, mem_w12ZeroSubmodule_iff_intervalTraceL hab, intervalTraceL_apply]
  exact Prod.ext ((hwr _).trans hf.left_eq_zero) ((hwr _).trans hf.right_eq_zero)

/-- Restriction `W^{1,2}(a, b; ℂ) →L[ℂ] W^{1,2}(c, d; ℂ)` for `Ioo c d ⊆ Ioo a b`. -/
def restrictIntervalL {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩ →L[ℂ]
      W12Complex volume ⟨Ioo c d, isOpen_Ioo⟩ where
  toFun u := mk
    (W1p.restrictL (U := ⟨Ioo c d, isOpen_Ioo⟩) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (Ioo_subset_Ioo hac hdb) u.re)
    (W1p.restrictL (U := ⟨Ioo c d, isOpen_Ioo⟩) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (Ioo_subset_Ioo hac hdb) u.im)
  map_add' u v := by ext <;> simp
  map_smul' z u := by ext <;> simp
  cont := by
    rw [continuous_iff_continuousAt]
    intro u
    rw [ContinuousAt, tendsto_iff_re_im]
    let Ωab : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
    let Ωcd : Opens ℝ := ⟨Ioo c d, isOpen_Ioo⟩
    let rL : W1p volume Ωab 2 →L[ℝ] W1p volume Ωcd 2 :=
      W1p.restrictL (mu := volume) (p := 2) (U := Ωcd) (Omega := Ωab) (Ioo_subset_Ioo hac hdb)
    refine ⟨?_, ?_⟩
    · simpa only [Function.comp_def, re_mk, reL_apply] using
        (rL.continuous.comp (reL (mu := volume) (Omega := Ωab)).continuous).tendsto u
    · simpa only [Function.comp_def, im_mk, imL_apply] using
        (rL.continuous.comp (imL (mu := volume) (Omega := Ωab)).continuous).tendsto u

theorem value_restrictIntervalL_ae {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    value (restrictIntervalL hac hdb u) =ᵐ[volume.restrict (Ioo c d)] value u := by
  have hmono : ae (volume.restrict (Ioo c d)) ≤ ae (volume.restrict (Ioo a b)) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl)
  filter_upwards [value_apply_ae (restrictIntervalL hac hdb u),
    (value_apply_ae u).filter_mono hmono,
    W1p.value_restrictL_ae (U := ⟨Ioo c d, isOpen_Ioo⟩) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (Ioo_subset_Ioo hac hdb) u.re,
    W1p.value_restrictL_ae (U := ⟨Ioo c d, isOpen_Ioo⟩) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (Ioo_subset_Ioo hac hdb) u.im] with x h1 h2 hre him
  rw [h1, restrictIntervalL]
  change (W1p.value (W1p.restrictL (Ioo_subset_Ioo hac hdb) u.re) x : ℂ) +
      Complex.I * (W1p.value (W1p.restrictL (Ioo_subset_Ioo hac hdb) u.im) x : ℂ) = _
  rw [hre, him, h2]

theorem grad_restrictIntervalL_ae {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) :
    grad (restrictIntervalL hac hdb u) =ᵐ[volume.restrict (Ioo c d)] grad u := by
  have hmono : ae (volume.restrict (Ioo c d)) ≤ ae (volume.restrict (Ioo a b)) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl)
  filter_upwards [grad_apply_ae (restrictIntervalL hac hdb u),
    (grad_apply_ae u).filter_mono hmono,
    W1p.gradient_restrictL_ae (U := ⟨Ioo c d, isOpen_Ioo⟩) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (Ioo_subset_Ioo hac hdb) u.re,
    W1p.gradient_restrictL_ae (U := ⟨Ioo c d, isOpen_Ioo⟩) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
      (Ioo_subset_Ioo hac hdb) u.im] with x h1 h2 hre him
  rw [h1, restrictIntervalL]
  change (W1p.gradient (W1p.restrictL (Ioo_subset_Ioo hac hdb) u.re) x : ℂ) +
      Complex.I * (W1p.gradient (W1p.restrictL (Ioo_subset_Ioo hac hdb) u.im) x : ℂ) = _
  rw [hre, him, h2]

theorem intervalRepresentative_restrictIntervalL {a b c d : ℝ} (hab : a < b) (hac : a ≤ c)
    (hcd : c < d) (hdb : d ≤ b) (u : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩) (t : Icc c d) :
    intervalRepresentative hcd (restrictIntervalL hac hdb u) t =
      intervalRepresentative hab u ⟨t.val, Icc_subset_Icc hac hdb t.property⟩ := by
  have hmono : ae (volume.restrict (Ioo c d)) ≤ ae (volume.restrict (Ioo a b)) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hac hdb) le_rfl)
  have hae : (fun x ↦ intervalRepresentative hcd (restrictIntervalL hac hdb u)
        (projIcc c d hcd.le x)) =ᵐ[volume.restrict (Ioo c d)]
      fun x ↦ intervalRepresentative hab u (projIcc a b hab.le x) :=
    ((value_ae_eq_intervalRepresentative hcd _).symm.trans
      (value_restrictIntervalL_ae hac hdb u)).trans
        ((value_ae_eq_intervalRepresentative hab u).filter_mono hmono)
  rw [restrict_Ioo_eq_restrict_Icc] at hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume hcd.ne hae
    ((intervalRepresentative hcd _).continuous.comp continuous_projIcc).continuousOn
    ((intervalRepresentative hab u).continuous.comp continuous_projIcc).continuousOn
  have ht := heq t.property
  simpa only [projIcc_of_mem hcd.le t.property,
    projIcc_of_mem hab.le (Icc_subset_Icc hac hdb t.property)] using ht

/-- **Piecewise gluing across an interior point `c ∈ (a, b)`**: if `uL ∈ W^{1,2}(a, c; ℂ)` and
`uR ∈ W^{1,2}(c, b; ℂ)` have matching continuous traces at `c`, they glue to a global element
`w ∈ W^{1,2}(a, b; ℂ)` matching `uL` on `(a, c)` and `uR` on `(c, b)`. -/
theorem exists_of_piecewise {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (uL : W12Complex volume ⟨Ioo a c, isOpen_Ioo⟩)
    (uR : W12Complex volume ⟨Ioo c b, isOpen_Ioo⟩)
    (hmatch : intervalRepresentative hac uL ⟨c, right_mem_Icc.2 hac.le⟩ =
      intervalRepresentative hcb uR ⟨c, left_mem_Icc.2 hcb.le⟩) :
    ∃ w : W12Complex volume ⟨Ioo a b, isOpen_Ioo⟩,
      value w =ᵐ[volume.restrict (Ioo a c)] value uL ∧
        value w =ᵐ[volume.restrict (Ioo c b)] value uR ∧
        grad w =ᵐ[volume.restrict (Ioo a c)] grad uL ∧
        grad w =ᵐ[volume.restrict (Ioo c b)] grad uR := by
  let fL : ℝ → ℂ := fun t ↦ intervalRepresentative hac uL (projIcc a c hac.le t)
  let fR : ℝ → ℂ := fun t ↦ intervalRepresentative hcb uR (projIcc c b hcb.le t)
  let f : ℝ → ℂ := fun t ↦ if t ≤ c then fL t else fR t
  have hfL : EqOn f fL (Iic c) := fun _ (ht : _ ≤ c) ↦ by simp [f, ht]
  have hfR : EqOn f fR (Ici c) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hgt
    · simpa [f, fL, fR, projIcc_of_mem hac.le (right_mem_Icc.2 hac.le),
        projIcc_of_mem hcb.le (left_mem_Icc.2 hcb.le)] using hmatch
    · simp [f, not_le.mpr hgt]
  have hfcont : Continuous f :=
    Continuous.if_le ((intervalRepresentative hac uL).continuous.comp continuous_projIcc)
      ((intervalRepresentative hcb uR).continuous.comp continuous_projIcc)
      continuous_id continuous_const fun t (ht : t = c) ↦ by
        subst ht
        simpa [fL, fR, projIcc_of_mem hac.le (right_mem_Icc.2 hac.le),
          projIcc_of_mem hcb.le (left_mem_Icc.2 hcb.le)] using hmatch
  let g : ℝ → ℂ := fun t ↦ if t < c then grad uL t else grad uR t
  have hgL_sub : MemLp g 2 (volume.restrict (Ioo a c)) := by
    refine (Lp.memLp (grad uL)).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; simp [g, ht.2]
  have hgR_sub : MemLp g 2 (volume.restrict (Ioo c b)) := by
    refine (Lp.memLp (grad uR)).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; simp [g, not_lt.mpr ht.1.le]
  have hgL_ind : MemLp ((Iio c).indicator (grad uL)) 2 (volume.restrict (Ioo a b)) := by
    rw [memLp_indicator_iff_restrict measurableSet_Iio.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Iio,
      show Iio c ∩ Ioo a b = Ioo a c from Set.ext fun t ↦
        ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hcb⟩⟩]
    exact Lp.memLp (grad uL)
  have hgR_ind : MemLp ((Ici c).indicator (grad uR)) 2 (volume.restrict (Ioo a b)) := by
    rw [memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Ici,
      show Ici c ∩ Ioo a b = Ico c b from Set.ext fun t ↦
        ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hac.trans_le h.1, h.2⟩⟩,
      Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    exact Lp.memLp (grad uR)
  have hg_memLp : MemLp g 2 (volume.restrict (Ioo a b)) := by
    have hg_eq : g = (Iio c).indicator (grad uL) + (Ici c).indicator (grad uR) := by
      ext t; by_cases ht : t < c <;> simp [g, ht, not_lt.mp]
    rw [hg_eq]
    exact hgL_ind.add hgR_ind
  have hweak : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f g 1 := by
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
      IntegrableOn.locallyIntegrableOn
        ((isInL2Interval_iff.mp (isInL2Interval_of_continuousOn
          hfcont.continuousOn)).integrable one_le_two),
      IntegrableOn.locallyIntegrableOn (hg_memLp.integrable one_le_two), fun φ ↦ ?_⟩
    have hφ_cd : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
    let ψ : ℝ → ℂ := fun t ↦ ((φ t : ℝ) : ℂ)
    have hψL : IsInH1Interval a c ψ :=
      isInH1Interval_of_contDiff (Complex.ofRealCLM.contDiff.comp hφ_cd)
    have hψR : IsInH1Interval c b ψ :=
      isInH1Interval_of_contDiff (Complex.ofRealCLM.contDiff.comp hφ_cd)
    have hdψ : ∀ t, deriv ψ t = ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) := fun t ↦ by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          ((hφ_cd.differentiable one_ne_zero t).hasDerivAt)).deriv
    have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      not_lt_of_ge le_rfl (φ.tsupport_subset h).1
    have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      not_lt_of_ge le_rfl (φ.tsupport_subset h).2
    have hstarψ : ∀ t, star (ψ t) = ψ t := fun t ↦ Complex.conj_ofReal _
    have hstardψ : ∀ t, star (deriv ψ t) = ((deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) := fun t ↦ by
      rw [hdψ, Complex.star_def, Complex.conj_ofReal]
    have hibpL := integral_deriv_mul_star_add_mul_deriv_star hac.le
      (isInH1Interval_intervalRepresentative hac uL) hψL
    have hibpR := integral_deriv_mul_star_add_mul_deriv_star hcb.le
      (isInH1Interval_intervalRepresentative hcb uR) hψR
    have hfLc_eq : fL c = fR c := by
      simp only [fL, fR, projIcc_of_mem hac.le (right_mem_Icc.2 hac.le),
        projIcc_of_mem hcb.le (left_mem_Icc.2 hcb.le), hmatch]
    have hψa : ψ a = 0 := by simp [ψ, hφa]
    have hψb : ψ b = 0 := by simp [ψ, hφb]
    have hsum_ibp : ((∫ t in a..c, deriv fL t * star (ψ t)) +
        ∫ t in c..b, deriv fR t * star (ψ t)) +
        ((∫ t in a..c, fL t * star (deriv ψ t)) +
        ∫ t in c..b, fR t * star (deriv ψ t)) = 0 := by
      have h1 : (∫ t in a..c, deriv fL t * star (ψ t)) +
          (∫ t in a..c, fL t * star (deriv ψ t)) = fL c * star (ψ c) := by
        dsimp only [fL]
        simpa [hψa, projIcc_of_mem hac.le (right_mem_Icc.2 hac.le)] using hibpL
      have h2 : (∫ t in c..b, deriv fR t * star (ψ t)) +
          (∫ t in c..b, fR t * star (deriv ψ t)) = -(fR c * star (ψ c)) := by
        dsimp only [fR]
        simpa [hψb, projIcc_of_mem hcb.le (left_mem_Icc.2 hcb.le)] using hibpR
      rw [show ((∫ t in a..c, deriv fL t * star (ψ t)) + ∫ t in c..b, deriv fR t * star (ψ t)) +
          ((∫ t in a..c, fL t * star (deriv ψ t)) + ∫ t in c..b, fR t * star (deriv ψ t)) =
          ((∫ t in a..c, deriv fL t * star (ψ t)) + ∫ t in a..c, fL t * star (deriv ψ t)) +
          ((∫ t in c..b, deriv fR t * star (ψ t)) + ∫ t in c..b, fR t * star (deriv ψ t)) by
            ring,
        h1, h2, hfLc_eq, add_neg_cancel]
    have hg_eqL : ∫ t in a..c, deriv fL t * star (ψ t) = ∫ t in a..c, φ t • g t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (grad_ae_eq_deriv_intervalRepresentative hac uL).symm
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae, volume.ae_ne c] with t ht htc hI
      rw [uIoc_of_le hac.le] at hI
      have htIoo : t ∈ Ioo a c := ⟨hI.1, lt_of_le_of_ne hI.2 htc⟩
      rw [ht htIoo, hstarψ, Complex.real_smul, mul_comm (φ t : ℂ)]
      congr 1; simp [g, htIoo.2]
    have hg_eqR : ∫ t in c..b, deriv fR t * star (ψ t) = ∫ t in c..b, φ t • g t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (grad_ae_eq_deriv_intervalRepresentative hcb uR).symm
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae, volume.ae_ne b] with t ht htb hI
      rw [uIoc_of_le hcb.le] at hI
      have htIoo : t ∈ Ioo c b := ⟨hI.1, lt_of_le_of_ne hI.2 htb⟩
      rw [ht htIoo, hstarψ, Complex.real_smul, mul_comm (φ t : ℂ)]
      congr 1; simp [g, not_lt.mpr htIoo.1.le]
    have hld : ∀ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 = deriv (φ : ℝ → ℝ) t := fun t ↦ by
      simp [ContinuousLinearMap.toSpanSingleton_apply,
        ((hφ_cd.differentiable one_ne_zero t).hasDerivAt.hasFDerivAt.hasLineDerivAt 1).lineDeriv]
    have hf_eqL : ∫ t in a..c, fL t * star (deriv ψ t) =
        ∫ t in a..c, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • f t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hac.le] at ht
      rw [hstardψ, hfL ht.2, hld, Complex.real_smul, mul_comm]
    have hf_eqR : ∫ t in c..b, fR t * star (deriv ψ t) =
        ∫ t in c..b, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • f t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hcb.le] at ht
      rw [hstardψ, hfR ht.1, hld, Complex.real_smul, mul_comm]
    have hg_int_ac : IntervalIntegrable (fun t ↦ φ t • g t) volume a c := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hac.le]
      have hbd : ContinuousOn (fun t ↦ (φ t : ℂ)) (Icc a c) :=
        (Complex.continuous_ofReal.comp φ.continuous).continuousOn
      have h1 : MemLp (fun t ↦ (φ t : ℂ)) 2 (volume.restrict (Ioo a c)) :=
        isInL2Interval_iff.mp (isInL2Interval_of_continuousOn hbd)
      exact (h1.integrable_mul hgL_sub).congr (Eventually.of_forall fun t ↦ by
        simp [Complex.real_smul])
    have hg_int_cb : IntervalIntegrable (fun t ↦ φ t • g t) volume c b := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcb.le]
      have hbd : ContinuousOn (fun t ↦ (φ t : ℂ)) (Icc c b) :=
        (Complex.continuous_ofReal.comp φ.continuous).continuousOn
      have h1 : MemLp (fun t ↦ (φ t : ℂ)) 2 (volume.restrict (Ioo c b)) :=
        isInL2Interval_iff.mp (isInL2Interval_of_continuousOn hbd)
      exact (h1.integrable_mul hgR_sub).congr (Eventually.of_forall fun t ↦ by
        simp [Complex.real_smul])
    have hf_int_ac : IntervalIntegrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • f t) volume a c := by
      simp_rw [hld]
      exact ((hφ_cd.continuous_deriv le_rfl).smul hfcont).intervalIntegrable a c
    have hf_int_cb : IntervalIntegrable (fun t ↦ lineDeriv ℝ (φ : ℝ → ℝ) t 1 • f t) volume c b := by
      simp_rw [hld]
      exact ((hφ_cd.continuous_deriv le_rfl).smul hfcont).intervalIntegrable c b
    have hsplit_all (q : ℝ → ℂ) (hqa : IntervalIntegrable q volume a c)
        (hqb : IntervalIntegrable q volume c b)
        (hsupp : ∀ t ∉ Ioo a b, q t = 0) :
        ∫ t, q t = (∫ t in a..c, q t) + ∫ t in c..b, q t := by
      rw [intervalIntegral.integral_add_adjacent_intervals hqa hqb,
        intervalIntegral.integral_of_le (hac.le.trans hcb.le), integral_Ioc_eq_integral_Ioo,
        setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    have hsupp1 : ∀ t ∉ Ioo a b, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • f t = 0 := fun t ht ↦ by
      have h0 : lineDeriv ℝ (φ : ℝ → ℝ) t 1 = 0 := by
        have hnot : t ∉ tsupport (φ : ℝ → ℝ) := fun hm ↦ ht (φ.tsupport_subset hm)
        have hfv : (φ : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
          filter_upwards [(isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl.mem_nhds hnot] with s hs
          exact image_eq_zero_of_notMem_tsupport hs
        have hld :=
          ((hφ_cd.differentiable one_ne_zero t).hasDerivAt.hasFDerivAt.hasLineDerivAt 1).lineDeriv
        rw [hld]
        simp [hfv.deriv_eq]
      simp [h0]
    have hsupp2 : ∀ t ∉ Ioo a b, (φ t : ℝ) • g t = 0 := fun t ht ↦ by
      have h0 : φ t = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ ht (φ.tsupport_subset hm)
      simp [h0]
    rw [hsplit_all _ hf_int_ac hf_int_cb hsupp1, hsplit_all _ hg_int_ac hg_int_cb hsupp2,
      ← hf_eqL, ← hf_eqR, ← hg_eqL, ← hg_eqR]
    exact eq_neg_of_add_eq_zero_right hsum_ibp
  obtain ⟨w, hwv, hwg⟩ := exists_of_hasWeakLineDerivOn
    (isInL2Interval_iff.mp (isInL2Interval_of_continuousOn hfcont.continuousOn)) hg_memLp hweak
  have hmonoL : ae (volume.restrict (Ioo a c)) ≤ ae (volume.restrict (Ioo a b)) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hcb.le) le_rfl)
  have hmonoR : ae (volume.restrict (Ioo c b)) ≤ ae (volume.restrict (Ioo a b)) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hac.le) le_rfl)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hwv.filter_mono hmonoL, (value_ae_eq_intervalRepresentative hac uL),
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
    rw [h1, h2]; simp [f, fL, ht.2.le]
  · filter_upwards [hwv.filter_mono hmonoR, (value_ae_eq_intervalRepresentative hcb uR),
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 ht
    rw [h1, h2]; simp [f, fR, not_le.mpr ht.1]
  · filter_upwards [hwg.filter_mono hmonoL, ae_restrict_mem measurableSet_Ioo] with t h1 ht
    rw [h1]; simp [g, ht.2]
  · filter_upwards [hwg.filter_mono hmonoR, ae_restrict_mem measurableSet_Ioo] with t h1 ht
    rw [h1]; simp [g, not_lt.mpr ht.1.le]

end IntervalRepAndTrace

end TauCeti.W12Complex

end
