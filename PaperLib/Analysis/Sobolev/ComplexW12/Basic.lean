module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Sobolev.W1p.CompactSupport
public import TauCeti.Analysis.Sobolev.W1p.ContDiff
public import TauCeti.Analysis.Sobolev.W1p.LevelSet
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex First-Order Sobolev Spaces `W^{1,2}(Ω; ℂ)`

This module develops the complex Hilbert Sobolev space `W^{1,2}(Ω; ℂ)` on an arbitrary open subset
`Ω` of a finite-dimensional real inner product space `E` equipped with an additive Haar measure `μ`
(in particular `volume`), built directly as the `L²`-Hilbert complexification of
`TauCeti.W1p μ Ω 2`.

## Main declarations

* `TauCeti.W12Complex`, `TauCeti.W12Complex.re`, `TauCeti.W12Complex.im`, `TauCeti.W12Complex.mk`,
  `TauCeti.W12Complex.reL`, `TauCeti.W12Complex.imL`, `TauCeti.W12Complex.valueL`,
  `TauCeti.W12Complex.value`, `TauCeti.W12Complex.valueL_injective`, `TauCeti.W12Complex.gradReL`,
  `TauCeti.W12Complex.gradImL`, `TauCeti.W12Complex.gradRe`, `TauCeti.W12Complex.gradIm`,
  `TauCeti.W12Complex.norm_sq_eq_value_grad`, `TauCeti.W12Complex.tendsto_iff_re_im`,
  `TauCeti.w12ComplexSubmodule`.
* `TauCeti.w12ZeroSubmodule`, `TauCeti.w12ZeroSubmodule_isClosed`,
  `TauCeti.w12ZeroSubmodule_dense_in_L2`, `TauCeti.W12Complex.ofSmoothCompactSupport`,
  `TauCeti.mixedSubmodule`, `TauCeti.w12ZeroSubmodule_le_mixedSubmodule`.
* `TauCeti.W12Complex.grad_ae_eq_zero_of_value_eq_zero`: locality of the complex weak gradient.
* `TauCeti.exists_nonzero_w12ZeroSubmodule_real`: non-vacuity witness.

## References

* Jay Gopalakrishnan, Michael Neunteufel, *Guided modes of helical waveguides*, arXiv:2506.03276
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### The complex Sobolev space `W^{1,2}(Ω; ℂ)` -/

section ComplexW12Space

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}

/-- The complex first-order Hilbert Sobolev space `W^{1,2}(Ω, μ; ℂ)` as the `L²`-Hilbert
complexification of `TauCeti.W1p mu Omega 2`. -/
abbrev W12Complex (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) : Type _ :=
  WithLp 2 (Complexification (W1p mu Omega 2))

namespace W12Complex

/-- Real part of an element of `W^{1,2}(Ω, μ; ℂ)`. -/
def re (u : W12Complex mu Omega) : W1p mu Omega 2 := u.ofLp.re

/-- Imaginary part of an element of `W^{1,2}(Ω, μ; ℂ)`. -/
def im (u : W12Complex mu Omega) : W1p mu Omega 2 := u.ofLp.im

/-- Construct an element of `W^{1,2}(Ω, μ; ℂ)` from its real and imaginary parts. -/
def mk (uRe uIm : W1p mu Omega 2) : W12Complex mu Omega := WithLp.toLp 2 ⟨uRe, uIm⟩

theorem re_def (u : W12Complex mu Omega) : u.re = u.ofLp.re := rfl

theorem im_def (u : W12Complex mu Omega) : u.im = u.ofLp.im := rfl

theorem mk_def (uRe uIm : W1p mu Omega 2) : mk uRe uIm = WithLp.toLp 2 ⟨uRe, uIm⟩ := rfl

@[simp, grind =] theorem re_mk (uRe uIm : W1p mu Omega 2) : (mk uRe uIm).re = uRe := rfl

@[simp, grind =] theorem im_mk (uRe uIm : W1p mu Omega 2) : (mk uRe uIm).im = uIm := rfl

@[simp, grind =] theorem mk_re_im (u : W12Complex mu Omega) : mk u.re u.im = u := rfl

@[ext]
theorem ext {u v : W12Complex mu Omega} (hre : u.re = v.re) (him : u.im = v.im) : u = v :=
  WithLp.ofLp_injective 2 (Complexification.ext hre him)

@[simp] theorem re_zero : (0 : W12Complex mu Omega).re = 0 := rfl

@[simp] theorem im_zero : (0 : W12Complex mu Omega).im = 0 := rfl

@[simp] theorem re_add (u v : W12Complex mu Omega) : (u + v).re = u.re + v.re := rfl

@[simp] theorem im_add (u v : W12Complex mu Omega) : (u + v).im = u.im + v.im := rfl

@[simp] theorem re_sub (u v : W12Complex mu Omega) : (u - v).re = u.re - v.re := rfl

@[simp] theorem im_sub (u v : W12Complex mu Omega) : (u - v).im = u.im - v.im := rfl

@[simp] theorem re_neg (u : W12Complex mu Omega) : (-u).re = -u.re := rfl

@[simp] theorem im_neg (u : W12Complex mu Omega) : (-u).im = -u.im := rfl

@[simp] theorem re_smul (c : ℂ) (u : W12Complex mu Omega) :
    (c • u).re = c.re • u.re - c.im • u.im := rfl

@[simp] theorem im_smul (c : ℂ) (u : W12Complex mu Omega) :
    (c • u).im = c.im • u.re + c.re • u.im := rfl

theorem norm_sq_eq (u : W12Complex mu Omega) : ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2 :=
  WithLp.complexification_norm_sq_eq u

/-- Real-part projection as a continuous `ℝ`-linear map. -/
def reL : W12Complex mu Omega →L[ℝ] W1p mu Omega 2 :=
  (WithLp.fstL 2 ℝ (W1p mu Omega 2) (W1p mu Omega 2)).comp
    (WithLp.complexificationEquivProd (W1p mu Omega 2)).toLinearIsometry.toContinuousLinearMap

/-- Imaginary-part projection as a continuous `ℝ`-linear map. -/
def imL : W12Complex mu Omega →L[ℝ] W1p mu Omega 2 :=
  (WithLp.sndL 2 ℝ (W1p mu Omega 2) (W1p mu Omega 2)).comp
    (WithLp.complexificationEquivProd (W1p mu Omega 2)).toLinearIsometry.toContinuousLinearMap

@[simp, grind =] theorem reL_apply (u : W12Complex mu Omega) : reL u = u.re := by
  simp [reL, re_def]

@[simp, grind =] theorem imL_apply (u : W12Complex mu Omega) : imL u = u.im := by
  simp [imL, im_def]

/-- Weak gradient of the real part as a continuous `ℝ`-linear map. -/
def gradReL : W12Complex mu Omega →L[ℝ] Lp E 2 (mu.restrict Omega) := W1p.gradient.comp reL

/-- Weak gradient of the imaginary part as a continuous `ℝ`-linear map. -/
def gradImL : W12Complex mu Omega →L[ℝ] Lp E 2 (mu.restrict Omega) := W1p.gradient.comp imL

/-- Weak gradient of the real part of `u`. -/
def gradRe (u : W12Complex mu Omega) : Lp E 2 (mu.restrict Omega) := gradReL u

/-- Weak gradient of the imaginary part of `u`. -/
def gradIm (u : W12Complex mu Omega) : Lp E 2 (mu.restrict Omega) := gradImL u

theorem gradRe_def (u : W12Complex mu Omega) : gradRe u = W1p.gradient u.re := by
  simp [gradRe, gradReL]

theorem gradIm_def (u : W12Complex mu Omega) : gradIm u = W1p.gradient u.im := by
  simp [gradIm, gradImL]

@[simp, grind =] theorem gradReL_apply (u : W12Complex mu Omega) : gradReL u = gradRe u := rfl

@[simp, grind =] theorem gradImL_apply (u : W12Complex mu Omega) : gradImL u = gradIm u := rfl

/-- Embedding `L²(Ω; ℝ) →L[ℝ] L²(Ω; ℂ)` along the real axis. -/
def ofRealLpCLM (mu : Measure E) (Omega : Opens E) :
    Lp ℝ 2 (mu.restrict Omega) →L[ℝ] Lp ℂ 2 (mu.restrict Omega) :=
  Complex.ofRealCLM.compLpL 2 (mu.restrict Omega)

/-- Embedding `L²(Ω; ℝ) →L[ℝ] L²(Ω; ℂ)` along the imaginary axis. -/
def iMulOfRealLpCLM (mu : Measure E) (Omega : Opens E) :
    Lp ℝ 2 (mu.restrict Omega) →L[ℝ] Lp ℂ 2 (mu.restrict Omega) :=
  ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 (mu.restrict Omega)

omit [InnerProductSpace ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
private lemma coeFn_ofRealLpCLM (f : Lp ℝ 2 (mu.restrict Omega)) :
    ⇑(ofRealLpCLM mu Omega f) =ᵐ[mu.restrict Omega] fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

omit [InnerProductSpace ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure] in
private lemma coeFn_iMulOfRealLpCLM (f : Lp ℝ 2 (mu.restrict Omega)) :
    ⇑(iMulOfRealLpCLM mu Omega f) =ᵐ[mu.restrict Omega] fun x ↦ Complex.I * (f x : ℂ) := by
  filter_upwards [((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL (p := 2)
    (μ := mu.restrict Omega) f] with x hx
  change ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 (mu.restrict Omega) f x = _
  rw [hx]; simp [Complex.real_smul, mul_comm]

/-- Continuous `ℝ`-linear value embedding `W^{1,2}(Ω, μ; ℂ) →L[ℝ] L²(Ω, μ; ℂ)`. -/
def valueRealL : W12Complex mu Omega →L[ℝ] Lp ℂ 2 (mu.restrict Omega) :=
  ((ofRealLpCLM mu Omega).comp (W1p.value.comp reL)) +
    ((iMulOfRealLpCLM mu Omega).comp (W1p.value.comp imL))

private lemma valueRealL_apply_eq (u : W12Complex mu Omega) :
    valueRealL u = ofRealLpCLM mu Omega (W1p.value u.re) +
      iMulOfRealLpCLM mu Omega (W1p.value u.im) := by
  simp [valueRealL]

private lemma valueRealL_apply_ae (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      valueRealL u x = (W1p.value u.re x : ℂ) + Complex.I * (W1p.value u.im x : ℂ) := by
  rw [valueRealL_apply_eq]
  filter_upwards [Lp.coeFn_add (ofRealLpCLM mu Omega (W1p.value u.re))
      (iMulOfRealLpCLM mu Omega (W1p.value u.im)),
    coeFn_ofRealLpCLM (W1p.value u.re), coeFn_iMulOfRealLpCLM (W1p.value u.im)]
    with x hadd hre him
  rw [hadd, Pi.add_apply, hre, him]

private lemma complex_smul_expand (c : ℂ) (a b : ℝ) :
    ((c.re * a - c.im * b : ℝ) : ℂ) + Complex.I * ((c.im * a + c.re * b : ℝ) : ℂ) =
      c * ((a : ℂ) + Complex.I * (b : ℂ)) := by
  apply Complex.ext <;> simp; ring

/-- Continuous `ℂ`-linear value embedding `W^{1,2}(Ω, μ; ℂ) →L[ℂ] L²(Ω, μ; ℂ)`. -/
def valueL : W12Complex mu Omega →L[ℂ] Lp ℂ 2 (mu.restrict Omega) where
  toFun := valueRealL
  map_add' := valueRealL.map_add
  map_smul' c u := by
    apply Lp.ext
    have hre1 : W1p.value (c • u).re =ᵐ[mu.restrict Omega]
        fun x ↦ c.re * W1p.value u.re x - c.im * W1p.value u.im x := by
      rw [re_smul]
      filter_upwards [W1p.value_sub_ae (c.re • u.re) (c.im • u.im),
        W1p.value_smul_ae c.re u.re, W1p.value_smul_ae c.im u.im] with x hsub hs1 hs2
      rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have him1 : W1p.value (c • u).im =ᵐ[mu.restrict Omega]
        fun x ↦ c.im * W1p.value u.re x + c.re * W1p.value u.im x := by
      rw [im_smul]
      filter_upwards [W1p.value_add_ae (c.im • u.re) (c.re • u.im),
        W1p.value_smul_ae c.im u.re, W1p.value_smul_ae c.re u.im] with x hadd hs3 hs4
      rw [hadd, Pi.add_apply, hs3, hs4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    filter_upwards [valueRealL_apply_ae (c • u), Lp.coeFn_smul c (valueRealL u),
      valueRealL_apply_ae u, hre1, him1] with x hcu hsm hu hr hi
    change valueRealL (c • u) x = (c • valueRealL u) x
    rw [hcu, hr, hi, hsm, Pi.smul_apply, smul_eq_mul, hu]
    exact complex_smul_expand c (W1p.value u.re x) (W1p.value u.im x)
  cont := valueRealL.continuous

/-- The underlying `L²(Ω, μ; ℂ)` function of `u ∈ W^{1,2}(Ω, μ; ℂ)`. -/
def value (u : W12Complex mu Omega) : Lp ℂ 2 (mu.restrict Omega) := valueL u

@[simp, grind =] theorem valueL_apply (u : W12Complex mu Omega) : valueL u = value u := rfl

theorem value_apply_ae (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      value u x = (W1p.value u.re x : ℂ) + Complex.I * (W1p.value u.im x : ℂ) :=
  valueRealL_apply_ae u

theorem re_value_apply_ae (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega, (value u x).re = W1p.value u.re x := by
  filter_upwards [value_apply_ae u] with x hx; rw [hx]; simp

theorem im_value_apply_ae (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega, (value u x).im = W1p.value u.im x := by
  filter_upwards [value_apply_ae u] with x hx; rw [hx]; simp

/-- The value map `W12Complex.valueL` is injective. -/
theorem valueL_injective [FiniteDimensional ℝ E] :
    Function.Injective (valueL (mu := mu) (Omega := Omega)) := by
  intro u v huv
  have hae : ⇑(value u) =ᵐ[mu.restrict Omega] ⇑(value v) := Lp.ext_iff.mp huv
  refine ext (W1p.ext_value (Lp.ext ?_)) (W1p.ext_value (Lp.ext ?_))
  · filter_upwards [re_value_apply_ae u, re_value_apply_ae v, hae] with x hu hv heq
    rw [← hu, ← hv, heq]
  · filter_upwards [im_value_apply_ae u, im_value_apply_ae v, hae] with x hu hv heq
    rw [← hu, ← hv, heq]

theorem ext_value [FiniteDimensional ℝ E] {u v : W12Complex mu Omega} (h : value u = value v) :
    u = v := valueL_injective h

/-- Squared Hilbert norm decomposition: `‖u‖² = ‖value u‖² + ‖gradRe u‖² + ‖gradIm u‖²`. -/
theorem norm_sq_eq_value_grad (u : W12Complex mu Omega) :
    ‖u‖ ^ 2 = ‖value u‖ ^ 2 + ‖gradRe u‖ ^ 2 + ‖gradIm u‖ ^ 2 := by
  have hval : ‖value u‖ ^ 2 = ‖W1p.value u.re‖ ^ 2 + ‖W1p.value u.im‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (value u),
      ← Lp.integral_norm_sq_eq_norm_sq (W1p.value u.re),
      ← Lp.integral_norm_sq_eq_norm_sq (W1p.value u.im),
      ← integral_add (Lp.memLp (W1p.value u.re)).norm.integrable_sq
        (Lp.memLp (W1p.value u.im)).norm.integrable_sq]
    refine integral_congr_ae ?_
    filter_upwards [value_apply_ae u] with x hx
    rw [hx, Complex.sq_norm, Complex.normSq_apply]; simp [Real.norm_eq_abs, sq_abs]; ring
  rw [norm_sq_eq, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.re,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.im, hval, gradRe_def, gradIm_def]
  ring

/-- Convergence in `W12Complex` is equivalent to convergence of real and imaginary parts. -/
theorem tendsto_iff_re_im {ι : Type*} {l : Filter ι}
    {v : ι → W12Complex mu Omega} {u : W12Complex mu Omega} :
    Tendsto v l (𝓝 u) ↔
      Tendsto (fun i ↦ (v i).re) l (𝓝 u.re) ∧ Tendsto (fun i ↦ (v i).im) l (𝓝 u.im) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  · simpa only [Function.comp_def, reL_apply] using
      ((reL (mu := mu) (Omega := Omega)).continuous.tendsto u).comp h
  · simpa only [Function.comp_def, imL_apply] using
      ((imL (mu := mu) (Omega := Omega)).continuous.tendsto u).comp h
  · rw [tendsto_iff_norm_sub_tendsto_zero] at hre him ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using hre.add him)
    have hsq : ‖v i - u‖ ^ 2 ≤ (‖(v i).re - u.re‖ + ‖(v i).im - u.im‖) ^ 2 := by
      rw [norm_sq_eq, re_sub, im_sub]
      nlinarith [norm_nonneg ((v i).re - u.re), norm_nonneg ((v i).im - u.im)]
    have hle : ‖v i - u‖ ≤ ‖(v i).re - u.re‖ + ‖(v i).im - u.im‖ := by
      nlinarith [norm_nonneg (v i - u), norm_nonneg ((v i).re - u.re),
        norm_nonneg ((v i).im - u.im)]
    exact hle

end W12Complex

/-- The complex Sobolev subspace `W^{1,2}(Ω, μ; ℂ)` viewed inside `L²(Ω, μ; ℂ)`. -/
def w12ComplexSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) :
    Submodule ℂ (Lp ℂ 2 (mu.restrict Omega)) :=
  LinearMap.range (W12Complex.valueL (mu := mu) (Omega := Omega) :
    W12Complex mu Omega →ₗ[ℂ] Lp ℂ 2 (mu.restrict Omega))

theorem w12ComplexSubmodule_def :
    w12ComplexSubmodule mu Omega =
      LinearMap.range (W12Complex.valueL (mu := mu) (Omega := Omega) :
        W12Complex mu Omega →ₗ[ℂ] Lp ℂ 2 (mu.restrict Omega)) := rfl

@[simp, grind =]
theorem mem_w12ComplexSubmodule_iff (f : Lp ℂ 2 (mu.restrict Omega)) :
    f ∈ w12ComplexSubmodule mu Omega ↔ ∃ u : W12Complex mu Omega, W12Complex.value u = f :=
  Iff.rfl

/-! ### Dirichlet subspace `W^{1,2}_0(Ω; ℂ)` and mixed boundary subspace -/

section FiniteDim

variable [FiniteDimensional ℝ E]

/-- The homogeneous Dirichlet complex Sobolev subspace `W^{1,2}_0(Ω, μ; ℂ)`. -/
def w12ZeroSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) :
    Submodule ℂ (W12Complex mu Omega) :=
  (w1p0Submodule mu Omega 2).toSubmodule.complexifyL2

theorem w12ZeroSubmodule_def :
    w12ZeroSubmodule mu Omega = (w1p0Submodule mu Omega 2).toSubmodule.complexifyL2 := rfl

@[simp, grind =]
theorem mem_w12ZeroSubmodule_iff (u : W12Complex mu Omega) :
    u ∈ w12ZeroSubmodule mu Omega ↔
      u.re ∈ w1p0Submodule mu Omega 2 ∧ u.im ∈ w1p0Submodule mu Omega 2 :=
  Submodule.mem_complexifyL2 _ u

/-- `w12ZeroSubmodule` is a closed subspace of `W12Complex`. -/
theorem w12ZeroSubmodule_isClosed :
    IsClosed (w12ZeroSubmodule mu Omega : Set (W12Complex mu Omega)) := by
  have heq : (w12ZeroSubmodule mu Omega : Set (W12Complex mu Omega)) =
      (W12Complex.reL (mu := mu) (Omega := Omega) ⁻¹'
        (w1p0Submodule mu Omega 2 : Set (W1p mu Omega 2))) ∩
      (W12Complex.imL (mu := mu) (Omega := Omega) ⁻¹'
        (w1p0Submodule mu Omega 2 : Set (W1p mu Omega 2))) := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_preimage,
      W12Complex.reL_apply, W12Complex.imL_apply]
    exact mem_w12ZeroSubmodule_iff u
  rw [heq]
  exact ((w1p0Submodule mu Omega 2).isClosed.preimage
      (W12Complex.reL (mu := mu) (Omega := Omega)).continuous).inter
    ((w1p0Submodule mu Omega 2).isClosed.preimage
      (W12Complex.imL (mu := mu) (Omega := Omega)).continuous)

/-- `W^{1,2}_0(Ω, μ; ℂ)` embeds densely into `L²(Ω, μ; ℂ)` via `W12Complex.valueL`. -/
theorem w12ZeroSubmodule_dense_in_L2 :
    Dense (W12Complex.valueL '' (w12ZeroSubmodule mu Omega : Set (W12Complex mu Omega))) := by
  rw [Metric.dense_iff]
  intro f ε hε
  let fRe : Lp ℝ 2 (mu.restrict Omega) := Complex.reCLM.compLpL 2 (mu.restrict Omega) f
  let fIm : Lp ℝ 2 (mu.restrict Omega) := Complex.imCLM.compLpL 2 (mu.restrict Omega) f
  have hd := Metric.dense_iff.mp (W1p0.denseRange_valueL_two (mu := mu) (Omega := Omega))
  obtain ⟨_, hRe, ⟨uRe, rfl⟩⟩ := hd fRe (ε / 2) (half_pos hε)
  obtain ⟨_, hIm, ⟨uIm, rfl⟩⟩ := hd fIm (ε / 2) (half_pos hε)
  refine ⟨W12Complex.value (W12Complex.mk uRe.val uIm.val), ?_,
    ⟨W12Complex.mk uRe.val uIm.val, (mem_w12ZeroSubmodule_iff _).mpr ⟨uRe.property, uIm.property⟩,
      rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hRe hIm ⊢
  have hdiff : ∀ᵐ x ∂mu.restrict Omega,
      ‖(W12Complex.value (W12Complex.mk uRe.val uIm.val) - f) x‖ ≤
        1 * ‖(W1p0.valueL uRe - fRe) x‖ + 1 * ‖(W1p0.valueL uIm - fIm) x‖ := by
    filter_upwards [Lp.coeFn_sub (W12Complex.value (W12Complex.mk uRe.val uIm.val)) f,
      W12Complex.value_apply_ae (W12Complex.mk uRe.val uIm.val),
      Lp.coeFn_sub (W1p0.valueL uRe) fRe, Lp.coeFn_sub (W1p0.valueL uIm) fIm,
      Complex.reCLM.coeFn_compLpL (p := 2) (μ := mu.restrict Omega) f,
      Complex.imCLM.coeFn_compLpL (p := 2) (μ := mu.restrict Omega) f]
      with x hsub hval hsubRe hsubIm hre him
    rw [one_mul, one_mul, hsub, Pi.sub_apply, hval, hsubRe, Pi.sub_apply, hsubIm, Pi.sub_apply]
    simp only [W12Complex.re_mk, W12Complex.im_mk, W1p0.valueL_apply, fRe, fIm]
    rw [hre, him, Complex.reCLM_apply, Complex.imCLM_apply]
    have hsplit : ((W1p.value uRe.val x : ℂ) + Complex.I * (W1p.value uIm.val x : ℂ)) - f x =
        ((W1p.value uRe.val x - (f x).re : ℝ) : ℂ) +
          Complex.I * ((W1p.value uIm.val x - (f x).im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hsplit]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real])
  have hle : ‖W12Complex.value (W12Complex.mk uRe.val uIm.val) - f‖ ≤
      ‖W1p0.valueL uRe - fRe‖ + ‖W1p0.valueL uIm - fIm‖ := by
    simpa using Lp.norm_le_add_of_ae_norm_le zero_le_one zero_le_one hdiff
  linarith

/-- Smooth compactly supported complex function on `E` restricted to `W12Complex mu Omega`. -/
def W12Complex.ofSmoothCompactSupport {φ : E → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hcpt : HasCompactSupport φ) : W12Complex mu Omega :=
  let hRe : ContDiff ℝ 1 (fun x ↦ (φ x).re) := (Complex.reCLM.contDiff.comp hφ).of_le (by simp)
  let hIm : ContDiff ℝ 1 (fun x ↦ (φ x).im) := (Complex.imCLM.contDiff.comp hφ).of_le (by simp)
  let hcptRe : HasCompactSupport (fun x ↦ (φ x).re) := hcpt.comp_left Complex.zero_re
  let hcptIm : HasCompactSupport (fun x ↦ (φ x).im) := hcpt.comp_left Complex.zero_im
  W12Complex.mk
    (W1p.restrictL (le_top : Omega ≤ ⊤)
      (W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := mu) (p := 2) hRe hcptRe).choose)
    (W1p.restrictL (le_top : Omega ≤ ⊤)
      (W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := mu) (p := 2) hIm hcptIm).choose)

theorem W12Complex.value_ofSmoothCompactSupport_ae {φ : E → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hcpt : HasCompactSupport φ) :
    ∀ᵐ x ∂mu.restrict Omega,
      W12Complex.value (W12Complex.ofSmoothCompactSupport (mu := mu) (Omega := Omega) hφ hcpt) x =
        φ x := by
  set hRe : ContDiff ℝ 1 (fun x ↦ (φ x).re) := (Complex.reCLM.contDiff.comp hφ).of_le (by simp)
  set hIm : ContDiff ℝ 1 (fun x ↦ (φ x).im) := (Complex.imCLM.contDiff.comp hφ).of_le (by simp)
  set hcptRe : HasCompactSupport (fun x ↦ (φ x).re) := hcpt.comp_left Complex.zero_re
  set hcptIm : HasCompactSupport (fun x ↦ (φ x).im) := hcpt.comp_left Complex.zero_im
  have hvRe := (W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
    (mu := mu) (p := 2) hRe hcptRe).choose_spec.1
  have hvIm := (W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
    (mu := mu) (p := 2) hIm hcptIm).choose_spec.1
  have hmono : ae (mu.restrict (Omega : Set E)) ≤ ae mu := ae_mono Measure.restrict_le_self
  filter_upwards [W12Complex.value_apply_ae
      (W12Complex.ofSmoothCompactSupport (mu := mu) (Omega := Omega) hφ hcpt),
    W1p.value_restrictL_ae (le_top : Omega ≤ ⊤)
      (W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := mu) (p := 2) hRe hcptRe).choose,
    W1p.value_restrictL_ae (le_top : Omega ≤ ⊤)
      (W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := mu) (p := 2) hIm hcptIm).choose,
    hvRe.filter_mono hmono, hvIm.filter_mono hmono] with x hval hrRe hrIm h1 h2
  rw [hval]
  change ((W1p.value (W1p.restrictL (le_top : Omega ≤ ⊤) _) x : ℂ)) +
      Complex.I * (W1p.value (W1p.restrictL (le_top : Omega ≤ ⊤) _) x : ℂ) = φ x
  rw [hrRe, hrIm, h1, h2]; simp [mul_comm Complex.I]

/-- Smooth core of the mixed boundary space: restrictions of smooth compactly supported complex
functions on `E \ Γ₀`. -/
def mixedCoreSet (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (Γ₀ : Set E) :
    Set (W12Complex mu Omega) :=
  {u | ∃ (φ : E → ℂ) (hφ : ContDiff ℝ ∞ φ) (hcpt : HasCompactSupport φ),
    Disjoint (tsupport φ) Γ₀ ∧
      u = W12Complex.ofSmoothCompactSupport (mu := mu) (Omega := Omega) hφ hcpt}

/-- The mixed boundary Sobolev subspace `H¹_{Γ₀}(Ω, μ; ℂ)`. -/
def mixedSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (Γ₀ : Set E) :
    Submodule ℂ (W12Complex mu Omega) :=
  (Submodule.span ℂ (mixedCoreSet mu Omega Γ₀)).topologicalClosure

theorem mixedSubmodule_def (Γ₀ : Set E) :
    mixedSubmodule mu Omega Γ₀ =
      (Submodule.span ℂ (mixedCoreSet mu Omega Γ₀)).topologicalClosure := rfl

theorem mixedSubmodule_isClosed (Γ₀ : Set E) :
    IsClosed (mixedSubmodule mu Omega Γ₀ : Set (W12Complex mu Omega)) :=
  Submodule.isClosed_topologicalClosure _

theorem ofSmoothCompactSupport_mem_mixedSubmodule {Γ₀ : Set E} {φ : E → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hcpt : HasCompactSupport φ) (hdisj : Disjoint (tsupport φ) Γ₀) :
    W12Complex.ofSmoothCompactSupport (mu := mu) (Omega := Omega) hφ hcpt ∈
      mixedSubmodule mu Omega Γ₀ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, hcpt, hdisj, rfl⟩)

/-- If `Γ₀ ⊆ frontier Ω`, then `W^{1,2}_0(Ω; ℂ) ≤ mixedSubmodule Ω Γ₀`. -/
theorem w12ZeroSubmodule_le_mixedSubmodule {Γ₀ : Set E} (hΓ : Γ₀ ⊆ frontier (Omega : Set E)) :
    w12ZeroSubmodule mu Omega ≤ mixedSubmodule mu Omega Γ₀ := by
  intro u hu
  have hreal_test : ∀ φ : 𝓓(Omega, ℝ),
      W12Complex.mk (W1p.ofTestFunctionₗ mu Omega 2 φ) 0 ∈ mixedSubmodule mu Omega Γ₀ := by
    intro φ
    let ψ : E → ℂ := fun x ↦ ((φ x : ℝ) : ℂ)
    have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp φ.contDiff
    have hψcpt : HasCompactSupport ψ := φ.hasCompactSupport.comp_left Complex.ofReal_zero
    have hdisj : Disjoint (tsupport ψ) Γ₀ := by
      rw [Set.disjoint_left]; intro x hx hxΓ
      have hmem : x ∈ (Omega : Set E) :=
        ((tsupport_comp_subset Complex.ofReal_zero (φ : E → ℝ)).trans φ.tsupport_subset) hx
      exact (hΓ hxΓ).2 (Omega.isOpen.interior_eq.symm ▸ hmem)
    have heq : W12Complex.mk (W1p.ofTestFunctionₗ mu Omega 2 φ) 0 =
        W12Complex.ofSmoothCompactSupport (mu := mu) (Omega := Omega) hψ hψcpt := by
      refine W12Complex.ext_value (Lp.ext ?_)
      have hzero_val : W1p.value (0 : W1p mu Omega 2) = 0 := map_zero _
      filter_upwards [W12Complex.value_apply_ae
          (W12Complex.mk (W1p.ofTestFunctionₗ mu Omega 2 φ) 0),
        W12Complex.value_ofSmoothCompactSupport_ae (mu := mu) (Omega := Omega) hψ hψcpt,
        W1p.value_ofTestFunctionₗ_ae (mu := mu) (Omega := Omega) (p := 2) φ,
        Lp.coeFn_zero ℝ 2 (mu.restrict Omega)] with x h1 h2 h3 h0
      rw [h1, h2, W12Complex.re_mk, W12Complex.im_mk, h3, hzero_val, h0, Pi.zero_apply]; simp [ψ]
    rw [heq]; exact ofSmoothCompactSupport_mem_mixedSubmodule hψ hψcpt hdisj
  have hreal_mem : ∀ w : W1p mu Omega 2, w ∈ w1p0Submodule mu Omega 2 →
      W12Complex.mk w 0 ∈ mixedSubmodule mu Omega Γ₀ := by
    have hcont : Continuous (fun w : W1p mu Omega 2 ↦ W12Complex.mk w 0) := by
      rw [continuous_iff_continuousAt]; intro w
      rw [ContinuousAt, W12Complex.tendsto_iff_re_im]; exact ⟨tendsto_id, tendsto_const_nhds⟩
    exact fun w hw ↦ w1p0Submodule_subset_of_isClosed
      ((mixedSubmodule_isClosed Γ₀).preimage hcont) hreal_test hw
  have hdecomp : u = W12Complex.mk u.re 0 + Complex.I • W12Complex.mk u.im 0 := by ext <;> simp
  rw [hdecomp]
  have ⟨hre, him⟩ := (mem_w12ZeroSubmodule_iff u).mp hu
  exact (mixedSubmodule mu Omega Γ₀).add_mem (hreal_mem u.re hre)
    ((mixedSubmodule mu Omega Γ₀).smul_mem Complex.I (hreal_mem u.im him))

/-! ### Locality of the complex weak gradient -/

/-- **Locality of the complex weak gradient**: for `u ∈ W^{1,2}(Ω, μ; ℂ)`, almost everywhere on
`Ω`, `value u x = 0` implies `gradRe u x = 0` and `gradIm u x = 0`. -/
theorem W12Complex.grad_ae_eq_zero_of_value_eq_zero (u : W12Complex mu Omega) :
    ∀ᵐ x ∂mu.restrict Omega,
      W12Complex.value u x = 0 → W12Complex.gradRe u x = 0 ∧ W12Complex.gradIm u x = 0 := by
  filter_upwards [W12Complex.re_value_apply_ae u, W12Complex.im_value_apply_ae u,
    W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top u.re 0,
    W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top u.im 0]
    with x hre him hgre hgim h0
  rw [h0, Complex.zero_re] at hre; rw [h0, Complex.zero_im] at him
  rw [W12Complex.gradRe_def, W12Complex.gradIm_def]
  exact ⟨hgre hre.symm, hgim him.symm⟩

end FiniteDim

end ComplexW12Space

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Non-vacuity witness: on `Ω = ⊤` in `ℝ` with Lebesgue measure, `W^{1,2}_0(ℝ; ℂ)` contains a
nonzero function. -/
theorem exists_nonzero_w12ZeroSubmodule_real :
    ∃ u : W12Complex (volume : Measure ℝ) (⊤ : Opens ℝ),
      u ∈ w12ZeroSubmodule (volume : Measure ℝ) (⊤ : Opens ℝ) ∧
        W12Complex.value u ≠ 0 := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := (volume : Measure ℝ))
    (Omega := (⊤ : Opens ℝ)) (p := 2) ⟨(0 : ℝ), trivial⟩
  refine ⟨W12Complex.mk w.val 0,
    (mem_w12ZeroSubmodule_iff _).mpr ⟨w.property,
      (w1p0Submodule (volume : Measure ℝ) ⊤ 2).zero_mem⟩,
      ?_⟩
  intro h0
  apply hw
  apply Lp.ext
  filter_upwards [W12Complex.re_value_apply_ae (W12Complex.mk w.val 0),
    Lp.ext_iff.mp h0, Lp.coeFn_zero ℂ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
    Lp.coeFn_zero ℝ 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))]
    with x hre hv hzC hzR
  rw [W12Complex.re_mk] at hre
  rw [← hre, hv, hzC, hzR]; simp

end NonVacuity

end TauCeti

end
