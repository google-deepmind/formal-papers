/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.DirichletResolvent
public import PaperLib.Analysis.Sobolev.HomogeneousBiharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Complex Zero-Trace Second-Order Sobolev Space `H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` and Green's Identity

This module defines the complex-valued zero-trace second-order Sobolev space
`Sobolev.ComplexZeroTraceH2 μ Ω` (`H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)`) on an open domain `Ω` in a
finite-dimensional real inner product space `E` equipped with an additive Haar measure `μ`,
represented via its real and imaginary parts in `TauCeti.PDE.DirichletW2p.ZeroTraceW2p μ Ω 2`.

We equip `ComplexZeroTraceH2 μ Ω` with its complex vector space structure, pointwise `L²` value,
pointwise complex weak Laplacian (`complexWeakLaplacian`, with compatibility alias `laplacian`),
and squared gradient norm projections together with their `L²` and `L¹` integrability properties,
establish Green's first identity pairing `W^{2,2}(Ω)` against `W^{1,2}_0(Ω)` as well as the
complex identity `∫_Ω conj(Φ) ΔΦ ∂μ = -∫_Ω |∇Φ|² ∂μ`, prove the whole-space (`Ω = ⊤`, `μ = volume`)
comparison bridge with `BiharmonicSchrodinger.DotH2.laplacian`, and construct a concrete non-zero
one-dimensional Dirichlet witness `x ↦ sin x` on `(0, π)`.

## Main declarations

* `Sobolev.ComplexZeroTraceH2`: complex-valued Sobolev space `H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` with real
  and imaginary components in `TauCeti.PDE.DirichletW2p.ZeroTraceW2p μ Ω 2`, carrying
  `AddCommGroup`, `Module ℝ`, and `Module ℂ` structures.
* `Sobolev.ComplexZeroTraceH2.value`, `Sobolev.ComplexZeroTraceH2.complexWeakLaplacian`
  (with compatibility alias `Sobolev.ComplexZeroTraceH2.laplacian`),
  `Sobolev.ComplexZeroTraceH2.gradNormSq`: pointwise value, complex weak Laplacian, and squared
  weak-gradient norm projections with `L²` / `L¹` integrability theorems (`memLp_value`,
  `integrable_norm_value_sq`, `memLp_complexWeakLaplacian`, `integrable_gradNormSq`).
* `Sobolev.setIntegral_value_mul_trace_iteratedGradient_eq_neg`: Green's first identity pairing
  `u ∈ W^{2,2}(Ω)` against `v ∈ W^{1,2}_0(Ω)`.
* `Sobolev.ComplexZeroTraceH2.setIntegral_conj_value_mul_complexWeakLaplacian`,
  `Sobolev.ComplexZeroTraceH2.re_setIntegral_conj_value_mul_complexWeakLaplacian`,
  `Sobolev.ComplexZeroTraceH2.im_setIntegral_conj_value_mul_complexWeakLaplacian`: complex Green's
  first identity `∫_Ω conj(Φ) ΔΦ ∂μ = -∫_Ω |∇Φ|² ∂μ` and its real and imaginary parts.
* `Sobolev.ComplexZeroTraceH2.complexWeakLaplacian_top_ae_eq_dotH2_laplacian`,
  `Sobolev.ComplexZeroTraceH2.integral_norm_complexWeakLaplacian_sq_top_eq_dotH2`: whole-space
  comparison bridge identifying `complexWeakLaplacian` on `Ω = ⊤` with Lebesgue measure `volume`
  with the complexification of `BiharmonicSchrodinger.DotH2.laplacian`.
* `Sobolev.intervalZeroPi`, `Sobolev.sinZeroTraceW2p`, `Sobolev.sinComplexZeroTraceH2`,
  `Sobolev.sinComplexZeroTraceH2_value_not_ae_zero`: non-degenerate 1D Dirichlet witness `sin x` on
  `(0, π)`.

## References

* Shubin Fu, Qing Huo Liu, Qiwei Zhan, Eric T. Chung, Changqing Ye, *MatExPre: A matrix
  exponential preconditioner for the high-frequency Helmholtz equation*, arXiv:2506.03617 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Sobolev

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace
open scoped ENNReal ContDiff Distributions Gradient InnerProductSpace Laplacian

/-! ### Complex zero-trace `H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` carrier and module structure -/

section Carrier

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Complex-valued Sobolev space `H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` of twice weakly differentiable complex
functions on `Ω` whose first-order part vanishes on `∂Ω` in the sense of `W^{1,2}_0(Ω)`,
represented by real and imaginary components in `TauCeti.PDE.DirichletW2p.ZeroTraceW2p μ Ω 2`. -/
@[ext]
structure ComplexZeroTraceH2 (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) where
  /-- Real component in `H²(Ω) ∩ H¹₀(Ω)`. -/
  re : TauCeti.PDE.DirichletW2p.ZeroTraceW2p μ Ω 2
  /-- Imaginary component in `H²(Ω) ∩ H¹₀(Ω)`. -/
  im : TauCeti.PDE.DirichletW2p.ZeroTraceW2p μ Ω 2

namespace ComplexZeroTraceH2

variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Zero element of `ComplexZeroTraceH2 μ Ω`. -/
instance instZero : Zero (ComplexZeroTraceH2 μ Ω) :=
  ⟨⟨0, 0⟩⟩

/-- Addition of elements in `ComplexZeroTraceH2 μ Ω`. -/
instance instAdd : Add (ComplexZeroTraceH2 μ Ω) :=
  ⟨fun Φ Ψ ↦ ⟨Φ.re + Ψ.re, Φ.im + Ψ.im⟩⟩

/-- Negation of an element in `ComplexZeroTraceH2 μ Ω`. -/
instance instNeg : Neg (ComplexZeroTraceH2 μ Ω) :=
  ⟨fun Φ ↦ ⟨-Φ.re, -Φ.im⟩⟩

/-- Subtraction of elements in `ComplexZeroTraceH2 μ Ω`. -/
instance instSub : Sub (ComplexZeroTraceH2 μ Ω) :=
  ⟨fun Φ Ψ ↦ ⟨Φ.re - Ψ.re, Φ.im - Ψ.im⟩⟩

/-- Real scalar multiplication on `ComplexZeroTraceH2 μ Ω`. -/
instance instSMulReal : SMul ℝ (ComplexZeroTraceH2 μ Ω) :=
  ⟨fun r Φ ↦ ⟨r • Φ.re, r • Φ.im⟩⟩

/-- Complex scalar multiplication on `ComplexZeroTraceH2 μ Ω`, matching `TauCeti.W12Complex`. -/
instance instSMulComplex : SMul ℂ (ComplexZeroTraceH2 μ Ω) :=
  ⟨fun c Φ ↦ ⟨c.re • Φ.re - c.im • Φ.im, c.im • Φ.re + c.re • Φ.im⟩⟩

@[simp] theorem zero_re : (0 : ComplexZeroTraceH2 μ Ω).re = 0 := rfl

@[simp] theorem zero_im : (0 : ComplexZeroTraceH2 μ Ω).im = 0 := rfl

@[simp] theorem add_re (Φ Ψ : ComplexZeroTraceH2 μ Ω) : (Φ + Ψ).re = Φ.re + Ψ.re := rfl

@[simp] theorem add_im (Φ Ψ : ComplexZeroTraceH2 μ Ω) : (Φ + Ψ).im = Φ.im + Ψ.im := rfl

@[simp] theorem neg_re (Φ : ComplexZeroTraceH2 μ Ω) : (-Φ).re = -Φ.re := rfl

@[simp] theorem neg_im (Φ : ComplexZeroTraceH2 μ Ω) : (-Φ).im = -Φ.im := rfl

@[simp] theorem sub_re (Φ Ψ : ComplexZeroTraceH2 μ Ω) : (Φ - Ψ).re = Φ.re - Ψ.re := rfl

@[simp] theorem sub_im (Φ Ψ : ComplexZeroTraceH2 μ Ω) : (Φ - Ψ).im = Φ.im - Ψ.im := rfl

@[simp] theorem smul_re (r : ℝ) (Φ : ComplexZeroTraceH2 μ Ω) : (r • Φ).re = r • Φ.re := rfl

@[simp] theorem smul_im (r : ℝ) (Φ : ComplexZeroTraceH2 μ Ω) : (r • Φ).im = r • Φ.im := rfl

@[simp] theorem complex_smul_re (c : ℂ) (Φ : ComplexZeroTraceH2 μ Ω) :
    (c • Φ).re = c.re • Φ.re - c.im • Φ.im := rfl

@[simp] theorem complex_smul_im (c : ℂ) (Φ : ComplexZeroTraceH2 μ Ω) :
    (c • Φ).im = c.im • Φ.re + c.re • Φ.im := rfl

/-- Additive commutative group structure on `ComplexZeroTraceH2 μ Ω`. -/
instance instAddCommGroup : AddCommGroup (ComplexZeroTraceH2 μ Ω) where
  add_assoc Φ Ψ Χ := by ext <;> simp [add_assoc]
  zero_add Φ := by ext <;> simp
  add_zero Φ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel Φ := by ext <;> simp
  add_comm Φ Ψ := by ext <;> simp [add_comm]
  sub_eq_add_neg Φ Ψ := by ext <;> simp [sub_eq_add_neg]

/-- Real vector space structure on `ComplexZeroTraceH2 μ Ω`. -/
instance instModuleReal : Module ℝ (ComplexZeroTraceH2 μ Ω) where
  one_smul Φ := by ext <;> simp
  mul_smul r s Φ := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r Φ Ψ := by ext <;> simp [smul_add]
  add_smul r s Φ := by ext <;> simp [add_smul]
  zero_smul Φ := by ext <;> simp

/-- Complex vector space structure on `ComplexZeroTraceH2 μ Ω`. -/
instance instModuleComplex : Module ℂ (ComplexZeroTraceH2 μ Ω) where
  one_smul Φ := by ext <;> simp
  mul_smul c d Φ := by
    ext <;> simp only [complex_smul_re, complex_smul_im, Complex.mul_re, Complex.mul_im,
      sub_smul, add_smul, smul_sub, smul_add, smul_smul] <;> abel_nf
  smul_zero c := by ext <;> simp
  smul_add c Φ Ψ := by
    ext <;> simp only [complex_smul_re, complex_smul_im, add_re, add_im, smul_add] <;> abel_nf
  add_smul c d Φ := by
    ext <;> simp only [complex_smul_re, complex_smul_im, add_re, add_im, Complex.add_re,
      Complex.add_im, add_smul] <;> abel_nf
  zero_smul Φ := by ext <;> simp

/-- Pointwise `L²` representative `Φ(x) = Φ_re(x) + i Φ_im(x)` of `Φ ∈ H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)`. -/
def value (Φ : ComplexZeroTraceH2 μ Ω) (x : E) : ℂ :=
  (TauCeti.Wkp.value 2 (Φ.re : TauCeti.Wkp μ Ω 2 2) x : ℂ) +
    Complex.I * (TauCeti.Wkp.value 2 (Φ.im : TauCeti.Wkp μ Ω 2 2) x : ℂ)

theorem value_def (Φ : ComplexZeroTraceH2 μ Ω) (x : E) :
    Φ.value x = (TauCeti.Wkp.value 2 (Φ.re : TauCeti.Wkp μ Ω 2 2) x : ℂ) +
      Complex.I * (TauCeti.Wkp.value 2 (Φ.im : TauCeti.Wkp μ Ω 2 2) x : ℂ) := by
  simp only [value]

@[simp]
theorem re_value (Φ : ComplexZeroTraceH2 μ Ω) (x : E) :
    (Φ.value x).re = TauCeti.Wkp.value 2 (Φ.re : TauCeti.Wkp μ Ω 2 2) x := by
  simp [value]

@[simp]
theorem im_value (Φ : ComplexZeroTraceH2 μ Ω) (x : E) :
    (Φ.value x).im = TauCeti.Wkp.value 2 (Φ.im : TauCeti.Wkp μ Ω 2 2) x := by
  simp [value]

/-- Squared complex modulus of `Φ.value x` as the sum of squares of its real and imaginary parts. -/
theorem norm_value_sq (Φ : ComplexZeroTraceH2 μ Ω) (x : E) :
    ‖Φ.value x‖ ^ 2 = TauCeti.Wkp.value 2 (Φ.re : TauCeti.Wkp μ Ω 2 2) x ^ 2 +
      TauCeti.Wkp.value 2 (Φ.im : TauCeti.Wkp μ Ω 2 2) x ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Φ.re_value, Φ.im_value, sq, sq]

/-- The value of `0 : ComplexZeroTraceH2 μ Ω` vanishes almost everywhere on `Ω`. -/
theorem value_zero_ae : (0 : ComplexZeroTraceH2 μ Ω).value =ᵐ[μ.restrict Ω] 0 := by
  have hz : TauCeti.Wkp.value 2 (0 : TauCeti.Wkp μ Ω 2 2) = 0 := by
    rw [← TauCeti.Wkp.valueL_apply]; exact map_zero _
  filter_upwards [Lp.coeFn_zero ℝ 2 (μ.restrict Ω)] with x hx
  rw [value_def, zero_re, zero_im, Submodule.coe_zero, hz, hx, Pi.zero_apply,
    Complex.ofReal_zero, mul_zero, add_zero]
  rfl

/-- Pointwise complex weak Laplacian `ΔΦ(x) = tr(D²Φ_re(x)) + i tr(D²Φ_im(x))` on `Ω` for
`Φ ∈ H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)`. -/
def complexWeakLaplacian (Φ : ComplexZeroTraceH2 μ Ω) (x : E) : ℂ :=
  (LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 (Φ.re : TauCeti.Wkp μ Ω 2 2) x) : ℂ) +
    Complex.I *
      (LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 (Φ.im : TauCeti.Wkp μ Ω 2 2) x) : ℂ)

/-- Definitional unfolding of `Sobolev.ComplexZeroTraceH2.complexWeakLaplacian`. -/
theorem complexWeakLaplacian_def (Φ : ComplexZeroTraceH2 μ Ω) (x : E) :
    Φ.complexWeakLaplacian x =
      (LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 (Φ.re : TauCeti.Wkp μ Ω 2 2) x) : ℂ) +
        Complex.I * (LinearMap.trace ℝ E
          (TauCeti.Wkp.iteratedGradient 1 (Φ.im : TauCeti.Wkp μ Ω 2 2) x) : ℂ) := by
  simp only [complexWeakLaplacian]

/-- Real part of `Φ.complexWeakLaplacian x`. -/
@[simp]
theorem re_complexWeakLaplacian (Φ : ComplexZeroTraceH2 μ Ω) (x : E) :
    (Φ.complexWeakLaplacian x).re =
      LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 (Φ.re : TauCeti.Wkp μ Ω 2 2) x) := by
  simp [complexWeakLaplacian]

/-- Imaginary part of `Φ.complexWeakLaplacian x`. -/
@[simp]
theorem im_complexWeakLaplacian (Φ : ComplexZeroTraceH2 μ Ω) (x : E) :
    (Φ.complexWeakLaplacian x).im =
      LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 (Φ.im : TauCeti.Wkp μ Ω 2 2) x) := by
  simp [complexWeakLaplacian]

/-- The complex weak Laplacian of `0 : ComplexZeroTraceH2 μ Ω` vanishes almost everywhere on `Ω`.
-/
theorem complexWeakLaplacian_zero_ae :
    (0 : ComplexZeroTraceH2 μ Ω).complexWeakLaplacian =ᵐ[μ.restrict Ω] 0 := by
  have hz : TauCeti.Wkp.iteratedGradient 1 (0 : TauCeti.Wkp μ Ω 2 2) = 0 := by
    rw [← TauCeti.Wkp.iteratedGradientL_apply]; exact map_zero _
  filter_upwards [Lp.coeFn_zero (E →L[ℝ] E) 2 (μ.restrict Ω)] with x hx
  rw [complexWeakLaplacian_def, zero_re, zero_im, Submodule.coe_zero, hz, hx, Pi.zero_apply,
    ContinuousLinearMap.toLinearMap_zero, map_zero, Complex.ofReal_zero, mul_zero, add_zero]
  rfl

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Sobolev.ComplexZeroTraceH2.complexWeakLaplacian`. -/
abbrev laplacian (Φ : ComplexZeroTraceH2 μ Ω) (x : E) : ℂ :=
  Φ.complexWeakLaplacian x

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Sobolev.ComplexZeroTraceH2.complexWeakLaplacian_def`. -/
theorem laplacian_def (Φ : ComplexZeroTraceH2 μ Ω) (x : E) :
    Φ.laplacian x =
      (LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 (Φ.re : TauCeti.Wkp μ Ω 2 2) x) : ℂ) +
        Complex.I * (LinearMap.trace ℝ E
          (TauCeti.Wkp.iteratedGradient 1 (Φ.im : TauCeti.Wkp μ Ω 2 2) x) : ℂ) :=
  Φ.complexWeakLaplacian_def x

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Sobolev.ComplexZeroTraceH2.re_complexWeakLaplacian`. -/
theorem re_laplacian (Φ : ComplexZeroTraceH2 μ Ω) (x : E) :
    (Φ.laplacian x).re =
      LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 (Φ.re : TauCeti.Wkp μ Ω 2 2) x) :=
  Φ.re_complexWeakLaplacian x

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Sobolev.ComplexZeroTraceH2.im_complexWeakLaplacian`. -/
theorem im_laplacian (Φ : ComplexZeroTraceH2 μ Ω) (x : E) :
    (Φ.laplacian x).im =
      LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 (Φ.im : TauCeti.Wkp μ Ω 2 2) x) :=
  Φ.im_complexWeakLaplacian x

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Sobolev.ComplexZeroTraceH2.complexWeakLaplacian_zero_ae`. -/
theorem laplacian_zero_ae : (0 : ComplexZeroTraceH2 μ Ω).laplacian =ᵐ[μ.restrict Ω] 0 :=
  complexWeakLaplacian_zero_ae

/-- Pointwise squared Euclidean norm `‖∇Φ_re(x)‖² + ‖∇Φ_im(x)‖²` of the weak gradient of `Φ`. -/
def gradNormSq (Φ : ComplexZeroTraceH2 μ Ω) (x : E) : ℝ :=
  ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (Φ.re : TauCeti.Wkp μ Ω 2 2)) x‖ ^ 2 +
    ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (Φ.im : TauCeti.Wkp μ Ω 2 2)) x‖ ^ 2

theorem gradNormSq_def (Φ : ComplexZeroTraceH2 μ Ω) (x : E) :
    Φ.gradNormSq x =
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (Φ.re : TauCeti.Wkp μ Ω 2 2)) x‖ ^ 2 +
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (Φ.im : TauCeti.Wkp μ Ω 2 2)) x‖ ^ 2 := by
  simp only [gradNormSq]

/-- Pointwise nonnegativity of `Φ.gradNormSq`. -/
theorem gradNormSq_nonneg (Φ : ComplexZeroTraceH2 μ Ω) (x : E) : 0 ≤ Φ.gradNormSq x := by
  rw [gradNormSq_def]; positivity

/-- The value function of any `Φ : ComplexZeroTraceH2 μ Ω` belongs to `L²(Ω; ℂ)`. -/
theorem memLp_value (Φ : ComplexZeroTraceH2 μ Ω) : MemLp Φ.value 2 (μ.restrict Ω) :=
  (Complex.ofRealCLM.comp_memLp (TauCeti.Wkp.value 2 (Φ.re : TauCeti.Wkp μ Ω 2 2))).add
    ((Complex.ofRealCLM.comp_memLp
      (TauCeti.Wkp.value 2 (Φ.im : TauCeti.Wkp μ Ω 2 2))).const_mul Complex.I)

/-- The squared modulus `x ↦ ‖Φ.value x‖ ^ 2` is integrable on `Ω`. -/
theorem integrable_norm_value_sq (Φ : ComplexZeroTraceH2 μ Ω) :
    Integrable (fun x ↦ ‖Φ.value x‖ ^ 2) (μ.restrict Ω) :=
  Φ.memLp_value.integrable_norm_pow (by norm_num)

end ComplexZeroTraceH2

private lemma memLp_trace_iteratedGradient
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} (u : TauCeti.Wkp μ Ω 2 2) :
    MemLp (fun x ↦ LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x)) 2
      (μ.restrict Ω) := by
  simpa only [Function.comp_def, TauCeti.traceCLM_apply] using
    (TauCeti.traceCLM ℝ E).comp_memLp (TauCeti.Wkp.iteratedGradient 1 u)

namespace ComplexZeroTraceH2

variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- The complex weak Laplacian of any `Φ : ComplexZeroTraceH2 μ Ω` belongs to `L²(Ω; ℂ)`. -/
theorem memLp_complexWeakLaplacian (Φ : ComplexZeroTraceH2 μ Ω) :
    MemLp Φ.complexWeakLaplacian 2 (μ.restrict Ω) :=
  (Complex.ofRealCLM.comp_memLp'
    (memLp_trace_iteratedGradient (Φ.re : TauCeti.Wkp μ Ω 2 2))).add
    ((Complex.ofRealCLM.comp_memLp'
      (memLp_trace_iteratedGradient (Φ.im : TauCeti.Wkp μ Ω 2 2))).const_mul Complex.I)

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Sobolev.ComplexZeroTraceH2.memLp_complexWeakLaplacian`. -/
theorem memLp_laplacian (Φ : ComplexZeroTraceH2 μ Ω) : MemLp Φ.laplacian 2 (μ.restrict Ω) :=
  Φ.memLp_complexWeakLaplacian

/-- The squared weak-gradient norm `Φ.gradNormSq` is integrable on `Ω`. -/
theorem integrable_gradNormSq (Φ : ComplexZeroTraceH2 μ Ω) :
    Integrable Φ.gradNormSq (μ.restrict Ω) :=
  ((Lp.memLp (TauCeti.W1p.gradient
      (TauCeti.Wkp.firstOrder 1 (Φ.re : TauCeti.Wkp μ Ω 2 2)))).integrable_norm_pow
    (by norm_num)).add
    ((Lp.memLp (TauCeti.W1p.gradient
      (TauCeti.Wkp.firstOrder 1 (Φ.im : TauCeti.Wkp μ Ω 2 2)))).integrable_norm_pow
      (by norm_num))

end ComplexZeroTraceH2

end Carrier

/-! ### Green's first identity on `W^{2,2}(Ω)` against `W^{1,2}_0(Ω)` -/

section GreenIdentity

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- **Green's first identity on `W^{2,2}(Ω)` against `W^{1,2}_0(Ω)`.** For any
`u ∈ W^{2,2}(Ω)` and `v ∈ W^{1,2}_0(Ω)`, `∫_Ω v · tr(D²u) ∂μ = -∫_Ω ⟪∇v, ∇u⟫_ℝ ∂μ`.
No boundedness or boundary regularity of `Ω` is required. -/
theorem setIntegral_value_mul_trace_iteratedGradient_eq_neg
    (u : TauCeti.Wkp μ Ω 2 2) {v : TauCeti.W1p μ Ω 2}
    (hv : v ∈ TauCeti.w1p0Submodule μ Ω 2) :
    ∫ x in Ω, TauCeti.W1p.value v x *
        LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x) ∂μ =
      -∫ x in Ω, ⟪TauCeti.W1p.gradient v x,
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ ∂μ := by
  let g : Lp E 2 (μ.restrict Ω) := TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)
  let trG : Lp ℝ 2 (μ.restrict Ω) :=
    (TauCeti.traceCLM ℝ E).compLpL 2 (μ.restrict Ω) (TauCeti.Wkp.iteratedGradient 1 u)
  have hg_weak : TauCeti.HasWeakFDerivOn μ Ω g (TauCeti.Wkp.iteratedGradient 1 u) := by
    change TauCeti.HasWeakFDerivOn μ Ω (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))
      (TauCeti.Wkp.iteratedGradient 1 u)
    rw [TauCeti.Wkp.gradient_firstOrder_one]
    exact TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
  have htrG_ae : ∀ᵐ x ∂μ.restrict Ω,
      trG x = LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x) := by
    filter_upwards [(TauCeti.traceCLM ℝ E).coeFn_compLpL (TauCeti.Wkp.iteratedGradient 1 u)]
      with x hx
    rw [hx, TauCeti.traceCLM_apply]
  let L₁ : TauCeti.W1p μ Ω 2 →L[ℝ] ℝ := (innerSL ℝ trG).comp TauCeti.W1p.value
  let L₂ : TauCeti.W1p μ Ω 2 →L[ℝ] ℝ := -(innerSL ℝ g).comp TauCeti.W1p.gradient
  have hL₁_eq (w : TauCeti.W1p μ Ω 2) : L₁ w = ∫ x in Ω, TauCeti.W1p.value w x *
      LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x) ∂μ := by
    change ⟪trG, TauCeti.W1p.value w⟫_ℝ = _
    rw [L2.inner_def]
    refine integral_congr_ae (htrG_ae.mono fun x hx ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hx]
  have hL₂_eq (w : TauCeti.W1p μ Ω 2) : L₂ w = -∫ x in Ω, ⟪TauCeti.W1p.gradient w x,
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ ∂μ := by
    change -⟪g, TauCeti.W1p.gradient w⟫_ℝ = _
    rw [L2.inner_def]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; exact real_inner_comm (TauCeti.W1p.gradient w x) (g x)
  have hmem : v ∈ {w : TauCeti.W1p μ Ω 2 | L₁ w = L₂ w} := by
    refine TauCeti.w1p0Submodule_subset_of_isClosed (isClosed_eq L₁.continuous L₂.continuous)
      (fun φ ↦ ?_) hv
    change L₁ (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ) = L₂ (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ)
    rw [hL₁_eq, hL₂_eq]
    have hlhs : ∫ x in Ω, TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ) x *
          LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x) ∂μ =
        ∫ x, (φ : E → ℝ) x • LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x) ∂μ := by
      calc ∫ x in Ω, TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ) x *
            LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x) ∂μ
          = ∫ x in Ω, (φ : E → ℝ) x •
              LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x) ∂μ := by
            refine integral_congr_ae
              ((TauCeti.W1p.value_ofTestFunctionₗ_ae (p := 2) φ).mono fun x hx ↦ ?_)
            dsimp only; rw [hx, smul_eq_mul]
        _ = ∫ x, (φ : E → ℝ) x •
              LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x) ∂μ := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
            have hφ0 : (φ : E → ℝ) x = 0 :=
              image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (φ.tsupport_subset hx')
            rw [hφ0, zero_smul]
    have hrhs : ∫ x in Ω, ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ) x,
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ ∂μ =
        ∫ x, ⟪∇ (φ : E → ℝ) x, g x⟫_ℝ ∂μ := by
      calc ∫ x in Ω, ⟪TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ μ Ω 2 φ) x,
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ ∂μ
          = ∫ x in Ω, ⟪∇ (φ : E → ℝ) x, g x⟫_ℝ ∂μ := by
            rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
            refine integral_congr_ae
              ((TauCeti.gradientTestFunctionLp_apply_ae 2 φ).mono fun x hx ↦ ?_)
            dsimp only; rw [hx]
        _ = ∫ x, ⟪∇ (φ : E → ℝ) x, g x⟫_ℝ ∂μ := by
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
            have hgrad0 : ∇ (φ : E → ℝ) x = 0 :=
              Function.notMem_support.mp fun hx' ↦
                hx (TauCeti.support_gradient_testFunction_subset φ hx')
            rw [hgrad0, inner_zero_left]
    rw [hlhs, hrhs, hg_weak.integral_inner_gradient_eq_neg_integral_smul_trace φ, neg_neg]
  rw [← hL₁_eq, ← hL₂_eq]; exact hmem

/-- **Complex Green's first identity on `ComplexZeroTraceH2`.** For every
`Φ ∈ H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)`, `∫_Ω conj(Φ(x)) ΔΦ(x) ∂μ = -∫_Ω |∇Φ(x)|² ∂μ`. -/
theorem ComplexZeroTraceH2.setIntegral_conj_value_mul_complexWeakLaplacian
    (Φ : ComplexZeroTraceH2 μ Ω) :
    ∫ x in Ω, starRingEnd ℂ (Φ.value x) * Φ.complexWeakLaplacian x ∂μ =
      -((∫ x in Ω, Φ.gradNormSq x ∂μ : ℝ) : ℂ) := by
  let uRe : TauCeti.Wkp μ Ω 2 2 := Φ.re
  let uIm : TauCeti.Wkp μ Ω 2 2 := Φ.im
  have hRe0 : TauCeti.Wkp.firstOrder 1 uRe ∈ TauCeti.w1p0Submodule μ Ω 2 :=
    TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule.mp Φ.re.property
  have hIm0 : TauCeti.Wkp.firstOrder 1 uIm ∈ TauCeti.w1p0Submodule μ Ω 2 :=
    TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule.mp Φ.im.property
  have hgReRe := setIntegral_value_mul_trace_iteratedGradient_eq_neg uRe hRe0
  have hgImIm := setIntegral_value_mul_trace_iteratedGradient_eq_neg uIm hIm0
  have hgReIm := setIntegral_value_mul_trace_iteratedGradient_eq_neg uIm hRe0
  have hgImRe := setIntegral_value_mul_trace_iteratedGradient_eq_neg uRe hIm0
  rw [TauCeti.Wkp.value_firstOrder] at hgReRe hgImIm hgReIm hgImRe
  change (∫ x in Ω, TauCeti.Wkp.value 2 uRe x *
    LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 uRe x) ∂μ) = _ at hgReRe
  change (∫ x in Ω, TauCeti.Wkp.value 2 uIm x *
    LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 uIm x) ∂μ) = _ at hgImIm
  change (∫ x in Ω, TauCeti.Wkp.value 2 uRe x *
    LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 uIm x) ∂μ) = _ at hgReIm
  change (∫ x in Ω, TauCeti.Wkp.value 2 uIm x *
    LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 uRe x) ∂μ) = _ at hgImRe
  let fReRe : E → ℝ := fun x ↦
    TauCeti.Wkp.value 2 uRe x * LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 uRe x)
  let fImIm : E → ℝ := fun x ↦
    TauCeti.Wkp.value 2 uIm x * LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 uIm x)
  let fReIm : E → ℝ := fun x ↦
    TauCeti.Wkp.value 2 uRe x * LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 uIm x)
  let fImRe : E → ℝ := fun x ↦
    TauCeti.Wkp.value 2 uIm x * LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 uRe x)
  have hint_rere : Integrable fReRe (μ.restrict Ω) :=
    (Lp.memLp _).integrable_mul (memLp_trace_iteratedGradient uRe)
  have hint_imim : Integrable fImIm (μ.restrict Ω) :=
    (Lp.memLp _).integrable_mul (memLp_trace_iteratedGradient uIm)
  have hint_reim : Integrable fReIm (μ.restrict Ω) :=
    (Lp.memLp _).integrable_mul (memLp_trace_iteratedGradient uIm)
  have hint_imre : Integrable fImRe (μ.restrict Ω) :=
    (Lp.memLp _).integrable_mul (memLp_trace_iteratedGradient uRe)
  have h_re_int : Integrable (fun x ↦ (fReRe x : ℂ) + (fImIm x : ℂ)) (μ.restrict Ω) :=
    hint_rere.ofReal.add hint_imim.ofReal
  have h_sub_int : Integrable (fun x ↦ (fReIm x : ℂ) - (fImRe x : ℂ)) (μ.restrict Ω) :=
    hint_reim.ofReal.sub hint_imre.ofReal
  have h_im_int : Integrable (fun x ↦ Complex.I * ((fReIm x : ℂ) - (fImRe x : ℂ)))
      (μ.restrict Ω) :=
    h_sub_int.const_mul Complex.I
  have hpt : (fun x ↦ starRingEnd ℂ (Φ.value x) * Φ.complexWeakLaplacian x) = fun x ↦
      ((fReRe x : ℂ) + (fImIm x : ℂ)) + Complex.I * ((fReIm x : ℂ) - (fImRe x : ℂ)) := by
    ext x; rw [Φ.value_def, Φ.complexWeakLaplacian_def]
    simp only [fReRe, fImIm, fReIm, fImRe, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [hpt, integral_add h_re_int h_im_int, integral_add hint_rere.ofReal hint_imim.ofReal,
    integral_const_mul, integral_sub hint_reim.ofReal hint_imre.ofReal,
    integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal]
  change ((∫ x in Ω, TauCeti.Wkp.value 2 uRe x *
      LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 uRe x) ∂μ : ℝ) : ℂ) +
    ((∫ x in Ω, TauCeti.Wkp.value 2 uIm x *
      LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 uIm x) ∂μ : ℝ) : ℂ) +
    Complex.I * (((∫ x in Ω, TauCeti.Wkp.value 2 uRe x *
      LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 uIm x) ∂μ : ℝ) : ℂ) -
      ((∫ x in Ω, TauCeti.Wkp.value 2 uIm x *
        LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 uRe x) ∂μ : ℝ) : ℂ)) = _
  rw [hgReRe, hgImIm, hgReIm, hgImRe]
  have hcross : ∫ x in Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uRe) x,
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uIm) x⟫_ℝ ∂μ =
      ∫ x in Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uIm) x,
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uRe) x⟫_ℝ ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
  have hdiag : (∫ x in Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uRe) x,
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uRe) x⟫_ℝ ∂μ) +
      (∫ x in Ω, ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uIm) x,
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uIm) x⟫_ℝ ∂μ) =
      ∫ x in Ω, Φ.gradNormSq x ∂μ := by
    have h1 : Integrable (fun x ↦ ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uRe) x‖ ^ 2)
        (μ.restrict Ω) := (Lp.memLp _).integrable_norm_pow (by norm_num)
    have h2 : Integrable (fun x ↦ ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 uIm) x‖ ^ 2)
        (μ.restrict Ω) := (Lp.memLp _).integrable_norm_pow (by norm_num)
    simp_rw [real_inner_self_eq_norm_sq]; rw [← integral_add h1 h2]; rfl
  rw [hcross, sub_self, mul_zero, add_zero, Complex.ofReal_neg, Complex.ofReal_neg, ← neg_add,
    ← Complex.ofReal_add, hdiag]

/-- The real part of `∫_Ω conj(Φ) ΔΦ ∂μ` is `-∫_Ω |∇Φ|² ∂μ ≤ 0`. -/
theorem ComplexZeroTraceH2.re_setIntegral_conj_value_mul_complexWeakLaplacian
    (Φ : ComplexZeroTraceH2 μ Ω) :
    (∫ x in Ω, starRingEnd ℂ (Φ.value x) * Φ.complexWeakLaplacian x ∂μ).re =
        -∫ x in Ω, Φ.gradNormSq x ∂μ ∧
      (∫ x in Ω, starRingEnd ℂ (Φ.value x) * Φ.complexWeakLaplacian x ∂μ).re ≤ 0 := by
  rw [Φ.setIntegral_conj_value_mul_complexWeakLaplacian]
  simp only [Complex.neg_re, Complex.ofReal_re, true_and, Left.neg_nonpos_iff]
  exact integral_nonneg fun x ↦ Φ.gradNormSq_nonneg x

/-- The imaginary part of `∫_Ω conj(Φ) ΔΦ ∂μ` vanishes. -/
theorem ComplexZeroTraceH2.im_setIntegral_conj_value_mul_complexWeakLaplacian
    (Φ : ComplexZeroTraceH2 μ Ω) :
    (∫ x in Ω, starRingEnd ℂ (Φ.value x) * Φ.complexWeakLaplacian x ∂μ).im = 0 := by
  rw [Φ.setIntegral_conj_value_mul_complexWeakLaplacian]; simp

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `ComplexZeroTraceH2.setIntegral_conj_value_mul_complexWeakLaplacian`.
-/
theorem ComplexZeroTraceH2.setIntegral_conj_value_mul_laplacian (Φ : ComplexZeroTraceH2 μ Ω) :
    ∫ x in Ω, starRingEnd ℂ (Φ.value x) * Φ.laplacian x ∂μ =
      -((∫ x in Ω, Φ.gradNormSq x ∂μ : ℝ) : ℂ) :=
  Φ.setIntegral_conj_value_mul_complexWeakLaplacian

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`ComplexZeroTraceH2.re_setIntegral_conj_value_mul_complexWeakLaplacian`. -/
theorem ComplexZeroTraceH2.re_setIntegral_conj_value_mul_laplacian (Φ : ComplexZeroTraceH2 μ Ω) :
    (∫ x in Ω, starRingEnd ℂ (Φ.value x) * Φ.laplacian x ∂μ).re = -∫ x in Ω, Φ.gradNormSq x ∂μ ∧
      (∫ x in Ω, starRingEnd ℂ (Φ.value x) * Φ.laplacian x ∂μ).re ≤ 0 :=
  Φ.re_setIntegral_conj_value_mul_complexWeakLaplacian

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`ComplexZeroTraceH2.im_setIntegral_conj_value_mul_complexWeakLaplacian`. -/
theorem ComplexZeroTraceH2.im_setIntegral_conj_value_mul_laplacian (Φ : ComplexZeroTraceH2 μ Ω) :
    (∫ x in Ω, starRingEnd ℂ (Φ.value x) * Φ.laplacian x ∂μ).im = 0 :=
  Φ.im_setIntegral_conj_value_mul_complexWeakLaplacian

end GreenIdentity

/-! ### Whole-space comparison with `BiharmonicSchrodinger.DotH2.laplacian` -/

section WholeSpaceBridge

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

namespace ComplexZeroTraceH2

/-- On the whole space `Ω = ⊤` with Lebesgue measure `volume`, `Φ.complexWeakLaplacian` agrees
almost everywhere with the complexification of `BiharmonicSchrodinger.DotH2.laplacian` applied to
the canonical `BiharmonicSchrodinger.DotH2.ofWkp` embeddings of `Φ.re` and `Φ.im`. -/
theorem complexWeakLaplacian_top_ae_eq_dotH2_laplacian
    (Φ : ComplexZeroTraceH2 (volume : Measure E) ⊤) :
    Φ.complexWeakLaplacian =ᵐ[(volume : Measure E)] fun x ↦
      (BiharmonicSchrodinger.DotH2.laplacian
        (BiharmonicSchrodinger.DotH2.ofWkp
          (Φ.re : TauCeti.Wkp (volume : Measure E) ⊤ 2 2)) x : ℂ) +
      Complex.I *
        (BiharmonicSchrodinger.DotH2.laplacian
          (BiharmonicSchrodinger.DotH2.ofWkp
            (Φ.im : TauCeti.Wkp (volume : Measure E) ⊤ 2 2)) x : ℂ) := by
  have hae_top : ae (volume : Measure E) ≤
      ae ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hre1 := BiharmonicSchrodinger.DotH2.laplacian_ofWkp_ae
    (Φ.re : TauCeti.Wkp (volume : Measure E) ⊤ 2 2)
  have him1 := BiharmonicSchrodinger.DotH2.laplacian_ofWkp_ae
    (Φ.im : TauCeti.Wkp (volume : Measure E) ⊤ 2 2)
  have hre2 := (TauCeti.Wkp.weakLaplacianCLM_ae_eq_trace_iteratedGradient
    (Φ.re : TauCeti.Wkp (volume : Measure E) ⊤ 2 2)).filter_mono hae_top
  have him2 := (TauCeti.Wkp.weakLaplacianCLM_ae_eq_trace_iteratedGradient
    (Φ.im : TauCeti.Wkp (volume : Measure E) ⊤ 2 2)).filter_mono hae_top
  filter_upwards [hre1.trans hre2, him1.trans him2] with x hre him
  rw [Φ.complexWeakLaplacian_def, hre, him]

/-- On the whole space `Ω = ⊤` with Lebesgue measure `volume`, the `L²` energy of
`Φ.complexWeakLaplacian` equals the sum of squared `BiharmonicSchrodinger.DotH2` norms of `Φ.re`
and `Φ.im`. -/
theorem integral_norm_complexWeakLaplacian_sq_top_eq_dotH2
    (Φ : ComplexZeroTraceH2 (volume : Measure E) ⊤) :
    ∫ x, ‖Φ.complexWeakLaplacian x‖ ^ 2 =
      ‖BiharmonicSchrodinger.DotH2.ofWkp
        (Φ.re : TauCeti.Wkp (volume : Measure E) ⊤ 2 2)‖ ^ 2 +
      ‖BiharmonicSchrodinger.DotH2.ofWkp
        (Φ.im : TauCeti.Wkp (volume : Measure E) ⊤ 2 2)‖ ^ 2 := by
  let uRe := BiharmonicSchrodinger.DotH2.ofWkp (Φ.re : TauCeti.Wkp (volume : Measure E) ⊤ 2 2)
  let uIm := BiharmonicSchrodinger.DotH2.ofWkp (Φ.im : TauCeti.Wkp (volume : Measure E) ⊤ 2 2)
  have hae : (fun x ↦ ‖Φ.complexWeakLaplacian x‖ ^ 2) =ᵐ[(volume : Measure E)] fun x ↦
      BiharmonicSchrodinger.DotH2.laplacian uRe x *
        BiharmonicSchrodinger.DotH2.laplacian uRe x +
      BiharmonicSchrodinger.DotH2.laplacian uIm x *
        BiharmonicSchrodinger.DotH2.laplacian uIm x := by
    filter_upwards [Φ.complexWeakLaplacian_top_ae_eq_dotH2_laplacian] with x hx
    rw [hx, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [uRe, uIm]
  have hintRe : Integrable (fun x ↦ BiharmonicSchrodinger.DotH2.laplacian uRe x *
      BiharmonicSchrodinger.DotH2.laplacian uRe x) (volume : Measure E) :=
    (Lp.memLp (BiharmonicSchrodinger.DotH2.laplacian uRe)).integrable_mul
      (Lp.memLp (BiharmonicSchrodinger.DotH2.laplacian uRe))
  have hintIm : Integrable (fun x ↦ BiharmonicSchrodinger.DotH2.laplacian uIm x *
      BiharmonicSchrodinger.DotH2.laplacian uIm x) (volume : Measure E) :=
    (Lp.memLp (BiharmonicSchrodinger.DotH2.laplacian uIm)).integrable_mul
      (Lp.memLp (BiharmonicSchrodinger.DotH2.laplacian uIm))
  rw [integral_congr_ae hae, integral_add hintRe hintIm,
    ← BiharmonicSchrodinger.DotH2.inner_eq uRe uRe,
    ← BiharmonicSchrodinger.DotH2.inner_eq uIm uIm,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

end ComplexZeroTraceH2

end WholeSpaceBridge

/-! ### Non-degenerate one-dimensional Dirichlet witness on `(0, π)` -/

section Witness

/-- The bounded open interval `(0, π) ⊆ ℝ` as an `Opens ℝ` domain. -/
def intervalZeroPi : Opens ℝ := ⟨Set.Ioo 0 Real.pi, isOpen_Ioo⟩

@[simp]
theorem coe_intervalZeroPi : (intervalZeroPi : Set ℝ) = Set.Ioo 0 Real.pi := by
  simp only [intervalZeroPi]; rfl

private lemma exists_sin_zeroTraceW2p :
    ∃ u : TauCeti.PDE.DirichletW2p.ZeroTraceW2p (volume : Measure ℝ) intervalZeroPi 2,
      (TauCeti.Wkp.value 2 (u : TauCeti.Wkp (volume : Measure ℝ) intervalZeroPi 2 2) : ℝ → ℝ)
        =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi] Real.sin := by
  obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := (volume : Measure ℝ)) (Omega := intervalZeroPi) (p := 2) 2
    isOpen_univ Real.contDiff_sin.contDiffOn isCompact_Icc Set.Ioo_subset_Icc_self
    (Set.subset_univ _)
  have hu0 : u ∈ TauCeti.PDE.DirichletW2p.zeroTraceW2pSubmodule
      (volume : Measure ℝ) intervalZeroPi 2 := by
    rw [TauCeti.PDE.DirichletW2p.mem_zeroTraceW2pSubmodule]
    refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num)
      (Metric.isBounded_Ioo 0 Real.pi) Real.continuous_sin.continuousOn (fun t ht ↦ ?_)
      (by rw [TauCeti.Wkp.value_firstOrder]; exact hu)
    rw [coe_intervalZeroPi, frontier_Ioo Real.pi_pos, mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact Real.sin_zero
    · exact Real.sin_pi
  exact ⟨⟨u, hu0⟩, hu⟩

/-- Real zero-trace Sobolev function representing `x ↦ sin x` in `H²(0, π) ∩ H¹₀(0, π)`. -/
def sinZeroTraceW2p :
    TauCeti.PDE.DirichletW2p.ZeroTraceW2p (volume : Measure ℝ) intervalZeroPi 2 :=
  exists_sin_zeroTraceW2p.choose

/-- The value of `sinZeroTraceW2p` agrees almost everywhere on `(0, π)` with `Real.sin`. -/
theorem value_sinZeroTraceW2p_ae :
    (TauCeti.Wkp.value 2
      (sinZeroTraceW2p : TauCeti.Wkp (volume : Measure ℝ) intervalZeroPi 2 2) : ℝ → ℝ)
      =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi] Real.sin :=
  exists_sin_zeroTraceW2p.choose_spec

/-- The weak Laplacian of `sinZeroTraceW2p` agrees almost everywhere on `(0, π)` with `-sin`. -/
theorem trace_iteratedGradient_sinZeroTraceW2p_ae :
    (fun x ↦ LinearMap.trace ℝ ℝ (TauCeti.Wkp.iteratedGradient 1
      (sinZeroTraceW2p : TauCeti.Wkp (volume : Measure ℝ) intervalZeroPi 2 2) x))
      =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi] fun x ↦ -Real.sin x := by
  have hhess := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1
    (sinZeroTraceW2p : TauCeti.Wkp (volume : Measure ℝ) intervalZeroPi 2 2)
    (Real.contDiff_sin.contDiffOn) value_sinZeroTraceW2p_ae
  filter_upwards [hhess] with x hx
  rw [hx, ← TauCeti.laplacian_eq_trace_iteratedGradientChain_one, laplacian_eq_iteratedDeriv_real,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin,
    Real.deriv_cos]

/-- Explicit complex zero-trace function `Φ(x) = sin x` in `H²((0, π); ℂ) ∩ H¹₀((0, π); ℂ)`. -/
def sinComplexZeroTraceH2 : ComplexZeroTraceH2 (volume : Measure ℝ) intervalZeroPi :=
  ⟨sinZeroTraceW2p, 0⟩

/-- Pointwise a.e. value `sinComplexZeroTraceH2.value x = (sin x : ℂ)` on `(0, π)`. -/
theorem value_sinComplexZeroTraceH2_ae :
    sinComplexZeroTraceH2.value =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi]
      fun x ↦ (Real.sin x : ℂ) := by
  have h0 : (TauCeti.Wkp.value 2 (0 : TauCeti.Wkp (volume : Measure ℝ) intervalZeroPi 2 2) :
      ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi] 0 := by
    have hz : TauCeti.Wkp.value 2
        (0 : TauCeti.Wkp (volume : Measure ℝ) intervalZeroPi 2 2) = 0 := by
      rw [← TauCeti.Wkp.valueL_apply]; exact map_zero _
    rw [hz]; exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [value_sinZeroTraceW2p_ae, h0] with x hx hzx
  rw [ComplexZeroTraceH2.value_def, show sinComplexZeroTraceH2.re = sinZeroTraceW2p from rfl,
    show sinComplexZeroTraceH2.im = 0 from rfl, Submodule.coe_zero, hx, hzx, Pi.zero_apply,
    Complex.ofReal_zero, mul_zero, add_zero]

/-- Pointwise a.e. complex weak Laplacian
`sinComplexZeroTraceH2.complexWeakLaplacian x = (-sin x : ℂ)` on `(0, π)`. -/
theorem complexWeakLaplacian_sinComplexZeroTraceH2_ae :
    sinComplexZeroTraceH2.complexWeakLaplacian =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi]
      fun x ↦ (-Real.sin x : ℂ) := by
  have h0 : (TauCeti.Wkp.iteratedGradient 1
      (0 : TauCeti.Wkp (volume : Measure ℝ) intervalZeroPi 2 2) : ℝ → ℝ →L[ℝ] ℝ)
      =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi] 0 := by
    have hz : TauCeti.Wkp.iteratedGradient 1
        (0 : TauCeti.Wkp (volume : Measure ℝ) intervalZeroPi 2 2) = 0 := by
      rw [← TauCeti.Wkp.iteratedGradientL_apply]; exact map_zero _
    rw [hz]; exact Lp.coeFn_zero _ 2 _
  filter_upwards [trace_iteratedGradient_sinZeroTraceW2p_ae, h0] with x hx hzx
  rw [ComplexZeroTraceH2.complexWeakLaplacian_def,
    show sinComplexZeroTraceH2.re = sinZeroTraceW2p from rfl,
    show sinComplexZeroTraceH2.im = 0 from rfl, Submodule.coe_zero, hx, hzx, Pi.zero_apply,
    ContinuousLinearMap.toLinearMap_zero, map_zero, Complex.ofReal_zero, mul_zero, add_zero,
    Complex.ofReal_neg]

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Sobolev.complexWeakLaplacian_sinComplexZeroTraceH2_ae`. -/
theorem laplacian_sinComplexZeroTraceH2_ae :
    sinComplexZeroTraceH2.laplacian =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi]
      fun x ↦ (-Real.sin x : ℂ) :=
  complexWeakLaplacian_sinComplexZeroTraceH2_ae

/-- `sinComplexZeroTraceH2` is nonzero in `L²((0, π); ℂ)`. -/
theorem sinComplexZeroTraceH2_value_not_ae_zero :
    ¬ (sinComplexZeroTraceH2.value =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi] 0) := by
  intro hzero
  have hsin_ae : (Real.sin : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi] 0 := by
    filter_upwards [value_sinComplexZeroTraceH2_ae.symm.trans hzero] with x hx
    exact Complex.ofReal_eq_zero.mp hx
  let U : Set ℝ := Set.Ioo 0 Real.pi ∩ {x : ℝ | Real.sin x ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_Ioo.inter (isOpen_ne_fun Real.continuous_sin continuous_const)
  have hU_nonempty : U.Nonempty :=
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩
  have hU_pos : (volume : Measure ℝ) U ≠ 0 := hU_open.measure_ne_zero volume hU_nonempty
  have hU_zero : (volume : Measure ℝ) U = 0 := by
    have hae := (ae_restrict_iff' isOpen_Ioo.measurableSet).mp hsin_ae
    have hsub : U ⊆ {x : ℝ | ¬ (x ∈ Set.Ioo 0 Real.pi → Real.sin x = 0)} :=
      fun x ⟨hx1, hx2⟩ h ↦ hx2 (h hx1)
    exact measure_mono_null hsub (ae_iff.mp hae)
  exact hU_pos hU_zero

end Witness

end Sobolev
