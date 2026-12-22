/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# Coordinate Wirtinger Calculus, Rayleigh-Quotient Gradients, and Unit-Circle Ascent

Coordinate Wirtinger differential calculus on `ι → ℂ`, gradients of Hermitian quadratic forms
and generalized Rayleigh-quotient logarithms, and unit-circle projected gradient ascent on `(S¹)^ι`:

1. **Coordinate Wirtinger operators**: `Complex.coordWirtingerDeriv`,
   `Complex.coordConjWirtingerDeriv`, and `Complex.conjWirtingerGrad`, with linearity, Leibniz
   product rule, quotient rule, and real-scalar chain rule `coordConjWirtingerDeriv_ofReal_comp`.
2. **Real Fréchet differential expansion and directional ascent**: decomposition of `fderiv ℝ f z h`
   and the real directional identity `Df(z)[h] = 2 ∑ i, Re(conj (∇_{conj z} f(z))_i * h_i)`.
3. **Hermitian quadratic forms and generalized Rayleigh-quotient logarithms**: exact conjugate
   Wirtinger gradient `∇_{conj z} (zᴴ M z) = M z` and the coordinate gradient of
   `w ↦ log₂(1 + Re(wᴴ B w) / Re(wᴴ A w))` for Hermitian `B` and positive-definite `A`.
4. **Unit-circle phase projection (`Complex.unitCircleProj`) and projected gradient ascent**:
   normalization `z / ‖z‖` away from `0`, directional derivative at `μ = 0` along
   `v_i ↦ unitCircleProj (v_i + μ g_i)` on `(S¹)^ι`, and strict local ascent along
   `∇_{conj z} f(v)`.
5. **Non-vacuity and sharpness witnesses on `Fin 2`**: explicit non-diagonal complex Hermitian
   matrices and non-real unit-modulus vectors exhibiting positive Rayleigh-quotient projected
   ascent, radial stationarity, and necessity of Hermitian symmetry for real-part quadratic forms.

## Main declarations

* `Complex.coordWirtingerDeriv`, `Complex.coordConjWirtingerDeriv`, `Complex.conjWirtingerGrad`
* `Complex.coordConjWirtingerDeriv_mul`, `Complex.coordConjWirtingerDeriv_div`,
  `Complex.coordConjWirtingerDeriv_ofReal_comp`
* `Complex.fderiv_apply_eq_sum_coordWirtingerDeriv`,
  `Complex.fderiv_ofReal_apply_eq_two_mul_sum_re`
* `Complex.differentiable_dotProduct_mulVec`, `Complex.conjWirtingerGrad_dotProduct_mulVec`,
  `Complex.conjWirtingerGrad_ofReal_re_dotProduct_mulVec`,
  `Complex.conjWirtingerGrad_log_one_add_rayleigh`
* `Complex.unitCircleProj`, `Complex.norm_unitCircleProj`, `Complex.unitCircleProj_eq_div_norm`,
  `Complex.hasDerivAt_comp_unitCircleProj`, `Complex.hasDerivAt_comp_unitCircleProj_grad`,
  `Complex.exists_pos_lt_comp_unitCircleProj_grad`

## References

* Kangda Zhi, Cunhua Pan, Hong Ren, Kezhi Wang, *Ergodic Rate Analysis of Reconfigurable
  Intelligent Surface-Aided Massive MIMO Systems with ZF Detectors*, arXiv:2107.07925 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Complex ComplexConjugate Matrix TauCeti Topology
open scoped ComplexOrder

namespace Complex

private theorem differentiableAt_fun_div {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedDivisionRing 𝔸] [NormedAlgebra ℝ 𝔸] {f g : E → 𝔸} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ f w / g w) z := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hgz)

/-! ### 1. Coordinate Wirtinger Operators and Calculus Rules -/

section CoordinateWirtinger

private theorem smul_single_one {ι : Type*} [DecidableEq ι] (c : ℂ) (i : ι) :
    c • (Pi.single i (1 : ℂ) : ι → ℂ) = Pi.single i c := by ext j; simp [Pi.single_apply]

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The `i`-th coordinate **Wirtinger derivative** `∂f / ∂z_i` of `f : (ι → ℂ) → W` at `z`. -/
@[expose] noncomputable def coordWirtingerDeriv (f : (ι → ℂ) → W) (z : ι → ℂ) (i : ι) : W :=
  wirtingerDeriv f z (Pi.single i 1)

/-- The `i`-th coordinate **conjugate Wirtinger derivative** `∂f / ∂(conj z_i)` of
`f : (ι → ℂ) → W` at `z`. -/
@[expose] noncomputable def coordConjWirtingerDeriv (f : (ι → ℂ) → W) (z : ι → ℂ) (i : ι) : W :=
  conjWirtingerDeriv f z (Pi.single i 1)

/-- The **conjugate Wirtinger gradient** `∇_{conj z} f(z)` of `f : (ι → ℂ) → ℂ`. -/
@[expose] noncomputable def conjWirtingerGrad (f : (ι → ℂ) → ℂ) (z : ι → ℂ) : ι → ℂ :=
  fun i ↦ coordConjWirtingerDeriv f z i

/-- Definitional unfolding of `Complex.coordWirtingerDeriv`. -/
theorem coordWirtingerDeriv_def (f : (ι → ℂ) → W) (z : ι → ℂ) (i : ι) :
    coordWirtingerDeriv f z i = wirtingerDeriv f z (Pi.single i 1) := rfl

/-- Definitional unfolding of `Complex.coordConjWirtingerDeriv`. -/
theorem coordConjWirtingerDeriv_def (f : (ι → ℂ) → W) (z : ι → ℂ) (i : ι) :
    coordConjWirtingerDeriv f z i = conjWirtingerDeriv f z (Pi.single i 1) := rfl

/-- Definitional unfolding of `Complex.conjWirtingerGrad`. -/
theorem conjWirtingerGrad_def (f : (ι → ℂ) → ℂ) (z : ι → ℂ) :
    conjWirtingerGrad f z = fun i ↦ coordConjWirtingerDeriv f z i := rfl

/-- Pointwise evaluation of `Complex.conjWirtingerGrad`. -/
@[simp, grind =] theorem conjWirtingerGrad_apply (f : (ι → ℂ) → ℂ) (z : ι → ℂ) (i : ι) :
    conjWirtingerGrad f z i = coordConjWirtingerDeriv f z i := rfl

/-- Explicit real-derivative formula `(Df(z) e_i - I • Df(z) (I e_i)) / 2`. -/
theorem coordWirtingerDeriv_apply (f : (ι → ℂ) → W) (z : ι → ℂ) (i : ι) :
    coordWirtingerDeriv f z i =
      (2 : ℂ)⁻¹ • (fderiv ℝ f z (Pi.single i 1) - I • fderiv ℝ f z (Pi.single i I)) := by
  rw [coordWirtingerDeriv_def, wirtingerDeriv_apply, smul_single_one]

/-- Explicit real-derivative formula `(Df(z) e_i + I • Df(z) (I e_i)) / 2`. -/
theorem coordConjWirtingerDeriv_apply (f : (ι → ℂ) → W) (z : ι → ℂ) (i : ι) :
    coordConjWirtingerDeriv f z i =
      (2 : ℂ)⁻¹ • (fderiv ℝ f z (Pi.single i 1) + I • fderiv ℝ f z (Pi.single i I)) := by
  rw [coordConjWirtingerDeriv_def, conjWirtingerDeriv_apply, smul_single_one]

/-- The two coordinate Wirtinger derivatives sum to `fderiv ℝ f z (Pi.single i 1)`. -/
@[simp] theorem coordWirtingerDeriv_add_coordConjWirtingerDeriv (f : (ι → ℂ) → W)
    (z : ι → ℂ) (i : ι) :
    coordWirtingerDeriv f z i + coordConjWirtingerDeriv f z i = fderiv ℝ f z (Pi.single i 1) :=
  wirtingerDeriv_add_conjWirtingerDeriv f z (Pi.single i 1)

/-- For a real-valued function, `star (∂r / ∂(conj z_i)) = ∂r / ∂z_i`. -/
theorem star_coordConjWirtingerDeriv_ofReal_comp (r : (ι → ℂ) → ℝ) (z : ι → ℂ) (i : ι) :
    star (coordConjWirtingerDeriv (fun w ↦ (r w : ℂ)) z i) =
      coordWirtingerDeriv (fun w ↦ (r w : ℂ)) z i := by
  rw [coordConjWirtingerDeriv_def, conjWirtingerDeriv_ofReal_comp_apply, RCLike.star_def,
    Complex.conj_conj, coordWirtingerDeriv_def]

@[simp] theorem coordWirtingerDeriv_const (c : W) (z : ι → ℂ) (i : ι) :
    coordWirtingerDeriv (fun _ ↦ c) z i = 0 := by simp [coordWirtingerDeriv_apply]

@[simp] theorem coordConjWirtingerDeriv_const (c : W) (z : ι → ℂ) (i : ι) :
    coordConjWirtingerDeriv (fun _ ↦ c) z i = 0 := by simp [coordConjWirtingerDeriv_apply]

@[simp] theorem conjWirtingerGrad_const (c : ℂ) (z : ι → ℂ) :
    conjWirtingerGrad (fun _ ↦ c) z = 0 := by ext i; simp

/-- Coordinate Wirtinger derivatives are additive on real-differentiable functions. -/
theorem coordWirtingerDeriv_add {f g : (ι → ℂ) → W} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (i : ι) : coordWirtingerDeriv (f + g) z i =
      coordWirtingerDeriv f z i + coordWirtingerDeriv g z i := by
  simp [coordWirtingerDeriv_def, wirtingerDeriv_add hf hg]

/-- Coordinate Wirtinger derivatives commute with subtraction of real-differentiable functions. -/
theorem coordWirtingerDeriv_sub {f g : (ι → ℂ) → W} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (i : ι) : coordWirtingerDeriv (f - g) z i =
      coordWirtingerDeriv f z i - coordWirtingerDeriv g z i := by
  simp [coordWirtingerDeriv_def, wirtingerDeriv_sub hf hg]

/-- Coordinate conjugate Wirtinger derivatives are additive on real-differentiable functions. -/
theorem coordConjWirtingerDeriv_add {f g : (ι → ℂ) → W} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (i : ι) : coordConjWirtingerDeriv (f + g) z i =
      coordConjWirtingerDeriv f z i + coordConjWirtingerDeriv g z i := by
  simp [coordConjWirtingerDeriv_def, conjWirtingerDeriv_add hf hg]

/-- Coordinate conjugate Wirtinger derivatives commute with subtraction. -/
theorem coordConjWirtingerDeriv_sub {f g : (ι → ℂ) → W} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (i : ι) : coordConjWirtingerDeriv (f - g) z i =
      coordConjWirtingerDeriv f z i - coordConjWirtingerDeriv g z i := by
  simp [coordConjWirtingerDeriv_def, conjWirtingerDeriv_sub hf hg]

/-- The conjugate Wirtinger gradient is additive on real-differentiable functions. -/
theorem conjWirtingerGrad_add {f g : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : conjWirtingerGrad (f + g) z =
      conjWirtingerGrad f z + conjWirtingerGrad g z :=
  funext fun i ↦ coordConjWirtingerDeriv_add hf hg i

/-- Coordinate Wirtinger derivatives commute with complex scalar multiplication. -/
theorem coordWirtingerDeriv_const_smul (c : ℂ) (f : (ι → ℂ) → W) (z : ι → ℂ) (i : ι) :
    coordWirtingerDeriv (c • f) z i = c • coordWirtingerDeriv f z i := by
  simp only [coordWirtingerDeriv_apply, fderiv_const_smul_field c, FunLike.coe_smul, Pi.smul_apply]
  module

/-- Coordinate conjugate Wirtinger derivatives commute with complex scalar multiplication. -/
theorem coordConjWirtingerDeriv_const_smul (c : ℂ) (f : (ι → ℂ) → W) (z : ι → ℂ) (i : ι) :
    coordConjWirtingerDeriv (c • f) z i = c • coordConjWirtingerDeriv f z i := by
  simp [coordConjWirtingerDeriv_def, conjWirtingerDeriv_const_smul]

/-- The conjugate Wirtinger gradient commutes with complex scalar multiplication. -/
theorem conjWirtingerGrad_const_smul (c : ℂ) (f : (ι → ℂ) → ℂ) (z : ι → ℂ) :
    conjWirtingerGrad (c • f) z = c • conjWirtingerGrad f z :=
  funext fun i ↦ coordConjWirtingerDeriv_const_smul c f z i

/-- **Leibniz product rule** for the coordinate Wirtinger derivative. -/
theorem coordWirtingerDeriv_mul {f g : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (i : ι) : coordWirtingerDeriv (fun w ↦ f w * g w) z i =
      f z * coordWirtingerDeriv g z i + g z * coordWirtingerDeriv f z i := by
  have h := wirtingerDeriv_smul_apply hf hg (Pi.single i 1)
  simp only [smul_eq_mul] at h
  rw [coordWirtingerDeriv_def, coordWirtingerDeriv_def, coordWirtingerDeriv_def, h,
    mul_comm (wirtingerDeriv f z (Pi.single i 1)) (g z)]

/-- **Leibniz product rule** for the coordinate conjugate Wirtinger derivative:
`∂(f g) / ∂(conj z_i) = f ∂g / ∂(conj z_i) + g ∂f / ∂(conj z_i)`. -/
theorem coordConjWirtingerDeriv_mul {f g : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (i : ι) : coordConjWirtingerDeriv (fun w ↦ f w * g w) z i =
      f z * coordConjWirtingerDeriv g z i + g z * coordConjWirtingerDeriv f z i := by
  simpa only [coordConjWirtingerDeriv_def, add_apply, smul_apply, smul_eq_mul] using
    congrArg (· (Pi.single i 1)) (conjWirtingerDeriv_fun_mul hf hg)

/-- **Quotient rule** for the coordinate conjugate Wirtinger derivative when `g z ≠ 0`:
`∂(f / g) / ∂(conj z_i) = (g z * ∂f / ∂(conj z_i) - f z * ∂g / ∂(conj z_i)) / (g z) ^ 2`. -/
theorem coordConjWirtingerDeriv_div {f g : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) (i : ι) :
    coordConjWirtingerDeriv (fun w ↦ f w / g w) z i =
      (g z * coordConjWirtingerDeriv f z i - f z * coordConjWirtingerDeriv g z i) / g z ^ 2 := by
  have hq : DifferentiableAt ℝ (fun w ↦ f w / g w) z := differentiableAt_fun_div hf hg hgz
  have hmul_eq : (fun w ↦ (f w / g w) * g w) =ᶠ[𝓝 z] f := by
    filter_upwards [hg.continuousAt.eventually_ne hgz] with w hw; exact div_mul_cancel₀ (f w) hw
  have hprod := coordConjWirtingerDeriv_mul hq hg i
  rw [coordConjWirtingerDeriv_def, hmul_eq.conjWirtingerDeriv_eq] at hprod
  change coordConjWirtingerDeriv f z i = (f z / g z) * coordConjWirtingerDeriv g z i +
    g z * coordConjWirtingerDeriv (fun w ↦ f w / g w) z i at hprod
  field_simp [hgz] at hprod ⊢; linear_combination -hprod

/-- **Real-scalar chain rule** for the coordinate conjugate Wirtinger derivative: for real-valued
`r : (ι → ℂ) → ℝ` real-differentiable at `z` and `φ : ℝ → ℝ` differentiable at `r z`,
`∂(φ ∘ r) / ∂(conj z_i) = (φ'(r z) : ℂ) * ∂r / ∂(conj z_i)`. -/
theorem coordConjWirtingerDeriv_ofReal_comp {r : (ι → ℂ) → ℝ} {φ : ℝ → ℝ} {z : ι → ℂ}
    (hr : DifferentiableAt ℝ r z) (hφ : DifferentiableAt ℝ φ (r z)) (i : ι) :
    coordConjWirtingerDeriv (fun w ↦ (φ (r w) : ℂ)) z i =
      ((deriv φ (r z) : ℝ) : ℂ) * coordConjWirtingerDeriv (fun w ↦ (r w : ℂ)) z i := by
  have hcomp : HasFDerivAt (fun w ↦ φ (r w)) (deriv φ (r z) • fderiv ℝ r z) z :=
    hφ.hasDerivAt.comp_hasFDerivAt z hr.hasFDerivAt
  rw [coordConjWirtingerDeriv_apply, coordConjWirtingerDeriv_apply]
  simp only [fderiv_ofReal_comp_apply, hcomp.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ofReal_mul]
  ring

/-- Vector form of the real-scalar chain rule for `Complex.conjWirtingerGrad`. -/
theorem conjWirtingerGrad_ofReal_comp {r : (ι → ℂ) → ℝ} {φ : ℝ → ℝ} {z : ι → ℂ}
    (hr : DifferentiableAt ℝ r z) (hφ : DifferentiableAt ℝ φ (r z)) :
    conjWirtingerGrad (fun w ↦ (φ (r w) : ℂ)) z =
      ((deriv φ (r z) : ℝ) : ℂ) • conjWirtingerGrad (fun w ↦ (r w : ℂ)) z :=
  funext fun i ↦ coordConjWirtingerDeriv_ofReal_comp hr hφ i

end CoordinateWirtinger

/-! ### 2. Real Fréchet Differential Expansion and Directional Ascent Identity -/

section FrechetExpansion

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **Coordinate Wirtinger expansion of the real Fréchet derivative**: for `f : (ι → ℂ) → W`
and `z, h : ι → ℂ`,
`Df(z)[h] = ∑ i, (h_i • ∂f/∂z_i(z) + conj(h_i) • ∂f/∂(conj z_i)(z))`. -/
theorem fderiv_apply_eq_sum_coordWirtingerDeriv (f : (ι → ℂ) → W) (z h : ι → ℂ) :
    fderiv ℝ f z h =
      ∑ i, (h i • coordWirtingerDeriv f z i + star (h i) • coordConjWirtingerDeriv f z i) := by
  rw [← wirtingerDeriv_add_conjWirtingerDeriv f z h]
  conv_lhs => rw [pi_eq_sum_univ' h]
  simp only [map_sum, map_smul, map_smulₛₗ, RCLike.star_def]
  rw [← Finset.sum_add_distrib]; rfl

/-- **Real-valued directional ascent identity**: for real-valued `g : (ι → ℂ) → ℝ` and
`z, h : ι → ℂ`, `Dg(z)[h] = 2 * ∑ i, Re(conj(∇_{conj z} g(z)_i) * h_i)`. -/
theorem fderiv_ofReal_apply_eq_two_mul_sum_re (g : (ι → ℂ) → ℝ) (z h : ι → ℂ) :
    fderiv ℝ g z h =
      2 * ∑ i, (star (conjWirtingerGrad (fun w ↦ (g w : ℂ)) z i) * h i).re := by
  have hre : (fderiv ℝ g z h : ℂ).re = fderiv ℝ g z h := Complex.ofReal_re _
  rw [← hre, ← fderiv_ofReal_comp_apply g z h, fderiv_apply_eq_sum_coordWirtingerDeriv,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_eq_mul, conjWirtingerGrad_apply, ← star_coordConjWirtingerDeriv_ofReal_comp g z i]
  set u := coordConjWirtingerDeriv (fun w ↦ (g w : ℂ)) z i
  have hconj : (star u * h i).re = (star (h i) * u).re := by
    rw [← Complex.conj_re (star u * h i), RCLike.star_def]; simp [mul_comm]
  rw [Complex.add_re, mul_comm (h i) (star u), hconj, two_mul]

end FrechetExpansion

/-! ### 3. Hermitian Quadratic Forms and Generalized Rayleigh-Quotient Logarithm Gradients -/

section HermitianRayleigh

variable {ι : Type*} [Fintype ι]

private noncomputable def coordProjR (k : ι) : (ι → ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) k)

private theorem hasFDerivAt_dotProduct_mulVec (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    HasFDerivAt (fun w : ι → ℂ ↦ star w ⬝ᵥ M *ᵥ w)
      (∑ j : ι, ∑ k : ι,
        (star (v j) • ((M j k) • coordProjR k) +
          (M j k * v k) • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (coordProjR j)))) v := by
  have hfun : (fun w : ι → ℂ ↦ star w ⬝ᵥ M *ᵥ w) =
      fun w ↦ ∑ j : ι, ∑ k : ι, star (w j) * (M j k * w k) := by
    ext w; simp [dotProduct, mulVec, Finset.mul_sum]
  rw [hfun]
  refine HasFDerivAt.fun_sum (𝕜 := ℝ) fun j _ ↦ HasFDerivAt.fun_sum (𝕜 := ℝ) fun k _ ↦ ?_
  exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (coordProjR j)).hasFDerivAt.mul
    (((M j k) • coordProjR k).hasFDerivAt)

/-- A complex matrix quadratic form `w ↦ star w ⬝ᵥ M *ᵥ w` is real-differentiable everywhere. -/
theorem differentiable_dotProduct_mulVec (M : Matrix ι ι ℂ) :
    Differentiable ℝ (fun w : ι → ℂ ↦ star w ⬝ᵥ M *ᵥ w) :=
  fun v ↦ (hasFDerivAt_dotProduct_mulVec M v).differentiableAt

/-- The real part `w ↦ (star w ⬝ᵥ M *ᵥ w).re` is real-differentiable everywhere. -/
theorem differentiable_re_dotProduct_mulVec (M : Matrix ι ι ℂ) :
    Differentiable ℝ (fun w : ι → ℂ ↦ (star w ⬝ᵥ M *ᵥ w).re) :=
  fun v ↦ Complex.reCLM.differentiableAt.comp v (differentiable_dotProduct_mulVec M v)

/-- For a Hermitian matrix `M : Matrix ι ι ℂ`, `(star v ⬝ᵥ M *ᵥ v).im = 0`. -/
theorem im_dotProduct_mulVec_eq_zero {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ M *ᵥ v).im = 0 := by
  have h := congrArg Complex.im (hM.star_dotProduct_mulVec_comm v v)
  simp only [RCLike.star_def, Complex.conj_im] at h; linarith

/-- For a Hermitian matrix `M : Matrix ι ι ℂ`, `((star v ⬝ᵥ M *ᵥ v).re : ℂ) = star v ⬝ᵥ M *ᵥ v`. -/
@[simp] theorem ofReal_re_dotProduct_mulVec {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (v : ι → ℂ) :
    ((star v ⬝ᵥ M *ᵥ v).re : ℂ) = star v ⬝ᵥ M *ᵥ v :=
  Complex.ext rfl (im_dotProduct_mulVec_eq_zero hM v).symm

/-- For Hermitian `B`, positive-definite `A`, and `v ≠ 0` with `0 ≤ (star v ⬝ᵥ B *ᵥ v).re`,
`w ↦ Real.log (1 + (star w ⬝ᵥ B *ᵥ w).re / (star w ⬝ᵥ A *ᵥ w).re) / Real.log 2` is
real-differentiable at `v`. -/
theorem differentiableAt_log_one_add_rayleigh {B A : Matrix ι ι ℂ}
    (hA : A.PosDef) {v : ι → ℂ} (hv : v ≠ 0) (hBv : 0 ≤ (star v ⬝ᵥ B *ᵥ v).re) :
    DifferentiableAt ℝ
      (fun w : ι → ℂ ↦
        Real.log (1 + (star w ⬝ᵥ B *ᵥ w).re / (star w ⬝ᵥ A *ᵥ w).re) / Real.log 2) v := by
  let r : (ι → ℂ) → ℝ := fun w ↦ 1 + (star w ⬝ᵥ B *ᵥ w).re / (star w ⬝ᵥ A *ᵥ w).re
  have hd_pos : 0 < (star v ⬝ᵥ A *ᵥ v).re := (Complex.pos_iff.mp (hA.dotProduct_mulVec_pos hv)).1
  have hr_pos : 0 < r v := by
    change 0 < 1 + (star v ⬝ᵥ B *ᵥ v).re / (star v ⬝ᵥ A *ᵥ v).re; positivity
  have hr_diff : DifferentiableAt ℝ r v :=
    (differentiableAt_const 1).add (differentiableAt_fun_div
      (differentiable_re_dotProduct_mulVec B v) (differentiable_re_dotProduct_mulVec A v)
      hd_pos.ne')
  have hlog : DifferentiableAt ℝ (fun w : ι → ℂ ↦ Real.log (r w)) v :=
    (Real.differentiableAt_log hr_pos.ne').comp v hr_diff
  simpa only [r, div_eq_mul_inv] using hlog.fun_mul (differentiableAt_const (Real.log 2)⁻¹)

variable [DecidableEq ι]

private theorem fderiv_dotProduct_mulVec_single (M : Matrix ι ι ℂ) (v : ι → ℂ) (i : ι) (c : ℂ) :
    fderiv ℝ (fun w : ι → ℂ ↦ star w ⬝ᵥ M *ᵥ w) v (Pi.single i c) =
      ∑ j : ι, star (v j) * (M j i * c) + ∑ k : ι, (M i k * v k) * star c := by
  rw [(hasFDerivAt_dotProduct_mulVec M v).fderiv]
  simp [coordProjR, Pi.single_apply, apply_ite (starRingEnd ℂ), Finset.sum_add_distrib,
    Finset.sum_ite_eq']

/-- For any `M : Matrix ι ι ℂ`, `conjWirtingerGrad (fun w ↦ star w ⬝ᵥ M *ᵥ w) v = M *ᵥ v`. -/
theorem conjWirtingerGrad_dotProduct_mulVec (M : Matrix ι ι ℂ) (v : ι → ℂ) :
    conjWirtingerGrad (fun w : ι → ℂ ↦ star w ⬝ᵥ M *ᵥ w) v = M *ᵥ v := by
  ext i
  rw [conjWirtingerGrad_apply, coordConjWirtingerDeriv_apply,
    fderiv_dotProduct_mulVec_single M v i 1, fderiv_dotProduct_mulVec_single M v i I]
  have h1 : ∑ j : ι, star (v j) * (M j i * 1) +
      I * ∑ j : ι, star (v j) * (M j i * I) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by simp; ring_nf; rw [Complex.I_sq]; ring
  have h2 : ∑ k : ι, (M i k * v k) * star (1 : ℂ) +
      I * ∑ k : ι, (M i k * v k) * star I = 2 * (M *ᵥ v) i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp; ring_nf; rw [Complex.I_sq]; ring
  have hsplit :
      ((∑ j : ι, star (v j) * (M j i * 1) + ∑ k : ι, (M i k * v k) * star (1 : ℂ)) +
        I * (∑ j : ι, star (v j) * (M j i * I) + ∑ k : ι, (M i k * v k) * star I)) =
      (∑ j : ι, star (v j) * (M j i * 1) + I * ∑ j : ι, star (v j) * (M j i * I)) +
        (∑ k : ι, (M i k * v k) * star (1 : ℂ) + I * ∑ k : ι, (M i k * v k) * star I) := by ring
  rw [smul_eq_mul, smul_eq_mul, hsplit, h1, h2, zero_add, ← mul_assoc,
    inv_mul_cancel₀ (by norm_num), one_mul]

/-- For Hermitian `M`, `conjWirtingerGrad (fun w ↦ ((star w ⬝ᵥ M *ᵥ w).re : ℂ)) v = M *ᵥ v`. -/
theorem conjWirtingerGrad_ofReal_re_dotProduct_mulVec {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (v : ι → ℂ) :
    conjWirtingerGrad (fun w : ι → ℂ ↦ ((star w ⬝ᵥ M *ᵥ w).re : ℂ)) v = M *ᵥ v := by
  simp_rw [ofReal_re_dotProduct_mulVec hM]; exact conjWirtingerGrad_dotProduct_mulVec M v

/-- **Generalized Rayleigh-quotient logarithm gradient**: for Hermitian `B`, positive-definite `A`,
and `v ≠ 0` with `0 ≤ (star v ⬝ᵥ B *ᵥ v).re`, the `i`-th coordinate of the conjugate Wirtinger
gradient of `w ↦ (Real.log (1 + (star w ⬝ᵥ B *ᵥ w).re / (star w ⬝ᵥ A *ᵥ w).re) / Real.log 2 : ℂ)`
at `v` equals
`((B *ᵥ v) i / (star v ⬝ᵥ A *ᵥ v) - ((star v ⬝ᵥ B *ᵥ v) * (A *ᵥ v) i) / (star v ⬝ᵥ A *ᵥ v) ^ 2) /`
`((Real.log 2 : ℂ) * (1 + (star v ⬝ᵥ B *ᵥ v) / (star v ⬝ᵥ A *ᵥ v)))`. -/
theorem conjWirtingerGrad_log_one_add_rayleigh {B A : Matrix ι ι ℂ} (hB : B.IsHermitian)
    (hA : A.PosDef) {v : ι → ℂ} (hv : v ≠ 0) (hBv : 0 ≤ (star v ⬝ᵥ B *ᵥ v).re) (i : ι) :
    conjWirtingerGrad
      (fun w : ι → ℂ ↦
        (Real.log (1 + (star w ⬝ᵥ B *ᵥ w).re / (star w ⬝ᵥ A *ᵥ w).re) / Real.log 2 : ℂ))
      v i =
      ((B *ᵥ v) i / (star v ⬝ᵥ A *ᵥ v) -
        ((star v ⬝ᵥ B *ᵥ v) * (A *ᵥ v) i) / (star v ⬝ᵥ A *ᵥ v) ^ 2) /
        ((Real.log 2 : ℂ) * (1 + (star v ⬝ᵥ B *ᵥ v) / (star v ⬝ᵥ A *ᵥ v))) := by
  let u : (ι → ℂ) → ℝ := fun w ↦ (star w ⬝ᵥ B *ᵥ w).re
  let d : (ι → ℂ) → ℝ := fun w ↦ (star w ⬝ᵥ A *ᵥ w).re
  let r : (ι → ℂ) → ℝ := fun w ↦ 1 + u w / d w
  let φ : ℝ → ℝ := fun t ↦ Real.log t / Real.log 2
  have hd_pos : 0 < d v := (Complex.pos_iff.mp (hA.dotProduct_mulVec_pos hv)).1
  have hr_pos : 0 < r v := by change 0 < 1 + u v / d v; positivity
  have hu_diff : DifferentiableAt ℝ u v := differentiable_re_dotProduct_mulVec B v
  have hd_diff : DifferentiableAt ℝ d v := differentiable_re_dotProduct_mulVec A v
  have hr_diff : DifferentiableAt ℝ r v :=
    (differentiableAt_const 1).add (differentiableAt_fun_div hu_diff hd_diff hd_pos.ne')
  have hφ_deriv : HasDerivAt φ ((r v)⁻¹ / Real.log 2) (r v) :=
    (Real.hasDerivAt_log hr_pos.ne').div_const (Real.log 2)
  have hfun : (fun w : ι → ℂ ↦
      (Real.log (1 + (star w ⬝ᵥ B *ᵥ w).re / (star w ⬝ᵥ A *ᵥ w).re) / Real.log 2 : ℂ)) =
      fun w ↦ (φ (r w) : ℂ) := by ext w; simp [φ, r, u, d]
  rw [conjWirtingerGrad_apply, hfun,
    coordConjWirtingerDeriv_ofReal_comp hr_diff hφ_deriv.differentiableAt i, hφ_deriv.deriv]
  have hr_coe : (fun w ↦ (r w : ℂ)) = (fun _ ↦ (1 : ℂ)) + (fun w ↦ (u w : ℂ) / (d w : ℂ)) := by
    ext w; simp [r]
  have hdiv_diff : DifferentiableAt ℝ (fun w ↦ (u w : ℂ) / (d w : ℂ)) v :=
    differentiableAt_fun_div hu_diff.ofReal_comp hd_diff.ofReal_comp
      (Complex.ofReal_ne_zero.mpr hd_pos.ne')
  have hr_wirt : coordConjWirtingerDeriv (fun w ↦ (r w : ℂ)) v i =
      ((d v : ℂ) * coordConjWirtingerDeriv (fun w ↦ (u w : ℂ)) v i -
        (u v : ℂ) * coordConjWirtingerDeriv (fun w ↦ (d w : ℂ)) v i) / (d v : ℂ) ^ 2 := by
    rw [hr_coe, coordConjWirtingerDeriv_add (differentiableAt_const _) hdiv_diff i,
      coordConjWirtingerDeriv_const, zero_add,
      coordConjWirtingerDeriv_div hu_diff.ofReal_comp hd_diff.ofReal_comp
        (Complex.ofReal_ne_zero.mpr hd_pos.ne') i]
  have hu_grad : coordConjWirtingerDeriv (fun w ↦ (u w : ℂ)) v i = (B *ᵥ v) i := by
    simpa [u] using congrFun (conjWirtingerGrad_ofReal_re_dotProduct_mulVec hB v) i
  have hd_grad : coordConjWirtingerDeriv (fun w ↦ (d w : ℂ)) v i = (A *ᵥ v) i := by
    simpa [d] using congrFun (conjWirtingerGrad_ofReal_re_dotProduct_mulVec hA.isHermitian v) i
  have hu_val : (u v : ℂ) = star v ⬝ᵥ B *ᵥ v := ofReal_re_dotProduct_mulVec hB v
  have hd_val : (d v : ℂ) = star v ⬝ᵥ A *ᵥ v := ofReal_re_dotProduct_mulVec hA.isHermitian v
  have hd_ne : star v ⬝ᵥ A *ᵥ v ≠ 0 := hd_val ▸ Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hr_val : (r v : ℂ) = 1 + (star v ⬝ᵥ B *ᵥ v) / (star v ⬝ᵥ A *ᵥ v) := by
    simp [r, hu_val, hd_val]
  rw [hr_wirt, hu_grad, hd_grad, hu_val, hd_val]; push_cast; rw [hr_val]; field_simp [hd_ne]

end HermitianRayleigh

/-! ### 4. Unit-Circle Phase Projection and Projected Gradient Ascent -/

section UnitCircleProjection

/-- The **unit-circle phase projection** `z ↦ exp(I * arg z)` onto `S¹ ⊆ ℂ` (sending `0 ↦ 1`). -/
@[expose] noncomputable def unitCircleProj (z : ℂ) : ℂ := Complex.exp (Complex.I * Complex.arg z)

/-- Definitional unfolding of `Complex.unitCircleProj`. -/
theorem unitCircleProj_def (z : ℂ) :
    unitCircleProj z = Complex.exp (Complex.I * Complex.arg z) := rfl

/-- Every value of `Complex.unitCircleProj` has unit modulus `1`. -/
@[simp] theorem norm_unitCircleProj (z : ℂ) : ‖unitCircleProj z‖ = 1 := by
  rw [unitCircleProj_def, mul_comm]; exact Complex.norm_exp_ofReal_mul_I (Complex.arg z)

/-- Every value of `Complex.unitCircleProj` is nonzero. -/
theorem unitCircleProj_ne_zero (z : ℂ) : unitCircleProj z ≠ 0 := norm_ne_zero_iff.mp (by simp)

/-- At `0`, `Complex.unitCircleProj` evaluates to `1`. -/
@[simp] theorem unitCircleProj_zero : unitCircleProj 0 = 1 := by simp [unitCircleProj_def]

/-- For every nonzero `z : ℂ`, `Complex.unitCircleProj z = z / (‖z‖ : ℂ)`. -/
theorem unitCircleProj_eq_div_norm {z : ℂ} (hz : z ≠ 0) :
    unitCircleProj z = z / (‖z‖ : ℂ) := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  refine (eq_div_iff hnorm).mpr ?_
  rw [unitCircleProj_def, mul_comm (Complex.exp _), mul_comm Complex.I]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Unit-modulus complex numbers are fixed by `Complex.unitCircleProj`. -/
@[simp] theorem unitCircleProj_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    unitCircleProj z = z := by
  rw [unitCircleProj_eq_div_norm (norm_ne_zero_iff.mp (by simp [hz])), hz, ofReal_one, div_one]

/-- Directional derivative at `μ = 0` of `μ ↦ unitCircleProj (z + μ d)` when `‖z‖ = 1`:
`d/dμ |_{μ=0} unitCircleProj (z + μ d) = Im(conj z * d) * I * z`. -/
theorem hasDerivAt_unitCircleProj_add_ofReal_mul {z : ℂ} (hz : ‖z‖ = 1) (d : ℂ) :
    HasDerivAt (fun μ : ℝ ↦ unitCircleProj (z + (μ : ℂ) * d))
      (((star z * d).im : ℂ) * Complex.I * z) 0 := by
  let N : ℝ → ℝ := fun μ ↦ 1 + 2 * (star z * d).re * μ + Complex.normSq d * μ ^ 2
  have hN0 : N 0 = 1 := by simp [N]
  have hN_deriv : HasDerivAt N (2 * (star z * d).re) 0 := by
    simpa [N] using (((hasDerivAt_id (0 : ℝ)).const_mul (2 * (star z * d).re)).const_add 1).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (Complex.normSq d))
  have hsqrt_deriv : HasDerivAt (fun μ : ℝ ↦ √(N μ)) ((star z * d).re) 0 := by
    convert hN_deriv.sqrt (by rw [hN0]; norm_num) using 1; rw [hN0, Real.sqrt_one]; ring
  have hnorm_eq : ∀ μ : ℝ, ‖z + (μ : ℂ) * d‖ = √(N μ) := by
    intro μ; rw [Complex.norm_def]; congr 1
    have hnsz : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    have hcross : (z * starRingEnd ℂ ((μ : ℂ) * d)).re = (star z * d).re * μ := by
      rw [map_mul, Complex.conj_ofReal]
      have hcomm :
          z * ((μ : ℂ) * starRingEnd ℂ d) = (μ : ℂ) * (z * starRingEnd ℂ d) := by ring
      rw [hcomm, Complex.re_ofReal_mul, ← Complex.conj_re (z * starRingEnd ℂ d), map_mul,
        Complex.conj_conj, ← RCLike.star_def, mul_comm]
    simp only [N, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal, hnsz, hcross]
    ring
  have hnorm_coe : HasDerivAt (fun μ : ℝ ↦ (‖z + (μ : ℂ) * d‖ : ℂ)) ((star z * d).re : ℂ) 0 := by
    simp_rw [hnorm_eq]; exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsqrt_deriv
  have hnum : HasDerivAt (fun μ : ℝ ↦ z + (μ : ℂ) * d) d 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const d).const_add z
  have hden0 : (‖z + ((0 : ℝ) : ℂ) * d‖ : ℂ) ≠ 0 := by simp [hz]
  have hdiv : HasDerivAt (fun μ : ℝ ↦ (z + (μ : ℂ) * d) / (‖z + (μ : ℂ) * d‖ : ℂ))
      ((d * (‖z + ((0 : ℝ) : ℂ) * d‖ : ℂ) - (z + ((0 : ℝ) : ℂ) * d) * ((star z * d).re : ℂ)) /
        (‖z + ((0 : ℝ) : ℂ) * d‖ : ℂ) ^ 2) 0 := hnum.fun_div hnorm_coe hden0
  have hev : (fun μ : ℝ ↦ unitCircleProj (z + (μ : ℂ) * d)) =ᶠ[𝓝 0]
      (fun μ : ℝ ↦ (z + (μ : ℂ) * d) / (‖z + (μ : ℂ) * d‖ : ℂ)) := by
    have hne : z + ((0 : ℝ) : ℂ) * d ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
    filter_upwards [hnum.continuousAt.eventually_ne hne] with μ hμ
    exact unitCircleProj_eq_div_norm hμ
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  have hz_mul_star : z * star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, ofReal_one]
  have hd_decomp : d = ((star z * d).re : ℂ) * z + ((star z * d).im : ℂ) * Complex.I * z := by
    calc d = (z * star z) * d := by rw [hz_mul_star, one_mul]
      _ = z * (((star z * d).re : ℂ) + ((star z * d).im : ℂ) * Complex.I) := by
          rw [mul_assoc, Complex.re_add_im]
      _ = ((star z * d).re : ℂ) * z + ((star z * d).im : ℂ) * Complex.I * z := by ring
  have hre_simplify :
      (star z * (((star z * d).re : ℂ) * z + ((star z * d).im : ℂ) * Complex.I * z)).re =
        (star z * d).re := by
    have h1 : star z * (((star z * d).re : ℂ) * z + ((star z * d).im : ℂ) * Complex.I * z) =
        ((star z * d).re : ℂ) + ((star z * d).im : ℂ) * Complex.I := by
      calc star z * (((star z * d).re : ℂ) * z + ((star z * d).im : ℂ) * Complex.I * z)
          = (z * star z) * (((star z * d).re : ℂ) + ((star z * d).im : ℂ) * Complex.I) := by
            ring
        _ = ((star z * d).re : ℂ) + ((star z * d).im : ℂ) * Complex.I := by
            rw [hz_mul_star, one_mul]
    rw [h1, Complex.add_re, Complex.ofReal_re, mul_comm _ Complex.I, Complex.I_mul_re,
      Complex.ofReal_im, neg_zero, add_zero]
  simp only [ofReal_zero, zero_mul, add_zero, hz, ofReal_one, mul_one, one_pow, div_one]
  conv_lhs => rw [hd_decomp, hre_simplify]
  ring

/-- The projected gradient ascent rate `2 * ∑ i, Im(conj(v i) * grad i) ^ 2` is nonnegative. -/
theorem zero_le_two_mul_sum_im_sq {ι : Type*} [Fintype ι] (v grad : ι → ℂ) :
    0 ≤ 2 * ∑ i, (star (v i) * grad i).im ^ 2 :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Projected gradient ascent directional derivative** on `(S¹)^ι`: for unit-modulus
`v : ι → ℂ`, any direction `g : ι → ℂ`, and `f : (ι → ℂ) → ℝ` real-differentiable at `v`,
`d/dμ |_{μ=0} f(unitCircleProj ∘ (v + μ g))` equals
`2 * ∑ i, Re(conj(grad i) * I * v i) * Im(conj(v i) * g i)` where
`grad = conjWirtingerGrad (fun w ↦ (f w : ℂ)) v`. -/
theorem hasDerivAt_comp_unitCircleProj {f : (ι → ℂ) → ℝ} {v : ι → ℂ}
    (hv : ∀ i, ‖v i‖ = 1) (hf : DifferentiableAt ℝ f v) (g : ι → ℂ) :
    HasDerivAt (fun μ : ℝ ↦ f (fun i ↦ unitCircleProj (v i + (μ : ℂ) * g i)))
      (2 * ∑ i,
        (star (conjWirtingerGrad (fun w ↦ (f w : ℂ)) v i) * Complex.I * v i).re *
          (star (v i) * g i).im) 0 := by
  let γ : ℝ → (ι → ℂ) := fun μ i ↦ unitCircleProj (v i + (μ : ℂ) * g i)
  let γ' : ι → ℂ := fun i ↦ ((star (v i) * g i).im : ℂ) * Complex.I * v i
  have hγ : HasDerivAt γ γ' 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_unitCircleProj_add_ofReal_mul (hv i) (g i)
  have hγ0 : γ 0 = v := by ext i; simp [γ, unitCircleProj_of_norm_eq_one (hv i)]
  have hcomp := (hγ0 ▸ hf.hasFDerivAt).comp_hasDerivAt 0 hγ
  rw [hγ0] at hcomp
  refine hcomp.congr_deriv ?_
  rw [fderiv_ofReal_apply_eq_two_mul_sum_re f v γ']
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hassoc : star (conjWirtingerGrad (fun w ↦ (f w : ℂ)) v i) * γ' i =
      ((star (v i) * g i).im : ℂ) *
        (star (conjWirtingerGrad (fun w ↦ (f w : ℂ)) v i) * Complex.I * v i) := by
    simp only [γ']; ring
  rw [hassoc, Complex.re_ofReal_mul, mul_comm]

/-- **Projected conjugate Wirtinger gradient ascent derivative**: along
`g = conjWirtingerGrad (fun w ↦ (f w : ℂ)) v`, the directional derivative at `μ = 0` is
`2 * ∑ i, Im(conj(v i) * grad i) ^ 2`. -/
theorem hasDerivAt_comp_unitCircleProj_grad {f : (ι → ℂ) → ℝ} {v : ι → ℂ}
    (hv : ∀ i, ‖v i‖ = 1) (hf : DifferentiableAt ℝ f v) :
    HasDerivAt
      (fun μ : ℝ ↦
        f (fun i ↦
          unitCircleProj (v i + (μ : ℂ) * conjWirtingerGrad (fun w ↦ (f w : ℂ)) v i)))
      (2 * ∑ i, (star (v i) * conjWirtingerGrad (fun w ↦ (f w : ℂ)) v i).im ^ 2) 0 := by
  refine (hasDerivAt_comp_unitCircleProj hv hf
    (conjWirtingerGrad (fun w ↦ (f w : ℂ)) v)).congr_deriv ?_
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  set grad_i := conjWirtingerGrad (fun w ↦ (f w : ℂ)) v i
  have hre : (star grad_i * Complex.I * v i).re = (star (v i) * grad_i).im := by
    have hmul : star grad_i * Complex.I * v i = Complex.I * star (star (v i) * grad_i) := by
      simp only [star_mul, star_star]; ring
    rw [hmul, Complex.I_mul_re, RCLike.star_def, Complex.conj_im, neg_neg]
  rw [hre, sq]

/-- **Strict local ascent on `(S¹)^ι`**: if `v` has unit-modulus coordinates, `f` is
real-differentiable at `v`, and `(star (v i) * grad i).im ≠ 0` for some `i`, then there exists
`δ > 0` such that `f v < f (proj (v + μ grad))` for all `μ ∈ Set.Ioo 0 δ`. -/
theorem exists_pos_lt_comp_unitCircleProj_grad {f : (ι → ℂ) → ℝ} {v : ι → ℂ}
    (hv : ∀ i, ‖v i‖ = 1) (hf : DifferentiableAt ℝ f v)
    (hgrad : ∃ i, (star (v i) * conjWirtingerGrad (fun w ↦ (f w : ℂ)) v i).im ≠ 0) :
    ∃ δ > 0, ∀ μ ∈ Set.Ioo (0 : ℝ) δ,
      f v < f (fun i ↦
        unitCircleProj (v i + (μ : ℂ) * conjWirtingerGrad (fun w ↦ (f w : ℂ)) v i)) := by
  let grad := conjWirtingerGrad (fun w ↦ (f w : ℂ)) v
  let φ : ℝ → ℝ := fun μ ↦ f (fun i ↦ unitCircleProj (v i + (μ : ℂ) * grad i))
  have hderiv : HasDerivAt φ (2 * ∑ i, (star (v i) * grad i).im ^ 2) 0 :=
    hasDerivAt_comp_unitCircleProj_grad hv hf
  obtain ⟨i₀, hi₀⟩ := hgrad
  have hpos : 0 < 2 * ∑ i, (star (v i) * grad i).im ^ 2 :=
    mul_pos (by norm_num) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_iff.mpr hi₀⟩)
  have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), μ ≠ 0 → 0 < slope φ 0 μ :=
    eventually_nhdsWithin_iff.mp ((hasDerivAt_iff_tendsto_slope.mp hderiv) (Ioi_mem_nhds hpos))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun μ hμ ↦ ?_⟩
  have hslope : 0 < slope φ 0 μ :=
    hδ (by simpa [Real.dist_eq, abs_of_pos hμ.1] using hμ.2) hμ.1.ne'
  rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right hμ.1] at hslope
  have hφ0 : φ 0 = f v := by simp [φ, unitCircleProj_of_norm_eq_one (hv _)]
  linarith

end UnitCircleProjection

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private def witnessMatrixA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]

private def witnessMatrixB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![2, 1 - Complex.I], ![1 + Complex.I, 3]]

private def witnessUnitVec : Fin 2 → ℂ := ![1, Complex.I]

private theorem witnessMatrixA_posDef : witnessMatrixA.PosDef := by
  have hA : witnessMatrixA.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMatrixA]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA fun x hx ↦ ?_
  have hsum : (star x ⬝ᵥ witnessMatrixA *ᵥ x).re =
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + Complex.I * x 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, Complex.normSq_mul, Complex.normSq_I, one_mul]
    simp [dotProduct, mulVec, Fin.sum_univ_two, witnessMatrixA, Complex.normSq_apply]; ring
  rw [Complex.pos_iff, hsum]
  refine ⟨?_, (im_dotProduct_mulVec_eq_zero hA x).symm⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
  rcases hne with h0 | h1 <;> positivity

private theorem witnessMatrixB_isHermitian : witnessMatrixB.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMatrixB]; ring

private theorem witnessUnitVec_norm (i : Fin 2) : ‖witnessUnitVec i‖ = 1 := by
  fin_cases i <;> simp [witnessUnitVec]

private theorem witnessUnitVec_ne_zero : witnessUnitVec ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [witnessUnitVec] using congrFun h (0 : Fin 2))

private theorem witness_rayleigh_nonneg :
    0 ≤ (star witnessUnitVec ⬝ᵥ witnessMatrixB *ᵥ witnessUnitVec).re := by
  simp [witnessUnitVec, witnessMatrixB, dotProduct, mulVec]; norm_num

private theorem witness_rayleigh_him0 :
    (star (witnessUnitVec 0) * conjWirtingerGrad (fun w : Fin 2 → ℂ ↦
      ((Real.log (1 + (star w ⬝ᵥ witnessMatrixB *ᵥ w).re /
        (star w ⬝ᵥ witnessMatrixA *ᵥ w).re) / Real.log 2 : ℝ) : ℂ))
      witnessUnitVec 0).im ≠ 0 := by
  have hgrad0 : conjWirtingerGrad (fun w : Fin 2 → ℂ ↦
      ((Real.log (1 + (star w ⬝ᵥ witnessMatrixB *ᵥ w).re /
        (star w ⬝ᵥ witnessMatrixA *ᵥ w).re) / Real.log 2 : ℝ) : ℂ)) witnessUnitVec 0 =
      (-1 / 18 + Complex.I / 9) / (Real.log 2 : ℂ) := by
    simp only [Complex.ofReal_div]
    rw [conjWirtingerGrad_log_one_add_rayleigh witnessMatrixB_isHermitian witnessMatrixA_posDef
      witnessUnitVec_ne_zero witness_rayleigh_nonneg 0]
    have hA : star witnessUnitVec ⬝ᵥ witnessMatrixA *ᵥ witnessUnitVec = 2 := by
      simp [witnessUnitVec, witnessMatrixA, dotProduct, mulVec, Fin.sum_univ_two]
      ring_nf; rw [Complex.I_sq]; norm_num
    have hB : star witnessUnitVec ⬝ᵥ witnessMatrixB *ᵥ witnessUnitVec = 7 := by
      simp [witnessUnitVec, witnessMatrixB, dotProduct, mulVec, Fin.sum_univ_two]
      ring_nf; rw [Complex.I_sq]; norm_num
    have hAv0 : (witnessMatrixA *ᵥ witnessUnitVec) 0 = 1 := by
      simp [witnessUnitVec, witnessMatrixA, mulVec]; norm_num
    have hBv0 : (witnessMatrixB *ᵥ witnessUnitVec) 0 = 3 + Complex.I := by
      simp [witnessUnitVec, witnessMatrixB, mulVec]; ring_nf; rw [Complex.I_sq]; ring
    rw [hA, hB, hAv0, hBv0]; ring
  rw [hgrad0]
  have hv0 : star (witnessUnitVec 0) = 1 := by simp [witnessUnitVec]
  have him_num : (-1 / 18 + Complex.I / 9 : ℂ).im = 1 / 9 := by simp
  rw [hv0, one_mul, Complex.div_ofReal_im, him_num]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- **Non-vacuity witness on `Fin 2`**: there exist non-diagonal complex Hermitian matrices `B, A`
with `A.PosDef` and a non-real unit-modulus vector `v` such that the generalized Rayleigh-quotient
logarithm has a nonzero tangential phase gradient and achieves strict local ascent along the
unit-circle projected conjugate Wirtinger gradient for small `μ > 0`. -/
private theorem exists_witness_rayleigh_proj_ascent :
    ∃ (B A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ),
      B.IsHermitian ∧ A.PosDef ∧ (∀ i, ‖v i‖ = 1) ∧
      (∃ i, (star (v i) * conjWirtingerGrad (fun w ↦ ((Real.log (1 + (star w ⬝ᵥ B *ᵥ w).re /
        (star w ⬝ᵥ A *ᵥ w).re) / Real.log 2 : ℝ) : ℂ)) v i).im ≠ 0) ∧
      ∃ δ > 0, ∀ μ ∈ Set.Ioo (0 : ℝ) δ, Real.log (1 + (star v ⬝ᵥ B *ᵥ v).re /
        (star v ⬝ᵥ A *ᵥ v).re) / Real.log 2 < Real.log (1 + (star (fun i ↦ unitCircleProj (v i +
        (μ : ℂ) * conjWirtingerGrad (fun w ↦ ((Real.log (1 + (star w ⬝ᵥ B *ᵥ w).re /
        (star w ⬝ᵥ A *ᵥ w).re) / Real.log 2 : ℝ) : ℂ)) v i)) ⬝ᵥ B *ᵥ (fun i ↦ unitCircleProj
        (v i + (μ : ℂ) * conjWirtingerGrad (fun w ↦ ((Real.log (1 + (star w ⬝ᵥ B *ᵥ w).re /
        (star w ⬝ᵥ A *ᵥ w).re) / Real.log 2 : ℝ) : ℂ)) v i))).re / (star (fun i ↦
        unitCircleProj (v i + (μ : ℂ) * conjWirtingerGrad (fun w ↦ ((Real.log (1 +
        (star w ⬝ᵥ B *ᵥ w).re / (star w ⬝ᵥ A *ᵥ w).re) / Real.log 2 : ℝ) : ℂ)) v i)) ⬝ᵥ A *ᵥ
        (fun i ↦ unitCircleProj (v i + (μ : ℂ) * conjWirtingerGrad (fun w ↦ ((Real.log (1 +
        (star w ⬝ᵥ B *ᵥ w).re / (star w ⬝ᵥ A *ᵥ w).re) / Real.log 2 : ℝ) : ℂ))
        v i))).re) / Real.log 2 :=
  ⟨witnessMatrixB, witnessMatrixA, witnessUnitVec, witnessMatrixB_isHermitian,
    witnessMatrixA_posDef, witnessUnitVec_norm, ⟨0, witness_rayleigh_him0⟩,
    exists_pos_lt_comp_unitCircleProj_grad witnessUnitVec_norm
      (differentiableAt_log_one_add_rayleigh witnessMatrixA_posDef witnessUnitVec_ne_zero
        witness_rayleigh_nonneg) ⟨0, witness_rayleigh_him0⟩⟩

/-- **Sharpness witness (radially aligned gradient)**: when `v = ![1, 1]` and
`M = Matrix.of ![![1, 0], ![0, 2]]`, the conjugate Wirtinger gradient `M *ᵥ v = ![1, 2]` is
radially aligned with `v`, so the first-order projected variation vanishes. -/
theorem hasDerivAt_comp_unitCircleProj_radial_stationary :
    let v : Fin 2 → ℂ := ![1, 1]
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 2]]
    HasDerivAt (fun μ : ℝ ↦ (star (fun i ↦ unitCircleProj (v i + (μ : ℂ) * (M *ᵥ v) i)) ⬝ᵥ
      M *ᵥ (fun i ↦ unitCircleProj (v i + (μ : ℂ) * (M *ᵥ v) i))).re) 0 0 := by
  intro v M
  have hM : M.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hv : ∀ i, ‖v i‖ = 1 := fun i ↦ by fin_cases i <;> simp [v]
  let f : (Fin 2 → ℂ) → ℝ := fun w ↦ (star w ⬝ᵥ M *ᵥ w).re
  have hf : DifferentiableAt ℝ f v := differentiable_re_dotProduct_mulVec M v
  have hgrad : conjWirtingerGrad (fun w ↦ (f w : ℂ)) v = M *ᵥ v :=
    conjWirtingerGrad_ofReal_re_dotProduct_mulVec hM v
  have h := hasDerivAt_comp_unitCircleProj_grad hv hf
  simp only [hgrad] at h
  refine h.congr_deriv ?_
  simp [v, M, mulVec, dotProduct, Fin.sum_univ_two]

/-- **Sharpness witness (necessity of Hermitian symmetry for real-part quadratic forms)**:
for `N = Matrix.of ![![0, 1], ![0, 0]]` and `v = ![0, 1]`, `¬ N.IsHermitian` and
`conjWirtingerGrad (fun w ↦ ((star w ⬝ᵥ N *ᵥ w).re : ℂ)) v ≠ N *ᵥ v`. -/
theorem not_isHermitian_and_conjWirtingerGrad_ofReal_re_ne :
    let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    let v : Fin 2 → ℂ := ![0, 1]
    ¬ N.IsHermitian ∧
      conjWirtingerGrad (fun w : Fin 2 → ℂ ↦ ((star w ⬝ᵥ N *ᵥ w).re : ℂ)) v ≠ N *ᵥ v := by
  intro N v
  refine ⟨fun hN ↦ ?_, fun heq ↦ ?_⟩
  · have h01 := congrFun (congrFun hN 0) 1; simp [N] at h01
  · have hre : (fun w : Fin 2 → ℂ ↦ ((star w ⬝ᵥ N *ᵥ w).re : ℂ)) =
        (2 : ℂ)⁻¹ • ((fun w : Fin 2 → ℂ ↦ star w ⬝ᵥ N *ᵥ w) +
          (fun w : Fin 2 → ℂ ↦ star w ⬝ᵥ Nᴴ *ᵥ w)) := by
      ext w
      have hconj : star (star w ⬝ᵥ N *ᵥ w) = star w ⬝ᵥ Nᴴ *ᵥ w := by
        rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← hconj, RCLike.star_def,
        Complex.add_conj]
      push_cast; ring
    have hgrad_re : conjWirtingerGrad (fun w : Fin 2 → ℂ ↦ ((star w ⬝ᵥ N *ᵥ w).re : ℂ)) v =
        (2 : ℂ)⁻¹ • (N *ᵥ v + Nᴴ *ᵥ v) := by
      rw [hre, conjWirtingerGrad_const_smul,
        conjWirtingerGrad_add (differentiable_dotProduct_mulVec N v)
          (differentiable_dotProduct_mulVec Nᴴ v),
        conjWirtingerGrad_dotProduct_mulVec, conjWirtingerGrad_dotProduct_mulVec]
    have h0 := congrFun (hgrad_re.symm.trans heq) 0
    simp [N, v, mulVec, dotProduct] at h0

end Witnesses

end Complex
