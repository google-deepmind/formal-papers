/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Complex.Wirtinger.LeviForm

/-!
# One-Variable Wirtinger Calculus and Planar Poincaré Integration

One-variable holomorphic and antiholomorphic Wirtinger operators `∂_z` and `∂_{\bar z}` for maps
from `ℂ` into complex normed spaces and into `ℝ` (specializing `TauCeti.wirtingerDeriv` and
`TauCeti.conjWirtingerDeriv` at direction `1`), uniqueness up to additive constants on
preconnected open planar domains, and global `C^2` Poincaré integration on simply connected open
planar domains.

## Main declarations

* `Complex.wirtingerZ`, `Complex.wirtingerBarZ`: one-variable Wirtinger derivatives of maps
  `f : ℂ → E` into a complex normed space `E`, with Fréchet decomposition, linearity, scalar
  product rule, Cauchy--Riemann characterizations, smoothness, coordinate projections, and scalar
  `ℂ → ℂ` algebra, chain, reciprocal, and exponential rules.
* `Complex.realWirtingerZ`, `Complex.realWirtingerBarZ`, `Complex.realWirtingerZZBar`: first- and
  mixed second-order Wirtinger derivatives of real potentials `P : ℂ → ℝ`, with Levi-form and
  planar Laplacian (`4 P_{z\bar z} = P_{uu} + P_{vv}`) identities.
* `Complex.eq_add_const_of_realWirtingerZ_eq`, `Complex.eq_add_const_pi_of_realWirtingerZ_eq`:
  uniqueness up to additive constants on preconnected open subsets of `ℂ`.
* `Complex.exists_contDiffOn_realWirtingerZ_eq`, `Complex.exists_contDiffOn_pi_realWirtingerZ_eq`:
  global `C^2` planar Poincaré integration on simply connected open subsets of `ℂ`.
* `Complex.realWirtingerZZBar_normSq`,
  `Complex.not_exists_realWirtingerZ_eq_I_div_two_mul_on_compl_singleton_zero`: quadratic witness
  and topological obstruction on `ℂ \ {0}` showing sharpness of simple connectedness.

## References

* Hojoo Lee, *Marginally trapped surfaces in ${\mathbb{L}}^{4}$ and three Weierstrass
  representations*, arXiv:2202.09800 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open scoped ComplexConjugate Topology
open Set

/-! ### 1. Definitions and Vector-Valued One-Variable Wirtinger Calculus -/

section WirtingerDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- One-variable holomorphic Wirtinger derivative `∂_z f(z) = 2⁻¹ • (Df(z) 1 - i • Df(z) i)`. -/
noncomputable def wirtingerZ (f : ℂ → E) (z : ℂ) : E := TauCeti.wirtingerDeriv f z 1

/-- One-variable antiholomorphic Wirtinger derivative `∂_{\bar z} f(z)` of `f : ℂ → E` at `z`. -/
noncomputable def wirtingerBarZ (f : ℂ → E) (z : ℂ) : E := TauCeti.conjWirtingerDeriv f z 1

lemma wirtingerZ_def (f : ℂ → E) (z : ℂ) : wirtingerZ f z = TauCeti.wirtingerDeriv f z 1 := by rfl

lemma wirtingerBarZ_def (f : ℂ → E) (z : ℂ) :
    wirtingerBarZ f z = TauCeti.conjWirtingerDeriv f z 1 := by rfl

/-- Defining formula for `wirtingerZ` on a complex normed space in terms of `fderiv ℝ`. -/
theorem wirtingerZ_eq_fderiv_smul (f : ℂ → E) (z : ℂ) :
    wirtingerZ f z = (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 - I • fderiv ℝ f z I) := by
  simpa only [wirtingerZ_def, smul_eq_mul, mul_one] using TauCeti.wirtingerDeriv_apply f z 1

/-- Defining formula for `wirtingerBarZ` on a complex normed space in terms of `fderiv ℝ`. -/
theorem wirtingerBarZ_eq_fderiv_smul (f : ℂ → E) (z : ℂ) :
    wirtingerBarZ f z = (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 + I • fderiv ℝ f z I) := by
  simpa only [wirtingerBarZ_def, smul_eq_mul, mul_one] using
    TauCeti.conjWirtingerDeriv_apply f z 1

/-- Decomposition of the real Fréchet derivative `Df(z) v` into `dz` and `d\bar z` parts. -/
theorem fderiv_apply_eq_smul_wirtingerZ_add_smul_wirtingerBarZ (f : ℂ → E) (z v : ℂ) :
    fderiv ℝ f z v = v • wirtingerZ f z + conj v • wirtingerBarZ f z := by
  simpa only [wirtingerZ_def, wirtingerBarZ_def] using
    TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv (f := f) z v

@[simp, grind =] lemma wirtingerZ_add_wirtingerBarZ (f : ℂ → E) (z : ℂ) :
    wirtingerZ f z + wirtingerBarZ f z = fderiv ℝ f z 1 := by
  simpa only [wirtingerZ_def, wirtingerBarZ_def] using
    TauCeti.wirtingerDeriv_add_conjWirtingerDeriv f z 1

/-- Germ congruence for `wirtingerZ`. -/
theorem wirtingerZ_congr_of_eventuallyEq {f g : ℂ → E} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    wirtingerZ f z = wirtingerZ g z := by rw [wirtingerZ_def, wirtingerZ_def, h.wirtingerDeriv_eq]

/-- Germ congruence for `wirtingerBarZ`. -/
theorem wirtingerBarZ_congr_of_eventuallyEq {f g : ℂ → E} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    wirtingerBarZ f z = wirtingerBarZ g z := by
  rw [wirtingerBarZ_def, wirtingerBarZ_def, h.conjWirtingerDeriv_eq]

@[simp] lemma wirtingerZ_const (c : E) (z : ℂ) : wirtingerZ (fun _ ↦ c) z = 0 := by
  simp [wirtingerZ_eq_fderiv_smul]

@[simp] lemma wirtingerBarZ_const (c : E) (z : ℂ) : wirtingerBarZ (fun _ ↦ c) z = 0 := by
  simp [wirtingerBarZ_eq_fderiv_smul]

@[simp] lemma wirtingerZ_const_smul (c : ℂ) (f : ℂ → E) (z : ℂ) :
    wirtingerZ (fun w ↦ c • f w) z = c • wirtingerZ f z := by
  change (TauCeti.wirtingerDeriv (c • f) z) 1 = c • (TauCeti.wirtingerDeriv f z) 1
  rw [TauCeti.wirtingerDeriv_const_smul]; rfl

@[simp] lemma wirtingerBarZ_const_smul (c : ℂ) (f : ℂ → E) (z : ℂ) :
    wirtingerBarZ (fun w ↦ c • f w) z = c • wirtingerBarZ f z := by
  change (TauCeti.conjWirtingerDeriv (c • f) z) 1 = c • (TauCeti.conjWirtingerDeriv f z) 1
  rw [TauCeti.conjWirtingerDeriv_const_smul]; rfl

@[simp] lemma wirtingerZ_neg (f : ℂ → E) (z : ℂ) :
    wirtingerZ (fun w ↦ -f w) z = -wirtingerZ f z := by
  simpa using wirtingerZ_const_smul (-1 : ℂ) f z

@[simp] lemma wirtingerBarZ_neg (f : ℂ → E) (z : ℂ) :
    wirtingerBarZ (fun w ↦ -f w) z = -wirtingerBarZ f z := by
  simpa using wirtingerBarZ_const_smul (-1 : ℂ) f z

/-- Additivity of `wirtingerZ` on real-differentiable maps. -/
theorem wirtingerZ_add {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wirtingerZ (fun w ↦ f w + g w) z = wirtingerZ f z + wirtingerZ g z := by
  change (TauCeti.wirtingerDeriv (f + g) z) 1 = _; rw [TauCeti.wirtingerDeriv_add hf hg]; rfl

/-- Subtraction rule for `wirtingerZ` on real-differentiable maps. -/
theorem wirtingerZ_sub {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wirtingerZ (fun w ↦ f w - g w) z = wirtingerZ f z - wirtingerZ g z := by
  change (TauCeti.wirtingerDeriv (f - g) z) 1 = _; rw [TauCeti.wirtingerDeriv_sub hf hg]; rfl

/-- Additivity of `wirtingerBarZ` on real-differentiable maps. -/
theorem wirtingerBarZ_add {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wirtingerBarZ (fun w ↦ f w + g w) z = wirtingerBarZ f z + wirtingerBarZ g z := by
  change (TauCeti.conjWirtingerDeriv (f + g) z) 1 = _
  rw [TauCeti.conjWirtingerDeriv_add hf hg]; rfl

/-- Subtraction rule for `wirtingerBarZ` on real-differentiable maps. -/
theorem wirtingerBarZ_sub {f g : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wirtingerBarZ (fun w ↦ f w - g w) z = wirtingerBarZ f z - wirtingerBarZ g z := by
  change (TauCeti.conjWirtingerDeriv (f - g) z) 1 = _
  rw [TauCeti.conjWirtingerDeriv_sub hf hg]; rfl

/-- Scalar-action product rule for `wirtingerZ`. -/
theorem wirtingerZ_smul {c : ℂ → ℂ} {f : ℂ → E} {z : ℂ} (hc : DifferentiableAt ℝ c z)
    (hf : DifferentiableAt ℝ f z) :
    wirtingerZ (fun w ↦ c w • f w) z = wirtingerZ c z • f z + c z • wirtingerZ f z := by
  simpa only [wirtingerZ_def, add_comm] using TauCeti.wirtingerDeriv_smul_apply hc hf 1

/-- Scalar-action product rule for `wirtingerBarZ`. -/
theorem wirtingerBarZ_smul {c : ℂ → ℂ} {f : ℂ → E} {z : ℂ} (hc : DifferentiableAt ℝ c z)
    (hf : DifferentiableAt ℝ f z) :
    wirtingerBarZ (fun w ↦ c w • f w) z = wirtingerBarZ c z • f z + c z • wirtingerBarZ f z := by
  simpa only [wirtingerBarZ_def, add_comm] using TauCeti.conjWirtingerDeriv_smul_apply hc hf 1

/-- Vanishing of `wirtingerBarZ` at a complex-differentiable point (Cauchy--Riemann equation). -/
theorem wirtingerBarZ_eq_zero_of_differentiableAt {f : ℂ → E} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : wirtingerBarZ f z = 0 := by
  simp [wirtingerBarZ_def, hf.conjWirtingerDeriv_eq_zero]

/-- Agreement of `wirtingerZ` with `deriv` at a complex-differentiable point. -/
theorem wirtingerZ_eq_deriv_of_differentiableAt {f : ℂ → E} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : wirtingerZ f z = deriv f z := by
  rw [wirtingerZ_def, hf.wirtingerDeriv_eq_fderiv, hf.hasFDerivAt.hasDerivAt.deriv]

/-- Complex differentiability at a real-differentiable point iff `wirtingerBarZ f z = 0`. -/
theorem differentiableAt_complex_iff_wirtingerBarZ_eq_zero {f : ℂ → E} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) : DifferentiableAt ℂ f z ↔ wirtingerBarZ f z = 0 :=
  TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hf

/-- Holomorphicity on an open set `Ω ⊆ ℂ` for real-differentiable `f` iff `wirtingerBarZ = 0`. -/
theorem differentiableOn_complex_iff_wirtingerBarZ_eq_zero {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → E} (hf : DifferentiableOn ℝ f Ω) :
    DifferentiableOn ℂ f Ω ↔ ∀ z ∈ Ω, wirtingerBarZ f z = 0 :=
  ⟨fun h _ hz ↦ wirtingerBarZ_eq_zero_of_differentiableAt (h.differentiableAt (hΩ.mem_nhds hz)),
    fun h z hz ↦ ((differentiableAt_complex_iff_wirtingerBarZ_eq_zero
      (hf.differentiableAt (hΩ.mem_nhds hz))).mpr (h z hz)).differentiableWithinAt⟩

/-- Smoothness loss by one order for `wirtingerZ` at a `C^n` point. -/
theorem contDiffAt_wirtingerZ {f : ℂ → E} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (wirtingerZ f) z :=
  hf.wirtingerDeriv_apply hmn 1

/-- Smoothness loss by one order for `wirtingerBarZ` at a `C^n` point. -/
theorem contDiffAt_wirtingerBarZ {f : ℂ → E} {z : ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f z) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (wirtingerBarZ f) z :=
  hf.conjWirtingerDeriv_apply hmn 1

/-- Smoothness of `wirtingerZ` on an open set. -/
theorem contDiffOn_wirtingerZ_of_isOpen {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → E}
    {m n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (wirtingerZ f) Ω :=
  hf.wirtingerDeriv_apply_of_isOpen hΩ hmn 1

/-- Smoothness of `wirtingerBarZ` on an open set. -/
theorem contDiffOn_wirtingerBarZ_of_isOpen {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → E}
    {m n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (wirtingerBarZ f) Ω :=
  hf.conjWirtingerDeriv_apply_of_isOpen hΩ hmn 1

/-- Coordinate evaluation commutes with `wirtingerZ` on finite products. -/
theorem wirtingerZ_pi_apply {ι : Type*} [Fintype ι] {f : ℂ → ι → E} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (i : ι) :
    wirtingerZ f z i = wirtingerZ (fun w ↦ f w i) z := by
  rw [wirtingerZ_eq_fderiv_smul, wirtingerZ_eq_fderiv_smul, fderiv_apply hf i]; rfl

/-- Coordinate evaluation commutes with `wirtingerBarZ` on finite products. -/
theorem wirtingerBarZ_pi_apply {ι : Type*} [Fintype ι] {f : ℂ → ι → E} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (i : ι) :
    wirtingerBarZ f z i = wirtingerBarZ (fun w ↦ f w i) z := by
  rw [wirtingerBarZ_eq_fderiv_smul, wirtingerBarZ_eq_fderiv_smul, fderiv_apply hf i]; rfl

end WirtingerDefs

/-! ### 2. Scalar Complex-Valued Wirtinger Calculus -/

section ComplexScalarAPI

/-- Scalar quotient formula for `wirtingerZ` on `f : ℂ → ℂ`. -/
theorem wirtingerZ_eq_fderiv (f : ℂ → ℂ) (z : ℂ) :
    wirtingerZ f z = (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2 := by
  rw [wirtingerZ_eq_fderiv_smul]; simp only [smul_eq_mul]; ring

/-- Scalar quotient formula for `wirtingerBarZ` on `f : ℂ → ℂ`. -/
theorem wirtingerBarZ_eq_fderiv (f : ℂ → ℂ) (z : ℂ) :
    wirtingerBarZ f z = (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2 := by
  rw [wirtingerBarZ_eq_fderiv_smul]; simp only [smul_eq_mul]; ring

/-- Scalar decomposition of the real Fréchet derivative `Df(z) v` for `f : ℂ → ℂ`. -/
theorem fderiv_apply_eq_wirtingerZ_add_wirtingerBarZ (f : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ f z v = v * wirtingerZ f z + conj v * wirtingerBarZ f z := by
  simpa only [smul_eq_mul] using fderiv_apply_eq_smul_wirtingerZ_add_smul_wirtingerBarZ f z v

@[simp, grind =] lemma wirtingerZ_id (z : ℂ) : wirtingerZ (fun w ↦ w) z = 1 := by
  change (TauCeti.wirtingerDeriv (id : ℂ → ℂ) z) 1 = 1; rw [TauCeti.wirtingerDeriv_id]; simp

@[simp, grind =] lemma wirtingerBarZ_id (z : ℂ) : wirtingerBarZ (fun w ↦ w) z = 0 := by
  change (TauCeti.conjWirtingerDeriv (id : ℂ → ℂ) z) 1 = 0
  rw [TauCeti.conjWirtingerDeriv_id]; simp

/-- Holomorphic Wirtinger derivative of the complex conjugate `conj ∘ f`. -/
@[simp] theorem wirtingerZ_conj (f : ℂ → ℂ) (z : ℂ) :
    wirtingerZ (fun w ↦ conj (f w)) z = conj (wirtingerBarZ f z) := by
  change wirtingerZ (↑conjCLE ∘ f) z = conj (wirtingerBarZ f z)
  rw [wirtingerZ_eq_fderiv, wirtingerBarZ_eq_fderiv, conjCLE.comp_fderiv, map_div₀, map_ofNat]
  apply ext <;> simp <;> ring

/-- Antiholomorphic Wirtinger derivative of the complex conjugate `conj ∘ f`. -/
@[simp] theorem wirtingerBarZ_conj (f : ℂ → ℂ) (z : ℂ) :
    wirtingerBarZ (fun w ↦ conj (f w)) z = conj (wirtingerZ f z) := by
  change wirtingerBarZ (↑conjCLE ∘ f) z = conj (wirtingerZ f z)
  rw [wirtingerBarZ_eq_fderiv, wirtingerZ_eq_fderiv, conjCLE.comp_fderiv, map_div₀, map_ofNat]
  apply ext <;> simp

@[simp] lemma wirtingerZ_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    wirtingerZ (fun w ↦ c * f w) z = c * wirtingerZ f z := wirtingerZ_const_smul c f z

@[simp] lemma wirtingerBarZ_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    wirtingerBarZ (fun w ↦ c * f w) z = c * wirtingerBarZ f z := wirtingerBarZ_const_smul c f z

@[simp] lemma wirtingerZ_mul_const (f : ℂ → ℂ) (c : ℂ) (z : ℂ) :
    wirtingerZ (fun w ↦ f w * c) z = wirtingerZ f z * c := by
  simpa only [mul_comm c] using wirtingerZ_const_mul c f z

@[simp] lemma wirtingerBarZ_mul_const (f : ℂ → ℂ) (c : ℂ) (z : ℂ) :
    wirtingerBarZ (fun w ↦ f w * c) z = wirtingerBarZ f z * c := by
  simpa only [mul_comm c] using wirtingerBarZ_const_mul c f z

@[simp] lemma wirtingerZ_div_const (f : ℂ → ℂ) (c : ℂ) (z : ℂ) :
    wirtingerZ (fun w ↦ f w / c) z = wirtingerZ f z / c := by
  simp only [div_eq_mul_inv, wirtingerZ_mul_const]

@[simp] lemma wirtingerBarZ_div_const (f : ℂ → ℂ) (c : ℂ) (z : ℂ) :
    wirtingerBarZ (fun w ↦ f w / c) z = wirtingerBarZ f z / c := by
  simp only [div_eq_mul_inv, wirtingerBarZ_mul_const]

/-- Leibniz product rule for `wirtingerZ` on `ℂ → ℂ`. -/
theorem wirtingerZ_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wirtingerZ (fun w ↦ f w * g w) z = wirtingerZ f z * g z + f z * wirtingerZ g z :=
  wirtingerZ_smul hf hg

/-- Leibniz product rule for `wirtingerBarZ` on `ℂ → ℂ`. -/
theorem wirtingerBarZ_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    wirtingerBarZ (fun w ↦ f w * g w) z = wirtingerBarZ f z * g z + f z * wirtingerBarZ g z :=
  wirtingerBarZ_smul hf hg

/-- Power rule for `wirtingerBarZ`. -/
theorem wirtingerBarZ_pow {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (n : ℕ) :
    wirtingerBarZ (fun w ↦ f w ^ n) z = n * f z ^ (n - 1) * wirtingerBarZ f z := by
  change (TauCeti.conjWirtingerDeriv (fun w ↦ f w ^ n) z) 1 = _
  rw [TauCeti.conjWirtingerDeriv_fun_pow hf n]; rfl

/-- Power rule for `wirtingerZ`. -/
theorem wirtingerZ_pow {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (n : ℕ) :
    wirtingerZ (fun w ↦ f w ^ n) z = n * f z ^ (n - 1) * wirtingerZ f z := by
  rw [wirtingerZ_eq_fderiv, wirtingerZ_eq_fderiv, fderiv_fun_pow n hf]
  simp only [nsmul_eq_mul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Chain rule for `wirtingerZ` of a composition `g ∘ f` of real-differentiable scalar maps. -/
theorem wirtingerZ_comp {f g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g (f z))
    (hf : DifferentiableAt ℝ f z) :
    wirtingerZ (g ∘ f) z =
      wirtingerZ g (f z) * wirtingerZ f z + wirtingerBarZ g (f z) * conj (wirtingerBarZ f z) := by
  rw [wirtingerZ_eq_fderiv, fderiv_comp z hg hf]
  simp only [ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_wirtingerZ_add_wirtingerBarZ g (f z),
    fderiv_apply_eq_wirtingerZ_add_wirtingerBarZ f z,
    one_mul, map_one, map_add, map_neg, map_mul, conj_I]
  ring_nf; rw [I_sq]; ring

/-- Chain rule for `wirtingerBarZ` of a composition `g ∘ f` of real-differentiable scalar maps. -/
theorem wirtingerBarZ_comp {f g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g (f z))
    (hf : DifferentiableAt ℝ f z) :
    wirtingerBarZ (g ∘ f) z =
      wirtingerZ g (f z) * wirtingerBarZ f z + wirtingerBarZ g (f z) * conj (wirtingerZ f z) := by
  rw [wirtingerBarZ_eq_fderiv, fderiv_comp z hg hf]
  simp only [ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_wirtingerZ_add_wirtingerBarZ g (f z),
    fderiv_apply_eq_wirtingerZ_add_wirtingerBarZ f z,
    one_mul, map_one, map_add, map_neg, map_mul, conj_I]
  ring_nf; rw [I_sq]; ring

/-- Reciprocal rule for `wirtingerZ` at a nonzero real-differentiable point. -/
theorem wirtingerZ_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hf0 : f z ≠ 0) :
    wirtingerZ (fun w ↦ (f w)⁻¹) z = -wirtingerZ f z / f z ^ 2 := by
  have hinv : DifferentiableAt ℂ Inv.inv (f z) := differentiableAt_inv hf0
  have hcomp := wirtingerZ_comp (hinv.restrictScalars ℝ) hf
  rw [wirtingerZ_eq_deriv_of_differentiableAt hinv,
    wirtingerBarZ_eq_zero_of_differentiableAt hinv, deriv_inv, Function.comp_def] at hcomp
  rw [hcomp]; ring

/-- Reciprocal rule for `wirtingerBarZ` at a nonzero real-differentiable point. -/
theorem wirtingerBarZ_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hf0 : f z ≠ 0) :
    wirtingerBarZ (fun w ↦ (f w)⁻¹) z = -wirtingerBarZ f z / f z ^ 2 := by
  have hinv : DifferentiableAt ℂ Inv.inv (f z) := differentiableAt_inv hf0
  have hcomp := wirtingerBarZ_comp (hinv.restrictScalars ℝ) hf
  rw [wirtingerZ_eq_deriv_of_differentiableAt hinv,
    wirtingerBarZ_eq_zero_of_differentiableAt hinv, deriv_inv, Function.comp_def] at hcomp
  rw [hcomp]; ring

/-- Exponential rule for `wirtingerZ`. -/
theorem wirtingerZ_exp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wirtingerZ (fun w ↦ exp (f w)) z = exp (f z) * wirtingerZ f z := by
  have hexp : DifferentiableAt ℂ exp (f z) := differentiableAt_exp
  have hcomp := wirtingerZ_comp (hexp.restrictScalars ℝ) hf
  rw [wirtingerZ_eq_deriv_of_differentiableAt hexp,
    wirtingerBarZ_eq_zero_of_differentiableAt hexp, deriv_exp] at hcomp
  simpa only [Function.comp_def, zero_mul, add_zero] using hcomp

/-- Exponential rule for `wirtingerBarZ`. -/
theorem wirtingerBarZ_exp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    wirtingerBarZ (fun w ↦ exp (f w)) z = exp (f z) * wirtingerBarZ f z := by
  have hexp : DifferentiableAt ℂ exp (f z) := differentiableAt_exp
  have hcomp := wirtingerBarZ_comp (hexp.restrictScalars ℝ) hf
  rw [wirtingerZ_eq_deriv_of_differentiableAt hexp,
    wirtingerBarZ_eq_zero_of_differentiableAt hexp, deriv_exp] at hcomp
  simpa only [Function.comp_def, zero_mul, add_zero] using hcomp

end ComplexScalarAPI

/-! ### 3. Real-Valued Potentials, Levi Form, and Planar Laplacian -/

section RealWirtingerAPI

/-- Holomorphic Wirtinger derivative `P_z(z) = (P_u(z) - i P_v(z)) / 2` of `P : ℂ → ℝ`. -/
noncomputable def realWirtingerZ (P : ℂ → ℝ) (z : ℂ) : ℂ :=
  TauCeti.wirtingerDeriv (fun w ↦ (P w : ℂ)) z 1

/-- Antiholomorphic Wirtinger derivative `P_{\bar z}(z)` of `P : ℂ → ℝ` at `z : ℂ`. -/
noncomputable def realWirtingerBarZ (P : ℂ → ℝ) (z : ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv (fun w ↦ (P w : ℂ)) z 1

/-- Mixed second Wirtinger derivative `P_{z\bar z}(z) = ∂_{\bar z}(P_z)(z)` of `P : ℂ → ℝ`. -/
noncomputable def realWirtingerZZBar (P : ℂ → ℝ) (z : ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv (realWirtingerZ P) z 1

lemma realWirtingerZ_def (P : ℂ → ℝ) (z : ℂ) :
    realWirtingerZ P z = TauCeti.wirtingerDeriv (fun w ↦ (P w : ℂ)) z 1 := by rfl

lemma realWirtingerBarZ_def (P : ℂ → ℝ) (z : ℂ) :
    realWirtingerBarZ P z = TauCeti.conjWirtingerDeriv (fun w ↦ (P w : ℂ)) z 1 := by rfl

lemma realWirtingerZZBar_def (P : ℂ → ℝ) (z : ℂ) :
    realWirtingerZZBar P z = TauCeti.conjWirtingerDeriv (realWirtingerZ P) z 1 := by rfl

@[simp] lemma wirtingerZ_ofReal (P : ℂ → ℝ) (z : ℂ) :
    wirtingerZ (fun w ↦ (P w : ℂ)) z = realWirtingerZ P z := by rfl

@[simp] lemma wirtingerBarZ_ofReal (P : ℂ → ℝ) (z : ℂ) :
    wirtingerBarZ (fun w ↦ (P w : ℂ)) z = realWirtingerBarZ P z := by rfl

@[simp, grind =] lemma wirtingerBarZ_realWirtingerZ (P : ℂ → ℝ) (z : ℂ) :
    wirtingerBarZ (realWirtingerZ P) z = realWirtingerZZBar P z := by rfl

/-- For a real-valued function `P : ℂ → ℝ`, `P_{\bar z} = conj (P_z)`. -/
@[simp, grind =] theorem realWirtingerBarZ_eq_conj (P : ℂ → ℝ) (z : ℂ) :
    realWirtingerBarZ P z = conj (realWirtingerZ P z) :=
  TauCeti.conjWirtingerDeriv_ofReal_comp_apply P z 1

/-- Formula for `realWirtingerZ P z` via real directional derivatives along `1` and `I`. -/
theorem realWirtingerZ_eq_fderiv (P : ℂ → ℝ) (z : ℂ) :
    realWirtingerZ P z = ((fderiv ℝ P z 1 : ℂ) - I * (fderiv ℝ P z I : ℂ)) / 2 := by
  rw [← wirtingerZ_ofReal, wirtingerZ_eq_fderiv, TauCeti.fderiv_ofReal_comp_apply,
    TauCeti.fderiv_ofReal_comp_apply]

@[simp, grind =] lemma realWirtingerZ_re (P : ℂ → ℝ) (z : ℂ) :
    (realWirtingerZ P z).re = fderiv ℝ P z 1 / 2 := by rw [realWirtingerZ_eq_fderiv]; simp

@[simp, grind =] lemma realWirtingerZ_im (P : ℂ → ℝ) (z : ℂ) :
    (realWirtingerZ P z).im = -fderiv ℝ P z I / 2 := by
  rw [realWirtingerZ_eq_fderiv]; simp [neg_div]

/-- Combined decomposition of `realWirtingerZ P z` and its real and imaginary parts. -/
theorem realWirtingerZ_re_im (P : ℂ → ℝ) (z : ℂ) :
    realWirtingerZ P z = ((fderiv ℝ P z 1 : ℂ) - I * (fderiv ℝ P z I : ℂ)) / 2 ∧
      (realWirtingerZ P z).re = fderiv ℝ P z 1 / 2 ∧
      (realWirtingerZ P z).im = -fderiv ℝ P z I / 2 :=
  ⟨realWirtingerZ_eq_fderiv P z, realWirtingerZ_re P z, realWirtingerZ_im P z⟩

/-- Recovery of the real directional derivative `DP(z) v = 2 * Re(v * P_z(z))`. -/
theorem fderiv_real_apply_eq_two_mul_re_mul_realWirtingerZ (P : ℂ → ℝ) (z v : ℂ) :
    fderiv ℝ P z v = 2 * (v * realWirtingerZ P z).re := by
  have h := congrArg re (fderiv_apply_eq_wirtingerZ_add_wirtingerBarZ (fun w ↦ (P w : ℂ)) z v)
  rw [TauCeti.fderiv_ofReal_comp_apply, ofReal_re, wirtingerZ_ofReal, wirtingerBarZ_ofReal,
    realWirtingerBarZ_eq_conj, ← map_mul, add_re, conj_re] at h
  linarith

/-- Germ congruence for `realWirtingerZ`. -/
theorem realWirtingerZ_congr_of_eventuallyEq {P Q : ℂ → ℝ} {z : ℂ} (h : P =ᶠ[𝓝 z] Q) :
    realWirtingerZ P z = realWirtingerZ Q z :=
  wirtingerZ_congr_of_eventuallyEq (h.fun_comp (fun r : ℝ ↦ (r : ℂ)))

/-- Germ congruence for `realWirtingerZZBar`. -/
theorem realWirtingerZZBar_congr_of_eventuallyEq {P Q : ℂ → ℝ} {z : ℂ} (h : P =ᶠ[𝓝 z] Q) :
    realWirtingerZZBar P z = realWirtingerZZBar Q z := by
  refine wirtingerBarZ_congr_of_eventuallyEq ?_
  obtain ⟨U, hUo, hU⟩ := Filter.eventuallyEq_iff_exists_mem.mp h
  obtain ⟨V, hUV, hVo, hzV⟩ := mem_nhds_iff.mp hUo
  exact Filter.eventuallyEq_of_mem (hVo.mem_nhds hzV) fun w hw ↦
    realWirtingerZ_congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hVo.mem_nhds hw) fun y hy ↦ hU (hUV hy))

/-- Agreement of `realWirtingerZZBar P` with `wirtingerBarZ g` on an open set when `P_z = g`. -/
theorem realWirtingerZZBar_eq_wirtingerBarZ_of_eqOn {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {P : ℂ → ℝ} {g : ℂ → ℂ} (h : ∀ w ∈ Ω, realWirtingerZ P w = g w) {z : ℂ} (hz : z ∈ Ω) :
    realWirtingerZZBar P z = wirtingerBarZ g z :=
  wirtingerBarZ_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) h)

@[simp] lemma realWirtingerZ_const (c : ℝ) (z : ℂ) : realWirtingerZ (fun _ ↦ c) z = 0 := by
  simp [realWirtingerZ_eq_fderiv]

@[simp] lemma realWirtingerZ_const_mul (c : ℝ) (P : ℂ → ℝ) (z : ℂ) :
    realWirtingerZ (fun w ↦ c * P w) z = (c : ℂ) * realWirtingerZ P z := by
  rw [← wirtingerZ_ofReal, ← wirtingerZ_ofReal]
  simpa only [ofReal_mul] using wirtingerZ_const_mul (c : ℂ) (fun w ↦ (P w : ℂ)) z

@[simp] lemma realWirtingerZ_mul_const (P : ℂ → ℝ) (c : ℝ) (z : ℂ) :
    realWirtingerZ (fun w ↦ P w * c) z = realWirtingerZ P z * (c : ℂ) := by
  simpa only [mul_comm c, mul_comm (c : ℂ)] using realWirtingerZ_const_mul c P z

@[simp] lemma realWirtingerZ_div_const (P : ℂ → ℝ) (c : ℝ) (z : ℂ) :
    realWirtingerZ (fun w ↦ P w / c) z = realWirtingerZ P z / (c : ℂ) := by
  simp only [div_eq_mul_inv, realWirtingerZ_mul_const, ofReal_inv]

@[simp] lemma realWirtingerZ_neg (P : ℂ → ℝ) (z : ℂ) :
    realWirtingerZ (fun w ↦ -P w) z = -realWirtingerZ P z := by
  simpa using realWirtingerZ_const_mul (-1) P z

@[simp, grind =] lemma realWirtingerZ_reCLM (z : ℂ) : realWirtingerZ re z = 1 / 2 := by
  change realWirtingerZ reCLM z = 1 / 2; rw [realWirtingerZ_eq_fderiv, reCLM.fderiv]; simp

@[simp, grind =] lemma realWirtingerZ_imCLM (z : ℂ) : realWirtingerZ im z = -I / 2 := by
  change realWirtingerZ imCLM z = -I / 2
  rw [realWirtingerZ_eq_fderiv, imCLM.fderiv]; simp [neg_div]

/-- Additivity of `realWirtingerZ` on real-differentiable functions. -/
theorem realWirtingerZ_add {P Q : ℂ → ℝ} {z : ℂ} (hP : DifferentiableAt ℝ P z)
    (hQ : DifferentiableAt ℝ Q z) :
    realWirtingerZ (fun w ↦ P w + Q w) z = realWirtingerZ P z + realWirtingerZ Q z := by
  rw [← wirtingerZ_ofReal]
  simpa only [ofReal_add, wirtingerZ_ofReal] using wirtingerZ_add hP.ofReal_comp hQ.ofReal_comp

/-- Subtraction rule for `realWirtingerZ` on real-differentiable functions. -/
theorem realWirtingerZ_sub {P Q : ℂ → ℝ} {z : ℂ} (hP : DifferentiableAt ℝ P z)
    (hQ : DifferentiableAt ℝ Q z) :
    realWirtingerZ (fun w ↦ P w - Q w) z = realWirtingerZ P z - realWirtingerZ Q z := by
  rw [← wirtingerZ_ofReal]
  simpa only [ofReal_sub, wirtingerZ_ofReal] using wirtingerZ_sub hP.ofReal_comp hQ.ofReal_comp

/-- Leibniz product rule for `realWirtingerZ`. -/
theorem realWirtingerZ_mul {P Q : ℂ → ℝ} {z : ℂ} (hP : DifferentiableAt ℝ P z)
    (hQ : DifferentiableAt ℝ Q z) :
    realWirtingerZ (fun w ↦ P w * Q w) z =
      realWirtingerZ P z * (Q z : ℂ) + (P z : ℂ) * realWirtingerZ Q z := by
  rw [← wirtingerZ_ofReal]
  simpa only [ofReal_mul, wirtingerZ_ofReal] using wirtingerZ_mul hP.ofReal_comp hQ.ofReal_comp

/-- Holomorphic pre-composition rule for `realWirtingerZ`. -/
theorem realWirtingerZ_comp_holomorphic {f : ℂ → ℂ} {M : ℂ → ℝ} {z : ℂ}
    (hM : DifferentiableAt ℝ M (f z)) (hf : DifferentiableAt ℂ f z) :
    realWirtingerZ (M ∘ f) z = realWirtingerZ M (f z) * deriv f z := by
  change wirtingerZ ((fun w ↦ (M w : ℂ)) ∘ f) z = realWirtingerZ M (f z) * deriv f z
  rw [wirtingerZ_comp hM.ofReal_comp (hf.restrictScalars ℝ),
    wirtingerZ_eq_deriv_of_differentiableAt hf,
    wirtingerBarZ_eq_zero_of_differentiableAt hf, map_zero, mul_zero, add_zero, wirtingerZ_ofReal]

/-- Antiholomorphic Wirtinger derivative of `w ↦ f w * realWirtingerZ P w` for holomorphic `f`. -/
theorem wirtingerBarZ_mul_realWirtingerZ_of_differentiableAt {f : ℂ → ℂ} {P : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hP : DifferentiableAt ℝ (realWirtingerZ P) z) :
    wirtingerBarZ (fun w ↦ f w * realWirtingerZ P w) z = f z * realWirtingerZZBar P z := by
  rw [wirtingerBarZ_mul (hf.restrictScalars ℝ) hP, wirtingerBarZ_eq_zero_of_differentiableAt hf,
    zero_mul, zero_add, wirtingerBarZ_realWirtingerZ]

@[simp] lemma realWirtingerZZBar_const (c : ℝ) (z : ℂ) :
    realWirtingerZZBar (fun _ ↦ c) z = 0 := by
  rw [← wirtingerBarZ_realWirtingerZ, funext (realWirtingerZ_const c), wirtingerBarZ_const]

@[simp] lemma realWirtingerZZBar_const_mul (c : ℝ) (P : ℂ → ℝ) (z : ℂ) :
    realWirtingerZZBar (fun w ↦ c * P w) z = (c : ℂ) * realWirtingerZZBar P z := by
  rw [← wirtingerBarZ_realWirtingerZ, funext (realWirtingerZ_const_mul c P),
    wirtingerBarZ_const_mul, wirtingerBarZ_realWirtingerZ]

@[simp] lemma realWirtingerZZBar_mul_const (P : ℂ → ℝ) (c : ℝ) (z : ℂ) :
    realWirtingerZZBar (fun w ↦ P w * c) z = realWirtingerZZBar P z * (c : ℂ) := by
  simpa only [mul_comm c, mul_comm (c : ℂ)] using realWirtingerZZBar_const_mul c P z

@[simp] lemma realWirtingerZZBar_div_const (P : ℂ → ℝ) (c : ℝ) (z : ℂ) :
    realWirtingerZZBar (fun w ↦ P w / c) z = realWirtingerZZBar P z / (c : ℂ) := by
  simp only [div_eq_mul_inv, realWirtingerZZBar_mul_const, ofReal_inv]

@[simp] lemma realWirtingerZZBar_neg (P : ℂ → ℝ) (z : ℂ) :
    realWirtingerZZBar (fun w ↦ -P w) z = -realWirtingerZZBar P z := by
  simpa using realWirtingerZZBar_const_mul (-1) P z

/-- Smoothness loss by one order for `realWirtingerZ` at a `C^n` point. -/
theorem contDiffAt_realWirtingerZ {P : ℂ → ℝ} {z : ℂ} {m n : WithTop ℕ∞}
    (hP : ContDiffAt ℝ n P z) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (realWirtingerZ P) z :=
  contDiffAt_wirtingerZ (ofRealCLM.contDiff.contDiffAt.comp z hP) hmn

/-- Smoothness loss by one order for `realWirtingerZ` on an open set. -/
theorem contDiffOn_realWirtingerZ_of_isOpen {Ω : Set ℂ} (hΩ : IsOpen Ω) {P : ℂ → ℝ}
    {m n : WithTop ℕ∞} (hP : ContDiffOn ℝ n P Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (realWirtingerZ P) Ω :=
  fun _ hz ↦ (contDiffAt_realWirtingerZ (hP.contDiffAt (hΩ.mem_nhds hz)) hmn).contDiffWithinAt

/-- For a `C^2` real function `P` on an open set `Ω ⊆ ℂ`, `realWirtingerZ P` is `C^1` on `Ω`. -/
theorem contDiffOn_realWirtingerZ {Ω : Set ℂ} (hΩ : IsOpen Ω) {P : ℂ → ℝ}
    (hP : ContDiffOn ℝ 2 P Ω) : ContDiffOn ℝ 1 (realWirtingerZ P) Ω :=
  contDiffOn_realWirtingerZ_of_isOpen hΩ hP (by norm_num)

/-- Identification of `realWirtingerZZBar P z` with `TauCeti.leviForm P z 1 1`. -/
theorem realWirtingerZZBar_eq_leviForm {P : ℂ → ℝ} {z : ℂ} (hP : ContDiffAt ℝ 2 P z) :
    realWirtingerZZBar P z = TauCeti.leviForm P z 1 1 :=
  TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hP 1 1

/-- Symmetry of mixed Wirtinger derivatives `(P_{\bar z})_z = P_{z\bar z}` for `C^2` real `P`. -/
theorem wirtingerZ_realWirtingerBarZ_eq_realWirtingerZZBar {P : ℂ → ℝ} {z : ℂ}
    (hP : ContDiffAt ℝ 2 P z) : wirtingerZ (realWirtingerBarZ P) z = realWirtingerZZBar P z :=
  (TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hP 1 1).trans
    (realWirtingerZZBar_eq_leviForm hP).symm

/-- Reality `(P_{z\bar z}).im = 0` of `realWirtingerZZBar` for a `C^2` real function. -/
theorem realWirtingerZZBar_im_eq_zero {P : ℂ → ℝ} {z : ℂ} (hP : ContDiffAt ℝ 2 P z) :
    (realWirtingerZZBar P z).im = 0 := by
  rw [realWirtingerZZBar_eq_leviForm hP, TauCeti.leviForm_apply_self hP, ofReal_im]

/-- Self-conjugacy `conj (P_{z\bar z}) = P_{z\bar z}` for a `C^2` real function `P`. -/
theorem conj_realWirtingerZZBar {P : ℂ → ℝ} {z : ℂ} (hP : ContDiffAt ℝ 2 P z) :
    conj (realWirtingerZZBar P z) = realWirtingerZZBar P z :=
  conj_eq_iff_im.mpr (realWirtingerZZBar_im_eq_zero hP)

/-- Additivity of `realWirtingerZZBar` at a `C^2` point. -/
theorem realWirtingerZZBar_add {P Q : ℂ → ℝ} {z : ℂ} (hP : ContDiffAt ℝ 2 P z)
    (hQ : ContDiffAt ℝ 2 Q z) :
    realWirtingerZZBar (fun w ↦ P w + Q w) z =
      realWirtingerZZBar P z + realWirtingerZZBar Q z := by
  have hsum : ContDiffAt ℝ 2 (P + Q) z := hP.add hQ
  change realWirtingerZZBar (P + Q) z = _
  rw [realWirtingerZZBar_eq_leviForm hsum, TauCeti.leviForm_add hP hQ,
    realWirtingerZZBar_eq_leviForm hP, realWirtingerZZBar_eq_leviForm hQ]; rfl

/-- Subtraction rule for `realWirtingerZZBar` at a `C^2` point. -/
theorem realWirtingerZZBar_sub {P Q : ℂ → ℝ} {z : ℂ} (hP : ContDiffAt ℝ 2 P z)
    (hQ : ContDiffAt ℝ 2 Q z) :
    realWirtingerZZBar (fun w ↦ P w - Q w) z =
      realWirtingerZZBar P z - realWirtingerZZBar Q z := by
  simpa only [sub_eq_add_neg, realWirtingerZZBar_neg] using realWirtingerZZBar_add hP hQ.neg

/-- Real Laplacian identity `4 (P_{z\bar z}).re = P_{uu} + P_{vv}` for `C^2` real `P : ℂ → ℝ`. -/
theorem four_mul_realWirtingerZZBar_re {P : ℂ → ℝ} {z : ℂ} (hP : ContDiffAt ℝ 2 P z) :
    4 * (realWirtingerZZBar P z).re =
      fderiv ℝ (fun w ↦ fderiv ℝ P w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ P w I) z I := by
  have h1 := (hP.hasFDerivAt_fderiv_apply le_rfl (1 : ℂ)).fderiv
  have hI := (hP.hasFDerivAt_fderiv_apply le_rfl (I : ℂ)).fderiv
  rw [realWirtingerZZBar_eq_leviForm hP, TauCeti.re_leviForm_apply, h1, hI]
  simp only [ContinuousLinearMap.flip_apply, smul_eq_mul, mul_one]; ring

/-- Complexified Laplacian identity `4 P_{z\bar z} = P_{uu} + P_{vv}` for `C^2` real `P`. -/
theorem four_mul_realWirtingerZZBar {P : ℂ → ℝ} {z : ℂ} (hP : ContDiffAt ℝ 2 P z) :
    4 * realWirtingerZZBar P z =
      ((fderiv ℝ (fun w ↦ fderiv ℝ P w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ P w I) z I : ℝ) : ℂ) := by
  apply ext <;> simp [four_mul_realWirtingerZZBar_re hP, realWirtingerZZBar_im_eq_zero hP]

end RealWirtingerAPI

/-! ### 4. Uniqueness up to Constants, Global Poincaré Integration, and Sharpness -/

section PoincareIntegration

/-- Two real-differentiable functions `P, Q : ℂ → ℝ` on a preconnected open set `Ω ⊆ ℂ` with the
same holomorphic Wirtinger derivative `P_z = Q_z` on `Ω` differ by an additive real constant. -/
theorem eq_add_const_of_realWirtingerZ_eq {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {P Q : ℂ → ℝ} (hP : DifferentiableOn ℝ P Ω) (hQ : DifferentiableOn ℝ Q Ω)
    (hPQ : ∀ z ∈ Ω, realWirtingerZ P z = realWirtingerZ Q z) :
    ∃ c : ℝ, ∀ z ∈ Ω, P z = Q z + c := by
  refine hΩo.exists_eq_add_of_fderiv_eq hΩc hP hQ fun z hz ↦ ?_
  ext v
  rw [fderiv_real_apply_eq_two_mul_re_mul_realWirtingerZ,
    fderiv_real_apply_eq_two_mul_re_mul_realWirtingerZ, hPQ z hz]

/-- Indexed-family uniqueness up to an additive constant vector on a preconnected open `Ω ⊆ ℂ`. -/
theorem eq_add_const_pi_of_realWirtingerZ_eq {ι : Type*} {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω) {X Y : ℂ → ι → ℝ}
    (hX : DifferentiableOn ℝ X Ω) (hY : DifferentiableOn ℝ Y Ω)
    (hXY : ∀ z ∈ Ω, ∀ i, realWirtingerZ (fun w ↦ X w i) z = realWirtingerZ (fun w ↦ Y w i) z) :
    ∃ c : ι → ℝ, ∀ z ∈ Ω, X z = Y z + c := by
  have hcoord : ∀ i : ι, ∃ ci : ℝ, ∀ z ∈ Ω, X z i = Y z i + ci := fun i ↦
    eq_add_const_of_realWirtingerZ_eq hΩo hΩc (differentiableOn_pi.mp hX i)
      (differentiableOn_pi.mp hY i) (fun z hz ↦ hXY z hz i)
  choose c hc using hcoord
  exact ⟨c, fun z hz ↦ funext fun i ↦ hc i z hz⟩

private noncomputable def wirtingerOneFormCLM : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ ((2 : ℝ) • reCLM)).comp (ContinuousLinearMap.mul ℝ ℂ)

private lemma wirtingerOneFormCLM_apply (w v : ℂ) :
    wirtingerOneFormCLM w v = 2 * (w * v).re := rfl

private lemma exists_contDiffOn_realWirtingerZ_eq_of_convex {s : Set ℂ} (hs : Convex ℝ s)
    (hso : IsOpen s) {E : ℂ → ℂ} (hE : ContDiffOn ℝ 1 E s)
    (hreal : ∀ z ∈ s, (wirtingerBarZ E z).im = 0) :
    ∃ M : ℂ → ℝ, ContDiffOn ℝ 2 M s ∧ ∀ z ∈ s, realWirtingerZ M z = E z := by
  let ω : ℂ → ℂ →L[ℝ] ℝ := fun z ↦ wirtingerOneFormCLM (E z)
  have hω : ContDiffOn ℝ 1 ω s := wirtingerOneFormCLM.contDiff.comp_contDiffOn hE
  have hsymm : ∀ z ∈ s, ∀ x y : ℂ, fderiv ℝ ω z x y = fderiv ℝ ω z y x := by
    intro z hz x y
    have hEz : DifferentiableAt ℝ E z :=
      (hE.differentiableOn one_ne_zero).differentiableAt (hso.mem_nhds hz)
    have hd : fderiv ℝ ω z = wirtingerOneFormCLM.comp (fderiv ℝ E z) :=
      (wirtingerOneFormCLM.hasFDerivAt.comp z hEz.hasFDerivAt).fderiv
    have hb : wirtingerBarZ E z = ((wirtingerBarZ E z).re : ℂ) :=
      ext rfl (by simpa using hreal z hz)
    rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      wirtingerOneFormCLM_apply, wirtingerOneFormCLM_apply,
      fderiv_apply_eq_wirtingerZ_add_wirtingerBarZ E z x,
      fderiv_apply_eq_wirtingerZ_add_wirtingerBarZ E z y, hb]
    simp only [add_mul, add_re, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]; ring
  obtain ⟨M, hM⟩ := hs.exists_forall_hasFDerivAt_of_fderiv_symmetric hso
    (hω.differentiableOn one_ne_zero) hsymm
  have hM_smooth : ContDiffOn ℝ 2 M s := fun z hz ↦
    (contDiffAt_succ_iff_hasFDerivAt.mpr ⟨ω, ⟨s, hso.mem_nhds hz, fun w hw ↦ hM w hw⟩,
      hω.contDiffAt (hso.mem_nhds hz)⟩).contDiffWithinAt
  refine ⟨M, hM_smooth, fun z hz ↦ ?_⟩
  have hfM : fderiv ℝ M z = ω z := (hM z hz).fderiv
  apply ext <;> [rw [realWirtingerZ_re, hfM]; rw [realWirtingerZ_im, hfM]] <;>
    simp [ω, wirtingerOneFormCLM_apply]

/-- **Poincaré's Lemma for the holomorphic Wirtinger operator on simply connected domains.**
For every simply connected open set `Ω ⊆ ℂ` and `C^1` function `E : ℂ → ℂ` on `Ω` with
`(wirtingerBarZ E).im = 0` on `Ω`, there exists a `C^2` potential `M : ℂ → ℝ` on `Ω` satisfying
`realWirtingerZ M = E` and `realWirtingerZZBar M = wirtingerBarZ E` throughout `Ω`. -/
theorem exists_contDiffOn_realWirtingerZ_eq {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {E : ℂ → ℂ} (hE : ContDiffOn ℝ 1 E Ω)
    (hreal : ∀ z ∈ Ω, (wirtingerBarZ E z).im = 0) :
    ∃ M : ℂ → ℝ, ContDiffOn ℝ 2 M Ω ∧
      ∀ z ∈ Ω, realWirtingerZ M z = E z ∧ realWirtingerZZBar M z = wirtingerBarZ E z := by
  suffices hmain : ∃ M : ℂ → ℝ, ContDiffOn ℝ 2 M Ω ∧ ∀ z ∈ Ω, realWirtingerZ M z = E z by
    obtain ⟨M, hM, hME⟩ := hmain
    exact ⟨M, hM, fun z hz ↦ ⟨hME z hz, realWirtingerZZBar_eq_wirtingerBarZ_of_eqOn hΩo hME hz⟩⟩
  by_cases hΩu : Ω = Set.univ
  · subst hΩu
    exact exists_contDiffOn_realWirtingerZ_eq_of_convex convex_univ isOpen_univ hE hreal
  obtain ⟨f, hbij, hf, hψ, hleft, -⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hΩo hΩs hΩu
  let B : Set ℂ := Metric.ball (0 : ℂ) 1
  let ψ : ℂ → ℂ := Function.invFunOn f Ω
  have hBo : IsOpen B := Metric.isOpen_ball
  have hleftψ : ∀ z ∈ Ω, ψ (f z) = z := fun z hz ↦ hleft hz
  have hψ_maps : MapsTo ψ B Ω := fun w hw ↦ by
    obtain ⟨z, hz, hzw⟩ := hbij.surjOn hw; rw [← hzw, hleftψ z hz]; exact hz
  have hψ3 : ContDiffOn ℂ (2 + 1) ψ B := hψ.contDiffOn hBo
  have hψ_R : ContDiffOn ℝ 1 ψ B := (hψ3.of_le (by norm_num)).restrict_scalars ℝ
  have hderivψ_C : ContDiffOn ℂ 2 (deriv ψ) B :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hBo).mp hψ3).2.2
  have hderivψ_holo : DifferentiableOn ℂ (deriv ψ) B := hderivψ_C.differentiableOn (by norm_num)
  let E₁ : ℂ → ℂ := fun w ↦ deriv ψ w * E (ψ w)
  have hE₁ : ContDiffOn ℝ 1 E₁ B :=
    ((hderivψ_C.of_le (by norm_num)).restrict_scalars ℝ).mul (hE.comp hψ_R hψ_maps)
  have hE₁_real : ∀ w ∈ B, (wirtingerBarZ E₁ w).im = 0 := fun w hw ↦ by
    have hψw : DifferentiableAt ℂ ψ w := hψ.differentiableAt (hBo.mem_nhds hw)
    have hdψw : DifferentiableAt ℂ (deriv ψ) w := hderivψ_holo.differentiableAt (hBo.mem_nhds hw)
    have hEw : DifferentiableAt ℝ E (ψ w) :=
      (hE.differentiableOn one_ne_zero).differentiableAt (hΩo.mem_nhds (hψ_maps hw))
    have hcomp : wirtingerBarZ (E ∘ ψ) w = wirtingerBarZ E (ψ w) * conj (deriv ψ w) := by
      rw [wirtingerBarZ_comp hEw (hψw.restrictScalars ℝ),
        wirtingerBarZ_eq_zero_of_differentiableAt hψw,
        wirtingerZ_eq_deriv_of_differentiableAt hψw, mul_zero, zero_add]
    have hbar : wirtingerBarZ E₁ w = (normSq (deriv ψ w) : ℂ) * wirtingerBarZ E (ψ w) := by
      change wirtingerBarZ (fun y ↦ deriv ψ y * (E ∘ ψ) y) w = _
      rw [wirtingerBarZ_mul (hdψw.restrictScalars ℝ) (hEw.comp w (hψw.restrictScalars ℝ)),
        wirtingerBarZ_eq_zero_of_differentiableAt hdψw, zero_mul, zero_add, hcomp, ← mul_conj]
      ring
    rw [hbar, mul_im, ofReal_re, ofReal_im, hreal (ψ w) (hψ_maps hw)]; ring
  obtain ⟨M₁, hM₁, hM₁E₁⟩ :=
    exists_contDiffOn_realWirtingerZ_eq_of_convex (convex_ball 0 1) hBo hE₁ hE₁_real
  refine ⟨M₁ ∘ f, hM₁.comp ((hf.contDiffOn (n := 2) hΩo).restrict_scalars ℝ) hbij.mapsTo,
    fun z hz ↦ ?_⟩
  have hfz : DifferentiableAt ℂ f z := hf.differentiableAt (hΩo.mem_nhds hz)
  have hψfz : DifferentiableAt ℂ ψ (f z) := hψ.differentiableAt (hBo.mem_nhds (hbij.mapsTo hz))
  have hM₁fz : DifferentiableAt ℝ M₁ (f z) :=
    (hM₁.differentiableOn (by norm_num)).differentiableAt (hBo.mem_nhds (hbij.mapsTo hz))
  have hleft_ev : ψ ∘ f =ᶠ[𝓝 z] id := Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) hleftψ
  have hinv_deriv : deriv ψ (f z) * deriv f z = 1 := by
    rw [← deriv_comp z hψfz hfz, hleft_ev.deriv_eq, deriv_id]
  rw [realWirtingerZ_comp_holomorphic hM₁fz hfz, hM₁E₁ (f z) (hbij.mapsTo hz)]
  dsimp only [E₁]; rw [hleftψ z hz]; linear_combination E z * hinv_deriv

/-- **Coordinatewise planar Poincaré integration for finite families.**
For every simply connected open set `Ω ⊆ ℂ` and `C^1` family `E : ℂ → ι → ℂ` (`[Fintype ι]`) on
`Ω` with coordinatewise real-valued `wirtingerBarZ`, there exists a `C^2` map `X : ℂ → ι → ℝ` on
`Ω` solving `(X_i)_z = E_i` and `(X_i)_{z\bar z} = (E_i)_{\bar z}` on `Ω`. -/
theorem exists_contDiffOn_pi_realWirtingerZ_eq {ι : Type*} [Fintype ι] {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω) {E : ℂ → ι → ℂ} (hE : ContDiffOn ℝ 1 E Ω)
    (hreal : ∀ z ∈ Ω, ∀ i, (wirtingerBarZ (fun w ↦ E w i) z).im = 0) :
    ∃ X : ℂ → ι → ℝ, ContDiffOn ℝ 2 X Ω ∧
      ∀ z ∈ Ω, ∀ i, realWirtingerZ (fun w ↦ X w i) z = E z i ∧
        realWirtingerZZBar (fun w ↦ X w i) z = wirtingerBarZ (fun w ↦ E w i) z := by
  have hcoord : ∀ i : ι, ∃ M : ℂ → ℝ, ContDiffOn ℝ 2 M Ω ∧
      ∀ z ∈ Ω, realWirtingerZ M z = E z i ∧
        realWirtingerZZBar M z = wirtingerBarZ (fun w ↦ E w i) z := fun i ↦
    exists_contDiffOn_realWirtingerZ_eq hΩo hΩs (contDiffOn_pi.mp hE i) (fun z hz ↦ hreal z hz i)
  choose M hM hME using hcoord
  exact ⟨fun z i ↦ M i z, contDiffOn_pi.mpr hM, fun z hz i ↦ hME i z hz⟩

/-- Quadratic potential evaluation: `(|z|^2)_z = conj z` and `(|z|^2)_{z\bar z} = 1`. -/
theorem realWirtingerZZBar_normSq (z : ℂ) :
    realWirtingerZ normSq z = conj z ∧ realWirtingerZZBar normSq z = 1 := by
  have hns : ∀ w : ℂ, realWirtingerZ normSq w = conj w := fun w ↦ by
    rw [← wirtingerZ_ofReal]
    have hfun : (fun y : ℂ ↦ (normSq y : ℂ)) = fun y ↦ y * conj y :=
      funext fun y ↦ (mul_conj y).symm
    have hmul := wirtingerZ_mul (f := fun y ↦ y) (g := fun y ↦ conj y) (z := w)
      differentiableAt_id conjCLE.differentiableAt
    rw [hfun, hmul, wirtingerZ_id, wirtingerZ_conj, wirtingerBarZ_id, map_zero, mul_zero,
      one_mul, add_zero]
  refine ⟨hns z, ?_⟩
  rw [← wirtingerBarZ_realWirtingerZ, funext hns, wirtingerBarZ_conj, wirtingerZ_id, map_one]

/-- Holomorphicity witness on `ℂ \ {0}`: `wirtingerBarZ (z ↦ I / (2 * z)) = 0` for `z ≠ 0`. -/
theorem wirtingerBarZ_I_div_two_mul {z : ℂ} (hz : z ≠ 0) :
    wirtingerBarZ (fun w : ℂ ↦ I / (2 * w)) z = 0 :=
  wirtingerBarZ_eq_zero_of_differentiableAt
    ((differentiableAt_const I).div (differentiableAt_id.const_mul 2)
      (mul_ne_zero two_ne_zero hz))

/-- **Topological obstruction on `ℂ \ {0}` (sharpness of `IsSimplyConnected Ω`).**
Although `z ↦ I / (2 * z)` is smooth on `ℂ \ {0}` with `wirtingerBarZ = 0` on `ℂ \ {0}`, no
real-differentiable function `M : ℂ → ℝ` on `ℂ \ {0}` satisfies `M_z(z) = I / (2 * z)` on
`ℂ \ {0}`. -/
theorem not_exists_realWirtingerZ_eq_I_div_two_mul_on_compl_singleton_zero :
    ¬ ∃ M : ℂ → ℝ, DifferentiableOn ℝ M ({0}ᶜ) ∧
      ∀ z ∈ ({0}ᶜ : Set ℂ), realWirtingerZ M z = I / (2 * z) := by
  rintro ⟨M, hM, hME⟩
  let γ : ℝ → ℂ := fun t ↦ exp (I * (t : ℂ))
  let φ : ℝ → ℝ := fun t ↦ M (γ t) + t
  have hφ : ∀ t : ℝ, HasDerivAt φ 0 t := fun t ↦ by
    have hγ0 : γ t ≠ 0 := exp_ne_zero _
    have ht : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
    have hγ : HasDerivAt γ (exp (I * (t : ℂ)) * I) t := by
      simpa only [mul_one] using (ht.const_mul I).cexp
    have hcomp : HasDerivAt (fun x ↦ M (γ x)) (fderiv ℝ M (γ t) (γ t * I)) t :=
      (hM.differentiableAt (isOpen_compl_singleton.mem_nhds hγ0)).hasFDerivAt.comp_hasDerivAt t hγ
    have hval : fderiv ℝ M (γ t) (γ t * I) = -1 := by
      rw [fderiv_real_apply_eq_two_mul_re_mul_realWirtingerZ, hME (γ t) hγ0]
      have hprod : γ t * I * (I / (2 * γ t)) = (-1 / 2 : ℂ) := by
        calc γ t * I * (I / (2 * γ t)) = I * I / 2 := by field_simp [hγ0]
          _ = (-1 / 2 : ℂ) := by rw [I_mul_I]
      rw [hprod]; norm_num
    rw [hval] at hcomp
    have h0 : (-1 : ℝ) + 1 = 0 := by norm_num
    exact h0 ▸ hcomp.add (hasDerivAt_id t)
  have hconst : φ (2 * Real.pi) = φ 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hφ t).differentiableAt) (fun t ↦ (hφ t).deriv)
      (2 * Real.pi) 0
  have hγ2pi : γ (2 * Real.pi) = 1 := by
    dsimp only [γ]; rw [mul_comm I]; push_cast; exact exp_two_pi_mul_I
  have hγ0 : γ 0 = 1 := by simp [γ]
  dsimp only [φ] at hconst; rw [hγ2pi, hγ0, add_zero] at hconst; linarith [Real.pi_pos]

end PoincareIntegration

end Complex
