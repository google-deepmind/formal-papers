module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex Polyhedral Traces, Green's Identity, and Impedance Helmholtz Forms
Complex-valued differential operators, boundary traces, Green's first identity, and the interior
impedance Helmholtz sesquilinear form on bounded open convex polyhedra in finite-dimensional real
Hilbert spaces.

## Main declarations
* `Helmholtz.planeWave`, `Helmholtz.complexGradInner`, `Helmholtz.complexNormalDeriv`,
  `Helmholtz.impedanceTrace`, `Helmholtz.complexLaplacian`, `Helmholtz.complexLaplacian_planeWave`,
  `Helmholtz.polyhedronOutwardNormal`, `Helmholtz.norm_polyhedronOutwardNormal_ae_eq_one`,
  `Helmholtz.setIntegral_openPolyhedron_complex_green_first`,
  `Helmholtz.setIntegral_openPolyhedron_complex_green_first_frontier`.
* `Helmholtz.sobolevComplexGradInner`, `Helmholtz.helmholtzWeightedH1Inner`,
  `TauCeti.W12Complex.polyhedronFrontierTrace`, `TauCeti.W12Complex.polyhedronFacetTrace`,
  `Helmholtz.mem_w12ZeroSubmodule_iff_polyhedronFrontierTrace_eq_zero`,
  `Helmholtz.helmholtzImpedanceForm`, `Helmholtz.garding_helmholtzImpedanceForm`,
  `Helmholtz.im_helmholtzImpedanceForm_self`.
* `TauCeti.W12Complex.ofContDiff`, `Helmholtz.helmholtzImpedanceForm_ofContDiff_left`,
  `Helmholtz.helmholtzImpedanceForm_eq_of_pde`,
  `Helmholtz.helmholtz_residual_eq_neg_helmholtzImpedanceForm`,
  `Helmholtz.exists_planeWave_helmholtzImpedanceForm_unitSquare`.

## References

* Shihua Gong, Martin J. Gander, Ivan G. Graham, Euan A. Spence, *A variational interpretation
  of Restricted Additive Schwarz with impedance transmission condition for the Helmholtz
  problem*, arXiv:2103.11379 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set
  TestFunction TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Helmholtz
open TauCeti
/-! ### 1. Complex classical gradient pairing, Laplacian, normal derivative, and plane waves -/
section PlaneWaveBasic
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- Plane wave `x ↦ exp(i ⟪x, ξ⟫_ℝ)` with wavevector `ξ ∈ F`. -/
@[expose] def planeWave (ξ : F) (x : F) : ℂ := Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))
theorem planeWave_def (ξ : F) (x : F) :
    planeWave ξ x = Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) := rfl
@[simp] theorem planeWave_zero_left (x : F) : planeWave (0 : F) x = 1 := by simp [planeWave_def]
@[simp] theorem planeWave_zero_right (ξ : F) : planeWave ξ (0 : F) = 1 := by simp [planeWave_def]
@[simp] theorem norm_planeWave (ξ : F) (x : F) : ‖planeWave ξ x‖ = 1 := by
  rw [planeWave_def, mul_comm, Complex.norm_exp_ofReal_mul_I]
/-- Every plane wave is smooth (`C^∞`) on `F`. -/
theorem contDiff_planeWave {n : WithTop ℕ∞} (ξ : F) : ContDiff ℝ n (planeWave ξ) :=
  Complex.contDiff_exp.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)))
private lemma planeWave_re_eq (ξ : F) :
    (fun y : F ↦ (planeWave ξ y).re) = fun y ↦ Real.cos ⟪y, ξ⟫_ℝ := by
  ext y; rw [planeWave_def, mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
private lemma planeWave_im_eq (ξ : F) :
    (fun y : F ↦ (planeWave ξ y).im) = fun y ↦ Real.sin ⟪y, ξ⟫_ℝ := by
  ext y; rw [planeWave_def, mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
end PlaneWaveBasic
section ComplexClassicalCalculus
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
/-- Complex gradient sesquilinear pairing `∇u(x) · conj(∇v(x))` at `x ∈ F` for `u v : F → ℂ`. -/
@[expose] def complexGradInner (u v : F → ℂ) (x : F) : ℂ :=
  ((⟪∇ (fun y ↦ (u y).re) x, ∇ (fun y ↦ (v y).re) x⟫_ℝ +
      ⟪∇ (fun y ↦ (u y).im) x, ∇ (fun y ↦ (v y).im) x⟫_ℝ : ℝ) : ℂ) +
    Complex.I * ((⟪∇ (fun y ↦ (u y).im) x, ∇ (fun y ↦ (v y).re) x⟫_ℝ -
        ⟪∇ (fun y ↦ (u y).re) x, ∇ (fun y ↦ (v y).im) x⟫_ℝ : ℝ) : ℂ)
theorem complexGradInner_def (u v : F → ℂ) (x : F) :
    complexGradInner u v x = ((⟪∇ (fun y ↦ (u y).re) x, ∇ (fun y ↦ (v y).re) x⟫_ℝ +
          ⟪∇ (fun y ↦ (u y).im) x, ∇ (fun y ↦ (v y).im) x⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((⟪∇ (fun y ↦ (u y).im) x, ∇ (fun y ↦ (v y).re) x⟫_ℝ -
            ⟪∇ (fun y ↦ (u y).re) x, ∇ (fun y ↦ (v y).im) x⟫_ℝ : ℝ) : ℂ) := rfl
@[simp, grind =] theorem complexGradInner_re (u v : F → ℂ) (x : F) :
    (complexGradInner u v x).re = ⟪∇ (fun y ↦ (u y).re) x, ∇ (fun y ↦ (v y).re) x⟫_ℝ +
      ⟪∇ (fun y ↦ (u y).im) x, ∇ (fun y ↦ (v y).im) x⟫_ℝ := by
  simp only [complexGradInner_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
@[simp, grind =] theorem complexGradInner_im (u v : F → ℂ) (x : F) :
    (complexGradInner u v x).im = ⟪∇ (fun y ↦ (u y).im) x, ∇ (fun y ↦ (v y).re) x⟫_ℝ -
      ⟪∇ (fun y ↦ (u y).re) x, ∇ (fun y ↦ (v y).im) x⟫_ℝ := by
  simp only [complexGradInner_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
@[simp] theorem complexGradInner_self (u : F → ℂ) (x : F) :
    complexGradInner u u x =
      ((‖∇ (fun y ↦ (u y).re) x‖ ^ 2 + ‖∇ (fun y ↦ (u y).im) x‖ ^ 2 : ℝ) : ℂ) :=
  Complex.ext (by rw [complexGradInner_re, Complex.ofReal_re, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq])
    (by rw [complexGradInner_im, Complex.ofReal_im, real_inner_comm, sub_self])
/-- Conjugate symmetry of `complexGradInner`. -/
theorem complexGradInner_conj_symm (u v : F → ℂ) (x : F) :
    starRingEnd ℂ (complexGradInner v u x) = complexGradInner u v x := by
  apply Complex.ext
  · simp only [Complex.conj_re, complexGradInner_re]
    rw [real_inner_comm (∇ (fun y ↦ (v y).re) x), real_inner_comm (∇ (fun y ↦ (v y).im) x)]
  · simp only [Complex.conj_im, complexGradInner_im]
    rw [real_inner_comm (∇ (fun y ↦ (v y).im) x), real_inner_comm (∇ (fun y ↦ (v y).re) x)]; ring
@[simp] theorem complexGradInner_ofReal (f g : F → ℝ) (x : F) :
    complexGradInner (fun y ↦ (f y : ℂ)) (fun y ↦ (g y : ℂ)) x = (⟪∇ f x, ∇ g x⟫_ℝ : ℂ) := by
  apply Complex.ext <;> simp only [complexGradInner_re, complexGradInner_im, Complex.ofReal_re,
    Complex.ofReal_im, gradient_fun_const, inner_zero_left, inner_zero_right, add_zero, sub_zero]
@[simp] theorem complexGradInner_const_left (c : ℂ) (v : F → ℂ) (x : F) :
    complexGradInner (fun _ ↦ c) v x = 0 := by
  apply Complex.ext <;> simp only [complexGradInner_re, complexGradInner_im, Complex.zero_re,
    Complex.zero_im, gradient_fun_const, inner_zero_left, add_zero, sub_zero]
@[simp] theorem complexGradInner_const_right (u : F → ℂ) (c : ℂ) (x : F) :
    complexGradInner u (fun _ ↦ c) x = 0 := by
  apply Complex.ext <;> simp only [complexGradInner_re, complexGradInner_im, Complex.zero_re,
    Complex.zero_im, gradient_fun_const, inner_zero_right, add_zero, sub_zero]
private lemma gradient_re_im_smul {u : F → ℂ} {x : F} (hu : DifferentiableAt ℝ u x) (c : ℂ) :
    ∇ (fun y ↦ ((c • u) y).re) x = c.re • ∇ (fun y ↦ (u y).re) x - c.im • ∇ (fun y ↦ (u y).im) x ∧
      ∇ (fun y ↦ ((c • u) y).im) x =
        c.im • ∇ (fun y ↦ (u y).re) x + c.re • ∇ (fun y ↦ (u y).im) x := by
  have hre : DifferentiableAt ℝ (fun y ↦ (u y).re) x := Complex.reCLM.differentiableAt.comp x hu
  have him : DifferentiableAt ℝ (fun y ↦ (u y).im) x := Complex.imCLM.differentiableAt.comp x hu
  refine ⟨?_, ?_⟩
  · rw [show (fun y ↦ ((c • u) y).re) = (c.re • fun y ↦ (u y).re) - c.im • fun y ↦ (u y).im by
        ext y; simp, gradient_sub (hre.const_smul c.re) (him.const_smul c.im),
      gradient_const_smul, gradient_const_smul, RCLike.conj_to_real, RCLike.conj_to_real]
  · rw [show (fun y ↦ ((c • u) y).im) = (c.im • fun y ↦ (u y).re) + c.re • fun y ↦ (u y).im by
        ext y; simp; ring, gradient_add (hre.const_smul c.im) (him.const_smul c.re),
      gradient_const_smul, gradient_const_smul, RCLike.conj_to_real, RCLike.conj_to_real]
/-- Additivity of `complexGradInner` in its first argument for differentiable functions. -/
theorem complexGradInner_add_left {u₁ u₂ : F → ℂ} {x : F}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) (v : F → ℂ) :
    complexGradInner (u₁ + u₂) v x = complexGradInner u₁ v x + complexGradInner u₂ v x := by
  have hr : ∇ (fun y ↦ ((u₁ + u₂) y).re) x = ∇ (fun y ↦ (u₁ y).re) x + ∇ (fun y ↦ (u₂ y).re) x :=
    gradient_add (Complex.reCLM.differentiableAt.comp x hu₁)
      (Complex.reCLM.differentiableAt.comp x hu₂)
  have hi : ∇ (fun y ↦ ((u₁ + u₂) y).im) x = ∇ (fun y ↦ (u₁ y).im) x + ∇ (fun y ↦ (u₂ y).im) x :=
    gradient_add (Complex.imCLM.differentiableAt.comp x hu₁)
      (Complex.imCLM.differentiableAt.comp x hu₂)
  apply Complex.ext <;>
    simp only [complexGradInner_re, complexGradInner_im, Complex.add_re, Complex.add_im,
      hr, hi, inner_add_left] <;> ring
/-- Scalar `ℂ`-linearity of `complexGradInner` in its first argument. -/
theorem complexGradInner_smul_left {u : F → ℂ} {x : F} (hu : DifferentiableAt ℝ u x)
    (c : ℂ) (v : F → ℂ) : complexGradInner (c • u) v x = c * complexGradInner u v x := by
  obtain ⟨hgr, hgi⟩ := gradient_re_im_smul hu c
  apply Complex.ext <;>
    simp only [complexGradInner_re, complexGradInner_im, Complex.mul_re, Complex.mul_im,
      hgr, hgi, inner_add_left, inner_sub_left, real_inner_smul_left] <;> ring
/-- Additivity of `complexGradInner` in its second argument for differentiable functions. -/
theorem complexGradInner_add_right (u : F → ℂ) {v₁ v₂ : F → ℂ} {x : F}
    (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x) :
    complexGradInner u (v₁ + v₂) x = complexGradInner u v₁ x + complexGradInner u v₂ x := by
  rw [← complexGradInner_conj_symm, complexGradInner_add_left hv₁ hv₂, map_add,
    complexGradInner_conj_symm, complexGradInner_conj_symm]
/-- Conjugate-linearity of `complexGradInner` in its second argument. -/
theorem complexGradInner_smul_right (u : F → ℂ) {v : F → ℂ} {x : F}
    (hv : DifferentiableAt ℝ v x) (c : ℂ) :
    complexGradInner u (c • v) x = starRingEnd ℂ c * complexGradInner u v x := by
  rw [← complexGradInner_conj_symm, complexGradInner_smul_left hv, map_mul,
    complexGradInner_conj_symm]
/-- Outward directional derivative `∂u/∂n = ⟪∇(Re u), n⟫ + i ⟪∇(Im u), n⟫` along `n_vec`. -/
@[expose] def complexNormalDeriv (n_vec : F) (u : F → ℂ) (x : F) : ℂ :=
  (⟪∇ (fun y ↦ (u y).re) x, n_vec⟫_ℝ : ℂ) + Complex.I * (⟪∇ (fun y ↦ (u y).im) x, n_vec⟫_ℝ : ℂ)
theorem complexNormalDeriv_def (n_vec : F) (u : F → ℂ) (x : F) :
    complexNormalDeriv n_vec u x = (⟪∇ (fun y ↦ (u y).re) x, n_vec⟫_ℝ : ℂ) +
      Complex.I * (⟪∇ (fun y ↦ (u y).im) x, n_vec⟫_ℝ : ℂ) := rfl
@[simp, grind =] theorem complexNormalDeriv_re (n_vec : F) (u : F → ℂ) (x : F) :
    (complexNormalDeriv n_vec u x).re = ⟪∇ (fun y ↦ (u y).re) x, n_vec⟫_ℝ := by
  simp only [complexNormalDeriv_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
@[simp, grind =] theorem complexNormalDeriv_im (n_vec : F) (u : F → ℂ) (x : F) :
    (complexNormalDeriv n_vec u x).im = ⟪∇ (fun y ↦ (u y).im) x, n_vec⟫_ℝ := by
  simp only [complexNormalDeriv_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
@[simp] theorem complexNormalDeriv_zero_vec (u : F → ℂ) (x : F) :
    complexNormalDeriv (0 : F) u x = 0 := by
  simp only [complexNormalDeriv_def, inner_zero_right, Complex.ofReal_zero, mul_zero, add_zero]
@[simp] theorem complexNormalDeriv_const (n_vec : F) (c : ℂ) (x : F) :
    complexNormalDeriv n_vec (fun _ ↦ c) x = 0 := by
  simp only [complexNormalDeriv_def, gradient_fun_const, inner_zero_left, Complex.ofReal_zero,
    mul_zero, add_zero]
@[simp] theorem complexNormalDeriv_ofReal (n_vec : F) (f : F → ℝ) (x : F) :
    complexNormalDeriv n_vec (fun y ↦ (f y : ℂ)) x = (⟪∇ f x, n_vec⟫_ℝ : ℂ) := by
  simp only [complexNormalDeriv_def, Complex.ofReal_re, Complex.ofReal_im, gradient_fun_const,
    inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero]
/-- Classical impedance boundary trace `(∂/∂n - i k) u(x)` along `n_vec ∈ F` at wavenumber `k`. -/
@[expose] def impedanceTrace (k : ℝ) (n_vec : F) (u : F → ℂ) (x : F) : ℂ :=
  complexNormalDeriv n_vec u x - Complex.I * (k : ℂ) * u x
theorem impedanceTrace_def (k : ℝ) (n_vec : F) (u : F → ℂ) (x : F) :
    impedanceTrace k n_vec u x = complexNormalDeriv n_vec u x - Complex.I * (k : ℂ) * u x := rfl
@[simp] theorem impedanceTrace_zero_wavenumber (n_vec : F) (u : F → ℂ) (x : F) :
    impedanceTrace 0 n_vec u x = complexNormalDeriv n_vec u x := by simp [impedanceTrace_def]
/-- Complexified Euclidean Laplacian `Δ_ℂ u(x) = Δ(Re u)(x) + i Δ(Im u)(x)` for `u : F → ℂ`. -/
@[expose] def complexLaplacian (u : F → ℂ) (x : F) : ℂ :=
  (Δ (fun y ↦ (u y).re) x : ℂ) + Complex.I * (Δ (fun y ↦ (u y).im) x : ℂ)
theorem complexLaplacian_def (u : F → ℂ) (x : F) :
    complexLaplacian u x =
      (Δ (fun y ↦ (u y).re) x : ℂ) + Complex.I * (Δ (fun y ↦ (u y).im) x : ℂ) := rfl
@[simp, grind =] theorem complexLaplacian_re (u : F → ℂ) (x : F) :
    (complexLaplacian u x).re = Δ (fun y ↦ (u y).re) x := by simp [complexLaplacian_def]
@[simp, grind =] theorem complexLaplacian_im (u : F → ℂ) (x : F) :
    (complexLaplacian u x).im = Δ (fun y ↦ (u y).im) x := by simp [complexLaplacian_def]
@[simp] theorem complexLaplacian_ofReal (f : F → ℝ) (x : F) :
    complexLaplacian (fun y ↦ (f y : ℂ)) x = (Δ f x : ℂ) := by simp [complexLaplacian_def]
@[simp] theorem complexLaplacian_const (c : ℂ) (x : F) :
    complexLaplacian (fun _ : F ↦ c) x = 0 := by simp [complexLaplacian_def]
@[simp] theorem complexLaplacian_neg (u : F → ℂ) (x : F) :
    complexLaplacian (-u) x = -complexLaplacian u x := by
  have hr : Δ (fun y ↦ -(u y).re) x = -Δ (fun y ↦ (u y).re) x :=
    congrFun (InnerProductSpace.laplacian_neg (f := fun y ↦ (u y).re)) x
  have hi : Δ (fun y ↦ -(u y).im) x = -Δ (fun y ↦ (u y).im) x :=
    congrFun (InnerProductSpace.laplacian_neg (f := fun y ↦ (u y).im)) x
  exact Complex.ext (by simp [hr]) (by simp [hi])
@[simp] theorem complexLaplacian_add {u v : F → ℂ} {x : F}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    complexLaplacian (u + v) x = complexLaplacian u x + complexLaplacian v x := by
  have hr : Δ (fun y ↦ (u y).re + (v y).re) x = Δ (fun y ↦ (u y).re) x + Δ (fun y ↦ (v y).re) x :=
    (Complex.reCLM.contDiff.contDiffAt.comp x hu).laplacian_add
      (Complex.reCLM.contDiff.contDiffAt.comp x hv)
  have hi : Δ (fun y ↦ (u y).im + (v y).im) x = Δ (fun y ↦ (u y).im) x + Δ (fun y ↦ (v y).im) x :=
    (Complex.imCLM.contDiff.contDiffAt.comp x hu).laplacian_add
      (Complex.imCLM.contDiff.contDiffAt.comp x hv)
  exact Complex.ext (by simp [hr]) (by simp [hi])
@[simp] theorem complexLaplacian_sub {u v : F → ℂ} {x : F}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    complexLaplacian (u - v) x = complexLaplacian u x - complexLaplacian v x := by
  rw [sub_eq_add_neg u v, complexLaplacian_add (v := -v) hu hv.neg, complexLaplacian_neg,
    sub_eq_add_neg]
@[simp] theorem complexLaplacian_smul {u : F → ℂ} {x : F} (c : ℂ) (hu : ContDiffAt ℝ 2 u x) :
    complexLaplacian (c • u) x = c * complexLaplacian u x := by
  have hur : ContDiffAt ℝ 2 (fun y ↦ (u y).re) x := Complex.reCLM.contDiff.contDiffAt.comp x hu
  have hui : ContDiffAt ℝ 2 (fun y ↦ (u y).im) x := Complex.imCLM.contDiff.contDiffAt.comp x hu
  have hr : Δ (fun y ↦ ((c • u) y).re) x =
      c.re * Δ (fun y ↦ (u y).re) x - c.im * Δ (fun y ↦ (u y).im) x := by
    rw [show (fun y ↦ ((c • u) y).re) = (c.re • fun y ↦ (u y).re) - c.im • fun y ↦ (u y).im by
        ext y; simp, ContDiffAt.laplacian_sub (f₁ := c.re • fun y ↦ (u y).re)
      (f₂ := c.im • fun y ↦ (u y).im) (hur.const_smul c.re) (hui.const_smul c.im),
      InnerProductSpace.laplacian_smul c.re hur, InnerProductSpace.laplacian_smul c.im hui]; rfl
  have hi : Δ (fun y ↦ ((c • u) y).im) x =
      c.im * Δ (fun y ↦ (u y).re) x + c.re * Δ (fun y ↦ (u y).im) x := by
    rw [show (fun y ↦ ((c • u) y).im) = (c.im • fun y ↦ (u y).re) + c.re • fun y ↦ (u y).im by
        ext y; simp; ring, ContDiffAt.laplacian_add (f₁ := c.im • fun y ↦ (u y).re)
      (f₂ := c.re • fun y ↦ (u y).im) (hur.const_smul c.im) (hui.const_smul c.re),
      InnerProductSpace.laplacian_smul c.im hur, InnerProductSpace.laplacian_smul c.re hui]; rfl
  apply Complex.ext
  · rw [complexLaplacian_re, Complex.mul_re, complexLaplacian_re, complexLaplacian_im, hr]
  · rw [complexLaplacian_im, Complex.mul_im, complexLaplacian_re, complexLaplacian_im, hi]; ring
/-- Continuity of `complexLaplacian u` when `u ∈ C²(F; ℂ)`. -/
theorem continuous_complexLaplacian {u : F → ℂ} (hu : ContDiff ℝ 2 u) :
    Continuous (complexLaplacian u) :=
  (Complex.continuous_ofReal.comp (Complex.reCLM.contDiff.comp hu).continuous_laplacian).add
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (Complex.imCLM.contDiff.comp hu).continuous_laplacian))
private lemma hasGradientAt_inner_const (ξ : F) (x : F) :
    HasGradientAt (fun y : F ↦ ⟪y, ξ⟫_ℝ) ξ x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun y : F ↦ ⟪y, ξ⟫_ℝ) = ⇑(toDual ℝ F ξ) := by
    ext y; rw [toDual_apply_apply, real_inner_comm]
  rw [hfun]; exact (toDual ℝ F ξ).hasFDerivAt
private lemma laplacian_inner_const (ξ : F) (x : F) : Δ (fun y : F ↦ ⟪y, ξ⟫_ℝ) x = 0 := by
  let L : F →L[ℝ] ℝ := toDual ℝ F ξ
  have heq : (fun y : F ↦ ⟪y, ξ⟫_ℝ) = ⇑L := by ext y; rw [toDual_apply_apply, real_inner_comm]
  have hf1 : fderiv ℝ (⇑L) = fun _ : F ↦ L := funext fun _ ↦ L.fderiv
  rw [heq, laplacian_eq_traceL, hf1, fderiv_const_apply, map_zero]
/-- Normal derivative of `planeWave ξ`: `∂_n(exp(i ⟪x, ξ⟫)) = i ⟪ξ, n_vec⟫ exp(i ⟪x, ξ⟫)`. -/
@[simp] theorem complexNormalDeriv_planeWave (n_vec ξ : F) (x : F) :
    complexNormalDeriv n_vec (planeWave ξ) x = Complex.I * (⟪ξ, n_vec⟫_ℝ : ℂ) * planeWave ξ x := by
  let q : F → ℝ := fun y ↦ ⟪y, ξ⟫_ℝ
  have hlin : HasGradientAt q ξ x := hasGradientAt_inner_const ξ x
  have hcos : ∇ (fun y : F ↦ (planeWave ξ y).re) x = (-Real.sin ⟪x, ξ⟫_ℝ) • ξ := by
    rw [planeWave_re_eq]; exact ((Real.hasDerivAt_cos (q x)).comp_hasGradientAt hlin).gradient
  have hsin : ∇ (fun y : F ↦ (planeWave ξ y).im) x = Real.cos ⟪x, ξ⟫_ℝ • ξ := by
    rw [planeWave_im_eq]; exact ((Real.hasDerivAt_sin (q x)).comp_hasGradientAt hlin).gradient
  rw [complexNormalDeriv_def, hcos, hsin, real_inner_smul_left, real_inner_smul_left,
    planeWave_def, mul_comm Complex.I (⟪x, ξ⟫_ℝ : ℂ), Complex.exp_mul_I]
  apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im] <;> ring
/-- Impedance trace of `planeWave ξ` along `n_vec` at wavenumber `k`. -/
theorem impedanceTrace_planeWave (k : ℝ) (n_vec ξ : F) (x : F) :
    impedanceTrace k n_vec (planeWave ξ) x =
      Complex.I * ((⟪ξ, n_vec⟫_ℝ - k : ℝ) : ℂ) * planeWave ξ x := by
  rw [impedanceTrace_def, complexNormalDeriv_planeWave]; push_cast; ring
/-- Complex Laplacian eigenvalue identity `Δ_ℂ(exp(i ⟪·, ξ⟫))(x) = -‖ξ‖² exp(i ⟪x, ξ⟫)`. -/
@[simp] theorem complexLaplacian_planeWave (ξ : F) (x : F) :
    complexLaplacian (planeWave ξ) x = -(‖ξ‖ ^ 2 : ℂ) * planeWave ξ x := by
  let q : F → ℝ := fun y ↦ ⟪y, ξ⟫_ℝ
  have hq : ContDiffAt ℝ 2 q x := (contDiff_id.inner ℝ contDiff_const).contDiffAt
  have hgrad_q : ∇ q x = ξ := (hasGradientAt_inner_const ξ x).gradient
  have hdd_cos : ∀ t : ℝ, deriv (deriv Real.cos) t = -Real.cos t := fun t ↦ by
    have h1 : deriv Real.cos = -Real.sin := funext fun _ ↦ Real.deriv_cos
    rw [h1, deriv.neg, Real.deriv_sin]
  have hcos : Δ (fun y : F ↦ (planeWave ξ y).re) x = -Real.cos ⟪x, ξ⟫_ℝ * ‖ξ‖ ^ 2 := by
    rw [planeWave_re_eq]
    have hcomp := ContDiffAt.laplacian_comp (F := Real.cos) (q := q) (x := x)
      Real.contDiff_cos.contDiffAt hq
    change Δ (fun y ↦ Real.cos ⟪y, ξ⟫_ℝ) x = _ at hcomp
    rw [hcomp, hgrad_q, laplacian_inner_const, hdd_cos, Real.deriv_cos]
    simp only [q, mul_zero, add_zero]
  have hsin : Δ (fun y : F ↦ (planeWave ξ y).im) x = -Real.sin ⟪x, ξ⟫_ℝ * ‖ξ‖ ^ 2 := by
    rw [planeWave_im_eq]
    have hcomp := ContDiffAt.laplacian_comp (F := Real.sin) (q := q) (x := x)
      Real.contDiff_sin.contDiffAt hq
    change Δ (fun y ↦ Real.sin ⟪y, ξ⟫_ℝ) x = _ at hcomp
    rw [hcomp, hgrad_q, laplacian_inner_const, Real.deriv_sin, Real.deriv_cos]
    simp only [q, mul_zero, add_zero]
  rw [complexLaplacian_def, hcos, hsin, planeWave_def, mul_comm Complex.I (⟪x, ξ⟫_ℝ : ℂ),
    Complex.exp_mul_I]
  apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im] <;> ring
/-- Whenever `‖ξ‖ ^ 2 = k ^ 2`, `planeWave ξ` solves `-(Δ_ℂ u + k² u) = 0` everywhere on `F`. -/
theorem helmholtz_eq_zero_planeWave {ξ : F} {k : ℝ} (hξ : ‖ξ‖ ^ 2 = k ^ 2) (x : F) :
    -(complexLaplacian (planeWave ξ) x + (k ^ 2 : ℂ) * planeWave ξ x) = 0 := by
  rw [complexLaplacian_planeWave]
  have hcast : (‖ξ‖ ^ 2 : ℂ) = (k ^ 2 : ℂ) := by exact_mod_cast hξ
  rw [hcast]; ring
end ComplexClassicalCalculus
/-! ### 2. Canonical polyhedral outward unit normal and complex Green's first identity -/
section PolyhedronOutwardNormalBasic
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}
/-- Canonical outward unit normal of `(ν, c)`: `ν i` on `openPolyhedronFacet ν c i`, `0` off. -/
@[expose] def polyhedronOutwardNormal (ν : ι → F) (c : ι → ℝ) (x : F) : F :=
  have : Decidable (∃ i : ι, x ∈ openPolyhedronFacet ν c i) := Classical.dec _
  if h : ∃ i : ι, x ∈ openPolyhedronFacet ν c i then ν h.choose else 0
theorem polyhedronOutwardNormal_def (ν : ι → F) (c : ι → ℝ) (x : F) :
    polyhedronOutwardNormal ν c x =
      have : Decidable (∃ i : ι, x ∈ openPolyhedronFacet ν c i) := Classical.dec _
      if h : ∃ i : ι, x ∈ openPolyhedronFacet ν c i then ν h.choose else 0 := rfl
/-- On each open facet `openPolyhedronFacet ν c i`, `polyhedronOutwardNormal ν c` equals `ν i`. -/
theorem polyhedronOutwardNormal_eq_of_mem_openPolyhedronFacet {ν : ι → F} {c : ι → ℝ} {i : ι}
    {x : F} (hx : x ∈ openPolyhedronFacet ν c i) : polyhedronOutwardNormal ν c x = ν i := by
  classical
  have hex : ∃ j : ι, x ∈ openPolyhedronFacet ν c j := ⟨i, hx⟩
  rw [polyhedronOutwardNormal_def, dite_eq_left_of_eq_true (eq_true hex)]
  have hij : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_openPolyhedronFacet ν c hne) hex.choose_spec hx
  rw [hij]
/-- Outside all open facets, `polyhedronOutwardNormal ν c` vanishes. -/
theorem polyhedronOutwardNormal_eq_zero_of_forall_notMem {ν : ι → F} {c : ι → ℝ} {x : F}
    (hx : ∀ i : ι, x ∉ openPolyhedronFacet ν c i) : polyhedronOutwardNormal ν c x = 0 := by
  classical
  have hnot : ¬∃ i : ι, x ∈ openPolyhedronFacet ν c i := fun ⟨i, hi⟩ ↦ hx i hi
  rw [polyhedronOutwardNormal_def, dite_eq_right_of_eq_false (eq_false hnot)]
end PolyhedronOutwardNormalBasic
section ComplexPolyhedralGreen
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {ι : Type*}
omit [FiniteDimensional ℝ F] in
private lemma measurableSet_openPolyhedronFacet [Finite ι] (ν : ι → F) (c : ι → ℝ) (i : ι) :
    MeasurableSet (openPolyhedronFacet ν c i) := by
  have : Countable {j : ι // j ≠ i} := Subtype.countable
  have heq : openPolyhedronFacet ν c i =
      polyhedronFacet ν c i ∩ ⋂ j : {j : ι // j ≠ i}, {z : F | ⟪z, ν j.val⟫ < c j.val} := by
    ext z; simp only [mem_openPolyhedronFacet_iff, mem_inter_iff, mem_polyhedronFacet_iff,
      mem_iInter, mem_ofPred_eq, Subtype.forall, and_assoc]
  rw [heq]; exact (isClosed_frontier.inter (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const)).measurableSet.inter (MeasurableSet.iInter fun _ ↦
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet)
omit [FiniteDimensional ℝ F] in
private lemma measurableSet_polyhedronFacet' (ν : ι → F) (c : ι → ℝ) (i : ι) :
    MeasurableSet (polyhedronFacet ν c i) := (isClosed_frontier.inter
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)).measurableSet
/-- For finite `ι`, `polyhedronOutwardNormal ν c` is Borel measurable on `F`. -/
theorem measurable_polyhedronOutwardNormal [Finite ι] (ν : ι → F) (c : ι → ℝ) :
    Measurable (polyhedronOutwardNormal ν c) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have heq : polyhedronOutwardNormal ν c =
      fun x ↦ ∑ i : ι, (openPolyhedronFacet ν c i).indicator (fun _ ↦ ν i) x := by
    ext x
    by_cases hx : ∃ i : ι, x ∈ openPolyhedronFacet ν c i
    · obtain ⟨i, hxi⟩ := hx
      rw [polyhedronOutwardNormal_eq_of_mem_openPolyhedronFacet hxi, Finset.sum_eq_single i]
      · rw [indicator_of_mem hxi]
      · intro j _ hji
        exact indicator_of_notMem
          (Set.disjoint_left.1 (pairwise_disjoint_openPolyhedronFacet ν c hji.symm) hxi) _
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · push Not at hx
      rw [polyhedronOutwardNormal_eq_zero_of_forall_notMem hx, Finset.sum_eq_zero]
      intro i _; rw [indicator_of_notMem (hx i)]
  rw [heq]; exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.indicator (measurableSet_openPolyhedronFacet ν c i)
/-- Under distinct unit normals, `‖polyhedronOutwardNormal ν c‖ = 1` a.e. on `frontier Ω`. -/
theorem norm_polyhedronOutwardNormal_ae_eq_one [Finite ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ) :
    ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c)),
      ‖polyhedronOutwardNormal ν c x‖ = 1 := by
  rw [ae_restrict_iff' isClosed_frontier.measurableSet]
  filter_upwards [compl_mem_ae_iff.2
    (euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c)] with x hx_nr hx_fr
  rw [frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus] at hx_fr
  rcases hx_fr with hx_open | hx_r
  · obtain ⟨i, hxi⟩ := mem_iUnion.1 hx_open
    rw [polyhedronOutwardNormal_eq_of_mem_openPolyhedronFacet hxi, hν i]
  · exact (hx_nr hx_r).elim
/-- Under distinct unit normals, `polyhedronOutwardNormal ν c = ν i` a.e. on `Γ_i`. -/
theorem polyhedronOutwardNormal_ae_eq_on_facet [Finite ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ) (i : ι) :
    ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i),
      polyhedronOutwardNormal ν c x = ν i := by
  rw [ae_restrict_iff' (measurableSet_polyhedronFacet' ν c i)]
  filter_upwards [compl_mem_ae_iff.2
    (euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero hν hdist c i)] with x hx_nd hx_f
  exact polyhedronOutwardNormal_eq_of_mem_openPolyhedronFacet
    (by by_contra hno; exact hx_nd ⟨hx_f, hno⟩)
/-- **Frontier-to-facet decomposition of Hausdorff boundary integrals.** -/
theorem setIntegral_frontier_openPolyhedron_eq_sum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ) {f : F → E}
    (hf : IntegrableOn f (frontier (openPolyhedron ν c)) μHE[finrank ℝ F - 1]) :
    ∫ x in frontier (openPolyhedron ν c), f x ∂μHE[finrank ℝ F - 1] =
      ∑ i : ι, ∫ x in polyhedronFacet ν c i, f x ∂μHE[finrank ℝ F - 1] := by
  set μ := (μHE[finrank ℝ F - 1] : Measure F)
  have hae_fr : (frontier (openPolyhedron ν c) : Set F) =ᵐ[μ]
      ⋃ i : ι, openPolyhedronFacet ν c i := by
    rw [frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus]
    exact union_ae_eq_left_of_ae_eq_empty
      (ae_eq_empty.2 (euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c))
  rw [setIntegral_congr_set hae_fr,
    integral_iUnion_fintype (fun i ↦ measurableSet_openPolyhedronFacet ν c i)
      (pairwise_disjoint_openPolyhedronFacet ν c) (fun i ↦ hf.mono_set fun x hx ↦ hx.1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : openPolyhedronFacet ν c i ⊆ polyhedronFacet ν c i := fun x hx ↦ ⟨hx.1, hx.2.1⟩
  have hae_facet : (openPolyhedronFacet ν c i : Set F) =ᵐ[μ] polyhedronFacet ν c i := by
    conv_rhs => rw [← union_sdiff_cancel hsub]
    exact (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2
      (euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero hν hdist c i))).symm
  exact setIntegral_congr_set hae_facet
private lemma integrableOn_openPolyhedron_of_continuous {E : Type*} [NormedAddCommGroup E]
    {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c)) {f : F → E}
    (hf : Continuous f) : IntegrableOn f (openPolyhedron ν c) volume :=
  (hf.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
private lemma integrableOn_polyhedronFacet_of_continuous {E : Type*} [NormedAddCommGroup E]
    {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    (i : ι) {f : F → E} (hf : Continuous f) :
    IntegrableOn f (polyhedronFacet ν c i) μHE[finrank ℝ F - 1] := by
  obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure ((μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd i⟩
  exact Integrable.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' (measurableSet_polyhedronFacet' ν c i)).2
      (Eventually.of_forall fun x hx ↦ hM x (frontier_subset_closure hx.1)))
private lemma integrableOn_frontier_openPolyhedron_of_bounded [Finite ι] {E : Type*}
    [NormedAddCommGroup E] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {f : F → E} (hmeas : AEStronglyMeasurable f
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c))))
    {M : ℝ} (hM : ∀ x ∈ frontier (openPolyhedron ν c), ‖f x‖ ≤ M) :
    IntegrableOn f (frontier (openPolyhedron ν c)) μHE[finrank ℝ F - 1] := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have : IsFiniteMeasure
      ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c))) :=
    ⟨by rw [Measure.restrict_apply_univ,
          euclideanHausdorffMeasure_frontier_openPolyhedron_eq_sum hν hdist c]
        exact ENNReal.sum_lt_top.2 fun i _ ↦
          euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd i⟩
  exact Integrable.of_bound hmeas M
    ((ae_restrict_iff' isClosed_frontier.measurableSet).2 (Eventually.of_forall hM))
omit [MeasurableSpace F] [BorelSpace F] in
private lemma norm_complexNormalDeriv_polyhedronOutwardNormal_le {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) {c : ι → ℝ} {u : F → ℂ} {M₁ M₂ : ℝ} {x : F}
    (h₁ : ‖∇ (fun y ↦ (u y).re) x‖ ≤ M₁) (h₂ : ‖∇ (fun y ↦ (u y).im) x‖ ≤ M₂) :
    ‖complexNormalDeriv (polyhedronOutwardNormal ν c x) u x‖ ≤ |M₁| + |M₂| := by
  have hn_le : ‖polyhedronOutwardNormal ν c x‖ ≤ 1 := by
    classical
    by_cases hx : ∃ i : ι, x ∈ openPolyhedronFacet ν c i
    · obtain ⟨i, hxi⟩ := hx
      rw [polyhedronOutwardNormal_eq_of_mem_openPolyhedronFacet hxi, hν i]
    · push Not at hx
      rw [polyhedronOutwardNormal_eq_zero_of_forall_notMem hx, norm_zero]; exact zero_le_one
  rw [complexNormalDeriv_def]
  calc ‖(⟪∇ (fun y ↦ (u y).re) x, polyhedronOutwardNormal ν c x⟫_ℝ : ℂ) +
          Complex.I * (⟪∇ (fun y ↦ (u y).im) x, polyhedronOutwardNormal ν c x⟫_ℝ : ℂ)‖
      ≤ ‖(⟪∇ (fun y ↦ (u y).re) x, polyhedronOutwardNormal ν c x⟫_ℝ : ℂ)‖ +
          ‖Complex.I * (⟪∇ (fun y ↦ (u y).im) x, polyhedronOutwardNormal ν c x⟫_ℝ : ℂ)‖ :=
        norm_add_le _ _
    _ = |⟪∇ (fun y ↦ (u y).re) x, polyhedronOutwardNormal ν c x⟫_ℝ| +
          |⟪∇ (fun y ↦ (u y).im) x, polyhedronOutwardNormal ν c x⟫_ℝ| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖∇ (fun y ↦ (u y).re) x‖ * ‖polyhedronOutwardNormal ν c x‖ +
          ‖∇ (fun y ↦ (u y).im) x‖ * ‖polyhedronOutwardNormal ν c x‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ |M₁| * 1 + |M₂| * 1 := add_le_add
        (mul_le_mul (h₁.trans (le_abs_self M₁)) hn_le (norm_nonneg _) (abs_nonneg M₁))
        (mul_le_mul (h₂.trans (le_abs_self M₂)) hn_le (norm_nonneg _) (abs_nonneg M₂))
    _ = |M₁| + |M₂| := by ring
omit [MeasurableSpace F] [BorelSpace F] in
private lemma continuous_complexGradInner {u v : F → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) : Continuous (complexGradInner u v) := by
  have hguR := (Complex.reCLM.contDiff.comp hu).continuous_gradient one_ne_zero
  have hguI := (Complex.imCLM.contDiff.comp hu).continuous_gradient one_ne_zero
  have hgvR := (Complex.reCLM.contDiff.comp hv).continuous_gradient one_ne_zero
  have hgvI := (Complex.imCLM.contDiff.comp hv).continuous_gradient one_ne_zero
  exact (Complex.continuous_ofReal.comp ((hguR.inner hgvR).add (hguI.inner hgvI))).add
    (continuous_const.mul
      (Complex.continuous_ofReal.comp ((hguI.inner hgvR).sub (hguR.inner hgvI))))
private lemma measurable_complexNormalDeriv_outward [Finite ι] (ν : ι → F) (c : ι → ℝ)
    {u : F → ℂ} (hu : ContDiff ℝ 1 u) :
    Measurable fun x ↦ complexNormalDeriv (polyhedronOutwardNormal ν c x) u x := by
  have hguR := (Complex.reCLM.contDiff.comp hu).continuous_gradient one_ne_zero
  have hguI := (Complex.imCLM.contDiff.comp hu).continuous_gradient one_ne_zero
  have hn := measurable_polyhedronOutwardNormal ν c
  exact (Complex.continuous_ofReal.measurable.comp
      ((continuous_inner (𝕜 := ℝ)).measurable.comp (hguR.measurable.prodMk hn))).add
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      ((continuous_inner (𝕜 := ℝ)).measurable.comp (hguI.measurable.prodMk hn))))
private lemma integrableOn_frontier_complexNormalDeriv_mul [Finite ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {u g : F → ℂ}
    (hu : ContDiff ℝ 1 u) (hg : Continuous g) :
    IntegrableOn (fun x ↦ complexNormalDeriv (polyhedronOutwardNormal ν c x) u x * g x)
      (frontier (openPolyhedron ν c)) μHE[finrank ℝ F - 1] := by
  have hK := hbdd.isCompact_closure
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    ((Complex.reCLM.contDiff.comp hu).continuous_gradient one_ne_zero).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn
    ((Complex.imCLM.contDiff.comp hu).continuous_gradient one_ne_zero).continuousOn
  obtain ⟨M₃, hM₃⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine integrableOn_frontier_openPolyhedron_of_bounded hν hdist hbdd
    ((measurable_complexNormalDeriv_outward ν c hu).mul hg.measurable).aestronglyMeasurable
    (M := (|M₁| + |M₂|) * |M₃|) fun x hx ↦ ?_
  have hcl := frontier_subset_closure hx; rw [norm_mul]
  exact mul_le_mul (norm_complexNormalDeriv_polyhedronOutwardNormal_le hν (hM₁ x hcl) (hM₂ x hcl))
    ((hM₃ x hcl).trans (le_abs_self M₃)) (norm_nonneg _) (by positivity)
/-- **Complex facet-by-facet Green's first identity on bounded open convex polyhedra.** -/
theorem setIntegral_openPolyhedron_complex_green_first [Fintype ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) {u v : F → ℂ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) : ∫ x in openPolyhedron ν c,
        (complexLaplacian u x * starRingEnd ℂ (v x) + complexGradInner u v x) =
      ∑ i : ι, ∫ x in polyhedronFacet ν c i,
        complexNormalDeriv (ν i) u x * starRingEnd ℂ (v x) ∂μHE[finrank ℝ F - 1] := by
  set uR : F → ℝ := fun x ↦ (u x).re; set uI : F → ℝ := fun x ↦ (u x).im
  set vR : F → ℝ := fun x ↦ (v x).re; set vI : F → ℝ := fun x ↦ (v x).im
  have huR : ContDiff ℝ 2 uR := Complex.reCLM.contDiff.comp hu
  have huI : ContDiff ℝ 2 uI := Complex.imCLM.contDiff.comp hu
  have hvR : ContDiff ℝ 1 vR := Complex.reCLM.contDiff.comp hv
  have hvI : ContDiff ℝ 1 vI := Complex.imCLM.contDiff.comp hv
  have hguR : Continuous (∇ uR) := (huR.of_le one_le_two).continuous_gradient one_ne_zero
  have hguI : Continuous (∇ uI) := (huI.of_le one_le_two).continuous_gradient one_ne_zero
  have hint_bulk : IntegrableOn
      (fun x ↦ complexLaplacian u x * starRingEnd ℂ (v x) + complexGradInner u v x)
      (openPolyhedron ν c) volume := integrableOn_openPolyhedron_of_continuous hbdd
    (((continuous_complexLaplacian hu).mul (Complex.continuous_conj.comp hv.continuous)).add
      (continuous_complexGradInner (hu.of_le one_le_two) hv))
  have hint_facet (i : ι) : IntegrableOn
      (fun x ↦ complexNormalDeriv (ν i) u x * starRingEnd ℂ (v x))
      (polyhedronFacet ν c i) μHE[finrank ℝ F - 1] :=
    integrableOn_polyhedronFacet_of_continuous hν hbdd i
      (((Complex.continuous_ofReal.comp (hguR.inner continuous_const)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (hguI.inner continuous_const)))).mul
        (Complex.continuous_conj.comp hv.continuous))
  have hreal_int (A B : F → ℝ) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 1 B) :
      IntegrableOn (fun x ↦ B x * Δ A x + ⟪∇ A x, ∇ B x⟫_ℝ) (openPolyhedron ν c) volume :=
    integrableOn_openPolyhedron_of_continuous hbdd ((hB.continuous.mul hA.continuous_laplacian).add
      (((hA.of_le one_le_two).continuous_gradient one_ne_zero).inner
        (hB.continuous_gradient one_ne_zero)))
  have hfacet_int (A B : F → ℝ) (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 1 B) (i : ι) :
      IntegrableOn (fun x ↦ B x * ⟪∇ A x, ν i⟫_ℝ) (polyhedronFacet ν c i) μHE[finrank ℝ F - 1] :=
    integrableOn_polyhedronFacet_of_continuous hν hbdd i (hB.continuous.mul
      (((hA.of_le one_le_two).continuous_gradient one_ne_zero).inner continuous_const))
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_bulk,
      show (fun x ↦ Complex.reCLM (complexLaplacian u x * starRingEnd ℂ (v x) +
          complexGradInner u v x)) = fun x ↦ (vR x * Δ uR x + ⟪∇ uR x, ∇ vR x⟫_ℝ) +
        (vI x * Δ uI x + ⟪∇ uI x, ∇ vI x⟫_ℝ) by
        ext x; simp only [Complex.reCLM_apply, Complex.add_re, Complex.mul_re, complexLaplacian_re,
          complexLaplacian_im, Complex.conj_re, Complex.conj_im, complexGradInner_re,
          uR, uI, vR, vI]; ring, integral_add (hreal_int uR vR huR hvR) (hreal_int uI vI huI hvI),
      setIntegral_openPolyhedron_green_first hν hdist c hbdd huR hvR,
      setIntegral_openPolyhedron_green_first hν hdist c hbdd huI hvI,
      ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint_facet i),
      ← integral_add (hfacet_int uR vR huR hvR i) (hfacet_int uI vI huI hvI i)]
    refine setIntegral_congr_fun (measurableSet_polyhedronFacet' ν c i) fun x _ ↦ ?_
    simp only [Complex.reCLM_apply, Complex.mul_re, complexNormalDeriv_re, complexNormalDeriv_im,
      Complex.conj_re, Complex.conj_im, uR, uI, vR, vI]; ring
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_bulk,
      show (fun x ↦ Complex.imCLM (complexLaplacian u x * starRingEnd ℂ (v x) +
          complexGradInner u v x)) = fun x ↦ (vR x * Δ uI x + ⟪∇ uI x, ∇ vR x⟫_ℝ) -
        (vI x * Δ uR x + ⟪∇ uR x, ∇ vI x⟫_ℝ) by
        ext x; simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im, complexLaplacian_re,
          complexLaplacian_im, Complex.conj_re, Complex.conj_im, complexGradInner_im,
          uR, uI, vR, vI]; ring, integral_sub (hreal_int uI vR huI hvR) (hreal_int uR vI huR hvI),
      setIntegral_openPolyhedron_green_first hν hdist c hbdd huI hvR,
      setIntegral_openPolyhedron_green_first hν hdist c hbdd huR hvI,
      ← Finset.sum_sub_distrib, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hint_facet i),
      ← integral_sub (hfacet_int uI vR huI hvR i) (hfacet_int uR vI huR hvI i)]
    refine setIntegral_congr_fun (measurableSet_polyhedronFacet' ν c i) fun x _ ↦ ?_
    simp only [Complex.imCLM_apply, Complex.mul_im, complexNormalDeriv_re, complexNormalDeriv_im,
      Complex.conj_re, Complex.conj_im, uR, uI, vR, vI]; ring
/-- Frontier-to-facet boundary integral identity for `complexNormalDeriv` along `n_Ω`. -/
theorem setIntegral_frontier_openPolyhedron_complexNormalDeriv_eq_sum [Fintype ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) {u : F → ℂ} (hu : ContDiff ℝ 1 u)
    {g : F → ℂ} (hg : Continuous g) : ∫ x in frontier (openPolyhedron ν c),
        complexNormalDeriv (polyhedronOutwardNormal ν c x) u x * g x ∂μHE[finrank ℝ F - 1] =
      ∑ i : ι, ∫ x in polyhedronFacet ν c i,
        complexNormalDeriv (ν i) u x * g x ∂μHE[finrank ℝ F - 1] := by
  rw [setIntegral_frontier_openPolyhedron_eq_sum hν hdist c
    (integrableOn_frontier_complexNormalDeriv_mul hν hdist hbdd hu hg)]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [polyhedronOutwardNormal_ae_eq_on_facet hν hdist c i] with x hx; rw [hx]
/-- **Frontier-integral form of complex Green's first identity on convex polyhedra.** -/
theorem setIntegral_openPolyhedron_complex_green_first_frontier [Finite ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) {u v : F → ℂ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) : ∫ x in openPolyhedron ν c,
        (complexLaplacian u x * starRingEnd ℂ (v x) + complexGradInner u v x) =
      ∫ x in frontier (openPolyhedron ν c),
        complexNormalDeriv (polyhedronOutwardNormal ν c x) u x *
          starRingEnd ℂ (v x) ∂μHE[finrank ℝ F - 1] := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [setIntegral_openPolyhedron_complex_green_first hν hdist c hbdd hu hv]
  exact (setIntegral_frontier_openPolyhedron_complexNormalDeriv_eq_sum hν hdist c hbdd
    (hu.of_le one_le_two) (g := fun x ↦ starRingEnd ℂ (v x))
    (Complex.continuous_conj.comp hv.continuous)).symm
end ComplexPolyhedralGreen
/-! ### 3. Complex Sobolev traces, sesquilinear forms, and smooth embedding on `W12Complex` -/
section ComplexSobolevForms
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]
/-- Sobolev weak gradient sesquilinear pairing `∇u(x) · conj(∇v(x))` at `x ∈ F`. -/
@[expose] def sobolevComplexGradInner {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
    (u v : W12Complex mu Omega) (x : F) : ℂ := ((⟪W12Complex.gradRe u x, W12Complex.gradRe v x⟫_ℝ +
      ⟪W12Complex.gradIm u x, W12Complex.gradIm v x⟫_ℝ : ℝ) : ℂ) +
    Complex.I * ((⟪W12Complex.gradIm u x, W12Complex.gradRe v x⟫_ℝ -
        ⟪W12Complex.gradRe u x, W12Complex.gradIm v x⟫_ℝ : ℝ) : ℂ)
theorem sobolevComplexGradInner_def {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
    (u v : W12Complex mu Omega) (x : F) : sobolevComplexGradInner u v x =
      ((⟪W12Complex.gradRe u x, W12Complex.gradRe v x⟫_ℝ +
          ⟪W12Complex.gradIm u x, W12Complex.gradIm v x⟫_ℝ : ℝ) : ℂ) +
        Complex.I * ((⟪W12Complex.gradIm u x, W12Complex.gradRe v x⟫_ℝ -
            ⟪W12Complex.gradRe u x, W12Complex.gradIm v x⟫_ℝ : ℝ) : ℂ) := rfl
@[simp, grind =] theorem sobolevComplexGradInner_re {mu : Measure F} [mu.IsAddHaarMeasure]
    {Omega : Opens F} (u v : W12Complex mu Omega) (x : F) : (sobolevComplexGradInner u v x).re =
      ⟪W12Complex.gradRe u x, W12Complex.gradRe v x⟫_ℝ +
        ⟪W12Complex.gradIm u x, W12Complex.gradIm v x⟫_ℝ := by
  simp only [sobolevComplexGradInner_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
@[simp, grind =] theorem sobolevComplexGradInner_im {mu : Measure F} [mu.IsAddHaarMeasure]
    {Omega : Opens F} (u v : W12Complex mu Omega) (x : F) : (sobolevComplexGradInner u v x).im =
      ⟪W12Complex.gradIm u x, W12Complex.gradRe v x⟫_ℝ -
        ⟪W12Complex.gradRe u x, W12Complex.gradIm v x⟫_ℝ := by
  simp only [sobolevComplexGradInner_def, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
@[simp] theorem sobolevComplexGradInner_self {mu : Measure F} [mu.IsAddHaarMeasure]
    {Omega : Opens F} (u : W12Complex mu Omega) (x : F) : sobolevComplexGradInner u u x =
      ((‖W12Complex.gradRe u x‖ ^ 2 + ‖W12Complex.gradIm u x‖ ^ 2 : ℝ) : ℂ) := by
  exact Complex.ext (by rw [sobolevComplexGradInner_re, Complex.ofReal_re,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq])
    (by rw [sobolevComplexGradInner_im, Complex.ofReal_im, real_inner_comm, sub_self])
end ComplexSobolevForms
end Helmholtz

namespace TauCeti.W12Complex
open TauCeti Helmholtz in
/-- Continuous `ℂ`-linear weak-gradient map into `WithLp 2 (Complexification (Lp F 2 _))`. -/
def gradComplexL {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F} :
    W12Complex mu Omega →L[ℂ] WithLp 2 (Complexification (Lp F 2 (mu.restrict Omega))) :=
  (W1p.gradient (mu := mu) (Omega := Omega) (p := 2)).complexifyL2
open TauCeti in
theorem re_gradComplexL {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
    (u : W12Complex mu Omega) : (gradComplexL u).ofLp.re = gradRe u := by
  rw [gradComplexL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, gradRe_def, re_def]
open TauCeti in
theorem im_gradComplexL {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
    (u : W12Complex mu Omega) : (gradComplexL u).ofLp.im = gradIm u := by
  rw [gradComplexL, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im, gradIm_def, im_def]
end TauCeti.W12Complex
namespace Helmholtz
open TauCeti
section ComplexSobolevForms
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F]
private lemma integrable_sobolevComplexGradInner {mu : Measure F} [mu.IsAddHaarMeasure]
    {Omega : Opens F} (u v : W12Complex mu Omega) :
    Integrable (sobolevComplexGradInner u v) (mu.restrict Omega) :=
  ((Complex.ofRealCLM.integrable_comp ((L2.integrable_inner (W12Complex.gradRe u)
      (W12Complex.gradRe v)).add (L2.integrable_inner (W12Complex.gradIm u)
      (W12Complex.gradIm v))))).add ((Complex.ofRealCLM.integrable_comp
    ((L2.integrable_inner (W12Complex.gradIm u) (W12Complex.gradRe v)).sub
      (L2.integrable_inner (W12Complex.gradRe u) (W12Complex.gradIm v)))).const_mul Complex.I)
private lemma integrable_value_mul_conj {mu : Measure F} [mu.IsAddHaarMeasure]
    {Omega : Opens F} (u v : W12Complex mu Omega) :
    Integrable (fun x ↦ W12Complex.value u x * starRingEnd ℂ (W12Complex.value v x))
      (mu.restrict Omega) := by
  simpa only [RCLike.inner_apply, mul_comm] using
    L2.integrable_inner (𝕜 := ℂ) (W12Complex.value v) (W12Complex.value u)
private lemma innerSLFlip_gradComplexL_eq_integral {mu : Measure F} [mu.IsAddHaarMeasure]
    {Omega : Opens F} (u v : W12Complex mu Omega) :
    innerSLFlip ℂ (W12Complex.gradComplexL u) (W12Complex.gradComplexL v) =
      ∫ x in (Omega : Set F), sobolevComplexGradInner u v x ∂mu := by
  have hint_scgi := integrable_sobolevComplexGradInner u v
  apply Complex.ext
  · rw [innerSLFlip_apply_apply, WithLp.complexification_re_inner, W12Complex.re_gradComplexL,
      W12Complex.re_gradComplexL, W12Complex.im_gradComplexL, W12Complex.im_gradComplexL,
      L2.inner_def, L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_scgi,
      ← integral_add (L2.integrable_inner (W12Complex.gradRe v) (W12Complex.gradRe u))
        (L2.integrable_inner (W12Complex.gradIm v) (W12Complex.gradIm u))]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp only [Complex.reCLM_apply, sobolevComplexGradInner_re, real_inner_comm])
  · rw [innerSLFlip_apply_apply, WithLp.complexification_im_inner, W12Complex.re_gradComplexL,
      W12Complex.re_gradComplexL, W12Complex.im_gradComplexL, W12Complex.im_gradComplexL,
      L2.inner_def, L2.inner_def, ← Complex.imCLM_apply,
      ← Complex.imCLM.integral_comp_comm hint_scgi,
      ← integral_sub (L2.integrable_inner (W12Complex.gradRe v) (W12Complex.gradIm u))
        (L2.integrable_inner (W12Complex.gradIm v) (W12Complex.gradRe u))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.imCLM_apply, sobolevComplexGradInner_im,
      real_inner_comm (W12Complex.gradRe v x), real_inner_comm (W12Complex.gradIm v x)]
private lemma innerSLFlip_Lp_complex_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℂ 2 μ) : innerSLFlip ℂ f g = ∫ x, f x * starRingEnd ℂ (g x) ∂μ := by
  rw [innerSLFlip_apply_apply, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change ⟪g x, f x⟫_ℂ = f x * starRingEnd ℂ (g x); rw [RCLike.inner_apply, mul_comm]
/-- Continuous sesquilinear `k`-weighted `H¹` Gram form on `W^{1,2}(Ω, μ; ℂ)`. -/
def helmholtzWeightedH1Inner {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F} (k : ℝ) :
    W12Complex mu Omega →L[ℂ] W12Complex mu Omega →L⋆[ℂ] ℂ :=
  (innerSLFlip ℂ).bilinearComp (W12Complex.gradComplexL (mu := mu) (Omega := Omega))
      (W12Complex.gradComplexL (mu := mu) (Omega := Omega)) +
    (k ^ 2 : ℂ) • (innerSLFlip ℂ).bilinearComp (W12Complex.valueL (mu := mu) (Omega := Omega))
      (W12Complex.valueL (mu := mu) (Omega := Omega))
/-- Explicit integral formula for `Helmholtz.helmholtzWeightedH1Inner`. -/
theorem helmholtzWeightedH1Inner_apply {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
    (k : ℝ) (u v : W12Complex mu Omega) : helmholtzWeightedH1Inner k u v = ∫ x in (Omega : Set F),
      (sobolevComplexGradInner u v x +
        (k ^ 2 : ℂ) * W12Complex.value u x * starRingEnd ℂ (W12Complex.value v x)) ∂mu := by
  have h1 : helmholtzWeightedH1Inner k u v =
      innerSLFlip ℂ (W12Complex.gradComplexL u) (W12Complex.gradComplexL v) +
        (k ^ 2 : ℂ) * innerSLFlip ℂ (W12Complex.value u) (W12Complex.value v) := rfl
  rw [h1, innerSLFlip_gradComplexL_eq_integral, innerSLFlip_Lp_complex_eq_integral,
    ← integral_const_mul, ← integral_add (integrable_sobolevComplexGradInner u v)
      ((integrable_value_mul_conj u v).const_mul (k ^ 2 : ℂ))]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
/-- Diagonal norm identity for `helmholtzWeightedH1Inner`. -/
theorem helmholtzWeightedH1Inner_self {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
    (k : ℝ) (v : W12Complex mu Omega) :
    helmholtzWeightedH1Inner k v v = ((‖W12Complex.gradRe v‖ ^ 2 + ‖W12Complex.gradIm v‖ ^ 2 +
      k ^ 2 * ‖W12Complex.value v‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : helmholtzWeightedH1Inner k v v =
      ⟪W12Complex.gradComplexL v, W12Complex.gradComplexL v⟫_ℂ +
        (k ^ 2 : ℂ) * ⟪W12Complex.value v, W12Complex.value v⟫_ℂ := rfl
  rw [h1, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  have hg : ‖W12Complex.gradComplexL v‖ ^ 2 =
      ‖W12Complex.gradRe v‖ ^ 2 + ‖W12Complex.gradIm v‖ ^ 2 := by
    rw [WithLp.complexification_norm_sq_eq, W12Complex.re_gradComplexL, W12Complex.im_gradComplexL]
  have hg' : (‖W12Complex.gradComplexL v‖ : ℂ) ^ 2 =
      (‖W12Complex.gradRe v‖ : ℂ) ^ 2 + (‖W12Complex.gradIm v‖ : ℂ) ^ 2 := by exact_mod_cast hg
  push_cast; linear_combination hg'
/-- On real elements `mk u 0, mk v 0`, `helmholtzWeightedH1Inner k` is `∫_Ω (⟪∇u, ∇v⟫ + k² u v)`. -/
theorem helmholtzWeightedH1Inner_ofReal {mu : Measure F} [mu.IsAddHaarMeasure] {Omega : Opens F}
    (k : ℝ) (u v : W1p mu Omega 2) :
    helmholtzWeightedH1Inner k (W12Complex.mk u 0) (W12Complex.mk v 0) =
      ((∫ x in (Omega : Set F), (⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
        k ^ 2 * W1p.value u x * W1p.value v x) ∂mu : ℝ) : ℂ) := by
  rw [helmholtzWeightedH1Inner_apply]
  have hg0 : W1p.gradient (0 : W1p mu Omega 2) = 0 := map_zero _
  have hv0 : W1p.value (0 : W1p mu Omega 2) = 0 := map_zero _
  have hmul_val : Integrable (fun x ↦ W1p.value u x * W1p.value v x) (mu.restrict Omega) :=
    (L2.integrable_inner (𝕜 := ℝ) (W1p.value v) (W1p.value u)).congr
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [RCLike.inner_apply, RCLike.conj_to_real])
  have hint_real : Integrable (fun x ↦ ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
        k ^ 2 * W1p.value u x * W1p.value v x) (mu.restrict Omega) :=
    ((L2.integrable_inner (W1p.gradient u) (W1p.gradient v)).add
      (hmul_val.const_mul (k ^ 2))).congr
      (Eventually.of_forall fun _ ↦ by rw [Pi.add_apply]; dsimp only; rw [mul_assoc])
  rw [show ((∫ x in (Omega : Set F), (⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
        k ^ 2 * W1p.value u x * W1p.value v x) ∂mu : ℝ) : ℂ) =
      ∫ x in (Omega : Set F), ((⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
        k ^ 2 * W1p.value u x * W1p.value v x : ℝ) : ℂ) ∂mu by
    simpa only [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.integral_comp_comm hint_real).symm]
  refine integral_congr_ae ?_
  filter_upwards [W12Complex.value_apply_ae (W12Complex.mk u 0),
    W12Complex.value_apply_ae (W12Complex.mk v 0), Lp.coeFn_zero F 2 (mu.restrict Omega),
    Lp.coeFn_zero ℝ 2 (mu.restrict Omega)] with x hvu hvv hg_zero hv_zero
  rw [W12Complex.re_mk, W12Complex.im_mk, hv0, hv_zero, Pi.zero_apply] at hvu hvv
  rw [sobolevComplexGradInner_def, W12Complex.gradRe_def, W12Complex.gradRe_def,
    W12Complex.gradIm_def, W12Complex.gradIm_def, W12Complex.re_mk, W12Complex.re_mk,
    W12Complex.im_mk, W12Complex.im_mk, hg0, hg_zero, Pi.zero_apply, hvu, hvv]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, inner_zero_left, inner_zero_right,
    sub_zero, Complex.conj_ofReal]; push_cast; ring
end ComplexSobolevForms
end Helmholtz
/-! ### 4. Canonical `C¹` embedding `W12Complex.ofContDiff` and operator complexification -/
namespace TauCeti.W12Complex
open TauCeti
section OfContDiffPolyhedron
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Finite ι]
private def w1pOfContDiffReal {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {g : F → ℝ} (hg : ContDiff ℝ 1 g) : W1p volume (openPolyhedronOpens ν c) 2 :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := openPolyhedronOpens ν c) (p := 2) isOpen_univ hg.contDiffOn
    hbdd.isCompact_closure subset_closure (subset_univ _)).choose
private lemma w1pOfContDiffReal_spec {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {g : F → ℝ} (hg : ContDiff ℝ 1 g) :
    W1p.value (w1pOfContDiffReal hbdd hg) =ᵐ[volume.restrict (openPolyhedron ν c)] g ∧
      W1p.gradient (w1pOfContDiffReal hbdd hg) =ᵐ[volume.restrict (openPolyhedron ν c)] ∇ g :=
  (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := openPolyhedronOpens ν c) (p := 2) isOpen_univ hg.contDiffOn
    hbdd.isCompact_closure subset_closure (subset_univ _)).choose_spec
/-- Canonical `C¹(F; ℂ)` embedding into `W12Complex` on a bounded open convex polyhedron. -/
def ofContDiff {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {u : F → ℂ} (hu : ContDiff ℝ 1 u) : W12Complex volume (openPolyhedronOpens ν c) :=
  mk (w1pOfContDiffReal hbdd (Complex.reCLM.contDiff.comp hu))
    (w1pOfContDiffReal hbdd (Complex.imCLM.contDiff.comp hu))
/-- Value of `W12Complex.ofContDiff` agrees almost everywhere on `openPolyhedron ν c` with `u`. -/
theorem value_ofContDiff_ae {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {u : F → ℂ} (hu : ContDiff ℝ 1 u) :
    value (ofContDiff hbdd hu) =ᵐ[
      volume.restrict (openPolyhedron ν c)] u := by
  filter_upwards [value_apply_ae (ofContDiff hbdd hu),
    (w1pOfContDiffReal_spec hbdd (Complex.reCLM.contDiff.comp hu)).1,
    (w1pOfContDiffReal_spec hbdd (Complex.imCLM.contDiff.comp hu)).1] with x hval hr hi
  rw [hval, ofContDiff, re_mk, im_mk, hr, hi]
  apply Complex.ext <;> simp
/-- Real weak gradient of `W12Complex.ofContDiff` agrees almost everywhere with `∇(Re u)`. -/
theorem gradRe_ofContDiff_ae {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {u : F → ℂ} (hu : ContDiff ℝ 1 u) :
    gradRe (ofContDiff hbdd hu) =ᵐ[volume.restrict (openPolyhedron ν c)]
      ∇ (fun x ↦ (u x).re) := by
  rw [gradRe_def, ofContDiff, re_mk]
  exact (w1pOfContDiffReal_spec hbdd (Complex.reCLM.contDiff.comp hu)).2
/-- Imaginary weak gradient of `W12Complex.ofContDiff` agrees almost everywhere with `∇(Im u)`. -/
theorem gradIm_ofContDiff_ae {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {u : F → ℂ} (hu : ContDiff ℝ 1 u) :
    gradIm (ofContDiff hbdd hu) =ᵐ[volume.restrict (openPolyhedron ν c)]
      ∇ (fun x ↦ (u x).im) := by
  rw [gradIm_def, ofContDiff, im_mk]
  exact (w1pOfContDiffReal_spec hbdd (Complex.imCLM.contDiff.comp hu)).2
/-- `ℂ`-additivity of `W12Complex.ofContDiff`. -/
theorem ofContDiff_add {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {u₁ u₂ : F → ℂ} (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) :
    ofContDiff hbdd (hu₁.add hu₂) =
      ofContDiff hbdd hu₁ + ofContDiff hbdd hu₂ := by
  refine ext_value ?_
  rw [show value (ofContDiff hbdd hu₁ + ofContDiff hbdd hu₂) =
    value (ofContDiff hbdd hu₁) +
      value (ofContDiff hbdd hu₂) from valueL.map_add _ _]
  apply Lp.ext
  filter_upwards [value_ofContDiff_ae hbdd (hu₁.add hu₂),
    Lp.coeFn_add (value (ofContDiff hbdd hu₁))
      (value (ofContDiff hbdd hu₂)), value_ofContDiff_ae hbdd hu₁,
    value_ofContDiff_ae hbdd hu₂] with x h12 hadd h1 h2
  rw [h12, hadd, Pi.add_apply, h1, h2]
/-- `ℂ`-homogeneity of `W12Complex.ofContDiff`. -/
theorem ofContDiff_smul {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    (α : ℂ) {u : F → ℂ} (hu : ContDiff ℝ 1 u) :
    ofContDiff hbdd (hu.const_smul α) = α • ofContDiff hbdd hu := by
  refine ext_value ?_
  rw [show value (α • ofContDiff hbdd hu) =
    α • value (ofContDiff hbdd hu) from valueL.map_smul α _]
  apply Lp.ext
  filter_upwards [value_ofContDiff_ae hbdd (hu.const_smul α),
    Lp.coeFn_smul α (value (ofContDiff hbdd hu)),
    value_ofContDiff_ae hbdd hu] with x hsm1 hsm2 hv
  rw [hsm1, hsm2, Pi.smul_apply, hv]
end OfContDiffPolyhedron

section LiftOperatorHelper
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
private lemma complex_smul_re_im (c : ℂ) (a b : ℝ) :
    ((c.re * a - c.im * b : ℝ) : ℂ) + Complex.I * ((c.im * a + c.re * b : ℝ) : ℂ) =
      c * ((a : ℂ) + Complex.I * (b : ℂ)) := by apply Complex.ext <;> simp; ring
private def liftW1pToComplexRealL {Omega : Opens F} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : W1p volume Omega 2 →L[ℝ] Lp ℝ 2 μ) : W12Complex volume Omega →L[ℝ] Lp ℂ 2 μ :=
  (Complex.ofRealCLM.compLpL 2 μ).comp (T.comp reL) +
    (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 μ).comp (T.comp imL)
private lemma liftW1pToComplexRealL_apply_eq {Omega : Opens F} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (T : W1p volume Omega 2 →L[ℝ] Lp ℝ 2 μ) (u : W12Complex volume Omega) :
    liftW1pToComplexRealL T u = Complex.ofRealCLM.compLpL 2 μ (T u.re) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 μ (T u.im) := by
  simp [liftW1pToComplexRealL]
private lemma liftW1pToComplexRealL_apply_ae {Omega : Opens F} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (T : W1p volume Omega 2 →L[ℝ] Lp ℝ 2 μ) (u : W12Complex volume Omega) :
    ∀ᵐ x ∂μ, liftW1pToComplexRealL T u x = (T u.re x : ℂ) + Complex.I * (T u.im x : ℂ) := by
  rw [liftW1pToComplexRealL_apply_eq]
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 μ (T u.re))
      (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 μ (T u.im)),
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := μ) (T u.re),
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL (p := 2) (μ := μ)
      (T u.im)] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1]
  change (T u.re x : ℂ) +
    (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 μ (T u.im)) x = _
  rw [h2]; simp [Complex.real_smul, mul_comm]
private def liftW1pToComplexLpL {Omega : Opens F} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : W1p volume Omega 2 →L[ℝ] Lp ℝ 2 μ) : W12Complex volume Omega →L[ℂ] Lp ℂ 2 μ where
  toFun := liftW1pToComplexRealL T
  map_add' := (liftW1pToComplexRealL T).map_add
  map_smul' c u := by
    apply Lp.ext
    have hae_re : ⇑(T (c • u).re) =ᵐ[μ] fun x ↦ c.re * T u.re x - c.im * T u.im x := by
      rw [re_smul, map_sub, map_smul, map_smul]
      filter_upwards [Lp.coeFn_sub (c.re • T u.re) (c.im • T u.im),
        Lp.coeFn_smul c.re (T u.re), Lp.coeFn_smul c.im (T u.im)] with x hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hae_im : ⇑(T (c • u).im) =ᵐ[μ] fun x ↦ c.im * T u.re x + c.re * T u.im x := by
      rw [im_smul, map_add, map_smul, map_smul]
      filter_upwards [Lp.coeFn_add (c.im • T u.re) (c.re • T u.im),
        Lp.coeFn_smul c.im (T u.re), Lp.coeFn_smul c.re (T u.im)] with x ha h1 h2
      rw [ha, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    filter_upwards [liftW1pToComplexRealL_apply_ae T (c • u),
      Lp.coeFn_smul c (liftW1pToComplexRealL T u),
      liftW1pToComplexRealL_apply_ae T u, hae_re, hae_im] with x hcu hsm hu hr hi
    change liftW1pToComplexRealL T (c • u) x = (c • liftW1pToComplexRealL T u) x
    rw [hcu, hr, hi, hsm, Pi.smul_apply, smul_eq_mul, hu]
    exact complex_smul_re_im c (T u.re x) (T u.im x)
  cont := (liftW1pToComplexRealL T).continuous
end LiftOperatorHelper

/-! ### 5. Complex Sobolev polyhedral traces and variational Green's identity -/
section PolyhedronComplexTraces
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {ι : Type*} [Finite ι]
/-- **Complex polyhedral frontier trace operator** on a bounded open convex polyhedron. -/
def polyhedronFrontierTrace {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) : W12Complex volume (openPolyhedronOpens ν c) →L[ℂ]
      Lp ℂ 2 ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c))) :=
  liftW1pToComplexLpL (W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top hbdd)
theorem polyhedronFrontierTrace_def {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (u : W12Complex volume (openPolyhedronOpens ν c)) :
    polyhedronFrontierTrace hbdd u = Complex.ofRealCLM.compLpL 2
        ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c)))
        (W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top hbdd u.re) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2
        ((μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c)))
        (W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top hbdd u.im) :=
  liftW1pToComplexRealL_apply_eq _ u
/-- Real-and-imaginary a.e. decomposition of `W12Complex.polyhedronFrontierTrace`. -/
theorem polyhedronFrontierTrace_apply_ae {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (u : W12Complex volume (openPolyhedronOpens ν c)) :
    ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c)),
      polyhedronFrontierTrace hbdd u x =
        (W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top hbdd u.re x : ℂ) + Complex.I *
            (W1p.polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top hbdd u.im x : ℂ) :=
  liftW1pToComplexRealL_apply_ae _ u
/-- **Classical boundary consistency of `W12Complex.polyhedronFrontierTrace`.** -/
theorem polyhedronFrontierTrace_ae_eq_of_continuousOn {ν : ι → F}
    {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    {u : W12Complex volume (openPolyhedronOpens ν c)} {f : F → ℂ}
    (hf : ContinuousOn f (closure (openPolyhedron ν c)))
    (hu : value u =ᵐ[volume.restrict (openPolyhedron ν c)] f) :
    polyhedronFrontierTrace hbdd u =ᵐ[
      (μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c))] f := by
  have hre : W1p.value u.re =ᵐ[volume.restrict (openPolyhedron ν c)] fun x ↦ (f x).re := by
    filter_upwards [re_value_apply_ae u, hu] with x h1 h2; rw [← h1, h2]
  have him : W1p.value u.im =ᵐ[volume.restrict (openPolyhedron ν c)] fun x ↦ (f x).im := by
    filter_upwards [im_value_apply_ae u, hu] with x h1 h2; rw [← h1, h2]
  filter_upwards [polyhedronFrontierTrace_apply_ae hbdd u,
    W1p.polyhedronFrontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
      hbdd (Complex.continuous_re.comp_continuousOn hf) hre,
    W1p.polyhedronFrontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
      hbdd (Complex.continuous_im.comp_continuousOn hf) him] with x hx hr hi
  rw [hx, hr, hi]; apply Complex.ext <;> simp
/-- Frontier trace of `W12Complex.ofContDiff hbdd hu` equals `u` almost everywhere on `∂Ω`. -/
theorem polyhedronFrontierTrace_ofContDiff_ae {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {u : F → ℂ} (hu : ContDiff ℝ 1 u) :
    polyhedronFrontierTrace hbdd (ofContDiff hbdd hu) =ᵐ[
      (μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c))] u :=
  polyhedronFrontierTrace_ae_eq_of_continuousOn hbdd hu.continuous.continuousOn
    (value_ofContDiff_ae hbdd hu)
/-- **Complex `i`-th facet trace operator** on a bounded open convex polyhedron. -/
def polyhedronFacetTrace {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (i : ι) :
    W12Complex volume (openPolyhedronOpens ν c) →L[ℂ]
      Lp ℂ 2 ((μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i)) :=
  liftW1pToComplexLpL (W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top hbdd i)
theorem polyhedronFacetTrace_def {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (i : ι)
    (u : W12Complex volume (openPolyhedronOpens ν c)) : polyhedronFacetTrace hbdd i u =
      Complex.ofRealCLM.compLpL 2
        ((μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i))
        (W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top hbdd i u.re) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2
        ((μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i))
        (W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top hbdd i u.im) :=
  liftW1pToComplexRealL_apply_eq _ u
/-- Decomposition of `W12Complex.polyhedronFacetTrace` into real and imaginary facet traces. -/
theorem polyhedronFacetTrace_apply_ae {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (i : ι)
    (u : W12Complex volume (openPolyhedronOpens ν c)) :
    ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i),
      polyhedronFacetTrace hbdd i u x =
        (W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top hbdd i u.re x : ℂ) + Complex.I *
            (W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top hbdd i u.im x : ℂ) :=
  liftW1pToComplexRealL_apply_ae _ u
/-- On `polyhedronFacet ν c i`, `polyhedronFacetTrace` agrees a.e. with frontier trace. -/
theorem polyhedronFacetTrace_ae_eq_polyhedronFrontierTrace {ν : ι → F}
    {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c)) (i : ι)
    (u : W12Complex volume (openPolyhedronOpens ν c)) :
    polyhedronFacetTrace hbdd i u =ᵐ[
      (μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i)]
      polyhedronFrontierTrace hbdd u := by
  filter_upwards [polyhedronFacetTrace_apply_ae hbdd i u,
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (polyhedronFrontierTrace_apply_ae hbdd u),
    W1p.polyhedronFacetTrace_ae_eq_polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top hbdd i
      u.re,
    W1p.polyhedronFacetTrace_ae_eq_polyhedronFrontierTrace (p := 2) ENNReal.ofNat_ne_top hbdd i
      u.im] with x h1 h2 hr hi
  rw [h1, h2, hr, hi]
/-- **Classical boundary consistency of `W12Complex.polyhedronFacetTrace`.** -/
theorem polyhedronFacetTrace_ae_eq_of_continuousOn {ν : ι → F}
    {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c)) (i : ι)
    {u : W12Complex volume (openPolyhedronOpens ν c)} {f : F → ℂ}
    (hf : ContinuousOn f (closure (openPolyhedron ν c)))
    (hu : value u =ᵐ[volume.restrict (openPolyhedron ν c)] f) :
    polyhedronFacetTrace hbdd i u =ᵐ[
      (μHE[finrank ℝ F - 1] : Measure F).restrict (polyhedronFacet ν c i)] f :=
  (polyhedronFacetTrace_ae_eq_polyhedronFrontierTrace hbdd i u).trans <|
    ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (polyhedronFrontierTrace_ae_eq_of_continuousOn hbdd hf hu)
end PolyhedronComplexTraces
end TauCeti.W12Complex
namespace Helmholtz
open TauCeti
section PolyhedronComplexTracesAndHelmholtz
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {ι : Type*} [Finite ι]
/-- **Zero-trace characterization of `w12ZeroSubmodule` on bounded open convex polyhedra.** -/
theorem mem_w12ZeroSubmodule_iff_polyhedronFrontierTrace_eq_zero {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (u : W12Complex volume (openPolyhedronOpens ν c)) :
    u ∈ w12ZeroSubmodule volume (openPolyhedronOpens ν c) ↔
      W12Complex.polyhedronFrontierTrace hbdd u = 0 := by
  rw [mem_w12ZeroSubmodule_iff,
    W1p.mem_w1p0Submodule_openPolyhedron_iff_polyhedronFrontierTrace_eq_zero
      ENNReal.ofNat_ne_top hbdd u.re,
    W1p.mem_w1p0Submodule_openPolyhedron_iff_polyhedronFrontierTrace_eq_zero
      ENNReal.ofNat_ne_top hbdd u.im]
  refine ⟨fun ⟨hr, hi⟩ ↦ by
      rw [W12Complex.polyhedronFrontierTrace_def, hr, hi, map_zero, map_zero, add_zero],
    fun h0 ↦ ⟨Lp.eq_zero_iff_ae_eq_zero.2 ?_, Lp.eq_zero_iff_ae_eq_zero.2 ?_⟩⟩
  · filter_upwards [W12Complex.polyhedronFrontierTrace_apply_ae hbdd u,
      Lp.eq_zero_iff_ae_eq_zero.1 h0] with x hx hzx
    simpa using congrArg Complex.re (hx.symm.trans hzx)
  · filter_upwards [W12Complex.polyhedronFrontierTrace_apply_ae hbdd u,
      Lp.eq_zero_iff_ae_eq_zero.1 h0] with x hx hzx
    simpa using congrArg Complex.im (hx.symm.trans hzx)
/-- **Facet zero-trace characterization of `w12ZeroSubmodule` on convex polyhedra.** -/
theorem mem_w12ZeroSubmodule_iff_forall_polyhedronFacetTrace_eq_zero {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (u : W12Complex volume (openPolyhedronOpens ν c)) :
    u ∈ w12ZeroSubmodule volume (openPolyhedronOpens ν c) ↔
      ∀ i, W12Complex.polyhedronFacetTrace hbdd i u = 0 := by
  rw [mem_w12ZeroSubmodule_iff,
    W1p.mem_w1p0Submodule_openPolyhedron_iff_forall_polyhedronFacetTrace_eq_zero
      ENNReal.ofNat_ne_top hbdd u.re,
    W1p.mem_w1p0Submodule_openPolyhedron_iff_forall_polyhedronFacetTrace_eq_zero
      ENNReal.ofNat_ne_top hbdd u.im]
  refine ⟨fun ⟨hr, hi⟩ i ↦ by
      rw [W12Complex.polyhedronFacetTrace_def, hr i, hi i, map_zero, map_zero, add_zero],
    fun hall ↦ ⟨fun i ↦ Lp.eq_zero_iff_ae_eq_zero.2 ?_, fun i ↦ Lp.eq_zero_iff_ae_eq_zero.2 ?_⟩⟩
  · filter_upwards [W12Complex.polyhedronFacetTrace_apply_ae hbdd i u,
      Lp.eq_zero_iff_ae_eq_zero.1 (hall i)] with x hx hzx
    simpa using congrArg Complex.re (hx.symm.trans hzx)
  · filter_upwards [W12Complex.polyhedronFacetTrace_apply_ae hbdd i u,
      Lp.eq_zero_iff_ae_eq_zero.1 (hall i)] with x hx hzx
    simpa using congrArg Complex.im (hx.symm.trans hzx)
/-- **Helmholtz interior impedance sesquilinear form** on `W^{1,2}(Ω; ℂ)`. -/
def helmholtzImpedanceForm {ν : ι → F} {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    (k : ℝ) : W12Complex volume (openPolyhedronOpens ν c) →L[ℂ]
      W12Complex volume (openPolyhedronOpens ν c) →L⋆[ℂ] ℂ := (innerSLFlip ℂ).bilinearComp
      (W12Complex.gradComplexL (mu := volume) (Omega := openPolyhedronOpens ν c))
      (W12Complex.gradComplexL (mu := volume) (Omega := openPolyhedronOpens ν c)) -
    (k ^ 2 : ℂ) • (innerSLFlip ℂ).bilinearComp
      (W12Complex.valueL (mu := volume) (Omega := openPolyhedronOpens ν c))
      (W12Complex.valueL (mu := volume) (Omega := openPolyhedronOpens ν c)) -
    (Complex.I * (k : ℂ)) • (innerSLFlip ℂ).bilinearComp
      (W12Complex.polyhedronFrontierTrace hbdd) (W12Complex.polyhedronFrontierTrace hbdd)
/-- Explicit integral formula for `Helmholtz.helmholtzImpedanceForm`. -/
theorem helmholtzImpedanceForm_apply {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (k : ℝ)
    (u v : W12Complex volume (openPolyhedronOpens ν c)) : helmholtzImpedanceForm hbdd k u v =
      (∫ x in openPolyhedron ν c, (sobolevComplexGradInner u v x -
          (k ^ 2 : ℂ) * W12Complex.value u x * starRingEnd ℂ (W12Complex.value v x))) -
        Complex.I * (k : ℂ) * ∫ x in frontier (openPolyhedron ν c),
          W12Complex.polyhedronFrontierTrace hbdd u x *
            starRingEnd ℂ (W12Complex.polyhedronFrontierTrace hbdd v x) ∂μHE[finrank ℝ F - 1] := by
  have h1 : helmholtzImpedanceForm hbdd k u v =
      innerSLFlip ℂ (W12Complex.gradComplexL u) (W12Complex.gradComplexL v) -
        (k ^ 2 : ℂ) * innerSLFlip ℂ (W12Complex.value u) (W12Complex.value v) -
        (Complex.I * (k : ℂ)) * innerSLFlip ℂ (W12Complex.polyhedronFrontierTrace hbdd u)
          (W12Complex.polyhedronFrontierTrace hbdd v) := rfl
  rw [h1, innerSLFlip_gradComplexL_eq_integral u v,
    innerSLFlip_Lp_complex_eq_integral (W12Complex.value u) (W12Complex.value v),
    innerSLFlip_Lp_complex_eq_integral (W12Complex.polyhedronFrontierTrace hbdd u)
      (W12Complex.polyhedronFrontierTrace hbdd v), ← integral_const_mul (k ^ 2 : ℂ),
    ← integral_sub (integrable_sobolevComplexGradInner u v)
      ((integrable_value_mul_conj u v).const_mul (k ^ 2 : ℂ))]
  refine congrArg (fun z ↦ z - _) (integral_congr_ae (Eventually.of_forall fun _ ↦ ?_))
  change _ - _ * _ = _; ring
/-- Exact diagonal evaluation of `helmholtzImpedanceForm`. -/
theorem helmholtzImpedanceForm_self {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (k : ℝ)
    (v : W12Complex volume (openPolyhedronOpens ν c)) : helmholtzImpedanceForm hbdd k v v =
      ((‖W12Complex.gradRe v‖ ^ 2 + ‖W12Complex.gradIm v‖ ^ 2 -
          k ^ 2 * ‖W12Complex.value v‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * (k : ℂ) * (‖W12Complex.polyhedronFrontierTrace hbdd v‖ ^ 2 : ℂ) := by
  have h1 : helmholtzImpedanceForm hbdd k v v =
      ⟪W12Complex.gradComplexL v, W12Complex.gradComplexL v⟫_ℂ -
        (k ^ 2 : ℂ) * ⟪W12Complex.value v, W12Complex.value v⟫_ℂ -
        (Complex.I * (k : ℂ)) * ⟪W12Complex.polyhedronFrontierTrace hbdd v,
          W12Complex.polyhedronFrontierTrace hbdd v⟫_ℂ := rfl
  rw [h1, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  have hg : ‖W12Complex.gradComplexL v‖ ^ 2 =
      ‖W12Complex.gradRe v‖ ^ 2 + ‖W12Complex.gradIm v‖ ^ 2 := by
    rw [WithLp.complexification_norm_sq_eq, W12Complex.re_gradComplexL, W12Complex.im_gradComplexL]
  have hsub : (‖W12Complex.gradComplexL v‖ : ℂ) ^ 2 -
      (k : ℂ) ^ 2 * (‖W12Complex.value v‖ : ℂ) ^ 2 -
        (Complex.I * (k : ℂ)) * (‖W12Complex.polyhedronFrontierTrace hbdd v‖ : ℂ) ^ 2 =
      ((‖W12Complex.gradRe v‖ ^ 2 + ‖W12Complex.gradIm v‖ ^ 2 -
          k ^ 2 * ‖W12Complex.value v‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * (k : ℂ) * (‖W12Complex.polyhedronFrontierTrace hbdd v‖ ^ 2 : ℂ) := by
    push_cast [← hg]; ring
  simpa using hsub
/-- Real-part identity for `helmholtzImpedanceForm` on the diagonal. -/
theorem re_helmholtzImpedanceForm_self {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (k : ℝ)
    (v : W12Complex volume (openPolyhedronOpens ν c)) : (helmholtzImpedanceForm hbdd k v v).re =
      ‖W12Complex.gradRe v‖ ^ 2 + ‖W12Complex.gradIm v‖ ^ 2 -
        k ^ 2 * ‖W12Complex.value v‖ ^ 2 := by
  rw [helmholtzImpedanceForm_self, show (‖W12Complex.polyhedronFrontierTrace hbdd v‖ : ℂ) ^ 2 =
      ((‖W12Complex.polyhedronFrontierTrace hbdd v‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    mul_assoc, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
/-- **Coercive `k`-shifted Gårding inequality** for `helmholtzImpedanceForm` on `W12Complex`. -/
theorem garding_helmholtzImpedanceForm {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (k : ℝ)
    (v : W12Complex volume (openPolyhedronOpens ν c)) : ‖v‖ ^ 2 ≤
      (helmholtzImpedanceForm hbdd k v v).re + (k ^ 2 + 1) * ‖W12Complex.value v‖ ^ 2 := by
  rw [W12Complex.norm_sq_eq_value_grad, re_helmholtzImpedanceForm_self]; linarith
/-- **Imaginary-part boundary absorption identity** for `helmholtzImpedanceForm`. -/
theorem im_helmholtzImpedanceForm_self {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (k : ℝ)
    (v : W12Complex volume (openPolyhedronOpens ν c)) : (helmholtzImpedanceForm hbdd k v v).im =
      -k * ‖W12Complex.polyhedronFrontierTrace hbdd v‖ ^ 2 := by
  rw [helmholtzImpedanceForm_self, show (‖W12Complex.polyhedronFrontierTrace hbdd v‖ : ℂ) ^ 2 =
      ((‖W12Complex.polyhedronFrontierTrace hbdd v‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    mul_assoc, ← Complex.ofReal_mul, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
/-- **Boundary absorption vanishing** when `helmholtzImpedanceForm hbdd k v v = 0` and `k ≠ 0`. -/
theorem mem_w12ZeroSubmodule_of_helmholtzImpedanceForm_self_eq_zero {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) {k : ℝ} (hk : k ≠ 0)
    {v : W12Complex volume (openPolyhedronOpens ν c)}
    (hv : helmholtzImpedanceForm hbdd k v v = 0) : W12Complex.polyhedronFrontierTrace hbdd v = 0 ∧
      v ∈ w12ZeroSubmodule volume (openPolyhedronOpens ν c) := by
  have him := im_helmholtzImpedanceForm_self hbdd k v
  rw [hv, Complex.zero_im] at him
  have hmul : k * ‖W12Complex.polyhedronFrontierTrace hbdd v‖ ^ 2 = 0 := by linarith
  have htr : W12Complex.polyhedronFrontierTrace hbdd v = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 hmul).resolve_left hk))
  exact ⟨htr, (mem_w12ZeroSubmodule_iff_polyhedronFrontierTrace_eq_zero hbdd v).2 htr⟩
private lemma dense_range_ofTestFunction_pair {ν : ι → F} {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) :
    DenseRange fun p : 𝓓((⊤ : Opens F), ℝ) × 𝓓((⊤ : Opens F), ℝ) ↦ W12Complex.mk
        (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 p.1))
        (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 p.2)) := by
  rw [Metric.denseRange_iff]; intro v ε hε
  have hd := Metric.denseRange_iff.1
    (W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron (p := 2) ENNReal.ofNat_ne_top hbdd)
  obtain ⟨φ₁, hφ₁⟩ := hd v.re (ε / 2) (half_pos hε)
  obtain ⟨φ₂, hφ₂⟩ := hd v.im (ε / 2) (half_pos hε)
  refine ⟨(φ₁, φ₂), ?_⟩; rw [dist_eq_norm] at hφ₁ hφ₂ ⊢
  set w₁ := W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ₁)
  set w₂ := W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ₂)
  have hsq : ‖v - W12Complex.mk w₁ w₂‖ ^ 2 ≤ (‖v.re - w₁‖ + ‖v.im - w₂‖) ^ 2 := by
    rw [W12Complex.norm_sq_eq, W12Complex.re_sub, W12Complex.im_sub,
      W12Complex.re_mk, W12Complex.im_mk]
    nlinarith [norm_nonneg (v.re - w₁), norm_nonneg (v.im - w₂)]
  nlinarith [norm_nonneg (v - W12Complex.mk w₁ w₂), norm_nonneg (v.re - w₁),
    norm_nonneg (v.im - w₂)]
private lemma helmholtzImpedanceForm_ofContDiff_testPair {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ}
    (hbdd : IsBounded (openPolyhedron ν c)) (k : ℝ) {u : F → ℂ} (hu : ContDiff ℝ 2 u)
    (p : 𝓓((⊤ : Opens F), ℝ) × 𝓓((⊤ : Opens F), ℝ)) :
    let wφ := W12Complex.mk
      (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 p.1))
      (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 p.2));
    helmholtzImpedanceForm hbdd k (W12Complex.ofContDiff hbdd (hu.of_le one_le_two)) wφ =
      (∫ x in openPolyhedron ν c, (-(complexLaplacian u x + (k ^ 2 : ℂ) * u x)) *
          starRingEnd ℂ (W12Complex.value wφ x)) + ∫ x in frontier (openPolyhedron ν c),
          impedanceTrace k (polyhedronOutwardNormal ν c x) u x *
            starRingEnd ℂ (W12Complex.polyhedronFrontierTrace hbdd wφ x)
              ∂μHE[finrank ℝ F - 1] := by
  intro wφ
  set uW := W12Complex.ofContDiff hbdd (hu.of_le one_le_two)
  let ψ : F → ℂ := fun x ↦ (p.1 x : ℂ) + Complex.I * (p.2 x : ℂ)
  have hψ : ContDiff ℝ 1 ψ := ((Complex.ofRealCLM.contDiff.comp p.1.contDiff).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp p.2.contDiff))).of_le (by simp)
  have hw_val : W12Complex.value wφ =ᵐ[volume.restrict (openPolyhedron ν c)] ψ := by
    filter_upwards [W12Complex.value_apply_ae wφ,
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
        (le_top : openPolyhedronOpens ν c ≤ ⊤) p.1,
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
        (le_top : openPolyhedronOpens ν c ≤ ⊤) p.2] with x h1 hr hi
    rw [h1, W12Complex.re_mk, W12Complex.im_mk, hr, hi]
  have hgrad_tf (φ : 𝓓((⊤ : Opens F), ℝ)) :
      W1p.gradient (W1p.restrictL (le_top : openPolyhedronOpens ν c ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =ᵐ[volume.restrict (openPolyhedron ν c)]
      ∇ (φ : F → ℝ) :=
    (W1p.gradient_restrictL_ae (le_top : openPolyhedronOpens ν c ≤ ⊤) _).trans
      (ae_restrict_of_ae_restrict_of_subset (subset_univ _)
        (W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) φ ▸
          gradientTestFunctionLp_apply_ae (mu := volume) 2 φ))
  have hw_re : W12Complex.gradRe wφ =ᵐ[volume.restrict (openPolyhedron ν c)]
      ∇ (fun x ↦ (ψ x).re) := by
    rw [W12Complex.gradRe_def, W12Complex.re_mk, show (fun x ↦ (ψ x).re) = (p.1 : F → ℝ) by
      ext x; simp [ψ]]; exact hgrad_tf p.1
  have hw_im : W12Complex.gradIm wφ =ᵐ[volume.restrict (openPolyhedron ν c)]
      ∇ (fun x ↦ (ψ x).im) := by
    rw [W12Complex.gradIm_def, W12Complex.im_mk, show (fun x ↦ (ψ x).im) = (p.2 : F → ℝ) by
      ext x; simp [ψ]]; exact hgrad_tf p.2
  have hw_tr := W12Complex.polyhedronFrontierTrace_ae_eq_of_continuousOn hbdd
    hψ.continuous.continuousOn hw_val
  have hu_tr := W12Complex.polyhedronFrontierTrace_ofContDiff_ae hbdd (hu.of_le one_le_two)
  rw [helmholtzImpedanceForm_apply,
    show ∫ x in openPolyhedron ν c, (sobolevComplexGradInner uW wφ x -
        (k ^ 2 : ℂ) * W12Complex.value uW x * starRingEnd ℂ (W12Complex.value wφ x)) =
      ∫ x in openPolyhedron ν c, (complexGradInner u ψ x -
        (k ^ 2 : ℂ) * u x * starRingEnd ℂ (ψ x)) by
      refine integral_congr_ae ?_
      filter_upwards [W12Complex.value_ofContDiff_ae hbdd (hu.of_le one_le_two), hw_val,
        W12Complex.gradRe_ofContDiff_ae hbdd (hu.of_le one_le_two),
        W12Complex.gradIm_ofContDiff_ae hbdd (hu.of_le one_le_two), hw_re, hw_im]
        with x huv hwv hugr hugi hwgr hwgi
      rw [sobolevComplexGradInner_def, complexGradInner_def, huv, hwv, hugr, hugi, hwgr, hwgi],
    show ∫ x in frontier (openPolyhedron ν c), W12Complex.polyhedronFrontierTrace hbdd uW x *
        starRingEnd ℂ (W12Complex.polyhedronFrontierTrace hbdd wφ x) ∂μHE[finrank ℝ F - 1] =
      ∫ x in frontier (openPolyhedron ν c), u x * starRingEnd ℂ (ψ x) ∂μHE[finrank ℝ F - 1] by
      refine integral_congr_ae ?_; filter_upwards [hu_tr, hw_tr] with x hut hwt; rw [hut, hwt],
    show ∫ x in openPolyhedron ν c, (-(complexLaplacian u x + (k ^ 2 : ℂ) * u x)) *
        starRingEnd ℂ (W12Complex.value wφ x) =
      ∫ x in openPolyhedron ν c, (-(complexLaplacian u x + (k ^ 2 : ℂ) * u x)) *
        starRingEnd ℂ (ψ x) by
      refine integral_congr_ae ?_; filter_upwards [hw_val] with x hwv; rw [hwv],
    show ∫ x in frontier (openPolyhedron ν c),
        impedanceTrace k (polyhedronOutwardNormal ν c x) u x *
          starRingEnd ℂ (W12Complex.polyhedronFrontierTrace hbdd wφ x) ∂μHE[finrank ℝ F - 1] =
      ∫ x in frontier (openPolyhedron ν c), impedanceTrace k (polyhedronOutwardNormal ν c x) u x *
          starRingEnd ℂ (ψ x) ∂μHE[finrank ℝ F - 1] by
      refine integral_congr_ae ?_; filter_upwards [hw_tr] with x hwt; rw [hwt]]
  have hint_lap : IntegrableOn (fun x ↦ complexLaplacian u x * starRingEnd ℂ (ψ x))
      (openPolyhedron ν c) volume := integrableOn_openPolyhedron_of_continuous hbdd
    ((continuous_complexLaplacian hu).mul (Complex.continuous_conj.comp hψ.continuous))
  have hint_cgi : IntegrableOn (fun x ↦ complexGradInner u ψ x) (openPolyhedron ν c) volume :=
    integrableOn_openPolyhedron_of_continuous hbdd
      (continuous_complexGradInner (hu.of_le one_le_two) hψ)
  have hint_k2 : IntegrableOn (fun x ↦ (k ^ 2 : ℂ) * u x * starRingEnd ℂ (ψ x))
      (openPolyhedron ν c) volume := integrableOn_openPolyhedron_of_continuous hbdd
    (((continuous_const : Continuous fun _ : F ↦ (k ^ 2 : ℂ)).mul hu.continuous).mul
      (Complex.continuous_conj.comp hψ.continuous))
  have hgreen_split : ∫ x in openPolyhedron ν c, complexGradInner u ψ x =
      (∫ x in frontier (openPolyhedron ν c),
          complexNormalDeriv (polyhedronOutwardNormal ν c x) u x *
            starRingEnd ℂ (ψ x) ∂μHE[finrank ℝ F - 1]) -
        ∫ x in openPolyhedron ν c, complexLaplacian u x * starRingEnd ℂ (ψ x) := by
    rw [← setIntegral_openPolyhedron_complex_green_first_frontier hν hdist c hbdd hu hψ,
      integral_add hint_lap hint_cgi]; ring
  have hint_uψ_bdry : IntegrableOn (fun x ↦ u x * starRingEnd ℂ (ψ x))
      (frontier (openPolyhedron ν c)) μHE[finrank ℝ F - 1] := by
    have hcont := hu.continuous.mul (Complex.continuous_conj.comp hψ.continuous)
    obtain ⟨M_p, hMp⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    exact integrableOn_frontier_openPolyhedron_of_bounded hν hdist hbdd
      hcont.aestronglyMeasurable fun x hx ↦ hMp x (frontier_subset_closure hx)
  have hn : IntegrableOn (fun x ↦ -(complexLaplacian u x * starRingEnd ℂ (ψ x)))
      (openPolyhedron ν c) volume := hint_lap.neg
  have hbulk_comb : -(∫ x in openPolyhedron ν c, complexLaplacian u x * starRingEnd ℂ (ψ x)) -
        (∫ x in openPolyhedron ν c, (k ^ 2 : ℂ) * u x * starRingEnd ℂ (ψ x)) =
      ∫ x in openPolyhedron ν c, (-(complexLaplacian u x + (k ^ 2 : ℂ) * u x)) *
        starRingEnd ℂ (ψ x) := by
    rw [← integral_neg, ← integral_sub hn hint_k2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hbdry_comb : (∫ x in frontier (openPolyhedron ν c),
        complexNormalDeriv (polyhedronOutwardNormal ν c x) u x *
          starRingEnd ℂ (ψ x) ∂μHE[finrank ℝ F - 1]) -
      Complex.I * (k : ℂ) * (∫ x in frontier (openPolyhedron ν c),
          u x * starRingEnd ℂ (ψ x) ∂μHE[finrank ℝ F - 1]) = ∫ x in frontier (openPolyhedron ν c),
        impedanceTrace k (polyhedronOutwardNormal ν c x) u x *
          starRingEnd ℂ (ψ x) ∂μHE[finrank ℝ F - 1] := by
    have hcnd : IntegrableOn
        (fun x ↦ complexNormalDeriv (polyhedronOutwardNormal ν c x) u x * starRingEnd ℂ (ψ x))
        (frontier (openPolyhedron ν c)) μHE[finrank ℝ F - 1] :=
      integrableOn_frontier_complexNormalDeriv_mul hν hdist hbdd (hu.of_le one_le_two)
        (Complex.continuous_conj.comp hψ.continuous)
    rw [← integral_const_mul, ← integral_sub hcnd (hint_uψ_bdry.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [impedanceTrace_def]; ring
  rw [integral_sub hint_cgi hint_k2, hgreen_split]
  linear_combination hbulk_comb + hbdry_comb
/-- **Variational Green's Identity for the Helmholtz Impedance Form (`W12Complex` test space).** -/
theorem helmholtzImpedanceForm_ofContDiff_left {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    (k : ℝ) {u : F → ℂ} (hu : ContDiff ℝ 2 u) (v : W12Complex volume (openPolyhedronOpens ν c)) :
    helmholtzImpedanceForm hbdd k (W12Complex.ofContDiff hbdd (hu.of_le one_le_two)) v =
      (∫ x in openPolyhedron ν c, (-(complexLaplacian u x + (k ^ 2 : ℂ) * u x)) *
            starRingEnd ℂ (W12Complex.value v x)) + ∫ x in frontier (openPolyhedron ν c),
          impedanceTrace k (polyhedronOutwardNormal ν c x) u x *
            starRingEnd ℂ (W12Complex.polyhedronFrontierTrace hbdd v x) ∂μHE[finrank ℝ F - 1] := by
  let _ : Fintype ι := Fintype.ofFinite ι
  set σ := (μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c))
  have hK := hbdd.isCompact_closure
  have : IsFiniteMeasure (volume.restrict (openPolyhedronOpens ν c : Set F)) :=
    ⟨lt_of_le_of_lt (by rw [Measure.restrict_apply_univ]; exact measure_mono subset_closure)
      hK.measure_lt_top⟩
  have : IsFiniteMeasure σ := ⟨by
    rw [Measure.restrict_apply_univ,
      euclideanHausdorffMeasure_frontier_openPolyhedron_eq_sum hν hdist c]
    exact ENNReal.sum_lt_top.2 fun i _ ↦
      euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd i⟩
  set f_bulk : F → ℂ := fun x ↦ -(complexLaplacian u x + (k ^ 2 : ℂ) * u x)
  have hf_cont : Continuous f_bulk :=
    ((continuous_complexLaplacian hu).add (continuous_const.mul hu.continuous)).neg
  obtain ⟨M_f, hMf⟩ := hK.exists_bound_of_continuousOn hf_cont.continuousOn
  have hf_lp : MemLp f_bulk 2 (volume.restrict (openPolyhedronOpens ν c : Set F)) :=
    MemLp.of_bound hf_cont.aestronglyMeasurable M_f
      ((ae_restrict_iff' (isOpen_openPolyhedron ν c).measurableSet).2
        (Eventually.of_forall fun x hx ↦ hMf x (subset_closure hx)))
  set g_bdry : F → ℂ := fun x ↦ impedanceTrace k (polyhedronOutwardNormal ν c x) u x
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    ((Complex.reCLM.contDiff.comp (hu.of_le one_le_two)).continuous_gradient
      one_ne_zero).continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn
    ((Complex.imCLM.contDiff.comp (hu.of_le one_le_two)).continuous_gradient
      one_ne_zero).continuousOn
  obtain ⟨M₃, hM₃⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
  have hg_lp : MemLp g_bdry 2 σ := by
    refine MemLp.of_bound ((measurable_complexNormalDeriv_outward ν c (hu.of_le one_le_two)).sub
        (measurable_const.mul hu.continuous.measurable)).aestronglyMeasurable
      (|M₁| + |M₂| + |k| * |M₃|)
      ((ae_restrict_iff' isClosed_frontier.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_))
    have hcl := frontier_subset_closure hx
    calc ‖g_bdry x‖ ≤ ‖complexNormalDeriv (polyhedronOutwardNormal ν c x) u x‖ +
          ‖Complex.I * (k : ℂ) * u x‖ := norm_sub_le _ _
      _ = ‖complexNormalDeriv (polyhedronOutwardNormal ν c x) u x‖ + |k| * ‖u x‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (|M₁| + |M₂|) + |k| * |M₃| :=
          add_le_add (norm_complexNormalDeriv_polyhedronOutwardNormal_le hν (hM₁ x hcl) (hM₂ x hcl))
            (mul_le_mul_of_nonneg_left ((hM₃ x hcl).trans (le_abs_self M₃)) (abs_nonneg k))
      _ = |M₁| + |M₂| + |k| * |M₃| := by ring
  let R_bulk : W12Complex volume (openPolyhedronOpens ν c) →L⋆[ℂ] ℂ :=
    (innerSLFlip ℂ (hf_lp.toLp f_bulk)).comp
      (W12Complex.valueL (mu := volume) (Omega := openPolyhedronOpens ν c))
  let R_bdry : W12Complex volume (openPolyhedronOpens ν c) →L⋆[ℂ] ℂ :=
    (innerSLFlip ℂ (hg_lp.toLp g_bdry)).comp (W12Complex.polyhedronFrontierTrace hbdd)
  have hrhs_eq : ∀ w : W12Complex volume (openPolyhedronOpens ν c),
      (∫ x in openPolyhedron ν c, f_bulk x * starRingEnd ℂ (W12Complex.value w x)) +
        (∫ x in frontier (openPolyhedron ν c),
          g_bdry x * starRingEnd ℂ (W12Complex.polyhedronFrontierTrace hbdd w x)
            ∂μHE[finrank ℝ F - 1]) = R_bulk w + R_bdry w := fun w ↦ by
    have hb1 : R_bulk w =
        ∫ x in openPolyhedron ν c, f_bulk x * starRingEnd ℂ (W12Complex.value w x) := by
      rw [ContinuousLinearMap.comp_apply, W12Complex.valueL_apply,
        innerSLFlip_Lp_complex_eq_integral]
      refine integral_congr_ae ?_; filter_upwards [hf_lp.coeFn_toLp] with x hx; rw [hx]
    have hb2 : R_bdry w = ∫ x in frontier (openPolyhedron ν c),
        g_bdry x * starRingEnd ℂ (W12Complex.polyhedronFrontierTrace hbdd w x)
          ∂μHE[finrank ℝ F - 1] := by
      rw [ContinuousLinearMap.comp_apply, innerSLFlip_Lp_complex_eq_integral]
      refine integral_congr_ae ?_; filter_upwards [hg_lp.coeFn_toLp] with x hx; rw [hx]
    rw [hb1, hb2]
  have hclosed : IsClosed {w : W12Complex volume (openPolyhedronOpens ν c) |
      helmholtzImpedanceForm hbdd k (W12Complex.ofContDiff hbdd (hu.of_le one_le_two)) w =
        (∫ x in openPolyhedron ν c, f_bulk x * starRingEnd ℂ (W12Complex.value w x)) +
          ∫ x in frontier (openPolyhedron ν c), g_bdry x *
            starRingEnd ℂ (W12Complex.polyhedronFrontierTrace hbdd w x) ∂μHE[finrank ℝ F - 1]} := by
    simp_rw [hrhs_eq]
    exact isClosed_eq
      (helmholtzImpedanceForm hbdd k (W12Complex.ofContDiff hbdd (hu.of_le one_le_two))).continuous
      (R_bulk.continuous.add R_bdry.continuous)
  exact DenseRange.induction_on (dense_range_ofTestFunction_pair hbdd) v hclosed
    (helmholtzImpedanceForm_ofContDiff_testPair hν hdist hbdd k hu)
/-- **Weak PDE consistency corollary:** if `u ∈ C²(F; ℂ)` solves `-(Δ_ℂ u + k² u) = f` on `Ω`
and `impedanceTrace k (polyhedronOutwardNormal ν c x) u x = g x` almost everywhere on `∂Ω`, then
`W12Complex.ofContDiff hbdd (hu.of_le one_le_two)` satisfies the interior impedance weak
formulation against every `v ∈ W^{1,2}(Ω; ℂ)`. -/
theorem helmholtzImpedanceForm_eq_of_pde {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    (k : ℝ) {u f g : F → ℂ} (hu : ContDiff ℝ 2 u)
    (hf : ∀ x ∈ openPolyhedron ν c, -(complexLaplacian u x + (k ^ 2 : ℂ) * u x) = f x)
    (hg : ∀ᵐ x ∂(μHE[finrank ℝ F - 1] : Measure F).restrict (frontier (openPolyhedron ν c)),
      impedanceTrace k (polyhedronOutwardNormal ν c x) u x = g x)
    (v : W12Complex volume (openPolyhedronOpens ν c)) :
    helmholtzImpedanceForm hbdd k (W12Complex.ofContDiff hbdd (hu.of_le one_le_two)) v =
      (∫ x in openPolyhedron ν c, f x * starRingEnd ℂ (W12Complex.value v x)) +
        ∫ x in frontier (openPolyhedron ν c), g x *
          starRingEnd ℂ (W12Complex.polyhedronFrontierTrace hbdd v x) ∂μHE[finrank ℝ F - 1] := by
  rw [helmholtzImpedanceForm_ofContDiff_left hν hdist hbdd k hu v]; congr 1
  · exact setIntegral_congr_ae (isOpen_openPolyhedron ν c).measurableSet
      (Eventually.of_forall fun x hx ↦ by rw [hf x hx])
  · refine integral_congr_ae ?_; filter_upwards [hg] with x hx; rw [hx]
/-- **Residual form of the variational Green identity:** for every `u ∈ C²(F; ℂ)` and every `v ∈
W^{1,2}(Ω; ℂ)`, `∫_Ω (Δ_ℂ u + k² u) conj(v) - ∫_{∂Ω} (∂_n - i k) u conj(T_{∂Ω} v) dμHE[n - 1] =
-helmholtzImpedanceForm hbdd k (ofContDiff u) v`. -/
theorem helmholtz_residual_eq_neg_helmholtzImpedanceForm {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) {c : ι → ℝ} (hbdd : IsBounded (openPolyhedron ν c))
    (k : ℝ) {u : F → ℂ} (hu : ContDiff ℝ 2 u) (v : W12Complex volume (openPolyhedronOpens ν c)) :
    (∫ x in openPolyhedron ν c,
        (complexLaplacian u x + (k ^ 2 : ℂ) * u x) * starRingEnd ℂ (W12Complex.value v x)) -
      (∫ x in frontier (openPolyhedron ν c), impedanceTrace k (polyhedronOutwardNormal ν c x) u x *
          starRingEnd ℂ (W12Complex.polyhedronFrontierTrace hbdd v x) ∂μHE[finrank ℝ F - 1]) =
      -helmholtzImpedanceForm hbdd k (W12Complex.ofContDiff hbdd (hu.of_le one_le_two)) v := by
  rw [helmholtzImpedanceForm_ofContDiff_left hν hdist hbdd k hu v, neg_add, ← integral_neg,
    show (∫ x in openPolyhedron ν c,
        -((-(complexLaplacian u x + (k ^ 2 : ℂ) * u x)) * starRingEnd ℂ (W12Complex.value v x))) =
      ∫ x in openPolyhedron ν c,
        (complexLaplacian u x + (k ^ 2 : ℂ) * u x) * starRingEnd ℂ (W12Complex.value v x) from
      integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]; ring
end PolyhedronComplexTracesAndHelmholtz
/-! ### 6. Two-dimensional plane-wave witness on the open unit square `(0, 1)²` -/
section UnitSquarePlaneWaveWitness
/-- **Concrete `d = 2` plane-wave witness on `(0, 1)²`:** `u(x) = exp(i k x₀)` solves
`-(Δ_ℂ u + k² u) = 0`, embeds as a nonzero `u_W ∉ w12ZeroSubmodule`, and satisfies the interior
impedance weak formulation on `W^{1,2}((0, 1)²; ℂ)`. -/
theorem exists_planeWave_helmholtzImpedanceForm_unitSquare (k : ℝ) :
    let ν := unitCubeNormal 2; let c := unitCubeThreshold 2
    let hbdd := (nonempty_and_isBounded_openPolyhedron_unitCube 2).2
    let ξ : EuclideanSpace ℝ (Fin 2) := k • unitCubeNormal 2 (Sum.inl 0)
    let u : EuclideanSpace ℝ (Fin 2) → ℂ := planeWave ξ
    let g : EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun x ↦ impedanceTrace k (polyhedronOutwardNormal ν c x) u x
    (∀ x, -(complexLaplacian u x + (k ^ 2 : ℂ) * u x) = 0) ∧
      (∃ uW : W12Complex volume (openPolyhedronOpens ν c), W12Complex.value uW ≠ 0 ∧
        uW ∉ w12ZeroSubmodule volume (openPolyhedronOpens ν c) ∧
        ∀ v : W12Complex volume (openPolyhedronOpens ν c), helmholtzImpedanceForm hbdd k uW v =
            ∫ x in frontier (openPolyhedron ν c),
              g x * starRingEnd ℂ (W12Complex.polyhedronFrontierTrace hbdd v x)
                ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1]) := by
  intro ν c hbdd ξ u g
  have hpde : ∀ x, -(complexLaplacian u x + (k ^ 2 : ℂ) * u x) = 0 := helmholtz_eq_zero_planeWave
    (by rw [norm_smul, norm_unitCubeNormal, mul_one, Real.norm_eq_abs, sq_abs])
  have hu2 : ContDiff ℝ 2 u := contDiff_planeWave ξ
  let uW := W12Complex.ofContDiff hbdd (hu2.of_le one_le_two)
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by simp
  have hno_zero {μ : Measure (EuclideanSpace ℝ (Fin 2))} (hμ : μ ≠ 0) {w : Lp ℂ 2 μ}
      (hw : ⇑w =ᵐ[μ] u) (hw0 : w = 0) : False := by
    have hf : ∀ᵐ _ ∂μ, False := by
      filter_upwards [hw, Lp.eq_zero_iff_ae_eq_zero.1 hw0] with x hx hz
      exact one_ne_zero ((norm_planeWave ξ x).symm.trans
        (by change ‖u x‖ = 0; rw [← hx, hz, Pi.zero_apply, norm_zero]))
    exact hμ (Measure.measure_univ_eq_zero.1
      (by rwa [ae_iff, not_false_eq_true, Set.ofPred_true] at hf))
  have hμ_open : volume.restrict (openPolyhedron ν c) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact (isOpen_openPolyhedron ν c).measure_ne_zero volume
      (nonempty_and_isBounded_openPolyhedron_unitCube 2).1
  have hμ_facet : (μHE[finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] :
      Measure (EuclideanSpace ℝ (Fin 2))).restrict (polyhedronFacet ν c (Sum.inl 0)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, hdim,
      euclideanHausdorffMeasure_polyhedronFacet_unitCube (Sum.inl 0)]; exact one_ne_zero
  exact ⟨hpde, uW, hno_zero hμ_open (W12Complex.value_ofContDiff_ae hbdd (hu2.of_le one_le_two)),
    fun hmem ↦ hno_zero hμ_facet (W12Complex.polyhedronFacetTrace_ae_eq_of_continuousOn hbdd
      (Sum.inl 0) (hu2.of_le one_le_two).continuous.continuousOn
      (W12Complex.value_ofContDiff_ae hbdd (hu2.of_le one_le_two)))
      ((mem_w12ZeroSubmodule_iff_forall_polyhedronFacetTrace_eq_zero hbdd uW).1 hmem (Sum.inl 0)),
    fun v ↦ by
      rw [helmholtzImpedanceForm_ofContDiff_left (norm_unitCubeNormal 2)
        (pairwise_ne_unitCubeNormal 2) hbdd k hu2 v]; simp [hpde, ν, c, g]⟩
end UnitSquarePlaneWaveWitness
end Helmholtz
end
