module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Potential Hessians, Inverse Hessian Carré du Champ, and the Brascamp–Lieb Inequality

Coordinate-free, 100% theory (under standard Lean axioms) of potential Hessians $\nabla^2 \psi(y)$,
inverse potential
Hessians $(\nabla^2 \psi(y))^{-1}$, Boltzmann–Gibbs potential measures
$\mathrm{d}\nu_\psi(y) = \mathrm{e}^{-\psi(y)}\,\mathrm{d}y$, the inverse-Hessian carré du champ
$\Gamma_\psi(f, g)(y) = \langle (\nabla^2 \psi(y))^{-1} \nabla f(y), \nabla g(y)\rangle$, and the
multidimensional Brascamp–Lieb variance inequality
$\mathrm{Var}_{\nu_\psi}(f) \le \int_E \Gamma_\psi(f, f)\,\mathrm{d}\nu_\psi$ proved via the
Bobkov–Ledoux Prékopa–Leindler functional method together with smooth cutoff extension in
$L^2(\nu_\psi)$.

## Main declarations

- `MeasureTheory.potentialHessian`, `MeasureTheory.potentialHessian_def`,
  `MeasureTheory.potentialHessian_apply`, `MeasureTheory.inner_potentialHessian_eq_fderiv_snd`,
  `MeasureTheory.potentialHessian_isSymmetric`, `MeasureTheory.injective_potentialHessian_of_pos`.
- `MeasureTheory.potentialHessianInv`, `MeasureTheory.potentialHessianInv_def`,
  `MeasureTheory.potentialHessian_comp_potentialHessianInv`,
  `MeasureTheory.potentialHessianInv_comp_potentialHessian`,
  `MeasureTheory.potentialHessianInv_isSymmetric`,
  `MeasureTheory.inner_potentialHessianInv_pos_of_pos`,
  `MeasureTheory.inner_potentialHessianInv_nonneg_of_pos`.
- `MeasureTheory.potentialMeasure`, `MeasureTheory.potentialMeasure_def`.
- `MeasureTheory.potentialCarreDuChamp`, `MeasureTheory.potentialCarreDuChamp_def`,
  `MeasureTheory.potentialCarreDuChamp_comm`, `MeasureTheory.potentialCarreDuChamp_self_nonneg`,
  `MeasureTheory.potentialCarreDuChamp_mul_self_le`.
- `MeasureTheory.variance_le_integral_potentialCarreDuChamp_of_hasCompactSupport`,
  `MeasureTheory.variance_le_integral_potentialCarreDuChamp`.
- `MeasureTheory.stdGaussianPotential1D`, `MeasureTheory.stdGaussianPotential1D_def`,
  `MeasureTheory.contDiff_stdGaussianPotential1D`,
  `MeasureTheory.inner_potentialHessian_stdGaussianPotential1D_pos`,
  `MeasureTheory.potentialMeasure_stdGaussianPotential1D`,
  `MeasureTheory.isProbabilityMeasure_potentialMeasure_stdGaussianPotential1D`,
  `MeasureTheory.potentialHessian_stdGaussianPotential1D`,
  `MeasureTheory.potentialCarreDuChamp_stdGaussianPotential1D_id`,
  `MeasureTheory.variance_id_eq_integral_potentialCarreDuChamp_stdGaussianPotential1D`,
  `MeasureTheory.potentialHessian_const`, `MeasureTheory.not_injective_potentialHessian_const`.

## References

* Pierre Bizeul, *Optimal MM* bounds for convex bodies*, arXiv:2607.29458 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Potential Hessian, Inverse Hessian, and Carré du Champ -/

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The potential Hessian operator $\nabla^2 \psi(y) \colon E \to E$, defined as the underlying
linear map of the Fréchet derivative of $\nabla \psi$ at $y$. -/
def potentialHessian (ψ : E → ℝ) (y : E) : E →ₗ[ℝ] E :=
  (fderiv ℝ (gradient ψ) y).toLinearMap

/-- Definitional unfolding of `MeasureTheory.potentialHessian`. -/
theorem potentialHessian_def (ψ : E → ℝ) (y : E) :
    potentialHessian ψ y = (fderiv ℝ (gradient ψ) y).toLinearMap := rfl

@[simp, grind =]
theorem potentialHessian_apply (ψ : E → ℝ) (y v : E) :
    potentialHessian ψ y v = fderiv ℝ (gradient ψ) y v := rfl

private lemma contDiff_gradient_of_contDiff_two {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (gradient φ) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hφ.fderiv_right (by norm_num))

/-- For a $C^2$ potential $\psi$, the bilinear pairing of `potentialHessian ψ y` agrees with the
iterated Fréchet derivative `fderiv ℝ (fderiv ℝ ψ) y`. -/
theorem inner_potentialHessian_eq_fderiv_snd {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (y u v : E) :
    ⟪potentialHessian ψ y u, v⟫ = fderiv ℝ (fderiv ℝ ψ) y u v := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ ψ) y :=
    (hψ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero y
  have hgrad : HasFDerivAt (gradient ψ)
      (((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ ψ) y)) y :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt).comp y
      hdiff.hasFDerivAt
  rw [potentialHessian_apply, hgrad.fderiv, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ ψ) y u), v⟫ = _
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- For a $C^2$ potential $\psi$, the Hessian operator $\nabla^2 \psi(y)$ is self-adjoint. -/
theorem potentialHessian_isSymmetric {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (y : E) :
    (potentialHessian ψ y).IsSymmetric := fun u v ↦ by
  rw [inner_potentialHessian_eq_fderiv_snd hψ, real_inner_comm,
    inner_potentialHessian_eq_fderiv_snd hψ]
  exact hψ.contDiffAt.isSymmSndFDerivAt (by simp) u v

/-- Strict positivity of $\langle \nabla^2 \psi(y) v, v\rangle$ on nonzero vectors implies
injectivity of $\nabla^2 \psi(y)$. -/
theorem injective_potentialHessian_of_pos {ψ : E → ℝ} {y : E}
    (hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) :
    Function.Injective (potentialHessian ψ y) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv; by_contra hv0
  have hpos := hpd v hv0
  rw [LinearMap.mem_ker.mp hv, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- The inverse potential Hessian operator $(\nabla^2 \psi(y))^{-1} \colon E \to E$, defined via
`LinearEquiv.ofInjectiveEndo` when $\nabla^2 \psi(y)$ is injective and equal to $0$ otherwise. -/
def potentialHessianInv (ψ : E → ℝ) (y : E) : E →ₗ[ℝ] E := by
  classical
  exact if h : Function.Injective (potentialHessian ψ y) then
    (LinearEquiv.ofInjectiveEndo (potentialHessian ψ y) h).symm.toLinearMap
  else 0

/-- Unfolding of `MeasureTheory.potentialHessianInv` when `potentialHessian ψ y` is injective. -/
theorem potentialHessianInv_def {ψ : E → ℝ} {y : E}
    (hinj : Function.Injective (potentialHessian ψ y)) :
    potentialHessianInv ψ y =
      (LinearEquiv.ofInjectiveEndo (potentialHessian ψ y) hinj).symm.toLinearMap := by
  classical simp [potentialHessianInv, hinj]

/-- Right-inverse identity $\nabla^2 \psi(y) \circ (\nabla^2 \psi(y))^{-1} = \mathrm{Id}$. -/
theorem potentialHessian_comp_potentialHessianInv {ψ : E → ℝ} {y : E}
    (hinj : Function.Injective (potentialHessian ψ y)) :
    potentialHessian ψ y ∘ₗ potentialHessianInv ψ y = LinearMap.id := by
  rw [potentialHessianInv_def hinj]; exact LinearMap.ext fun v ↦
    (LinearEquiv.ofInjectiveEndo (potentialHessian ψ y) hinj).apply_symm_apply v

/-- Left-inverse identity $(\nabla^2 \psi(y))^{-1} \circ \nabla^2 \psi(y) = \mathrm{Id}$. -/
theorem potentialHessianInv_comp_potentialHessian {ψ : E → ℝ} {y : E}
    (hinj : Function.Injective (potentialHessian ψ y)) :
    potentialHessianInv ψ y ∘ₗ potentialHessian ψ y = LinearMap.id := by
  rw [potentialHessianInv_def hinj]; exact LinearMap.ext fun v ↦
    (LinearEquiv.ofInjectiveEndo (potentialHessian ψ y) hinj).symm_apply_apply v

private lemma potentialHessian_potentialHessianInv_apply {ψ : E → ℝ} {y : E}
    (hinj : Function.Injective (potentialHessian ψ y)) (v : E) :
    potentialHessian ψ y (potentialHessianInv ψ y v) = v :=
  LinearMap.congr_fun (potentialHessian_comp_potentialHessianInv hinj) v

/-- For a $C^2$ potential $\psi$, the inverse Hessian $(\nabla^2 \psi(y))^{-1}$ is self-adjoint. -/
theorem potentialHessianInv_isSymmetric {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (y : E) :
    (potentialHessianInv ψ y).IsSymmetric := by
  classical
  by_cases hinj : Function.Injective (potentialHessian ψ y)
  · intro u v
    calc ⟪potentialHessianInv ψ y u, v⟫
        = ⟪potentialHessianInv ψ y u, potentialHessian ψ y (potentialHessianInv ψ y v)⟫ := by
            rw [potentialHessian_potentialHessianInv_apply hinj v]
      _ = ⟪potentialHessian ψ y (potentialHessianInv ψ y u), potentialHessianInv ψ y v⟫ :=
            (potentialHessian_isSymmetric hψ y _ _).symm
      _ = ⟪u, potentialHessianInv ψ y v⟫ := by
            rw [potentialHessian_potentialHessianInv_apply hinj u]
  · intro u v; simp [potentialHessianInv, hinj]

/-- When $\psi$ is $C^2$ and $\nabla^2 \psi(y) \succ 0$, $(\nabla^2 \psi(y))^{-1}$ is strictly
positive definite on nonzero vectors. -/
theorem inner_potentialHessianInv_pos_of_pos {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) {y : E}
    (hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) {u : E} (hu : u ≠ 0) :
    0 < ⟪potentialHessianInv ψ y u, u⟫ := by
  have hinj := injective_potentialHessian_of_pos hpd
  set w := potentialHessianInv ψ y u
  have hw_eq : potentialHessian ψ y w = u := potentialHessian_potentialHessianInv_apply hinj u
  have hw : w ≠ 0 := fun h0 ↦ hu (by rw [← hw_eq, h0, map_zero])
  calc 0 < ⟪potentialHessian ψ y w, w⟫ := hpd w hw
    _ = ⟪w, potentialHessian ψ y w⟫ := potentialHessian_isSymmetric hψ y w w
    _ = ⟪potentialHessianInv ψ y u, u⟫ := by rw [hw_eq]

/-- When $\psi$ is $C^2$ and $\nabla^2 \psi(y) \succ 0$, the quadratic form of
$(\nabla^2 \psi(y))^{-1}$ is nonnegative everywhere. -/
theorem inner_potentialHessianInv_nonneg_of_pos {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) {y : E}
    (hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (u : E) :
    0 ≤ ⟪potentialHessianInv ψ y u, u⟫ := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  exact (inner_potentialHessianInv_pos_of_pos hψ hpd hu).le

/-- The inverse-Hessian carré du champ
$\Gamma_\psi(f, g)(y) = \langle (\nabla^2 \psi(y))^{-1} \nabla f(y), \nabla g(y)\rangle$. -/
def potentialCarreDuChamp (ψ f g : E → ℝ) (y : E) : ℝ :=
  ⟪potentialHessianInv ψ y (gradient f y), gradient g y⟫

/-- Definitional unfolding of `MeasureTheory.potentialCarreDuChamp`. -/
theorem potentialCarreDuChamp_def (ψ f g : E → ℝ) (y : E) :
    potentialCarreDuChamp ψ f g y = ⟪potentialHessianInv ψ y (gradient f y), gradient g y⟫ := rfl

/-- Symmetry of the inverse-Hessian carré du champ for a $C^2$ potential $\psi$. -/
theorem potentialCarreDuChamp_comm {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (f g : E → ℝ) (y : E) :
    potentialCarreDuChamp ψ f g y = potentialCarreDuChamp ψ g f y := by
  rw [potentialCarreDuChamp_def, potentialCarreDuChamp_def,
    potentialHessianInv_isSymmetric hψ y, real_inner_comm]

/-- Nonnegativity of $\Gamma_\psi(f, f)(y)$ when $\psi$ is $C^2$ and $\nabla^2 \psi(y) \succ 0$. -/
theorem potentialCarreDuChamp_self_nonneg {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) {y : E}
    (hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (f : E → ℝ) :
    0 ≤ potentialCarreDuChamp ψ f f y :=
  inner_potentialHessianInv_nonneg_of_pos hψ hpd (gradient f y)

private lemma gradient_mul_apply {χ f : E → ℝ} {y : E}
    (hχ : DifferentiableAt ℝ χ y) (hf : DifferentiableAt ℝ f y) :
    gradient (fun z ↦ χ z * f z) y = χ y • gradient f y + f y • gradient χ y := by
  apply ext_inner_right ℝ; intro v
  have hm : HasFDerivAt (fun z ↦ χ z * f z) (χ y • fderiv ℝ f y + f y • fderiv ℝ χ y) y := by
    convert hχ.hasFDerivAt.mul hf.hasFDerivAt using 1
  rw [inner_gradient_left, hm.fderiv, add_apply, smul_apply, smul_apply, inner_add_left,
    inner_smul_left, inner_smul_left, inner_gradient_left, inner_gradient_left]
  simp

/-- Young's product inequality for the inverse-Hessian carré du champ: for $C^2$ potential $\psi$
with $\nabla^2 \psi(y) \succ 0$, $C^1$ functions $\chi, f$, and $\eta > 0$,
$\Gamma_\psi(\chi f, \chi f)(y) \le (1 + \eta)\chi(y)^2 \Gamma_\psi(f, f)(y) +
(1 + \eta^{-1}) f(y)^2 \Gamma_\psi(\chi, \chi)(y)$. -/
theorem potentialCarreDuChamp_mul_self_le {ψ χ f : E → ℝ} {y : E} {η : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hχ : ContDiff ℝ 1 χ) (hf : ContDiff ℝ 1 f) (hη : 0 < η) :
    potentialCarreDuChamp ψ (fun z ↦ χ z * f z) (fun z ↦ χ z * f z) y ≤
      (1 + η) * (χ y) ^ 2 * potentialCarreDuChamp ψ f f y +
        (1 + η⁻¹) * (f y) ^ 2 * potentialCarreDuChamp ψ χ χ y := by
  have hgrad := gradient_mul_apply (hχ.differentiable one_ne_zero y)
    (hf.differentiable one_ne_zero y)
  set A := potentialHessianInv ψ y
  set a := χ y • gradient f y
  set b := f y • gradient χ y
  have hba : ⟪A b, a⟫ = ⟪A a, b⟫ := by
    rw [potentialHessianInv_isSymmetric hψ y b a, real_inner_comm]
  have hs := Real.sqrt_pos.mpr hη
  have hsq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
  set w := Real.sqrt η • a - (Real.sqrt η)⁻¹ • b
  have hw : 0 ≤ ⟪A w, w⟫ := inner_potentialHessianInv_nonneg_of_pos hψ hpd w
  have hexp_w : ⟪A w, w⟫ = η * ⟪A a, a⟫ - 2 * ⟪A a, b⟫ + η⁻¹ * ⟪A b, b⟫ := by
    simp only [w, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hba]
    have hsinv : Real.sqrt η * (Real.sqrt η)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    have hsinv2 : (Real.sqrt η)⁻¹ * (Real.sqrt η)⁻¹ = η⁻¹ := by rw [← mul_inv, ← sq, hsq]
    linear_combination ⟪A a, a⟫ * hsq - 2 * ⟪A a, b⟫ * hsinv + ⟪A b, b⟫ * hsinv2
  have hexp_ab : ⟪A (a + b), a + b⟫ = ⟪A a, a⟫ + 2 * ⟪A a, b⟫ + ⟪A b, b⟫ := by
    simp only [map_add, inner_add_left, inner_add_right, hba]; ring
  have haa : ⟪A a, a⟫ = (χ y) ^ 2 * potentialCarreDuChamp ψ f f y := by
    simp only [a, potentialCarreDuChamp_def, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]; ring
  have hbb : ⟪A b, b⟫ = (f y) ^ 2 * potentialCarreDuChamp ψ χ χ y := by
    simp only [b, potentialCarreDuChamp_def, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]; ring
  rw [potentialCarreDuChamp_def, hgrad]
  calc ⟪A (a + b), a + b⟫ ≤ ⟪A (a + b), a + b⟫ + ⟪A w, w⟫ := le_add_of_nonneg_right hw
    _ = (1 + η) * ⟪A a, a⟫ + (1 + η⁻¹) * ⟪A b, b⟫ := by rw [hexp_ab, hexp_w]; ring
    _ = (1 + η) * (χ y) ^ 2 * potentialCarreDuChamp ψ f f y +
          (1 + η⁻¹) * (f y) ^ 2 * potentialCarreDuChamp ψ χ χ y := by rw [haa, hbb]; ring

private lemma hasCompactSupport_potentialCarreDuChamp {ψ f g : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (potentialCarreDuChamp ψ f g) := by
  have hgf : HasCompactSupport (gradient f) :=
    HasCompactSupport.comp_left (hf.fderiv ℝ) (map_zero _)
  refine HasCompactSupport.of_support_subset_isCompact hgf.isCompact fun y hy ↦
    subset_tsupport _ (Function.mem_support.mpr fun h0 ↦
      Function.mem_support.mp hy (by simp [potentialCarreDuChamp_def, h0]))

/-! ### 2. Analytic Regularization, Midpoint Convexity, and Continuity Helpers -/

private def regPot (ψ : E → ℝ) (δ : ℝ) (y : E) : ℝ := ψ y + (δ / 2) * ‖y‖ ^ 2

omit [FiniteDimensional ℝ E] in
private lemma contDiff_regPot {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (δ : ℝ) :
    ContDiff ℝ 2 (regPot ψ δ) :=
  hψ.add (contDiff_const.mul (contDiff_norm_sq ℝ))

private lemma gradient_regPot {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (δ : ℝ) (y : E) :
    gradient (regPot ψ δ) y = gradient ψ y + δ • y := by
  have hψd : DifferentiableAt ℝ ψ y := hψ.differentiable two_ne_zero y
  have hnd : DifferentiableAt ℝ (fun z : E ↦ ‖z‖ ^ 2) y :=
    (contDiff_norm_sq ℝ (n := (2 : WithTop ℕ∞))).differentiable two_ne_zero y
  have hfd : HasFDerivAt (regPot ψ δ)
      (fderiv ℝ ψ y + (δ / 2) • (2 • innerSL ℝ y)) y := by
    have hq := (hnd.hasFDerivAt).const_mul (δ / 2)
    rw [fderiv_norm_sq_apply] at hq
    exact hψd.hasFDerivAt.add hq
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, hfd.fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    inner_add_left, inner_gradient_left, inner_smul_left, RCLike.conj_to_real]
  ring

private lemma potentialHessian_regPot {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (δ : ℝ) (y : E) :
    potentialHessian (regPot ψ δ) y = potentialHessian ψ y + δ • LinearMap.id := by
  have hg_eq : gradient (regPot ψ δ) = fun z ↦ gradient ψ z + δ • z :=
    funext (gradient_regPot hψ δ)
  have hgd : DifferentiableAt ℝ (gradient ψ) y :=
    (contDiff_gradient_of_contDiff_two hψ).differentiable one_ne_zero y
  have hsum : HasFDerivAt (fun z ↦ gradient ψ z + δ • z)
      (fderiv ℝ (gradient ψ) y + δ • ContinuousLinearMap.id ℝ E) y :=
    hgd.hasFDerivAt.add ((hasFDerivAt_id y).const_smul δ)
  exact LinearMap.ext fun v ↦ by rw [potentialHessian_apply, hg_eq, hsum.fderiv]; simp

private lemma inner_potentialHessian_nonneg_of_pos {ψ : E → ℝ} {y : E}
    (hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (v : E) :
    0 ≤ ⟪potentialHessian ψ y v, v⟫ := by
  rcases eq_or_ne v 0 with rfl | hv; · simp
  exact (hpd v hv).le

private lemma inner_potentialHessian_regPot_ge {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y : E, ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (δ : ℝ) (y v : E) :
    δ * ‖v‖ ^ 2 ≤ ⟪potentialHessian (regPot ψ δ) y v, v⟫ := by
  rw [potentialHessian_regPot hψ]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  linarith [inner_potentialHessian_nonneg_of_pos (hpd y) v]

private lemma inner_potentialHessian_regPot_pos {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y : E, ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    {δ : ℝ} (hδ : 0 < δ) (y : E) {v : E} (hv : v ≠ 0) :
    0 < ⟪potentialHessian (regPot ψ δ) y v, v⟫ :=
  lt_of_lt_of_le (mul_pos hδ (pow_pos (norm_pos_iff.mpr hv) 2))
    (inner_potentialHessian_regPot_ge hψ hpd δ y v)

private lemma potentialCarreDuChamp_regPot_le {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y : E, ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    {δ : ℝ} (hδ : 0 < δ) (g : E → ℝ) (y : E) :
    potentialCarreDuChamp (regPot ψ δ) g g y ≤ potentialCarreDuChamp ψ g g y := by
  set u := gradient g y; set H := potentialHessian ψ y; set Hδ := potentialHessian (regPot ψ δ) y
  have hinj := injective_potentialHessian_of_pos (hpd y)
  have hinjδ := injective_potentialHessian_of_pos
    (fun v hv ↦ inner_potentialHessian_regPot_pos hψ hpd hδ y hv)
  set x := potentialHessianInv ψ y u; set xδ := potentialHessianInv (regPot ψ δ) y u
  have hx : H x = u := potentialHessian_potentialHessianInv_apply hinj u
  have hHxδ : H xδ = u - δ • xδ := eq_sub_of_add_eq
    (by simpa [Hδ, H, potentialHessian_regPot hψ] using
      potentialHessian_potentialHessianInv_apply hinjδ u)
  have hnonneg : 0 ≤ ⟪H (xδ - x), xδ - x⟫ :=
    inner_potentialHessian_nonneg_of_pos (hpd y) (xδ - x)
  have hxxδ : ⟪H x, xδ⟫ = ⟪xδ, u⟫ := by rw [hx, real_inner_comm]
  have hxδx : ⟪H xδ, x⟫ = ⟪xδ, u⟫ := by rw [potentialHessian_isSymmetric hψ y xδ x, hx]
  have hexp : ⟪H (xδ - x), xδ - x⟫ = ⟪x, u⟫ - ⟪xδ, u⟫ - δ * ‖xδ‖ ^ 2 := by
    simp only [map_sub, inner_sub_left, inner_sub_right, hxxδ, hxδx]
    rw [hHxδ, hx, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, real_inner_comm u xδ, real_inner_comm u x]
    ring
  change ⟪xδ, u⟫ ≤ ⟪x, u⟫
  linarith [mul_nonneg hδ.le (sq_nonneg ‖xδ‖)]

private lemma tendsto_inv_apply_of_tendsto {ι : Type*} {l : Filter ι}
    {L : ι → E →L[ℝ] E} {L₀ : E →L[ℝ] E} {u : ι → E} {u₀ : E} {x : ι → E} {x₀ : E}
    (hL : Tendsto L l (𝓝 L₀)) (hu : Tendsto u l (𝓝 u₀))
    (hinj₀ : Function.Injective L₀.toLinearMap)
    (hx₀ : L₀ x₀ = u₀) (hx : ∀ᶠ i in l, L i (x i) = u i) :
    Tendsto x l (𝓝 x₀) := by
  set B₀ : E →L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo L₀.toLinearMap hinj₀).symm.toLinearMap.toContinuousLinearMap
  have hB₀L₀ : ∀ v : E, B₀ (L₀ v) = v := fun v ↦
    (LinearEquiv.ofInjectiveEndo L₀.toLinearMap hinj₀).symm_apply_apply v
  set C := ‖B₀‖ + 1
  have hC : 0 < C := by positivity
  have hL_norm : Tendsto (fun i ↦ ‖L₀ - L i‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := L₀)).sub hL).norm
  have hu_norm : Tendsto (fun i ↦ ‖u i - u₀‖) l (𝓝 0) := by
    simpa using (hu.sub (tendsto_const_nhds (x := u₀))).norm
  have hdiff_bound : ∀ᶠ i in l,
      ‖x i - x₀‖ ≤ C * ‖L₀ - L i‖ * (2 * ‖x₀‖ + 2 * C) + C * ‖u i - u₀‖ := by
    filter_upwards [hx, hL_norm.eventually (gt_mem_nhds (inv_pos.mpr (mul_pos two_pos hC))),
      hu_norm.eventually (gt_mem_nhds zero_lt_one)] with i hxi hLi hui
    have hid : B₀ ((L₀ - L i) (x i) + (u i - u₀)) = x i - x₀ := by
      rw [map_add, sub_apply, hxi, map_sub, map_sub, hB₀L₀, ← hx₀, hB₀L₀]; abel
    have h1 : ‖x i - x₀‖ ≤ C * (‖L₀ - L i‖ * ‖x i‖ + ‖u i - u₀‖) := by
      rw [← hid]
      refine (B₀.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add ((L₀ - L i).le_opNorm _) le_rfl))
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (by simp [C]) (by positivity)))
    have hCL : C * ‖L₀ - L i‖ ≤ 1 / 2 := by
      have := mul_lt_mul_of_pos_left hLi hC
      rwa [show C * (2 * C)⁻¹ = 1 / 2 by field_simp [hC.ne']] at this |> le_of_lt
    have hx_tri : ‖x i‖ ≤ ‖x₀‖ + ‖x i - x₀‖ := by simpa [add_comm] using norm_le_insert' (x i) x₀
    have hxi_le : ‖x i‖ ≤ 2 * ‖x₀‖ + 2 * C := by nlinarith [norm_nonneg (x i), hui.le]
    calc ‖x i - x₀‖ ≤ C * ‖L₀ - L i‖ * ‖x i‖ + C * ‖u i - u₀‖ := by linarith
      _ ≤ C * ‖L₀ - L i‖ * (2 * ‖x₀‖ + 2 * C) + C * ‖u i - u₀‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hxi_le (mul_nonneg hC.le (norm_nonneg _))) _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hdiff_bound
    (by simpa using ((hL_norm.const_mul C).mul_const (2 * ‖x₀‖ + 2 * C)).add (hu_norm.const_mul C))

private lemma continuous_potentialCarreDuChamp {φ f g : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hinj : ∀ y : E, Function.Injective (potentialHessian φ y))
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Continuous (potentialCarreDuChamp φ f g) := by
  have hH_cont := (contDiff_gradient_of_contDiff_two hφ).continuous_fderiv one_ne_zero
  have hgf_cont := (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)
  have hgg_cont := (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hg.continuous_fderiv one_ne_zero)
  refine (continuous_iff_continuousAt.mpr fun z ↦
    tendsto_inv_apply_of_tendsto hH_cont.continuousAt hgf_cont.continuousAt (hinj z)
      (potentialHessian_potentialHessianInv_apply (hinj z) _)
      (Eventually.of_forall fun y ↦ potentialHessian_potentialHessianInv_apply (hinj y) _)).inner
    hgg_cont

private lemma tendsto_potentialCarreDuChamp_regPot {ψ g : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y : E, ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (y : E) :
    Tendsto (fun δ : ℝ ↦ potentialCarreDuChamp (regPot ψ δ) g g y)
      (𝓝[>] 0) (𝓝 (potentialCarreDuChamp ψ g g y)) := by
  have hinj₀ := injective_potentialHessian_of_pos (hpd y)
  have hL : Tendsto (fun δ : ℝ ↦ fderiv ℝ (gradient (regPot ψ δ)) y)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (gradient ψ) y)) := by
    have heq : (fun δ : ℝ ↦ fderiv ℝ (gradient (regPot ψ δ)) y) =
        fun δ : ℝ ↦ fderiv ℝ (gradient ψ) y + δ • ContinuousLinearMap.id ℝ E := by
      ext δ v; exact LinearMap.congr_fun (potentialHessian_regPot hψ δ y) v
    rw [heq]
    have h0 : Tendsto (fun δ : ℝ ↦ δ • ContinuousLinearMap.id ℝ E) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const (ContinuousLinearMap.id ℝ E))
    simpa using tendsto_const_nhds.add h0
  have hx : ∀ᶠ δ : ℝ in 𝓝[>] 0, fderiv ℝ (gradient (regPot ψ δ)) y
      (potentialHessianInv (regPot ψ δ) y (gradient g y)) = gradient g y := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact potentialHessian_potentialHessianInv_apply
      (injective_potentialHessian_of_pos
        (fun v hv ↦ inner_potentialHessian_regPot_pos hψ hpd hδ y hv)) _
  exact (tendsto_inv_apply_of_tendsto hL tendsto_const_nhds hinj₀
    (potentialHessian_potentialHessianInv_apply hinj₀ _) hx).inner tendsto_const_nhds

private lemma hasDerivAt_comp_ray {φ : E → ℝ} (hφ : Differentiable ℝ φ)
    (z h : E) (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (z + (c * s) • h))
      (c * ⟪gradient φ (z + (c * t) • h), h⟫) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ z + (c * s) • h) (c • h) t := by
    simpa using (((hasDerivAt_id t).const_mul c).smul_const h).const_add z
  have hc := ((hφ _).hasGradientAt.hasFDerivAt).comp_hasDerivAt t hlin
  rwa [InnerProductSpace.toDual_apply_apply, inner_smul_right] at hc

private lemma midpoint_sub_ge_of_inner_potentialHessian_ge {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {x y : E} {m : ℝ}
    (hm : ∀ s : ℝ, |s| ≤ 1 / 2 →
      m ≤ ⟪potentialHessian φ (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) + s • (x - y)) (x - y),
        x - y⟫) :
    m / 8 ≤ (φ x + φ y) / 2 - φ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y; set h := x - y
  have hφd := hφ.differentiable two_ne_zero
  have hgd := (contDiff_gradient_of_contDiff_two hφ).differentiable one_ne_zero
  let r : ℝ → ℝ := fun t ↦ (φ (z + t • h) + φ (z - t • h)) / 2 - φ z - (m / 2) * t ^ 2
  let r' : ℝ → ℝ := fun t ↦
    (⟪gradient φ (z + t • h), h⟫ - ⟪gradient φ (z - t • h), h⟫) / 2 - m * t
  let r'' : ℝ → ℝ := fun t ↦
    (⟪potentialHessian φ (z + t • h) h, h⟫ + ⟪potentialHessian φ (z - t • h) h, h⟫) / 2 - m
  have hr_deriv : ∀ t : ℝ, HasDerivAt r (r' t) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ φ (z + s • h)) ⟪gradient φ (z + t • h), h⟫ t := by
      simpa using hasDerivAt_comp_ray hφd z h 1 t
    have hp2 : HasDerivAt (fun s : ℝ ↦ φ (z - s • h)) (-⟪gradient φ (z - t • h), h⟫) t := by
      simpa [sub_eq_add_neg, neg_smul] using hasDerivAt_comp_ray hφd z h (-1) t
    have hpow : HasDerivAt (fun s : ℝ ↦ (m / 2) * s ^ 2) (m * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (m / 2) using 1; ring
    exact (((hp1.add hp2).div_const 2).sub_const (φ z)).sub hpow
  have hr'_deriv : ∀ t : ℝ, HasDerivAt r' (r'' t) t := fun t ↦ by
    have h_pos : HasDerivAt (fun s : ℝ ↦ z + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add z
    have h_neg : HasDerivAt (fun s : ℝ ↦ z - s • h) (-h) t := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id t).smul_const h).neg.const_add z
    have hg1 : HasDerivAt (fun s : ℝ ↦ gradient φ (z + s • h))
        (potentialHessian φ (z + t • h) h) t := (hgd _).hasFDerivAt.comp_hasDerivAt t h_pos
    have hg2 : HasDerivAt (fun s : ℝ ↦ gradient φ (z - s • h))
        (-(potentialHessian φ (z - t • h) h)) t := by
      have hc := (hgd _).hasFDerivAt.comp_hasDerivAt t h_neg; rwa [map_neg] at hc
    have hi1 : HasDerivAt (fun s : ℝ ↦ ⟪gradient φ (z + s • h), h⟫)
        ⟪potentialHessian φ (z + t • h) h, h⟫ t := by
      simpa using hg1.inner ℝ (hasDerivAt_const t h)
    have hi2 : HasDerivAt (fun s : ℝ ↦ ⟪gradient φ (z - s • h), h⟫)
        (-⟪potentialHessian φ (z - t • h) h, h⟫) t := by
      simpa [inner_neg_left] using hg2.inner ℝ (hasDerivAt_const t h)
    have hlin : HasDerivAt (fun s : ℝ ↦ m * s) m t := by simpa using (hasDerivAt_id t).const_mul m
    convert ((hi1.sub hi2).div_const 2).sub hlin using 1
    dsimp only [r'']; ring
  have hr'_mono : MonotoneOn r' (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t _ ↦ (hr'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hr'_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hr'_deriv t).deriv]
        have ht' := interior_subset ht
        have h1 := hm t (by rw [abs_of_nonneg ht'.1]; exact ht'.2)
        have h2 : m ≤ ⟪potentialHessian φ (z - t • h) h, h⟫ := by
          simpa [sub_eq_add_neg, neg_smul] using
            hm (-t) (by rw [abs_neg, abs_of_nonneg ht'.1]; exact ht'.2)
        dsimp only [r'']; linarith
  have hr_mono : MonotoneOn r (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t _ ↦ (hr_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hr_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hr_deriv t).deriv]
        have ht' := interior_subset ht
        have h0 : r' 0 = 0 := by simp [r']
        exact h0 ▸ hr'_mono ⟨le_rfl, by norm_num⟩ ht' ht'.1
  have hr_half := hr_mono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hzx : z + (1 / 2 : ℝ) • h = x := by simp only [z, h]; module
  have hzy : z - (1 / 2 : ℝ) • h = y := by simp only [z, h]; module
  dsimp only [r] at hr_half
  simp only [zero_smul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, hzx, hzy] at hr_half
  linarith

private lemma exists_midpoint_linear_approx_bound {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hsupp : HasCompactSupport g) :
    ∃ L_g ≥ 0, ∀ x y : E,
      |g x - g y - ⟪gradient g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y), x - y⟫| ≤
        L_g * ‖x - y‖ ^ 2 := by
  have hgrad_c1 := contDiff_gradient_of_contDiff_two hg
  have hg_supp : HasCompactSupport (gradient g) :=
    HasCompactSupport.comp_left (g := (InnerProductSpace.toDual ℝ E).symm)
      (hsupp.fderiv ℝ) (map_zero _)
  obtain ⟨M, hM⟩ := (hg_supp.fderiv ℝ).exists_bound_of_continuous
    (hgrad_c1.continuous_fderiv one_ne_zero)
  set L_g := max M 0
  have hgrad_lip : ∀ u v : E, ‖gradient g u - gradient g v‖ ≤ L_g * ‖u - v‖ := fun u v ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hgrad_c1.differentiable one_ne_zero w)
      (fun w _ ↦ (hM w).trans (le_max_left M 0)) (mem_univ v) (mem_univ u)
  refine ⟨L_g, le_max_right M 0, fun x y ↦ ?_⟩
  set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y; set h := x - y
  have hgd := hg.differentiable two_ne_zero
  let p : ℝ → ℝ := fun t ↦ g (z + t • h) - g (z - t • h) - (2 * t) * ⟪gradient g z, h⟫
  let p' : ℝ → ℝ := fun t ↦
    ⟪gradient g (z + t • h) - gradient g z, h⟫ + ⟪gradient g (z - t • h) - gradient g z, h⟫
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (p' t) t := fun t ↦ by
    have hp1 : HasDerivAt (fun s : ℝ ↦ g (z + s • h)) ⟪gradient g (z + t • h), h⟫ t := by
      simpa using hasDerivAt_comp_ray hgd z h 1 t
    have hp2 : HasDerivAt (fun s : ℝ ↦ g (z - s • h)) (-⟪gradient g (z - t • h), h⟫) t := by
      simpa [sub_eq_add_neg, neg_smul] using hasDerivAt_comp_ray hgd z h (-1) t
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 * s) * ⟪gradient g z, h⟫)
        (2 * ⟪gradient g z, h⟫) t := by
      simpa [mul_assoc] using ((hasDerivAt_id t).const_mul 2).mul_const ⟪gradient g z, h⟫
    convert (hp1.sub hp2).sub hlin using 1
    dsimp only [p']; simp only [inner_sub_left]; ring
  have hp'_le : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ‖p' t‖ ≤ L_g * ‖h‖ ^ 2 := by
    rintro t ⟨ht0, ht1⟩
    have hb : ∀ s : ℝ, |s| = 1 →
        ‖⟪gradient g (z + (s * t) • h) - gradient g z, h⟫‖ ≤ L_g * t * ‖h‖ ^ 2 := fun s hs ↦ by
      calc ‖⟪gradient g (z + (s * t) • h) - gradient g z, h⟫‖
          ≤ ‖gradient g (z + (s * t) • h) - gradient g z‖ * ‖h‖ := norm_inner_le_norm _ _
        _ ≤ (L_g * ‖(z + (s * t) • h) - z‖) * ‖h‖ :=
              mul_le_mul_of_nonneg_right (hgrad_lip _ _) (norm_nonneg _)
        _ = L_g * t * ‖h‖ ^ 2 := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul,
                abs_of_nonneg ht0]; ring
    have hb1 : ‖⟪gradient g (z + t • h) - gradient g z, h⟫‖ ≤ L_g * t * ‖h‖ ^ 2 := by
      simpa using hb 1 (by norm_num)
    have hb2 : ‖⟪gradient g (z - t • h) - gradient g z, h⟫‖ ≤ L_g * t * ‖h‖ ^ 2 := by
      simpa [sub_eq_add_neg, neg_smul] using hb (-1) (by norm_num)
    calc ‖p' t‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ L_g * t * ‖h‖ ^ 2 + L_g * t * ‖h‖ ^ 2 := add_le_add hb1 hb2
      _ = 2 * t * (L_g * ‖h‖ ^ 2) := by ring
      _ ≤ 1 * (L_g * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (le_max_right M 0) (sq_nonneg _))
      _ = L_g * ‖h‖ ^ 2 := one_mul _
  have hmvt := (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hp_deriv t).hasDerivWithinAt) hp'_le ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  have hzx : z + (1 / 2 : ℝ) • h = x := by simp only [z, h]; module
  have hzy : z - (1 / 2 : ℝ) • h = y := by simp only [z, h]; module
  have hp0 : p 0 = 0 := by simp [p]
  have hp_half : p (1 / 2) = g x - g y - ⟪gradient g z, h⟫ := by
    dsimp only [p]; rw [hzx, hzy]; ring
  rw [hp0, hp_half, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    show |(1 / 2 : ℝ) - 0| = 1 / 2 by norm_num] at hmvt
  nlinarith [le_max_right M 0, sq_nonneg ‖h‖]

private lemma exp_ge_quadratic_sub_cube {t : ℝ} (ht : |t| ≤ 1) :
    1 + t + t ^ 2 / 2 - |t| ^ 3 ≤ Real.exp t := by
  have hb := Real.exp_bound ht (n := 3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, t ^ m / (m.factorial : ℝ)) = 1 + t + t ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hfac : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) ≤ 1 := by
    norm_num [Nat.factorial]
  rw [hsum] at hb
  nlinarith [(abs_sub_le_iff.mp hb).2, mul_le_mul_of_nonneg_left hfac (pow_nonneg (abs_nonneg t) 3)]

private lemma exp_le_one_add_add_sq {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2]

end Hessian

/-! ### 3. Potential Measure and the Multidimensional Brascamp–Lieb Inequality -/

section Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Boltzmann–Gibbs potential measure
$\mathrm{d}\nu_\psi(y) = \mathrm{e}^{-\psi(y)}\,\mathrm{d}y$ with respect to Lebesgue volume on
$E$. -/
def potentialMeasure (ψ : E → ℝ) : Measure E :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-ψ y)))

/-- Definitional unfolding of `MeasureTheory.potentialMeasure`. -/
theorem potentialMeasure_def (ψ : E → ℝ) :
    potentialMeasure ψ = volume.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (-ψ y))) := rfl

private lemma integrable_mul_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w f : α → ℝ} {M : ℝ} (hw : Integrable w μ) (hw_nn : ∀ x, 0 ≤ w x)
    (hf : AEStronglyMeasurable f μ) (hb : ∀ x, |f x| ≤ M) :
    Integrable (fun x ↦ w x * f x) μ :=
  (hw.mul_const M).mono' (hw.aestronglyMeasurable.mul hf) (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn x)]
    exact mul_le_mul_of_nonneg_left (hb x) (hw_nn x))

private lemma integrable_exp_neg_of_isProbabilityMeasure {ψ : E → ℝ} (hψ : Continuous ψ)
    (hprob : IsProbabilityMeasure (potentialMeasure ψ)) :
    Integrable (fun y ↦ Real.exp (-ψ y)) volume ∧ ∫ y, Real.exp (-ψ y) = 1 := by
  have hmeas : Measurable (fun y ↦ Real.exp (-ψ y)) := (Real.continuous_exp.comp hψ.neg).measurable
  have hlint : ∫⁻ y, ENNReal.ofReal (Real.exp (-ψ y)) = 1 := by
    simpa [potentialMeasure_def] using measure_univ (μ := potentialMeasure ψ)
  have hint : Integrable (fun y ↦ Real.exp (-ψ y)) volume :=
    ⟨hmeas.aestronglyMeasurable, by
      change (∫⁻ y, ‖Real.exp (-ψ y)‖ₑ) < (⊤ : ℝ≥0∞)
      simp_rw [Real.eNorm_of_nonneg (Real.exp_nonneg _)]
      rw [hlint]; exact ENNReal.one_lt_top⟩
  refine ⟨hint, ?_⟩
  have h_ofReal := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  rw [hlint] at h_ofReal
  have h1 := congrArg ENNReal.toReal h_ofReal
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _), ENNReal.toReal_one] at h1

private lemma integral_potentialMeasure_eq {ψ : E → ℝ} (hψ : Continuous ψ) (h : E → ℝ) :
    ∫ y, h y ∂(potentialMeasure ψ) = ∫ y, Real.exp (-ψ y) * h y := by
  have hmeas : Measurable (fun y ↦ ENNReal.ofReal (Real.exp (-ψ y))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hψ.neg).measurable
  rw [potentialMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1 with y; rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma regularized_pointwise_prekopa_bound
    {ψ g : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y : E, ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g)
    {δ η : ℝ} (hδ : 0 < δ) (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ x y : E,
      (ε / 2) * (g x - g y) -
          ((regPot ψ δ x + regPot ψ δ y) / 2 - regPot ψ δ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) ≤
        (ε ^ 2 / (2 * (1 - 2 * η))) *
          potentialCarreDuChamp (regPot ψ δ) g g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  set ψδ := regPot ψ δ
  have hψδ := contDiff_regPot hψ δ
  have hpdδ : ∀ y v : E, v ≠ 0 → 0 < ⟪potentialHessian ψδ y v, v⟫ :=
    fun y v hv ↦ inner_potentialHessian_regPot_pos hψ hpd hδ y hv
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_ball (0 : E)
  set R := max R₀ 1
  have hsupp_R : ∀ u : E, u ∉ Metric.ball (0 : E) R → g u = 0 := fun u hu ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      hu (Metric.ball_subset_ball (le_max_left R₀ 1) (hR₀ hmem))
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hg.continuous
  set M_g := max M₀ 0
  have hg_bdd : ∀ u : E, |g u| ≤ M_g := fun u ↦
    (Real.norm_eq_abs (g u) ▸ hM₀ u).trans (le_max_left M₀ 0)
  obtain ⟨L_g, hLg_nn, hg_lin⟩ := exists_midpoint_linear_approx_bound hg hsupp
  have huc : UniformContinuousOn (fderiv ℝ (gradient ψδ)) (Metric.closedBall (0 : E) (R + 2)) :=
    (isCompact_closedBall (0 : E) (R + 2)).uniformContinuousOn_of_continuous
      ((contDiff_gradient_of_contDiff_two hψδ).continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (η * δ) (mul_pos hη0 hδ)
  set ρ := min ρ₀ (1 / 2)
  have hρ_pos : 0 < ρ := lt_min hρ₀_pos (by norm_num)
  have hρ_lt_one : ρ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hMg_nn : 0 ≤ M_g := le_max_right M₀ 0
  set ε₀ := min ((δ * ρ ^ 2) / (8 * (M_g + 1))) ((η * δ) / (4 * (L_g + 1)))
  refine ⟨ε₀, by positivity, fun ε hε_pos hε_lt x y ↦ ?_⟩
  set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y; set h := x - y
  have h12η : 0 < 1 - 2 * η := by linarith
  have hRHS_nn : 0 ≤ (ε ^ 2 / (2 * (1 - 2 * η))) * potentialCarreDuChamp ψδ g g z :=
    mul_nonneg (div_nonneg (sq_nonneg ε) (by positivity))
      (potentialCarreDuChamp_self_nonneg hψδ (hpdδ z) g)
  have hstrong : (δ / 8) * ‖h‖ ^ 2 ≤ (ψδ x + ψδ y) / 2 - ψδ z := by
    have := midpoint_sub_ge_of_inner_potentialHessian_ge hψδ (x := x) (y := y)
      (m := δ * ‖h‖ ^ 2) fun _ _ ↦ inner_potentialHessian_regPot_ge hψ hpd δ _ h
    linarith
  by_cases hdist : ρ ≤ ‖h‖
  · have hε1 : ε * (8 * (M_g + 1)) < δ * ρ ^ 2 :=
      (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hε_lt (min_le_left _ _))
    have hmid_ge : (δ / 8) * ρ ^ 2 ≤ (ψδ x + ψδ y) / 2 - ψδ z :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hdist 2) (by positivity))
        hstrong
    nlinarith [(abs_le.mp (hg_bdd x)).2, (abs_le.mp (hg_bdd y)).1, hε_pos, hMg_nn]
  · push Not at hdist
    by_cases hz : z ∈ Metric.closedBall (0 : E) (R + 1)
    · have hloc : ((1 - η) / 8) * ⟪potentialHessian ψδ z h, h⟫ ≤ (ψδ x + ψδ y) / 2 - ψδ z := by
        have hm := midpoint_sub_ge_of_inner_potentialHessian_ge hψδ (x := x) (y := y)
          (m := (1 - η) * ⟪potentialHessian ψδ z h, h⟫) fun s hs ↦ ?_
        · linarith
        · set w := z + s • h
          have hz_mem : z ∈ Metric.closedBall (0 : E) (R + 2) :=
            Metric.closedBall_subset_closedBall (by linarith) hz
          have hwz_norm : ‖w - z‖ < ρ₀ := by
            rw [show ‖w - z‖ = |s| * ‖h‖ by simp [w, norm_smul]]
            have hlt : (1 / 2 : ℝ) * ρ < ρ := by linarith [hρ_pos]
            exact (mul_le_mul hs hdist.le (norm_nonneg _) (by norm_num)).trans_lt
              (lt_of_lt_of_le hlt (min_le_left _ _))
          have hw_mem : w ∈ Metric.closedBall (0 : E) (R + 2) := by
            rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
            have hwz1 : ‖w - z‖ ≤ 1 := by
              rw [show ‖w - z‖ = |s| * ‖h‖ by simp [w, norm_smul]]
              exact (mul_le_mul hs (hdist.trans hρ_lt_one).le (norm_nonneg _)
                (by norm_num)).trans (by norm_num)
            calc ‖w‖ = ‖z + (w - z)‖ := by abel_nf
              _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
              _ ≤ R + 2 := by linarith
          have hop : ‖fderiv ℝ (gradient ψδ) w - fderiv ℝ (gradient ψδ) z‖ < η * δ := by
            simpa [dist_eq_norm] using
              hρ₀ w hw_mem z hz_mem (by simpa [dist_eq_norm] using hwz_norm)
          have hdiff : |⟪potentialHessian ψδ w h, h⟫ - ⟪potentialHessian ψδ z h, h⟫| ≤
              η * δ * ‖h‖ ^ 2 := by
            rw [show ⟪potentialHessian ψδ w h, h⟫ - ⟪potentialHessian ψδ z h, h⟫ =
                ⟪(fderiv ℝ (gradient ψδ) w - fderiv ℝ (gradient ψδ) z) h, h⟫ by
                  simp [inner_sub_left], ← Real.norm_eq_abs]
            calc ‖⟪(fderiv ℝ (gradient ψδ) w - fderiv ℝ (gradient ψδ) z) h, h⟫‖
                ≤ ‖fderiv ℝ (gradient ψδ) w - fderiv ℝ (gradient ψδ) z‖ * ‖h‖ * ‖h‖ :=
                  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
                    ((fderiv ℝ (gradient ψδ) w - fderiv ℝ (gradient ψδ) z).le_opNorm h)
                    (norm_nonneg h))
              _ ≤ (η * δ) * ‖h‖ * ‖h‖ := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hop.le (norm_nonneg h)) (norm_nonneg h)
              _ = η * δ * ‖h‖ ^ 2 := by ring
          nlinarith [inner_potentialHessian_regPot_ge hψ hpd δ z h,
            (abs_sub_le_iff.mp hdiff).2, hη0]
      have hε2 : ε * (4 * (L_g + 1)) < η * δ :=
        (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le hε_lt (min_le_right _ _))
      have hεL : (ε * L_g) / 2 ≤ (η / 8) * δ := by nlinarith [hε_pos, hLg_nn]
      have hg_step : (ε / 2) * (g x - g y) ≤
          (ε / 2) * ⟪gradient g z, h⟫ + (η / 8) * ⟪potentialHessian ψδ z h, h⟫ := by
        have h1 := (abs_sub_le_iff.mp (hg_lin x y)).1
        have hδh := inner_potentialHessian_regPot_ge hψ hpd δ z h
        calc (ε / 2) * (g x - g y) ≤ (ε / 2) * (⟪gradient g z, h⟫ + L_g * ‖h‖ ^ 2) := by
              nlinarith [hε_pos]
          _ = (ε / 2) * ⟪gradient g z, h⟫ + ((ε * L_g) / 2) * ‖h‖ ^ 2 := by ring
          _ ≤ (ε / 2) * ⟪gradient g z, h⟫ + ((η / 8) * δ) * ‖h‖ ^ 2 := by gcongr
          _ = (ε / 2) * ⟪gradient g z, h⟫ + (η / 8) * (δ * ‖h‖ ^ 2) := by ring
          _ ≤ (ε / 2) * ⟪gradient g z, h⟫ + (η / 8) * ⟪potentialHessian ψδ z h, h⟫ := by gcongr
      set A := potentialHessian ψδ z; set Ainv := potentialHessianInv ψδ z
      set u := gradient g z
      have hAAinv : A (Ainv u) = u :=
        potentialHessian_potentialHessianInv_apply (injective_potentialHessian_of_pos (hpdδ z)) u
      set w := h - (2 * ε / (1 - 2 * η)) • Ainv u
      have hw_nn : 0 ≤ ((1 - 2 * η) / 8) * ⟪A w, w⟫ :=
        mul_nonneg (by positivity) (inner_potentialHessian_nonneg_of_pos (hpdδ z) w)
      have hAhAinv : ⟪A h, Ainv u⟫ = ⟪u, h⟫ := by
        rw [potentialHessian_isSymmetric hψδ z h (Ainv u), hAAinv, real_inner_comm]
      have huA : ⟪u, Ainv u⟫ = potentialCarreDuChamp ψδ g g z := by rw [real_inner_comm]; rfl
      have hexp_sq : ((1 - 2 * η) / 8) * ⟪A w, w⟫ =
          ((1 - 2 * η) / 8) * ⟪A h, h⟫ - (ε / 2) * ⟪u, h⟫ +
            (ε ^ 2 / (2 * (1 - 2 * η))) * potentialCarreDuChamp ψδ g g z := by
        simp only [w, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, hAAinv, hAhAinv, huA]
        have hne : 1 - 2 * η ≠ 0 := h12η.ne'
        field_simp [hne]; ring
      linarith [hg_step, hloc, hw_nn, hexp_sq]
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have hhalf_lt : ‖(1 / 2 : ℝ) • h‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [hdist, hρ_lt_one]
      have hgx : g x = 0 := hsupp_R x <| by
        rw [Metric.mem_ball, dist_zero_right, not_lt]
        have : ‖z‖ ≤ ‖x‖ + ‖(1 / 2 : ℝ) • h‖ := by
          rw [show z = x - (1 / 2 : ℝ) • h by simp only [z, h]; module]; exact norm_sub_le _ _
        linarith
      have hgy : g y = 0 := hsupp_R y <| by
        rw [Metric.mem_ball, dist_zero_right, not_lt]
        have : ‖z‖ ≤ ‖y‖ + ‖(1 / 2 : ℝ) • h‖ := by
          rw [show z = y + (1 / 2 : ℝ) • h by simp only [z, h]; module]; exact norm_add_le _ _
        linarith
      have h0le : 0 ≤ (ψδ x + ψδ y) / 2 - ψδ z := le_trans (by positivity) hstrong
      rw [hgx, hgy, sub_self, mul_zero]; linarith

private lemma regularized_variance_bound_of_pos
    {ψ g : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y : E, ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hint_ψ : Integrable (fun y ↦ Real.exp (-ψ y)) volume)
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ) :
    (∫ y, Real.exp (-regPot ψ δ y)) * (∫ y, Real.exp (-regPot ψ δ y) * (g y) ^ 2) -
        (∫ y, Real.exp (-regPot ψ δ y) * g y) ^ 2 ≤
      (∫ y, Real.exp (-regPot ψ δ y)) *
        ∫ y, Real.exp (-regPot ψ δ y) * potentialCarreDuChamp (regPot ψ δ) g g y := by
  set ψδ := regPot ψ δ; set w : E → ℝ := fun y ↦ Real.exp (-ψδ y)
  set Γδ : E → ℝ := potentialCarreDuChamp ψδ g g
  have hψδ := contDiff_regPot hψ δ
  have hinjδ : ∀ y : E, Function.Injective (potentialHessian ψδ y) := fun y ↦
    injective_potentialHessian_of_pos
      (fun v hv ↦ inner_potentialHessian_regPot_pos hψ hpd hδ y hv)
  have hw_cont : Continuous w := Real.continuous_exp.comp hψδ.continuous.neg
  have hw_nn : ∀ y, 0 ≤ w y := fun _ ↦ Real.exp_nonneg _
  have hw_int : Integrable w volume :=
    hint_ψ.mono' hw_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (hw_nn y)]
      exact Real.exp_le_exp.mpr (by dsimp only [ψδ, regPot]; nlinarith [sq_nonneg ‖y‖, hδ.le]))
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hg.continuous
  set M_g := max M₀ 1
  have hMg_pos : 0 < M_g := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hg_bdd : ∀ y : E, |g y| ≤ M_g := fun y ↦
    (Real.norm_eq_abs (g y) ▸ hM₀ y).trans (le_max_left M₀ 1)
  have hΓδ_cont : Continuous Γδ :=
    continuous_potentialCarreDuChamp hψδ hinjδ (hg.of_le one_le_two) (hg.of_le one_le_two)
  have hΓδ_nn : ∀ y, 0 ≤ Γδ y := fun y ↦
    potentialCarreDuChamp_self_nonneg hψδ
      (fun v hv ↦ inner_potentialHessian_regPot_pos hψ hpd hδ y hv) g
  obtain ⟨B₀, hB₀⟩ :=
    (hasCompactSupport_potentialCarreDuChamp hsupp).exists_bound_of_continuous hΓδ_cont
  set B_Γ := max B₀ 1
  have hBΓ_pos : 0 < B_Γ := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  have hΓδ_bdd : ∀ y : E, Γδ y ≤ B_Γ := fun y ↦
    (le_abs_self _).trans ((Real.norm_eq_abs (Γδ y) ▸ hB₀ y).trans (le_max_left B₀ 1))
  have hwg_int := integrable_mul_of_abs_le hw_int hw_nn hg.continuous.aestronglyMeasurable hg_bdd
  have hwg2_int : Integrable (fun y ↦ w y * (g y) ^ 2) volume :=
    integrable_mul_of_abs_le hw_int hw_nn
      (by fun_prop : Continuous fun y ↦ (g y) ^ 2).aestronglyMeasurable (M := M_g ^ 2) fun y ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd y) 2
  have hwΓ_int := integrable_mul_of_abs_le hw_int hw_nn hΓδ_cont.aestronglyMeasurable fun y ↦ by
    rw [abs_of_nonneg (hΓδ_nn y)]; exact hΓδ_bdd y
  set Z := ∫ y, w y; set m₁ := ∫ y, w y * g y
  set m₂ := ∫ y, w y * (g y) ^ 2; set G := ∫ y, w y * Γδ y
  have hZ_nn : 0 ≤ Z := integral_nonneg hw_nn
  have hm₂_nn : 0 ≤ m₂ := integral_nonneg fun y ↦ mul_nonneg (hw_nn y) (sq_nonneg _)
  have hm₁_abs : |m₁| ≤ M_g * Z := by
    calc |m₁| = ‖∫ y, w y * g y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖w y * g y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, w y * M_g := integral_mono hwg_int.norm (hw_int.mul_const M_g) fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn y)]
            exact mul_le_mul_of_nonneg_left (hg_bdd y) (hw_nn y)
      _ = M_g * Z := by rw [integral_mul_const, mul_comm]
  have h_eta : ∀ η ∈ Ioo (0 : ℝ) (1 / 4), Z * m₂ - m₁ ^ 2 ≤ (1 - 2 * η)⁻¹ * (Z * G) := by
    rintro η ⟨hη0, hη1⟩
    have h12η : 0 < 1 - 2 * η := by linarith
    set c := (2 * (1 - 2 * η))⁻¹
    have hc_pos : 0 < c := by positivity
    obtain ⟨ε₀, hε₀_pos, hpw⟩ := regularized_pointwise_prekopa_bound hψ hpd hg hsupp hδ hη0 hη1
    set ε₁ := min ε₀ (min (3 * M_g)⁻¹ (Real.sqrt (c * B_Γ)⁻¹))
    have hε₁_pos : 0 < ε₁ := by positivity
    let qL : ℝ → ℝ := fun ε ↦ Z * m₂ - m₁ ^ 2 - 2 * ε * Z ^ 2 * M_g ^ 3 +
      ε ^ 2 * ((1 / 4) * m₂ ^ 2 - ε * Z * m₂ * M_g ^ 3 + ε ^ 2 * Z ^ 2 * M_g ^ 6)
    let qU : ℝ → ℝ := fun ε ↦ 2 * c * Z * G + ε ^ 2 * (c ^ 2 * G ^ 2 +
      2 * c ^ 2 * B_Γ ^ 2 * Z ^ 2 + 2 * c ^ 3 * ε ^ 2 * G * B_Γ ^ 2 * Z +
      c ^ 4 * ε ^ 4 * B_Γ ^ 4 * Z ^ 2)
    have hq_le : ∀ ε ∈ Ioo (0 : ℝ) ε₁, qL ε ≤ qU ε := by
      rintro ε ⟨hε_pos, hε_lt⟩
      have hε_lt0 : ε < ε₀ := lt_of_lt_of_le hε_lt (min_le_left _ _)
      have hε_Mg3 : ε * M_g ≤ 1 / 3 := by
        have h1 : ε < (3 * M_g)⁻¹ :=
          lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
        have h2 := mul_le_mul_of_nonneg_right h1.le (mul_pos (by norm_num : (0 : ℝ) < 3) hMg_pos).le
        rw [inv_mul_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hMg_pos).ne'] at h2; linarith
      have hε_Mg : ε * M_g ≤ 1 := by linarith
      have hε_BΓ : c * ε ^ 2 * B_Γ ≤ 1 := by
        have h1 : ε < Real.sqrt (c * B_Γ)⁻¹ :=
          lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
        have hsq : ε ^ 2 ≤ (c * B_Γ)⁻¹ :=
          (pow_le_pow_left₀ hε_pos.le h1.le 2).trans_eq (Real.sq_sqrt (by positivity))
        calc c * ε ^ 2 * B_Γ = ε ^ 2 * (c * B_Γ) := by ring
          _ ≤ (c * B_Γ)⁻¹ * (c * B_Γ) :=
                mul_le_mul_of_nonneg_right hsq (mul_nonneg hc_pos.le hBΓ_pos.le)
          _ = 1 := inv_mul_cancel₀ (mul_pos hc_pos hBΓ_pos).ne'
      let F₁ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w x * Real.exp (ε * g x))
      let F₂ : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (w y * Real.exp (-ε * g y))
      let F₃ : E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (w z * Real.exp (c * ε ^ 2 * Γδ z))
      have hF₁_m : Measurable F₁ := ENNReal.measurable_ofReal.comp
        (hw_cont.mul (Real.continuous_exp.comp (continuous_const.mul hg.continuous))).measurable
      have hF₂_m : Measurable F₂ := ENNReal.measurable_ofReal.comp
        (hw_cont.mul (Real.continuous_exp.comp (continuous_const.mul hg.continuous))).measurable
      have hF₃_m : Measurable F₃ := ENNReal.measurable_ofReal.comp
        (hw_cont.mul (Real.continuous_exp.comp (continuous_const.mul hΓδ_cont))).measurable
      have hF_pw : ∀ x y : E,
          (F₁ x).rpow (1 - 1 / 2) * (F₂ y).rpow (1 / 2) ≤
            F₃ ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y) := fun x y ↦ by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        have he1 : w x * Real.exp (ε * g x) = Real.exp (ε * g x - ψδ x) := by
          simp only [w, ← Real.exp_add]; ring_nf
        have he2 : w y * Real.exp (-ε * g y) = Real.exp (-ε * g y - ψδ y) := by
          simp only [w, ← Real.exp_add]; ring_nf
        have he3 : w ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) *
            Real.exp (c * ε ^ 2 * Γδ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) =
            Real.exp ((ε ^ 2 / (2 * (1 - 2 * η))) *
              Γδ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) -
              ψδ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) := by
          simp only [w, c, ← Real.exp_add]; congr 1; ring
        dsimp only [F₁, F₂, F₃]
        rw [he1, he2, he3, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),
          ← Real.exp_mul, ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hpw ε hε_pos hε_lt0 x y]))
      have hPL_ineq := (Measure.hasPrekopaLeindler_def (volume : Measure E) (1 / 2)).mp
        (TauCeti.hasPrekopaLeindler_volume E (θ := 1 / 2) (by norm_num) (by norm_num))
        hF₁_m hF₂_m hF₃_m hF_pw
      have hIs_int : ∀ s : ℝ, |s| = 1 → Integrable (fun x ↦ w x * Real.exp (s * ε * g x)) volume :=
        fun s hs ↦ integrable_mul_of_abs_le hw_int hw_nn
          (by fun_prop : Continuous fun x ↦ Real.exp (s * ε * g x)).aestronglyMeasurable
          (M := Real.exp 1) fun x ↦ by
            rw [abs_of_nonneg (Real.exp_nonneg _)]; apply Real.exp_le_exp.mpr
            calc s * ε * g x ≤ |s * ε * g x| := le_abs_self _
              _ = ε * |g x| := by rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hε_pos]
              _ ≤ 1 := (mul_le_mul_of_nonneg_left (hg_bdd x) hε_pos.le).trans hε_Mg
      have hI₁_int : Integrable (fun x ↦ w x * Real.exp (ε * g x)) volume := by
        simpa [one_mul] using hIs_int 1 (by norm_num)
      have hI₂_int : Integrable (fun y ↦ w y * Real.exp (-ε * g y)) volume := by
        simpa [neg_one_mul] using hIs_int (-1) (by norm_num)
      have hI₃_int : Integrable (fun z ↦ w z * Real.exp (c * ε ^ 2 * Γδ z)) volume :=
        integrable_mul_of_abs_le hw_int hw_nn
          (by fun_prop : Continuous fun z ↦ Real.exp (c * ε ^ 2 * Γδ z)).aestronglyMeasurable
          (M := Real.exp 1) fun z ↦ by
            rw [abs_of_nonneg (Real.exp_nonneg _)]
            exact Real.exp_le_exp.mpr
              ((mul_le_mul_of_nonneg_left (hΓδ_bdd z) (by positivity)).trans hε_BΓ)
      set I₁ := ∫ x, w x * Real.exp (ε * g x); set I₂ := ∫ y, w y * Real.exp (-ε * g y)
      set I₃ := ∫ z, w z * Real.exp (c * ε ^ 2 * Γδ z)
      have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun x ↦ mul_nonneg (hw_nn x) (Real.exp_nonneg _)
      have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun y ↦ mul_nonneg (hw_nn y) (Real.exp_nonneg _)
      have hI₃_nn : 0 ≤ I₃ := integral_nonneg fun z ↦ mul_nonneg (hw_nn z) (Real.exp_nonneg _)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        ← ofReal_integral_eq_lintegral_ofReal hI₁_int
          (ae_of_all _ fun x ↦ mul_nonneg (hw_nn x) (Real.exp_nonneg _)),
        ← ofReal_integral_eq_lintegral_ofReal hI₂_int
          (ae_of_all _ fun y ↦ mul_nonneg (hw_nn y) (Real.exp_nonneg _)),
        ← ofReal_integral_eq_lintegral_ofReal hI₃_int
          (ae_of_all _ fun z ↦ mul_nonneg (hw_nn z) (Real.exp_nonneg _)),
        ENNReal.ofReal_rpow_of_nonneg hI₁_nn (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hI₂_nn (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hI₁_nn _),
        ENNReal.ofReal_le_ofReal_iff hI₃_nn] at hPL_ineq
      have hprod_le : I₁ * I₂ ≤ I₃ ^ 2 := by
        have hsq := pow_le_pow_left₀
          (mul_nonneg (Real.rpow_nonneg hI₁_nn _) (Real.rpow_nonneg hI₂_nn _)) hPL_ineq 2
        rwa [mul_pow, ← Real.rpow_natCast (I₁ ^ (1 / 2 : ℝ)),
          ← Real.rpow_natCast (I₂ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hI₁_nn,
          ← Real.rpow_mul hI₂_nn, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
          Real.rpow_one, Real.rpow_one] at hsq
      have hI_low : ∀ s : ℝ, |s| = 1 →
          Z + s * ε * m₁ + (ε ^ 2 / 2) * m₂ - ε ^ 3 * M_g ^ 3 * Z ≤
            ∫ x, w x * Real.exp (s * ε * g x) := fun s hs ↦ by
        have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
        have hi1 : Integrable (fun x ↦ w x + (s * ε) * (w x * g x)) volume :=
          Integrable.add hw_int (hwg_int.const_mul (s * ε))
        have hi2 : Integrable
            (fun x ↦ w x + (s * ε) * (w x * g x) + (ε ^ 2 / 2) * (w x * (g x) ^ 2)) volume :=
          Integrable.add hi1 (hwg2_int.const_mul (ε ^ 2 / 2))
        have hi3 : Integrable (fun x ↦
            w x + (s * ε) * (w x * g x) + (ε ^ 2 / 2) * (w x * (g x) ^ 2) -
              (ε ^ 3 * M_g ^ 3) * w x) volume :=
          Integrable.sub hi2 (hw_int.const_mul (ε ^ 3 * M_g ^ 3))
        have hmono := integral_mono hi3 (hIs_int s hs) fun x ↦ by
          have htx_eq : |s * ε * g x| = ε * |g x| := by
            rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hε_pos]
          have htx : |s * ε * g x| ≤ 1 :=
            htx_eq.le.trans ((mul_le_mul_of_nonneg_left (hg_bdd x) hε_pos.le).trans hε_Mg)
          have hcube : |s * ε * g x| ^ 3 ≤ ε ^ 3 * M_g ^ 3 := by
            rw [htx_eq, mul_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hg_bdd x) 3)
              (by positivity)
          have hsqx : (s * ε * g x) ^ 2 = ε ^ 2 * (g x) ^ 2 := by
            calc (s * ε * g x) ^ 2 = s ^ 2 * ε ^ 2 * (g x) ^ 2 := by ring
              _ = ε ^ 2 * (g x) ^ 2 := by rw [hs2, one_mul]
          calc w x + (s * ε) * (w x * g x) + (ε ^ 2 / 2) * (w x * (g x) ^ 2) -
                (ε ^ 3 * M_g ^ 3) * w x
              = w x * (1 + (s * ε * g x) + (s * ε * g x) ^ 2 / 2 - ε ^ 3 * M_g ^ 3) := by
                rw [hsqx]; ring
            _ ≤ w x * (1 + (s * ε * g x) + (s * ε * g x) ^ 2 / 2 - |s * ε * g x| ^ 3) :=
                mul_le_mul_of_nonneg_left (by linarith) (hw_nn x)
            _ ≤ w x * Real.exp (s * ε * g x) :=
                mul_le_mul_of_nonneg_left (exp_ge_quadratic_sub_cube htx) (hw_nn x)
        rw [integral_sub hi2 (hw_int.const_mul _), integral_add hi1 (hwg2_int.const_mul _),
          integral_add hw_int (hwg_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul] at hmono
        linarith
      have hI₁_low : Z + ε * m₁ + (ε ^ 2 / 2) * m₂ - ε ^ 3 * M_g ^ 3 * Z ≤ I₁ := by
        simpa [one_mul] using hI_low 1 (by norm_num)
      have hI₂_low : Z - ε * m₁ + (ε ^ 2 / 2) * m₂ - ε ^ 3 * M_g ^ 3 * Z ≤ I₂ := by
        have hm := hI_low (-1) (by norm_num)
        have heq : (∫ x, w x * Real.exp ((-1 : ℝ) * ε * g x)) = I₂ := by
          congr 1 with x; ring_nf
        rw [heq] at hm; linarith
      have hI₃_up : I₃ ≤ Z + c * ε ^ 2 * G + c ^ 2 * ε ^ 4 * B_Γ ^ 2 * Z := by
        have hi1 : Integrable (fun z ↦ w z + (c * ε ^ 2) * (w z * Γδ z)) volume :=
          Integrable.add hw_int (hwΓ_int.const_mul (c * ε ^ 2))
        have hi2 : Integrable (fun z ↦
            w z + (c * ε ^ 2) * (w z * Γδ z) + (c ^ 2 * ε ^ 4 * B_Γ ^ 2) * w z) volume :=
          Integrable.add hi1 (hw_int.const_mul (c ^ 2 * ε ^ 4 * B_Γ ^ 2))
        have hmono := integral_mono hI₃_int hi2 fun z ↦ by
          have htz_nn : 0 ≤ c * ε ^ 2 * Γδ z := by positivity [hΓδ_nn z]
          have htz : |c * ε ^ 2 * Γδ z| ≤ 1 := by
            rw [abs_of_nonneg htz_nn]
            exact (mul_le_mul_of_nonneg_left (hΓδ_bdd z) (by positivity)).trans hε_BΓ
          have hsq_z : (c * ε ^ 2 * Γδ z) ^ 2 ≤ c ^ 2 * ε ^ 4 * B_Γ ^ 2 := by
            calc (c * ε ^ 2 * Γδ z) ^ 2 = c ^ 2 * ε ^ 4 * (Γδ z) ^ 2 := by ring
              _ ≤ c ^ 2 * ε ^ 4 * B_Γ ^ 2 := mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (hΓδ_nn z) (hΓδ_bdd z) 2) (by positivity)
          calc w z * Real.exp (c * ε ^ 2 * Γδ z)
              ≤ w z * (1 + c * ε ^ 2 * Γδ z + (c * ε ^ 2 * Γδ z) ^ 2) :=
                mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq htz) (hw_nn z)
            _ ≤ w z * (1 + c * ε ^ 2 * Γδ z + c ^ 2 * ε ^ 4 * B_Γ ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (hw_nn z)
            _ = w z + (c * ε ^ 2) * (w z * Γδ z) + (c ^ 2 * ε ^ 4 * B_Γ ^ 2) * w z := by ring
        rw [integral_add hi1 (hw_int.const_mul _), integral_add hw_int (hwΓ_int.const_mul _),
          integral_const_mul, integral_const_mul] at hmono
        linarith
      set L₁ := Z + ε * m₁ + (ε ^ 2 / 2) * m₂ - ε ^ 3 * M_g ^ 3 * Z
      set L₂ := Z - ε * m₁ + (ε ^ 2 / 2) * m₂ - ε ^ 3 * M_g ^ 3 * Z
      set U₃ := Z + c * ε ^ 2 * G + c ^ 2 * ε ^ 4 * B_Γ ^ 2 * Z
      have hcube_Z : ε ^ 3 * M_g ^ 3 * Z ≤ (1 / 27) * Z := by
        have hc3 : (ε * M_g) ^ 3 ≤ 1 / 27 :=
          (pow_le_pow_left₀ (mul_nonneg hε_pos.le hMg_pos.le) hε_Mg3 3).trans_eq (by norm_num)
        calc ε ^ 3 * M_g ^ 3 * Z = (ε * M_g) ^ 3 * Z := by ring
          _ ≤ (1 / 27) * Z := mul_le_mul_of_nonneg_right hc3 hZ_nn
      have hεm₁_le : ε * |m₁| ≤ (1 / 3) * Z := by
        calc ε * |m₁| ≤ ε * (M_g * Z) := mul_le_mul_of_nonneg_left hm₁_abs hε_pos.le
          _ = (ε * M_g) * Z := by ring
          _ ≤ (1 / 3) * Z := mul_le_mul_of_nonneg_right hε_Mg3 hZ_nn
      have hL₂_nn : 0 ≤ L₂ := by dsimp only [L₂]; nlinarith [le_abs_self m₁, hε_pos, hm₂_nn, hZ_nn]
      have hLU : L₁ * L₂ ≤ U₃ ^ 2 :=
        (mul_le_mul hI₁_low hI₂_low hL₂_nn hI₁_nn).trans
          (hprod_le.trans (pow_le_pow_left₀ hI₃_nn hI₃_up 2))
      rw [show L₁ * L₂ = Z ^ 2 + ε ^ 2 * qL ε by dsimp only [L₁, L₂, qL]; ring,
        show U₃ ^ 2 = Z ^ 2 + ε ^ 2 * qU ε by dsimp only [U₃, qU]; ring] at hLU
      exact le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos hε_pos)
    have hqL_lim : Tendsto qL (𝓝[>] 0) (𝓝 (Z * m₂ - m₁ ^ 2)) := by
      have hcL : Continuous qL := by dsimp only [qL]; fun_prop
      simpa [qL] using (hcL.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hqU_lim : Tendsto qU (𝓝[>] 0) (𝓝 ((1 - 2 * η)⁻¹ * (Z * G))) := by
      have hcU : Continuous qU := by dsimp only [qU]; fun_prop
      have hq0 : qU 0 = (1 - 2 * η)⁻¹ * (Z * G) := by
        dsimp only [qU, c]; field_simp [h12η.ne']; ring
      exact hq0 ▸ (hcU.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hqL_lim hqU_lim
      (by filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₁_pos)] with ε h1 h2 using hq_le ε ⟨h1, h2⟩)
  have hη_lim : Tendsto (fun η : ℝ ↦ (1 - 2 * η)⁻¹ * (Z * G)) (𝓝[>] 0) (𝓝 (Z * G)) := by
    have hcont : ContinuousAt (fun η : ℝ ↦ (1 - 2 * η)⁻¹ * (Z * G)) 0 :=
      (ContinuousAt.inv₀ (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (by norm_num)).mul continuousAt_const
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hη_lim
    (by filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with η h1 h2
          using h_eta η ⟨h1, h2⟩)

private lemma tendsto_integral_regPot_mul_of_bdd {ψ u : E → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hint_ψ : Integrable (fun y ↦ Real.exp (-ψ y)) volume)
    (hu : Continuous u) (hb : ∀ y, |u y| ≤ M) :
    Tendsto (fun δ : ℝ ↦ ∫ y, Real.exp (-regPot ψ δ y) * u y) (𝓝[>] 0)
      (𝓝 (∫ y, Real.exp (-ψ y) * u y)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ Real.exp (-ψ y) * M)
    (Eventually.of_forall fun δ ↦
      ((Real.continuous_exp.comp (contDiff_regPot hψ δ).continuous.neg).mul
        hu).aestronglyMeasurable)
    ?_ (hint_ψ.mul_const M) (ae_of_all _ fun y ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (by unfold regPot; nlinarith [sq_nonneg ‖y‖, hδ.le]))
        (hb y) (abs_nonneg _) (Real.exp_nonneg _)
  · have hc : Continuous (fun δ : ℝ ↦ Real.exp (-regPot ψ δ y) * u y) := by
      unfold regPot; fun_prop
    simpa [regPot] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- Multidimensional Brascamp–Lieb variance inequality for smooth compactly supported observables
against a probability measure $\mathrm{d}\nu_\psi(y) = \mathrm{e}^{-\psi(y)}\,\mathrm{d}y$ with
strictly positive definite Hessian $\nabla^2 \psi(y) \succ 0$. -/
theorem variance_le_integral_potentialCarreDuChamp_of_hasCompactSupport
    {ψ g : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y : E, ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hprob : IsProbabilityMeasure (potentialMeasure ψ))
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g) :
    variance g (potentialMeasure ψ) ≤
      ∫ y, potentialCarreDuChamp ψ g g y ∂(potentialMeasure ψ) := by
  obtain ⟨hint_ψ, hZ0⟩ := integrable_exp_neg_of_isProbabilityMeasure hψ.continuous hprob
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hg.continuous
  set M_g := max M₀ 0
  have hg_bdd : ∀ y : E, |g y| ≤ M_g := fun y ↦
    (Real.norm_eq_abs (g y) ▸ hM₀ y).trans (le_max_left M₀ 0)
  have hΓ_cont : Continuous (potentialCarreDuChamp ψ g g) :=
    continuous_potentialCarreDuChamp hψ (fun y ↦ injective_potentialHessian_of_pos (hpd y))
      (hg.of_le one_le_two) (hg.of_le one_le_two)
  obtain ⟨B₀, hB₀⟩ :=
    (hasCompactSupport_potentialCarreDuChamp hsupp).exists_bound_of_continuous hΓ_cont
  have hΓ_int_vol := integrable_mul_of_abs_le hint_ψ (fun _ ↦ Real.exp_nonneg _)
    hΓ_cont.aestronglyMeasurable (M := max B₀ 0) fun y ↦ by
      rw [← Real.norm_eq_abs]; exact (hB₀ y).trans (le_max_left B₀ 0)
  have hZ_lim : Tendsto (fun δ : ℝ ↦ ∫ y, Real.exp (-regPot ψ δ y)) (𝓝[>] 0) (𝓝 1) := by
    simpa [mul_one, hZ0] using tendsto_integral_regPot_mul_of_bdd (u := fun _ ↦ (1 : ℝ)) (M := 1)
      hψ hint_ψ continuous_const (fun _ ↦ by norm_num)
  have hm₁_lim := tendsto_integral_regPot_mul_of_bdd hψ hint_ψ hg.continuous hg_bdd
  have hm₂_lim := tendsto_integral_regPot_mul_of_bdd (u := fun y ↦ (g y) ^ 2) (M := M_g ^ 2)
    hψ hint_ψ (by fun_prop) fun y ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd y) 2
  have hG_lim : Tendsto
      (fun δ : ℝ ↦ ∫ y, Real.exp (-regPot ψ δ y) * potentialCarreDuChamp (regPot ψ δ) g g y)
      (𝓝[>] 0) (𝓝 (∫ y, Real.exp (-ψ y) * potentialCarreDuChamp ψ g g y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ Real.exp (-ψ y) * potentialCarreDuChamp ψ g g y) ?_ ?_ hΓ_int_vol
      (ae_of_all _ fun y ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact ((Real.continuous_exp.comp (contDiff_regPot hψ δ).continuous.neg).mul
        (continuous_potentialCarreDuChamp (contDiff_regPot hψ δ)
          (fun y ↦ injective_potentialHessian_of_pos
            (fun v hv ↦ inner_potentialHessian_regPot_pos hψ hpd hδ y hv))
          (hg.of_le one_le_two) (hg.of_le one_le_two))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact ae_of_all _ fun y ↦ by
        have hnn := potentialCarreDuChamp_self_nonneg (contDiff_regPot hψ δ)
          (fun v hv ↦ inner_potentialHessian_regPot_pos hψ hpd hδ y hv) g
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hnn]
        exact mul_le_mul (Real.exp_le_exp.mpr (by unfold regPot; nlinarith [sq_nonneg ‖y‖, hδ.le]))
          (potentialCarreDuChamp_regPot_le hψ hpd hδ g y) hnn (Real.exp_nonneg _)
    · have hc : Continuous (fun δ : ℝ ↦ Real.exp (-regPot ψ δ y)) := by unfold regPot; fun_prop
      have hexp : Tendsto (fun δ : ℝ ↦ Real.exp (-regPot ψ δ y)) (𝓝[>] 0) (𝓝 (Real.exp (-ψ y))) :=
        by simpa [regPot] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      exact hexp.mul (tendsto_potentialCarreDuChamp_regPot hψ hpd y)
  have hlim_ineq := le_of_tendsto_of_tendsto
    ((hZ_lim.mul hm₂_lim).sub (hm₁_lim.pow 2)) (hZ_lim.mul hG_lim)
    (by filter_upwards [self_mem_nhdsWithin] with δ hδ using
          regularized_variance_bound_of_pos hψ hpd hint_ψ hg hsupp hδ)
  have hg_memLp : MemLp g 2 (potentialMeasure ψ) :=
    MemLp.of_bound hg.continuous.aestronglyMeasurable M_g
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hg_bdd y)
  rw [variance_eq_sub hg_memLp, show (g ^ 2 : E → ℝ) = fun y ↦ (g y) ^ 2 from rfl,
    integral_potentialMeasure_eq hψ.continuous, integral_potentialMeasure_eq hψ.continuous,
    integral_potentialMeasure_eq hψ.continuous]
  linarith [hlim_ineq]

/-- Multidimensional Brascamp–Lieb variance inequality extended to $C^2$ observables in
$L^2(\nu_\psi)$ admitting a smooth compactly supported cutoff approximation whose cutoff gradient
energy against $f^2$ vanishes in the limit. -/
theorem variance_le_integral_potentialCarreDuChamp
    {ψ f : E → ℝ} {χ : ℕ → E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpd : ∀ y : E, ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫)
    (hprob : IsProbabilityMeasure (potentialMeasure ψ))
    (hf : ContDiff ℝ 2 f) (hf2 : MemLp f 2 (potentialMeasure ψ))
    (hΓf : Integrable (fun y ↦ potentialCarreDuChamp ψ f f y) (potentialMeasure ψ))
    (hχ_diff : ∀ k, ContDiff ℝ 2 (χ k))
    (hχ_supp : ∀ k, HasCompactSupport (χ k))
    (hχ_bdd : ∀ k y, |χ k y| ≤ 1)
    (hχ_lim : ∀ y, Tendsto (fun k ↦ χ k y) atTop (𝓝 1))
    (hχ_err : Tendsto (fun k ↦
      ∫ y, (f y) ^ 2 * potentialCarreDuChamp ψ (χ k) (χ k) y ∂(potentialMeasure ψ))
      atTop (𝓝 0)) :
    variance f (potentialMeasure ψ) ≤
      ∫ y, potentialCarreDuChamp ψ f f y ∂(potentialMeasure ψ) := by
  set ν := potentialMeasure ψ
  let g : ℕ → E → ℝ := fun k y ↦ χ k y * f y
  have hinj : ∀ y : E, Function.Injective (potentialHessian ψ y) :=
    fun y ↦ injective_potentialHessian_of_pos (hpd y)
  have hg_diff : ∀ k, ContDiff ℝ 2 (g k) := fun k ↦ (hχ_diff k).mul hf
  have hg_supp : ∀ k, HasCompactSupport (g k) := fun k ↦ (hχ_supp k).mul_right
  have hg_le : ∀ k y, |g k y| ≤ |f y| := fun k y ↦ by
    dsimp only [g]; rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right (hχ_bdd k y) (abs_nonneg (f y))
  have hg_memLp : ∀ k, MemLp (g k) 2 ν := fun k ↦
    hf2.norm.mono' (hg_diff k).continuous.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hg_le k y)
  have hvar_lim : Tendsto (fun k ↦ variance (g k) ν) atTop (𝓝 (variance f ν)) := by
    have h1 := tendsto_integral_of_dominated_convergence (fun y ↦ ‖f y‖)
      (fun k ↦ (hg_diff k).continuous.aestronglyMeasurable) (hf2.integrable one_le_two).norm
      (fun k ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hg_le k y)
      (ae_of_all _ fun y ↦ by simpa [g] using (hχ_lim y).mul_const (f y))
    have h2 : Tendsto (fun k ↦ ∫ y, (g k y) ^ 2 ∂ν) atTop (𝓝 (∫ y, (f y) ^ 2 ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun y ↦ (f y) ^ 2)
        (fun k ↦ (by have := (hg_diff k).continuous; fun_prop :
          Continuous fun y ↦ (g k y) ^ 2).aestronglyMeasurable) hf2.integrable_sq
        (fun k ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (g k y), ← sq_abs (f y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_le k y) 2)
        (ae_of_all _ fun y ↦ by simpa [g, mul_pow] using ((hχ_lim y).pow 2).mul_const ((f y) ^ 2))
    have heq : (fun k ↦ variance (g k) ν) = fun k ↦ (∫ y, (g k y) ^ 2 ∂ν) - (∫ y, g k y ∂ν) ^ 2 :=
      funext fun k ↦ variance_eq_sub (hg_memLp k)
    rw [heq, variance_eq_sub hf2]; exact h2.sub (h1.pow 2)
  have h_eta : ∀ η : ℝ, 0 < η →
      variance f ν ≤ (1 + η) * ∫ y, potentialCarreDuChamp ψ f f y ∂ν := fun η hη ↦ by
    have hk_bound : ∀ k : ℕ, variance (g k) ν ≤
        (1 + η) * (∫ y, potentialCarreDuChamp ψ f f y ∂ν) +
          (1 + η⁻¹) * ∫ y, (f y) ^ 2 * potentialCarreDuChamp ψ (χ k) (χ k) y ∂ν := fun k ↦ by
      have hgk_bl := variance_le_integral_potentialCarreDuChamp_of_hasCompactSupport
        hψ hpd hprob (hg_diff k) (hg_supp k)
      have hΓgk_cont := continuous_potentialCarreDuChamp hψ hinj
        ((hg_diff k).of_le one_le_two) ((hg_diff k).of_le one_le_two)
      obtain ⟨C₁, hC₁⟩ :=
        (hasCompactSupport_potentialCarreDuChamp (hg_supp k)).exists_bound_of_continuous hΓgk_cont
      have hΓgk_int : Integrable (potentialCarreDuChamp ψ (g k) (g k)) ν :=
        Integrable.of_bound hΓgk_cont.aestronglyMeasurable C₁ (ae_of_all _ hC₁)
      have hΓχ_cont := continuous_potentialCarreDuChamp hψ hinj
        ((hχ_diff k).of_le one_le_two) ((hχ_diff k).of_le one_le_two)
      obtain ⟨C₂, hC₂⟩ :=
        (hasCompactSupport_potentialCarreDuChamp (hχ_supp k)).exists_bound_of_continuous hΓχ_cont
      have hf2Γχ_int := integrable_mul_of_abs_le hf2.integrable_sq (fun _ ↦ sq_nonneg _)
        hΓχ_cont.aestronglyMeasurable (M := max C₂ 0) fun y ↦ by
          rw [← Real.norm_eq_abs]; exact (hC₂ y).trans (le_max_left C₂ 0)
      have hrhs_int : Integrable (fun y ↦
          (1 + η) * potentialCarreDuChamp ψ f f y +
            (1 + η⁻¹) * ((f y) ^ 2 * potentialCarreDuChamp ψ (χ k) (χ k) y)) ν :=
        Integrable.add (hΓf.const_mul (1 + η)) (hf2Γχ_int.const_mul (1 + η⁻¹))
      have hmono := integral_mono hΓgk_int hrhs_int fun y ↦ by
        have hyoung := potentialCarreDuChamp_mul_self_le hψ (hpd y)
          ((hχ_diff k).of_le one_le_two) (hf.of_le one_le_two) hη
        have hχ2 : (χ k y) ^ 2 ≤ 1 := by
          have hb := abs_le.mp (hχ_bdd k y); nlinarith
        have hΓf_nn := potentialCarreDuChamp_self_nonneg hψ (hpd y) f
        have h1 : (1 + η) * (χ k y) ^ 2 * potentialCarreDuChamp ψ f f y ≤
            (1 + η) * potentialCarreDuChamp ψ f f y := by
          calc (1 + η) * (χ k y) ^ 2 * potentialCarreDuChamp ψ f f y
              = (χ k y) ^ 2 * ((1 + η) * potentialCarreDuChamp ψ f f y) := by ring
            _ ≤ 1 * ((1 + η) * potentialCarreDuChamp ψ f f y) :=
                  mul_le_mul_of_nonneg_right hχ2 (by positivity)
            _ = (1 + η) * potentialCarreDuChamp ψ f f y := one_mul _
        dsimp only [g]; linarith
      rw [integral_add (hΓf.const_mul _) (hf2Γχ_int.const_mul _),
        integral_const_mul, integral_const_mul] at hmono
      exact hgk_bl.trans hmono
    exact le_of_tendsto_of_tendsto hvar_lim
      (by simpa using tendsto_const_nhds.add (hχ_err.const_mul (1 + η⁻¹)))
      (Eventually.of_forall hk_bound)
  have hc : Continuous (fun η : ℝ ↦ (1 + η) * ∫ y, potentialCarreDuChamp ψ f f y ∂ν) := by fun_prop
  have hη_lim : Tendsto (fun η : ℝ ↦ (1 + η) * ∫ y, potentialCarreDuChamp ψ f f y ∂ν)
      (𝓝[>] 0) (𝓝 (∫ y, potentialCarreDuChamp ψ f f y ∂ν)) := by
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hη_lim
    (by filter_upwards [self_mem_nhdsWithin] with η hη using h_eta η hη)

end Measure

/-! ### 4. Concrete Witnesses (under standard Lean axioms) and Sharpness -/

section Witnesses

/-- Standard one-dimensional Gaussian potential
$\psi(y) = \frac{1}{2} y^2 + \frac{1}{2}\log(2\pi)$ on $\mathbb{R}$. -/
def stdGaussianPotential1D (y : ℝ) : ℝ := y ^ 2 / 2 + Real.log (2 * Real.pi) / 2

/-- Definitional unfolding of `MeasureTheory.stdGaussianPotential1D`. -/
theorem stdGaussianPotential1D_def (y : ℝ) :
    stdGaussianPotential1D y = y ^ 2 / 2 + Real.log (2 * Real.pi) / 2 := rfl

/-- The Boltzmann–Gibbs measure of `stdGaussianPotential1D` is `gaussianReal 0 1`. -/
theorem potentialMeasure_stdGaussianPotential1D :
    potentialMeasure stdGaussianPotential1D = gaussianReal 0 1 := by
  rw [potentialMeasure_def, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  congr 1 with y
  rw [gaussianPDF_def, gaussianPDFReal_def]
  congr 1
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsqrt :
      (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ = Real.exp (-(Real.log (2 * Real.pi) / 2)) := by
    conv_lhs => rw [NNReal.coe_one, mul_one, Real.sqrt_eq_rpow, ← Real.exp_log h2pi]
    rw [← Real.exp_mul, ← Real.exp_neg]; congr 1; ring
  rw [stdGaussianPotential1D_def, neg_add, Real.exp_add, hsqrt, mul_comm]
  congr 2; simp only [sub_zero, NNReal.coe_one, mul_one]; ring

/-- `potentialMeasure stdGaussianPotential1D` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_potentialMeasure_stdGaussianPotential1D :
    IsProbabilityMeasure (potentialMeasure stdGaussianPotential1D) := by
  rw [potentialMeasure_stdGaussianPotential1D]; infer_instance

/-- The potential Hessian of `stdGaussianPotential1D` at every $y \in \mathbb{R}$ is the identity
linear map. -/
theorem potentialHessian_stdGaussianPotential1D (y : ℝ) :
    potentialHessian stdGaussianPotential1D y = LinearMap.id := by
  have hgrad : gradient stdGaussianPotential1D = id := by
    ext z; rw [gradient_eq_deriv']
    have hd : HasDerivAt stdGaussianPotential1D z z := by
      unfold stdGaussianPotential1D
      convert ((hasDerivAt_pow 2 z).div_const 2).add_const (Real.log (2 * Real.pi) / 2) using 1
      ring
    exact hd.deriv
  exact LinearMap.ext fun v ↦ by simp [potentialHessian_apply, hgrad]

/-- For `stdGaussianPotential1D`, the inverse-Hessian carré du champ of `id` equals $1$
identically. -/
theorem potentialCarreDuChamp_stdGaussianPotential1D_id (y : ℝ) :
    potentialCarreDuChamp stdGaussianPotential1D id id y = 1 := by
  have hinj : Function.Injective (potentialHessian stdGaussianPotential1D y) := by
    rw [potentialHessian_stdGaussianPotential1D]; exact Function.injective_id
  have hinv : potentialHessianInv stdGaussianPotential1D y = LinearMap.id :=
    LinearMap.ext fun v ↦ by
      have := potentialHessian_potentialHessianInv_apply hinj v
      rwa [potentialHessian_stdGaussianPotential1D, LinearMap.id_apply] at this
  have hgid : gradient (id : ℝ → ℝ) y = 1 := by rw [gradient_eq_deriv', deriv_id]
  simp [potentialCarreDuChamp_def, hinv, hgid]

/-- The standard one-dimensional Gaussian saturates the Brascamp–Lieb inequality at the linear
observable $f(y) = y$:
$\mathrm{Var}_{\gamma_1}(y) = 1 = \int_{\mathbb{R}} \Gamma_\psi(y, y)\,\mathrm{d}\gamma_1$. -/
theorem variance_id_eq_integral_potentialCarreDuChamp_stdGaussianPotential1D :
    variance id (potentialMeasure stdGaussianPotential1D) =
      ∫ y, potentialCarreDuChamp stdGaussianPotential1D id id y
        ∂(potentialMeasure stdGaussianPotential1D) := by
  simp_rw [potentialCarreDuChamp_stdGaussianPotential1D_id]
  rw [potentialMeasure_stdGaussianPotential1D, variance_id_gaussianReal, NNReal.coe_one,
    integral_const, probReal_univ, one_smul]

/-- `stdGaussianPotential1D` is $C^2$ on $\mathbb{R}$. -/
theorem contDiff_stdGaussianPotential1D : ContDiff ℝ 2 stdGaussianPotential1D := by
  unfold stdGaussianPotential1D; fun_prop

/-- The potential Hessian of `stdGaussianPotential1D` is strictly positive definite everywhere on
$\mathbb{R}$. -/
theorem inner_potentialHessian_stdGaussianPotential1D_pos (y : ℝ) {v : ℝ} (hv : v ≠ 0) :
    0 < ⟪potentialHessian stdGaussianPotential1D y v, v⟫ := by
  rw [potentialHessian_stdGaussianPotential1D, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr hv) 2

/-- The potential Hessian of a constant function vanishes everywhere. -/
theorem potentialHessian_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (c : ℝ) (y : E) :
    potentialHessian (fun _ : E ↦ c) y = 0 :=
  LinearMap.ext fun v ↦ by simp [potentialHessian_apply]

/-- Sharpness of the positive-definiteness hypothesis: on any nontrivial inner product space, a
constant potential has non-injective Hessian (and therefore fails strict positive definiteness). -/
theorem not_injective_potentialHessian_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (c : ℝ) (y : E) :
    ¬ Function.Injective (potentialHessian (fun _ : E ↦ c) y) := by
  rw [potentialHessian_const]
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact fun hinj ↦ hv (hinj (by simp))

end Witnesses

end MeasureTheory
