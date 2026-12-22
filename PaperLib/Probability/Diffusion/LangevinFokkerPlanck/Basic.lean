module

public import PaperLib.Probability.ReversibleDiffusion.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Overdamped Langevin Fokker–Planck Operators, Elliptic Uniqueness, and Parabolic Positivity

Foundational calculus, distributional duality, weighted elliptic gradient uniqueness, and global
parabolic strict positivity for the overdamped Langevin Fokker–Planck operator
$$\mathcal{L}_{-\nabla\Psi, v}(p)(x) = \nabla \cdot \bigl(p(x)\,\nabla\Psi(x)\bigr)
  + \frac{v}{2}\,\Delta p(x)$$
and its formal $L^2(\mathbb{R}^d)$ adjoint backward generator
$$\mathcal{L}^*_{-\nabla\Psi, v}(f)(x) = -\bigl\langle \nabla\Psi(x), \nabla f(x) \bigr\rangle
  + \frac{v}{2}\,\Delta f(x)$$
on `EuclideanSpace ℝ (Fin d)`:

1. **Operator calculus, `∇`/`Δ` bridges, linearity, and harmonic-potential benchmarks**:
   `langevinFokkerPlanck`, `langevinGenerator`, bridges `eucGrad_eq_gradient` and
   `eucLaplacian_eq_laplacian`, Leibniz product expansion `langevinFokkerPlanck_eq_inner_add`,
   parameter linearity (`langevinFokkerPlanck_add_param`, `langevinFokkerPlanck_sub_param`,
   `langevinFokkerPlanck_smul_param`, `langevinFokkerPlanck_add_smul_param`), density linearity
   (`langevinFokkerPlanck_add`, `langevinFokkerPlanck_sub`, `langevinFokkerPlanck_const_mul`), and
   positive/negative Gaussian and uniform-density benchmarks on the harmonic potential.
2. **Gibbs equilibrium and self-adjoint weighted-divergence factorization**:
   `langevinFokkerPlanck_gibbs_eq_zero`, `langevinFokkerPlanck_exp_mul_eq_eucDiv`,
   `eucDiv_exp_smul_eucGrad_eq_langevinGenerator`, and
   `langevinFokkerPlanck_exp_mul_eq_exp_mul_langevinGenerator`.
3. **Formal $L^2(\mathrm{volume})$ adjoint duality and weak–classical stationarity equivalence**:
   `integral_langevinGenerator_mul_eq_integral_mul_langevinFokkerPlanck` (requiring no decay of
   $\Psi$ or $p$ at infinity) and
   `forall_langevinFokkerPlanck_eq_zero_iff_forall_integral_langevinGenerator_eq_zero`.
4. **Weighted elliptic gradient uniqueness and drift identification under linear growth**:
   `smul_eucGrad_eq_zero_of_eucDiv_eq_zero` (proved by bounded arctangent cutoff testing and
   dominated convergence), `eucGrad_eq_zero_of_eucDiv_eq_zero_of_dense`,
   `eucGrad_eq_zero_of_eucDiv_eq_zero_of_pos`, and `eucGrad_eq_eucGrad_of_langevinFokkerPlanck_eq`.
5. **Global parabolic strict positivity**:
   `pos_of_langevinFokkerPlanck_evolution` and
   `pos_of_langevinFokkerPlanck_evolution_of_integral_eq_one` (proved via the Gibbs-tilted ratio
   $q(x, t) = e^{2\Psi(x)/v} p(x, t)$ and a moving-cylinder polynomial barrier).

## Main declarations

* `ProbabilityTheory.eucGrad_eq_gradient`, `ProbabilityTheory.eucLaplacian_eq_laplacian`:
  identifications of `eucGrad` and `eucLaplacian` with `∇` and `Δ`.
* `ProbabilityTheory.langevinFokkerPlanck`, `ProbabilityTheory.langevinGenerator`,
  `ProbabilityTheory.langevinFokkerPlanck_eq_inner_add`,
  `ProbabilityTheory.langevinFokkerPlanck_add_param`,
  `ProbabilityTheory.langevinFokkerPlanck_sub_param`,
  `ProbabilityTheory.langevinFokkerPlanck_smul_param`,
  `ProbabilityTheory.langevinFokkerPlanck_add_smul_param`,
  `ProbabilityTheory.langevinFokkerPlanck_add`,
  `ProbabilityTheory.langevinFokkerPlanck_sub`,
  `ProbabilityTheory.langevinFokkerPlanck_const_mul`:
  overdamped Langevin Fokker–Planck and backward generator operators and their linearity laws.
* `ProbabilityTheory.langevinFokkerPlanck_gibbs_eq_zero`,
  `ProbabilityTheory.langevinFokkerPlanck_exp_mul_eq_eucDiv`,
  `ProbabilityTheory.eucDiv_exp_smul_eucGrad_eq_langevinGenerator`,
  `ProbabilityTheory.langevinFokkerPlanck_exp_mul_eq_exp_mul_langevinGenerator`:
  Gibbs stationarity and symmetric weighted-divergence factorizations.
* `ProbabilityTheory.integral_langevinGenerator_mul_eq_integral_mul_langevinFokkerPlanck`,
  `forall_langevinFokkerPlanck_eq_zero_iff_forall_integral_langevinGenerator_eq_zero`:
  formal $L^2$ adjoint duality and equivalence of classical and distributional stationarity.
* `ProbabilityTheory.smul_eucGrad_eq_zero_of_eucDiv_eq_zero`,
  `ProbabilityTheory.eucGrad_eq_zero_of_eucDiv_eq_zero_of_dense`,
  `ProbabilityTheory.eucGrad_eq_zero_of_eucDiv_eq_zero_of_pos`,
  `ProbabilityTheory.eucGrad_eq_eucGrad_of_langevinFokkerPlanck_eq`:
  weighted elliptic gradient uniqueness and Fokker–Planck drift recovery under linear growth.
* `ProbabilityTheory.pos_of_langevinFokkerPlanck_evolution`,
  `ProbabilityTheory.pos_of_langevinFokkerPlanck_evolution_of_integral_eq_one`:
  global strict positivity of classical Langevin Fokker–Planck evolutions on $(0, T]$.

## References

* Vincent Guan, Joseph Janssen, Nicolas Lanzetti, Antonio Terpin, Geoffrey Schiebinger, et al.,
  *Gradient-flow SDEs have unique transient population dynamics*, arXiv:2505.21770 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Gradient NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Bridges to `∇`/`Δ`, Fokker–Planck & Generator Calculus, Linearity, and Benchmarks -/

section OperatorCalculus

variable {d : ℕ}

/-- `ProbabilityTheory.eucGrad` agrees identically with the Riesz gradient `∇` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem eucGrad_eq_gradient (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad f x = ∇ f x := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_eucGrad, inner_gradient_left]

/-- `ProbabilityTheory.eucLaplacian` agrees with `Δ` at any point where `fderiv ℝ f` is
differentiable. -/
theorem eucLaplacian_eq_laplacian_of_differentiableAt_fderiv
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    eucLaplacian f x = Δ f x := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hf,
    eucLaplacian_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [eucHessian_apply, eucPartial_def, eucPartial_apply, EuclideanSpace.basisFun_apply]

/-- `ProbabilityTheory.eucLaplacian` agrees identically with `Δ` for every $C^2$ scalar function on
`EuclideanSpace ℝ (Fin d)`. -/
theorem eucLaplacian_eq_laplacian {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian f x = Δ f x :=
  eucLaplacian_eq_laplacian_of_differentiableAt_fderiv
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)

private lemma differentiableAt_eucGrad_coord {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ eucGrad g y i) x := by
  have heq : (fun y ↦ eucGrad g y i) = eucPartial i g := funext fun y ↦ eucGrad_coord g y i
  rw [heq]
  exact ((contDiff_one_eucPartial hg i).contDiffAt (x := x)).differentiableAt one_ne_zero

private lemma eucPartial_const_mul (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    eucPartial i (fun y ↦ c * g y) x = c * eucPartial i g x := by
  rw [eucPartial_apply, eucPartial_apply]
  change fderiv ℝ (c • g) x (EuclideanSpace.single i 1) = _
  rw [fderiv_const_smul_field]
  simp

private lemma eucGrad_const_mul (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun y ↦ c * g y) x = c • eucGrad g x := by
  ext i
  rw [eucGrad_coord, PiLp.smul_apply, smul_eq_mul, eucGrad_coord, eucPartial_const_mul]

private lemma eucLaplacian_const_mul (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ c * g y) x = c * eucLaplacian g x := by
  rw [eucLaplacian_apply, eucLaplacian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : eucPartial i (fun y ↦ c * g y) = fun y ↦ c * eucPartial i g y :=
    funext fun y ↦ eucPartial_const_mul c g i y
  rw [eucHessian_apply, h1, eucPartial_const_mul, eucHessian_apply]

private lemma eucGrad_add {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg₁ : DifferentiableAt ℝ g₁ x)
    (hg₂ : DifferentiableAt ℝ g₂ x) :
    eucGrad (fun y ↦ g₁ y + g₂ y) x = eucGrad g₁ x + eucGrad g₂ x := by
  ext i
  rw [eucGrad_coord, PiLp.add_apply, eucGrad_coord, eucGrad_coord, eucPartial_add i hg₁ hg₂]

private lemma eucGrad_mul {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    eucGrad (fun y ↦ u y * v y) x = v x • eucGrad u x + u x • eucGrad v x := by
  ext i
  rw [eucGrad_coord, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    eucGrad_coord, eucGrad_coord, eucPartial_mul i hu hv]
  ring

private lemma eucDiv_add {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ F y i) x)
    (hG : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ G y i) x) :
    eucDiv (fun y ↦ F y + G y) x = eucDiv F x + eucDiv G x := by
  rw [eucDiv_apply, eucDiv_apply, eucDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change eucPartial i (fun y ↦ F y i + G y i) x = _
  exact eucPartial_add i (hF i) (hG i)

private lemma eucDiv_const_smul (c : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv (fun y ↦ c • F y) x = c * eucDiv F x := by
  rw [eucDiv_apply, eucDiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change eucPartial i (fun y ↦ c * F y i) x = _
  exact eucPartial_const_mul c (fun y ↦ F y i) i x

private lemma eucLaplacian_add {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ g₁ y + g₂ y) x = eucLaplacian g₁ x + eucLaplacian g₂ x := by
  have hgrad : eucGrad (fun y ↦ g₁ y + g₂ y) = fun y ↦ eucGrad g₁ y + eucGrad g₂ y :=
    funext fun y ↦ eucGrad_add ((hg₁.contDiffAt (x := y)).differentiableAt (by norm_num))
      ((hg₂.contDiffAt (x := y)).differentiableAt (by norm_num))
  rw [eucLaplacian_eq_eucDiv_eucGrad, hgrad,
    eucDiv_add (differentiableAt_eucGrad_coord hg₁ x) (differentiableAt_eucGrad_coord hg₂ x),
    ← eucLaplacian_eq_eucDiv_eucGrad, ← eucLaplacian_eq_eucDiv_eucGrad]

private lemma eucLaplacian_sub {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun y ↦ g₁ y - g₂ y) x = eucLaplacian g₁ x - eucLaplacian g₂ x := by
  have hsub : (fun y ↦ g₁ y - g₂ y) = fun y ↦ g₁ y + (-1 : ℝ) * g₂ y := by ext y; ring
  rw [hsub, eucLaplacian_add hg₁ (contDiff_const.mul hg₂), eucLaplacian_const_mul]
  ring

/-- Overdamped Langevin forward Fokker–Planck operator
$\mathcal{L}_{-\nabla\Psi, v}(p)(x) = \nabla \cdot (p\,\nabla\Psi)(x) + \frac{v}{2}\,\Delta p(x)$
on `EuclideanSpace ℝ (Fin d)`. -/
def langevinFokkerPlanck (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  eucDiv (fun y ↦ p y • eucGrad Ψ y) x + (v / 2) * eucLaplacian p x

/-- Definitional unfolding of `ProbabilityTheory.langevinFokkerPlanck`. -/
theorem langevinFokkerPlanck_def (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    langevinFokkerPlanck Ψ v p =
      fun x ↦ eucDiv (fun y ↦ p y • eucGrad Ψ y) x + (v / 2) * eucLaplacian p x := rfl

@[simp, grind =]
theorem langevinFokkerPlanck_apply (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck Ψ v p x =
      eucDiv (fun y ↦ p y • eucGrad Ψ y) x + (v / 2) * eucLaplacian p x := rfl

/-- Overdamped Langevin backward Kolmogorov generator
$\mathcal{L}^*_{-\nabla\Psi, v}(f)(x) = -\langle \nabla\Psi(x), \nabla f(x) \rangle
  + \frac{v}{2}\,\Delta f(x)$ on `EuclideanSpace ℝ (Fin d)`. -/
def langevinGenerator (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -⟪eucGrad Ψ x, eucGrad f x⟫_ℝ + (v / 2) * eucLaplacian f x

/-- Definitional unfolding of `ProbabilityTheory.langevinGenerator`. -/
theorem langevinGenerator_def (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    langevinGenerator Ψ v f =
      fun x ↦ -⟪eucGrad Ψ x, eucGrad f x⟫_ℝ + (v / 2) * eucLaplacian f x := rfl

@[simp, grind =]
theorem langevinGenerator_apply (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (v : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    langevinGenerator Ψ v f x =
      -⟪eucGrad Ψ x, eucGrad f x⟫_ℝ + (v / 2) * eucLaplacian f x := rfl

/-- `ProbabilityTheory.langevinGenerator` annihilates constant observables. -/
theorem langevinGenerator_const (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (v c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    langevinGenerator Ψ v (fun _ ↦ c) x = 0 := by
  simp

/-- Leibniz product-rule expansion of `ProbabilityTheory.langevinFokkerPlanck`:
$\mathcal{L}_{-\nabla\Psi, v}(p)(x) = \langle \nabla p(x), \nabla\Psi(x) \rangle
  + p(x)\,\Delta\Psi(x) + \frac{v}{2}\,\Delta p(x)$ for $\Psi \in C^2(\mathbb{R}^d)$ and $p$
differentiable at $x$. -/
theorem langevinFokkerPlanck_eq_inner_add {Ψ p : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hΨ : ContDiff ℝ 2 Ψ) (hp : DifferentiableAt ℝ p x) :
    langevinFokkerPlanck Ψ v p x =
      ⟪eucGrad p x, eucGrad Ψ x⟫_ℝ + p x * eucLaplacian Ψ x + (v / 2) * eucLaplacian p x := by
  rw [langevinFokkerPlanck_apply, eucDiv_smul hp (differentiableAt_eucGrad_coord hΨ x),
    ← eucLaplacian_eq_eucDiv_eucGrad]

/-- Continuity of `ProbabilityTheory.langevinFokkerPlanck` when $\Psi, p \in C^2(\mathbb{R}^d)$. -/
theorem continuous_langevinFokkerPlanck {Ψ p : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hp : ContDiff ℝ 2 p) :
    Continuous (langevinFokkerPlanck Ψ v p) := by
  have heq : langevinFokkerPlanck Ψ v p = fun x ↦
      ⟪eucGrad p x, eucGrad Ψ x⟫_ℝ + p x * eucLaplacian Ψ x + (v / 2) * eucLaplacian p x :=
    funext fun x ↦ langevinFokkerPlanck_eq_inner_add hΨ
      ((hp.contDiffAt (x := x)).differentiableAt (by norm_num))
  rw [heq]
  exact (((continuous_eucGrad (hp.of_le (by norm_num))).inner
      (continuous_eucGrad (hΨ.of_le (by norm_num)))).add
    (hp.continuous.mul (continuous_eucLaplacian hΨ))).add
    (continuous_const.mul (continuous_eucLaplacian hp))

/-- Continuity of `ProbabilityTheory.langevinGenerator` when $\Psi \in C^1(\mathbb{R}^d)$ and
$f \in C^2(\mathbb{R}^d)$. -/
theorem continuous_langevinGenerator {Ψ f : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hΨ : ContDiff ℝ 1 Ψ) (hf : ContDiff ℝ 2 f) :
    Continuous (langevinGenerator Ψ v f) := by
  rw [langevinGenerator_def]
  exact ((continuous_eucGrad hΨ).inner (continuous_eucGrad (hf.of_le (by norm_num)))).neg.add
    (continuous_const.mul (continuous_eucLaplacian hf))

/-- Scalar homogeneity of `ProbabilityTheory.langevinFokkerPlanck` in the potential-diffusivity
pair $(\Psi, v)$:
$\mathcal{L}_{-\nabla(\alpha\Psi), \alpha v}(p) = \alpha\,\mathcal{L}_{-\nabla\Psi, v}(p)$. -/
theorem langevinFokkerPlanck_smul_param (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (α v : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck (fun y ↦ α * Ψ y) (α * v) p x =
      α * langevinFokkerPlanck Ψ v p x := by
  have hvec : (fun y ↦ p y • eucGrad (fun z ↦ α * Ψ z) y) =
      fun y ↦ α • (p y • eucGrad Ψ y) := by
    ext y i
    rw [eucGrad_const_mul]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [langevinFokkerPlanck_apply, langevinFokkerPlanck_apply, hvec, eucDiv_const_smul]
  ring

/-- Additivity of `ProbabilityTheory.langevinFokkerPlanck` in the potential-diffusivity pair
$(\Psi, v)$ for $\Psi_1, \Psi_2 \in C^2(\mathbb{R}^d)$ and $p$ differentiable at $x$. -/
theorem langevinFokkerPlanck_add_param {Ψ₁ Ψ₂ p : EuclideanSpace ℝ (Fin d) → ℝ} {v₁ v₂ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hΨ₁ : ContDiff ℝ 2 Ψ₁) (hΨ₂ : ContDiff ℝ 2 Ψ₂)
    (hp : DifferentiableAt ℝ p x) :
    langevinFokkerPlanck (fun y ↦ Ψ₁ y + Ψ₂ y) (v₁ + v₂) p x =
      langevinFokkerPlanck Ψ₁ v₁ p x + langevinFokkerPlanck Ψ₂ v₂ p x := by
  have hvec : (fun y ↦ p y • eucGrad (fun z ↦ Ψ₁ z + Ψ₂ z) y) =
      fun y ↦ p y • eucGrad Ψ₁ y + p y • eucGrad Ψ₂ y := by
    ext y i
    have hd₁ : DifferentiableAt ℝ Ψ₁ y := (hΨ₁.contDiffAt (x := y)).differentiableAt (by norm_num)
    have hd₂ : DifferentiableAt ℝ Ψ₂ y := (hΨ₂.contDiffAt (x := y)).differentiableAt (by norm_num)
    rw [eucGrad_add hd₁ hd₂]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hF₁ : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (p y • eucGrad Ψ₁ y) i) x :=
    fun i ↦ hp.mul (differentiableAt_eucGrad_coord hΨ₁ x i)
  have hF₂ : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (p y • eucGrad Ψ₂ y) i) x :=
    fun i ↦ hp.mul (differentiableAt_eucGrad_coord hΨ₂ x i)
  rw [langevinFokkerPlanck_apply, hvec, eucDiv_add hF₁ hF₂, langevinFokkerPlanck_apply,
    langevinFokkerPlanck_apply]
  ring

/-- Subtractivity of `ProbabilityTheory.langevinFokkerPlanck` in the potential-diffusivity pair
$(\Psi, v)$ for $\Psi_1, \Psi_2 \in C^2(\mathbb{R}^d)$ and $p$ differentiable at $x$. -/
theorem langevinFokkerPlanck_sub_param {Ψ₁ Ψ₂ p : EuclideanSpace ℝ (Fin d) → ℝ} {v₁ v₂ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hΨ₁ : ContDiff ℝ 2 Ψ₁) (hΨ₂ : ContDiff ℝ 2 Ψ₂)
    (hp : DifferentiableAt ℝ p x) :
    langevinFokkerPlanck (fun y ↦ Ψ₁ y - Ψ₂ y) (v₁ - v₂) p x =
      langevinFokkerPlanck Ψ₁ v₁ p x - langevinFokkerPlanck Ψ₂ v₂ p x := by
  have hsub : (fun y ↦ Ψ₁ y - Ψ₂ y) = fun y ↦ Ψ₁ y + (-1 : ℝ) * Ψ₂ y := by ext y; ring
  have hv : v₁ - v₂ = v₁ + (-1 : ℝ) * v₂ := by ring
  rw [hsub, hv, langevinFokkerPlanck_add_param hΨ₁ (contDiff_const.mul hΨ₂) hp,
    langevinFokkerPlanck_smul_param]
  ring

/-- Combined parameter linearity
$\mathcal{L}_{-\nabla\Psi_1, v_1}(p) + \mathcal{L}_{-\nabla(\alpha\Psi_2), \beta v_2}(p)
  = \mathcal{L}_{-\nabla(\Psi_1 + \alpha\Psi_2), v_1 + \beta v_2}(p)$ for
$\Psi_1, \Psi_2 \in C^2(\mathbb{R}^d)$ and $p$ differentiable at $x$. -/
theorem langevinFokkerPlanck_add_smul_param {Ψ₁ Ψ₂ p : EuclideanSpace ℝ (Fin d) → ℝ}
    {v₁ v₂ α β : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hΨ₁ : ContDiff ℝ 2 Ψ₁) (hΨ₂ : ContDiff ℝ 2 Ψ₂) (hp : DifferentiableAt ℝ p x) :
    langevinFokkerPlanck Ψ₁ v₁ p x +
        langevinFokkerPlanck (fun y ↦ α * Ψ₂ y) (β * v₂) p x =
      langevinFokkerPlanck (fun y ↦ Ψ₁ y + α * Ψ₂ y) (v₁ + β * v₂) p x :=
  (langevinFokkerPlanck_add_param hΨ₁ (contDiff_const.mul hΨ₂) hp).symm

/-- Scalar homogeneity of `ProbabilityTheory.langevinFokkerPlanck` in the density argument $p$. -/
theorem langevinFokkerPlanck_const_mul (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (v c : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck Ψ v (fun y ↦ c * p y) x = c * langevinFokkerPlanck Ψ v p x := by
  have hvec : (fun y ↦ (c * p y) • eucGrad Ψ y) = fun y ↦ c • (p y • eucGrad Ψ y) := by
    ext y i
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [langevinFokkerPlanck_apply, langevinFokkerPlanck_apply, hvec, eucDiv_const_smul,
    eucLaplacian_const_mul]
  ring

/-- Additivity of `ProbabilityTheory.langevinFokkerPlanck` in the density argument for
$\Psi, p_1, p_2 \in C^2(\mathbb{R}^d)$. -/
theorem langevinFokkerPlanck_add {Ψ p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hp₁ : ContDiff ℝ 2 p₁) (hp₂ : ContDiff ℝ 2 p₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck Ψ v (fun y ↦ p₁ y + p₂ y) x =
      langevinFokkerPlanck Ψ v p₁ x + langevinFokkerPlanck Ψ v p₂ x := by
  have hd₁ : DifferentiableAt ℝ p₁ x := (hp₁.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ p₂ x := (hp₂.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hF₁ : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (p₁ y • eucGrad Ψ y) i) x :=
    fun i ↦ hd₁.mul (differentiableAt_eucGrad_coord hΨ x i)
  have hF₂ : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ (p₂ y • eucGrad Ψ y) i) x :=
    fun i ↦ hd₂.mul (differentiableAt_eucGrad_coord hΨ x i)
  have hvec : (fun y ↦ (p₁ y + p₂ y) • eucGrad Ψ y) =
      fun y ↦ p₁ y • eucGrad Ψ y + p₂ y • eucGrad Ψ y := by
    ext y i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  rw [langevinFokkerPlanck_apply, hvec, eucDiv_add hF₁ hF₂, eucLaplacian_add hp₁ hp₂ x,
    langevinFokkerPlanck_apply, langevinFokkerPlanck_apply]
  ring

/-- Subtractivity of `ProbabilityTheory.langevinFokkerPlanck` in the density argument for
$\Psi, p_1, p_2 \in C^2(\mathbb{R}^d)$. -/
theorem langevinFokkerPlanck_sub {Ψ p₁ p₂ : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hp₁ : ContDiff ℝ 2 p₁) (hp₂ : ContDiff ℝ 2 p₂)
    (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck Ψ v (fun y ↦ p₁ y - p₂ y) x =
      langevinFokkerPlanck Ψ v p₁ x - langevinFokkerPlanck Ψ v p₂ x := by
  have hsub : (fun y ↦ p₁ y - p₂ y) = fun y ↦ p₁ y + (-1 : ℝ) * p₂ y := by ext y; ring
  rw [hsub, langevinFokkerPlanck_add hΨ hp₁ (contDiff_const.mul hp₂),
    langevinFokkerPlanck_const_mul]
  ring

/-- Action of `ProbabilityTheory.langevinFokkerPlanck` with harmonic potential
$\Psi(y) = \frac{1}{2}\|y\|^2$ on a constant density $c$:
$\mathcal{L}_{-y, v}(c)(x) = c\,d$. -/
theorem langevinFokkerPlanck_harmonic_const (v c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) v
        (fun _ ↦ c) x =
      c * (d : ℝ) := by
  have hΨ : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  rw [langevinFokkerPlanck_eq_inner_add hΨ (differentiableAt_const c), eucGrad_const,
    inner_zero_left, eucLaplacian_const, eucLaplacian_const_mul,
    eucLaplacian_eq_laplacian (contDiff_norm_sq ℝ), TauCeti.laplacian_norm_sq,
    finrank_euclideanSpace_fin]
  ring

/-- Negative stationarity benchmark: for $d \ge 1$, the uniform density $p \equiv 1$ is not
stationary for the harmonic potential $\Psi(y) = \frac{1}{2}\|y\|^2$. -/
theorem langevinFokkerPlanck_harmonic_one_ne_zero (hd : 0 < d) (v : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) v
        (fun _ ↦ 1) x ≠ 0 := by
  rw [langevinFokkerPlanck_harmonic_const, one_mul]
  exact Nat.cast_ne_zero.mpr hd.ne'

end OperatorCalculus

/-! ### 2. Gibbs Equilibrium and Self-Adjoint Weighted-Divergence Factorization -/

section GibbsFactorization

variable {d : ℕ}

private lemma contDiff_two_gibbsWeight {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) :
    ContDiff ℝ 2 (fun y ↦ Real.exp (-2 * Ψ y / v)) :=
  Real.contDiff_exp.comp ((contDiff_const.mul hΨ).div_const v)

private lemma eucGrad_gibbsWeight {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hv : v ≠ 0) (hΨ : ContDiff ℝ 2 Ψ) (x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun y ↦ Real.exp (-2 * Ψ y / v)) x =
      (-(2 / v) * Real.exp (-2 * Ψ x / v)) • eucGrad Ψ x := by
  have hlin : (fun y ↦ Real.exp (-2 * Ψ y / v)) =
      fun y ↦ Real.exp ((-2 / v) * Ψ y) := by
    ext y; congr 1; ring
  have hdΨ : DifferentiableAt ℝ Ψ x := (hΨ.contDiffAt (x := x)).differentiableAt (by norm_num)
  have hφ : HasDerivAt (fun s : ℝ ↦ Real.exp ((-2 / v) * s))
      ((-2 / v) * Real.exp ((-2 / v) * Ψ x)) (Ψ x) := by
    simpa [mul_comm] using ((hasDerivAt_id (Ψ x)).const_mul (-2 / v)).exp
  rw [hlin, eucGrad_comp_scalar hφ.differentiableAt hdΨ, hφ.deriv]
  congr 1
  field_simp [hv]

/-- Self-adjoint weighted-divergence representation of `ProbabilityTheory.langevinGenerator`:
$\nabla \cdot (e^{-2\Psi/v}\,\nabla\varphi)(x)
  = \frac{2}{v}\,e^{-2\Psi(x)/v}\,\mathcal{L}^*_{-\nabla\Psi, v}(\varphi)(x)$ for $v \ne 0$ and
$\Psi, \varphi \in C^2(\mathbb{R}^d)$. -/
theorem eucDiv_exp_smul_eucGrad_eq_langevinGenerator
    {Ψ φ : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hv : v ≠ 0) (hΨ : ContDiff ℝ 2 Ψ) (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eucDiv (fun y ↦ Real.exp (-2 * Ψ y / v) • eucGrad φ y) x =
      (2 / v) * Real.exp (-2 * Ψ x / v) * langevinGenerator Ψ v φ x := by
  have hw_diff : DifferentiableAt ℝ (fun y ↦ Real.exp (-2 * Ψ y / v)) x :=
    ((contDiff_two_gibbsWeight hΨ).contDiffAt (x := x)).differentiableAt (by norm_num)
  rw [eucDiv_smul hw_diff (differentiableAt_eucGrad_coord hφ x), eucGrad_gibbsWeight hv hΨ x,
    ← eucLaplacian_eq_eucDiv_eucGrad, inner_smul_left, RCLike.conj_to_real,
    langevinGenerator_apply]
  field_simp [hv]

/-- Self-adjoint weighted-divergence factorization of `ProbabilityTheory.langevinFokkerPlanck`:
$\mathcal{L}_{-\nabla\Psi, v}(e^{-2\Psi/v}\,q)(x)
  = \frac{v}{2}\,\nabla \cdot (e^{-2\Psi/v}\,\nabla q)(x)$ for $v \ne 0$ and
$\Psi, q \in C^2(\mathbb{R}^d)$. -/
theorem langevinFokkerPlanck_exp_mul_eq_eucDiv
    {Ψ q : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hv : v ≠ 0) (hΨ : ContDiff ℝ 2 Ψ) (hq : ContDiff ℝ 2 q)
    (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck Ψ v (fun y ↦ Real.exp (-2 * Ψ y / v) * q y) x =
      (v / 2) * eucDiv (fun y ↦ Real.exp (-2 * Ψ y / v) • eucGrad q y) x := by
  set w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-2 * Ψ y / v)
  have hw2 : ContDiff ℝ 2 w := contDiff_two_gibbsWeight hΨ
  have hwq2 : ContDiff ℝ 2 (fun y ↦ w y * q y) := hw2.mul hq
  have hflux : (fun y ↦ (w y * q y) • eucGrad Ψ y + (v / 2) • eucGrad (fun z ↦ w z * q z) y) =
      fun y ↦ (v / 2) • (w y • eucGrad q y) := by
    ext y i
    have hwy : DifferentiableAt ℝ w y := (hw2.contDiffAt (x := y)).differentiableAt (by norm_num)
    have hqy : DifferentiableAt ℝ q y := (hq.contDiffAt (x := y)).differentiableAt (by norm_num)
    rw [eucGrad_mul hwy hqy, eucGrad_gibbsWeight hv hΨ y]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w]
    field_simp [hv]
    ring
  have hF₁ : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ ((w y * q y) • eucGrad Ψ y) i) x :=
    fun i ↦ (((hwq2.contDiffAt (x := x)).differentiableAt (by norm_num))).mul
      (differentiableAt_eucGrad_coord hΨ x i)
  have hF₂ : ∀ i : Fin d,
      DifferentiableAt ℝ (fun y ↦ ((v / 2) • eucGrad (fun z ↦ w z * q z) y) i) x :=
    fun i ↦ (differentiableAt_const (v / 2)).mul (differentiableAt_eucGrad_coord hwq2 x i)
  have hsum := eucDiv_add hF₁ hF₂
  rw [hflux, eucDiv_const_smul, eucDiv_const_smul,
    ← eucLaplacian_eq_eucDiv_eucGrad (fun z ↦ w z * q z) x] at hsum
  rw [langevinFokkerPlanck_apply]
  exact hsum.symm

/-- Conjugation identity relating `ProbabilityTheory.langevinFokkerPlanck` and
`ProbabilityTheory.langevinGenerator`:
$\mathcal{L}_{-\nabla\Psi, v}(e^{-2\Psi/v}\,q)(x)
  = e^{-2\Psi(x)/v}\,\mathcal{L}^*_{-\nabla\Psi, v}(q)(x)$ for $v \ne 0$ and
$\Psi, q \in C^2(\mathbb{R}^d)$. -/
theorem langevinFokkerPlanck_exp_mul_eq_exp_mul_langevinGenerator
    {Ψ q : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hv : v ≠ 0) (hΨ : ContDiff ℝ 2 Ψ) (hq : ContDiff ℝ 2 q)
    (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck Ψ v (fun y ↦ Real.exp (-2 * Ψ y / v) * q y) x =
      Real.exp (-2 * Ψ x / v) * langevinGenerator Ψ v q x := by
  rw [langevinFokkerPlanck_exp_mul_eq_eucDiv hv hΨ hq,
    eucDiv_exp_smul_eucGrad_eq_langevinGenerator hv hΨ hq]
  field_simp [hv]

/-- Unnormalized Gibbs densities $x \mapsto c\,e^{-2\Psi(x)/v}$ ($v \ne 0$,
$\Psi \in C^2(\mathbb{R}^d)$) belong to the kernel of `ProbabilityTheory.langevinFokkerPlanck`. -/
theorem langevinFokkerPlanck_gibbs_eq_zero {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hv : v ≠ 0) (hΨ : ContDiff ℝ 2 Ψ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck Ψ v (fun y ↦ c * Real.exp (-2 * Ψ y / v)) x = 0 := by
  have heq : (fun y ↦ c * Real.exp (-2 * Ψ y / v)) =
      fun y ↦ Real.exp (-2 * Ψ y / v) * c := funext fun y ↦ mul_comm _ _
  rw [heq, langevinFokkerPlanck_exp_mul_eq_exp_mul_langevinGenerator hv hΨ contDiff_const,
    langevinGenerator_const, mul_zero]

/-- Positive stationarity benchmark: for the harmonic potential $\Psi(y) = \frac{1}{2}\|y\|^2$ and
$v \ne 0$, the Gaussian density $y \mapsto c\,e^{-\|y\|^2 / v}$ satisfies
$\mathcal{L}_{-y, v}(c\,e^{-\|\cdot\|^2 / v}) \equiv 0$. -/
theorem langevinFokkerPlanck_harmonic_gaussian_eq_zero {v : ℝ} (hv : v ≠ 0) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    langevinFokkerPlanck (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) v
        (fun y ↦ c * Real.exp (-‖y‖ ^ 2 / v)) x = 0 := by
  have hΨ : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hdens : (fun y : EuclideanSpace ℝ (Fin d) ↦ c * Real.exp (-‖y‖ ^ 2 / v)) =
      fun y ↦ c * Real.exp (-2 * ((1 / 2 : ℝ) * ‖y‖ ^ 2) / v) := by
    ext y; congr 2; ring
  rw [hdens]
  exact langevinFokkerPlanck_gibbs_eq_zero hv hΨ c x

end GibbsFactorization

/-! ### 3. Formal $L^2(\mathrm{volume})$ Adjoint Duality & Weak–Classical Stationarity -/

section AdjointDuality

variable {d : ℕ}

private lemma integral_eucDiv_eq_zero_of_hasCompactSupport
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin d, ContDiff ℝ 1 (fun x ↦ F x i))
    (hFc : ∀ i : Fin d, HasCompactSupport (fun x ↦ F x i)) :
    ∫ x, eucDiv F x = 0 := by
  simp_rw [eucDiv_apply]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [eucPartial_apply]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hF i) (hFc i)
      (EuclideanSpace.single i 1)
  · rw [eucPartial_def]
    exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hF i) (hFc i)
      (EuclideanSpace.single i 1)

private lemma hasCompactSupport_eucGrad {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφc : HasCompactSupport φ) :
    HasCompactSupport (eucGrad φ) := by
  rw [eucGrad_def]
  exact (hφc.fderiv ℝ).comp_left
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.map_zero

/-- Formal $L^2(\mathrm{volume})$ adjoint duality between `ProbabilityTheory.langevinGenerator` and
`ProbabilityTheory.langevinFokkerPlanck`: for all $\Psi, p \in C^2(\mathbb{R}^d)$ and every
compactly supported $C^2$ test function $\varphi$ (with no decay hypothesis on $\Psi$ or $p$),
$$\int_{\mathbb{R}^d} (\mathcal{L}^*_{-\nabla\Psi, v}\varphi)(x)\,p(x)\,\mathrm{d}x
  = \int_{\mathbb{R}^d} \varphi(x)\,(\mathcal{L}_{-\nabla\Psi, v} p)(x)\,\mathrm{d}x.$$ -/
theorem integral_langevinGenerator_mul_eq_integral_mul_langevinFokkerPlanck
    {Ψ p φ : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hp : ContDiff ℝ 2 p) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, langevinGenerator Ψ v φ x * p x =
      ∫ x, φ x * langevinFokkerPlanck Ψ v p x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hp1 : ContDiff ℝ 1 p := hp.of_le (by norm_num)
  -- First-order transport duality via the compactly supported C¹ vector field `(φ * p) • ∇Ψ`.
  have hdrift_div : ∫ x, eucDiv (fun y ↦ (φ y * p y) • eucGrad Ψ y) x = 0 := by
    refine integral_eucDiv_eq_zero_of_hasCompactSupport (fun i ↦ ?_) (fun i ↦ ?_)
    · have hcoord : (fun x ↦ ((φ x * p x) • eucGrad Ψ x) i) =
          fun x ↦ (φ x * p x) * eucPartial i Ψ x := by
        ext x; simp only [PiLp.smul_apply, smul_eq_mul, eucGrad_coord]
      rw [hcoord]
      exact (hφ1.mul hp1).mul (contDiff_one_eucPartial hΨ i)
    · have hcoord : (fun x ↦ ((φ x * p x) • eucGrad Ψ x) i) =
          fun x ↦ φ x * (p x * eucGrad Ψ x i) := by
        ext x; simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]
      rw [hcoord]
      exact hφc.mul_right
  have hdrift_pt : ∀ x, eucDiv (fun y ↦ (φ y * p y) • eucGrad Ψ y) x =
      ⟪eucGrad Ψ x, eucGrad φ x⟫_ℝ * p x + φ x * eucDiv (fun y ↦ p y • eucGrad Ψ y) x := by
    intro x
    have hφx : DifferentiableAt ℝ φ x := (hφ1.contDiffAt (x := x)).differentiableAt one_ne_zero
    have hpx : DifferentiableAt ℝ p x := (hp1.contDiffAt (x := x)).differentiableAt one_ne_zero
    have heq : (fun y ↦ (φ y * p y) • eucGrad Ψ y) =
        fun y ↦ φ y • (p y • eucGrad Ψ y) := by
      ext y i; simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc]
    rw [heq, eucDiv_smul hφx fun i ↦ hpx.mul (differentiableAt_eucGrad_coord hΨ x i),
      inner_smul_right, real_inner_comm]
    ring
  have hint_d1 : Integrable (fun x ↦ ⟪eucGrad Ψ x, eucGrad φ x⟫_ℝ * p x) volume := by
    have hcs : HasCompactSupport (fun x ↦ ⟪eucGrad Ψ x, eucGrad φ x⟫_ℝ * p x) :=
      ((hasCompactSupport_eucGrad hφc).mono fun x hx h0 ↦
        hx (by rw [h0, inner_zero_right])).mul_right
    exact (((continuous_eucGrad (hΨ.of_le (by norm_num))).inner
      (continuous_eucGrad hφ1)).mul hp.continuous).integrable_of_hasCompactSupport hcs
  have hint_d2 : Integrable (fun x ↦ φ x * eucDiv (fun y ↦ p y • eucGrad Ψ y) x) volume := by
    have hcont_div : Continuous (fun x ↦ eucDiv (fun y ↦ p y • eucGrad Ψ y) x) := by
      have heq : (fun x ↦ eucDiv (fun y ↦ p y • eucGrad Ψ y) x) =
          fun x ↦ ⟪eucGrad p x, eucGrad Ψ x⟫_ℝ + p x * eucLaplacian Ψ x := by
        ext x
        rw [eucDiv_smul ((hp1.contDiffAt (x := x)).differentiableAt one_ne_zero)
          (differentiableAt_eucGrad_coord hΨ x), ← eucLaplacian_eq_eucDiv_eucGrad]
      rw [heq]
      exact ((continuous_eucGrad hp1).inner
        (continuous_eucGrad (hΨ.of_le (by norm_num)))).add
        (hp.continuous.mul (continuous_eucLaplacian hΨ))
    exact (hφ.continuous.mul hcont_div).integrable_of_hasCompactSupport hφc.mul_right
  have hdrift : ∫ x, -⟪eucGrad Ψ x, eucGrad φ x⟫_ℝ * p x =
      ∫ x, φ x * eucDiv (fun y ↦ p y • eucGrad Ψ y) x := by
    simp_rw [hdrift_pt] at hdrift_div
    rw [integral_add hint_d1 hint_d2] at hdrift_div
    simp_rw [neg_mul]
    rw [integral_neg]
    linarith
  -- Second-order Laplacian duality via Green's first identity in both directions.
  have hgreen_p : ∫ x, ⟪∇ p x, ∇ φ x⟫_ℝ = -∫ x, φ x * Δ p x :=
    TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
      (fun _ _ ↦ hp.contDiffAt) hφ1 hφc
  have hlap_φ_div : ∫ x, eucDiv (fun y ↦ p y • eucGrad φ y) x = 0 := by
    refine integral_eucDiv_eq_zero_of_hasCompactSupport (fun i ↦ ?_) (fun i ↦ ?_)
    · have hcoord : (fun x ↦ (p x • eucGrad φ x) i) = fun x ↦ p x * eucPartial i φ x := by
        ext x; simp only [PiLp.smul_apply, smul_eq_mul, eucGrad_coord]
      rw [hcoord]
      exact hp1.mul (contDiff_one_eucPartial hφ i)
    · have hcoord : (fun x ↦ (p x • eucGrad φ x) i) =
          fun x ↦ p x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
        ext x; simp only [PiLp.smul_apply, smul_eq_mul, eucGrad_coord, eucPartial_apply]
      rw [hcoord]
      exact (hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).mul_left
  have hint_g1 : Integrable (fun x ↦ ⟪∇ p x, ∇ φ x⟫_ℝ) volume := by
    have hgrad_cs : HasCompactSupport (∇ φ) := by
      have heq : ∇ φ = eucGrad φ := funext fun x ↦ (eucGrad_eq_gradient φ x).symm
      rw [heq]; exact hasCompactSupport_eucGrad hφc
    have hcs : HasCompactSupport (fun x ↦ ⟪∇ p x, ∇ φ x⟫_ℝ) :=
      hgrad_cs.mono fun x hx h0 ↦ hx (by dsimp only; rw [h0, inner_zero_right])
    have hcont : Continuous (fun x ↦ ⟪∇ p x, ∇ φ x⟫_ℝ) := by
      simp_rw [← eucGrad_eq_gradient]
      exact (continuous_eucGrad hp1).inner (continuous_eucGrad hφ1)
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint_g2 : Integrable (fun x ↦ eucLaplacian φ x * p x) volume := by
    have hlap_cs : HasCompactSupport (eucLaplacian φ) := by
      have heq : eucLaplacian φ = Δ φ := funext (eucLaplacian_eq_laplacian hφ)
      rw [heq]; exact hφc.laplacian
    exact ((continuous_eucLaplacian hφ).mul hp.continuous).integrable_of_hasCompactSupport
      hlap_cs.mul_right
  have hlap_duality : ∫ x, eucLaplacian φ x * p x = ∫ x, φ x * eucLaplacian p x := by
    have hpt : ∀ x, eucDiv (fun y ↦ p y • eucGrad φ y) x =
        ⟪∇ p x, ∇ φ x⟫_ℝ + eucLaplacian φ x * p x := by
      intro x
      have hpx : DifferentiableAt ℝ p x := (hp1.contDiffAt (x := x)).differentiableAt one_ne_zero
      rw [eucDiv_smul hpx (differentiableAt_eucGrad_coord hφ x),
        ← eucLaplacian_eq_eucDiv_eucGrad, eucGrad_eq_gradient, eucGrad_eq_gradient]
      ring
    simp_rw [hpt] at hlap_φ_div
    rw [integral_add hint_g1 hint_g2] at hlap_φ_div
    simp_rw [← eucLaplacian_eq_laplacian hp] at hgreen_p
    linarith
  -- Combine drift and diffusion terms.
  have hint_l1 : Integrable (fun x ↦ -⟪eucGrad Ψ x, eucGrad φ x⟫_ℝ * p x) volume := by
    simp_rw [neg_mul]; exact hint_d1.fun_neg
  have hint_l2 : Integrable (fun x ↦ (v / 2) * eucLaplacian φ x * p x) volume := by
    simpa only [mul_assoc] using hint_g2.const_mul (v / 2)
  have hint_r2 : Integrable (fun x ↦ φ x * ((v / 2) * eucLaplacian p x)) volume :=
    (hφ.continuous.mul (continuous_const.mul
      (continuous_eucLaplacian hp))).integrable_of_hasCompactSupport hφc.mul_right
  have hlhs : (fun x ↦ langevinGenerator Ψ v φ x * p x) =
      fun x ↦ -⟪eucGrad Ψ x, eucGrad φ x⟫_ℝ * p x + (v / 2) * eucLaplacian φ x * p x := by
    ext x; rw [langevinGenerator_apply]; ring
  have hrhs : (fun x ↦ φ x * langevinFokkerPlanck Ψ v p x) =
      fun x ↦ φ x * eucDiv (fun y ↦ p y • eucGrad Ψ y) x +
        φ x * ((v / 2) * eucLaplacian p x) := by
    ext x; rw [langevinFokkerPlanck_apply]; ring
  have hlap_scaled : ∫ x, (v / 2) * eucLaplacian φ x * p x =
      ∫ x, φ x * ((v / 2) * eucLaplacian p x) := by
    calc ∫ x, (v / 2) * eucLaplacian φ x * p x
        = (v / 2) * ∫ x, eucLaplacian φ x * p x := by
            simp_rw [mul_assoc]; exact integral_const_mul (v / 2) _
      _ = (v / 2) * ∫ x, φ x * eucLaplacian p x := by rw [hlap_duality]
      _ = ∫ x, φ x * ((v / 2) * eucLaplacian p x) := by
            rw [← integral_const_mul]; congr 1; ext x; ring
  rw [hlhs, hrhs, integral_add hint_l1 hint_l2, integral_add hint_d2 hint_r2, hdrift, hlap_scaled]

/-- Equivalence of classical pointwise stationarity $\mathcal{L}_{-\nabla\Psi, v}(p) \equiv 0$ and
distributional stationarity against smooth compactly supported test functions
$\varphi \in C^\infty_c(\mathbb{R}^d)$ for $\Psi, p \in C^2(\mathbb{R}^d)$. -/
theorem forall_langevinFokkerPlanck_eq_zero_iff_forall_integral_langevinGenerator_eq_zero
    {Ψ p : EuclideanSpace ℝ (Fin d) → ℝ} {v : ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hp : ContDiff ℝ 2 p) :
    (∀ x, langevinFokkerPlanck Ψ v p x = 0) ↔
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, langevinGenerator Ψ v φ x * p x = 0 := by
  constructor
  · intro h0 φ hφ hφc
    rw [integral_langevinGenerator_mul_eq_integral_mul_langevinFokkerPlanck hΨ hp
      (hφ.of_le (by simp)) hφc]
    simp_rw [h0, mul_zero, integral_zero]
  · intro hweak
    have hcont : Continuous (langevinFokkerPlanck Ψ v p) :=
      continuous_langevinFokkerPlanck hΨ hp
    have hae : langevinFokkerPlanck Ψ v p =ᵐ[volume.restrict Set.univ] 0 := by
      rw [Measure.restrict_univ]
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable
        fun φ hφ hφc ↦ ?_
      simp_rw [smul_eq_mul, ← integral_langevinGenerator_mul_eq_integral_mul_langevinFokkerPlanck
        hΨ hp (hφ.of_le (by simp)) hφc]
      exact hweak φ hφ hφc
    have heq_on :=
      Measure.eqOn_open_of_ae_eq hae isOpen_univ hcont.continuousOn continuousOn_const
    exact fun x ↦ heq_on (Set.mem_univ x)

end AdjointDuality

/-! ### 4. Weighted Elliptic Gradient Uniqueness Under Linear Growth -/

section WeightedEllipticUniqueness

variable {d : ℕ}

/-- Integration by parts of $\nabla \cdot (p\,\nabla u) = 0$ against the bounded cutoff test
function $\chi(x)\,\arctan(u(x))$. -/
private lemma integral_cutoff_arctan_grad_sq_eq
    {u p χ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p)
    (hdiv : ∀ x, eucDiv (fun y ↦ p y • eucGrad u y) x = 0)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ x, χ x * (p x * ‖eucGrad u x‖ ^ 2 / (1 + u x ^ 2)) =
      ∫ x, -(Real.arctan (u x) * p x * ⟪eucGrad χ x, eucGrad u x⟫_ℝ) := by
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ p x * ‖eucGrad u x‖ ^ 2 / (1 + u x ^ 2)
  set rhs : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ -(Real.arctan (u x) * p x * ⟪eucGrad χ x, eucGrad u x⟫_ℝ)
  set ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ χ x * Real.arctan (u x)
  have hψ1 : ContDiff ℝ 1 ψ :=
    (hχ.of_le (by simp)).mul (Real.contDiff_arctan.comp (hu.of_le (by norm_num)))
  have hψc : HasCompactSupport ψ := hχc.mul_right
  have hdiv_zero : ∫ x, eucDiv (fun y ↦ ψ y • (p y • eucGrad u y)) x = 0 := by
    refine integral_eucDiv_eq_zero_of_hasCompactSupport (fun i ↦ ?_) (fun i ↦ ?_)
    · have hcoord : (fun x ↦ (ψ x • (p x • eucGrad u x)) i) =
          fun x ↦ ψ x * (p x * eucPartial i u x) := by
        ext x; simp only [PiLp.smul_apply, smul_eq_mul, eucGrad_coord]
      rw [hcoord]
      exact hψ1.mul (hp.mul (contDiff_one_eucPartial hu i))
    · have hcoord : (fun x ↦ (ψ x • (p x • eucGrad u x)) i) =
          fun x ↦ ψ x * (p x * eucGrad u x i) := by
        ext x; simp only [PiLp.smul_apply, smul_eq_mul]
      rw [hcoord]
      exact hψc.mul_right
  have hgrad_ψ : ∀ x, eucGrad ψ x =
      Real.arctan (u x) • eucGrad χ x + (χ x / (1 + u x ^ 2)) • eucGrad u x := by
    intro x
    have hχx : DifferentiableAt ℝ χ x :=
      ((hχ.of_le (m := 1) (by simp)).contDiffAt (x := x)).differentiableAt one_ne_zero
    have hux : DifferentiableAt ℝ u x := (hu.contDiffAt (x := x)).differentiableAt (by norm_num)
    rw [eucGrad_mul hχx hux.arctan,
      eucGrad_comp_scalar (Real.differentiableAt_arctan (u x)) hux, Real.deriv_arctan, smul_smul]
    congr 2; ring
  have hpt : ∀ x, eucDiv (fun y ↦ ψ y • (p y • eucGrad u y)) x = χ x * g x - rhs x := by
    intro x
    have hψx : DifferentiableAt ℝ ψ x := (hψ1.contDiffAt (x := x)).differentiableAt one_ne_zero
    have hpx : DifferentiableAt ℝ p x := (hp.contDiffAt (x := x)).differentiableAt one_ne_zero
    rw [eucDiv_smul hψx fun i ↦ hpx.mul (differentiableAt_eucGrad_coord hu x i), hdiv x,
      mul_zero, add_zero, hgrad_ψ x, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real,
      RCLike.conj_to_real]
    dsimp [g, rhs]
    ring
  have hg_cont : Continuous g :=
    ((hp.continuous.mul ((continuous_eucGrad (hu.of_le (by norm_num))).norm.pow 2)).div
      (continuous_const.add (hu.continuous.pow 2)) fun x ↦ by positivity)
  have hint_lhs : Integrable (fun x ↦ χ x * g x) volume :=
    (hχ.continuous.mul hg_cont).integrable_of_hasCompactSupport hχc.mul_right
  have hint_rhs : Integrable rhs volume := by
    have hcs : HasCompactSupport rhs :=
      (hasCompactSupport_eucGrad hχc).mono fun x hx h0 ↦ hx (by
        dsimp only [rhs]; rw [h0, inner_zero_left, mul_zero, neg_zero])
    have hcont : Continuous rhs :=
      (((Real.continuous_arctan.comp hu.continuous).mul hp.continuous).mul
        ((continuous_eucGrad (hχ.of_le (by simp))).inner
          (continuous_eucGrad (hu.of_le (by norm_num))))).neg
    exact hcont.integrable_of_hasCompactSupport hcs
  simp_rw [hpt] at hdiv_zero
  rw [integral_sub hint_lhs hint_rhs] at hdiv_zero
  linarith

/-- **Weighted elliptic gradient uniqueness under linear growth.** If $u \in C^2(\mathbb{R}^d)$
satisfies $\|\nabla u(x)\| \le K(1 + \|x\|)$ ($K \ge 0$) and
$p \in C^1(\mathbb{R}^d) \cap L^1(\mathbb{R}^d)$ satisfies $p \ge 0$ and
$\nabla \cdot (p\,\nabla u) \equiv 0$, then $p(x)\,\nabla u(x) = 0$ for all $x \in \mathbb{R}^d$. -/
theorem smul_eucGrad_eq_zero_of_eucDiv_eq_zero
    {u p : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hu : ContDiff ℝ 2 u) (hK : 0 ≤ K)
    (hgrowth : ∀ x, ‖eucGrad u x‖ ≤ K * (1 + ‖x‖))
    (hp : ContDiff ℝ 1 p) (hp_nn : ∀ x, 0 ≤ p x) (hp_int : Integrable p volume)
    (hdiv : ∀ x, eucDiv (fun y ↦ p y • eucGrad u y) x = 0) :
    ∀ x, p x • eucGrad u x = 0 := by
  obtain ⟨C, hcutoff⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := EuclideanSpace ℝ (Fin d))
  set C' : ℝ := max C 0
  have hC0 : 0 ≤ C' := le_max_right C 0
  choose χ hχ_smooth hχ_cpt hχ_one hχ_zero hχ_fderiv _ hχ_Icc using
    fun n : ℕ ↦ hcutoff ((n : ℝ) + 1) (by positivity)
  set g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ p x * ‖eucGrad u x‖ ^ 2 / (1 + u x ^ 2)
  have hg_cont : Continuous g :=
    ((hp.continuous.mul ((continuous_eucGrad (hu.of_le (by norm_num))).norm.pow 2)).div
      (continuous_const.add (hu.continuous.pow 2)) fun x ↦ by positivity)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by dsimp [g]; positivity [hp_nn x]
  let rhs (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    -(Real.arctan (u x) * p x * ⟪eucGrad (χ n) x, eucGrad u x⟫_ℝ)
  have hibp : ∀ n : ℕ, ∫ x, χ n x * g x = ∫ x, rhs n x := fun n ↦
    integral_cutoff_arctan_grad_sq_eq hu hp hdiv (hχ_smooth n) (hχ_cpt n)
  -- Dominated convergence of `∫ x, rhs n x` to `0` as `n → ∞`.
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (3 * Real.pi / 2 * C' * K) * p x
  have hbound_int : Integrable bound volume := hp_int.const_mul _
  have hrhs_meas : ∀ n : ℕ, AEStronglyMeasurable (rhs n) volume := fun n ↦
    ((((Real.continuous_arctan.comp hu.continuous).mul hp.continuous).mul
      ((continuous_eucGrad ((hχ_smooth n).of_le (by simp))).inner
        (continuous_eucGrad (hu.of_le (by norm_num))))).neg).aestronglyMeasurable
  have hrhs_le : ∀ n : ℕ, ∀ᵐ x ∂volume, ‖rhs n x‖ ≤ bound x := by
    intro n
    filter_upwards with x
    set R : ℝ := (n : ℝ) + 1
    have hR1 : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hR0 : 0 < R := by positivity
    have hbound_nn : 0 ≤ bound x := by
      dsimp [bound]; have := Real.pi_pos.le; positivity [hp_nn x]
    by_cases hx1 : ‖x‖ < R
    · have hzero : eucGrad (χ n) x = 0 := by
        apply ext_inner_right ℝ; intro w
        rw [inner_eucGrad, (hχ_one n x hx1).fderiv_eq]; simp
      dsimp only [rhs]; rw [hzero, inner_zero_left, mul_zero, neg_zero, norm_zero]
      exact hbound_nn
    by_cases hx2 : 2 * R < ‖x‖
    · have hzero : eucGrad (χ n) x = 0 := by
        apply ext_inner_right ℝ; intro w
        rw [inner_eucGrad, (hχ_zero n x hx2).fderiv_eq]; simp
      dsimp only [rhs]; rw [hzero, inner_zero_left, mul_zero, neg_zero, norm_zero]
      exact hbound_nn
    push Not at hx1 hx2
    have hatan : |Real.arctan (u x)| ≤ Real.pi / 2 := abs_le.mpr
      ⟨(Real.neg_pi_div_two_lt_arctan (u x)).le, (Real.arctan_lt_pi_div_two (u x)).le⟩
    have hgrad_χ : ‖eucGrad (χ n) x‖ ≤ C' / R := by
      rw [norm_eucGrad]
      exact (hχ_fderiv n x).trans (div_le_div_of_nonneg_right (le_max_left C 0) hR0.le)
    have hgrad_u : ‖eucGrad u x‖ ≤ 3 * K * R := by
      calc ‖eucGrad u x‖ ≤ K * (1 + ‖x‖) := hgrowth x
        _ ≤ K * (1 + 2 * R) := by gcongr
        _ ≤ K * (R + 2 * R) := by gcongr
        _ = 3 * K * R := by ring
    have hinner : |⟪eucGrad (χ n) x, eucGrad u x⟫_ℝ| ≤ 3 * C' * K := by
      calc |⟪eucGrad (χ n) x, eucGrad u x⟫_ℝ|
          ≤ ‖eucGrad (χ n) x‖ * ‖eucGrad u x‖ := abs_real_inner_le_norm _ _
        _ ≤ (C' / R) * (3 * K * R) :=
            mul_le_mul hgrad_χ hgrad_u (norm_nonneg _) (by positivity)
        _ = 3 * C' * K := by field_simp [hR0.ne']
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (hp_nn x)]
    calc |Real.arctan (u x)| * p x * |⟪eucGrad (χ n) x, eucGrad u x⟫_ℝ|
        = p x * (|Real.arctan (u x)| * |⟪eucGrad (χ n) x, eucGrad u x⟫_ℝ|) := by ring
      _ ≤ p x * ((Real.pi / 2) * (3 * C' * K)) := by
          refine mul_le_mul_of_nonneg_left ?_ (hp_nn x)
          exact mul_le_mul hatan hinner (abs_nonneg _) (by positivity [Real.pi_pos.le])
      _ = bound x := by dsimp [bound]; ring
  have hrhs_lim : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ ↦ rhs n x) atTop (𝓝 0) := by
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hxR : ‖x‖ < (n : ℝ) + 1 :=
      hN.trans_le ((Nat.cast_le.mpr hn).trans (by linarith))
    have hzero : eucGrad (χ n) x = 0 := by
      apply ext_inner_right ℝ; intro w
      rw [inner_eucGrad, (hχ_one n x hxR).fderiv_eq]; simp
    dsimp only [rhs]; rw [hzero, inner_zero_left, mul_zero, neg_zero]
  have htendsto : Tendsto (fun n : ℕ ↦ ∫ x, χ n x * g x) atTop (𝓝 0) := by
    simp_rw [hibp]
    simpa using tendsto_integral_of_dominated_convergence bound hrhs_meas hbound_int hrhs_le
      hrhs_lim
  -- Deduce `g x₀ = 0` at every point `x₀`, hence `p x₀ • eucGrad u x₀ = 0`.
  intro x₀
  set M : ℝ := ‖x₀‖ + 1
  have hg_ball_int : IntegrableOn g (ball 0 M) volume :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 M)).mono_set
      ball_subset_closedBall
  have hball_le : ∀ᶠ n : ℕ in atTop, ∫ x in ball 0 M, g x ≤ ∫ x, χ n x * g x := by
    obtain ⟨N, hN⟩ := exists_nat_gt M
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← integral_indicator measurableSet_ball]
    refine integral_mono (hg_ball_int.integrable_indicator measurableSet_ball)
      (((hχ_smooth n).continuous.mul hg_cont).integrable_of_hasCompactSupport
        (hχ_cpt n).mul_right) fun x ↦ ?_
    by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) M
    · have hxR : ‖x‖ < (n : ℝ) + 1 :=
        (mem_ball_zero_iff.mp hx).trans (hN.trans_le ((Nat.cast_le.mpr hn).trans (by linarith)))
      simp [Set.indicator_of_mem hx, (hχ_one n x hxR).eq_of_nhds]
    · simp only [Set.indicator_of_notMem hx]
      exact mul_nonneg (hχ_Icc n x).1 (hg_nn x)
  have hball_zero : ∫ x in ball 0 M, g x = 0 :=
    le_antisymm (ge_of_tendsto htendsto hball_le)
      (setIntegral_nonneg measurableSet_ball fun x _ ↦ hg_nn x)
  have hae_ball : g =ᵐ[volume.restrict (ball 0 M)] 0 :=
    (integral_eq_zero_iff_of_nonneg hg_nn hg_ball_int).mp hball_zero
  have hgx₀ : g x₀ = 0 :=
    Measure.eqOn_open_of_ae_eq hae_ball isOpen_ball hg_cont.continuousOn continuousOn_const
      (by rw [mem_ball_zero_iff]; dsimp [M]; linarith)
  have hdenom : 0 < 1 + u x₀ ^ 2 := by positivity
  have hprod : p x₀ * ‖eucGrad u x₀‖ ^ 2 = 0 := by
    dsimp [g] at hgx₀; exact (div_eq_zero_iff.mp hgx₀).resolve_right hdenom.ne'
  rcases mul_eq_zero.mp hprod with hp0 | hnorm0
  · simp [hp0]
  · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)]

/-- If $p \ge 0$ is strictly positive on a dense subset of $\mathbb{R}^d$, $p \in C^1 \cap L^1$,
and $\nabla \cdot (p\,\nabla u) \equiv 0$ for $u \in C^2(\mathbb{R}^d)$ with linear gradient
growth, then $\nabla u \equiv 0$. -/
theorem eucGrad_eq_zero_of_eucDiv_eq_zero_of_dense
    {u p : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hu : ContDiff ℝ 2 u) (hK : 0 ≤ K)
    (hgrowth : ∀ x, ‖eucGrad u x‖ ≤ K * (1 + ‖x‖))
    (hp : ContDiff ℝ 1 p) (hp_nn : ∀ x, 0 ≤ p x) (hdense : Dense {x | 0 < p x})
    (hp_int : Integrable p volume)
    (hdiv : ∀ x, eucDiv (fun y ↦ p y • eucGrad u y) x = 0) :
    ∀ x, eucGrad u x = 0 := by
  have hsmul := smul_eucGrad_eq_zero_of_eucDiv_eq_zero hu hK hgrowth hp hp_nn hp_int hdiv
  have heq_dense : ∀ x ∈ {y | 0 < p y}, eucGrad u x = 0 := fun x (hx : 0 < p x) ↦
    (smul_eq_zero.mp (hsmul x)).resolve_left hx.ne'
  have hfun : eucGrad u = 0 :=
    (continuous_eucGrad (hu.of_le (by norm_num))).ext_on hdense continuous_const heq_dense
  exact congrFun hfun

/-- If $p > 0$ everywhere on $\mathbb{R}^d$, $p \in C^1(\mathbb{R}^d) \cap L^1(\mathbb{R}^d)$, and
$\nabla \cdot (p\,\nabla u) \equiv 0$ for $u \in C^2(\mathbb{R}^d)$ with linear gradient growth,
then $\nabla u \equiv 0$. -/
theorem eucGrad_eq_zero_of_eucDiv_eq_zero_of_pos
    {u p : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hu : ContDiff ℝ 2 u) (hK : 0 ≤ K)
    (hgrowth : ∀ x, ‖eucGrad u x‖ ≤ K * (1 + ‖x‖))
    (hp : ContDiff ℝ 1 p) (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume)
    (hdiv : ∀ x, eucDiv (fun y ↦ p y • eucGrad u y) x = 0) :
    ∀ x, eucGrad u x = 0 := by
  have hsmul := smul_eucGrad_eq_zero_of_eucDiv_eq_zero hu hK hgrowth hp
    (fun x ↦ (hp_pos x).le) hp_int hdiv
  exact fun x ↦ (smul_eq_zero.mp (hsmul x)).resolve_left (hp_pos x).ne'

/-- **Fokker–Planck drift identification.** If $\Psi_1, \Psi_2 \in C^2(\mathbb{R}^d)$ satisfy
$\|\nabla\Psi_1(x) - \nabla\Psi_2(x)\| \le K(1 + \|x\|)$ ($K \ge 0$) and a strictly positive
density $p \in C^1(\mathbb{R}^d) \cap L^1(\mathbb{R}^d)$ satisfies
$\mathcal{L}_{-\nabla\Psi_1, v}(p) = \mathcal{L}_{-\nabla\Psi_2, v}(p)$, then
$\nabla\Psi_1 = \nabla\Psi_2$ everywhere on $\mathbb{R}^d$. -/
theorem eucGrad_eq_eucGrad_of_langevinFokkerPlanck_eq
    {Ψ₁ Ψ₂ p : EuclideanSpace ℝ (Fin d) → ℝ} {v K : ℝ}
    (hΨ₁ : ContDiff ℝ 2 Ψ₁) (hΨ₂ : ContDiff ℝ 2 Ψ₂) (hK : 0 ≤ K)
    (hgrowth : ∀ x, ‖eucGrad Ψ₁ x - eucGrad Ψ₂ x‖ ≤ K * (1 + ‖x‖))
    (hp : ContDiff ℝ 1 p) (hp_pos : ∀ x, 0 < p x) (hp_int : Integrable p volume)
    (heq : ∀ x, langevinFokkerPlanck Ψ₁ v p x = langevinFokkerPlanck Ψ₂ v p x) :
    ∀ x, eucGrad Ψ₁ x = eucGrad Ψ₂ x := by
  set u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Ψ₁ x - Ψ₂ x
  have hu : ContDiff ℝ 2 u := hΨ₁.sub hΨ₂
  have hgrad_u : ∀ x, eucGrad u x = eucGrad Ψ₁ x - eucGrad Ψ₂ x := by
    intro x
    have hsub : u = fun y ↦ Ψ₁ y + (-1 : ℝ) * Ψ₂ y := by ext y; ring
    have hd₁ : DifferentiableAt ℝ Ψ₁ x := (hΨ₁.contDiffAt (x := x)).differentiableAt (by norm_num)
    have hd₂ : DifferentiableAt ℝ (fun y ↦ (-1 : ℝ) * Ψ₂ y) x :=
      (differentiableAt_const (-1 : ℝ)).mul
        ((hΨ₂.contDiffAt (x := x)).differentiableAt (by norm_num))
    rw [hsub, eucGrad_add hd₁ hd₂, eucGrad_const_mul, neg_one_smul, sub_eq_add_neg]
  have hgrowth_u : ∀ x, ‖eucGrad u x‖ ≤ K * (1 + ‖x‖) := fun x ↦ by
    rw [hgrad_u x]; exact hgrowth x
  have hdiv_u : ∀ x, eucDiv (fun y ↦ p y • eucGrad u y) x = 0 := by
    intro x
    have hpx : DifferentiableAt ℝ p x := (hp.contDiffAt (x := x)).differentiableAt one_ne_zero
    have hdiff := langevinFokkerPlanck_sub_param hΨ₁ hΨ₂ hpx (v₁ := v) (v₂ := v)
    rw [sub_self, langevinFokkerPlanck_apply, zero_div, zero_mul, add_zero, heq x, sub_self]
      at hdiff
    exact hdiff
  have hu0 := eucGrad_eq_zero_of_eucDiv_eq_zero_of_pos hu hK hgrowth_u hp hp_pos hp_int hdiv_u
  intro x
  exact sub_eq_zero.mp (by rw [← hgrad_u x, hu0 x])

end WeightedEllipticUniqueness

/-! ### 5. Global Parabolic Strict Positivity -/

section ParabolicStrictPositivity

variable {d : ℕ}

/-- Spatial gradient of the quartic barrier profile $x \mapsto (r^2 - \|x - a\|^2)^2$. -/
private lemma eucGrad_quartic_barrier (r : ℝ) (a x : EuclideanSpace ℝ (Fin d)) :
    eucGrad (fun z ↦ (r ^ 2 - ‖z - a‖ ^ 2) ^ 2) x =
      (-4 * (r ^ 2 - ‖x - a‖ ^ 2)) • (x - a) := by
  have hquad := (((hasFDerivAt_id x).sub_const a).norm_sq).const_sub (r ^ 2)
  have hpow := hquad.pow 2
  apply ext_inner_right ℝ
  intro w
  have hf : fderiv ℝ (fun z ↦ (r ^ 2 - ‖z - a‖ ^ 2) ^ 2) x = _ := hpow.fderiv
  rw [inner_eucGrad, hf, inner_smul_left, RCLike.conj_to_real]
  simp only [id_eq, Nat.add_one_sub_one, pow_one, smul_apply, neg_apply, nsmul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- Spatial Laplacian of the quartic barrier profile $x \mapsto (r^2 - \|x - a\|^2)^2$. -/
private lemma eucLaplacian_quartic_barrier (r : ℝ) (a x : EuclideanSpace ℝ (Fin d)) :
    eucLaplacian (fun z ↦ (r ^ 2 - ‖z - a‖ ^ 2) ^ 2) x =
      8 * ‖x - a‖ ^ 2 - 4 * (d : ℝ) * (r ^ 2 - ‖x - a‖ ^ 2) := by
  let ρ : ℝ → ℝ := fun s ↦ (r ^ 2 - s) ^ 2
  have hρ : ContDiff ℝ 2 ρ := (contDiff_const.sub contDiff_id).pow 2
  have hρ1 : deriv ρ = fun s ↦ -2 * (r ^ 2 - s) := by
    ext s
    have hd : HasDerivAt ρ (2 * (r ^ 2 - s) ^ 1 * -1) s :=
      ((hasDerivAt_id' s).const_sub (r ^ 2)).pow 2
    rw [hd.deriv]; ring
  have hρ2 : deriv (deriv ρ) = fun _ ↦ 2 := by
    rw [hρ1]; ext s
    have hd : HasDerivAt (fun u : ℝ ↦ -2 * (r ^ 2 - u)) (-2 * -1) s :=
      ((hasDerivAt_id' s).const_sub (r ^ 2)).const_mul (-2)
    rw [hd.deriv]; ring
  have hcd : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) ↦ ρ (‖z - a‖ ^ 2)) :=
    hρ.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hshift : (fun z : EuclideanSpace ℝ (Fin d) ↦ ρ (‖z - a‖ ^ 2)) =
      fun z ↦ (fun w : EuclideanSpace ℝ (Fin d) ↦ ρ (‖w‖ ^ 2)) (z + -a) := by
    ext z; simp [sub_eq_add_neg]
  rw [show (fun z ↦ (r ^ 2 - ‖z - a‖ ^ 2) ^ 2) = fun z ↦ ρ (‖z - a‖ ^ 2) from rfl,
    eucLaplacian_eq_laplacian hcd x, hshift,
    congrFun (TauCeti.laplacian_comp_add_right
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ρ (‖w‖ ^ 2)) (-a)) x,
    ← sub_eq_add_neg, hρ.contDiffAt.laplacian_comp_norm_sq (x := x - a), hρ2, hρ1,
      finrank_euclideanSpace_fin]
  ring

/-- Time derivative of the moving-cylinder polynomial barrier
$t \mapsto A_0\,e^{-\lambda t}\,(r^2 - \|x - (x_0 + (t / t_1)\,(x_1 - x_0))\|^2)^2$. -/
private lemma hasDerivAt_moving_quartic_barrier
    (A₀ lam r t₁ : ℝ) (x₀ x₁ x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    let c := x₀ + (t / t₁) • (x₁ - x₀)
    let V := t₁⁻¹ • (x₁ - x₀)
    HasDerivAt
      (fun s ↦ A₀ * Real.exp (-lam * s) *
        (r ^ 2 - ‖x - (x₀ + (s / t₁) • (x₁ - x₀))‖ ^ 2) ^ 2)
      (A₀ * Real.exp (-lam * t) *
        (-lam * (r ^ 2 - ‖x - c‖ ^ 2) ^ 2 +
          4 * (r ^ 2 - ‖x - c‖ ^ 2) * ⟪V, x - c⟫_ℝ)) t := by
  intro c V
  have hlin : HasDerivAt (fun s : ℝ ↦ s / t₁) t₁⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' t).mul_const t₁⁻¹
  have hc : HasDerivAt (fun s : ℝ ↦ x₀ + (s / t₁) • (x₁ - x₀)) V t :=
    (hlin.smul_const (x₁ - x₀)).const_add x₀
  have hy : HasDerivAt (fun s : ℝ ↦ x - (x₀ + (s / t₁) • (x₁ - x₀))) (-V) t :=
    hc.const_sub x
  have hnsq : HasDerivAt (fun s : ℝ ↦ ‖x - (x₀ + (s / t₁) • (x₁ - x₀))‖ ^ 2)
      (-2 * ⟪V, x - c⟫_ℝ) t :=
    hy.norm_sq.congr_deriv (by rw [inner_neg_right, real_inner_comm]; ring)
  have hquad : HasDerivAt (fun s ↦ (r ^ 2 - ‖x - (x₀ + (s / t₁) • (x₁ - x₀))‖ ^ 2) ^ 2)
      (4 * (r ^ 2 - ‖x - c‖ ^ 2) * ⟪V, x - c⟫_ℝ) t := by
    have h1 : HasDerivAt (fun s ↦ (r ^ 2 - ‖x - (x₀ + (s / t₁) • (x₁ - x₀))‖ ^ 2) ^ 2) _ t :=
      (hnsq.const_sub (r ^ 2)).pow 2
    exact h1.congr_deriv (by dsimp only [c]; ring)
  have hexp : HasDerivAt (fun s ↦ A₀ * Real.exp (-lam * s))
      (A₀ * (Real.exp (-lam * t) * (-lam * 1))) t :=
    (((hasDerivAt_id' t).const_mul (-lam)).exp).const_mul A₀
  have hprod := hexp.mul hquad
  have hval : A₀ * (Real.exp (-lam * t) * (-lam * 1)) * (r ^ 2 - ‖x - c‖ ^ 2) ^ 2 +
      A₀ * Real.exp (-lam * t) * (4 * (r ^ 2 - ‖x - c‖ ^ 2) * ⟪V, x - c⟫_ℝ) =
      A₀ * Real.exp (-lam * t) *
        (-lam * (r ^ 2 - ‖x - c‖ ^ 2) ^ 2 + 4 * (r ^ 2 - ‖x - c‖ ^ 2) * ⟪V, x - c⟫_ℝ) := by
    ring
  rwa [hval] at hprod

/-- Strict parabolic subsolution inequality for the moving quartic barrier inside the cylinder
$\|x - a\| < r$ when $\lambda = \frac{B_1^2 + 1}{16 v r^2}$. -/
private lemma moving_quartic_barrier_subsolution_neg
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {v r A_star MΨ : ℝ}
    {V a x : EuclideanSpace ℝ (Fin d)}
    (hv : 0 < v) (hr : 0 < r) (hA : 0 < A_star) (hMΨ_nn : 0 ≤ MΨ)
    (hΨ_le : ‖eucGrad Ψ x‖ ≤ MΨ) (hx_lt : ‖x - a‖ < r) :
    let B₁ := 4 * (‖V‖ + MΨ) * r + 2 * v * (d : ℝ) + 4 * v
    let lam := (B₁ ^ 2 + 1) / (16 * v * r ^ 2)
    A_star * (-lam * (r ^ 2 - ‖x - a‖ ^ 2) ^ 2 +
      4 * (r ^ 2 - ‖x - a‖ ^ 2) * ⟪V, x - a⟫_ℝ) <
      langevinGenerator Ψ v (fun z ↦ A_star * (r ^ 2 - ‖z - a‖ ^ 2) ^ 2) x := by
  intro B₁ lam
  have hlam_pos : 0 < lam := by positivity
  set σ : ℝ := r ^ 2 - ‖x - a‖ ^ 2
  have hσ_nn : 0 ≤ σ := by
    dsimp [σ]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx_lt.le 2]
  have hgrad_B : eucGrad (fun z ↦ A_star * (r ^ 2 - ‖z - a‖ ^ 2) ^ 2) x =
      (-4 * A_star * σ) • (x - a) := by
    have h1 := eucGrad_const_mul A_star (fun z ↦ (r ^ 2 - ‖z - a‖ ^ 2) ^ 2) x
    rw [eucGrad_quartic_barrier, smul_smul] at h1
    convert h1 using 2; ring
  have hlap_B : eucLaplacian (fun z ↦ A_star * (r ^ 2 - ‖z - a‖ ^ 2) ^ 2) x =
      A_star * (8 * ‖x - a‖ ^ 2 - 4 * (d : ℝ) * σ) := by
    rw [eucLaplacian_const_mul, eucLaplacian_quartic_barrier]
  have hinner_bound : ⟪V - eucGrad Ψ x, x - a⟫_ℝ ≤ (‖V‖ + MΨ) * r := by
    calc ⟪V - eucGrad Ψ x, x - a⟫_ℝ
        ≤ ‖V - eucGrad Ψ x‖ * ‖x - a‖ := real_inner_le_norm _ _
      _ ≤ (‖V‖ + ‖eucGrad Ψ x‖) * r :=
          mul_le_mul (norm_sub_le _ _) hx_lt.le (norm_nonneg _) (by positivity)
      _ ≤ (‖V‖ + MΨ) * r := by gcongr
  have hquad_le : -lam * σ ^ 2 + 4 * σ * ⟪V - eucGrad Ψ x, x - a⟫_ℝ +
      2 * v * (d : ℝ) * σ - 4 * v * ‖x - a‖ ^ 2 ≤
      -lam * σ ^ 2 + B₁ * σ - 4 * v * r ^ 2 := by
    have hnsq_eq : ‖x - a‖ ^ 2 = r ^ 2 - σ := by dsimp [σ]; ring
    rw [hnsq_eq]; dsimp [B₁]
    nlinarith [mul_le_mul_of_nonneg_left hinner_bound (by positivity : 0 ≤ 4 * σ)]
  have hquad_neg : -lam * σ ^ 2 + B₁ * σ - 4 * v * r ^ 2 < 0 := by
    have h16 : 16 * lam * v * r ^ 2 = B₁ ^ 2 + 1 := by
      dsimp [lam]; field_simp [(by positivity : 16 * v * r ^ 2 ≠ 0)]
    have hsq : 4 * lam * (-lam * σ ^ 2 + B₁ * σ - 4 * v * r ^ 2) =
        -(2 * lam * σ - B₁) ^ 2 - 1 := by linear_combination -h16
    have hprod_neg : 4 * lam * (-lam * σ ^ 2 + B₁ * σ - 4 * v * r ^ 2) < 0 := by
      rw [hsq]; nlinarith [sq_nonneg (2 * lam * σ - B₁)]
    exact neg_of_mul_neg_right hprod_neg (by positivity : 0 ≤ 4 * lam)
  have hpar_neg : A_star * (-lam * σ ^ 2 + 4 * σ * ⟪V - eucGrad Ψ x, x - a⟫_ℝ +
      2 * v * (d : ℝ) * σ - 4 * v * ‖x - a‖ ^ 2) < 0 :=
    mul_neg_of_pos_of_neg hA (lt_of_le_of_lt hquad_le hquad_neg)
  rw [langevinGenerator_apply, hgrad_B, hlap_B, inner_smul_right]
  rw [inner_sub_left] at hpar_neg
  dsimp only [σ] at hpar_neg ⊢
  linarith

/-- **Global parabolic strict positivity of Langevin Fokker–Planck evolutions.** If $v > 0$,
$T > 0$, $\Psi \in C^2(\mathbb{R}^d)$, and a nonnegative space-time continuous function
$p \colon \mathbb{R}^d \times [0, T] \to [0, \infty)$ is $C^2$ in space and solves
$\partial_t p(x, t) = \mathcal{L}_{-\nabla\Psi, v}(p(\cdot, t))(x)$ on $\mathbb{R}^d \times [0, T]$
with $p(x_0, 0) > 0$ at some initial point $x_0 \in \mathbb{R}^d$, then $p(x, t) > 0$ for all
$x \in \mathbb{R}^d$ and all $t \in (0, T]$. -/
theorem pos_of_langevinFokkerPlanck_evolution
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {v T : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : 0 < v) (hT : 0 < T) (hΨ : ContDiff ℝ 2 Ψ)
    (hp_cont : ContinuousOn (Function.uncurry p) (Set.univ ×ˢ Set.Icc 0 T))
    (hp_x : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x ↦ p x t))
    (hp_t : ∀ x, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (p x) (langevinFokkerPlanck Ψ v (fun y ↦ p y t) x) (Set.Icc 0 T) t)
    (hp_nn : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ p x t)
    (hp_pos0 : ∃ x₀, 0 < p x₀ 0) :
    ∀ x, ∀ t ∈ Set.Ioc 0 T, 0 < p x t := by
  obtain ⟨x₀, hx₀_pos⟩ := hp_pos0
  set q : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ Real.exp (2 * Ψ x / v) * p x t
  have hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Icc 0 T) :=
    ((Real.continuous_exp.comp
      (((continuous_const.mul hΨ.continuous).div_const v).comp continuous_fst)).continuousOn).mul
      hp_cont
  have hq_x : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x ↦ q x t) := fun t ht ↦
    (Real.contDiff_exp.comp ((contDiff_const.mul hΨ).div_const v)).mul (hp_x t ht)
  have hq_nn : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ q x t := fun x t ht ↦
    mul_nonneg (Real.exp_pos _).le (hp_nn x t ht)
  have hq_t : ∀ x, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (q x) (langevinGenerator Ψ v (fun y ↦ q y t) x) (Set.Icc 0 T) t := by
    intro x t ht
    have hp_eq : (fun y ↦ p y t) = fun y ↦ Real.exp (-2 * Ψ y / v) * q y t := by
      ext y; dsimp [q]; rw [← mul_assoc, ← Real.exp_add]
      have h0 : -2 * Ψ y / v + 2 * Ψ y / v = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    have hconj := langevinFokkerPlanck_exp_mul_eq_exp_mul_langevinGenerator hv.ne' hΨ
      (hq_x t ht) x
    rw [← hp_eq] at hconj
    have hd := (hp_t x t ht).const_mul (Real.exp (2 * Ψ x / v))
    have hval : Real.exp (2 * Ψ x / v) * langevinFokkerPlanck Ψ v (fun y ↦ p y t) x =
        langevinGenerator Ψ v (fun y ↦ q y t) x := by
      rw [hconj, ← mul_assoc, ← Real.exp_add]
      have h0 : 2 * Ψ x / v + -2 * Ψ x / v = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    rwa [hval] at hd
  have hq_pos0 : 0 < q x₀ 0 := mul_pos (Real.exp_pos _) hx₀_pos
  -- Fix target `(x₁, t₁)` with `t₁ ∈ (0, T]` and construct the moving-cylinder barrier.
  intro x₁ t₁ ⟨ht₁_pos, ht₁_le⟩
  suffices hq1 : 0 < q x₁ t₁ from pos_of_mul_pos_right hq1 (Real.exp_pos _).le
  set δ₀ : ℝ := q x₀ 0 / 2
  have hδ₀ : 0 < δ₀ := half_pos hq_pos0
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp <|
    (isOpen_lt continuous_const (hq_x 0 ⟨le_rfl, hT.le⟩).continuous).mem_nhds
      (half_lt_self hq_pos0)
  set r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hq0_ball : ∀ x ∈ closedBall x₀ r, δ₀ < q x 0 := fun x hx ↦
    hr₀_sub (closedBall_subset_ball (half_lt_self hr₀_pos) hx)
  set Rmax : ℝ := ‖x₀‖ + ‖x₁ - x₀‖ + r
  obtain ⟨MΨ, hMΨ⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) Rmax).exists_bound_of_continuousOn
      (continuous_eucGrad (hΨ.of_le (by norm_num))).continuousOn
  set MΨ' : ℝ := max MΨ 0
  set V : EuclideanSpace ℝ (Fin d) := t₁⁻¹ • (x₁ - x₀)
  set B₁ : ℝ := 4 * (‖V‖ + MΨ') * r + 2 * v * (d : ℝ) + 4 * v
  set lam : ℝ := (B₁ ^ 2 + 1) / (16 * v * r ^ 2)
  set A₀ : ℝ := δ₀ / r ^ 4
  have hA₀_pos : 0 < A₀ := by positivity
  set c : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x₀ + (t / t₁) • (x₁ - x₀)
  set B : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    fun x t ↦ A₀ * Real.exp (-lam * t) * (r ^ 2 - ‖x - c t‖ ^ 2) ^ 2
  set D : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦ q x t - B x t
  by_contra hnot_pos
  have hq1_le : q x₁ t₁ ≤ 0 := le_of_not_gt hnot_pos
  let tubeMap : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun yt ↦ (c yt.2 + yt.1, yt.2)
  have htubeMap_cont : Continuous tubeMap :=
    ((continuous_const.add
      ((continuous_snd.div_const t₁).smul continuous_const)).add continuous_fst).prodMk
      continuous_snd
  set Ktube : Set (EuclideanSpace ℝ (Fin d) × ℝ) := tubeMap '' (closedBall 0 r ×ˢ Icc 0 t₁)
  have hKtube_cpt : IsCompact Ktube :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r |>.prod isCompact_Icc).image
      htubeMap_cont
  have hx₁t₁_mem : (x₁, t₁) ∈ Ktube := by
    refine ⟨(0, t₁), ⟨mem_closedBall_self hr_pos.le, ht₁_pos.le, le_rfl⟩, ?_⟩
    simp [tubeMap, c, div_self ht₁_pos.ne']
  have hKtube_sub : Ktube ⊆ Set.univ ×ˢ Set.Icc 0 T := by
    rintro _ ⟨⟨_, t⟩, ⟨_, ht0, htt₁⟩, rfl⟩; exact ⟨trivial, ht0, htt₁.trans ht₁_le⟩
  have hB_cont : Continuous (Function.uncurry B) :=
    ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).mul
      ((continuous_const.sub ((continuous_fst.sub
        (continuous_const.add ((continuous_snd.div_const t₁).smul
          continuous_const))).norm.pow 2)).pow 2))
  obtain ⟨⟨x_min, t_min⟩, hmin_mem, hmin_le⟩ := hKtube_cpt.exists_isMinOn
    ⟨(x₁, t₁), hx₁t₁_mem⟩ ((hq_cont.mono hKtube_sub).sub hB_cont.continuousOn)
  obtain ⟨⟨y_min, t_min'⟩, ⟨hy_ball, ht_Icc⟩, hpair_eq⟩ := hmin_mem
  have ht_eq : t_min = t_min' := (congrArg Prod.snd hpair_eq).symm
  subst t_min'
  dsimp only at hy_ball ht_Icc
  have hy_norm_le : ‖x_min - c t_min‖ ≤ r := by
    have hx_eq : c t_min + y_min = x_min := congrArg Prod.fst hpair_eq
    have hy_sub : x_min - c t_min = y_min := by rw [← hx_eq, add_sub_cancel_left]
    rw [hy_sub]; simpa using mem_closedBall_zero_iff.mp hy_ball
  have hD_min_neg : D x_min t_min < 0 := by
    refine lt_of_le_of_lt (hmin_le hx₁t₁_mem) ?_
    have hc1 : c t₁ = x₁ := by simp [c, div_self ht₁_pos.ne']
    have hB1 : B x₁ t₁ = δ₀ * Real.exp (-lam * t₁) := by
      dsimp [B, A₀]; rw [hc1, sub_self, norm_zero]; field_simp [hr_pos.ne']; ring
    have hpos_B1 : 0 < B x₁ t₁ := by rw [hB1]; positivity
    dsimp [D]; linarith
  -- Rule out `t_min = 0` and lateral boundary `‖x_min - c t_min‖ = r`.
  have ht_min_pos : 0 < t_min := by
    rcases eq_or_lt_of_le ht_Icc.1 with h0 | hpos
    · exfalso
      rw [← h0] at hy_norm_le hD_min_neg
      have hc0 : c 0 = x₀ := by simp [c]
      have hq_gt : δ₀ < q x_min 0 :=
        hq0_ball x_min (by rw [mem_closedBall, dist_eq_norm, ← hc0]; exact hy_norm_le)
      have hB_le : B x_min 0 ≤ δ₀ := by
        dsimp [B, A₀]; rw [hc0, mul_zero, Real.exp_zero, mul_one]
        have hsq_le : (r ^ 2 - ‖x_min - x₀‖ ^ 2) ^ 2 ≤ (r ^ 2) ^ 2 := by
          have hy0 : ‖x_min - x₀‖ ≤ r := by rwa [← hc0]
          have h1 : ‖x_min - x₀‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy0 2
          nlinarith [sq_nonneg ‖x_min - x₀‖]
        calc δ₀ / r ^ 4 * (r ^ 2 - ‖x_min - x₀‖ ^ 2) ^ 2
            ≤ δ₀ / r ^ 4 * (r ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq_le hA₀_pos.le
          _ = δ₀ := by field_simp [hr_pos.ne']
      dsimp [D] at hD_min_neg; linarith
    · exact hpos
  have hy_norm_lt : ‖x_min - c t_min‖ < r := by
    rcases lt_or_eq_of_le hy_norm_le with hlt | heq_r
    · exact hlt
    · exfalso
      have hB0 : B x_min t_min = 0 := by dsimp [B]; rw [heq_r, sub_self]; ring
      have hq_nonneg : 0 ≤ q x_min t_min := hq_nn x_min t_min ⟨ht_Icc.1, ht_Icc.2.trans ht₁_le⟩
      dsimp [D] at hD_min_neg; linarith
  -- First-order time and second-order space optimality at `(x_min, t_min)`.
  have ht_in_T : t_min ∈ Set.Icc 0 T := ⟨ht_Icc.1, ht_Icc.2.trans ht₁_le⟩
  have hleft_max : IsLocalMaxOn (-(q x_min - B x_min)) (Iic t_min) t_min := by
    have hopen : {s : ℝ | ‖x_min - c s‖ < r} ∈ 𝓝 t_min :=
      (isOpen_lt ((continuous_const.sub
        (continuous_const.add ((continuous_id.div_const t₁).smul continuous_const))).norm)
        continuous_const).mem_nhds hy_norm_lt
    refine Filter.mem_of_superset
      (Filter.inter_mem (nhdsWithin_le_nhds hopen) (Icc_mem_nhdsLE ht_min_pos))
      fun s ⟨hs_norm, hs0, hst⟩ ↦ ?_
    have hs_mem : (x_min, s) ∈ Ktube := ⟨(x_min - c s, s),
      ⟨mem_closedBall_zero_iff.mpr hs_norm.le, hs0, hst.trans ht_Icc.2⟩, by simp [tubeMap]⟩
    exact neg_le_neg (hmin_le hs_mem)
  have hB_t := hasDerivAt_moving_quartic_barrier A₀ lam r t₁ x₀ x₁ x_min t_min
  have hq_Iic : HasDerivWithinAt (q x_min)
      (langevinGenerator Ψ v (fun y ↦ q y t_min) x_min) (Iic t_min) t_min :=
    (hq_t x_min t_min ht_in_T).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsLE ht_min_pos) (Icc_subset_Icc_right ht_in_T.2))
  have hdt_le : langevinGenerator Ψ v (fun y ↦ q y t_min) x_min ≤
      A₀ * Real.exp (-lam * t_min) *
        (-lam * (r ^ 2 - ‖x_min - c t_min‖ ^ 2) ^ 2 +
          4 * (r ^ 2 - ‖x_min - c t_min‖ ^ 2) * ⟪V, x_min - c t_min⟫_ℝ) := by
    have hd_neg := (hq_Iic.sub hB_t.hasDerivWithinAt).neg
    linarith [hleft_max.hasDerivWithinAt_Iic_nonneg hd_neg]
  have hloc_min_x : IsLocalMin (fun x ↦ D x t_min) x_min := by
    refine Filter.mem_of_superset (isOpen_ball.mem_nhds (by rwa [mem_ball, dist_eq_norm]))
      fun x hx ↦ ?_
    have hx_mem : (x, t_min) ∈ Ktube := ⟨(x - c t_min, t_min),
      ⟨mem_closedBall_zero_iff.mpr (by rw [← dist_eq_norm]; exact (mem_ball.mp hx).le),
        ht_Icc⟩, by simp [tubeMap]⟩
    exact hmin_le hx_mem
  have hB_x_cd : ContDiff ℝ 2 (fun x ↦ B x t_min) :=
    contDiff_const.mul (((contDiff_const.sub
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).pow 2))
  have hgrad_eq : eucGrad (fun x ↦ q x t_min) x_min = eucGrad (fun x ↦ B x t_min) x_min := by
    have hfderiv0 : fderiv ℝ (fun x ↦ D x t_min) x_min = 0 := hloc_min_x.fderiv_eq_zero
    have hqx := ((hq_x t_min ht_in_T).contDiffAt (x := x_min)).differentiableAt (by norm_num)
    have hBx := (hB_x_cd.contDiffAt (x := x_min)).differentiableAt (by norm_num)
    apply ext_inner_right ℝ; intro w
    have hw := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L w) hfderiv0
    rw [fderiv_fun_sub hqx hBx] at hw
    simp only [FunLike.coe_sub, Pi.sub_apply, zero_apply, sub_eq_zero] at hw
    rw [inner_eucGrad, inner_eucGrad, hw]
  have hlap_ge : eucLaplacian (fun x ↦ B x t_min) x_min ≤
      eucLaplacian (fun x ↦ q x t_min) x_min := by
    have hlap_D_nn : 0 ≤ Δ (fun x ↦ D x t_min) x_min :=
      TauCeti.laplacian_nonneg_of_isLocalMin
        (((hq_x t_min ht_in_T).sub hB_x_cd).contDiffAt (x := x_min)) hloc_min_x
    rw [← eucLaplacian_eq_laplacian ((hq_x t_min ht_in_T).sub hB_x_cd),
      eucLaplacian_sub (hq_x t_min ht_in_T) hB_x_cd] at hlap_D_nn
    linarith
  have hgen_le : langevinGenerator Ψ v (fun x ↦ B x t_min) x_min ≤
      langevinGenerator Ψ v (fun y ↦ q y t_min) x_min := by
    rw [langevinGenerator_apply, langevinGenerator_apply, hgrad_eq]
    nlinarith [hv, hlap_ge]
  have hx_min_Rmax : x_min ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) Rmax := by
    rw [mem_closedBall_zero_iff]
    have hratio0 : 0 ≤ t_min / t₁ := div_nonneg ht_Icc.1 ht₁_pos.le
    have hratio1 : t_min / t₁ ≤ 1 := (div_le_one ht₁_pos).mpr ht_Icc.2
    have hc_norm : ‖c t_min‖ ≤ ‖x₀‖ + ‖x₁ - x₀‖ := by
      calc ‖c t_min‖ ≤ ‖x₀‖ + ‖(t_min / t₁) • (x₁ - x₀)‖ := norm_add_le _ _
        _ = ‖x₀‖ + (t_min / t₁) * ‖x₁ - x₀‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hratio0]
        _ ≤ ‖x₀‖ + 1 * ‖x₁ - x₀‖ := by gcongr
        _ = ‖x₀‖ + ‖x₁ - x₀‖ := by ring
    calc ‖x_min‖ = ‖c t_min + (x_min - c t_min)‖ := by abel_nf
      _ ≤ ‖c t_min‖ + ‖x_min - c t_min‖ := norm_add_le _ _
      _ ≤ (‖x₀‖ + ‖x₁ - x₀‖) + r := add_le_add hc_norm hy_norm_lt.le
      _ = Rmax := rfl
  have hsubsol := moving_quartic_barrier_subsolution_neg hv hr_pos
    (mul_pos hA₀_pos (Real.exp_pos (-lam * t_min))) (le_max_right MΨ 0)
    ((hMΨ x_min hx_min_Rmax).trans (le_max_left MΨ 0)) hy_norm_lt (V := V)
  exact (hgen_le.trans hdt_le).not_gt hsubsol

/-- Convenience wrapper for `ProbabilityTheory.pos_of_langevinFokkerPlanck_evolution` when the
initial density $p(\cdot, 0)$ has unit mass $\int_{\mathbb{R}^d} p(x, 0)\,\mathrm{d}x = 1$. -/
theorem pos_of_langevinFokkerPlanck_evolution_of_integral_eq_one
    {Ψ : EuclideanSpace ℝ (Fin d) → ℝ} {v T : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : 0 < v) (hT : 0 < T) (hΨ : ContDiff ℝ 2 Ψ)
    (hp_cont : ContinuousOn (Function.uncurry p) (Set.univ ×ˢ Set.Icc 0 T))
    (hp_x : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x ↦ p x t))
    (hp_t : ∀ x, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (p x) (langevinFokkerPlanck Ψ v (fun y ↦ p y t) x) (Set.Icc 0 T) t)
    (hp_nn : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ p x t)
    (hp_mass0 : ∫ x, p x 0 = 1) :
    ∀ x, ∀ t ∈ Set.Ioc 0 T, 0 < p x t := by
  refine pos_of_langevinFokkerPlanck_evolution hv hT hΨ hp_cont hp_x hp_t hp_nn ?_
  by_contra hno_pos
  push Not at hno_pos
  have hzero : (fun x ↦ p x 0) = 0 := funext fun x ↦
    le_antisymm (hno_pos x) (hp_nn x 0 ⟨le_rfl, hT.le⟩)
  rw [hzero, Pi.zero_def, integral_zero] at hp_mass0
  exact zero_ne_one hp_mass0

end ParabolicStrictPositivity

end ProbabilityTheory
