module

public import PaperLib.Probability.HypoellipticDiffusion.HormanderCondition
public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import PaperLib.Probability.MarkovProcess.CarreDuChamp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Second-Order Diffusion Generators, Carré du Champ Calculus, and Stratonovich Drift Conversion

This module develops second-order elliptic and degenerate diffusion differential operators in one
and finitely many coordinates together with their algebraic carré du champ calculus,
Itô–Stratonovich drift conversion, interior extremum sign principles, and the abstract Bakry–Émery
diffusion chain rule:

1. **1D variance-form and Itô diffusion generators** (`diffusionGenerator`, `itoGenerator`) and
   **Itô–Stratonovich drift conversions** (`stratonovichToItoDrift`, `itoToStratonovichDrift`,
   `stratonovichItoDriftEquiv`), actions on constants, affine functions, and quadratics, and
   linearity in $f \in C^2(\mathbb{R})$ and $(b, a)$.
2. **Bilinear carré du champ, 1D Stratonovich bridge, and interior maximum principle**: exact
   polarization formulas for `bilinearCarreDuChamp`, the 1D Stratonovich–Itô identity bridging
   `stratonovichDiffusionOp` to `itoGenerator`, and interior local extremum sign principles.
3. **Multivariate coordinate diffusion generators and abstract diffusion operators**
   (`multivariateDiffusionGenerator`, `IsDiffusionOperatorOn`): finite-coordinate second-order
   operators built from `coordPartial`, general and symmetric matrix carré du champ formulas with
   positive-semidefinite non-negativity, the second-order chain rule
   $L(\Phi \circ f) = (\Phi' \circ f)\,L f + (\Phi'' \circ f)\,\Gamma_L(f, f)$, positive instances
   for univariate and multivariate generators, and separating negative witnesses (`boolFlipKernel`,
   `thirdDerivOp`).

## Main declarations

* `ProbabilityTheory.diffusionGenerator`, `ProbabilityTheory.itoGenerator`: 1D variance-form and
  Itô volatility-form diffusion generators.
* `ProbabilityTheory.stratonovichToItoDrift`, `ProbabilityTheory.itoToStratonovichDrift`,
  `ProbabilityTheory.stratonovichItoDriftEquiv`: mutually inverse Stratonovich–Itô drift maps.
* `ProbabilityTheory.bilinearCarreDuChamp_diffusionGenerator`,
  `ProbabilityTheory.stratonovichDiffusionOp_fin_one_eq_itoGenerator`,
  `ProbabilityTheory.diffusionGenerator_nonpos_of_isLocalMax`: carré du champ identity, 1D
  Stratonovich–Itô bridge, and interior maximum principle.
* `ProbabilityTheory.multivariateDiffusionGenerator`,
  `ProbabilityTheory.bilinearCarreDuChamp_multivariateDiffusionGenerator`,
  `ProbabilityTheory.bilinearCarreDuChamp_multivariateDiffusionGenerator_self_nonneg`:
  finite-coordinate second-order diffusion generator and matrix carré du champ calculus.
* `ProbabilityTheory.IsDiffusionOperatorOn`,
  `ProbabilityTheory.isDiffusionOperatorOn_diffusionGenerator`,
  `ProbabilityTheory.isDiffusionOperatorOn_multivariateDiffusionGenerator`,
  `ProbabilityTheory.not_isDiffusionOperatorOn_markovDiffGenerator_boolFlipKernel`,
  `ProbabilityTheory.thirdDerivOp`, `ProbabilityTheory.not_isDiffusionOperatorOn_thirdDerivOp`:
  abstract Bakry–Émery diffusion operator predicate, $C^2$ chain rules, and obstructions.

## References

* Piotr Garbaczewski, Vladimir A. Stephanovich, *Superharmonic double-well systems with
  zero-energy ground states: Relevance for diffusive relaxation scenarios*, arXiv:2104.11905
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology Matrix
open scoped ContDiff

namespace ProbabilityTheory

section OneDimensionalGenerators

/-- One-dimensional second-order diffusion generator in variance form: for drift coefficient
$b : \mathbb{R} \to \mathbb{R}$, diffusion variance coefficient $a : \mathbb{R} \to \mathbb{R}$, and
observable $f : \mathbb{R} \to \mathbb{R}$,
$(L_{b,a} f)(x) = b(x) f'(x) + \frac{1}{2} a(x) f''(x)$. -/
noncomputable def diffusionGenerator (b a f : ℝ → ℝ) (x : ℝ) : ℝ :=
  b x * deriv f x + (1 / 2 : ℝ) * a x * deriv (deriv f) x

/-- Definitional function equality for `ProbabilityTheory.diffusionGenerator`. -/
lemma diffusionGenerator_def (b a f : ℝ → ℝ) :
    diffusionGenerator b a f = fun x ↦ b x * deriv f x + (1 / 2 : ℝ) * a x * deriv (deriv f) x :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.diffusionGenerator`. -/
@[simp, grind =] lemma diffusionGenerator_apply (b a f : ℝ → ℝ) (x : ℝ) :
    diffusionGenerator b a f x = b x * deriv f x + (1 / 2 : ℝ) * a x * deriv (deriv f) x := rfl

/-- `ProbabilityTheory.diffusionGenerator` annihilates every constant observable. -/
@[simp] lemma diffusionGenerator_const (b a : ℝ → ℝ) (c : ℝ) :
    diffusionGenerator b a (fun _ ↦ c) = 0 := by
  have h1 : deriv (fun _ : ℝ ↦ c) = 0 := funext fun _ ↦ deriv_const _ c
  ext x; simp [h1]

/-- `ProbabilityTheory.diffusionGenerator` maps the zero observable to zero. -/
@[simp] lemma diffusionGenerator_zero_right (b a : ℝ → ℝ) : diffusionGenerator b a 0 = 0 :=
  diffusionGenerator_const b a 0

/-- With zero drift and zero variance, `ProbabilityTheory.diffusionGenerator` vanishes
identically. -/
@[simp] lemma diffusionGenerator_zero_zero (f : ℝ → ℝ) : diffusionGenerator 0 0 f = 0 := by
  ext x; simp

/-- When the drift vanishes identically, `ProbabilityTheory.diffusionGenerator` reduces to the pure
second-order term $\frac{1}{2} a(x) f''(x)$. -/
lemma diffusionGenerator_zero_drift (a f : ℝ → ℝ) (x : ℝ) :
    diffusionGenerator 0 a f x = (1 / 2 : ℝ) * a x * deriv (deriv f) x := by simp

/-- When the diffusion variance vanishes identically, `ProbabilityTheory.diffusionGenerator` reduces
to the first-order transport operator $b(x) f'(x)$. -/
lemma diffusionGenerator_zero_variance (b f : ℝ → ℝ) (x : ℝ) :
    diffusionGenerator b 0 f x = b x * deriv f x := by simp

/-- Action of `ProbabilityTheory.diffusionGenerator` on the identity coordinate $x \mapsto x$
recovers the drift coefficient $b(x)$. -/
theorem diffusionGenerator_id (b a : ℝ → ℝ) (x : ℝ) : diffusionGenerator b a id x = b x := by
  simp [diffusionGenerator_apply]

/-- Action of `ProbabilityTheory.diffusionGenerator` on an affine observable
$y \mapsto c_1 y + c_0$ gives $c_1 b(x)$. -/
theorem diffusionGenerator_affine (b a : ℝ → ℝ) (c₁ c₀ x : ℝ) :
    diffusionGenerator b a (fun y ↦ c₁ * y + c₀) x = c₁ * b x := by
  have h1 : deriv (fun y : ℝ ↦ c₁ * y + c₀) = fun _ ↦ c₁ := funext fun _ ↦ by simp
  rw [diffusionGenerator_apply, h1, deriv_const]; ring

/-- Action of `ProbabilityTheory.diffusionGenerator` on the quadratic observable $y \mapsto y^2$
gives $2 x b(x) + a(x)$. -/
theorem diffusionGenerator_sq (b a : ℝ → ℝ) (x : ℝ) :
    diffusionGenerator b a (fun y ↦ y ^ 2) x = 2 * x * b x + a x := by
  have h1 : deriv (fun y : ℝ ↦ y ^ 2) = fun y ↦ 2 * y := funext fun _ ↦ by simp
  have h2 : deriv (fun y : ℝ ↦ 2 * y) x = 2 := by simp
  rw [diffusionGenerator_apply, h1, h2]; ring

/-- Pointwise additivity of `ProbabilityTheory.diffusionGenerator` in the observable argument under
global first-order differentiability and pointwise second-order differentiability at $x$. -/
theorem diffusionGenerator_add_of_differentiable (b a : ℝ → ℝ) {f g : ℝ → ℝ} {x : ℝ}
    (hf₁ : Differentiable ℝ f) (hg₁ : Differentiable ℝ g)
    (hf₂ : DifferentiableAt ℝ (deriv f) x) (hg₂ : DifferentiableAt ℝ (deriv g) x) :
    diffusionGenerator b a (f + g) x =
      diffusionGenerator b a f x + diffusionGenerator b a g x := by
  have hd1 : deriv (f + g) = fun y ↦ deriv f y + deriv g y :=
    funext fun y ↦ deriv_add (hf₁ y) (hg₁ y)
  rw [diffusionGenerator_apply, diffusionGenerator_apply, diffusionGenerator_apply,
    deriv_add (hf₁ x) (hg₁ x), hd1, deriv_fun_add hf₂ hg₂]; ring

/-- Additivity of `ProbabilityTheory.diffusionGenerator` on $C^2(\mathbb{R})$ observables. -/
theorem diffusionGenerator_add (b a : ℝ → ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    diffusionGenerator b a (f + g) x =
      diffusionGenerator b a f x + diffusionGenerator b a g x :=
  diffusionGenerator_add_of_differentiable b a (hf.differentiable two_ne_zero)
    (hg.differentiable two_ne_zero) (hf.differentiable_deriv_two x) (hg.differentiable_deriv_two x)

/-- Scalar homogeneity of `ProbabilityTheory.diffusionGenerator` in the observable argument. -/
theorem diffusionGenerator_const_mul (b a : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    diffusionGenerator b a (fun y ↦ c * f y) x = c * diffusionGenerator b a f x := by
  have hd1 : deriv (fun y ↦ c * f y) = fun y ↦ c * deriv f y :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [diffusionGenerator_apply, diffusionGenerator_apply, hd1, deriv_const_mul_field c]; ring

/-- Scalar multiplication law `L (c • f) = c * L f` for `ProbabilityTheory.diffusionGenerator`. -/
lemma diffusionGenerator_smul (b a : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    diffusionGenerator b a (c • f) x = c * diffusionGenerator b a f x :=
  diffusionGenerator_const_mul b a c f x

/-- Negation homogeneity `L (-f) = -L f` for `ProbabilityTheory.diffusionGenerator`. -/
theorem diffusionGenerator_neg (b a f : ℝ → ℝ) (x : ℝ) :
    diffusionGenerator b a (-f) x = -diffusionGenerator b a f x := by
  simpa [neg_one_smul] using diffusionGenerator_smul b a (-1) f x

/-- Pointwise subtraction linearity of `ProbabilityTheory.diffusionGenerator` under
differentiability hypotheses. -/
theorem diffusionGenerator_sub_of_differentiable (b a : ℝ → ℝ) {f g : ℝ → ℝ} {x : ℝ}
    (hf₁ : Differentiable ℝ f) (hg₁ : Differentiable ℝ g)
    (hf₂ : DifferentiableAt ℝ (deriv f) x) (hg₂ : DifferentiableAt ℝ (deriv g) x) :
    diffusionGenerator b a (f - g) x =
      diffusionGenerator b a f x - diffusionGenerator b a g x := by
  have hneg : deriv (-g) = -deriv g := funext fun _ ↦ deriv.neg
  rw [sub_eq_add_neg,
    diffusionGenerator_add_of_differentiable b a hf₁ hg₁.neg hf₂ (hneg ▸ hg₂.neg),
    diffusionGenerator_neg, sub_eq_add_neg]

/-- Subtraction linearity of `ProbabilityTheory.diffusionGenerator` on $C^2(\mathbb{R})$
observables. -/
theorem diffusionGenerator_sub (b a : ℝ → ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    diffusionGenerator b a (f - g) x =
      diffusionGenerator b a f x - diffusionGenerator b a g x := by
  have hg' : ContDiff ℝ 2 (-g) := hg.neg
  rw [sub_eq_add_neg, diffusionGenerator_add b a hf hg' x, diffusionGenerator_neg, sub_eq_add_neg]

/-- Additivity of `ProbabilityTheory.diffusionGenerator` in the coefficient pair $(b, a)$. -/
theorem diffusionGenerator_add_left (b₁ b₂ a₁ a₂ f : ℝ → ℝ) (x : ℝ) :
    diffusionGenerator (b₁ + b₂) (a₁ + a₂) f x =
      diffusionGenerator b₁ a₁ f x + diffusionGenerator b₂ a₂ f x := by
  simp only [diffusionGenerator_apply, Pi.add_apply]; ring

/-- Scalar homogeneity of `ProbabilityTheory.diffusionGenerator` in the coefficient pair
$(b, a)$. -/
theorem diffusionGenerator_smul_left (c : ℝ) (b a f : ℝ → ℝ) (x : ℝ) :
    diffusionGenerator (c • b) (c • a) f x = c * diffusionGenerator b a f x := by
  simp only [diffusionGenerator_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- One-dimensional Itô diffusion generator associated with drift $b : \mathbb{R} \to \mathbb{R}$
and volatility $\sigma : \mathbb{R} \to \mathbb{R}$:
$(L^{\mathrm{It\hat{o}}}_{b,\sigma} f)(x) = b(x) f'(x) + \frac{1}{2} \sigma(x)^2 f''(x)$. -/
noncomputable def itoGenerator (b σ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  diffusionGenerator b (fun y ↦ σ y ^ 2) f x

/-- Definitional function equality for `ProbabilityTheory.itoGenerator`. -/
lemma itoGenerator_def (b σ f : ℝ → ℝ) :
    itoGenerator b σ f = fun x ↦ b x * deriv f x + (1 / 2 : ℝ) * σ x ^ 2 * deriv (deriv f) x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.itoGenerator`. -/
@[simp, grind =] lemma itoGenerator_apply (b σ f : ℝ → ℝ) (x : ℝ) :
    itoGenerator b σ f x = b x * deriv f x + (1 / 2 : ℝ) * σ x ^ 2 * deriv (deriv f) x := rfl

/-- Expresses `ProbabilityTheory.itoGenerator` as `ProbabilityTheory.diffusionGenerator` with
variance coefficient $x \mapsto \sigma(x)^2$. -/
lemma itoGenerator_eq_diffusionGenerator (b σ f : ℝ → ℝ) :
    itoGenerator b σ f = diffusionGenerator b (fun y ↦ σ y ^ 2) f := rfl

/-- `ProbabilityTheory.itoGenerator` annihilates every constant observable. -/
@[simp] lemma itoGenerator_const (b σ : ℝ → ℝ) (c : ℝ) : itoGenerator b σ (fun _ ↦ c) = 0 :=
  diffusionGenerator_const b (fun y ↦ σ y ^ 2) c

/-- `ProbabilityTheory.itoGenerator` maps the zero observable to zero. -/
@[simp] lemma itoGenerator_zero_right (b σ : ℝ → ℝ) : itoGenerator b σ 0 = 0 :=
  diffusionGenerator_zero_right b (fun y ↦ σ y ^ 2)

/-- With zero drift and zero volatility, `ProbabilityTheory.itoGenerator` vanishes identically. -/
@[simp] lemma itoGenerator_zero_zero (f : ℝ → ℝ) : itoGenerator 0 0 f = 0 := by ext x; simp

/-- Action of `ProbabilityTheory.itoGenerator` on the identity coordinate $x \mapsto x$ recovers the
Itô drift $b(x)$. -/
theorem itoGenerator_id (b σ : ℝ → ℝ) (x : ℝ) : itoGenerator b σ id x = b x :=
  diffusionGenerator_id b (fun y ↦ σ y ^ 2) x

/-- Action of `ProbabilityTheory.itoGenerator` on $y \mapsto y^2$ gives $2 x b(x) + \sigma(x)^2$. -/
theorem itoGenerator_sq (b σ : ℝ → ℝ) (x : ℝ) :
    itoGenerator b σ (fun y ↦ y ^ 2) x = 2 * x * b x + σ x ^ 2 :=
  diffusionGenerator_sq b (fun y ↦ σ y ^ 2) x

/-- Sign invariance of `ProbabilityTheory.itoGenerator` under negating the volatility coefficient
$\sigma \mapsto -\sigma$. -/
@[simp] theorem itoGenerator_neg_vol (b σ : ℝ → ℝ) : itoGenerator b (-σ) = itoGenerator b σ := by
  ext f x; simp

/-- Additivity of `ProbabilityTheory.itoGenerator` on $C^2(\mathbb{R})$ observables. -/
theorem itoGenerator_add (b σ : ℝ → ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    itoGenerator b σ (f + g) x = itoGenerator b σ f x + itoGenerator b σ g x :=
  diffusionGenerator_add b (fun y ↦ σ y ^ 2) hf hg x

/-- Scalar homogeneity of `ProbabilityTheory.itoGenerator` in the observable argument. -/
theorem itoGenerator_const_mul (b σ : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    itoGenerator b σ (fun y ↦ c * f y) x = c * itoGenerator b σ f x :=
  diffusionGenerator_const_mul b (fun y ↦ σ y ^ 2) c f x

/-- Negation homogeneity of `ProbabilityTheory.itoGenerator` in the observable argument. -/
theorem itoGenerator_neg (b σ f : ℝ → ℝ) (x : ℝ) :
    itoGenerator b σ (-f) x = -itoGenerator b σ f x :=
  diffusionGenerator_neg b (fun y ↦ σ y ^ 2) f x

/-- Subtraction linearity of `ProbabilityTheory.itoGenerator` on $C^2(\mathbb{R})$ observables. -/
theorem itoGenerator_sub (b σ : ℝ → ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    itoGenerator b σ (f - g) x = itoGenerator b σ f x - itoGenerator b σ g x :=
  diffusionGenerator_sub b (fun y ↦ σ y ^ 2) hf hg x

/-- Stratonovich-to-Itô drift conversion in one dimension: converts a Stratonovich drift $b$ and
volatility $\sigma$ into the equivalent Itô drift
$b_{\mathrm{It\hat{o}}}(x) = b(x) + \frac{1}{2} \sigma(x) \sigma'(x)$. -/
noncomputable def stratonovichToItoDrift (b σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  b x + (1 / 2 : ℝ) * σ x * deriv σ x

/-- Definitional function equality for `ProbabilityTheory.stratonovichToItoDrift`. -/
lemma stratonovichToItoDrift_def (b σ : ℝ → ℝ) :
    stratonovichToItoDrift b σ = fun x ↦ b x + (1 / 2 : ℝ) * σ x * deriv σ x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.stratonovichToItoDrift`. -/
@[simp, grind =] lemma stratonovichToItoDrift_apply (b σ : ℝ → ℝ) (x : ℝ) :
    stratonovichToItoDrift b σ x = b x + (1 / 2 : ℝ) * σ x * deriv σ x := rfl

/-- Itô-to-Stratonovich drift conversion in one dimension: converts an Itô drift $b$ and volatility
$\sigma$ into the equivalent Stratonovich drift
$b_{\mathrm{Strat}}(x) = b(x) - \frac{1}{2} \sigma(x) \sigma'(x)$. -/
noncomputable def itoToStratonovichDrift (b σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  b x - (1 / 2 : ℝ) * σ x * deriv σ x

/-- Definitional function equality for `ProbabilityTheory.itoToStratonovichDrift`. -/
lemma itoToStratonovichDrift_def (b σ : ℝ → ℝ) :
    itoToStratonovichDrift b σ = fun x ↦ b x - (1 / 2 : ℝ) * σ x * deriv σ x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.itoToStratonovichDrift`. -/
@[simp, grind =] lemma itoToStratonovichDrift_apply (b σ : ℝ → ℝ) (x : ℝ) :
    itoToStratonovichDrift b σ x = b x - (1 / 2 : ℝ) * σ x * deriv σ x := rfl

/-- Converting from Itô to Stratonovich drift and back recovers the original drift. -/
@[simp] lemma stratonovichToItoDrift_itoToStratonovichDrift (b σ : ℝ → ℝ) :
    stratonovichToItoDrift (itoToStratonovichDrift b σ) σ = b := by
  ext x; simp only [stratonovichToItoDrift_apply, itoToStratonovichDrift_apply]; ring

/-- Converting from Stratonovich to Itô drift and back recovers the original drift. -/
@[simp] lemma itoToStratonovichDrift_stratonovichToItoDrift (b σ : ℝ → ℝ) :
    itoToStratonovichDrift (stratonovichToItoDrift b σ) σ = b := by
  ext x; simp only [itoToStratonovichDrift_apply, stratonovichToItoDrift_apply]; ring

/-- Constant volatility leaves the drift unchanged under `ProbabilityTheory.stratonovichToItoDrift`
(additive noise has zero Itô–Stratonovich correction). -/
@[simp] theorem stratonovichToItoDrift_const_right (b : ℝ → ℝ) (c : ℝ) :
    stratonovichToItoDrift b (fun _ ↦ c) = b := by ext x; simp [deriv_const]

/-- Constant volatility leaves the drift unchanged under
`ProbabilityTheory.itoToStratonovichDrift`. -/
@[simp] theorem itoToStratonovichDrift_const_right (b : ℝ → ℝ) (c : ℝ) :
    itoToStratonovichDrift b (fun _ ↦ c) = b := by ext x; simp [deriv_const]

/-- Zero volatility leaves the drift unchanged under `ProbabilityTheory.stratonovichToItoDrift`. -/
@[simp] lemma stratonovichToItoDrift_zero_right (b : ℝ → ℝ) : stratonovichToItoDrift b 0 = b :=
  stratonovichToItoDrift_const_right b 0

/-- Zero volatility leaves the drift unchanged under `ProbabilityTheory.itoToStratonovichDrift`. -/
@[simp] lemma itoToStratonovichDrift_zero_right (b : ℝ → ℝ) : itoToStratonovichDrift b 0 = b :=
  itoToStratonovichDrift_const_right b 0

/-- Explicit bijection `(ℝ → ℝ) ≃ (ℝ → ℝ)` between Stratonovich and Itô drift coefficients at a
fixed volatility function $\sigma : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def stratonovichItoDriftEquiv (σ : ℝ → ℝ) : (ℝ → ℝ) ≃ (ℝ → ℝ) where
  toFun b := stratonovichToItoDrift b σ
  invFun b := itoToStratonovichDrift b σ
  left_inv b := itoToStratonovichDrift_stratonovichToItoDrift b σ
  right_inv b := stratonovichToItoDrift_itoToStratonovichDrift b σ

/-- Forward evaluation of `ProbabilityTheory.stratonovichItoDriftEquiv` as
`ProbabilityTheory.stratonovichToItoDrift`. -/
@[simp, grind =] lemma stratonovichItoDriftEquiv_apply (σ b : ℝ → ℝ) :
    stratonovichItoDriftEquiv σ b = stratonovichToItoDrift b σ := rfl

/-- Inverse evaluation of `ProbabilityTheory.stratonovichItoDriftEquiv` as
`ProbabilityTheory.itoToStratonovichDrift`. -/
@[simp, grind =] lemma stratonovichItoDriftEquiv_symm_apply (σ b : ℝ → ℝ) :
    (stratonovichItoDriftEquiv σ).symm b = itoToStratonovichDrift b σ := rfl

/-- For constant volatility, `ProbabilityTheory.stratonovichItoDriftEquiv` is the identity
equivalence. -/
@[simp] lemma stratonovichItoDriftEquiv_const (c : ℝ) :
    stratonovichItoDriftEquiv (fun _ ↦ c) = Equiv.refl (ℝ → ℝ) := by ext b x; simp

/-- For zero volatility, `ProbabilityTheory.stratonovichItoDriftEquiv` is the identity
equivalence. -/
@[simp] lemma stratonovichItoDriftEquiv_zero : stratonovichItoDriftEquiv 0 = Equiv.refl (ℝ → ℝ) :=
  stratonovichItoDriftEquiv_const 0

end OneDimensionalGenerators

section CarreDuChampStratonovichAndExtrema

private lemma deriv_deriv_mul_of_contDiff_two {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (deriv (f * g)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x + f x * deriv (deriv g) x := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdg : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hd2f : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hd2g : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have h1 : deriv (f * g) = fun y ↦ deriv f y * g y + f y * deriv g y :=
    funext fun y ↦ deriv_fun_mul (hdf y) (hdg y)
  rw [h1, deriv_fun_add ((hd2f x).fun_mul (hdg x)) ((hdf x).fun_mul (hd2g x)),
    deriv_fun_mul (hd2f x) (hdg x), deriv_fun_mul (hdf x) (hd2g x)]; ring

/-- Exact bilinear carré du champ formula for `ProbabilityTheory.diffusionGenerator`: for
$f, g \in C^2(\mathbb{R})$, $\Gamma_{L_{b,a}}(f, g)(x) = \frac{1}{2} a(x) f'(x) g'(x)$, independent
of the drift $b$. -/
theorem bilinearCarreDuChamp_diffusionGenerator (b a : ℝ → ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    bilinearCarreDuChamp (diffusionGenerator b a) f g x =
      (1 / 2 : ℝ) * a x * deriv f x * deriv g x := by
  have hd1 : deriv (f * g) x = deriv f x * g x + f x * deriv g x :=
    deriv_fun_mul (hf.differentiable two_ne_zero x) (hg.differentiable two_ne_zero x)
  rw [bilinearCarreDuChamp_apply, diffusionGenerator_apply, diffusionGenerator_apply,
    diffusionGenerator_apply, hd1, deriv_deriv_mul_of_contDiff_two hf hg x]; ring

/-- Diagonal carré du champ formula $\Gamma_{L_{b,a}}(f, f)(x) = \frac{1}{2} a(x) f'(x)^2$ for
$f \in C^2(\mathbb{R})$. -/
theorem bilinearCarreDuChamp_diffusionGenerator_self (b a : ℝ → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    bilinearCarreDuChamp (diffusionGenerator b a) f f x = (1 / 2 : ℝ) * a x * deriv f x ^ 2 := by
  rw [bilinearCarreDuChamp_diffusionGenerator b a hf hf x]; ring

/-- Diagonal non-negativity $0 \le \Gamma_{L_{b,a}}(f, f)(x)$ of the carré du champ of
`ProbabilityTheory.diffusionGenerator` for $f \in C^2(\mathbb{R})$ whenever $a(x) \ge 0$. -/
theorem bilinearCarreDuChamp_diffusionGenerator_self_nonneg (b : ℝ → ℝ) {a f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiff ℝ 2 f) (ha : 0 ≤ a x) :
    0 ≤ bilinearCarreDuChamp (diffusionGenerator b a) f f x := by
  rw [bilinearCarreDuChamp_diffusionGenerator_self b a hf x]; positivity

/-- Exact bilinear carré du champ formula for `ProbabilityTheory.itoGenerator`: for
$f, g \in C^2(\mathbb{R})$,
$\Gamma_{L^{\mathrm{It\hat{o}}}_{b,\sigma}}(f, g)(x) = \frac{1}{2} \sigma(x)^2 f'(x) g'(x)$. -/
theorem bilinearCarreDuChamp_itoGenerator (b σ : ℝ → ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    bilinearCarreDuChamp (itoGenerator b σ) f g x =
      (1 / 2 : ℝ) * σ x ^ 2 * deriv f x * deriv g x :=
  bilinearCarreDuChamp_diffusionGenerator b (fun y ↦ σ y ^ 2) hf hg x

/-- Diagonal carré du champ formula
$\Gamma_{L^{\mathrm{It\hat{o}}}_{b,\sigma}}(f, f)(x) = \frac{1}{2} \sigma(x)^2 f'(x)^2$ for
$f \in C^2(\mathbb{R})$. -/
theorem bilinearCarreDuChamp_itoGenerator_self (b σ : ℝ → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    bilinearCarreDuChamp (itoGenerator b σ) f f x = (1 / 2 : ℝ) * σ x ^ 2 * deriv f x ^ 2 :=
  bilinearCarreDuChamp_diffusionGenerator_self b (fun y ↦ σ y ^ 2) hf x

/-- Unconditional diagonal non-negativity
$0 \le \Gamma_{L^{\mathrm{It\hat{o}}}_{b,\sigma}}(f, f)(x)$ for `ProbabilityTheory.itoGenerator` on
$f \in C^2(\mathbb{R})$. -/
theorem bilinearCarreDuChamp_itoGenerator_self_nonneg (b σ : ℝ → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    0 ≤ bilinearCarreDuChamp (itoGenerator b σ) f f x :=
  bilinearCarreDuChamp_diffusionGenerator_self_nonneg b hf (sq_nonneg (σ x))

private lemma vecFieldAct_real_eq_mul_deriv (V : ℝ → ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) : vecFieldAct V f x = V x * deriv f x := by
  rw [vecFieldAct_eq_fderiv V hf, hf.hasDerivAt.hasFDerivAt.fderiv]; simp

/-- Exact one-dimensional bridge from Hörmander–Stratonovich form
`ProbabilityTheory.stratonovichDiffusionOp` to Itô form `ProbabilityTheory.itoGenerator`: for a
$C^1$ volatility $\sigma$ and a $C^2$ observable $f$,
$(V_0 + \frac{1}{2} V_1^2) f = L^{\mathrm{It\hat{o}}}_{b + \frac{1}{2}\sigma\sigma', \sigma} f$. -/
theorem stratonovichDiffusionOp_fin_one_eq_itoGenerator (b : ℝ → ℝ) {σ f : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    stratonovichDiffusionOp b (fun _ : Fin 1 ↦ σ) f x =
      itoGenerator (stratonovichToItoDrift b σ) σ f x := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hd2f : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hdσ : Differentiable ℝ σ := hσ.differentiable one_ne_zero
  have h1 : vecFieldAct σ f = fun y ↦ σ y * deriv f y :=
    funext fun y ↦ vecFieldAct_real_eq_mul_deriv σ (hdf y)
  rw [stratonovichDiffusionOp_apply, Fin.sum_univ_one, vecFieldAct_real_eq_mul_deriv b (hdf x), h1,
    vecFieldAct_real_eq_mul_deriv σ ((hdσ x).fun_mul (hd2f x)), deriv_fun_mul (hdσ x) (hd2f x),
    itoGenerator_apply, stratonovichToItoDrift_apply]; ring

/-- Inverse one-dimensional bridge expressing `ProbabilityTheory.itoGenerator` in Stratonovich form
`ProbabilityTheory.stratonovichDiffusionOp` with drift
`ProbabilityTheory.itoToStratonovichDrift`. -/
theorem itoGenerator_eq_stratonovichDiffusionOp_fin_one (b : ℝ → ℝ) {σ f : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    itoGenerator b σ f x =
      stratonovichDiffusionOp (itoToStratonovichDrift b σ) (fun _ : Fin 1 ↦ σ) f x := by
  rw [stratonovichDiffusionOp_fin_one_eq_itoGenerator (itoToStratonovichDrift b σ) hσ hf x,
    stratonovichToItoDrift_itoToStratonovichDrift]

private lemma deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ}
    (hf₁ : Differentiable ℝ f) (hf₂ : DifferentiableAt ℝ (deriv f) x₀) (hmax : IsLocalMax f x₀) :
    deriv (deriv f) x₀ ≤ 0 := by
  have hd0 : deriv f x₀ = 0 := hmax.deriv_eq_zero
  by_contra! hpos
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (deriv f (x₀ + t) - deriv f x₀) :=
    hf₂.hasDerivAt.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos)
  obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev1)
  obtain ⟨δ₂, hδ₂, hloc⟩ := Metric.eventually_nhds_iff.mp hmax
  let r : ℝ := min δ₁ δ₂ / 2
  have hr_pos : 0 < r := by positivity
  have hr₁ : r < δ₁ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left δ₁ δ₂)
  have hr₂ : r < δ₂ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right δ₁ δ₂)
  have hfx : f (x₀ + r) ≤ f x₀ := hloc (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]; exact hr₂)
  obtain ⟨c, ⟨hc1, hc2⟩, hcmvt⟩ := exists_deriv_eq_slope f (by linarith : x₀ < x₀ + r)
    hf₁.continuous.continuousOn hf₁.differentiableOn
  have hdc_nonpos : deriv f c ≤ 0 := by
    rw [hcmvt, add_sub_cancel_left]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfx) hr_pos.le
  let t : ℝ := c - x₀
  have ht_pos : 0 < t := sub_pos.mpr hc1
  have ht_lt : dist t 0 < δ₁ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith
  have hgt := hslope ht_lt ht_pos
  rw [add_sub_cancel x₀ c, hd0, sub_zero, smul_eq_mul] at hgt
  linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) hdc_nonpos]

/-- Interior maximum principle for `ProbabilityTheory.diffusionGenerator`: if $f$ is differentiable
on $\mathbb{R}$, $f'$ is differentiable at a local maximum $x_0$, and $a(x_0) \ge 0$, then
$(L_{b,a} f)(x_0) \le 0$ regardless of the drift $b(x_0)$. -/
theorem diffusionGenerator_nonpos_of_isLocalMax (b : ℝ → ℝ) {a f : ℝ → ℝ} {x₀ : ℝ}
    (hf₁ : Differentiable ℝ f) (hf₂ : DifferentiableAt ℝ (deriv f) x₀)
    (hmax : IsLocalMax f x₀) (ha : 0 ≤ a x₀) :
    diffusionGenerator b a f x₀ ≤ 0 := by
  rw [diffusionGenerator_apply, hmax.deriv_eq_zero, mul_zero, zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (deriv_deriv_nonpos_of_isLocalMax hf₁ hf₂ hmax)

/-- Interior minimum principle for `ProbabilityTheory.diffusionGenerator`: if $f$ is differentiable
on $\mathbb{R}$, $f'$ is differentiable at a local minimum $x_0$, and $a(x_0) \ge 0$, then
$0 \le (L_{b,a} f)(x_0)$ regardless of the drift $b(x_0)$. -/
theorem diffusionGenerator_nonneg_of_isLocalMin (b : ℝ → ℝ) {a f : ℝ → ℝ} {x₀ : ℝ}
    (hf₁ : Differentiable ℝ f) (hf₂ : DifferentiableAt ℝ (deriv f) x₀)
    (hmin : IsLocalMin f x₀) (ha : 0 ≤ a x₀) :
    0 ≤ diffusionGenerator b a f x₀ := by
  have hneg : deriv (-f) = -deriv f := funext fun _ ↦ deriv.neg
  have hle := diffusionGenerator_nonpos_of_isLocalMax b hf₁.neg (hneg ▸ hf₂.neg) hmin.neg ha
  rw [diffusionGenerator_neg] at hle; linarith

/-- $C^2$ convenience form of `ProbabilityTheory.diffusionGenerator_nonpos_of_isLocalMax`. -/
theorem diffusionGenerator_nonpos_of_isLocalMax_of_contDiff (b : ℝ → ℝ) {a f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x₀) (ha : 0 ≤ a x₀) :
    diffusionGenerator b a f x₀ ≤ 0 :=
  diffusionGenerator_nonpos_of_isLocalMax b (hf.differentiable two_ne_zero)
    (hf.differentiable_deriv_two x₀) hmax ha

/-- $C^2$ convenience form of `ProbabilityTheory.diffusionGenerator_nonneg_of_isLocalMin`. -/
theorem diffusionGenerator_nonneg_of_isLocalMin_of_contDiff (b : ℝ → ℝ) {a f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiff ℝ 2 f) (hmin : IsLocalMin f x₀) (ha : 0 ≤ a x₀) :
    0 ≤ diffusionGenerator b a f x₀ :=
  diffusionGenerator_nonneg_of_isLocalMin b (hf.differentiable two_ne_zero)
    (hf.differentiable_deriv_two x₀) hmin ha

/-- Interior maximum principle for `ProbabilityTheory.itoGenerator` on $C^2(\mathbb{R})$
observables: $(L^{\mathrm{It\hat{o}}}_{b,\sigma} f)(x_0) \le 0$ at any local maximum $x_0$. -/
theorem itoGenerator_nonpos_of_isLocalMax (b σ : ℝ → ℝ) {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x₀) : itoGenerator b σ f x₀ ≤ 0 :=
  diffusionGenerator_nonpos_of_isLocalMax_of_contDiff b hf hmax (sq_nonneg (σ x₀))

/-- Interior minimum principle for `ProbabilityTheory.itoGenerator` on $C^2(\mathbb{R})$
observables: $0 \le (L^{\mathrm{It\hat{o}}}_{b,\sigma} f)(x_0)$ at any local minimum $x_0$. -/
theorem itoGenerator_nonneg_of_isLocalMin (b σ : ℝ → ℝ) {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiff ℝ 2 f) (hmin : IsLocalMin f x₀) : 0 ≤ itoGenerator b σ f x₀ :=
  diffusionGenerator_nonneg_of_isLocalMin_of_contDiff b hf hmin (sq_nonneg (σ x₀))

end CarreDuChampStratonovichAndExtrema

section CoordPartialHelpers

variable {ι : Type*} [DecidableEq ι]

private lemma coordPartial_add_line (i : ι) {f g : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : LineDifferentiableAt ℝ f x (Pi.single i 1))
    (hg : LineDifferentiableAt ℝ g x (Pi.single i 1)) :
    coordPartial i (f + g) x = coordPartial i f x + coordPartial i g x :=
  vecFieldAct_add_of_lineDifferentiableAt (fun _ ↦ Pi.single i 1) hf hg

private lemma coordPartial_mul_line (i : ι) {f g : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : LineDifferentiableAt ℝ f x (Pi.single i 1))
    (hg : LineDifferentiableAt ℝ g x (Pi.single i 1)) :
    coordPartial i (f * g) x = coordPartial i f x * g x + f x * coordPartial i g x :=
  vecFieldAct_mul_of_lineDifferentiableAt (fun _ ↦ Pi.single i 1) hf hg

private lemma coordPartial_const_mul_apply (i : ι) (c : ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordPartial i (fun y ↦ c * f y) x = c * coordPartial i f x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]; exact deriv_const_mul_field c

private lemma coordPartial_comp_line (i : ι) {Φ : ℝ → ℝ} {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hΦ : DifferentiableAt ℝ Φ (f x)) (hf : LineDifferentiableAt ℝ f x (Pi.single i 1)) :
    coordPartial i (Φ ∘ f) x = deriv Φ (f x) * coordPartial i f x := by
  rw [coordPartial_apply, coordPartial_apply, lineDeriv, lineDeriv]
  have h0 : x + (0 : ℝ) • Pi.single i (1 : ℝ) = x := by simp
  have hcomp : (fun t : ℝ ↦ (Φ ∘ f) (x + t • Pi.single i 1)) =
      Φ ∘ fun t : ℝ ↦ f (x + t • Pi.single i 1) := rfl
  rw [hcomp, deriv_comp (0 : ℝ) (h0.symm ▸ hΦ) hf, h0]

end CoordPartialHelpers

section MultivariateDiffusionGenerator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite-coordinate multivariate second-order diffusion generator on $\iota \to \mathbb{R}$: for
drift field $b : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$ and diffusion covariance matrix
field $A : (\iota \to \mathbb{R}) \to \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$,
$(L_{b,A} f)(x) = \sum_i b_i(x) (\partial_i f)(x) +
\frac{1}{2} \sum_{i, j} A_{ij}(x) (\partial_i \partial_j f)(x)$. -/
noncomputable def multivariateDiffusionGenerator (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, b x i * coordPartial i f x +
    (1 / 2 : ℝ) * ∑ i, ∑ j, A x i j * coordPartial i (coordPartial j f) x

/-- Definitional function equality for `ProbabilityTheory.multivariateDiffusionGenerator`. -/
lemma multivariateDiffusionGenerator_def (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) :
    multivariateDiffusionGenerator b A f = fun x ↦ ∑ i, b x i * coordPartial i f x +
      (1 / 2 : ℝ) * ∑ i, ∑ j, A x i j * coordPartial i (coordPartial j f) x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.multivariateDiffusionGenerator`. -/
@[simp, grind =] lemma multivariateDiffusionGenerator_apply (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    multivariateDiffusionGenerator b A f x = ∑ i, b x i * coordPartial i f x +
      (1 / 2 : ℝ) * ∑ i, ∑ j, A x i j * coordPartial i (coordPartial j f) x := rfl

/-- `ProbabilityTheory.multivariateDiffusionGenerator` annihilates every constant observable. -/
@[simp] lemma multivariateDiffusionGenerator_const (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) (c : ℝ) :
    multivariateDiffusionGenerator b A (fun _ ↦ c) = 0 := by
  have h1 : ∀ j : ι, coordPartial j (fun _ : ι → ℝ ↦ c) = fun _ ↦ 0 :=
    fun j ↦ funext fun x ↦ coordPartial_const j c x
  ext x; simp [h1]

/-- `ProbabilityTheory.multivariateDiffusionGenerator` maps the zero observable to zero. -/
@[simp] lemma multivariateDiffusionGenerator_zero_right (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) : multivariateDiffusionGenerator b A 0 = 0 :=
  multivariateDiffusionGenerator_const b A 0

/-- With zero drift and zero diffusion matrix, `ProbabilityTheory.multivariateDiffusionGenerator`
vanishes identically. -/
@[simp] lemma multivariateDiffusionGenerator_zero_zero (f : (ι → ℝ) → ℝ) :
    multivariateDiffusionGenerator (0 : (ι → ℝ) → ι → ℝ) (0 : (ι → ℝ) → Matrix ι ι ℝ) f = 0 := by
  ext x; simp

private lemma differentiable_coordPartial_of_contDiff_two (j : ι) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) : Differentiable ℝ (coordPartial j f) := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdf2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hcp : coordPartial j f =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) (fderiv ℝ f x) :=
    funext fun x ↦ by rw [coordPartial_apply, (hdf x).lineDeriv_eq_fderiv]; rfl
  rw [hcp]; exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).differentiable.comp hdf2

/-- Additivity of `ProbabilityTheory.multivariateDiffusionGenerator` on $C^2$ observables. -/
theorem multivariateDiffusionGenerator_add (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ)
    {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ι → ℝ) :
    multivariateDiffusionGenerator b A (f + g) x =
      multivariateDiffusionGenerator b A f x + multivariateDiffusionGenerator b A g x := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdg : Differentiable ℝ g := hg.differentiable two_ne_zero
  have h1 : ∀ j : ι, coordPartial j (f + g) = coordPartial j f + coordPartial j g :=
    fun j ↦ funext fun y ↦
      coordPartial_add_line j (hdf y).lineDifferentiableAt (hdg y).lineDifferentiableAt
  have h2 : ∀ i j : ι, coordPartial i (coordPartial j (f + g)) x =
      coordPartial i (coordPartial j f) x + coordPartial i (coordPartial j g) x := fun i j ↦ by
    rw [h1 j]
    exact coordPartial_add_line i
      (differentiable_coordPartial_of_contDiff_two j hf x).lineDifferentiableAt
      (differentiable_coordPartial_of_contDiff_two j hg x).lineDifferentiableAt
  have hx1 : ∀ i : ι, coordPartial i (f + g) x = coordPartial i f x + coordPartial i g x :=
    fun i ↦ congrFun (h1 i) x
  rw [multivariateDiffusionGenerator_apply, multivariateDiffusionGenerator_apply,
    multivariateDiffusionGenerator_apply]
  simp_rw [hx1, h2, mul_add, Finset.sum_add_distrib]; ring

/-- Scalar homogeneity of `ProbabilityTheory.multivariateDiffusionGenerator` in the observable
argument. -/
theorem multivariateDiffusionGenerator_const_mul (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) (c : ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    multivariateDiffusionGenerator b A (fun y ↦ c * f y) x =
      c * multivariateDiffusionGenerator b A f x := by
  have h1 : ∀ j : ι, coordPartial j (fun y ↦ c * f y) = fun y ↦ c * coordPartial j f y :=
    fun j ↦ funext fun y ↦ coordPartial_const_mul_apply j c f y
  have h2 : ∀ i j : ι, A x i j * coordPartial i (coordPartial j (fun y ↦ c * f y)) x =
      c * (A x i j * coordPartial i (coordPartial j f) x) := fun i j ↦ by
    rw [h1 j, coordPartial_const_mul_apply]; ring
  have hx1 : ∀ i : ι, b x i * coordPartial i (fun y ↦ c * f y) x =
      c * (b x i * coordPartial i f x) := fun i ↦ by rw [coordPartial_const_mul_apply]; ring
  rw [multivariateDiffusionGenerator_apply, multivariateDiffusionGenerator_apply]
  simp_rw [hx1, h2, ← Finset.mul_sum]; ring

/-- Scalar multiplication law for `ProbabilityTheory.multivariateDiffusionGenerator`. -/
lemma multivariateDiffusionGenerator_smul (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (c : ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    multivariateDiffusionGenerator b A (c • f) x = c * multivariateDiffusionGenerator b A f x :=
  multivariateDiffusionGenerator_const_mul b A c f x

/-- Negation homogeneity of `ProbabilityTheory.multivariateDiffusionGenerator`. -/
theorem multivariateDiffusionGenerator_neg (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ)
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    multivariateDiffusionGenerator b A (-f) x = -multivariateDiffusionGenerator b A f x := by
  simpa [neg_one_smul] using multivariateDiffusionGenerator_smul b A (-1) f x

/-- Subtraction linearity of `ProbabilityTheory.multivariateDiffusionGenerator` on $C^2$
observables. -/
theorem multivariateDiffusionGenerator_sub (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ)
    {f g : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ι → ℝ) :
    multivariateDiffusionGenerator b A (f - g) x =
      multivariateDiffusionGenerator b A f x - multivariateDiffusionGenerator b A g x := by
  have hg' : ContDiff ℝ 2 (-g) := hg.neg
  rw [sub_eq_add_neg, multivariateDiffusionGenerator_add b A hf hg' x,
    multivariateDiffusionGenerator_neg, sub_eq_add_neg]

/-- Additivity of `ProbabilityTheory.multivariateDiffusionGenerator` in the coefficient pair
$(b, A)$. -/
theorem multivariateDiffusionGenerator_add_left (b₁ b₂ : (ι → ℝ) → ι → ℝ)
    (A₁ A₂ : (ι → ℝ) → Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    multivariateDiffusionGenerator (b₁ + b₂) (A₁ + A₂) f x =
      multivariateDiffusionGenerator b₁ A₁ f x + multivariateDiffusionGenerator b₂ A₂ f x := by
  rw [multivariateDiffusionGenerator_apply, multivariateDiffusionGenerator_apply,
    multivariateDiffusionGenerator_apply]
  simp_rw [Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]; ring

/-- Scalar homogeneity of `ProbabilityTheory.multivariateDiffusionGenerator` in $(b, A)$. -/
theorem multivariateDiffusionGenerator_smul_left (c : ℝ) (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    multivariateDiffusionGenerator (c • b) (c • A) f x =
      c * multivariateDiffusionGenerator b A f x := by
  rw [multivariateDiffusionGenerator_apply, multivariateDiffusionGenerator_apply]
  simp_rw [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

private lemma coordPartial_coordPartial_mul_at (i j : ι) {f g : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ι → ℝ) :
    coordPartial i (coordPartial j (f * g)) x =
      coordPartial i (coordPartial j f) x * g x + coordPartial j f x * coordPartial i g x +
        coordPartial i f x * coordPartial j g x + f x * coordPartial i (coordPartial j g) x := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdg : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hd_jf := differentiable_coordPartial_of_contDiff_two j hf
  have hd_jg := differentiable_coordPartial_of_contDiff_two j hg
  have h1 : coordPartial j (f * g) = coordPartial j f * g + f * coordPartial j g :=
    funext fun y ↦ coordPartial_mul_line j (hdf y).lineDifferentiableAt (hdg y).lineDifferentiableAt
  rw [h1,
    coordPartial_add_line i ((hd_jf x).mul (hdg x)).lineDifferentiableAt
      ((hdf x).mul (hd_jg x)).lineDifferentiableAt,
    coordPartial_mul_line i (hd_jf x).lineDifferentiableAt (hdg x).lineDifferentiableAt,
    coordPartial_mul_line i (hdf x).lineDifferentiableAt (hd_jg x).lineDifferentiableAt]; ring

/-- Exact bilinear carré du champ formula for `ProbabilityTheory.multivariateDiffusionGenerator`:
for $f, g \in C^2(\iota \to \mathbb{R})$, polarization extracts the symmetric part of $A(x)$:
$\Gamma_{L_{b,A}}(f, g)(x) =
\frac{1}{4} \sum_{i, j} (A_{ij}(x) + A_{ji}(x)) (\partial_i f)(x) (\partial_j g)(x)$. -/
theorem bilinearCarreDuChamp_multivariateDiffusionGenerator (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) {f g : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ι → ℝ) :
    bilinearCarreDuChamp (multivariateDiffusionGenerator b A) f g x =
      (1 / 4 : ℝ) * ∑ i, ∑ j, (A x i j + A x j i) * coordPartial i f x * coordPartial j g x := by
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdg : Differentiable ℝ g := hg.differentiable two_ne_zero
  rw [bilinearCarreDuChamp_apply, multivariateDiffusionGenerator_apply,
    multivariateDiffusionGenerator_apply, multivariateDiffusionGenerator_apply]
  have hs1 : (∑ i, b x i * coordPartial i (f * g) x) =
      g x * (∑ i, b x i * coordPartial i f x) + f x * ∑ i, b x i * coordPartial i g x := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [coordPartial_mul_line i (hdf x).lineDifferentiableAt (hdg x).lineDifferentiableAt]; ring
  have hs2 : (∑ i, ∑ j, A x i j * coordPartial i (coordPartial j (f * g)) x) =
      g x * (∑ i, ∑ j, A x i j * coordPartial i (coordPartial j f) x) +
        f x * (∑ i, ∑ j, A x i j * coordPartial i (coordPartial j g) x) +
        (∑ i, ∑ j, A x i j * coordPartial i f x * coordPartial j g x) +
        ∑ i, ∑ j, A x j i * coordPartial i f x * coordPartial j g x := by
    rw [← (Finset.sum_comm : (∑ i, ∑ j, A x i j * coordPartial j f x * coordPartial i g x) = _)]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [coordPartial_coordPartial_mul_at i j hf hg x]; ring
  have hcomb : (∑ i, ∑ j, A x i j * coordPartial i f x * coordPartial j g x) +
      (∑ i, ∑ j, A x j i * coordPartial i f x * coordPartial j g x) =
      ∑ i, ∑ j, (A x i j + A x j i) * coordPartial i f x * coordPartial j g x := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hs1, hs2]; linarith [hcomb]

/-- Symmetric matrix specialization of
`ProbabilityTheory.bilinearCarreDuChamp_multivariateDiffusionGenerator`: when $A(x)$ is symmetric,
$\Gamma_{L_{b,A}}(f, g)(x) =
\frac{1}{2} \sum_{i, j} A_{ij}(x) (\partial_i f)(x) (\partial_j g)(x)$. -/
theorem bilinearCarreDuChamp_multivariateDiffusionGenerator_of_isSymm (b : (ι → ℝ) → ι → ℝ)
    {A : (ι → ℝ) → Matrix ι ι ℝ} {f g : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hA : (A x).IsSymm) :
    bilinearCarreDuChamp (multivariateDiffusionGenerator b A) f g x =
      (1 / 2 : ℝ) * ∑ i, ∑ j, A x i j * coordPartial i f x * coordPartial j g x := by
  rw [bilinearCarreDuChamp_multivariateDiffusionGenerator b A hf hg x]
  have hij : ∀ i j, (A x i j + A x j i) * coordPartial i f x * coordPartial j g x =
      2 * (A x i j * coordPartial i f x * coordPartial j g x) := fun i j ↦ by
    rw [hA.apply i j]; ring
  simp_rw [hij, ← Finset.mul_sum]; ring

/-- Diagonal carré du champ formula for `ProbabilityTheory.multivariateDiffusionGenerator`: for any
(not necessarily symmetric) matrix field $A$ and $f \in C^2(\iota \to \mathbb{R})$,
$\Gamma_{L_{b,A}}(f, f)(x) =
\frac{1}{2} \sum_{i, j} A_{ij}(x) (\partial_i f)(x) (\partial_j f)(x)$. -/
theorem bilinearCarreDuChamp_multivariateDiffusionGenerator_self (b : (ι → ℝ) → ι → ℝ)
    (A : (ι → ℝ) → Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : ι → ℝ) :
    bilinearCarreDuChamp (multivariateDiffusionGenerator b A) f f x =
      (1 / 2 : ℝ) * ∑ i, ∑ j, A x i j * coordPartial i f x * coordPartial j f x := by
  rw [bilinearCarreDuChamp_multivariateDiffusionGenerator b A hf hf x]
  simp_rw [add_mul, Finset.sum_add_distrib]
  have hswap : (∑ i, ∑ j, A x j i * coordPartial i f x * coordPartial j f x) =
      ∑ i, ∑ j, A x i j * coordPartial i f x * coordPartial j f x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap]; ring

/-- Diagonal non-negativity $0 \le \Gamma_{L_{b,A}}(f, f)(x)$ of the carré du champ of
`ProbabilityTheory.multivariateDiffusionGenerator` whenever $f \in C^2(\iota \to \mathbb{R})$ and
$A(x)$ is positive semidefinite. -/
theorem bilinearCarreDuChamp_multivariateDiffusionGenerator_self_nonneg (b : (ι → ℝ) → ι → ℝ)
    {A : (ι → ℝ) → Matrix ι ι ℝ} {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hA : (A x).PosSemidef) :
    0 ≤ bilinearCarreDuChamp (multivariateDiffusionGenerator b A) f f x := by
  rw [bilinearCarreDuChamp_multivariateDiffusionGenerator_self b A hf x]
  let u : ι → ℝ := fun i ↦ coordPartial i f x
  have hquad : 0 ≤ ∑ i, ∑ j, A x i j * u i * u j := by
    have h := hA.dotProduct_mulVec_nonneg u
    simp only [star_trivial, dotProduct, mulVec] at h
    refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact mul_nonneg (by norm_num) hquad

end MultivariateDiffusionGenerator

section AbstractDiffusionOperatorCalculus

/-- Abstract Bakry–Émery diffusion operator property on an observable class
$\mathcal{D} \subseteq (E \to \mathbb{R})$: an operator
$L : (E \to \mathbb{R}) \to E \to \mathbb{R}$ is a diffusion operator on $\mathcal{D}$ when every
$f \in \mathcal{D}$ and every outer test function $\Phi \in C^2(\mathbb{R})$ satisfy the
second-order chain rule
$L(\Phi \circ f)(x) = \Phi'(f(x)) (L f)(x) + \Phi''(f(x)) \Gamma_L(f, f)(x)$ for all $x \in E$. -/
def IsDiffusionOperatorOn {E : Type*} (L : (E → ℝ) → E → ℝ) (𝒟 : Set (E → ℝ)) : Prop :=
  ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 → ∀ ⦃Φ : ℝ → ℝ⦄, ContDiff ℝ 2 Φ → ∀ x : E,
    L (Φ ∘ f) x = deriv Φ (f x) * L f x + deriv (deriv Φ) (f x) * bilinearCarreDuChamp L f f x

/-- Logical characterization of `ProbabilityTheory.IsDiffusionOperatorOn` via the second-order
chain rule on $C^2(\mathbb{R})$ outer test functions. -/
@[simp, grind =] lemma isDiffusionOperatorOn_iff {E : Type*} (L : (E → ℝ) → E → ℝ)
    (𝒟 : Set (E → ℝ)) :
    IsDiffusionOperatorOn L 𝒟 ↔
      ∀ ⦃f : E → ℝ⦄, f ∈ 𝒟 → ∀ ⦃Φ : ℝ → ℝ⦄, ContDiff ℝ 2 Φ → ∀ x : E,
        L (Φ ∘ f) x =
          deriv Φ (f x) * L f x + deriv (deriv Φ) (f x) * bilinearCarreDuChamp L f f x := Iff.rfl

/-- Antitonicity (contravariant monotonicity) of `ProbabilityTheory.IsDiffusionOperatorOn` with
respect to restricting the observable domain $\mathcal{D}_1 \subseteq \mathcal{D}_2$. -/
theorem IsDiffusionOperatorOn.mono {E : Type*} {L : (E → ℝ) → E → ℝ} {𝒟₁ 𝒟₂ : Set (E → ℝ)}
    (hL : IsDiffusionOperatorOn L 𝒟₂) (hsub : 𝒟₁ ⊆ 𝒟₂) : IsDiffusionOperatorOn L 𝒟₁ :=
  fun _ hf ↦ hL (hsub hf)

/-- The identically zero operator satisfies `ProbabilityTheory.IsDiffusionOperatorOn` on every
observable domain. -/
theorem isDiffusionOperatorOn_zero {E : Type*} (𝒟 : Set (E → ℝ)) :
    IsDiffusionOperatorOn (0 : (E → ℝ) → E → ℝ) 𝒟 := by
  intro f _ Φ _ x; simp [bilinearCarreDuChamp_apply]

/-- Closure of `ProbabilityTheory.IsDiffusionOperatorOn` under operator addition $L_1 + L_2$. -/
theorem IsDiffusionOperatorOn.add {E : Type*} {L₁ L₂ : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)}
    (h₁ : IsDiffusionOperatorOn L₁ 𝒟) (h₂ : IsDiffusionOperatorOn L₂ 𝒟) :
    IsDiffusionOperatorOn (L₁ + L₂) 𝒟 := by
  intro f hf Φ hΦ x
  have hΓ : bilinearCarreDuChamp (L₁ + L₂) f f x =
      bilinearCarreDuChamp L₁ f f x + bilinearCarreDuChamp L₂ f f x := by
    simp only [bilinearCarreDuChamp_apply, Pi.add_apply]; ring
  simp only [Pi.add_apply]; rw [h₁ hf hΦ x, h₂ hf hΦ x, hΓ]; ring

/-- Closure of `ProbabilityTheory.IsDiffusionOperatorOn` under scalar multiplication
$c \bullet L$. -/
theorem IsDiffusionOperatorOn.smul {E : Type*} (c : ℝ) {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)}
    (hL : IsDiffusionOperatorOn L 𝒟) : IsDiffusionOperatorOn (c • L) 𝒟 := by
  intro f hf Φ hΦ x
  have hΓ : bilinearCarreDuChamp (c • L) f f x = c * bilinearCarreDuChamp L f f x := by
    simp only [bilinearCarreDuChamp_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [Pi.smul_apply, smul_eq_mul]; rw [hL hf hΦ x, hΓ]; ring

/-- Closure of `ProbabilityTheory.IsDiffusionOperatorOn` under operator negation $-L$. -/
theorem IsDiffusionOperatorOn.neg {E : Type*} {L : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)}
    (hL : IsDiffusionOperatorOn L 𝒟) : IsDiffusionOperatorOn (-L) 𝒟 := by
  simpa [neg_one_smul] using hL.smul (-1)

/-- Closure of `ProbabilityTheory.IsDiffusionOperatorOn` under operator subtraction $L_1 - L_2$. -/
theorem IsDiffusionOperatorOn.sub {E : Type*} {L₁ L₂ : (E → ℝ) → E → ℝ} {𝒟 : Set (E → ℝ)}
    (h₁ : IsDiffusionOperatorOn L₁ 𝒟) (h₂ : IsDiffusionOperatorOn L₂ 𝒟) :
    IsDiffusionOperatorOn (L₁ - L₂) 𝒟 := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Constant annihilation: any operator satisfying `ProbabilityTheory.IsDiffusionOperatorOn` on a
nonempty observable class $\mathcal{D}$ annihilates every constant function $x \mapsto c$ (without
assuming linearity of $L$). -/
theorem IsDiffusionOperatorOn.map_const_eq_zero {E : Type*} {L : (E → ℝ) → E → ℝ}
    {𝒟 : Set (E → ℝ)} (hL : IsDiffusionOperatorOn L 𝒟) (hne : 𝒟.Nonempty) (c : ℝ) (x : E) :
    L (fun _ ↦ c) x = 0 := by
  obtain ⟨f, hf⟩ := hne
  have h1 : deriv (fun _ : ℝ ↦ c) = 0 := funext fun _ ↦ deriv_const _ c
  have h := hL hf (contDiff_const (c := c)) x
  change L (fun _ ↦ c) x = _ at h; rw [h, h1]; simp

/-- Function-level form of `ProbabilityTheory.IsDiffusionOperatorOn.map_const_eq_zero`. -/
theorem IsDiffusionOperatorOn.map_const {E : Type*} {L : (E → ℝ) → E → ℝ}
    {𝒟 : Set (E → ℝ)} (hL : IsDiffusionOperatorOn L 𝒟) (hne : 𝒟.Nonempty) (c : ℝ) :
    L (fun _ ↦ c) = 0 := funext fun x ↦ hL.map_const_eq_zero hne c x

/-- Every one-dimensional variance-form generator `ProbabilityTheory.diffusionGenerator` satisfies
`ProbabilityTheory.IsDiffusionOperatorOn` on $C^2(\mathbb{R})$. -/
theorem isDiffusionOperatorOn_diffusionGenerator (b a : ℝ → ℝ) :
    IsDiffusionOperatorOn (diffusionGenerator b a) {f : ℝ → ℝ | ContDiff ℝ 2 f} := by
  intro f hf Φ hΦ x
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hd2f : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hdΦ : Differentiable ℝ Φ := hΦ.differentiable two_ne_zero
  have hd2Φ : Differentiable ℝ (deriv Φ) := hΦ.differentiable_deriv_two
  have h1 : deriv (Φ ∘ f) = fun y ↦ deriv Φ (f y) * deriv f y :=
    funext fun y ↦ deriv_comp y (hdΦ (f y)) (hdf y)
  have hd_comp1 : DifferentiableAt ℝ (fun y ↦ deriv Φ (f y)) x :=
    DifferentiableAt.comp x (hd2Φ (f x)) (hdf x)
  have h2 : deriv (deriv (Φ ∘ f)) x =
      deriv (deriv Φ) (f x) * deriv f x ^ 2 + deriv Φ (f x) * deriv (deriv f) x := by
    rw [h1, deriv_fun_mul hd_comp1 (hd2f x),
      show deriv (fun y ↦ deriv Φ (f y)) x = deriv (deriv Φ) (f x) * deriv f x from
        deriv_comp x (hd2Φ (f x)) (hdf x)]; ring
  rw [diffusionGenerator_apply, diffusionGenerator_apply,
    bilinearCarreDuChamp_diffusionGenerator_self b a hf x, deriv_comp x (hdΦ (f x)) (hdf x), h2]
  ring

/-- Every one-dimensional Itô generator `ProbabilityTheory.itoGenerator` satisfies
`ProbabilityTheory.IsDiffusionOperatorOn` on $C^2(\mathbb{R})$. -/
theorem isDiffusionOperatorOn_itoGenerator (b σ : ℝ → ℝ) :
    IsDiffusionOperatorOn (itoGenerator b σ) {f : ℝ → ℝ | ContDiff ℝ 2 f} :=
  isDiffusionOperatorOn_diffusionGenerator b (fun y ↦ σ y ^ 2)

/-- Every finite-coordinate multivariate generator
`ProbabilityTheory.multivariateDiffusionGenerator` satisfies
`ProbabilityTheory.IsDiffusionOperatorOn` on $C^2(\iota \to \mathbb{R})$. -/
theorem isDiffusionOperatorOn_multivariateDiffusionGenerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : (ι → ℝ) → ι → ℝ) (A : (ι → ℝ) → Matrix ι ι ℝ) :
    IsDiffusionOperatorOn (multivariateDiffusionGenerator b A)
      {f : (ι → ℝ) → ℝ | ContDiff ℝ 2 f} := by
  intro f hf Φ hΦ x
  have hdf : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdΦ : Differentiable ℝ Φ := hΦ.differentiable two_ne_zero
  have hd2Φ : Differentiable ℝ (deriv Φ) := hΦ.differentiable_deriv_two
  have h1 : ∀ j : ι, coordPartial j (Φ ∘ f) = fun y ↦ deriv Φ (f y) * coordPartial j f y :=
    fun j ↦ funext fun y ↦ coordPartial_comp_line j (hdΦ (f y)) (hdf y).lineDifferentiableAt
  have h2 : ∀ i j : ι, coordPartial i (coordPartial j (Φ ∘ f)) x =
      deriv (deriv Φ) (f x) * coordPartial i f x * coordPartial j f x +
        deriv Φ (f x) * coordPartial i (coordPartial j f) x := fun i j ↦ by
    have hd_comp : DifferentiableAt ℝ (deriv Φ ∘ f) x :=
      DifferentiableAt.comp x (hd2Φ (f x)) (hdf x)
    have hd_jf := differentiable_coordPartial_of_contDiff_two j hf x
    rw [h1 j]
    change coordPartial i ((deriv Φ ∘ f) * coordPartial j f) x = _
    rw [coordPartial_mul_line i hd_comp.lineDifferentiableAt hd_jf.lineDifferentiableAt,
      coordPartial_comp_line i (hd2Φ (f x)) (hdf x).lineDifferentiableAt, Function.comp_apply]
  rw [multivariateDiffusionGenerator_apply, multivariateDiffusionGenerator_apply,
    bilinearCarreDuChamp_multivariateDiffusionGenerator_self b A hf x]
  have hs1 : (∑ i, b x i * coordPartial i (Φ ∘ f) x) =
      deriv Φ (f x) * ∑ i, b x i * coordPartial i f x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [coordPartial_comp_line i (hdΦ (f x)) (hdf x).lineDifferentiableAt]; ring
  have hs2 : (∑ i, ∑ j, A x i j * coordPartial i (coordPartial j (Φ ∘ f)) x) =
      deriv (deriv Φ) (f x) * (∑ i, ∑ j, A x i j * coordPartial i f x * coordPartial j f x) +
        deriv Φ (f x) * ∑ i, ∑ j, A x i j * coordPartial i (coordPartial j f) x := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [h2 i j]; ring
  rw [hs1, hs2]; ring

/-- Non-local jump obstruction on the nontrivial two-state space `Bool`: for any positive flip
probability $p \in (0, 1]$, the discrete-time Markov difference generator
`markovDiffGenerator (boolFlipKernel p)` fails `ProbabilityTheory.IsDiffusionOperatorOn` on
`Set.univ` (witnessed by $f(b) = \mathbf{1}_{b = \mathrm{true}}$ and $\Phi(t) = t^3$ at `false`). -/
theorem not_isDiffusionOperatorOn_markovDiffGenerator_boolFlipKernel {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ¬ IsDiffusionOperatorOn (markovDiffGenerator (boolFlipKernel p)) Set.univ := by
  intro hdiff
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  let Φ : ℝ → ℝ := fun t ↦ t ^ 3
  have hΦ : ContDiff ℝ 2 Φ := contDiff_id.pow 3
  have heq := hdiff (mem_univ f) hΦ false
  have hL : markovDiffGenerator (boolFlipKernel p) (Φ ∘ f) false = p := by
    rw [markovDiffGenerator_boolFlipKernel hp0.le hp1]; simp [f, Φ]
  have hd1 : deriv Φ = fun t : ℝ ↦ 3 * t ^ 2 := funext fun _ ↦ by simp [Φ]
  have hd2 : deriv (deriv Φ) 0 = 0 := by rw [hd1]; simp
  have hd10 : deriv Φ (f false) = 0 := by simp [f, hd1]
  have hd20 : deriv (deriv Φ) (f false) = 0 := by simpa [f] using hd2
  rw [hL, hd10, hd20, zero_mul, zero_mul, add_zero] at heq; linarith

/-- Third-order differentiation operator $(D^3 f)(x) = f'''(x)$ on $\mathbb{R}$, serving as the
canonical local higher-order differential operator violating the second-order diffusion chain
rule. -/
noncomputable def thirdDerivOp (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv (deriv (deriv f)) x

/-- Definitional function equality for `ProbabilityTheory.thirdDerivOp`. -/
lemma thirdDerivOp_def (f : ℝ → ℝ) : thirdDerivOp f = fun x ↦ deriv (deriv (deriv f)) x := rfl

/-- Pointwise evaluation of `ProbabilityTheory.thirdDerivOp`. -/
@[simp, grind =] lemma thirdDerivOp_apply (f : ℝ → ℝ) (x : ℝ) :
    thirdDerivOp f x = deriv (deriv (deriv f)) x := rfl

/-- `ProbabilityTheory.thirdDerivOp` annihilates every constant observable. -/
@[simp] lemma thirdDerivOp_const (c : ℝ) : thirdDerivOp (fun _ ↦ c) = 0 := by
  have h1 : deriv (fun _ : ℝ ↦ c) = 0 := funext fun _ ↦ deriv_const _ c
  ext x; simp [h1]

/-- Higher-order differential obstruction on the nontrivial space $\mathbb{R}$: the third-derivative
operator `ProbabilityTheory.thirdDerivOp` annihilates constants yet fails
`ProbabilityTheory.IsDiffusionOperatorOn` on $C^2(\mathbb{R})$ (witnessed by $f = \mathrm{id}$ and
$\Phi(t) = t^3$ at $x = 0$, where $(D^3 (\Phi \circ \mathrm{id}))(0) = 6 \ne 0$). -/
theorem not_isDiffusionOperatorOn_thirdDerivOp :
    ¬ IsDiffusionOperatorOn thirdDerivOp {f : ℝ → ℝ | ContDiff ℝ 2 f} := by
  intro hdiff
  let Φ : ℝ → ℝ := fun t ↦ t ^ 3
  have hid : ContDiff ℝ 2 (id : ℝ → ℝ) := contDiff_id
  have hΦ : ContDiff ℝ 2 Φ := contDiff_id.pow 3
  have heq := hdiff hid hΦ 0
  have hd1 : deriv Φ = fun t : ℝ ↦ 3 * t ^ 2 := funext fun _ ↦ by simp [Φ]
  have hd2 : deriv (deriv Φ) = fun t : ℝ ↦ 6 * t := funext fun t ↦ by
    rw [hd1, ((hasDerivAt_pow 2 t).const_mul 3).deriv]; ring
  have hd3 : deriv (deriv (deriv Φ)) 0 = 6 := by rw [hd2]; simp
  have hlhs : thirdDerivOp (Φ ∘ id) 0 = 6 := by
    change thirdDerivOp Φ 0 = 6; rw [thirdDerivOp_apply, hd3]
  have hd10 : deriv Φ (id 0) = 0 := by simp [hd1]
  have hd20 : deriv (deriv Φ) (id 0) = 0 := by simp [hd2]
  rw [hlhs, hd10, hd20, zero_mul, zero_mul, add_zero] at heq; norm_num at heq

end AbstractDiffusionOperatorCalculus

end ProbabilityTheory
