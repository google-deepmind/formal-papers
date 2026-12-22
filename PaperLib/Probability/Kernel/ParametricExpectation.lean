module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Parametric Kernel Expectations, Dominated Lipschitz Derivatives, and Moment Contraction

This module defines parametric Bochner expectations against transition kernels
`ProbabilityTheory.Kernel`, formulates the dominated Lipschitz Fréchet-derivative regularity
predicate for parameter-dependent slice integrands, and establishes finite-measure moment
integrability propagation together with Markov-kernel Jensen and composition-product contraction
inequalities:

- Parametric kernel expectations `ProbabilityTheory.Kernel.parametricExpectation`
  ($F_\kappa(x, \beta) = \int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)$), algebraic linearity,
  evaluations on constant and deterministic kernels, and strong measurability in the state variable
  $x$.
- The dominated Lipschitz Fréchet-derivative integrand predicate
  `ProbabilityTheory.HasDominatedLipschitzFDeriv`, its projection and vector-space closure lemmas,
  and nontrivial positive and negative probability-measure witnesses.
- Finite-measure moment integrability propagation ($L^p \implies L^1$ for $p \ge 1$, specialized to
  nonzero natural powers $n \ne 0$ and scalar second and fourth moments) and slicewise integrability
  under the composition-product measure $\mu \otimes_{\mathrm{m}} \kappa$.
- Pointwise Markov-kernel Jensen norm and power contraction bounds ($p \ge 1$, including $p = 2, 4$)
  and integrated contraction and Fubini disintegration identities over
  $\mu \otimes_{\mathrm{m}} \kappa$.

## Main declarations

- `ProbabilityTheory.Kernel.parametricExpectation`: parametric kernel expectation
  $F_\kappa(x, \beta) = \int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)$.
- `ProbabilityTheory.HasDominatedLipschitzFDeriv`: dominated differentiable integrand with
  integrable Fréchet-derivative norm bound and Lipschitz modulus.
- `ProbabilityTheory.exists_nontrivial_hasDominatedLipschitzFDeriv`,
  `ProbabilityTheory.not_hasDominatedLipschitzFDeriv_sq`,
  `ProbabilityTheory.exists_not_hasDominatedLipschitzFDeriv`: nontrivial positive and negative
  witnesses for `ProbabilityTheory.HasDominatedLipschitzFDeriv`.
- `ProbabilityTheory.integrable_of_aestronglyMeasurable_of_integrable_norm_rpow`,
  `ProbabilityTheory.Kernel.ae_integrable_of_integrable_compProd_rpow`: finite-measure $L^p \to L^1$
  moment propagation and $(\mu \otimes_{\mathrm{m}} \kappa)$-slice integrability.
- `ProbabilityTheory.Kernel.norm_integral_rpow_le_integral_norm_rpow`,
  `ProbabilityTheory.Kernel.integral_norm_parametricExpectation_rpow_le`: pointwise and integrated
  Markov-kernel $L^p$ Jensen contraction bounds ($p \ge 1$).
-/

@[expose] public section

section ParametricKernelExpectation

open MeasureTheory

namespace ProbabilityTheory

namespace Kernel

variable {𝒳 𝒴 E F : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a transition kernel $\kappa$ from $\mathcal{X}$ to $\mathcal{Y}$ and a map
$f : \mathcal{X} \to \mathcal{Y} \to E \to F$,
`ProbabilityTheory.Kernel.parametricExpectation` evaluates at state $x \in \mathcal{X}$ and
parameter $\beta \in E$ to the Bochner integral $\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)$. -/
noncomputable def parametricExpectation (κ : Kernel 𝒳 𝒴) (f : 𝒳 → 𝒴 → E → F) (x : 𝒳) (β : E) :
    F :=
  ∫ y, f x y β ∂(κ x)

/-- For any transition kernel $\kappa$ and integrand $f$,
`ProbabilityTheory.Kernel.parametricExpectation` is the map
$(x, \beta) \mapsto \int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)$. -/
lemma parametricExpectation_def (κ : Kernel 𝒳 𝒴) (f : 𝒳 → 𝒴 → E → F) :
    κ.parametricExpectation f = fun x β ↦ ∫ y, f x y β ∂(κ x) :=
  rfl

/-- For any transition kernel $\kappa$, integrand $f$, state $x$, and parameter $\beta$,
`ProbabilityTheory.Kernel.parametricExpectation` equals
$\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)$. -/
@[simp, grind =]
lemma parametricExpectation_apply (κ : Kernel 𝒳 𝒴) (f : 𝒳 → 𝒴 → E → F) (x : 𝒳) (β : E) :
    κ.parametricExpectation f x β = ∫ y, f x y β ∂(κ x) :=
  rfl

/-- For any transition kernel $\kappa$, state $x$, and parameter $\beta$,
`ProbabilityTheory.Kernel.parametricExpectation` of the zero integrand equals $0$. -/
lemma parametricExpectation_zero (κ : Kernel 𝒳 𝒴) (x : 𝒳) (β : E) :
    κ.parametricExpectation (fun _ _ _ ↦ (0 : F)) x β = 0 := by
  simp only [parametricExpectation_apply, integral_zero]

/-- For any integrand $f$, state $x$, and parameter $\beta$,
`ProbabilityTheory.Kernel.parametricExpectation` against the zero kernel equals $0$. -/
lemma parametricExpectation_zero_kernel (f : 𝒳 → 𝒴 → E → F) (x : 𝒳) (β : E) :
    (0 : Kernel 𝒳 𝒴).parametricExpectation f x β = 0 := by
  simp only [parametricExpectation_apply, zero_apply, integral_zero_measure]

/-- For a Markov kernel $\kappa$ into a complete normed space $F$,
`ProbabilityTheory.Kernel.parametricExpectation` of $(x', y, \beta') \mapsto c(x', \beta')$ at
$(x, \beta)$ equals $c(x, \beta)$. -/
lemma parametricExpectation_const [CompleteSpace F] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (c : 𝒳 → E → F) (x : 𝒳) (β : E) :
    κ.parametricExpectation (fun x' _ β' ↦ c x' β') x β = c x β := by
  simp only [parametricExpectation_apply, MeasureTheory.integral_const, probReal_univ, one_smul]

/-- If $f(x, y, \beta) = g(x, y, \beta)$ for $\kappa(x)$-almost every $y$, then
$\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y) = \int g(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)$. -/
lemma parametricExpectation_congr_ae {κ : Kernel 𝒳 𝒴} {f g : 𝒳 → 𝒴 → E → F} {x : 𝒳} {β : E}
    (h : ∀ᵐ y ∂(κ x), f x y β = g x y β) :
    κ.parametricExpectation f x β = κ.parametricExpectation g x β :=
  integral_congr_ae h

/-- If $y \mapsto f(x, y, \beta)$ and $y \mapsto g(x, y, \beta)$ are Bochner integrable under
$\kappa(x)$, then `ProbabilityTheory.Kernel.parametricExpectation` of $f + g$ at $(x, \beta)$
equals the sum of their parametric expectations. -/
lemma parametricExpectation_add {κ : Kernel 𝒳 𝒴} {f g : 𝒳 → 𝒴 → E → F} {x : 𝒳} {β : E}
    (hf : Integrable (fun y ↦ f x y β) (κ x)) (hg : Integrable (fun y ↦ g x y β) (κ x)) :
    κ.parametricExpectation (fun x' y β' ↦ f x' y β' + g x' y β') x β =
      κ.parametricExpectation f x β + κ.parametricExpectation g x β :=
  integral_add hf hg

/-- Negation commutes with `ProbabilityTheory.Kernel.parametricExpectation`. -/
lemma parametricExpectation_neg (κ : Kernel 𝒳 𝒴) (f : 𝒳 → 𝒴 → E → F) (x : 𝒳) (β : E) :
    κ.parametricExpectation (fun x' y β' ↦ -f x' y β') x β = -κ.parametricExpectation f x β :=
  integral_neg _

/-- If $y \mapsto f(x, y, \beta)$ and $y \mapsto g(x, y, \beta)$ are Bochner integrable under
$\kappa(x)$, then `ProbabilityTheory.Kernel.parametricExpectation` of $f - g$ at $(x, \beta)$
equals the difference of their parametric expectations. -/
lemma parametricExpectation_sub {κ : Kernel 𝒳 𝒴} {f g : 𝒳 → 𝒴 → E → F} {x : 𝒳} {β : E}
    (hf : Integrable (fun y ↦ f x y β) (κ x)) (hg : Integrable (fun y ↦ g x y β) (κ x)) :
    κ.parametricExpectation (fun x' y β' ↦ f x' y β' - g x' y β') x β =
      κ.parametricExpectation f x β - κ.parametricExpectation g x β :=
  integral_sub hf hg

/-- Real scalar multiplication commutes with `ProbabilityTheory.Kernel.parametricExpectation`. -/
lemma parametricExpectation_smul (κ : Kernel 𝒳 𝒴) (c : ℝ) (f : 𝒳 → 𝒴 → E → F) (x : 𝒳) (β : E) :
    κ.parametricExpectation (fun x' y β' ↦ c • f x' y β') x β =
      c • κ.parametricExpectation f x β :=
  integral_smul c _

/-- Against the constant kernel `ProbabilityTheory.Kernel.const` associated with a measure $\nu$,
`ProbabilityTheory.Kernel.parametricExpectation` at $(x, \beta)$ equals
$\int f(x, y, \beta)\,\mathrm{d}\nu(y)$. -/
lemma parametricExpectation_const_kernel (ν : Measure 𝒴) (f : 𝒳 → 𝒴 → E → F) (x : 𝒳) (β : E) :
    (Kernel.const 𝒳 ν).parametricExpectation f x β = ∫ y, f x y β ∂ν := by
  simp only [parametricExpectation_apply, const_apply]

/-- Into a complete normed space over an outcome space with measurable singletons,
`ProbabilityTheory.Kernel.parametricExpectation` against `ProbabilityTheory.Kernel.deterministic`
induced by a measurable map $\varphi$ equals $f(x, \varphi(x), \beta)$. -/
lemma parametricExpectation_deterministic [CompleteSpace F] [MeasurableSingletonClass 𝒴]
    {φ : 𝒳 → 𝒴} (hφ : Measurable φ) (f : 𝒳 → 𝒴 → E → F) (x : 𝒳) (β : E) :
    (Kernel.deterministic φ hφ).parametricExpectation f x β = f x (φ x) β := by
  rw [parametricExpectation_apply, deterministic_apply, integral_dirac]

/-- For an $s$-finite transition kernel $\kappa$, if $(x, y) \mapsto f(x, y, \beta)$ is strongly
measurable on $\mathcal{X} \times \mathcal{Y}$, then
$x \mapsto \int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)$ is strongly measurable. -/
lemma stronglyMeasurable_parametricExpectation (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ]
    {f : 𝒳 → 𝒴 → E → F} {β : E}
    (hf : StronglyMeasurable (fun p : 𝒳 × 𝒴 ↦ f p.1 p.2 β)) :
    StronglyMeasurable (fun x ↦ κ.parametricExpectation f x β) :=
  hf.integral_kernel_prod_right

/-- For an $s$-finite measure $\mu$ and an $s$-finite transition kernel $\kappa$, if
$(x, y) \mapsto f(x, y, \beta)$ is almost everywhere strongly measurable under
$\mu \otimes_{\mathrm{m}} \kappa$, then $x \mapsto \int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)$
is $\mu$-almost everywhere strongly measurable. -/
lemma aestronglyMeasurable_parametricExpectation {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴)
    [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {β : E}
    (hf : AEStronglyMeasurable (fun p : 𝒳 × 𝒴 ↦ f p.1 p.2 β) (μ ⊗ₘ κ)) :
    AEStronglyMeasurable (fun x ↦ κ.parametricExpectation f x β) μ :=
  hf.integral_kernel_compProd

end Kernel

end ProbabilityTheory

end ParametricKernelExpectation

section DominatedLipschitzPredicate

open MeasureTheory Filter

namespace ProbabilityTheory

variable {𝒴 E F : Type*} [MeasurableSpace 𝒴]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A parametric integrand $h : \mathcal{Y} \to E \to F$ on a measure space $(\mathcal{Y}, \nu)$
has a dominated Lipschitz Fréchet derivative with majorants $L_0, L_1 : \mathcal{Y} \to \mathbb{R}$
if $y \mapsto h(y, \beta)$ is integrable and $y \mapsto D_\beta h(y, \beta)$ is almost everywhere
strongly measurable for all $\beta \in E$, $L_0$ and $L_1$ are integrable under $\nu$, and for
$\nu$-almost every $y \in \mathcal{Y}$ the map $h(y, \cdot)$ is differentiable on $E$ with
$\lVert D_\beta h(y, \beta)\rVert \le L_0(y)$ and
$\lVert D_\beta h(y, \beta) - D_\beta h(y, \beta')\rVert \le L_1(y)\lVert\beta - \beta'\rVert$ for
all $\beta, \beta' \in E$. -/
def HasDominatedLipschitzFDeriv (ν : Measure 𝒴) (h : 𝒴 → E → F) (L₀ L₁ : 𝒴 → ℝ) : Prop :=
  (∀ β, Integrable (fun y ↦ h y β) ν) ∧
    (∀ β, AEStronglyMeasurable (fun y ↦ fderiv ℝ (h y) β) ν) ∧
    Integrable L₀ ν ∧
    Integrable L₁ ν ∧
    (∀ᵐ y ∂ν, Differentiable ℝ (h y)) ∧
    (∀ᵐ y ∂ν, ∀ β, ‖fderiv ℝ (h y) β‖ ≤ L₀ y) ∧
    (∀ᵐ y ∂ν, ∀ β β', ‖fderiv ℝ (h y) β - fderiv ℝ (h y) β'‖ ≤ L₁ y * ‖β - β'‖)

/-- Definitional equality unfolding `ProbabilityTheory.HasDominatedLipschitzFDeriv`. -/
lemma hasDominatedLipschitzFDeriv_def (ν : Measure 𝒴) (h : 𝒴 → E → F) (L₀ L₁ : 𝒴 → ℝ) :
    HasDominatedLipschitzFDeriv ν h L₀ L₁ =
      ((∀ β, Integrable (fun y ↦ h y β) ν) ∧
        (∀ β, AEStronglyMeasurable (fun y ↦ fderiv ℝ (h y) β) ν) ∧
        Integrable L₀ ν ∧
        Integrable L₁ ν ∧
        (∀ᵐ y ∂ν, Differentiable ℝ (h y)) ∧
        (∀ᵐ y ∂ν, ∀ β, ‖fderiv ℝ (h y) β‖ ≤ L₀ y) ∧
        (∀ᵐ y ∂ν, ∀ β β', ‖fderiv ℝ (h y) β - fderiv ℝ (h y) β'‖ ≤ L₁ y * ‖β - β'‖)) :=
  rfl

/-- `ProbabilityTheory.HasDominatedLipschitzFDeriv` holds for $(h, L_0, L_1)$ under $\nu$ if and
only if all slices $h(\cdot, \beta)$ are $\nu$-integrable, all derivatives $D_\beta h(\cdot, \beta)$
are $\nu$-almost everywhere strongly measurable, $L_0$ and $L_1$ are $\nu$-integrable, and
$h(y, \cdot)$ is $\nu$-almost everywhere differentiable with $\lVert D_\beta h(y, \beta)\rVert \le
L_0(y)$ and $\lVert D_\beta h(y, \beta) - D_\beta h(y, \beta')\rVert \le
L_1(y)\lVert\beta - \beta'\rVert$. -/
@[simp, grind =]
lemma hasDominatedLipschitzFDeriv_iff {ν : Measure 𝒴} {h : 𝒴 → E → F} {L₀ L₁ : 𝒴 → ℝ} :
    HasDominatedLipschitzFDeriv ν h L₀ L₁ ↔
      (∀ β, Integrable (fun y ↦ h y β) ν) ∧
        (∀ β, AEStronglyMeasurable (fun y ↦ fderiv ℝ (h y) β) ν) ∧
        Integrable L₀ ν ∧
        Integrable L₁ ν ∧
        (∀ᵐ y ∂ν, Differentiable ℝ (h y)) ∧
        (∀ᵐ y ∂ν, ∀ β, ‖fderiv ℝ (h y) β‖ ≤ L₀ y) ∧
        (∀ᵐ y ∂ν, ∀ β β', ‖fderiv ℝ (h y) β - fderiv ℝ (h y) β'‖ ≤ L₁ y * ‖β - β'‖) :=
  Iff.rfl

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then $y \mapsto h(y, \beta)$ is Bochner integrable under $\nu$ for every $\beta$. -/
lemma HasDominatedLipschitzFDeriv.integrable {ν : Measure 𝒴} {h : 𝒴 → E → F} {L₀ L₁ : 𝒴 → ℝ}
    (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β : E) :
    Integrable (fun y ↦ h y β) ν :=
  H.1 β

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then $y \mapsto h(y, \beta)$ is $\nu$-almost everywhere strongly measurable for every
$\beta$. -/
lemma HasDominatedLipschitzFDeriv.aestronglyMeasurable {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β : E) :
    AEStronglyMeasurable (fun y ↦ h y β) ν :=
  (H.integrable β).aestronglyMeasurable

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then $y \mapsto D_\beta h(y, \beta)$ is $\nu$-almost everywhere strongly measurable
for every $\beta$. -/
lemma HasDominatedLipschitzFDeriv.aestronglyMeasurable_fderiv {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) (β : E) :
    AEStronglyMeasurable (fun y ↦ fderiv ℝ (h y) β) ν :=
  H.2.1 β

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then $L_0$ is Bochner integrable under $\nu$. -/
lemma HasDominatedLipschitzFDeriv.integrable_bound {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    Integrable L₀ ν :=
  H.2.2.1

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then $L_1$ is Bochner integrable under $\nu$. -/
lemma HasDominatedLipschitzFDeriv.integrable_lipBound {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    Integrable L₁ ν :=
  H.2.2.2.1

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then $h(y, \cdot)$ is differentiable on $E$ for $\nu$-almost every $y$. -/
lemma HasDominatedLipschitzFDeriv.ae_differentiable {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    ∀ᵐ y ∂ν, Differentiable ℝ (h y) :=
  H.2.2.2.2.1

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then for $\nu$-almost every $y$ and all $\beta \in E$ one has
$\lVert D_\beta h(y, \beta)\rVert \le L_0(y)$. -/
lemma HasDominatedLipschitzFDeriv.ae_norm_fderiv_le {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    ∀ᵐ y ∂ν, ∀ β, ‖fderiv ℝ (h y) β‖ ≤ L₀ y :=
  H.2.2.2.2.2.1

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$, then for $\nu$-almost every $y$ and all $\beta, \beta' \in E$ one has
$\lVert D_\beta h(y, \beta) - D_\beta h(y, \beta')\rVert \le L_1(y)\lVert\beta - \beta'\rVert$. -/
lemma HasDominatedLipschitzFDeriv.ae_norm_fderiv_sub_le {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    ∀ᵐ y ∂ν, ∀ β β', ‖fderiv ℝ (h y) β - fderiv ℝ (h y) β'‖ ≤ L₁ y * ‖β - β'‖ :=
  H.2.2.2.2.2.2

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$ and $L_0', L_1'$ are $\nu$-integrable with $L_0 \le^{\mathrm{a.e.}} L_0'$ and
$L_1 \le^{\mathrm{a.e.}} L_1'$, then $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv`
with majorants $(L_0', L_1')$. -/
lemma HasDominatedLipschitzFDeriv.mono {ν : Measure 𝒴} {h : 𝒴 → E → F}
    {L₀ L₁ L₀' L₁' : 𝒴 → ℝ} (H : HasDominatedLipschitzFDeriv ν h L₀ L₁)
    (hL₀' : Integrable L₀' ν) (hL₁' : Integrable L₁' ν)
    (h₀ : L₀ ≤ᵐ[ν] L₀') (h₁ : L₁ ≤ᵐ[ν] L₁') :
    HasDominatedLipschitzFDeriv ν h L₀' L₁' := by
  refine ⟨H.integrable, H.aestronglyMeasurable_fderiv, hL₀', hL₁', H.ae_differentiable, ?_, ?_⟩
  · filter_upwards [H.ae_norm_fderiv_le, h₀] with y hy hy₀ β
    exact (hy β).trans hy₀
  · filter_upwards [H.ae_norm_fderiv_sub_le, h₁] with y hy hy₁ β β'
    exact (hy β β').trans (mul_le_mul_of_nonneg_right hy₁ (norm_nonneg _))

/-- If $h_1$ and $h_2$ satisfy `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with
majorants $(L_0, L_1)$ and $(M_0, M_1)$, then $(y, \beta) \mapsto h_1(y, \beta) + h_2(y, \beta)$
satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` with majorants
$(L_0 + M_0, L_1 + M_1)$. -/
lemma HasDominatedLipschitzFDeriv.add {ν : Measure 𝒴} {h₁ h₂ : 𝒴 → E → F}
    {L₀ L₁ M₀ M₁ : 𝒴 → ℝ} (H₁ : HasDominatedLipschitzFDeriv ν h₁ L₀ L₁)
    (H₂ : HasDominatedLipschitzFDeriv ν h₂ M₀ M₁) :
    HasDominatedLipschitzFDeriv ν (fun y β ↦ h₁ y β + h₂ y β)
      (fun y ↦ L₀ y + M₀ y) (fun y ↦ L₁ y + M₁ y) := by
  refine ⟨fun β ↦ (H₁.integrable β).add (H₂.integrable β), fun β ↦ ?_,
    H₁.integrable_bound.add H₂.integrable_bound,
    H₁.integrable_lipBound.add H₂.integrable_lipBound, ?_, ?_, ?_⟩
  · refine ((H₁.aestronglyMeasurable_fderiv β).add (H₂.aestronglyMeasurable_fderiv β)).congr ?_
    filter_upwards [H₁.ae_differentiable, H₂.ae_differentiable] with y hd₁ hd₂
    exact (fderiv_add (hd₁ β) (hd₂ β)).symm
  · filter_upwards [H₁.ae_differentiable, H₂.ae_differentiable] with y hd₁ hd₂ β
    exact (hd₁ β).add (hd₂ β)
  · filter_upwards [H₁.ae_differentiable, H₂.ae_differentiable, H₁.ae_norm_fderiv_le,
      H₂.ae_norm_fderiv_le] with y hd₁ hd₂ hb₁ hb₂ β
    have hf : fderiv ℝ (fun z ↦ h₁ y z + h₂ y z) β = fderiv ℝ (h₁ y) β + fderiv ℝ (h₂ y) β :=
      fderiv_add (hd₁ β) (hd₂ β)
    rw [hf]
    exact (norm_add_le _ _).trans (add_le_add (hb₁ β) (hb₂ β))
  · filter_upwards [H₁.ae_differentiable, H₂.ae_differentiable, H₁.ae_norm_fderiv_sub_le,
      H₂.ae_norm_fderiv_sub_le] with y hd₁ hd₂ hl₁ hl₂ β β'
    have hf₁ : fderiv ℝ (fun z ↦ h₁ y z + h₂ y z) β = fderiv ℝ (h₁ y) β + fderiv ℝ (h₂ y) β :=
      fderiv_add (hd₁ β) (hd₂ β)
    have hf₂ : fderiv ℝ (fun z ↦ h₁ y z + h₂ y z) β' = fderiv ℝ (h₁ y) β' + fderiv ℝ (h₂ y) β' :=
      fderiv_add (hd₁ β') (hd₂ β')
    rw [hf₁, hf₂, add_sub_add_comm]
    calc
      ‖(fderiv ℝ (h₁ y) β - fderiv ℝ (h₁ y) β') + (fderiv ℝ (h₂ y) β - fderiv ℝ (h₂ y) β')‖
        ≤ ‖fderiv ℝ (h₁ y) β - fderiv ℝ (h₁ y) β'‖ +
            ‖fderiv ℝ (h₂ y) β - fderiv ℝ (h₂ y) β'‖ := norm_add_le _ _
      _ ≤ L₁ y * ‖β - β'‖ + M₁ y * ‖β - β'‖ := add_le_add (hl₁ β β') (hl₂ β β')
      _ = (L₁ y + M₁ y) * ‖β - β'‖ := (add_mul _ _ _).symm

/-- If $h$ satisfies `ProbabilityTheory.HasDominatedLipschitzFDeriv` under $\nu$ with majorants
$(L_0, L_1)$ and $c \in \mathbb{R}$, then $(y, \beta) \mapsto c \cdot h(y, \beta)$ satisfies
`ProbabilityTheory.HasDominatedLipschitzFDeriv` with majorants $(|c|L_0, |c|L_1)$. -/
lemma HasDominatedLipschitzFDeriv.smul {ν : Measure 𝒴} {h : 𝒴 → E → F} {L₀ L₁ : 𝒴 → ℝ} (c : ℝ)
    (H : HasDominatedLipschitzFDeriv ν h L₀ L₁) :
    HasDominatedLipschitzFDeriv ν (fun y β ↦ c • h y β)
      (fun y ↦ |c| * L₀ y) (fun y ↦ |c| * L₁ y) := by
  refine ⟨fun β ↦ (H.integrable β).smul c, fun β ↦ ?_,
    H.integrable_bound.const_mul |c|, H.integrable_lipBound.const_mul |c|, ?_, ?_, ?_⟩
  · refine ((H.aestronglyMeasurable_fderiv β).const_smul c).congr ?_
    filter_upwards [H.ae_differentiable] with y hd
    exact (fderiv_const_smul (hd β) c).symm
  · filter_upwards [H.ae_differentiable] with y hd β
    exact (hd β).const_smul c
  · filter_upwards [H.ae_differentiable, H.ae_norm_fderiv_le] with y hd hb β
    have hf : fderiv ℝ (fun z ↦ c • h y z) β = c • fderiv ℝ (h y) β :=
      fderiv_const_smul (hd β) c
    rw [hf, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb β) (abs_nonneg c)
  · filter_upwards [H.ae_differentiable, H.ae_norm_fderiv_sub_le] with y hd hl β β'
    have hf₁ : fderiv ℝ (fun z ↦ c • h y z) β = c • fderiv ℝ (h y) β :=
      fderiv_const_smul (hd β) c
    have hf₂ : fderiv ℝ (fun z ↦ c • h y z) β' = c • fderiv ℝ (h y) β' :=
      fderiv_const_smul (hd β') c
    rw [hf₁, hf₂, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl β β') (abs_nonneg c)

end ProbabilityTheory

end DominatedLipschitzPredicate

section DominatedLipschitzWitnesses

open MeasureTheory

namespace ProbabilityTheory

/-- There exist a nontrivial real normed space $E$, a probability measure $\nu$ on $\mathbb{R}$,
$h : \mathbb{R} \to E \to \mathbb{R}$, and $L_0, L_1 : \mathbb{R} \to \mathbb{R}$ satisfying
`ProbabilityTheory.HasDominatedLipschitzFDeriv` such that $h(\cdot, \beta_0)$ is not $\nu$-almost
everywhere zero and $D_\beta h(y_0, \beta_1) \ne D_\beta h(y_0, \beta_2)$ for some $y_0, \beta_0,
\beta_1, \beta_2$. -/
theorem exists_nontrivial_hasDominatedLipschitzFDeriv :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : Nontrivial E)
      (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (h : ℝ → E → ℝ) (L₀ L₁ : ℝ → ℝ)
      (β₀ : E) (_ : ¬ ((fun y ↦ h y β₀) =ᵐ[ν] 0))
      (y₀ : ℝ) (β₁ β₂ : E) (_ : fderiv ℝ (h y₀) β₁ ≠ fderiv ℝ (h y₀) β₂),
      HasDominatedLipschitzFDeriv ν h L₀ L₁ := by
  have hzero_witness : ¬ ((fun y : ℝ ↦ y * Real.sin (Real.pi / 2)) =ᵐ[Measure.dirac 1] 0) := by
    intro hzero
    have hint := integral_congr_ae hzero
    simp only [Pi.zero_apply, integral_dirac, Real.sin_pi_div_two, mul_one,
      integral_zero] at hint
    exact one_ne_zero hint
  have hne_deriv : fderiv ℝ (fun β : ℝ ↦ (1 : ℝ) * Real.sin β) 0 ≠
      fderiv ℝ (fun β : ℝ ↦ (1 : ℝ) * Real.sin β) Real.pi := by
    intro heq
    have h0 : HasDerivAt (fun β : ℝ ↦ (1 : ℝ) * Real.sin β) (1 * Real.cos 0) 0 :=
      (Real.hasDerivAt_sin 0).const_mul 1
    have hpi : HasDerivAt (fun β : ℝ ↦ (1 : ℝ) * Real.sin β) (1 * Real.cos Real.pi) Real.pi :=
      (Real.hasDerivAt_sin Real.pi).const_mul 1
    have eval_eq := DFunLike.congr_fun heq 1
    rw [h0.hasFDerivAt.fderiv, hpi.hasFDerivAt.fderiv] at eval_eq
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Real.cos_zero, Real.cos_pi,
      mul_one, mul_neg] at eval_eq
    linarith
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, Measure.dirac 1, inferInstance,
    fun y β ↦ y * Real.sin β, fun y ↦ |y|, fun y ↦ |y|,
    Real.pi / 2, hzero_witness, 1, 0, Real.pi, hne_deriv, ?_⟩
  rw [hasDominatedLipschitzFDeriv_iff]
  have hderiv : ∀ y β, HasDerivAt (fun b : ℝ ↦ y * Real.sin b) (y * Real.cos β) β :=
    fun y β ↦ (Real.hasDerivAt_sin β).const_mul y
  refine ⟨fun β ↦ integrable_dirac (by simp), fun β ↦ ?_,
    integrable_dirac (by simp), integrable_dirac (by simp),
    ae_of_all _ fun y β ↦ (hderiv y β).differentiableAt,
    ae_of_all _ fun y β ↦ ?_, ae_of_all _ fun y β β' ↦ ?_⟩
  · have hcont : Continuous (fun y : ℝ ↦
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ))
          (y * Real.cos β)) := by fun_prop
    refine hcont.aestronglyMeasurable.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [(hderiv y β).hasFDerivAt.fderiv, ← ContinuousLinearMap.smulRight_id]
    rfl
  · rw [(hderiv y β).hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
      Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg y) (Real.abs_cos_le_one β)
  · rw [(hderiv y β).hasFDerivAt.fderiv, (hderiv y β').hasFDerivAt.fderiv]
    have hsub : ContinuousLinearMap.toSpanSingleton ℝ (y * Real.cos β) -
        ContinuousLinearMap.toSpanSingleton ℝ (y * Real.cos β') =
        ContinuousLinearMap.toSpanSingleton ℝ (y * Real.cos β - y * Real.cos β') := by
      ext
      simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_sub]
    have hcos_lip : |Real.cos β - Real.cos β'| ≤ ‖β - β'‖ := by
      have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ Real.differentiableAt_cos)
        (fun z _ ↦ by rw [Real.deriv_cos, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one z)
        (Set.mem_univ β') (Set.mem_univ β)
      simpa only [Real.norm_eq_abs, one_mul] using h
    rw [hsub, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hcos_lip (abs_nonneg y)

/-- On any probability space $(\mathcal{Y}, \nu)$, the quadratic integrand $(y, \beta) \mapsto
\beta^2$ fails `ProbabilityTheory.HasDominatedLipschitzFDeriv` for every pair of functions
$L_0, L_1 : \mathcal{Y} \to \mathbb{R}$. -/
theorem not_hasDominatedLipschitzFDeriv_sq {𝒴 : Type*} [MeasurableSpace 𝒴] (ν : Measure 𝒴)
    [IsProbabilityMeasure ν] (L₀ L₁ : 𝒴 → ℝ) :
    ¬ HasDominatedLipschitzFDeriv ν (fun _ (β : ℝ) ↦ β ^ 2) L₀ L₁ := by
  intro H
  obtain ⟨y, hy⟩ := (H.ae_norm_fderiv_le).exists
  let β : ℝ := max (L₀ y) 0 + 1
  have hderiv : HasDerivAt (fun b : ℝ ↦ b ^ 2) (2 * β) β := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 β
  have hnorm : |2 * β| ≤ L₀ y := by
    have hle := hy β
    rwa [hderiv.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
      Real.norm_eq_abs] at hle
  have h1 : L₀ y < 2 * β := by
    have : L₀ y ≤ max (L₀ y) 0 := le_max_left _ _
    have : 0 ≤ max (L₀ y) 0 := le_max_right _ _
    linarith
  linarith [le_abs_self (2 * β)]

/-- There exist a nontrivial real normed space $E$, a probability measure $\nu$ on $\mathbb{R}$,
$h : \mathbb{R} \to E \to \mathbb{R}$, and $L_0, L_1 : \mathbb{R} \to \mathbb{R}$ for which
`ProbabilityTheory.HasDominatedLipschitzFDeriv` does not hold. -/
theorem exists_not_hasDominatedLipschitzFDeriv :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : Nontrivial E)
      (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (h : ℝ → E → ℝ) (L₀ L₁ : ℝ → ℝ),
      ¬ HasDominatedLipschitzFDeriv ν h L₀ L₁ :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Measure.dirac 0, inferInstance,
    fun _ β ↦ β ^ 2, fun _ ↦ 1, fun _ ↦ 2,
    not_hasDominatedLipschitzFDeriv_sq (Measure.dirac 0) (fun _ ↦ 1) (fun _ ↦ 2)⟩

end ProbabilityTheory

end DominatedLipschitzWitnesses

section MomentIntegrability

open MeasureTheory

namespace ProbabilityTheory

variable {α F : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup F]

/-- On a finite measure space, if $g : \alpha \to F$ is almost everywhere strongly measurable and
$\lVert g\rVert^p$ is integrable for $p \ge 1$, then $g$ is Bochner integrable. -/
lemma integrable_of_aestronglyMeasurable_of_integrable_norm_rpow [IsFiniteMeasure ν] {g : α → F}
    {p : ℝ} (hp : 1 ≤ p) (hg : AEStronglyMeasurable g ν)
    (hgp : Integrable (fun y ↦ ‖g y‖ ^ p) ν) :
    Integrable g ν := by
  refine ((integrable_const (1 : ℝ)).add hgp).mono' hg (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.add_apply]
  by_cases hy : ‖g y‖ ≤ 1
  · have hnonneg : 0 ≤ ‖g y‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
    linarith
  · push Not at hy
    have hle : ‖g y‖ ^ (1 : ℝ) ≤ ‖g y‖ ^ p := Real.rpow_le_rpow_of_exponent_le hy.le hp
    rw [Real.rpow_one] at hle
    linarith

/-- On a finite measure space, if $g : \alpha \to F$ is almost everywhere strongly measurable and
$\lVert g\rVert^n$ is integrable for a nonzero natural exponent $n \ne 0$, then $g$ is Bochner
integrable. -/
lemma integrable_of_aestronglyMeasurable_of_integrable_norm_pow [IsFiniteMeasure ν] {g : α → F}
    {n : ℕ} (hn : n ≠ 0) (hg : AEStronglyMeasurable g ν)
    (hgn : Integrable (fun y ↦ ‖g y‖ ^ n) ν) :
    Integrable g ν := by
  have hp : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  refine integrable_of_aestronglyMeasurable_of_integrable_norm_rpow hp hg ?_
  simpa only [Real.rpow_natCast] using hgn

/-- On a finite measure space, square-integrability of a real-valued almost everywhere strongly
measurable function implies Bochner integrability. -/
lemma integrable_of_aestronglyMeasurable_of_integrable_sq [IsFiniteMeasure ν] {L : α → ℝ}
    (hL : AEStronglyMeasurable L ν) (hL2 : Integrable (fun y ↦ L y ^ 2) ν) :
    Integrable L ν := by
  refine integrable_of_aestronglyMeasurable_of_integrable_norm_pow two_ne_zero hL ?_
  simpa only [Real.norm_eq_abs, sq_abs] using hL2

/-- On a finite measure space, fourth-moment integrability of a real-valued almost everywhere
strongly measurable function implies Bochner integrability. -/
lemma integrable_of_aestronglyMeasurable_of_integrable_pow_four [IsFiniteMeasure ν] {L : α → ℝ}
    (hL : AEStronglyMeasurable L ν) (hL4 : Integrable (fun y ↦ L y ^ 4) ν) :
    Integrable L ν := by
  refine integrable_of_aestronglyMeasurable_of_integrable_norm_pow (by decide : 4 ≠ 0) hL ?_
  have habs : ∀ y, ‖L y‖ ^ 4 = L y ^ 4 := fun y ↦ by
    rw [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  simpa only [habs] using hL4

end ProbabilityTheory

end MomentIntegrability

section KernelSliceMoment

open MeasureTheory

namespace ProbabilityTheory

namespace Kernel

variable {𝒳 𝒴 F : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [NormedAddCommGroup F]

/-- For an $s$-finite measure $\mu$, a Markov kernel $\kappa$, and $p \ge 1$, if $g$ is almost
everywhere strongly measurable under $\mu \otimes_{\mathrm{m}} \kappa$ and
$(x, y) \mapsto \lVert g(x, y)\rVert^p$ is integrable under $\mu \otimes_{\mathrm{m}} \kappa$, then
$y \mapsto g(x, y)$ is Bochner integrable under $\kappa(x)$ for $\mu$-almost every $x$. -/
lemma ae_integrable_of_integrable_compProd_rpow {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] {g : 𝒳 → 𝒴 → F} {p : ℝ} (hp : 1 ≤ p)
    (hg_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ g z.1 z.2) (μ ⊗ₘ κ))
    (hgp : Integrable (fun z : 𝒳 × 𝒴 ↦ ‖g z.1 z.2‖ ^ p) (μ ⊗ₘ κ)) :
    ∀ᵐ x ∂μ, Integrable (g x) (κ x) := by
  have hslice_p : ∀ᵐ x ∂μ, Integrable (fun y ↦ ‖g x y‖ ^ p) (κ x) :=
    ((Measure.integrable_compProd_iff hgp.aestronglyMeasurable).mp hgp).1
  filter_upwards [hg_meas.ae_of_compProd, hslice_p] with x hx_meas hx_p
  exact integrable_of_aestronglyMeasurable_of_integrable_norm_rpow hp hx_meas hx_p

private lemma integrable_integral_norm_rpow_of_compProd {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {g : 𝒳 → 𝒴 → F} {p : ℝ}
    (hgp : Integrable (fun z : 𝒳 × 𝒴 ↦ ‖g z.1 z.2‖ ^ p) (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ ∫ y, ‖g x y‖ ^ p ∂(κ x)) μ := by
  have hnorm_p := ((Measure.integrable_compProd_iff hgp.aestronglyMeasurable).mp hgp).2
  refine hnorm_p.congr (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)

end Kernel

end ProbabilityTheory

end KernelSliceMoment

section KernelMomentContraction

open MeasureTheory Set

namespace ProbabilityTheory

namespace Kernel

variable {𝒳 𝒴 E F : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For any transition kernel $\kappa$, integrand $f$, state $x$, and parameter $\beta$,
$\lVert\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)\rVert \le
\int \lVert f(x, y, \beta)\rVert\,\mathrm{d}(\kappa(x))(y)$. -/
lemma norm_parametricExpectation_le (κ : Kernel 𝒳 𝒴) (f : 𝒳 → 𝒴 → E → F) (x : 𝒳) (β : E) :
    ‖κ.parametricExpectation f x β‖ ≤ ∫ y, ‖f x y β‖ ∂(κ x) :=
  norm_integral_le_integral_norm _

/-- For a Markov kernel $\kappa$ and $p \ge 1$, if $L$ is $\kappa(x)$-almost everywhere strongly
measurable, $L \ge 0$ almost everywhere under $\kappa(x)$, and $L^p$ is integrable under
$\kappa(x)$, then $(\int L\,\mathrm{d}(\kappa(x)))^p \le \int L^p\,\mathrm{d}(\kappa(x))$. -/
lemma rpow_integral_le_integral_rpow (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {x : 𝒳} {L : 𝒴 → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hL_meas : AEStronglyMeasurable L (κ x)) (hL_nonneg : 0 ≤ᵐ[κ x] L)
    (hLp : Integrable (fun y ↦ L y ^ p) (κ x)) :
    (∫ y, L y ∂(κ x)) ^ p ≤ ∫ y, L y ^ p ∂(κ x) := by
  have hL_int : Integrable L (κ x) := by
    have hnorm : Integrable (fun y ↦ ‖L y‖ ^ p) (κ x) := by
      refine hLp.congr ?_
      filter_upwards [hL_nonneg] with y hy
      rw [Real.norm_of_nonneg hy]
    exact integrable_of_aestronglyMeasurable_of_integrable_norm_rpow hp hL_meas hnorm
  exact (convexOn_rpow hp).map_integral_le
    (Real.continuous_rpow_const (zero_le_one.trans hp)).continuousOn isClosed_Ici hL_nonneg hL_int
    hLp

/-- For a Markov kernel $\kappa$ and $p \ge 1$, if $g : \mathcal{Y} \to F$ is $\kappa(x)$-almost
everywhere strongly measurable and $\lVert g\rVert^p$ is integrable under $\kappa(x)$, then
$\lVert\int g\,\mathrm{d}(\kappa(x))\rVert^p \le \int \lVert g\rVert^p\,\mathrm{d}(\kappa(x))$. -/
lemma norm_integral_rpow_le_integral_norm_rpow (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {x : 𝒳}
    {g : 𝒴 → F} {p : ℝ} (hp : 1 ≤ p) (hg_meas : AEStronglyMeasurable g (κ x))
    (hgp : Integrable (fun y ↦ ‖g y‖ ^ p) (κ x)) :
    ‖∫ y, g y ∂(κ x)‖ ^ p ≤ ∫ y, ‖g y‖ ^ p ∂(κ x) := by
  calc
    ‖∫ y, g y ∂(κ x)‖ ^ p ≤ (∫ y, ‖g y‖ ∂(κ x)) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) (zero_le_one.trans hp)
    _ ≤ ∫ y, ‖g y‖ ^ p ∂(κ x) :=
      rpow_integral_le_integral_rpow κ hp hg_meas.norm (ae_of_all _ fun _ ↦ norm_nonneg _) hgp

/-- For a Markov kernel $\kappa$, if $L : \mathcal{Y} \to \mathbb{R}$ is $\kappa(x)$-almost
everywhere strongly measurable and $L^2$ is integrable under $\kappa(x)$, then
$(\int L\,\mathrm{d}(\kappa(x)))^2 \le \int L^2\,\mathrm{d}(\kappa(x))$. -/
lemma sq_integral_le_integral_sq (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {x : 𝒳} {L : 𝒴 → ℝ}
    (hL_meas : AEStronglyMeasurable L (κ x)) (hL2 : Integrable (fun y ↦ L y ^ 2) (κ x)) :
    (∫ y, L y ∂(κ x)) ^ 2 ≤ ∫ y, L y ^ 2 ∂(κ x) := by
  have hL_int : Integrable L (κ x) :=
    integrable_of_aestronglyMeasurable_of_integrable_sq hL_meas hL2
  exact (Even.convexOn_pow (by decide : Even 2)).map_integral_le (continuous_pow 2).continuousOn
    isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hL_int hL2

/-- For a Markov kernel $\kappa$, if $L : \mathcal{Y} \to \mathbb{R}$ is $\kappa(x)$-almost
everywhere strongly measurable and $L^4$ is integrable under $\kappa(x)$, then
$(\int L\,\mathrm{d}(\kappa(x)))^4 \le \int L^4\,\mathrm{d}(\kappa(x))$. -/
lemma pow_four_integral_le_integral_pow_four (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {x : 𝒳}
    {L : 𝒴 → ℝ} (hL_meas : AEStronglyMeasurable L (κ x))
    (hL4 : Integrable (fun y ↦ L y ^ 4) (κ x)) :
    (∫ y, L y ∂(κ x)) ^ 4 ≤ ∫ y, L y ^ 4 ∂(κ x) := by
  have hL_int : Integrable L (κ x) :=
    integrable_of_aestronglyMeasurable_of_integrable_pow_four hL_meas hL4
  exact (Even.convexOn_pow (by decide : Even 4)).map_integral_le (continuous_pow 4).continuousOn
    isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hL_int hL4

/-- For a Markov kernel $\kappa$, if $g : \mathcal{Y} \to F$ is $\kappa(x)$-almost everywhere
strongly measurable and $\lVert g\rVert^2$ is integrable under $\kappa(x)$, then
$\lVert\int g\,\mathrm{d}(\kappa(x))\rVert^2 \le \int \lVert g\rVert^2\,\mathrm{d}(\kappa(x))$. -/
lemma norm_integral_sq_le_integral_norm_sq (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {x : 𝒳} {g : 𝒴 → F}
    (hg_meas : AEStronglyMeasurable g (κ x)) (hg2 : Integrable (fun y ↦ ‖g y‖ ^ 2) (κ x)) :
    ‖∫ y, g y ∂(κ x)‖ ^ 2 ≤ ∫ y, ‖g y‖ ^ 2 ∂(κ x) := by
  have h1 : ‖∫ y, g y ∂(κ x)‖ ^ 2 ≤ (∫ y, ‖g y‖ ∂(κ x)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
  exact h1.trans (sq_integral_le_integral_sq κ hg_meas.norm hg2)

/-- For a Markov kernel $\kappa$, if $g : \mathcal{Y} \to F$ is $\kappa(x)$-almost everywhere
strongly measurable and $\lVert g\rVert^4$ is integrable under $\kappa(x)$, then
$\lVert\int g\,\mathrm{d}(\kappa(x))\rVert^4 \le \int \lVert g\rVert^4\,\mathrm{d}(\kappa(x))$. -/
lemma norm_integral_pow_four_le_integral_norm_pow_four (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {x : 𝒳}
    {g : 𝒴 → F} (hg_meas : AEStronglyMeasurable g (κ x))
    (hg4 : Integrable (fun y ↦ ‖g y‖ ^ 4) (κ x)) :
    ‖∫ y, g y ∂(κ x)‖ ^ 4 ≤ ∫ y, ‖g y‖ ^ 4 ∂(κ x) := by
  have h1 : ‖∫ y, g y ∂(κ x)‖ ^ 4 ≤ (∫ y, ‖g y‖ ∂(κ x)) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 4
  exact h1.trans (pow_four_integral_le_integral_pow_four κ hg_meas.norm hg4)

/-- For a Markov kernel $\kappa$, if $y \mapsto f(x, y, \beta)$ is $\kappa(x)$-almost everywhere
strongly measurable and $y \mapsto \lVert f(x, y, \beta)\rVert^2$ is integrable under $\kappa(x)$,
then $\lVert\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)\rVert^2 \le
\int \lVert f(x, y, \beta)\rVert^2\,\mathrm{d}(\kappa(x))(y)$. -/
lemma norm_parametricExpectation_sq_le (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {f : 𝒳 → 𝒴 → E → F}
    {x : 𝒳} {β : E} (hf_meas : AEStronglyMeasurable (fun y ↦ f x y β) (κ x))
    (hf2 : Integrable (fun y ↦ ‖f x y β‖ ^ 2) (κ x)) :
    ‖κ.parametricExpectation f x β‖ ^ 2 ≤ ∫ y, ‖f x y β‖ ^ 2 ∂(κ x) :=
  norm_integral_sq_le_integral_norm_sq κ hf_meas hf2

/-- For a Markov kernel $\kappa$, if $y \mapsto f(x, y, \beta)$ is $\kappa(x)$-almost everywhere
strongly measurable and $y \mapsto \lVert f(x, y, \beta)\rVert^4$ is integrable under $\kappa(x)$,
then $\lVert\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)\rVert^4 \le
\int \lVert f(x, y, \beta)\rVert^4\,\mathrm{d}(\kappa(x))(y)$. -/
lemma norm_parametricExpectation_pow_four_le (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    {f : 𝒳 → 𝒴 → E → F} {x : 𝒳} {β : E} (hf_meas : AEStronglyMeasurable (fun y ↦ f x y β) (κ x))
    (hf4 : Integrable (fun y ↦ ‖f x y β‖ ^ 4) (κ x)) :
    ‖κ.parametricExpectation f x β‖ ^ 4 ≤ ∫ y, ‖f x y β‖ ^ 4 ∂(κ x) :=
  norm_integral_pow_four_le_integral_norm_pow_four κ hf_meas hf4

/-- For an $s$-finite measure $\mu$ and an $s$-finite transition kernel $\kappa$, if
$(x, y) \mapsto f(x, y, \beta)$ is Bochner integrable under $\mu \otimes_{\mathrm{m}} \kappa$, then
$\int (\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y))\,\mathrm{d}\mu(x) =
\int f(x, y, \beta)\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y)$. -/
lemma integral_parametricExpectation_eq_integral_compProd {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] {f : 𝒳 → 𝒴 → E → F} {β : E}
    (hf : Integrable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (μ ⊗ₘ κ)) :
    ∫ x, κ.parametricExpectation f x β ∂μ = ∫ z, f z.1 z.2 β ∂(μ ⊗ₘ κ) :=
  (Measure.integral_compProd hf).symm

private lemma ae_norm_parametricExpectation_rpow_le_of_compProd {μ : Measure 𝒳} [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {f : 𝒳 → 𝒴 → E → F} {β : E} {p : ℝ} (hp : 1 ≤ p)
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (μ ⊗ₘ κ))
    (hfp : Integrable (fun z : 𝒳 × 𝒴 ↦ ‖f z.1 z.2 β‖ ^ p) (μ ⊗ₘ κ)) :
    ∀ᵐ x ∂μ, ‖κ.parametricExpectation f x β‖ ^ p ≤ ∫ y, ‖f x y β‖ ^ p ∂(κ x) := by
  have hslice_p := ((Measure.integrable_compProd_iff hfp.aestronglyMeasurable).mp hfp).1
  have hslice_1 :=
    ae_integrable_of_integrable_compProd_rpow (g := fun x y ↦ f x y β) κ hp hf_meas hfp
  filter_upwards [hslice_1, hslice_p] with x hx1 hxp
  exact norm_integral_rpow_le_integral_norm_rpow κ hp hx1.aestronglyMeasurable hxp

/-- For an $s$-finite measure $\mu$, a Markov kernel $\kappa$, and $p \ge 1$, if
$(x, y) \mapsto f(x, y, \beta)$ is almost everywhere strongly measurable and
$(x, y) \mapsto \lVert f(x, y, \beta)\rVert^p$ is $(\mu \otimes_{\mathrm{m}} \kappa)$-integrable,
then $x \mapsto \lVert\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)\rVert^p$ is $\mu$-integrable. -/
lemma integrable_norm_parametricExpectation_rpow {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] {f : 𝒳 → 𝒴 → E → F} {β : E} {p : ℝ} (hp : 1 ≤ p)
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (μ ⊗ₘ κ))
    (hfp : Integrable (fun z : 𝒳 × 𝒴 ↦ ‖f z.1 z.2 β‖ ^ p) (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ ‖κ.parametricExpectation f x β‖ ^ p) μ := by
  have hmeas_lhs : AEStronglyMeasurable (fun x ↦ ‖κ.parametricExpectation f x β‖ ^ p) μ :=
    (Real.continuous_rpow_const (zero_le_one.trans hp)).comp_aestronglyMeasurable
      (aestronglyMeasurable_parametricExpectation κ hf_meas).norm
  refine (integrable_integral_norm_rpow_of_compProd (g := fun x y ↦ f x y β) κ hfp).mono'
    hmeas_lhs ?_
  filter_upwards [ae_norm_parametricExpectation_rpow_le_of_compProd κ hp hf_meas hfp] with x hx
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]

/-- For an $s$-finite measure $\mu$, a Markov kernel $\kappa$, and $p \ge 1$, if
$(x, y) \mapsto f(x, y, \beta)$ is almost everywhere strongly measurable and
$(x, y) \mapsto \lVert f(x, y, \beta)\rVert^p$ is integrable under
$\mu \otimes_{\mathrm{m}} \kappa$, then
$\int \lVert\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)\rVert^p\,\mathrm{d}\mu(x) \le
\int \lVert f(x, y, \beta)\rVert^p\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y)$. -/
lemma integral_norm_parametricExpectation_rpow_le {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] {f : 𝒳 → 𝒴 → E → F} {β : E} {p : ℝ} (hp : 1 ≤ p)
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (μ ⊗ₘ κ))
    (hfp : Integrable (fun z : 𝒳 × 𝒴 ↦ ‖f z.1 z.2 β‖ ^ p) (μ ⊗ₘ κ)) :
    ∫ x, ‖κ.parametricExpectation f x β‖ ^ p ∂μ ≤ ∫ z, ‖f z.1 z.2 β‖ ^ p ∂(μ ⊗ₘ κ) :=
  (integral_mono_ae (integrable_norm_parametricExpectation_rpow κ hp hf_meas hfp)
    (integrable_integral_norm_rpow_of_compProd (g := fun x y ↦ f x y β) κ hfp)
    (ae_norm_parametricExpectation_rpow_le_of_compProd κ hp hf_meas hfp)).trans_eq
    (Measure.integral_compProd hfp).symm

/-- For an $s$-finite measure $\mu$ and a Markov kernel $\kappa$, if
$(x, y) \mapsto f(x, y, \beta)$ is almost everywhere strongly measurable and
$(x, y) \mapsto \lVert f(x, y, \beta)\rVert^2$ is $(\mu \otimes_{\mathrm{m}} \kappa)$-integrable,
then $x \mapsto \lVert\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)\rVert^2$ is $\mu$-integrable. -/
lemma integrable_norm_parametricExpectation_sq {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] {f : 𝒳 → 𝒴 → E → F} {β : E}
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (μ ⊗ₘ κ))
    (hf2 : Integrable (fun z : 𝒳 × 𝒴 ↦ ‖f z.1 z.2 β‖ ^ 2) (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ ‖κ.parametricExpectation f x β‖ ^ 2) μ := by
  have h := integrable_norm_parametricExpectation_rpow κ (p := ((2 : ℕ) : ℝ)) (by norm_num)
    hf_meas (by simpa only [Real.rpow_natCast] using hf2)
  simpa only [Real.rpow_natCast] using h

/-- For an $s$-finite measure $\mu$ and a Markov kernel $\kappa$, if
$(x, y) \mapsto f(x, y, \beta)$ is almost everywhere strongly measurable and
$(x, y) \mapsto \lVert f(x, y, \beta)\rVert^2$ is integrable under
$\mu \otimes_{\mathrm{m}} \kappa$, then
$\int \lVert\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)\rVert^2\,\mathrm{d}\mu(x) \le
\int \lVert f(x, y, \beta)\rVert^2\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y)$. -/
lemma integral_norm_parametricExpectation_sq_le {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] {f : 𝒳 → 𝒴 → E → F} {β : E}
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (μ ⊗ₘ κ))
    (hf2 : Integrable (fun z : 𝒳 × 𝒴 ↦ ‖f z.1 z.2 β‖ ^ 2) (μ ⊗ₘ κ)) :
    ∫ x, ‖κ.parametricExpectation f x β‖ ^ 2 ∂μ ≤ ∫ z, ‖f z.1 z.2 β‖ ^ 2 ∂(μ ⊗ₘ κ) := by
  have h := integral_norm_parametricExpectation_rpow_le κ (p := ((2 : ℕ) : ℝ)) (by norm_num)
    hf_meas (by simpa only [Real.rpow_natCast] using hf2)
  simpa only [Real.rpow_natCast] using h

/-- For an $s$-finite measure $\mu$ and a Markov kernel $\kappa$, if
$(x, y) \mapsto f(x, y, \beta)$ is almost everywhere strongly measurable and
$(x, y) \mapsto \lVert f(x, y, \beta)\rVert^4$ is $(\mu \otimes_{\mathrm{m}} \kappa)$-integrable,
then $x \mapsto \lVert\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)\rVert^4$ is $\mu$-integrable. -/
lemma integrable_norm_parametricExpectation_pow_four {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] {f : 𝒳 → 𝒴 → E → F} {β : E}
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (μ ⊗ₘ κ))
    (hf4 : Integrable (fun z : 𝒳 × 𝒴 ↦ ‖f z.1 z.2 β‖ ^ 4) (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ ‖κ.parametricExpectation f x β‖ ^ 4) μ := by
  have h := integrable_norm_parametricExpectation_rpow κ (p := ((4 : ℕ) : ℝ)) (by norm_num)
    hf_meas (by simpa only [Real.rpow_natCast] using hf4)
  simpa only [Real.rpow_natCast] using h

/-- For an $s$-finite measure $\mu$ and a Markov kernel $\kappa$, if
$(x, y) \mapsto f(x, y, \beta)$ is almost everywhere strongly measurable and
$(x, y) \mapsto \lVert f(x, y, \beta)\rVert^4$ is integrable under
$\mu \otimes_{\mathrm{m}} \kappa$, then
$\int \lVert\int f(x, y, \beta)\,\mathrm{d}(\kappa(x))(y)\rVert^4\,\mathrm{d}\mu(x) \le
\int \lVert f(x, y, \beta)\rVert^4\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y)$. -/
lemma integral_norm_parametricExpectation_pow_four_le {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] {f : 𝒳 → 𝒴 → E → F} {β : E}
    (hf_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ f z.1 z.2 β) (μ ⊗ₘ κ))
    (hf4 : Integrable (fun z : 𝒳 × 𝒴 ↦ ‖f z.1 z.2 β‖ ^ 4) (μ ⊗ₘ κ)) :
    ∫ x, ‖κ.parametricExpectation f x β‖ ^ 4 ∂μ ≤ ∫ z, ‖f z.1 z.2 β‖ ^ 4 ∂(μ ⊗ₘ κ) := by
  have h := integral_norm_parametricExpectation_rpow_le κ (p := ((4 : ℕ) : ℝ)) (by norm_num)
    hf_meas (by simpa only [Real.rpow_natCast] using hf4)
  simpa only [Real.rpow_natCast] using h

/-- For an $s$-finite measure $\mu$ and a Markov kernel $\kappa$, if $L : \mathcal{X} \to
\mathcal{Y} \to \mathbb{R}$ is almost everywhere strongly measurable and $L^2$ is integrable under
$\mu \otimes_{\mathrm{m}} \kappa$, then
$\int (\int L(x, y)\,\mathrm{d}(\kappa(x))(y))^2\,\mathrm{d}\mu(x) \le
\int L(x, y)^2\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y)$. -/
lemma integral_sq_integral_le_integral_compProd {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] {L : 𝒳 → 𝒴 → ℝ}
    (hL_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L z.1 z.2) (μ ⊗ₘ κ))
    (hL2 : Integrable (fun z : 𝒳 × 𝒴 ↦ L z.1 z.2 ^ 2) (μ ⊗ₘ κ)) :
    ∫ x, (∫ y, L x y ∂(κ x)) ^ 2 ∂μ ≤ ∫ z, L z.1 z.2 ^ 2 ∂(μ ⊗ₘ κ) := by
  have h := integral_norm_parametricExpectation_sq_le (E := ℝ) κ (f := fun x y _ ↦ L x y)
    (β := (0 : ℝ)) hL_meas (by simpa only [Real.norm_eq_abs, sq_abs] using hL2)
  simpa only [parametricExpectation_apply, Real.norm_eq_abs, sq_abs] using h

/-- For an $s$-finite measure $\mu$ and a Markov kernel $\kappa$, if $L : \mathcal{X} \to
\mathcal{Y} \to \mathbb{R}$ is almost everywhere strongly measurable and $L^4$ is integrable under
$\mu \otimes_{\mathrm{m}} \kappa$, then
$\int (\int L(x, y)\,\mathrm{d}(\kappa(x))(y))^4\,\mathrm{d}\mu(x) \le
\int L(x, y)^4\,\mathrm{d}(\mu \otimes_{\mathrm{m}} \kappa)(x, y)$. -/
lemma integral_pow_four_integral_le_integral_compProd {μ : Measure 𝒳} [SFinite μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] {L : 𝒳 → 𝒴 → ℝ}
    (hL_meas : AEStronglyMeasurable (fun z : 𝒳 × 𝒴 ↦ L z.1 z.2) (μ ⊗ₘ κ))
    (hL4 : Integrable (fun z : 𝒳 × 𝒴 ↦ L z.1 z.2 ^ 4) (μ ⊗ₘ κ)) :
    ∫ x, (∫ y, L x y ∂(κ x)) ^ 4 ∂μ ≤ ∫ z, L z.1 z.2 ^ 4 ∂(μ ⊗ₘ κ) := by
  have habs : ∀ a : ℝ, ‖a‖ ^ 4 = a ^ 4 := fun a ↦ by
    rw [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  have h := integral_norm_parametricExpectation_pow_four_le (E := ℝ) κ
    (f := fun x y _ ↦ L x y) (β := (0 : ℝ)) hL_meas (by simpa only [habs] using hL4)
  simpa only [parametricExpectation_apply, habs] using h

end Kernel

end ProbabilityTheory

end KernelMomentContraction
