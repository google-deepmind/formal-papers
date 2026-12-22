module

public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multivariate Fokker–Planck Potential Solutions

This module formalizes the stationary multivariate Fokker–Planck operator, probability current, and
Gardiner's method of potential solutions on finite-coordinate Euclidean spaces $\iota \to
\mathbb{R}$ (built on `ProbabilityTheory.coordPartial` from
`PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth`):

1. **Fokker–Planck probability current and stationary operator**
   (`fokkerPlanckCurrent`, `fokkerPlanckOperator`): for a drift vector field
   $a : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, a diffusion covariance matrix field
   $B : (\iota \to \mathbb{R}) \to \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$, and a density
   $F : (\iota \to \mathbb{R}) \to \mathbb{R}$, the probability current is
   $J_\alpha(x) = a_\alpha(x) F(x) - \frac{1}{2} \sum_\beta \partial_\beta(B_{\alpha\beta} F)(x)$,
   and the stationary Fokker–Planck operator is
   $(\mathcal{L}^*_{a, B} F)(x) = -\sum_\alpha \partial_\alpha(a_\alpha F)(x) +
   \frac{1}{2} \sum_{\alpha, \beta} \partial_\alpha \partial_\beta (B_{\alpha\beta} F)(x)$.
2. **Divergence identity and vanishing-current stationarity**
   (`fokkerPlanckOperator_eq_neg_sum_coordPartial_current`,
   `fokkerPlanckOperator_eq_zero_of_current_eq_zero`): on any open domain $U \subseteq (\iota \to
   \mathbb{R})$ where $a_\alpha F$ and $\partial_\beta(B_{\alpha\beta} F)$ are differentiable
   along coordinate axes, the Fokker–Planck operator equals $-\sum_\alpha \partial_\alpha J_\alpha$.
   In particular, if $J_\alpha \equiv 0$ on $U$, then $(\mathcal{L}^*_{a, B} F)(x) = 0$ on $U$.
3. **Gardiner potential-solution criterion**
   (`diffusionRowDivergence`, `fokkerPlanckPotentialForce`, `SatisfiesPotentialCondition`,
   `fokkerPlanckCurrent_eq_zero_of_potentialCondition`,
   `fokkerPlanckOperator_eq_zero_of_potentialCondition`,
   `fokkerPlanckCurrent_eq_zero_of_exp_neg_potential`,
   `fokkerPlanckOperator_eq_zero_of_exp_neg_potential`,
   `fokkerPlanckPotentialForce_diagonal`):
   when $B(x)$ is invertible, the potential condition
   $\partial_\beta(\ln F)(x) = \sum_\alpha (B(x)^{-1})_{\beta\alpha}(2 a_\alpha(x) -
   \sum_\gamma \partial_\gamma B_{\alpha\gamma}(x))$ (equivalently
   $-\partial_\beta \phi(x)$ for $F = c \exp(-\phi)$ with $c > 0$) implies pointwise vanishing of
   the probability current $J_\alpha(x) = 0$, and therefore stationarity
   $(\mathcal{L}^*_{a, B} F)(x) = 0$ throughout $U$.
4. **Concreteness and sharpness witnesses**: Gaussian potential stationarity for the multivariate
   Ornstein–Uhlenbeck Fokker–Planck operator on $\mathrm{Fin}\,2 \to \mathbb{R}$ and a
   nonzero-current non-stationary witness demonstrating necessity of the potential condition.

## Main declarations

* `ProbabilityTheory.fokkerPlanckCurrent`, `ProbabilityTheory.fokkerPlanckOperator`:
  probability current vector and stationary Fokker–Planck differential operator.
* `ProbabilityTheory.diffusionRowDivergence`, `ProbabilityTheory.fokkerPlanckPotentialForce`,
  `ProbabilityTheory.SatisfiesPotentialCondition`:
  diffusion matrix divergence $\sum_\gamma \partial_\gamma B_{\alpha\gamma}$,
  potential force vector $B(x)^{-1}(2 a(x) - \nabla \cdot B(x))$, and Gardiner's potential
  condition.
* `ProbabilityTheory.fokkerPlanckOperator_eq_neg_sum_coordPartial_current`,
  `ProbabilityTheory.fokkerPlanckOperator_eq_zero_of_current_eq_zero`:
  divergence representation $-\nabla \cdot J$ and zero-current stationarity.
* `ProbabilityTheory.fokkerPlanckCurrent_eq_zero_of_potentialCondition`,
  `ProbabilityTheory.fokkerPlanckOperator_eq_zero_of_potentialCondition`,
  `ProbabilityTheory.fokkerPlanckCurrent_eq_zero_of_exp_neg_potential`,
  `ProbabilityTheory.fokkerPlanckOperator_eq_zero_of_exp_neg_potential`:
  Gardiner's potential-solution theorem on open domains.
* `ProbabilityTheory.fokkerPlanckPotentialForce_diagonal`,
  `ProbabilityTheory.fokkerPlanckCurrent_diagonal`,
  `ProbabilityTheory.fokkerPlanckOperator_diagonal`:
  explicit simplifications for diagonal diffusion matrices.
* `ProbabilityTheory.fokkerPlanckOperator_gaussian_ou_eq_zero`,
  `ProbabilityTheory.fokkerPlanckOperator_gaussian_nonzero_drift_ne_zero`:
  positive and separating negative witnesses on $\mathrm{Fin}\,2 \to \mathbb{R}$.

## References

* J. Bakosi, J. R. Ristorcelli, *A stochastic diffusion process for the Dirichlet distribution*,
  arXiv:1303.0217 (2013) (source licensed under CC BY 3.0).
-/

public section

open Set Filter Topology Matrix

namespace ProbabilityTheory

section CoordPartialCalculus

variable {ι : Type*} [DecidableEq ι]

private lemma lineDeriv_update_equiv (i : ι) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    (fun t : ℝ ↦ F (x + t • Pi.single i (1 : ℝ))) =
      fun t : ℝ ↦ F (Function.update x i (x i + t)) :=
  funext fun t ↦ congrArg F <| funext fun j ↦ by by_cases h : j = i <;> simp [h]

/-- Line differentiability along `Pi.single i 1` is equivalent to one-dimensional differentiability
along coordinate update `t ↦ F (Function.update x i t)` at `x i`. -/
lemma lineDifferentiableAt_single_iff_differentiableAt_update (i : ι) (F : (ι → ℝ) → ℝ)
    (x : ι → ℝ) :
    LineDifferentiableAt ℝ F x (Pi.single i 1) ↔
      DifferentiableAt ℝ (fun t : ℝ ↦ F (Function.update x i t)) (x i) := by
  change DifferentiableAt ℝ (fun t : ℝ ↦ F (x + t • Pi.single i (1 : ℝ))) 0 ↔ _
  rw [lineDeriv_update_equiv]
  constructor
  · intro h
    have h0 : x i - x i = 0 := sub_self (x i)
    have hsub : DifferentiableAt ℝ (fun u : ℝ ↦ u - x i) (x i) :=
      differentiableAt_id.fun_sub (differentiableAt_const (x i))
    have hcomp := DifferentiableAt.comp (x i) (h0.symm ▸ h) hsub
    have heq : ((fun t : ℝ ↦ F (Function.update x i (x i + t))) ∘ fun u : ℝ ↦ u - x i) =
        fun u : ℝ ↦ F (Function.update x i u) := by
      ext u; simp [Function.comp_apply]
    rwa [heq] at hcomp
  · intro h
    have h0 : x i + (0 : ℝ) = x i := add_zero (x i)
    have hadd : DifferentiableAt ℝ (fun t : ℝ ↦ x i + t) 0 :=
      (differentiableAt_const (x i)).fun_add differentiableAt_id
    exact DifferentiableAt.comp (f := fun t : ℝ ↦ x i + t)
      (g := fun u : ℝ ↦ F (Function.update x i u)) 0 (h0.symm ▸ h) hadd

/-- Local congruence of `coordPartial` on an open neighborhood of `x`. -/
lemma coordPartial_congr_of_eventuallyEq (i : ι) {F G : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (h : F =ᶠ[𝓝 x] G) : coordPartial i F x = coordPartial i G x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  have hcont : Tendsto (Function.update x i) (𝓝 (x i)) (𝓝 (Function.update x i (x i))) :=
    (differentiable_update_coord x i).continuous.continuousAt
  rw [Function.update_eq_self] at hcont
  have hev : (fun t : ℝ ↦ F (Function.update x i t)) =ᶠ[𝓝 (x i)]
      (fun t : ℝ ↦ G (Function.update x i t)) := hcont.eventually h
  exact hev.deriv_eq

/-- If `F` vanishes identically on an open set `U`, then `coordPartial i F x = 0` for `x ∈ U`. -/
lemma coordPartial_eq_zero_of_eqOn_zero (i : ι) {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hzero : ∀ y ∈ U, F y = 0) {x : ι → ℝ} (hx : x ∈ U) :
    coordPartial i F x = 0 := by
  have hev : F =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) hzero
  rw [coordPartial_congr_of_eventuallyEq i hev, coordPartial_const]

/-- Additivity of `coordPartial` at a point where both functions are differentiable along axis `i`.
-/
lemma coordPartial_add_at (i : ι) {F G : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF : DifferentiableAt ℝ (fun t : ℝ ↦ F (Function.update x i t)) (x i))
    (hG : DifferentiableAt ℝ (fun t : ℝ ↦ G (Function.update x i t)) (x i)) :
    coordPartial i (fun y ↦ F y + G y) x = coordPartial i F x + coordPartial i G x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  exact deriv_fun_add hF hG

/-- Subtraction rule for `coordPartial` at a point where both functions are differentiable along
axis `i`. -/
lemma coordPartial_sub_at (i : ι) {F G : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF : DifferentiableAt ℝ (fun t : ℝ ↦ F (Function.update x i t)) (x i))
    (hG : DifferentiableAt ℝ (fun t : ℝ ↦ G (Function.update x i t)) (x i)) :
    coordPartial i (fun y ↦ F y - G y) x = coordPartial i F x - coordPartial i G x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  exact deriv_fun_sub hF hG

/-- Negation rule for `coordPartial`. -/
lemma coordPartial_neg_at (i : ι) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordPartial i (fun y ↦ -F y) x = -coordPartial i F x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  exact deriv.fun_neg

/-- Constant-multiple rule for `coordPartial`. -/
lemma coordPartial_const_mul_at (i : ι) (c : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordPartial i (fun y ↦ c * F y) x = c * coordPartial i F x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  exact deriv_const_mul_field c

/-- Finite-sum rule for `coordPartial` at a point where every summand is differentiable along
axis `i`. -/
lemma coordPartial_finset_sum_at {κ : Type*} (s : Finset κ) (i : ι)
    {f : κ → (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (fun t : ℝ ↦ f k (Function.update x i t)) (x i)) :
    coordPartial i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, coordPartial i (f k) x := by
  simp_rw [coordPartial_eq_deriv_update]
  exact deriv_fun_sum hf

/-- Product rule for `coordPartial` at a point where both factors are differentiable along axis `i`.
-/
lemma coordPartial_mul_at (i : ι) {F G : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF : DifferentiableAt ℝ (fun t : ℝ ↦ F (Function.update x i t)) (x i))
    (hG : DifferentiableAt ℝ (fun t : ℝ ↦ G (Function.update x i t)) (x i)) :
    coordPartial i (fun y ↦ F y * G y) x =
      coordPartial i F x * G x + F x * coordPartial i G x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  simpa [Function.update_eq_self] using deriv_fun_mul hF hG

/-- Logarithmic derivative rule for `coordPartial` at a point where `F x ≠ 0` and `F` is
differentiable along axis `i`. -/
lemma coordPartial_log_at (i : ι) {F : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF : DifferentiableAt ℝ (fun t : ℝ ↦ F (Function.update x i t)) (x i))
    (hF_ne : F x ≠ 0) :
    coordPartial i (fun y ↦ Real.log (F y)) x = coordPartial i F x / F x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  have hne : F (Function.update x i (x i)) ≠ 0 := by simpa [Function.update_eq_self] using hF_ne
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (F (Function.update x i t)))
      (deriv (fun t : ℝ ↦ F (Function.update x i t)) (x i) / F (Function.update x i (x i)))
      (x i) := (hF.hasDerivAt).log hne
  rw [hlog.deriv, Function.update_eq_self]

/-- Chain rule for `coordPartial` applied to `c * exp (-φ y)`. -/
lemma coordPartial_const_mul_exp_neg_at (i : ι) (c : ℝ) {φ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hφ : DifferentiableAt ℝ (fun t : ℝ ↦ φ (Function.update x i t)) (x i)) :
    coordPartial i (fun y ↦ c * Real.exp (-φ y)) x =
      -(c * Real.exp (-φ x)) * coordPartial i φ x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update]
  have h1 : HasDerivAt (fun t : ℝ ↦ c * Real.exp (-φ (Function.update x i t)))
      (c * (Real.exp (-φ (Function.update x i (x i))) *
        (-deriv (fun t : ℝ ↦ φ (Function.update x i t)) (x i)))) (x i) :=
    ((hφ.hasDerivAt.neg).exp).const_mul c
  rw [h1.deriv]
  simp only [Function.update_eq_self]
  ring

end CoordPartialCalculus

section FokkerPlanckDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Probability current $J_\alpha(x) = a_\alpha(x)\,F(x) - \frac{1}{2} \sum_\beta
\partial_\beta (B_{\alpha\beta} F)(x)$ associated with a multivariate Fokker–Planck equation with
drift vector field $a$, diffusion matrix field $B$, and density $F$. -/
noncomputable def fokkerPlanckCurrent (a : (ι → ℝ) → ι → ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (α : ι) : ℝ :=
  a x α * F x -
    (1 / 2 : ℝ) * ∑ β : ι, coordPartial β (fun y ↦ B y α β * F y) x

/-- Function-level unfolding of `ProbabilityTheory.fokkerPlanckCurrent`. -/
lemma fokkerPlanckCurrent_def (a : (ι → ℝ) → ι → ℝ) (B : (ι → ℝ) → Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ) :
    fokkerPlanckCurrent a B F = fun x α ↦
      a x α * F x - (1 / 2 : ℝ) * ∑ β : ι, coordPartial β (fun y ↦ B y α β * F y) x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.fokkerPlanckCurrent`. -/
@[simp, grind =] lemma fokkerPlanckCurrent_apply (a : (ι → ℝ) → ι → ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (α : ι) :
    fokkerPlanckCurrent a B F x α =
      a x α * F x - (1 / 2 : ℝ) * ∑ β : ι, coordPartial β (fun y ↦ B y α β * F y) x := by rfl

/-- Stationary multivariate Fokker–Planck operator
$(\mathcal{L}^*_{a, B} F)(x) = -\sum_\alpha \partial_\alpha(a_\alpha F)(x) +
\frac{1}{2} \sum_{\alpha, \beta} \partial_\alpha \partial_\beta(B_{\alpha\beta} F)(x)$. -/
noncomputable def fokkerPlanckOperator (a : (ι → ℝ) → ι → ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  -(∑ α : ι, coordPartial α (fun y ↦ a y α * F y) x) +
    (1 / 2 : ℝ) * ∑ α : ι, ∑ β : ι, coordPartial α (coordPartial β (fun y ↦ B y α β * F y)) x

/-- Function-level unfolding of `ProbabilityTheory.fokkerPlanckOperator`. -/
lemma fokkerPlanckOperator_def (a : (ι → ℝ) → ι → ℝ) (B : (ι → ℝ) → Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ) :
    fokkerPlanckOperator a B F = fun x ↦
      -(∑ α : ι, coordPartial α (fun y ↦ a y α * F y) x) +
        (1 / 2 : ℝ) * ∑ α : ι, ∑ β : ι,
          coordPartial α (coordPartial β (fun y ↦ B y α β * F y)) x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.fokkerPlanckOperator`. -/
@[simp, grind =] lemma fokkerPlanckOperator_apply (a : (ι → ℝ) → ι → ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    fokkerPlanckOperator a B F x =
      -(∑ α : ι, coordPartial α (fun y ↦ a y α * F y) x) +
        (1 / 2 : ℝ) * ∑ α : ι, ∑ β : ι,
          coordPartial α (coordPartial β (fun y ↦ B y α β * F y)) x := by rfl

/-- Row-wise divergence
$(\nabla \cdot B)_\alpha(x) = \sum_\gamma \partial_\gamma B_{\alpha\gamma}(x)$ of a diffusion
matrix field $B : (\iota \to \mathbb{R}) \to \mathrm{Matrix}\,\iota\,\iota\,\mathbb{R}$. -/
noncomputable def diffusionRowDivergence (B : (ι → ℝ) → Matrix ι ι ℝ)
    (x : ι → ℝ) (α : ι) : ℝ :=
  ∑ γ : ι, coordPartial γ (fun y ↦ B y α γ) x

/-- Function-level unfolding of `ProbabilityTheory.diffusionRowDivergence`. -/
lemma diffusionRowDivergence_def (B : (ι → ℝ) → Matrix ι ι ℝ) :
    diffusionRowDivergence B = fun x α ↦ ∑ γ : ι, coordPartial γ (fun y ↦ B y α γ) x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.diffusionRowDivergence`. -/
@[simp, grind =] lemma diffusionRowDivergence_apply (B : (ι → ℝ) → Matrix ι ι ℝ)
    (x : ι → ℝ) (α : ι) :
    diffusionRowDivergence B x α = ∑ γ : ι, coordPartial γ (fun y ↦ B y α γ) x := by rfl

/-- Gardiner potential force vector
$Z_\beta(x) = \sum_\alpha (B(x)^{-1})_{\beta\alpha} \bigl(2 a_\alpha(x) - \sum_\gamma
\partial_\gamma B_{\alpha\gamma}(x)\bigr) =
\bigl(B(x)^{-1}(2 a(x) - \nabla \cdot B(x))\bigr)_\beta$.
When $B(x)$ is symmetric, $(B(x)^{-1})_{\beta\alpha} = (B(x)^{-1})_{\alpha\beta}$. -/
noncomputable def fokkerPlanckPotentialForce (a : (ι → ℝ) → ι → ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  (B x)⁻¹ *ᵥ (fun α ↦ 2 * a x α - diffusionRowDivergence B x α)

/-- Function-level unfolding of `ProbabilityTheory.fokkerPlanckPotentialForce`. -/
lemma fokkerPlanckPotentialForce_def (a : (ι → ℝ) → ι → ℝ) (B : (ι → ℝ) → Matrix ι ι ℝ) :
    fokkerPlanckPotentialForce a B = fun x ↦
      (B x)⁻¹ *ᵥ (fun α ↦ 2 * a x α - diffusionRowDivergence B x α) := by rfl

/-- Pointwise coordinate evaluation of `ProbabilityTheory.fokkerPlanckPotentialForce`. -/
@[simp, grind =] lemma fokkerPlanckPotentialForce_apply (a : (ι → ℝ) → ι → ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (β : ι) :
    fokkerPlanckPotentialForce a B x β =
      ∑ α : ι, (B x)⁻¹ β α * (2 * a x α - diffusionRowDivergence B x α) := by
  simp [fokkerPlanckPotentialForce, Matrix.mulVec, dotProduct]

/-- Gardiner's potential-solution condition on a set $U \subseteq (\iota \to \mathbb{R})$:
$\partial_\beta (\ln F)(x) = \bigl(B(x)^{-1} (2 a(x) - \nabla \cdot B(x))\bigr)_\beta$ for all
$x \in U$ and $\beta \in \iota$. -/
def SatisfiesPotentialCondition (a : (ι → ℝ) → ι → ℝ) (B : (ι → ℝ) → Matrix ι ι ℝ)
    (F : (ι → ℝ) → ℝ) (U : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ U, ∀ β : ι,
    coordPartial β (fun y ↦ Real.log (F y)) x = fokkerPlanckPotentialForce a B x β

/-- Unfolding characterization of `ProbabilityTheory.SatisfiesPotentialCondition`. -/
lemma satisfiesPotentialCondition_iff (a : (ι → ℝ) → ι → ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) (F : (ι → ℝ) → ℝ) (U : Set (ι → ℝ)) :
    SatisfiesPotentialCondition a B F U ↔
      ∀ x ∈ U, ∀ β : ι,
        coordPartial β (fun y ↦ Real.log (F y)) x = fokkerPlanckPotentialForce a B x β := by
  rfl

/-- `fokkerPlanckCurrent` vanishes when the density is identically zero. -/
theorem fokkerPlanckCurrent_zero_density (a : (ι → ℝ) → ι → ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (α : ι) :
    fokkerPlanckCurrent a B 0 x α = 0 := by
  simp [fokkerPlanckCurrent_apply]

/-- `fokkerPlanckOperator` vanishes when the density is identically zero. -/
theorem fokkerPlanckOperator_zero_density (a : (ι → ℝ) → ι → ℝ)
    (B : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) :
    fokkerPlanckOperator a B 0 x = 0 := by
  have h0 : ∀ β : ι, coordPartial β (fun _ : ι → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := fun β ↦
    funext fun y ↦ coordPartial_const β 0 y
  simp [fokkerPlanckOperator_apply, h0]

/-- Scaling the density by a constant scales `fokkerPlanckCurrent` linearly. -/
theorem fokkerPlanckCurrent_const_mul (a : (ι → ℝ) → ι → ℝ) (B : (ι → ℝ) → Matrix ι ι ℝ)
    (c : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) (α : ι) :
    fokkerPlanckCurrent a B (fun y ↦ c * F y) x α = c * fokkerPlanckCurrent a B F x α := by
  simp only [fokkerPlanckCurrent_apply]
  have hsum : ∀ β : ι, coordPartial β (fun y ↦ B y α β * (c * F y)) x =
      c * coordPartial β (fun y ↦ B y α β * F y) x := fun β ↦ by
    have heq : (fun y ↦ B y α β * (c * F y)) = fun y ↦ c * (B y α β * F y) :=
      funext fun y ↦ by ring
    rw [heq, coordPartial_const_mul_at]
  simp_rw [hsum, ← Finset.mul_sum]
  ring

/-- Scaling the density by a constant scales `fokkerPlanckOperator` linearly. -/
theorem fokkerPlanckOperator_const_mul (a : (ι → ℝ) → ι → ℝ) (B : (ι → ℝ) → Matrix ι ι ℝ)
    (c : ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    fokkerPlanckOperator a B (fun y ↦ c * F y) x = c * fokkerPlanckOperator a B F x := by
  simp only [fokkerPlanckOperator_apply]
  have h1 : ∀ α : ι, coordPartial α (fun y ↦ a y α * (c * F y)) x =
      c * coordPartial α (fun y ↦ a y α * F y) x := fun α ↦ by
    have heq : (fun y ↦ a y α * (c * F y)) = fun y ↦ c * (a y α * F y) :=
      funext fun y ↦ by ring
    rw [heq, coordPartial_const_mul_at]
  have h2 : ∀ α β : ι, coordPartial α (coordPartial β (fun y ↦ B y α β * (c * F y))) x =
      c * coordPartial α (coordPartial β (fun y ↦ B y α β * F y)) x := fun α β ↦ by
    have heq : coordPartial β (fun y ↦ B y α β * (c * F y)) =
        fun y ↦ c * coordPartial β (fun z ↦ B z α β * F z) y := funext fun y ↦ by
      have hmul : (fun z ↦ B z α β * (c * F z)) = fun z ↦ c * (B z α β * F z) :=
        funext fun z ↦ by ring
      rw [hmul, coordPartial_const_mul_at]
    rw [heq, coordPartial_const_mul_at]
  simp_rw [h1, h2, ← Finset.mul_sum]
  ring

end FokkerPlanckDefinitions

section PotentialSolutions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Divergence representation of the stationary Fokker–Planck operator:
$(\mathcal{L}^*_{a, B} F)(x) = -\sum_\alpha \partial_\alpha J_\alpha(x)$, whenever $a_\alpha F$
and $\partial_\beta(B_{\alpha\beta} F)$ are differentiable along coordinate $\alpha$ at $x$. -/
theorem fokkerPlanckOperator_eq_neg_sum_coordPartial_current
    {a : (ι → ℝ) → ι → ℝ} {B : (ι → ℝ) → Matrix ι ι ℝ} {F : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (haF : ∀ α : ι, DifferentiableAt ℝ (fun t : ℝ ↦ a (Function.update x α t) α *
      F (Function.update x α t)) (x α))
    (hBF : ∀ α β : ι, DifferentiableAt ℝ (fun t : ℝ ↦
      coordPartial β (fun y ↦ B y α β * F y) (Function.update x α t)) (x α)) :
    fokkerPlanckOperator a B F x =
      -(∑ α : ι, coordPartial α (fun y ↦ fokkerPlanckCurrent a B F y α) x) := by
  rw [fokkerPlanckOperator_apply]
  have hterm : ∀ α : ι, coordPartial α (fun y ↦ fokkerPlanckCurrent a B F y α) x =
      coordPartial α (fun y ↦ a y α * F y) x -
        (1 / 2 : ℝ) * ∑ β : ι, coordPartial α (coordPartial β (fun y ↦ B y α β * F y)) x := by
    intro α
    simp_rw [fokkerPlanckCurrent_apply]
    have hsum_diff : DifferentiableAt ℝ
        (fun t : ℝ ↦ (1 / 2 : ℝ) * ∑ β : ι,
          coordPartial β (fun y ↦ B y α β * F y) (Function.update x α t)) (x α) :=
      (DifferentiableAt.fun_sum fun β _ ↦ hBF α β).const_mul (1 / 2 : ℝ)
    rw [coordPartial_sub_at α (haF α) hsum_diff,
      coordPartial_const_mul_at α (1 / 2 : ℝ),
      coordPartial_finset_sum_at Finset.univ α (fun β _ ↦ hBF α β)]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Vanishing probability current on an open set $U$ implies pointwise vanishing of the stationary
Fokker–Planck operator on $U$. -/
theorem fokkerPlanckOperator_eq_zero_of_current_eq_zero
    {a : (ι → ℝ) → ι → ℝ} {B : (ι → ℝ) → Matrix ι ι ℝ} {F : (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hJ : ∀ y ∈ U, ∀ α : ι, fokkerPlanckCurrent a B F y α = 0)
    {x : ι → ℝ} (hx : x ∈ U)
    (haF : ∀ α : ι, DifferentiableAt ℝ (fun t : ℝ ↦ a (Function.update x α t) α *
      F (Function.update x α t)) (x α))
    (hBF : ∀ α β : ι, DifferentiableAt ℝ (fun t : ℝ ↦
      coordPartial β (fun y ↦ B y α β * F y) (Function.update x α t)) (x α)) :
    fokkerPlanckOperator a B F x = 0 := by
  rw [fokkerPlanckOperator_eq_neg_sum_coordPartial_current haF hBF]
  have hzero : ∀ α : ι, coordPartial α (fun y ↦ fokkerPlanckCurrent a B F y α) x = 0 := fun α ↦
    coordPartial_eq_zero_of_eqOn_zero α hU (fun y hy ↦ hJ y hy α) hx
  rw [Finset.sum_eq_zero (fun α _ ↦ hzero α), neg_zero]

/-- **Gardiner's potential-solution vanishing-current theorem**: if $B(x)$ is invertible
($\det B(x) \ne 0$), $F(x) \ne 0$, both $B_{\alpha\beta}$ and $F$ are differentiable along each
coordinate axis at $x$, and Gardiner's potential condition
$\partial_\beta(\ln F)(x) = \bigl(B(x)^{-1}(2 a(x) - \nabla \cdot B(x))\bigr)_\beta$ holds at $x$,
then the probability current vanishes identically at $x$: $J_\alpha(x) = 0$ for all $\alpha$. -/
theorem fokkerPlanckCurrent_eq_zero_of_potentialCondition
    {a : (ι → ℝ) → ι → ℝ} {B : (ι → ℝ) → Matrix ι ι ℝ} {F : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hB_det : (B x).det ≠ 0)
    (hF_ne : F x ≠ 0)
    (hB_diff : ∀ α β : ι, DifferentiableAt ℝ (fun t : ℝ ↦ B (Function.update x β t) α β) (x β))
    (hF_diff : ∀ β : ι, DifferentiableAt ℝ (fun t : ℝ ↦ F (Function.update x β t)) (x β))
    (hpot : ∀ β : ι, coordPartial β (fun y ↦ Real.log (F y)) x =
      fokkerPlanckPotentialForce a B x β) :
    ∀ α : ι, fokkerPlanckCurrent a B F x α = 0 := by
  have hB_unit : IsUnit (B x).det := isUnit_iff_ne_zero.mpr hB_det
  have hmul : B x * (B x)⁻¹ = 1 := Matrix.mul_nonsing_inv (B x) hB_unit
  have hlog : ∀ β : ι, coordPartial β F x = fokkerPlanckPotentialForce a B x β * F x := fun β ↦ by
    have h1 := coordPartial_log_at β (hF_diff β) hF_ne
    rw [hpot β] at h1
    exact ((eq_div_iff hF_ne).mp h1).symm
  have hB_mulVec : (B x *ᵥ fokkerPlanckPotentialForce a B x) =
      fun α ↦ 2 * a x α - diffusionRowDivergence B x α := by
    rw [fokkerPlanckPotentialForce, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  intro α
  rw [fokkerPlanckCurrent_apply]
  have hprod : ∀ β : ι, coordPartial β (fun y ↦ B y α β * F y) x =
      coordPartial β (fun y ↦ B y α β) x * F x +
        B x α β * (fokkerPlanckPotentialForce a B x β * F x) := fun β ↦ by
    rw [coordPartial_mul_at β (hB_diff α β) (hF_diff β), hlog β]
  simp_rw [hprod, Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_assoc]
  have hsum2 : ∑ β : ι, B x α β * fokkerPlanckPotentialForce a B x β * F x =
      (B x *ᵥ fokkerPlanckPotentialForce a B x) α * F x := by
    rw [← Finset.sum_mul]
    simp [Matrix.mulVec, dotProduct]
  rw [hsum2, hB_mulVec]
  simp only [diffusionRowDivergence_apply]
  ring

/-- **Gardiner's potential-solution theorem (stationary Fokker–Planck equation)**: on an open domain
$U \subseteq (\iota \to \mathbb{R})$ where $\det B(y) \ne 0$, $F(y) \ne 0$, the required partial
derivatives exist, and `SatisfiesPotentialCondition a B F U` holds, $F$ is a classical stationary
solution of the multivariate Fokker–Planck equation on $U$:
$(\mathcal{L}^*_{a, B} F)(x) = 0$ for every $x \in U$. -/
theorem fokkerPlanckOperator_eq_zero_of_potentialCondition
    {a : (ι → ℝ) → ι → ℝ} {B : (ι → ℝ) → Matrix ι ι ℝ} {F : (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hB_det : ∀ y ∈ U, (B y).det ≠ 0)
    (hF_ne : ∀ y ∈ U, F y ≠ 0)
    (hB_diff : ∀ y ∈ U, ∀ α β : ι,
      DifferentiableAt ℝ (fun t : ℝ ↦ B (Function.update y β t) α β) (y β))
    (hF_diff : ∀ y ∈ U, ∀ β : ι,
      DifferentiableAt ℝ (fun t : ℝ ↦ F (Function.update y β t)) (y β))
    (hpot : SatisfiesPotentialCondition a B F U)
    {x : ι → ℝ} (hx : x ∈ U)
    (haF : ∀ α : ι, DifferentiableAt ℝ (fun t : ℝ ↦ a (Function.update x α t) α *
      F (Function.update x α t)) (x α))
    (hBF : ∀ α β : ι, DifferentiableAt ℝ (fun t : ℝ ↦
      coordPartial β (fun y ↦ B y α β * F y) (Function.update x α t)) (x α)) :
    fokkerPlanckOperator a B F x = 0 :=
  fokkerPlanckOperator_eq_zero_of_current_eq_zero hU
    (fun y hy ↦ fokkerPlanckCurrent_eq_zero_of_potentialCondition
      (hB_det y hy) (hF_ne y hy) (hB_diff y hy) (hF_diff y hy) (hpot y hy))
    hx haF hBF

/-- Potential-form vanishing current for $F(y) = c \exp(-\phi(y))$ with $c > 0$: if $\det B(x) \ne
0$ and $-\partial_\beta \phi(x) = \bigl(B(x)^{-1}(2 a(x) - \nabla \cdot B(x))\bigr)_\beta$ for all
$\beta$, then $J_\alpha(x) = 0$ for all $\alpha$. -/
theorem fokkerPlanckCurrent_eq_zero_of_exp_neg_potential
    {a : (ι → ℝ) → ι → ℝ} {B : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → ℝ} {c : ℝ}
    (hc : 0 < c) {x : ι → ℝ}
    (hB_det : (B x).det ≠ 0)
    (hB_diff : ∀ α β : ι, DifferentiableAt ℝ (fun t : ℝ ↦ B (Function.update x β t) α β) (x β))
    (hφ_diff : ∀ β : ι, DifferentiableAt ℝ (fun t : ℝ ↦ φ (Function.update x β t)) (x β))
    (hpot : ∀ β : ι, -coordPartial β φ x = fokkerPlanckPotentialForce a B x β) :
    ∀ α : ι, fokkerPlanckCurrent a B (fun y ↦ c * Real.exp (-φ y)) x α = 0 := by
  let F : (ι → ℝ) → ℝ := fun y ↦ c * Real.exp (-φ y)
  have hF_pos : 0 < F x := mul_pos hc (Real.exp_pos _)
  have hF_diff : ∀ β : ι, DifferentiableAt ℝ
      (fun t : ℝ ↦ F (Function.update x β t)) (x β) := fun β ↦
    (((hφ_diff β).neg).exp).const_mul c
  refine fokkerPlanckCurrent_eq_zero_of_potentialCondition (F := F) hB_det hF_pos.ne' hB_diff
    hF_diff ?_
  intro β
  rw [coordPartial_log_at β (F := F) (hF_diff β) hF_pos.ne',
    coordPartial_const_mul_exp_neg_at β c (hφ_diff β)]
  have hdiv : -(c * Real.exp (-φ x)) * coordPartial β φ x / (c * Real.exp (-φ x)) =
      -coordPartial β φ x := by
    field_simp [hF_pos.ne']
  rw [hdiv, hpot β]

/-- Potential-form stationarity for $F(y) = c \exp(-\phi(y))$ ($c > 0$) on an open set $U$: if
$\det B(y) \ne 0$ and $-\partial_\beta \phi(y) = \bigl(B(y)^{-1}(2 a(y) - \nabla \cdot
B(y))\bigr)_\beta$ on $U$, then $(\mathcal{L}^*_{a, B} F)(x) = 0$ for every $x \in U$. -/
theorem fokkerPlanckOperator_eq_zero_of_exp_neg_potential
    {a : (ι → ℝ) → ι → ℝ} {B : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → ℝ} {c : ℝ}
    (hc : 0 < c) {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hB_det : ∀ y ∈ U, (B y).det ≠ 0)
    (hB_diff : ∀ y ∈ U, ∀ α β : ι,
      DifferentiableAt ℝ (fun t : ℝ ↦ B (Function.update y β t) α β) (y β))
    (hφ_diff : ∀ y ∈ U, ∀ β : ι,
      DifferentiableAt ℝ (fun t : ℝ ↦ φ (Function.update y β t)) (y β))
    (hpot : ∀ y ∈ U, ∀ β : ι, -coordPartial β φ y = fokkerPlanckPotentialForce a B y β)
    {x : ι → ℝ} (hx : x ∈ U)
    (haF : ∀ α : ι, DifferentiableAt ℝ (fun t : ℝ ↦ a (Function.update x α t) α *
      (c * Real.exp (-φ (Function.update x α t)))) (x α))
    (hBF : ∀ α β : ι, DifferentiableAt ℝ (fun t : ℝ ↦
      coordPartial β (fun y ↦ B y α β * (c * Real.exp (-φ y)))
        (Function.update x α t)) (x α)) :
    fokkerPlanckOperator a B (fun y ↦ c * Real.exp (-φ y)) x = 0 :=
  fokkerPlanckOperator_eq_zero_of_current_eq_zero hU
    (fun y hy ↦ fokkerPlanckCurrent_eq_zero_of_exp_neg_potential hc
      (hB_det y hy) (hB_diff y hy) (hφ_diff y hy) (hpot y hy))
    hx haF hBF

/-- For a diagonal diffusion matrix $B(y) = \mathrm{diag}(d(y))$, the row divergence simplifies to
$(\nabla \cdot B)_\alpha(x) = \partial_\alpha d_\alpha(x)$. -/
theorem diffusionRowDivergence_diagonal (d : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) (α : ι) :
    diffusionRowDivergence (fun y ↦ Matrix.diagonal (d y)) x α =
      coordPartial α (fun y ↦ d y α) x := by
  rw [diffusionRowDivergence_apply]
  have hdiag : coordPartial α (fun y ↦ Matrix.diagonal (d y) α α) x =
      coordPartial α (fun y ↦ d y α) x := by
    simp [Matrix.diagonal_apply_eq]
  rw [← hdiag]
  refine Finset.sum_eq_single_of_mem α (Finset.mem_univ α) ?_
  intro γ _ hγα
  have hzero : (fun y ↦ Matrix.diagonal (d y) α γ) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ Matrix.diagonal_apply_ne (d y) (Ne.symm hγα)
  rw [hzero, coordPartial_const]

/-- For a diagonal diffusion matrix $B(y) = \mathrm{diag}(d(y))$ with $d_\alpha(x) \ne 0$, the
potential force simplifies componentwise to
$\bigl(2 a_\beta(x) - \partial_\beta d_\beta(x)\bigr) / d_\beta(x)$. -/
theorem fokkerPlanckPotentialForce_diagonal (a d : (ι → ℝ) → ι → ℝ) {x : ι → ℝ}
    (hd : ∀ α : ι, d x α ≠ 0) (β : ι) :
    fokkerPlanckPotentialForce a (fun y ↦ Matrix.diagonal (d y)) x β =
      (2 * a x β - coordPartial β (fun y ↦ d y β) x) / d x β := by
  rw [fokkerPlanckPotentialForce_apply]
  have hinv : (Matrix.diagonal (d x))⁻¹ = Matrix.diagonal (fun α ↦ (d x α)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (hd i)]
    · simp [hij]
  rw [hinv]
  have hsum : ∑ α : ι, Matrix.diagonal (fun α ↦ (d x α)⁻¹) β α *
      (2 * a x α - diffusionRowDivergence (fun y ↦ Matrix.diagonal (d y)) x α) =
      (d x β)⁻¹ * (2 * a x β - diffusionRowDivergence (fun y ↦ Matrix.diagonal (d y)) x β) := by
    calc ∑ α : ι, Matrix.diagonal (fun α ↦ (d x α)⁻¹) β α *
            (2 * a x α - diffusionRowDivergence (fun y ↦ Matrix.diagonal (d y)) x α)
        = Matrix.diagonal (fun α ↦ (d x α)⁻¹) β β *
            (2 * a x β - diffusionRowDivergence (fun y ↦ Matrix.diagonal (d y)) x β) := by
          refine Finset.sum_eq_single_of_mem β (Finset.mem_univ β) ?_
          intro α _ hαβ
          rw [Matrix.diagonal_apply_ne _ (Ne.symm hαβ), zero_mul]
      _ = _ := by simp
  rw [hsum, diffusionRowDivergence_diagonal, div_eq_inv_mul]

/-- Diagonal-diffusion specialization of `fokkerPlanckCurrent`:
$J_\alpha(x) = a_\alpha(x) F(x) - \frac{1}{2} \partial_\alpha(d_\alpha F)(x)$. -/
theorem fokkerPlanckCurrent_diagonal (a d : (ι → ℝ) → ι → ℝ) (F : (ι → ℝ) → ℝ)
    (x : ι → ℝ) (α : ι) :
    fokkerPlanckCurrent a (fun y ↦ Matrix.diagonal (d y)) F x α =
      a x α * F x - (1 / 2 : ℝ) * coordPartial α (fun y ↦ d y α * F y) x := by
  rw [fokkerPlanckCurrent_apply]
  congr 2
  have hdiag : coordPartial α (fun y ↦ Matrix.diagonal (d y) α α * F y) x =
      coordPartial α (fun y ↦ d y α * F y) x := by
    simp [Matrix.diagonal_apply_eq]
  rw [← hdiag]
  refine Finset.sum_eq_single_of_mem α (Finset.mem_univ α) ?_
  intro β _ hβα
  have hzero : (fun y ↦ Matrix.diagonal (d y) α β * F y) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by rw [Matrix.diagonal_apply_ne (d y) (Ne.symm hβα), zero_mul]
  rw [hzero, coordPartial_const]

/-- Diagonal-diffusion specialization of `fokkerPlanckOperator`:
$(\mathcal{L}^*_{a, \mathrm{diag}(d)} F)(x) = -\sum_\alpha \partial_\alpha(a_\alpha F)(x) +
\frac{1}{2} \sum_\alpha \partial_\alpha^2(d_\alpha F)(x)$. -/
theorem fokkerPlanckOperator_diagonal (a d : (ι → ℝ) → ι → ℝ) (F : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    fokkerPlanckOperator a (fun y ↦ Matrix.diagonal (d y)) F x =
      -(∑ α : ι, coordPartial α (fun y ↦ a y α * F y) x) +
        (1 / 2 : ℝ) * ∑ α : ι, coordPartial α (coordPartial α (fun y ↦ d y α * F y)) x := by
  rw [fokkerPlanckOperator_apply]
  congr 2
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hdiag : coordPartial α (coordPartial α (fun y ↦ Matrix.diagonal (d y) α α * F y)) x =
      coordPartial α (coordPartial α (fun y ↦ d y α * F y)) x := by
    simp [Matrix.diagonal_apply_eq]
  rw [← hdiag]
  refine Finset.sum_eq_single_of_mem α (Finset.mem_univ α) ?_
  intro β _ hβα
  have hzero : coordPartial β (fun y ↦ Matrix.diagonal (d y) α β * F y) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by
      have h0 : (fun z ↦ Matrix.diagonal (d z) α β * F z) = fun _ ↦ (0 : ℝ) :=
        funext fun z ↦ by rw [Matrix.diagonal_apply_ne (d z) (Ne.symm hβα), zero_mul]
      rw [h0, coordPartial_const]
  rw [hzero, coordPartial_const]

end PotentialSolutions

section Witnesses

/-- Standard 2D Ornstein–Uhlenbeck Gaussian density $\exp(-(x_0^2 + x_1^2)/2)$ satisfies the
stationary Fokker–Planck equation with drift $a(x) = -x$ and diffusion matrix $B(x) = 2 I_2$. -/
theorem fokkerPlanckOperator_gaussian_ou_eq_zero (x : Fin 2 → ℝ) :
    fokkerPlanckOperator (fun y i ↦ -y i) (fun _ ↦ Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)))
      (fun y ↦ Real.exp (-((y 0 ^ 2 + y 1 ^ 2) / 2))) x = 0 := by
  let a : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y i ↦ -y i
  let d : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ _ ↦ 2
  let B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦ Matrix.diagonal (d y)
  let φ : (Fin 2 → ℝ) → ℝ := fun y ↦ (y 0 ^ 2 + y 1 ^ 2) / 2
  have hφ_diff : ∀ y : Fin 2 → ℝ, ∀ β : Fin 2,
      DifferentiableAt ℝ (fun t : ℝ ↦ φ (Function.update y β t)) (y β) := fun y β ↦ by
    fin_cases β
    · change DifferentiableAt ℝ (fun t : ℝ ↦ (t ^ 2 + y 1 ^ 2) / 2) (y 0)
      fun_prop
    · change DifferentiableAt ℝ (fun t : ℝ ↦ (y 0 ^ 2 + t ^ 2) / 2) (y 1)
      fun_prop
  have hφ_partial : ∀ y : Fin 2 → ℝ, ∀ β : Fin 2, coordPartial β φ y = y β := fun y β ↦ by
    rw [coordPartial_eq_deriv_update]
    fin_cases β
    · have h1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + y 1 ^ 2) / 2) (y 0) (y 0) := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y 0) (y 0) := by
          simpa using hasDerivAt_pow 2 (y 0)
        simpa using (hsq.add_const (y 1 ^ 2)).div_const 2
      exact h1.deriv
    · have h1 : HasDerivAt (fun t : ℝ ↦ (y 0 ^ 2 + t ^ 2) / 2) (y 1) (y 1) := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y 1) (y 1) := by
          simpa using hasDerivAt_pow 2 (y 1)
        simpa using ((hasDerivAt_const (y 1) (y 0 ^ 2)).add hsq).div_const 2
      exact h1.deriv
  have hpot : ∀ y ∈ (Set.univ : Set (Fin 2 → ℝ)), ∀ β : Fin 2,
      -coordPartial β φ y = fokkerPlanckPotentialForce a B y β := fun y _ β ↦ by
    rw [hφ_partial, fokkerPlanckPotentialForce_diagonal a d (fun _ ↦ by norm_num)]
    have hconst : coordPartial β (fun z : Fin 2 → ℝ ↦ d z β) y = 0 := coordPartial_const β 2 y
    rw [hconst]
    simp only [a, d]
    ring
  have hF_eq : (fun y : Fin 2 → ℝ ↦ Real.exp (-((y 0 ^ 2 + y 1 ^ 2) / 2))) =
      fun y ↦ (1 : ℝ) * Real.exp (-φ y) := funext fun y ↦ by simp [φ]
  rw [hF_eq]
  refine fokkerPlanckOperator_eq_zero_of_exp_neg_potential (a := a) (B := B) (φ := φ)
    zero_lt_one isOpen_univ
    (fun y _ ↦ by simp [B, d])
    (fun y _ α β ↦ differentiableAt_const (Matrix.diagonal (d y) α β))
    (fun y _ β ↦ hφ_diff y β)
    hpot (Set.mem_univ x) ?_ ?_
  · intro α
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ a (Function.update x α t) α) (x α) := by
      simp only [a, Function.update_self]
      exact differentiableAt_id.neg
    exact h1.mul (((hφ_diff x α).neg.exp).const_mul 1)
  · intro α β
    have hcp : ∀ y : Fin 2 → ℝ,
        coordPartial β (fun z ↦ B z α β * ((1 : ℝ) * Real.exp (-φ z))) y =
          B y α β * (-((1 : ℝ) * Real.exp (-φ y)) * y β) := fun y ↦ by
      have heq : (fun z ↦ B z α β * ((1 : ℝ) * Real.exp (-φ z))) =
          fun z ↦ (B y α β) * ((1 : ℝ) * Real.exp (-φ z)) := funext fun z ↦ by
        simp [B, d]
      rw [heq, coordPartial_const_mul_at, coordPartial_const_mul_exp_neg_at β 1 (hφ_diff y β),
        hφ_partial]
    simp_rw [hcp]
    have hconstB : DifferentiableAt ℝ (fun t : ℝ ↦ B (Function.update x α t) α β) (x α) :=
      differentiableAt_const (Matrix.diagonal (d x) α β)
    have hexp : DifferentiableAt ℝ
        (fun t : ℝ ↦ -((1 : ℝ) * Real.exp (-φ (Function.update x α t)))) (x α) :=
      (((hφ_diff x α).neg.exp).const_mul 1).neg
    have hcoord : DifferentiableAt ℝ (fun t : ℝ ↦ Function.update x α t β) (x α) := by
      by_cases h : β = α
      · subst h; simp only [Function.update_self]; exact differentiableAt_id
      · simp only [Function.update_of_ne h]; exact differentiableAt_const _
    exact hconstB.mul (hexp.mul hcoord)

/-- Sharpness witness: with zero drift and diffusion matrix $2 I_2$, the Gaussian density
$\exp(-(x_0^2 + x_1^2)/2)$ fails the stationary Fokker–Planck equation at $x = 0$, giving
$(\mathcal{L}^*_{0, 2I_2} F)(0) = -2 \ne 0$. -/
theorem fokkerPlanckOperator_gaussian_nonzero_drift_ne_zero :
    fokkerPlanckOperator (0 : (Fin 2 → ℝ) → Fin 2 → ℝ)
      (fun _ ↦ Matrix.diagonal (fun _ : Fin 2 ↦ (2 : ℝ)))
      (fun y ↦ Real.exp (-((y 0 ^ 2 + y 1 ^ 2) / 2))) 0 ≠ 0 := by
  rw [fokkerPlanckOperator_diagonal]
  have h1 : ∀ α : Fin 2, ∀ y : Fin 2 → ℝ,
      coordPartial α (fun z : Fin 2 → ℝ ↦ (2 : ℝ) *
        Real.exp (-((z 0 ^ 2 + z 1 ^ 2) / 2))) y =
        -2 * y α * Real.exp (-((y 0 ^ 2 + y 1 ^ 2) / 2)) := fun α y ↦ by
    rw [coordPartial_eq_deriv_update]
    fin_cases α
    · have hsq : HasDerivAt (fun t : ℝ ↦ -((t ^ 2 + y 1 ^ 2) / 2)) (-y 0) (y 0) := by
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y 0) (y 0) := by
          simpa using hasDerivAt_pow 2 (y 0)
        have h3 := ((h2.add_const (y 1 ^ 2)).div_const 2).fun_neg
        convert h3 using 1
        ring
      have hd : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * Real.exp (-((t ^ 2 + y 1 ^ 2) / 2)))
          (-2 * y 0 * Real.exp (-((y 0 ^ 2 + y 1 ^ 2) / 2))) (y 0) := by
        convert (hsq.exp).const_mul (2 : ℝ) using 1
        ring
      exact hd.deriv
    · have hsq : HasDerivAt (fun t : ℝ ↦ -((y 0 ^ 2 + t ^ 2) / 2)) (-y 1) (y 1) := by
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y 1) (y 1) := by
          simpa using hasDerivAt_pow 2 (y 1)
        have h3 := (((hasDerivAt_const (y 1) (y 0 ^ 2)).add h2).div_const 2).fun_neg
        convert h3 using 1
        ring
      have hd : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) * Real.exp (-((y 0 ^ 2 + t ^ 2) / 2)))
          (-2 * y 1 * Real.exp (-((y 0 ^ 2 + y 1 ^ 2) / 2))) (y 1) := by
        convert (hsq.exp).const_mul (2 : ℝ) using 1
        ring
      exact hd.deriv
  have h2 : ∀ α : Fin 2,
      coordPartial α (coordPartial α (fun z : Fin 2 → ℝ ↦ (2 : ℝ) *
        Real.exp (-((z 0 ^ 2 + z 1 ^ 2) / 2)))) 0 = -2 := fun α ↦ by
    have hfun : coordPartial α (fun z : Fin 2 → ℝ ↦ (2 : ℝ) *
        Real.exp (-((z 0 ^ 2 + z 1 ^ 2) / 2))) =
        fun y ↦ -2 * y α * Real.exp (-((y 0 ^ 2 + y 1 ^ 2) / 2)) := funext (h1 α)
    rw [hfun, coordPartial_eq_deriv_update]
    fin_cases α
    · have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-((t ^ 2 + (0 : ℝ) ^ 2) / 2))) 0 0 := by
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        have hsq : HasDerivAt (fun t : ℝ ↦ -((t ^ 2 + (0 : ℝ) ^ 2) / 2)) 0 0 := by
          have h3 := ((h2.add_const ((0 : ℝ) ^ 2)).div_const 2).fun_neg
          convert h3 using 1
          ring
        have h4 := hsq.exp
        convert h4 using 1
        ring
      have hd : HasDerivAt (fun t : ℝ ↦ -2 * t * Real.exp (-((t ^ 2 + (0 : ℝ) ^ 2) / 2)))
          (-2) 0 := by
        have hmul := hlin.fun_mul hexp
        convert hmul using 1
        simp
      exact hd.deriv
    · have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(((0 : ℝ) ^ 2 + t ^ 2) / 2))) 0 0 := by
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        have hsq : HasDerivAt (fun t : ℝ ↦ -(((0 : ℝ) ^ 2 + t ^ 2) / 2)) 0 0 := by
          have h3 := (((hasDerivAt_const (0 : ℝ) ((0 : ℝ) ^ 2)).add h2).div_const 2).fun_neg
          convert h3 using 1
          ring
        have h4 := hsq.exp
        convert h4 using 1
        ring
      have hd : HasDerivAt (fun t : ℝ ↦ -2 * t * Real.exp (-(((0 : ℝ) ^ 2 + t ^ 2) / 2)))
          (-2) 0 := by
        have hmul := hlin.fun_mul hexp
        convert hmul using 1
        simp
      exact hd.deriv
  have hsum0 : ∑ α : Fin 2, coordPartial α (fun y : Fin 2 → ℝ ↦
      (0 : (Fin 2 → ℝ) → Fin 2 → ℝ) y α * Real.exp (-((y 0 ^ 2 + y 1 ^ 2) / 2))) 0 = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    simp
  rw [hsum0, Fin.sum_univ_two, h2 0, h2 1]
  norm_num

end Witnesses

end ProbabilityTheory
