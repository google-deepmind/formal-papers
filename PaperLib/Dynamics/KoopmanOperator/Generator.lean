module

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Continuous-Time Flow Koopman Semigroups and Infinitesimal Generators

This module develops the continuous-time Koopman semigroup on topological flows, its infinitesimal
generator (Lie derivative) along vector fields on normed spaces, trajectory chain rules,
eigenfunction characterizations and monomial/dictionary closure, and an explicit nonlinear planar
witness:

1. **Continuous-time Koopman semigroup (`Flow.koopman`)**: for any topological flow
   `Φ : Flow ℝ X`, the pullback family `Φ.koopman t φ x₀ = φ (Φ t x₀)`, semigroup identities
   (`Flow.koopman_zero`, `Flow.koopman_add`, `Flow.koopman_comp`), pointwise algebra laws
   (`Flow.koopman_add_fun`, `Flow.koopman_smul_fun`, `Flow.koopman_mul_fun`,
   `Flow.koopman_pow_fun`), and the bundled linear operator `Flow.koopmanLinearMap`.
2. **Infinitesimal generator / Lie derivative (`ODE.koopmanGenerator`)**: the directional Fréchet
   derivative `ODE.koopmanGenerator v φ x = fderiv ℝ φ x (v x)`, linearity and Leibniz/power
   rules (`ODE.koopmanGenerator_add`, `ODE.koopmanGenerator_smul`, `ODE.koopmanGenerator_const`,
   `ODE.koopmanGenerator_mul`, `ODE.koopmanGenerator_pow`), and the Hilbert-space gradient
   inner-product identity `ODE.koopmanGenerator_eq_inner_gradient`.
3. **Generator limit and trajectory chain rules**: time-zero derivative
   `Flow.hasDerivAt_koopman_of_hasDerivAt`, specialization
   `Flow.hasDerivAt_koopman_flowOfLipschitz` to `TauCeti.flowOfLipschitz`, difference-quotient
   limit `Flow.tendsto_koopman_sub_div_zero`, and scalar/vector trajectory chain rules
   (`ODE.hasDerivWithinAt_comp_of_koopmanGenerator`, `ODE.hasDerivAt_comp_of_koopmanGenerator`,
   `ODE.hasDerivWithinAt_vec_comp_of_koopmanGenerator`,
   `ODE.IsGlobalForwardODESol.hasDerivWithinAt_comp_koopmanGenerator`).
4. **Real Koopman eigenfunctions and closure laws**: real flow eigenfunction predicate
   (`Flow.IsRealKoopmanEigenfunction`), forward and converse generator characterizations
   (`Flow.IsRealKoopmanEigenfunction.koopmanGenerator_eq`,
   `Flow.isRealKoopmanEigenfunction_of_koopmanGenerator_eq`), monomial product closure
   (`Flow.IsRealKoopmanEigenfunction.mul_pow`,
   `ODE.koopmanGenerator_mul_pow_of_koopmanGenerator_eq`), and invertible linear dictionary
   conjugation `ODE.koopmanGenerator_mulVec_eigenDict`.
5. **Concrete nonlinear planar witness**: the planar quadratic-drift field
   `ODE.nonlinearPlanarField` (`v(x₁, x₂) = (-x₁, -3x₂ + x₁²)`), its explicit global flow
   `Flow.nonlinearPlanarFlow`, real Koopman eigenfunctions `ODE.nonlinearPlanarObs₁` (eigenvalue
   `-1`), `ODE.nonlinearPlanarObs₂` (eigenvalue `-3`), and monomial product (eigenvalue `-5`),
   together with the exact 3D linear lifted generator system
   `ODE.koopmanGenerator_nonlinearPlanarDict`.

## Main declarations

- `Flow.koopman`, `Flow.koopman_def`, `Flow.koopman_apply`, `Flow.koopman_zero`,
  `Flow.koopman_add`, `Flow.koopman_comp`, `Flow.koopman_add_fun`, `Flow.koopman_smul_fun`,
  `Flow.koopmanLinearMap`, `Flow.koopman_mul_fun`, `Flow.koopman_pow_fun`.
- `ODE.koopmanGenerator`, `ODE.koopmanGenerator_def`, `ODE.koopmanGenerator_apply`,
  `ODE.koopmanGenerator_add`, `ODE.koopmanGenerator_smul`, `ODE.koopmanGenerator_const`,
  `ODE.koopmanGenerator_mul`, `ODE.koopmanGenerator_pow`,
  `ODE.koopmanGenerator_eq_inner_gradient`.
- `Flow.hasDerivAt_koopman_of_hasDerivAt`, `Flow.hasDerivAt_koopman_flowOfLipschitz`,
  `Flow.tendsto_koopman_sub_div_zero`, `ODE.hasDerivWithinAt_comp_of_koopmanGenerator`,
  `ODE.hasDerivAt_comp_of_koopmanGenerator`, `ODE.hasDerivWithinAt_vec_comp_of_koopmanGenerator`.
- `Flow.IsRealKoopmanEigenfunction`,
  `Flow.IsRealKoopmanEigenfunction.koopmanGenerator_eq`,
  `Flow.isRealKoopmanEigenfunction_of_koopmanGenerator_eq`,
  `Flow.IsRealKoopmanEigenfunction.mul_pow`,
  `ODE.koopmanGenerator_mul_pow_of_koopmanGenerator_eq`,
  `ODE.koopmanGenerator_mulVec_eigenDict`.
- `ODE.nonlinearPlanarField`, `Flow.nonlinearPlanarFlow`,
  `Flow.isRealKoopmanEigenfunction_nonlinearPlanarObs₁`,
  `Flow.isRealKoopmanEigenfunction_nonlinearPlanarObs₂`,
  `Flow.isRealKoopmanEigenfunction_nonlinearPlanarProd`,
  `ODE.koopmanGenerator_nonlinearPlanarDict`.

## References

* Yicheng Lin, Bingxian Wu, Nan Bai, Zhiyong Sun, Yunxiao Ren, et al., *Integrating
  Uncertainties for Koopman-Based Stabilization*, arXiv:2508.11533 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Function Set
open scoped InnerProductSpace Matrix NNReal Topology

/-! ### 1. Continuous-Time Koopman Operator on a Topological Flow -/

namespace Flow

section ContinuousKoopman

variable {X F : Type*} [TopologicalSpace X]

/-- The **continuous-time Koopman operator** associated with a flow `Φ : Flow ℝ X` at time
`t : ℝ`, acting on observables `φ : X → F` by pullback `(Φ.koopman t φ) x₀ = φ (Φ t x₀)`. -/
@[expose] def koopman (Φ : Flow ℝ X) (t : ℝ) (φ : X → F) : X → F :=
  Dynamics.Semigroup.koopmanOp Φ t φ

/-- Definitional unfolding of `Flow.koopman`. -/
theorem koopman_def (Φ : Flow ℝ X) (t : ℝ) (φ : X → F) :
    Φ.koopman t φ = fun x₀ ↦ φ (Φ t x₀) :=
  rfl

/-- Pointwise evaluation of `Flow.koopman`. -/
@[simp, grind =]
theorem koopman_apply (Φ : Flow ℝ X) (t : ℝ) (φ : X → F) (x₀ : X) :
    Φ.koopman t φ x₀ = φ (Φ t x₀) :=
  rfl

/-- At time `t = 0`, the Koopman operator acts as the identity on observables. -/
@[simp]
theorem koopman_zero (Φ : Flow ℝ X) (φ : X → F) : Φ.koopman 0 φ = φ :=
  Φ.isSemiflow.koopmanOp_zero φ

/-- Semigroup addition law for the continuous-time Koopman operator. -/
theorem koopman_add (Φ : Flow ℝ X) (t₁ t₂ : ℝ) (φ : X → F) :
    Φ.koopman (t₁ + t₂) φ = Φ.koopman t₁ (Φ.koopman t₂ φ) := by
  ext x₀
  simp only [koopman_apply, ← Φ.map_add, add_comm t₁ t₂]

/-- Semigroup composition law `Φ.koopman t₁ ∘ Φ.koopman t₂ = Φ.koopman (t₁ + t₂)`. -/
theorem koopman_comp (Φ : Flow ℝ X) (t₁ t₂ : ℝ) :
    Φ.koopman (F := F) t₁ ∘ Φ.koopman t₂ = Φ.koopman (t₁ + t₂) :=
  funext fun φ ↦ (Φ.koopman_add t₁ t₂ φ).symm

/-- Post-composition with an arbitrary map commutes with `Flow.koopman`. -/
theorem koopman_comp_fun {G : Type*} (Φ : Flow ℝ X) (t : ℝ) (g : F → G) (φ : X → F) :
    Φ.koopman t (g ∘ φ) = g ∘ Φ.koopman t φ :=
  rfl

/-- Additivity of `Flow.koopman t` on pointwise-additive observables. -/
@[simp]
theorem koopman_add_fun [Add F] (Φ : Flow ℝ X) (t : ℝ) (φ ψ : X → F) :
    Φ.koopman t (φ + ψ) = Φ.koopman t φ + Φ.koopman t ψ :=
  Dynamics.Semigroup.koopmanOp_add_fun Φ t φ ψ

/-- Scalar homogeneity of `Flow.koopman t` on scalar-multiplied observables. -/
@[simp]
theorem koopman_smul_fun {R : Type*} [SMul R F] (Φ : Flow ℝ X) (t : ℝ) (c : R) (φ : X → F) :
    Φ.koopman t (c • φ) = c • Φ.koopman t φ :=
  Dynamics.Semigroup.koopmanOp_smul_fun Φ t c φ

/-- The continuous-time Koopman operator at time `t : ℝ` bundled as an `R`-linear endomorphism
on `X → F`. -/
@[expose] def koopmanLinearMap (Φ : Flow ℝ X) (R : Type*) [Semiring R] [AddCommMonoid F]
    [Module R F] (t : ℝ) :
    (X → F) →ₗ[R] (X → F) :=
  Dynamics.Semigroup.koopmanLinearMap R Φ t

/-- Definitional unfolding of `Flow.koopmanLinearMap`. -/
theorem koopmanLinearMap_def (Φ : Flow ℝ X) (R : Type*) [Semiring R] [AddCommMonoid F]
    [Module R F] (t : ℝ) :
    (Φ.koopmanLinearMap R t : (X → F) → (X → F)) = Φ.koopman t :=
  rfl

/-- Pointwise evaluation of `Flow.koopmanLinearMap`. -/
@[simp, grind =]
theorem koopmanLinearMap_apply (Φ : Flow ℝ X) (R : Type*) [Semiring R] [AddCommMonoid F]
    [Module R F] (t : ℝ) (φ : X → F) (x₀ : X) :
    Φ.koopmanLinearMap R t φ x₀ = φ (Φ t x₀) :=
  rfl

/-- At `t = 0`, `Flow.koopmanLinearMap` is the identity linear map. -/
@[simp]
theorem koopmanLinearMap_zero (Φ : Flow ℝ X) (R : Type*) [Semiring R] [AddCommMonoid F]
    [Module R F] :
    Φ.koopmanLinearMap R (F := F) 0 = LinearMap.id :=
  Φ.isSemiflow.koopmanLinearMap_zero R

/-- Semigroup composition law for `Flow.koopmanLinearMap`. -/
theorem koopmanLinearMap_add (Φ : Flow ℝ X) (R : Type*) [Semiring R] [AddCommMonoid F]
    [Module R F] (t₁ t₂ : ℝ) :
    Φ.koopmanLinearMap R (F := F) (t₁ + t₂) =
      (Φ.koopmanLinearMap R t₁).comp (Φ.koopmanLinearMap R t₂) := by
  ext φ x₀
  exact congrFun (Φ.koopman_add t₁ t₂ φ) x₀

/-- Multiplicativity of `Flow.koopman t` on pointwise-multiplied observables. -/
@[simp]
theorem koopman_mul_fun [Mul F] (Φ : Flow ℝ X) (t : ℝ) (φ ψ : X → F) :
    Φ.koopman t (φ * ψ) = Φ.koopman t φ * Φ.koopman t ψ :=
  Dynamics.Semigroup.koopmanOp_mul Φ t φ ψ

/-- Compatibility of `Flow.koopman t` with natural-number powers of observables. -/
@[simp]
theorem koopman_pow_fun [Monoid F] (Φ : Flow ℝ X) (t : ℝ) (φ : X → F) (n : ℕ) :
    Φ.koopman t (φ ^ n) = Φ.koopman t φ ^ n :=
  rfl

end ContinuousKoopman

end Flow

/-! ### 2. Infinitesimal Generator / Lie Derivative along a Vector Field -/

namespace ODE

section KoopmanGenerator

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **Lie derivative** (infinitesimal Koopman generator action) of an observable `φ : E → F`
along a vector field `v : E → E` at `x : E`, defined as `fderiv ℝ φ x (v x)`. -/
@[expose] noncomputable def koopmanGenerator (v : E → E) (φ : E → F) (x : E) : F :=
  fderiv ℝ φ x (v x)

/-- Definitional unfolding of `ODE.koopmanGenerator`. -/
theorem koopmanGenerator_def (v : E → E) (φ : E → F) :
    koopmanGenerator v φ = fun x ↦ fderiv ℝ φ x (v x) :=
  rfl

/-- Pointwise evaluation of `ODE.koopmanGenerator`. -/
@[simp, grind =]
theorem koopmanGenerator_apply (v : E → E) (φ : E → F) (x : E) :
    koopmanGenerator v φ x = fderiv ℝ φ x (v x) :=
  rfl

/-- Additivity of `ODE.koopmanGenerator` on pointwise sum `φ₁ + φ₂` of differentiable
observables. -/
theorem koopmanGenerator_add {v : E → E} {φ₁ φ₂ : E → F} {x : E}
    (h₁ : DifferentiableAt ℝ φ₁ x) (h₂ : DifferentiableAt ℝ φ₂ x) :
    koopmanGenerator v (φ₁ + φ₂) x =
      koopmanGenerator v φ₁ x + koopmanGenerator v φ₂ x := by
  simp only [koopmanGenerator_apply, fderiv_add h₁ h₂, add_apply]

/-- Additivity of `ODE.koopmanGenerator` on `fun y ↦ φ₁ y + φ₂ y` for differentiable
observables. -/
theorem koopmanGenerator_fun_add {v : E → E} {φ₁ φ₂ : E → F} {x : E}
    (h₁ : DifferentiableAt ℝ φ₁ x) (h₂ : DifferentiableAt ℝ φ₂ x) :
    koopmanGenerator v (fun y ↦ φ₁ y + φ₂ y) x =
      koopmanGenerator v φ₁ x + koopmanGenerator v φ₂ x :=
  koopmanGenerator_add h₁ h₂

/-- Negation rule for `ODE.koopmanGenerator`. -/
theorem koopmanGenerator_neg (v : E → E) (φ : E → F) (x : E) :
    koopmanGenerator v (-φ) x = -koopmanGenerator v φ x := by
  simp only [koopmanGenerator_apply, fderiv_neg, neg_apply]

/-- Subtraction rule for `ODE.koopmanGenerator` on differentiable observables. -/
theorem koopmanGenerator_sub {v : E → E} {φ₁ φ₂ : E → F} {x : E}
    (h₁ : DifferentiableAt ℝ φ₁ x) (h₂ : DifferentiableAt ℝ φ₂ x) :
    koopmanGenerator v (φ₁ - φ₂) x =
      koopmanGenerator v φ₁ x - koopmanGenerator v φ₂ x := by
  simp only [koopmanGenerator_apply, fderiv_sub h₁ h₂, sub_apply]

/-- Subtraction rule for `ODE.koopmanGenerator` on `fun y ↦ φ₁ y - φ₂ y`. -/
theorem koopmanGenerator_fun_sub {v : E → E} {φ₁ φ₂ : E → F} {x : E}
    (h₁ : DifferentiableAt ℝ φ₁ x) (h₂ : DifferentiableAt ℝ φ₂ x) :
    koopmanGenerator v (fun y ↦ φ₁ y - φ₂ y) x =
      koopmanGenerator v φ₁ x - koopmanGenerator v φ₂ x :=
  koopmanGenerator_sub h₁ h₂

/-- Constant-scalar homogeneity of `ODE.koopmanGenerator` on `c • φ`. -/
theorem koopmanGenerator_smul {R : Type*} [Monoid R] [DistribMulAction R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] {v : E → E} (c : R) {φ : E → F} {x : E}
    (hφ : DifferentiableAt ℝ φ x) :
    koopmanGenerator v (c • φ) x = c • koopmanGenerator v φ x := by
  simp only [koopmanGenerator_apply, fderiv_const_smul hφ c, smul_apply]

/-- Constant-scalar homogeneity of `ODE.koopmanGenerator` on `fun y ↦ c • φ y`. -/
theorem koopmanGenerator_fun_smul {R : Type*} [Monoid R] [DistribMulAction R F]
    [SMulCommClass ℝ R F] [ContinuousConstSMul R F] {v : E → E} (c : R) {φ : E → F} {x : E}
    (hφ : DifferentiableAt ℝ φ x) :
    koopmanGenerator v (fun y ↦ c • φ y) x = c • koopmanGenerator v φ x :=
  koopmanGenerator_smul c hφ

/-- The Lie derivative of a constant observable vanishes identically. -/
theorem koopmanGenerator_const (v : E → E) (c : F) (x : E) :
    koopmanGenerator v (fun _ ↦ c) x = 0 := by
  simp only [koopmanGenerator_apply, fderiv_const_apply, zero_apply]

/-- Finite-sum linearity of `ODE.koopmanGenerator` for differentiable observables. -/
theorem koopmanGenerator_sum {ι : Type*} (s : Finset ι) {v : E → E} {φ : ι → E → F} {x : E}
    (hφ : ∀ i ∈ s, DifferentiableAt ℝ (φ i) x) :
    koopmanGenerator v (fun y ↦ ∑ i ∈ s, φ i y) x =
      ∑ i ∈ s, koopmanGenerator v (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi_diff : DifferentiableAt ℝ (φ i) x := hφ i (Finset.mem_insert_self i s)
    have hs_diff : ∀ j ∈ s, DifferentiableAt ℝ (φ j) x :=
      fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ j ∈ s, φ j y) x :=
      DifferentiableAt.fun_sum hs_diff
    simp_rw [Finset.sum_insert hi]
    rw [koopmanGenerator_fun_add hi_diff hsum_diff, ih hs_diff]

/-- Leibniz product rule for `ODE.koopmanGenerator` on commutative normed `ℝ`-algebras
(including `ℝ` and `ℂ`). -/
theorem koopmanGenerator_mul {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] {v : E → E}
    {φ₁ φ₂ : E → 𝔸} {x : E} (h₁ : DifferentiableAt ℝ φ₁ x) (h₂ : DifferentiableAt ℝ φ₂ x) :
    koopmanGenerator v (φ₁ * φ₂) x =
      φ₁ x * koopmanGenerator v φ₂ x + φ₂ x * koopmanGenerator v φ₁ x := by
  simp only [koopmanGenerator_apply, fderiv_mul h₁ h₂, add_apply, smul_apply, smul_eq_mul]

/-- Leibniz product rule for `ODE.koopmanGenerator` on `fun y ↦ φ₁ y * φ₂ y`. -/
theorem koopmanGenerator_fun_mul {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] {v : E → E}
    {φ₁ φ₂ : E → 𝔸} {x : E} (h₁ : DifferentiableAt ℝ φ₁ x) (h₂ : DifferentiableAt ℝ φ₂ x) :
    koopmanGenerator v (fun y ↦ φ₁ y * φ₂ y) x =
      φ₁ x * koopmanGenerator v φ₂ x + φ₂ x * koopmanGenerator v φ₁ x :=
  koopmanGenerator_mul h₁ h₂

/-- Power rule for `ODE.koopmanGenerator` on commutative normed `ℝ`-algebras. -/
theorem koopmanGenerator_pow {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] {v : E → E}
    {φ : E → 𝔸} {x : E} (n : ℕ) (hφ : DifferentiableAt ℝ φ x) :
    koopmanGenerator v (φ ^ n) x = (n : 𝔸) * φ x ^ (n - 1) * koopmanGenerator v φ x := by
  simp only [koopmanGenerator_apply, fderiv_pow n hφ, smul_apply, smul_eq_mul, nsmul_eq_mul]

/-- Power rule for `ODE.koopmanGenerator` on `fun y ↦ φ y ^ n`. -/
theorem koopmanGenerator_fun_pow {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] {v : E → E}
    {φ : E → 𝔸} {x : E} (n : ℕ) (hφ : DifferentiableAt ℝ φ x) :
    koopmanGenerator v (fun y ↦ φ y ^ n) x =
      (n : 𝔸) * φ x ^ (n - 1) * koopmanGenerator v φ x :=
  koopmanGenerator_pow n hφ

end KoopmanGenerator

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space, the Lie derivative of a differentiable scalar observable equals the
inner product of its gradient with the vector field. -/
theorem koopmanGenerator_eq_inner_gradient {v : H → H} {φ : H → ℝ} {x : H}
    (hφ : DifferentiableAt ℝ φ x) :
    koopmanGenerator v φ x = ⟪gradient φ x, v x⟫_ℝ := by
  rw [koopmanGenerator_apply, hφ.hasGradientAt.fderiv_apply]

end InnerProduct

end ODE

/-! ### 3. Generator Limit and Trajectory Chain Rule Theorems -/

namespace Flow

section GeneratorLimit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If the flow orbit `t ↦ Φ t x₀` has velocity `v x₀` at `t = 0` and `φ` is differentiable at
`x₀`, then `t ↦ Φ.koopman t φ x₀` has derivative `ODE.koopmanGenerator v φ x₀` at `t = 0`. -/
theorem hasDerivAt_koopman_of_hasDerivAt {Φ : Flow ℝ E} {v : E → E} {φ : E → F} {x₀ : E}
    (hΦ : HasDerivAt (fun t ↦ Φ t x₀) (v x₀) 0) (hφ : DifferentiableAt ℝ φ x₀) :
    HasDerivAt (fun t ↦ Φ.koopman t φ x₀) (ODE.koopmanGenerator v φ x₀) 0 := by
  simpa only [koopman_apply, Function.comp_def, ODE.koopmanGenerator_apply] using
    hφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hΦ (Φ.map_zero_apply x₀).symm

/-- If the flow orbit `s ↦ Φ s x₀` has velocity `v (Φ t x₀)` at time `t` and `φ` is differentiable
at `Φ t x₀`, then `s ↦ Φ.koopman s φ x₀` has derivative `ODE.koopmanGenerator v φ (Φ t x₀)` at
`t`. -/
theorem hasDerivAt_koopman_of_hasDerivAt_at {Φ : Flow ℝ E} {v : E → E} {φ : E → F} {x₀ : E}
    {t : ℝ} (hΦ : HasDerivAt (fun s ↦ Φ s x₀) (v (Φ t x₀)) t)
    (hφ : DifferentiableAt ℝ φ (Φ t x₀)) :
    HasDerivAt (fun s ↦ Φ.koopman s φ x₀) (ODE.koopmanGenerator v φ (Φ t x₀)) t := by
  simpa only [koopman_apply, Function.comp_def, ODE.koopmanGenerator_apply] using
    hφ.hasFDerivAt.comp_hasDerivAt t hΦ

/-- Specialization of `Flow.hasDerivAt_koopman_of_hasDerivAt` to the global flow
`TauCeti.flowOfLipschitz v hv` of a globally Lipschitz vector field on a Banach space. -/
theorem hasDerivAt_koopman_flowOfLipschitz [CompleteSpace E] {v : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) {φ : E → F} {x₀ : E} (hφ : DifferentiableAt ℝ φ x₀) :
    HasDerivAt (fun t ↦ (TauCeti.flowOfLipschitz v hv).koopman t φ x₀)
      (ODE.koopmanGenerator v φ x₀) 0 := by
  have hΦ : HasDerivAt (fun t ↦ TauCeti.flowOfLipschitz v hv t x₀) (v x₀) 0 := by
    simpa only [map_zero_apply] using TauCeti.hasDerivAt_flowOfLipschitz hv x₀ 0
  exact hasDerivAt_koopman_of_hasDerivAt hΦ hφ

/-- Exact difference-quotient limit characterization of the infinitesimal Koopman generator:
`t⁻¹ • (Φ.koopman t φ x₀ - φ x₀) → ODE.koopmanGenerator v φ x₀` as `t → 0` along `𝓝[≠] 0`. -/
theorem tendsto_koopman_sub_div_zero {Φ : Flow ℝ E} {v : E → E} {φ : E → F} {x₀ : E}
    (hΦ : HasDerivAt (fun t ↦ Φ t x₀) (v x₀) 0) (hφ : DifferentiableAt ℝ φ x₀) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ.koopman t φ x₀ - φ x₀)) (𝓝[≠] 0)
      (𝓝 (ODE.koopmanGenerator v φ x₀)) := by
  simpa only [zero_add, koopman_apply, map_zero_apply] using
    (hasDerivAt_koopman_of_hasDerivAt hΦ hφ).tendsto_slope_zero

end GeneratorLimit

end Flow

namespace ODE

section TrajectoryChainRule

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Trajectory chain rule (within a set `s`): along any curve `x : ℝ → E` satisfying
`HasDerivWithinAt x (v (x t)) s t`, a differentiable observable `φ` has derivative
`ODE.koopmanGenerator v φ (x t)` along `s` at `t`. -/
theorem hasDerivWithinAt_comp_of_koopmanGenerator {v : E → E} {φ : E → F} {x : ℝ → E}
    {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x (v (x t)) s t)
    (hφ : DifferentiableAt ℝ φ (x t)) :
    HasDerivWithinAt (φ ∘ x) (koopmanGenerator v φ (x t)) s t :=
  hφ.hasFDerivAt.comp_hasDerivWithinAt t hx

/-- Trajectory chain rule (unrestricted): along any curve `x : ℝ → E` satisfying
`HasDerivAt x (v (x t)) t`, a differentiable observable `φ` has derivative
`ODE.koopmanGenerator v φ (x t)` at `t`. -/
theorem hasDerivAt_comp_of_koopmanGenerator {v : E → E} {φ : E → F} {x : ℝ → E} {t : ℝ}
    (hx : HasDerivAt x (v (x t)) t) (hφ : DifferentiableAt ℝ φ (x t)) :
    HasDerivAt (φ ∘ x) (koopmanGenerator v φ (x t)) t :=
  hφ.hasFDerivAt.comp_hasDerivAt t hx

/-- Along any global forward ODE solution `ODE.IsGlobalForwardODESol v Ω x₀ x`, a differentiable
observable `φ` has forward derivative `ODE.koopmanGenerator v φ (x t)` on `Set.Ici 0`. -/
theorem IsGlobalForwardODESol.hasDerivWithinAt_comp_koopmanGenerator {v : E → E} {Ω : Set E}
    {x₀ : E} {x : ℝ → E} (hx : IsGlobalForwardODESol v Ω x₀ x) {φ : E → F}
    {t : ℝ} (ht : t ∈ Ici 0) (hφ : DifferentiableAt ℝ φ (x t)) :
    HasDerivWithinAt (φ ∘ x) (koopmanGenerator v φ (x t)) (Ici 0) t :=
  hasDerivWithinAt_comp_of_koopmanGenerator (hx.hasDerivWithinAt ht) hφ

/-- Vector-valued observable trajectory chain rule: for `Ψ : E → Fin N → ℝ` componentwise
differentiable at `x t`, `Ψ ∘ x` has derivative
`fun i ↦ koopmanGenerator v (fun y ↦ Ψ y i) (x t)` within `s` at `t`. -/
theorem hasDerivWithinAt_vec_comp_of_koopmanGenerator {N : ℕ} {v : E → E} {Ψ : E → Fin N → ℝ}
    {x : ℝ → E} {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x (v (x t)) s t)
    (hΨ : ∀ i, DifferentiableAt ℝ (fun y ↦ Ψ y i) (x t)) :
    HasDerivWithinAt (Ψ ∘ x) (fun i ↦ koopmanGenerator v (fun y ↦ Ψ y i) (x t)) s t := by
  rw [hasDerivWithinAt_pi]
  intro i
  exact hasDerivWithinAt_comp_of_koopmanGenerator hx (hΨ i)

/-- Euclidean-space observable trajectory chain rule: for `Ψ : E → EuclideanSpace ℝ (Fin N)`
componentwise differentiable at `x t`, `Ψ ∘ x` has derivative
`(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm` applied to
`fun i ↦ koopmanGenerator v (fun y ↦ Ψ y i) (x t)` within `s` at `t`. -/
theorem hasDerivWithinAt_euclidean_comp_of_koopmanGenerator {N : ℕ} {v : E → E}
    {Ψ : E → EuclideanSpace ℝ (Fin N)} {x : ℝ → E} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (v (x t)) s t)
    (hΨ : ∀ i, DifferentiableAt ℝ (fun y ↦ Ψ y i) (x t)) :
    HasDerivWithinAt (Ψ ∘ x)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
        (fun i ↦ koopmanGenerator v (fun y ↦ Ψ y i) (x t))) s t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)
  have hpi : HasDerivWithinAt (fun y ↦ e (Ψ (x y)))
      (fun i ↦ koopmanGenerator v (fun y ↦ Ψ y i) (x t)) s t :=
    hasDerivWithinAt_vec_comp_of_koopmanGenerator hx hΨ
  have hcomp :=
    (e.symm : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N)).hasFDerivAt.comp_hasDerivWithinAt
      t hpi
  exact hcomp.congr (fun y _ ↦ e.symm_apply_apply (Ψ (x y))) (e.symm_apply_apply (Ψ (x t)))

end TrajectoryChainRule

end ODE

/-! ### 4. Koopman Eigenfunctions, Generator Equivalence, and Product Closure -/

namespace Flow

section Eigenfunctions

variable {X : Type*} [TopologicalSpace X]

/-- A real-valued observable `φ : X → ℝ` is a **real Koopman eigenfunction** of the flow
`Φ : Flow ℝ X` with eigenvalue `lam : ℝ` if `Φ.koopman t φ x = Real.exp (lam * t) * φ x` for all
`t : ℝ` and `x : X`. -/
@[expose] def IsRealKoopmanEigenfunction (Φ : Flow ℝ X) (φ : X → ℝ) (lam : ℝ) : Prop :=
  ∀ t x, Φ.koopman t φ x = Real.exp (lam * t) * φ x

/-- Definitional unfolding of `Flow.IsRealKoopmanEigenfunction`. -/
theorem isRealKoopmanEigenfunction_def (Φ : Flow ℝ X) (φ : X → ℝ) (lam : ℝ) :
    Φ.IsRealKoopmanEigenfunction φ lam =
      (∀ t x, Φ.koopman t φ x = Real.exp (lam * t) * φ x) :=
  rfl

/-- Characterization of `Flow.IsRealKoopmanEigenfunction`. -/
@[simp, grind =]
theorem isRealKoopmanEigenfunction_iff {Φ : Flow ℝ X} {φ : X → ℝ} {lam : ℝ} :
    Φ.IsRealKoopmanEigenfunction φ lam ↔
      ∀ t x, Φ.koopman t φ x = Real.exp (lam * t) * φ x :=
  Iff.rfl

/-- Monomial product closure for real Koopman eigenfunctions: if `φ₁, φ₂` have eigenvalues
`lam₁, lam₂`, then `fun x ↦ φ₁ x ^ k₁ * φ₂ x ^ k₂` has eigenvalue `k₁ * lam₁ + k₂ * lam₂`. -/
theorem IsRealKoopmanEigenfunction.mul_pow {Φ : Flow ℝ X} {φ₁ φ₂ : X → ℝ} {lam₁ lam₂ : ℝ}
    (h₁ : Φ.IsRealKoopmanEigenfunction φ₁ lam₁) (h₂ : Φ.IsRealKoopmanEigenfunction φ₂ lam₂)
    (k₁ k₂ : ℕ) :
    Φ.IsRealKoopmanEigenfunction (fun x ↦ φ₁ x ^ k₁ * φ₂ x ^ k₂)
      ((k₁ : ℝ) * lam₁ + (k₂ : ℝ) * lam₂) := by
  intro t x
  have h₁' := h₁ t x
  have h₂' := h₂ t x
  have hexp₁ : Real.exp (lam₁ * t) ^ k₁ = Real.exp ((k₁ : ℝ) * (lam₁ * t)) :=
    (Real.exp_natCast_mul k₁ (lam₁ * t)).symm
  have hexp₂ : Real.exp (lam₂ * t) ^ k₂ = Real.exp ((k₂ : ℝ) * (lam₂ * t)) :=
    (Real.exp_natCast_mul k₂ (lam₂ * t)).symm
  simp only [koopman_apply] at h₁' h₂' ⊢
  rw [h₁', h₂', _root_.mul_pow, _root_.mul_pow, hexp₁, hexp₂]
  calc
    Real.exp ((k₁ : ℝ) * (lam₁ * t)) * φ₁ x ^ k₁ *
        (Real.exp ((k₂ : ℝ) * (lam₂ * t)) * φ₂ x ^ k₂)
      = (Real.exp ((k₁ : ℝ) * (lam₁ * t)) * Real.exp ((k₂ : ℝ) * (lam₂ * t))) *
          (φ₁ x ^ k₁ * φ₂ x ^ k₂) := by ring
    _ = Real.exp (((k₁ : ℝ) * lam₁ + (k₂ : ℝ) * lam₂) * t) * (φ₁ x ^ k₁ * φ₂ x ^ k₂) := by
      rw [← Real.exp_add]
      congr 2
      ring

end Eigenfunctions

section EigenfunctionGenerator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every differentiable real Koopman eigenfunction of `Φ` satisfies the generator eigenvalue
equation `ODE.koopmanGenerator v φ x = lam * φ x`. -/
theorem IsRealKoopmanEigenfunction.koopmanGenerator_eq {Φ : Flow ℝ E} {v : E → E} {φ : E → ℝ}
    {lam : ℝ} {x : E} (h : Φ.IsRealKoopmanEigenfunction φ lam)
    (hΦ : HasDerivAt (fun t ↦ Φ t x) (v x) 0) (hφ : DifferentiableAt ℝ φ x) :
    ODE.koopmanGenerator v φ x = lam * φ x := by
  have hd_koop : HasDerivAt (fun t ↦ Φ.koopman t φ x) (ODE.koopmanGenerator v φ x) 0 :=
    hasDerivAt_koopman_of_hasDerivAt hΦ hφ
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t) * φ x) (lam * φ x) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).const_mul lam).exp.mul_const (φ x)
    simpa only [id_eq, mul_zero, Real.exp_zero, mul_one, one_mul] using h0
  exact hd_koop.unique (hd_exp.congr_of_eventuallyEq (.of_forall fun t ↦ h t x))

/-- Converse generator characterization for real Koopman eigenfunctions: if every orbit of `Φ`
solves `v` and `φ` satisfies `ODE.koopmanGenerator v φ x = lam * φ x` everywhere, then `φ` is a
real Koopman eigenfunction with eigenvalue `lam`. -/
theorem isRealKoopmanEigenfunction_of_koopmanGenerator_eq {Φ : Flow ℝ E} {v : E → E} {φ : E → ℝ}
    {lam : ℝ} (hΦ : ∀ t x, HasDerivAt (fun s ↦ Φ s x) (v (Φ t x)) t)
    (hφ : ∀ x, DifferentiableAt ℝ φ x ∧ ODE.koopmanGenerator v φ x = lam * φ x) :
    Φ.IsRealKoopmanEigenfunction φ lam := by
  intro t x
  let y : ℝ → ℝ := fun s ↦ Φ.koopman s φ x
  let z : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * y s
  have hy_deriv : ∀ s : ℝ, HasDerivAt y (lam * y s) s := fun s ↦ by
    have hs := hasDerivAt_koopman_of_hasDerivAt_at (hΦ s x) (hφ (Φ s x)).1
    rwa [(hφ (Φ s x)).2] at hs
  have hz_deriv : ∀ s : ℝ, HasDerivAt z 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-lam * u))
        ((-lam) * Real.exp (-lam * s)) s := by
      simpa only [id_eq, mul_one, mul_comm] using
        ((hasDerivAt_id s).const_mul (-lam)).exp
    convert hexp.mul (hy_deriv s) using 1
    ring
  have hz_const : z t = z 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hz_deriv s).differentiableAt)
      (fun s ↦ (hz_deriv s).deriv) t 0
  have hz0 : z 0 = φ x := by
    simp [z, y]
  calc
    Φ.koopman t φ x = y t := rfl
    _ = Real.exp (lam * t) * z t := by
      dsimp only [z]
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ = Real.exp (lam * t) * φ x := by rw [hz_const, hz0]

end EigenfunctionGenerator

end Flow

namespace ODE

section GeneratorEigenClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma koopmanGenerator_pow_of_koopmanGenerator_eq {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {v : E → E} {φ : E → 𝕜} {lam : 𝕜} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (h : koopmanGenerator v φ x = lam * φ x) (k : ℕ) :
    koopmanGenerator v (fun y ↦ φ y ^ k) x = ((k : 𝕜) * lam) * φ x ^ k := by
  rw [koopmanGenerator_fun_pow k hφ, h]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_one_sub_one, pow_succ]
    ring

/-- Monomial product closure at the infinitesimal generator level: if `φ₁` and `φ₂` are
generator eigenfunctions of `v` at `x` with eigenvalues `lam₁, lam₂`, then `φ₁ ^ k₁ * φ₂ ^ k₂`
satisfies `koopmanGenerator v (fun y ↦ φ₁ y ^ k₁ * φ₂ y ^ k₂) x` equal to
`((k₁ : 𝕜) * lam₁ + (k₂ : 𝕜) * lam₂) * (φ₁ x ^ k₁ * φ₂ x ^ k₂)`. -/
theorem koopmanGenerator_mul_pow_of_koopmanGenerator_eq {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {v : E → E} {φ₁ φ₂ : E → 𝕜} {lam₁ lam₂ : 𝕜} {x : E}
    (hφ₁ : DifferentiableAt ℝ φ₁ x) (h₁ : koopmanGenerator v φ₁ x = lam₁ * φ₁ x)
    (hφ₂ : DifferentiableAt ℝ φ₂ x) (h₂ : koopmanGenerator v φ₂ x = lam₂ * φ₂ x)
    (k₁ k₂ : ℕ) :
    koopmanGenerator v (fun y ↦ φ₁ y ^ k₁ * φ₂ y ^ k₂) x =
      ((k₁ : 𝕜) * lam₁ + (k₂ : 𝕜) * lam₂) * (φ₁ x ^ k₁ * φ₂ x ^ k₂) := by
  have h1k : DifferentiableAt ℝ (fun y ↦ φ₁ y ^ k₁) x := hφ₁.pow k₁
  have h2k : DifferentiableAt ℝ (fun y ↦ φ₂ y ^ k₂) x := hφ₂.pow k₂
  rw [koopmanGenerator_fun_mul h1k h2k, koopmanGenerator_pow_of_koopmanGenerator_eq hφ₁ h₁ k₁,
    koopmanGenerator_pow_of_koopmanGenerator_eq hφ₂ h₂ k₂]
  ring

/-- Linear transformation of an eigenfunction dictionary: if `Φvec : E → Fin N → ℝ` consists of
generator eigenfunctions of `v` with eigenvalues `lam i` at `x` and `T` is an invertible `N × N`
real matrix, then `Ψ y := T *ᵥ Φvec y` satisfies `koopmanGenerator v (fun y ↦ Ψ y i) x =
((T * Matrix.diagonal lam * T⁻¹) *ᵥ Ψ x) i`. -/
theorem koopmanGenerator_mulVec_eigenDict {N : ℕ} {v : E → E} {Φvec : E → Fin N → ℝ}
    {lam : Fin N → ℝ} {x : E}
    (hΦ : ∀ i, DifferentiableAt ℝ (fun y ↦ Φvec y i) x ∧
      koopmanGenerator v (fun y ↦ Φvec y i) x = lam i * Φvec x i)
    {T : Matrix (Fin N) (Fin N) ℝ} (hT : IsUnit T) :
    ∀ i, koopmanGenerator v (fun y ↦ (T *ᵥ Φvec y) i) x =
      ((T * Matrix.diagonal lam * T⁻¹) *ᵥ (T *ᵥ Φvec x)) i := by
  intro i
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      DifferentiableAt ℝ (fun y ↦ T i j * Φvec y j) x :=
    fun j _ ↦ (hΦ j).1.const_mul (T i j)
  have hsum : koopmanGenerator v (fun y ↦ (T *ᵥ Φvec y) i) x =
      ∑ j : Fin N, T i j * (lam j * Φvec x j) := by
    simp_rw [Matrix.mulVec, dotProduct]
    rw [koopmanGenerator_sum Finset.univ hterm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsmul := koopmanGenerator_fun_smul (v := v) (T i j) (hΦ j).1
    simp only [smul_eq_mul] at hsmul
    rw [hsmul, (hΦ j).2]
  have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hmat : ((T * Matrix.diagonal lam * T⁻¹) *ᵥ (T *ᵥ Φvec x)) i =
      (T *ᵥ (fun j ↦ lam j * Φvec x j)) i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul T hT_det,
      Matrix.mul_one, ← Matrix.mulVec_mulVec]
    congr 1
    funext j
    exact Matrix.mulVec_diagonal lam (Φvec x) j
  rw [hsum, hmat]
  rfl

end GeneratorEigenClosure

end ODE

/-! ### 5. Concrete Nonlinear Planar Koopman Witness -/

namespace ODE

section PlanarWitness

/-- Nonlinear planar vector field `v(x₁, x₂) = (-x₁, -3x₂ + x₁²)`. -/
@[expose] def nonlinearPlanarField (x : ℝ × ℝ) : ℝ × ℝ :=
  (-x.1, -3 * x.2 + x.1 ^ 2)

/-- Definitional unfolding of `ODE.nonlinearPlanarField`. -/
theorem nonlinearPlanarField_def (x : ℝ × ℝ) :
    nonlinearPlanarField x = (-x.1, -3 * x.2 + x.1 ^ 2) :=
  rfl

/-- Pointwise evaluation of `ODE.nonlinearPlanarField`. -/
@[simp, grind =]
theorem nonlinearPlanarField_apply (x : ℝ × ℝ) :
    nonlinearPlanarField x = (-x.1, -3 * x.2 + x.1 ^ 2) :=
  rfl

/-- First scalar Koopman eigenobservable `φ₁(x₁, x₂) = x₁` of `ODE.nonlinearPlanarField`
(eigenvalue `-1`). -/
@[expose] def nonlinearPlanarObs₁ (x : ℝ × ℝ) : ℝ :=
  x.1

/-- Definitional unfolding of `ODE.nonlinearPlanarObs₁`. -/
theorem nonlinearPlanarObs₁_def (x : ℝ × ℝ) : nonlinearPlanarObs₁ x = x.1 :=
  rfl

/-- Pointwise evaluation of `ODE.nonlinearPlanarObs₁`. -/
@[simp, grind =]
theorem nonlinearPlanarObs₁_apply (x : ℝ × ℝ) : nonlinearPlanarObs₁ x = x.1 :=
  rfl

/-- Second scalar Koopman eigenobservable `φ₂(x₁, x₂) = x₂ - x₁²` of `ODE.nonlinearPlanarField`
(eigenvalue `-3`). -/
@[expose] def nonlinearPlanarObs₂ (x : ℝ × ℝ) : ℝ :=
  x.2 - x.1 ^ 2

/-- Definitional unfolding of `ODE.nonlinearPlanarObs₂`. -/
theorem nonlinearPlanarObs₂_def (x : ℝ × ℝ) : nonlinearPlanarObs₂ x = x.2 - x.1 ^ 2 :=
  rfl

/-- Pointwise evaluation of `ODE.nonlinearPlanarObs₂`. -/
@[simp, grind =]
theorem nonlinearPlanarObs₂_apply (x : ℝ × ℝ) : nonlinearPlanarObs₂ x = x.2 - x.1 ^ 2 :=
  rfl

/-- Three-dimensional Koopman-invariant lifting dictionary `Ψ(x₁, x₂) = ![x₁, x₂, x₁²]` for
`ODE.nonlinearPlanarField`. -/
@[expose] def nonlinearPlanarDict (x : ℝ × ℝ) : Fin 3 → ℝ :=
  ![x.1, x.2, x.1 ^ 2]

/-- Definitional unfolding of `ODE.nonlinearPlanarDict`. -/
theorem nonlinearPlanarDict_def (x : ℝ × ℝ) : nonlinearPlanarDict x = ![x.1, x.2, x.1 ^ 2] :=
  rfl

/-- Pointwise evaluation of `ODE.nonlinearPlanarDict`. -/
@[simp, grind =]
theorem nonlinearPlanarDict_apply (x : ℝ × ℝ) (i : Fin 3) :
    nonlinearPlanarDict x i = (![x.1, x.2, x.1 ^ 2] : Fin 3 → ℝ) i :=
  rfl

/-- Exact `3 × 3` linear generator matrix governing `ODE.nonlinearPlanarDict` along
`ODE.nonlinearPlanarField`. -/
@[expose] def nonlinearPlanarMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![-1, 0, 0],
    ![0, -3, 1],
    ![0, 0, -2]
  ]

/-- Definitional unfolding of `ODE.nonlinearPlanarMatrix`. -/
theorem nonlinearPlanarMatrix_def :
    nonlinearPlanarMatrix = Matrix.of ![
      ![-1, 0, 0],
      ![0, -3, 1],
      ![0, 0, -2]
    ] :=
  rfl

/-- Entrywise evaluation of `ODE.nonlinearPlanarMatrix`. -/
@[simp, grind =]
theorem nonlinearPlanarMatrix_apply (i j : Fin 3) :
    nonlinearPlanarMatrix i j =
      (![![-1, 0, 0], ![0, -3, 1], ![0, 0, -2]] : Fin 3 → Fin 3 → ℝ) i j :=
  rfl

end PlanarWitness

end ODE

namespace Flow

section PlanarWitness

/-- Explicit global flow `Φ t (x₁, x₂) = (e^{-t} x₁, e^{-3t} x₂ + (e^{-2t} - e^{-3t}) x₁²)`
of the nonlinear planar field `ODE.nonlinearPlanarField`. -/
@[expose] noncomputable def nonlinearPlanarFlow : Flow ℝ (ℝ × ℝ) where
  toFun t x :=
    (Real.exp (-t) * x.1,
      Real.exp (-3 * t) * x.2 + (Real.exp (-2 * t) - Real.exp (-3 * t)) * x.1 ^ 2)
  cont' := by fun_prop
  map_add' t₁ t₂ x := by
    ext
    · simp only [neg_add, Real.exp_add]
      ring
    · have h1 : Real.exp (-3 * (t₁ + t₂)) = Real.exp (-3 * t₁) * Real.exp (-3 * t₂) := by
        rw [← Real.exp_add]
        ring_nf
      have h2 : Real.exp (-2 * (t₁ + t₂)) = Real.exp (-2 * t₁) * Real.exp (-2 * t₂) := by
        rw [← Real.exp_add]
        ring_nf
      have h3 : Real.exp (-t₂) ^ 2 = Real.exp (-2 * t₂) := by
        rw [← Real.exp_natCast_mul]
        ring_nf
      simp only [h1, h2, mul_pow, h3]
      ring
  map_zero' x := by
    ext <;> simp

/-- Definitional unfolding of `Flow.nonlinearPlanarFlow`. -/
theorem nonlinearPlanarFlow_def (t : ℝ) (x : ℝ × ℝ) :
    nonlinearPlanarFlow t x =
      (Real.exp (-t) * x.1,
        Real.exp (-3 * t) * x.2 + (Real.exp (-2 * t) - Real.exp (-3 * t)) * x.1 ^ 2) :=
  rfl

/-- Pointwise evaluation of `Flow.nonlinearPlanarFlow`. -/
@[simp, grind =]
theorem nonlinearPlanarFlow_apply (t : ℝ) (x : ℝ × ℝ) :
    nonlinearPlanarFlow t x =
      (Real.exp (-t) * x.1,
        Real.exp (-3 * t) * x.2 + (Real.exp (-2 * t) - Real.exp (-3 * t)) * x.1 ^ 2) :=
  rfl

/-- Every orbit of `Flow.nonlinearPlanarFlow` solves `ODE.nonlinearPlanarField` everywhere
on `ℝ`. -/
theorem hasDerivAt_nonlinearPlanarFlow (t : ℝ) (x : ℝ × ℝ) :
    HasDerivAt (fun s ↦ nonlinearPlanarFlow s x)
      (ODE.nonlinearPlanarField (nonlinearPlanarFlow t x)) t := by
  have hd₁ : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * x.1) (-(Real.exp (-t) * x.1)) t := by
    refine ((hasDerivAt_id t).neg.exp.mul_const x.1).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    ring
  have hd₂ : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-3 * s) * x.2 + (Real.exp (-2 * s) - Real.exp (-3 * s)) * x.1 ^ 2)
      (-3 * (Real.exp (-3 * t) * x.2 + (Real.exp (-2 * t) - Real.exp (-3 * t)) * x.1 ^ 2) +
        (Real.exp (-t) * x.1) ^ 2) t := by
    have ha := ((hasDerivAt_id t).const_mul (-3)).exp.mul_const x.2
    have hb := (((hasDerivAt_id t).const_mul (-2)).exp.sub
      ((hasDerivAt_id t).const_mul (-3)).exp).mul_const (x.1 ^ 2)
    have hsq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    refine (ha.fun_add hb).congr_deriv ?_
    simp only [id_eq]
    rw [mul_pow, hsq]
    ring
  simpa only [nonlinearPlanarFlow_apply, ODE.nonlinearPlanarField_apply] using hd₁.prodMk hd₂

/-- `ODE.nonlinearPlanarObs₁` (`φ₁(x) = x.1`) is a real Koopman eigenfunction of
`Flow.nonlinearPlanarFlow` with eigenvalue `-1`. -/
theorem isRealKoopmanEigenfunction_nonlinearPlanarObs₁ :
    nonlinearPlanarFlow.IsRealKoopmanEigenfunction ODE.nonlinearPlanarObs₁ (-1) := by
  intro t x
  simp only [koopman_apply, nonlinearPlanarFlow_apply, ODE.nonlinearPlanarObs₁_apply, neg_one_mul]

/-- `ODE.nonlinearPlanarObs₂` (`φ₂(x) = x.2 - x.1 ^ 2`) is a real Koopman eigenfunction of
`Flow.nonlinearPlanarFlow` with eigenvalue `-3`. -/
theorem isRealKoopmanEigenfunction_nonlinearPlanarObs₂ :
    nonlinearPlanarFlow.IsRealKoopmanEigenfunction ODE.nonlinearPlanarObs₂ (-3) := by
  intro t x
  have hsq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  simp only [koopman_apply, nonlinearPlanarFlow_apply, ODE.nonlinearPlanarObs₂_apply]
  calc
    Real.exp (-3 * t) * x.2 + (Real.exp (-2 * t) - Real.exp (-3 * t)) * x.1 ^ 2 -
        (Real.exp (-t) * x.1) ^ 2
      = Real.exp (-3 * t) * (x.2 - x.1 ^ 2) -
          (Real.exp (-t) ^ 2 - Real.exp (-2 * t)) * x.1 ^ 2 := by ring
    _ = Real.exp (-3 * t) * (x.2 - x.1 ^ 2) := by
      rw [hsq, sub_self, zero_mul, sub_zero]

/-- Monomial product witness: `fun x ↦ ODE.nonlinearPlanarObs₁ x ^ 2 * ODE.nonlinearPlanarObs₂ x`
is a real Koopman eigenfunction of `Flow.nonlinearPlanarFlow` with eigenvalue `-5`. -/
theorem isRealKoopmanEigenfunction_nonlinearPlanarProd :
    nonlinearPlanarFlow.IsRealKoopmanEigenfunction
      (fun x ↦ ODE.nonlinearPlanarObs₁ x ^ 2 * ODE.nonlinearPlanarObs₂ x) (-5) := by
  have hprod := isRealKoopmanEigenfunction_nonlinearPlanarObs₁.mul_pow
    isRealKoopmanEigenfunction_nonlinearPlanarObs₂ 2 1
  have hlam : ((2 : ℕ) : ℝ) * (-1) + ((1 : ℕ) : ℝ) * (-3) = -5 := by norm_num
  simpa only [pow_one, hlam] using hprod

end PlanarWitness

end Flow

namespace ODE

section PlanarWitnessKoopmanGenerator

/-- Every forward orbit of `Flow.nonlinearPlanarFlow` is a global forward ODE solution
`ODE.IsGlobalForwardODESol` of `ODE.nonlinearPlanarField` on `Set.univ`. -/
theorem isGlobalForwardODESol_nonlinearPlanarFlow (x : ℝ × ℝ) :
    IsGlobalForwardODESol nonlinearPlanarField univ x
      (fun t ↦ Flow.nonlinearPlanarFlow t x) :=
  ⟨Flow.nonlinearPlanarFlow.map_zero_apply x, fun _ _ ↦ mem_univ _,
    fun t _ ↦ (Flow.hasDerivAt_nonlinearPlanarFlow t x).hasDerivWithinAt⟩

private lemma differentiableAt_nonlinearPlanarObs₁ (x : ℝ × ℝ) :
    DifferentiableAt ℝ nonlinearPlanarObs₁ x :=
  differentiableAt_fst

private lemma differentiableAt_nonlinearPlanarObs₂ (x : ℝ × ℝ) :
    DifferentiableAt ℝ nonlinearPlanarObs₂ x :=
  differentiableAt_snd.sub (differentiableAt_fst.pow 2)

/-- Generator eigenvalue identity `ODE.koopmanGenerator v φ₁ = -φ₁` for
`ODE.nonlinearPlanarObs₁`. -/
theorem koopmanGenerator_nonlinearPlanarObs₁ :
    koopmanGenerator nonlinearPlanarField nonlinearPlanarObs₁ = -nonlinearPlanarObs₁ := by
  ext x
  have h0 : HasDerivAt (fun t ↦ Flow.nonlinearPlanarFlow t x) (nonlinearPlanarField x) 0 := by
    simpa only [Flow.map_zero_apply] using Flow.hasDerivAt_nonlinearPlanarFlow 0 x
  have heq := Flow.isRealKoopmanEigenfunction_nonlinearPlanarObs₁.koopmanGenerator_eq
    h0 (differentiableAt_nonlinearPlanarObs₁ x)
  simpa only [neg_one_mul, Pi.neg_apply] using heq

/-- Generator eigenvalue identity `ODE.koopmanGenerator v φ₂ = (-3 : ℝ) • φ₂` for
`ODE.nonlinearPlanarObs₂`. -/
theorem koopmanGenerator_nonlinearPlanarObs₂ :
    koopmanGenerator nonlinearPlanarField nonlinearPlanarObs₂ =
      (-3 : ℝ) • nonlinearPlanarObs₂ := by
  ext x
  have h0 : HasDerivAt (fun t ↦ Flow.nonlinearPlanarFlow t x) (nonlinearPlanarField x) 0 := by
    simpa only [Flow.map_zero_apply] using Flow.hasDerivAt_nonlinearPlanarFlow 0 x
  have heq := Flow.isRealKoopmanEigenfunction_nonlinearPlanarObs₂.koopmanGenerator_eq
    h0 (differentiableAt_nonlinearPlanarObs₂ x)
  simpa only [Pi.smul_apply, smul_eq_mul] using heq

/-- Monomial generator eigenvalue identity for `φ₁ ^ 2 * φ₂` at eigenvalue `-5`. -/
theorem koopmanGenerator_nonlinearPlanarProd (x : ℝ × ℝ) :
    koopmanGenerator nonlinearPlanarField
        (fun y ↦ nonlinearPlanarObs₁ y ^ 2 * nonlinearPlanarObs₂ y) x =
      -5 * (nonlinearPlanarObs₁ x ^ 2 * nonlinearPlanarObs₂ x) := by
  have h1 :
      koopmanGenerator nonlinearPlanarField nonlinearPlanarObs₁ x =
        -1 * nonlinearPlanarObs₁ x := by
    have hx := congrFun koopmanGenerator_nonlinearPlanarObs₁ x
    simpa only [Pi.neg_apply, neg_one_mul] using hx
  have h2 :
      koopmanGenerator nonlinearPlanarField nonlinearPlanarObs₂ x =
        -3 * nonlinearPlanarObs₂ x := by
    have hx := congrFun koopmanGenerator_nonlinearPlanarObs₂ x
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have hmp :=
    koopmanGenerator_mul_pow_of_koopmanGenerator_eq (differentiableAt_nonlinearPlanarObs₁ x) h1
      (differentiableAt_nonlinearPlanarObs₂ x) h2 2 1
  have hlam : ((2 : ℕ) : ℝ) * (-1) + ((1 : ℕ) : ℝ) * (-3) = -5 := by norm_num
  simpa only [pow_one, hlam] using hmp

private def planarEigenBasis (x : ℝ × ℝ) : Fin 3 → ℝ :=
  ![x.1, x.2 - x.1 ^ 2, x.1 ^ 2]

private def planarConjMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![1, 0, 0],
    ![0, 1, 1],
    ![0, 0, 1]
  ]

private def planarConjInvMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![1, 0, 0],
    ![0, 1, -1],
    ![0, 0, 1]
  ]

private lemma planarConjMatrix_mul_inv : planarConjMatrix * planarConjInvMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planarConjMatrix, planarConjInvMatrix, Matrix.mul_apply, Fin.sum_univ_three]

private lemma isUnit_planarConjMatrix : IsUnit planarConjMatrix := by
  refine ⟨⟨planarConjMatrix, planarConjInvMatrix, planarConjMatrix_mul_inv, ?_⟩, rfl⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planarConjMatrix, planarConjInvMatrix, Matrix.mul_apply, Fin.sum_univ_three]

private lemma planarConjMatrix_inv_eq : planarConjMatrix⁻¹ = planarConjInvMatrix := by
  have hdet : IsUnit (planarConjMatrix.det) :=
    (Matrix.isUnit_iff_isUnit_det planarConjMatrix).mp isUnit_planarConjMatrix
  calc
    planarConjMatrix⁻¹ = planarConjMatrix⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = planarConjMatrix⁻¹ * (planarConjMatrix * planarConjInvMatrix) := by
      rw [planarConjMatrix_mul_inv]
    _ = (planarConjMatrix⁻¹ * planarConjMatrix) * planarConjInvMatrix :=
      (Matrix.mul_assoc _ _ _).symm
    _ = planarConjInvMatrix := by
      rw [Matrix.nonsing_inv_mul planarConjMatrix hdet, Matrix.one_mul]

/-- Exact finite-dimensional linear generator dynamics `ODE.koopmanGenerator v Ψ = A *ᵥ Ψ` for
the 3D lifting dictionary `ODE.nonlinearPlanarDict` along `ODE.nonlinearPlanarField`, obtained via
invertible conjugation of the Koopman eigenfunction basis `![x₁, x₂ - x₁², x₁²]`. -/
theorem koopmanGenerator_nonlinearPlanarDict (x : ℝ × ℝ) (i : Fin 3) :
    koopmanGenerator nonlinearPlanarField (fun y ↦ nonlinearPlanarDict y i) x =
      (nonlinearPlanarMatrix *ᵥ nonlinearPlanarDict x) i := by
  let lam : Fin 3 → ℝ := ![-1, -3, -2]
  have hΦ : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ planarEigenBasis y j) x ∧
      koopmanGenerator nonlinearPlanarField (fun y ↦ planarEigenBasis y j) x =
        lam j * planarEigenBasis x j := by
    intro j
    fin_cases j
    · refine ⟨differentiableAt_nonlinearPlanarObs₁ x, ?_⟩
      change
        koopmanGenerator nonlinearPlanarField nonlinearPlanarObs₁ x = -1 * nonlinearPlanarObs₁ x
      have hx := congrFun koopmanGenerator_nonlinearPlanarObs₁ x
      simpa only [Pi.neg_apply, neg_one_mul] using hx
    · refine ⟨differentiableAt_nonlinearPlanarObs₂ x, ?_⟩
      change
        koopmanGenerator nonlinearPlanarField nonlinearPlanarObs₂ x = -3 * nonlinearPlanarObs₂ x
      have hx := congrFun koopmanGenerator_nonlinearPlanarObs₂ x
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
    · refine ⟨differentiableAt_fst.pow 2, ?_⟩
      have h1 : koopmanGenerator nonlinearPlanarField nonlinearPlanarObs₁ x =
          -1 * nonlinearPlanarObs₁ x := by
        have hx := congrFun koopmanGenerator_nonlinearPlanarObs₁ x
        simpa only [Pi.neg_apply, neg_one_mul] using hx
      have hsq :=
        koopmanGenerator_pow_of_koopmanGenerator_eq (differentiableAt_nonlinearPlanarObs₁ x) h1 2
      have hlam : ((2 : ℕ) : ℝ) * (-1) = -2 := by norm_num
      simpa only [Fin.reduceFinMk, planarEigenBasis, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, nonlinearPlanarObs₁, hlam, lam] using hsq
  have hdict : ∀ y, nonlinearPlanarDict y = planarConjMatrix *ᵥ planarEigenBasis y := by
    intro y
    ext j
    fin_cases j <;>
      simp [nonlinearPlanarDict, planarConjMatrix, planarEigenBasis, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have hmat : planarConjMatrix * Matrix.diagonal lam * planarConjMatrix⁻¹ =
      nonlinearPlanarMatrix := by
    rw [planarConjMatrix_inv_eq, Matrix.mul_assoc]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [planarConjMatrix, planarConjInvMatrix, nonlinearPlanarMatrix, Matrix.mul_apply,
        Fin.sum_univ_three, lam]
    norm_num
  have hconj := koopmanGenerator_mulVec_eigenDict hΦ isUnit_planarConjMatrix i
  have hfun : (fun y ↦ nonlinearPlanarDict y i) =
      (fun y ↦ (planarConjMatrix *ᵥ planarEigenBasis y) i) :=
    funext fun y ↦ congrFun (hdict y) i
  rw [hfun, hconj, hmat, ← hdict x]

end PlanarWitnessKoopmanGenerator

end ODE
