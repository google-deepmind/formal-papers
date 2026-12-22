module

public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Flow
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Dynamics.Flow.Conjugacy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Continuous-Time Koopman Operators and Generalized Eigenfunctions

This module develops the continuous-time Koopman operator semigroup and generalized Koopman
eigenfunction theory for continuous flows `Flow ℝ X`:

1. **Continuous-time Koopman operator semigroup**: for any continuous flow `φ : Flow ℝ X` and
   topological semiring `𝕜`, the linear pullback operator `Flow.koopmanOp φ t : C(X, 𝕜) →ₗ[𝕜]
   C(X, 𝕜)` sending `ψ` to `x ↦ ψ (φ t x)`, together with the identity law `koopmanOp_zero`,
   semigroup composition laws `koopmanOp_add` and `koopmanOp_comp`, and semiconjugacy
   intertwining `koopmanOp_compRight`.
2. **Continuous-time Koopman eigenfunctions**: `Flow.IsKoopmanEigenfunction φ ψ μ` asserting
   `ψ (φ t x) = exp (μ * t) * ψ x` for all `t : ℝ` and `x : X`, closed under constant scaling,
   addition (for a common eigenvalue), and pointwise multiplication (adding eigenvalues), and
   invariant under topological conjugacy (`Flow.IsKoopmanEigenfunction.comp_homeomorph_symm`).
3. **Iterated differential shift and exponential-polynomial characterization**: the `k`-fold
   shifted differential operator `Flow.iteratedDerivShift μ k g t` iterating `f ↦ f' - μ f`,
   the exponential conjugation identity `Flow.iteratedDerivShift_eq_exp_mul_iteratedDeriv`, and
   the kernel characterization `Flow.iteratedDerivShift_eq_zero_iff_exists_poly` showing that
   for `C^k` functions (`1 ≤ k`), `(d/dt - μ)^k g = 0` holds iff `g(t) = exp (μ * t) * p(t)`
   for a complex polynomial `p` of degree strictly less than `k`.
4. **Generalized Koopman eigenfunctions**: `Flow.IsGenKoopmanEigenfunction φ ψ μ k` requiring
   `1 ≤ k` and `C^k` trajectory regularity with `(d/dt - μ)^k (t ↦ ψ (φ t x)) = 0`, together
   with the order-`1` bridge `Flow.isGenKoopmanEigenfunction_one_iff`, order monotonicity
   `Flow.IsGenKoopmanEigenfunction.mono`, and topological conjugacy invariance
   `Flow.IsGenKoopmanEigenfunction.comp_homeomorph_symm`.
5. **Linear-system generalized Koopman eigenfunctions**:
   - `LinearFlow.isGenKoopmanEigenfunction_of_upperTriangular_ode`: for any bounded linear
     operator `A : E →L[ℝ] E` on a real Banach space and observables `ψ : E → Fin n → ℂ` solving
     an upper-triangular linear ODE along `A.flow` whose off-diagonal couplings preserve diagonal
     eigenvalues (`J i j ≠ 0 → J j j = J i i`, as in Jordan normal form), coordinate `i` is a
     generalized Koopman eigenfunction of `A.flow` with eigenvalue `J i i` and order `n - i`.
   - `Matrix.exists_basis_genKoopmanEigenfunctions` and
     `Matrix.exists_real_basis_genKoopmanEigenfunctions`: existence of a basis of generalized
     eigenvectors of `Aᵀ` inducing generalized Koopman eigenfunction coordinate functionals for
     `A.expFlow` (and its `EuclideanSpace` and `ContinuousLinearMap.flow` transports) over `ℂ`,
     and over `ℝ` whenever `A.charpoly.Splits`.
6. **Concrete positive and negative witnesses**: the `2 × 2` Jordan shear block (where coordinate
   `1` is an order-`1` eigenfunction and coordinate `0` is an order-`2` generalized eigenfunction
   that is not order-`1` for any eigenvalue), a `2 × 2` upper-triangular system with distinct
   diagonal entries showing sharpness of diagonal block compatibility, the planar harmonic
   oscillator, and a non-smooth piecewise-quadratic homeomorphic conjugacy witness.

## Main declarations

- `Flow.koopmanOp`, `Flow.koopmanOp_def`, `Flow.koopmanOp_apply`, `Flow.koopmanOp_zero`,
  `Flow.koopmanOp_add`, `Flow.koopmanOp_comp`.
- `Flow.IsKoopmanEigenfunction`, `Flow.isKoopmanEigenfunction_def`,
  `Flow.isKoopmanEigenfunction_iff`, `Flow.IsKoopmanEigenfunction.const_mul`,
  `Flow.IsKoopmanEigenfunction.add`, `Flow.IsKoopmanEigenfunction.mul`,
  `Flow.IsKoopmanEigenfunction.comp_homeomorph_symm`.
- `Flow.iteratedDerivShift`, `Flow.iteratedDerivShift_eq_exp_mul_iteratedDeriv`,
  `Flow.iteratedDerivShift_eq_zero_iff_exists_poly`.
- `Flow.IsGenKoopmanEigenfunction`, `Flow.isGenKoopmanEigenfunction_def`,
  `Flow.isGenKoopmanEigenfunction_one_iff`, `Flow.IsGenKoopmanEigenfunction.mono`,
  `Flow.IsGenKoopmanEigenfunction.comp_homeomorph_symm`.
- `LinearFlow.isGenKoopmanEigenfunction_of_upperTriangular_ode`,
  `LinearFlow.isGenKoopmanEigenfunction_of_upperTriangular_const_diag`,
  `Module.End.iSup_maxGenEigenspace_eq_top_of_charpoly_splits`,
  `Matrix.expFlow`, `Matrix.exists_basis_genKoopmanEigenfunctions`,
  `Matrix.exists_real_basis_genKoopmanEigenfunctions`.
- `Dynamics.jordanShearTwo_coord_one_eigenfunction`,
  `Dynamics.jordanShearTwo_coord_zero_order_two`,
  `Dynamics.not_isGenKoopmanEigenfunction_upperTriangular_distinct_diag`,
  `Dynamics.planarHarmonicOscillator_complex_eigenfunction`.

## References

* Wentao Tang, *Data-Driven Bifurcation Analysis via Learning of Homeomorphism*,
  arXiv:2312.06634 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Module Set
open scoped Topology

namespace Flow

/-! ### 1. Continuous-time Koopman operators on `C(X, 𝕜)` -/

section KoopmanOp

variable {X 𝕜 : Type*} [TopologicalSpace X] [TopologicalSpace 𝕜] [Semiring 𝕜]
  [IsTopologicalSemiring 𝕜]

/-- The continuous-time **Koopman operator** `U^t` associated with a continuous flow
`φ : Flow ℝ X` at time `t : ℝ`, acting on `C(X, 𝕜)` by `(U^t ψ)(x) = ψ (φ t x)`. -/
@[expose] def koopmanOp (φ : Flow ℝ X) (t : ℝ) : C(X, 𝕜) →ₗ[𝕜] C(X, 𝕜) where
  toFun ψ := ⟨Dynamics.Semigroup.koopmanOp φ t ψ, ψ.continuous.comp (φ.continuous_toFun t)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `Flow.koopmanOp` on a continuous observable. -/
lemma koopmanOp_def (φ : Flow ℝ X) (t : ℝ) (ψ : C(X, 𝕜)) :
    φ.koopmanOp t ψ = ⟨fun x ↦ ψ (φ t x), ψ.continuous.comp (φ.continuous_toFun t)⟩ :=
  rfl

/-- Pointwise evaluation of `Flow.koopmanOp`: `φ.koopmanOp t ψ x = ψ (φ t x)`. -/
@[simp, grind =]
lemma koopmanOp_apply (φ : Flow ℝ X) (t : ℝ) (ψ : C(X, 𝕜)) (x : X) :
    φ.koopmanOp t ψ x = ψ (φ t x) :=
  rfl

/-- At time `t = 0`, the continuous-time Koopman operator is the identity on `C(X, 𝕜)`. -/
@[simp]
theorem koopmanOp_zero (φ : Flow ℝ X) :
    (φ.koopmanOp (0 : ℝ) : C(X, 𝕜) →ₗ[𝕜] C(X, 𝕜)) = LinearMap.id := by
  ext ψ x; simp

/-- Additive semigroup law for `Flow.koopmanOp`: `U^{s + t} = U^s ∘ U^t`. -/
theorem koopmanOp_add (φ : Flow ℝ X) (s t : ℝ) :
    (φ.koopmanOp (s + t) : C(X, 𝕜) →ₗ[𝕜] C(X, 𝕜)) = (φ.koopmanOp s).comp (φ.koopmanOp t) := by
  ext ψ x
  simp only [koopmanOp_apply, LinearMap.comp_apply]
  rw [add_comm s t, φ.map_add t s x]

/-- Composition of continuous-time Koopman operators simplifies to `Flow.koopmanOp (s + t)`. -/
@[simp]
theorem koopmanOp_comp (φ : Flow ℝ X) (s t : ℝ) :
    (φ.koopmanOp s).comp (φ.koopmanOp t) = (φ.koopmanOp (s + t) : C(X, 𝕜) →ₗ[𝕜] C(X, 𝕜)) :=
  (φ.koopmanOp_add s t).symm

/-- Pointwise operator application law `U^s (U^t ψ) = U^{s + t} ψ`. -/
@[simp]
theorem koopmanOp_koopmanOp (φ : Flow ℝ X) (s t : ℝ) (ψ : C(X, 𝕜)) :
    φ.koopmanOp s (φ.koopmanOp t ψ) = φ.koopmanOp (s + t) ψ :=
  DFunLike.congr_fun (φ.koopmanOp_comp s t) ψ

/-- A continuous semiconjugacy intertwines the continuous-time Koopman operators on continuous
observables. -/
theorem koopmanOp_compRight {Y : Type*} [TopologicalSpace Y] {φ : Flow ℝ X} {χ : Flow ℝ Y}
    (h : C(X, Y)) (hconj : _root_.Flow.IsSemiconjugacy h φ χ) (t : ℝ) (ψ : C(Y, 𝕜)) :
    (φ.koopmanOp t (ψ.comp h) : C(X, 𝕜)) = (χ.koopmanOp t ψ).comp h := by
  ext x; simp [hconj.semiconj t x]

end KoopmanOp

/-! ### 2. Continuous-time Koopman eigenfunctions and conjugacy invariance -/

section KoopmanEigenfunction

variable {X : Type*} [TopologicalSpace X]

/-- An observable `ψ : X → ℂ` is a **continuous-time Koopman eigenfunction** of `φ : Flow ℝ X`
with eigenvalue `μ : ℂ` if `ψ (φ t x) = Complex.exp (μ * t) * ψ x` for all `t : ℝ` and
`x : X`. -/
@[expose] def IsKoopmanEigenfunction (φ : Flow ℝ X) (ψ : X → ℂ) (μ : ℂ) : Prop :=
  ∀ t x, ψ (φ t x) = Complex.exp (μ * t) * ψ x

/-- Definitional unfolding of `Flow.IsKoopmanEigenfunction`. -/
lemma isKoopmanEigenfunction_def (φ : Flow ℝ X) (ψ : X → ℂ) (μ : ℂ) :
    φ.IsKoopmanEigenfunction ψ μ = (∀ t x, ψ (φ t x) = Complex.exp (μ * t) * ψ x) :=
  rfl

/-- Logical characterization of `Flow.IsKoopmanEigenfunction`. -/
@[simp, grind =]
lemma isKoopmanEigenfunction_iff {φ : Flow ℝ X} {ψ : X → ℂ} {μ : ℂ} :
    φ.IsKoopmanEigenfunction ψ μ ↔ ∀ t x, ψ (φ t x) = Complex.exp (μ * t) * ψ x :=
  Iff.rfl

/-- Every constant observable is a continuous-time Koopman eigenfunction with eigenvalue `0`. -/
theorem isKoopmanEigenfunction_const (φ : Flow ℝ X) (c : ℂ) :
    φ.IsKoopmanEigenfunction (fun _ ↦ c) 0 := fun t _ ↦ by simp

/-- Scalar multiples of a continuous-time Koopman eigenfunction remain eigenfunctions with the
same eigenvalue. -/
theorem IsKoopmanEigenfunction.const_mul {φ : Flow ℝ X} {ψ : X → ℂ} {μ : ℂ}
    (hψ : φ.IsKoopmanEigenfunction ψ μ) (c : ℂ) :
    φ.IsKoopmanEigenfunction (fun x ↦ c * ψ x) μ := fun t x ↦ by
  dsimp only; rw [hψ t x]; ring

/-- Sums of continuous-time Koopman eigenfunctions sharing an eigenvalue remain eigenfunctions
with that eigenvalue. -/
theorem IsKoopmanEigenfunction.add {φ : Flow ℝ X} {ψ₁ ψ₂ : X → ℂ} {μ : ℂ}
    (h₁ : φ.IsKoopmanEigenfunction ψ₁ μ) (h₂ : φ.IsKoopmanEigenfunction ψ₂ μ) :
    φ.IsKoopmanEigenfunction (fun x ↦ ψ₁ x + ψ₂ x) μ := fun t x ↦ by
  dsimp only; rw [h₁ t x, h₂ t x, mul_add]

/-- Pointwise products of continuous-time Koopman eigenfunctions are eigenfunctions whose
eigenvalues add. -/
theorem IsKoopmanEigenfunction.mul {φ : Flow ℝ X} {ψ₁ ψ₂ : X → ℂ} {μ₁ μ₂ : ℂ}
    (h₁ : φ.IsKoopmanEigenfunction ψ₁ μ₁) (h₂ : φ.IsKoopmanEigenfunction ψ₂ μ₂) :
    φ.IsKoopmanEigenfunction (fun x ↦ ψ₁ x * ψ₂ x) (μ₁ + μ₂) := fun t x ↦ by
  dsimp only; rw [h₁ t x, h₂ t x, add_mul, Complex.exp_add]; ring

/-- On `C(X, ℂ)`, `φ.IsKoopmanEigenfunction ψ μ` is equivalent to `U^t ψ = exp (μ * t) • ψ` for
all `t : ℝ`. -/
theorem koopmanOp_eq_smul_iff {φ : Flow ℝ X} {ψ : C(X, ℂ)} {μ : ℂ} :
    (∀ t : ℝ, φ.koopmanOp t ψ = Complex.exp (μ * t) • ψ) ↔ φ.IsKoopmanEigenfunction ψ μ := by
  rw [isKoopmanEigenfunction_iff]
  simp only [DFunLike.ext_iff, koopmanOp_apply, smul_apply, smul_eq_mul]

/-- Pullback along a topological semiconjugacy preserves continuous-time Koopman
eigenfunctions. -/
theorem IsKoopmanEigenfunction.comp_semiconjugacy {Y : Type*} [TopologicalSpace Y]
    {φ : Flow ℝ X} {χ : Flow ℝ Y} {π : X → Y} (hconj : _root_.Flow.IsSemiconjugacy π φ χ)
    {ψ : Y → ℂ} {μ : ℂ} (hψ : χ.IsKoopmanEigenfunction ψ μ) :
    φ.IsKoopmanEigenfunction (ψ ∘ π) μ := by
  intro t x
  simp only [Function.comp_apply, hconj.semiconj t x]
  exact hψ t (π x)

/-- **Topological conjugacy invariance of continuous-time Koopman eigenfunctions.** If
`h : X ≃ₜ Y` semiconjugates `φ` to `χ`, then `ψ ∘ h.symm` is a Koopman eigenfunction of `χ`
with eigenvalue `μ` if and only if `ψ` is a Koopman eigenfunction of `φ` with eigenvalue `μ`. -/
theorem IsKoopmanEigenfunction.comp_homeomorph_symm {Y : Type*} [TopologicalSpace Y]
    {φ : Flow ℝ X} {χ : Flow ℝ Y} (h : X ≃ₜ Y)
    (hconj : _root_.Flow.IsSemiconjugacy h φ χ) {ψ : X → ℂ} {μ : ℂ} :
    χ.IsKoopmanEigenfunction (ψ ∘ h.symm) μ ↔ φ.IsKoopmanEigenfunction ψ μ := by
  constructor
  · intro hχ t x
    have hx : ψ x = (ψ ∘ h.symm) (h x) := by simp
    have hfx : φ t x = h.symm (χ t (h x)) := by
      rw [← hconj.semiconj t x, h.symm_apply_apply]
    rw [hfx, hx]
    exact hχ t (h x)
  · intro hφ t y
    simp only [Function.comp_apply, h.map_flow_symm hconj t y]
    exact hφ t (h.symm y)

end KoopmanEigenfunction

/-! ### 3. Iterated differential shift and exponential-polynomial characterization -/

section IteratedDerivShift

/-- The `k`-fold shifted differential operator `(d/dt - μ)^k g(t)` on `g : ℝ → ℂ`, obtained by
iterating `f ↦ fun s ↦ deriv f s - μ * f s` `k` times. -/
@[expose] noncomputable def iteratedDerivShift (μ : ℂ) (k : ℕ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((fun (f : ℝ → ℂ) s ↦ deriv f s - μ * f s)^[k] g) t

/-- Definitional unfolding of `Flow.iteratedDerivShift`. -/
lemma iteratedDerivShift_def (μ : ℂ) (k : ℕ) (g : ℝ → ℂ) (t : ℝ) :
    iteratedDerivShift μ k g t = ((fun (f : ℝ → ℂ) s ↦ deriv f s - μ * f s)^[k] g) t :=
  rfl

/-- Zero-order differential shift is evaluation: `iteratedDerivShift μ 0 g t = g t`. -/
@[simp, grind =]
lemma iteratedDerivShift_zero (μ : ℂ) (g : ℝ → ℂ) (t : ℝ) :
    iteratedDerivShift μ 0 g t = g t :=
  rfl

/-- Recursive step for `Flow.iteratedDerivShift` in the inner argument. -/
@[simp]
lemma iteratedDerivShift_succ (μ : ℂ) (k : ℕ) (g : ℝ → ℂ) (t : ℝ) :
    iteratedDerivShift μ (k + 1) g t =
      iteratedDerivShift μ k (fun s ↦ deriv g s - μ * g s) t :=
  rfl

/-- Outer derivative step for `Flow.iteratedDerivShift`:
`iteratedDerivShift μ (k + 1) g t` equals
`deriv (iteratedDerivShift μ k g) t - μ * iteratedDerivShift μ k g t`. -/
lemma iteratedDerivShift_succ' (μ : ℂ) (k : ℕ) (g : ℝ → ℂ) (t : ℝ) :
    iteratedDerivShift μ (k + 1) g t =
      deriv (iteratedDerivShift μ k g) t - μ * iteratedDerivShift μ k g t :=
  congrFun (Function.iterate_succ_apply' (fun (f : ℝ → ℂ) s ↦ deriv f s - μ * f s) k g) t

private lemma hasDerivAt_ofReal_mul (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ t := by
  simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul μ

private lemma hasDerivAt_exp_ofReal_mul (μ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)))
      (μ * Complex.exp (μ * (t : ℂ))) t := by
  have h := (Complex.hasDerivAt_exp (μ * (t : ℂ))).scomp t (hasDerivAt_ofReal_mul μ t)
  convert h using 1
  rfl

private lemma contDiff_exp_mul (μ : ℂ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ))) :=
  ((Complex.contDiff_exp : ContDiff ℂ n Complex.exp).restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)

private lemma contDiff_poly_eval_ofReal (p : Polynomial ℂ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ ↦ p.eval (t : ℂ)) := by
  have hfun : (fun t : ℝ ↦ p.eval (t : ℂ)) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (t : ℂ) ^ i := by
    ext t; rw [Polynomial.eval_eq_sum_range]
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (Complex.ofRealCLM.contDiff.pow i)

/-- **Exponential conjugation identity for `Flow.iteratedDerivShift`**: for any `C^k` function
`g : ℝ → ℂ`, `iteratedDerivShift μ k g t` equals
`Complex.exp (μ * t) * iteratedDeriv k (fun s : ℝ ↦ Complex.exp (-μ * s) * g s) t`. -/
theorem iteratedDerivShift_eq_exp_mul_iteratedDeriv (μ : ℂ) (k : ℕ) {g : ℝ → ℂ}
    (hg : ContDiff ℝ k g) (t : ℝ) :
    iteratedDerivShift μ k g t =
      Complex.exp (μ * t) * iteratedDeriv k (fun s : ℝ ↦ Complex.exp (-μ * s) * g s) t := by
  induction k generalizing g t with
  | zero =>
    simp only [iteratedDerivShift_zero, iteratedDeriv_zero, ← mul_assoc, ← Complex.exp_add]
    rw [neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
  | succ k ih =>
    have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_cast)
    have hshift_cd : ContDiff ℝ k (fun s ↦ deriv g s - μ * g s) :=
      hg.deriv'.sub (contDiff_const.mul (hg.of_le (by exact_mod_cast Nat.le_succ k)))
    rw [iteratedDerivShift_succ, ih hshift_cd t, iteratedDeriv_succ']
    congr 1
    have hderiv_eq : deriv (fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)) * g s) =
        fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)) * (deriv g s - μ * g s) := by
      ext s
      have hd : HasDerivAt (fun r : ℝ ↦ Complex.exp (-μ * (r : ℂ)) * g r)
          (-μ * Complex.exp (-μ * (s : ℂ)) * g s + Complex.exp (-μ * (s : ℂ)) * deriv g s) s := by
        convert (hasDerivAt_exp_ofReal_mul (-μ) s).mul (hg_diff s).hasDerivAt using 1
      rw [hd.deriv]
      ring
    rw [hderiv_eq]

private lemma iteratedDerivShift_add (μ : ℂ) (k : ℕ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (t : ℝ) :
    iteratedDerivShift μ k (fun s ↦ f s + g s) t =
      iteratedDerivShift μ k f t + iteratedDerivShift μ k g t := by
  rw [iteratedDerivShift_eq_exp_mul_iteratedDeriv μ k (hf.add hg) t,
    iteratedDerivShift_eq_exp_mul_iteratedDeriv μ k hf t,
    iteratedDerivShift_eq_exp_mul_iteratedDeriv μ k hg t]
  have hfun : (fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)) * (f s + g s)) =
      (fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)) * f s) +
        (fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)) * g s) := by
    ext s; simp [mul_add]
  have hcf : ContDiffAt ℝ k (fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)) * f s) t :=
    ((contDiff_exp_mul (-μ) k).mul hf).contDiffAt
  have hcg : ContDiffAt ℝ k (fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)) * g s) t :=
    ((contDiff_exp_mul (-μ) k).mul hg).contDiffAt
  rw [hfun, iteratedDeriv_add hcf hcg]
  ring

private lemma iteratedDerivShift_const_mul (μ : ℂ) (k : ℕ) (c : ℂ) {g : ℝ → ℂ}
    (hg : ContDiff ℝ k g) (t : ℝ) :
    iteratedDerivShift μ k (fun s ↦ c * g s) t = c * iteratedDerivShift μ k g t := by
  rw [iteratedDerivShift_eq_exp_mul_iteratedDeriv μ k (contDiff_const.mul hg) t,
    iteratedDerivShift_eq_exp_mul_iteratedDeriv μ k hg t]
  have hfun : (fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)) * (c * g s)) =
      fun s : ℝ ↦ c * (Complex.exp (-μ * (s : ℂ)) * g s) := by
    ext s; ring
  have hcg : ContDiffAt ℝ k (fun s : ℝ ↦ Complex.exp (-μ * (s : ℂ)) * g s) t :=
    ((contDiff_exp_mul (-μ) k).mul hg).contDiffAt
  rw [hfun, iteratedDeriv_const_mul c hcg]
  ring

private lemma iteratedDerivShift_sum {ι : Type*} (s : Finset ι) (μ : ℂ) (k : ℕ)
    (g : ι → ℝ → ℂ) (hg : ∀ i ∈ s, ContDiff ℝ k (g i)) (t : ℝ) :
    iteratedDerivShift μ k (fun r ↦ ∑ i ∈ s, g i r) t =
      ∑ i ∈ s, iteratedDerivShift μ k (g i) t := by
  classical
  revert hg
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    induction k generalizing t with
    | zero => simp
    | succ k ih =>
      rw [iteratedDerivShift_succ]
      simp only [deriv_const', mul_zero, sub_zero]
      exact ih t (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
  | insert a s ha ih =>
    intro hg
    rw [Finset.forall_mem_insert] at hg
    simp_rw [Finset.sum_insert ha]
    rw [iteratedDerivShift_add μ k hg.1 (.sum fun i hi ↦ hg.2 i hi) t, ih hg.2]

private lemma iteratedDerivShift_eq_zero_of_le {μ : ℂ} {k m : ℕ} (hkm : k ≤ m)
    {g : ℝ → ℂ} (hg : ∀ t, iteratedDerivShift μ k g t = 0) (t : ℝ) :
    iteratedDerivShift μ m g t = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hkm
  induction r generalizing t with
  | zero => simpa using hg t
  | succ r ih =>
    have hadd : r + 1 + k = (r + k) + 1 := by omega
    rw [hadd, iteratedDerivShift_succ']
    have hzero : iteratedDerivShift μ (r + k) g = 0 := funext fun s ↦ ih s (by omega)
    rw [hzero]
    simp

private lemma iteratedDeriv_eq_zero_iff_exists_poly :
    ∀ {k : ℕ} {f : ℝ → ℂ}, ContDiff ℝ k f →
      ((∀ t, iteratedDeriv k f t = 0) ↔
        ∃ p : Polynomial ℂ, p.degree < k ∧ ∀ t : ℝ, f t = p.eval (t : ℂ))
  | 0, f, _ => by
    refine ⟨fun hf ↦ ⟨0, by simp, fun t ↦ by simp_all⟩, ?_⟩
    rintro ⟨p, hp, hfp⟩ t
    have hp0 : p = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hp
      omega
    simp [hfp t, hp0]
  | k + 1, f, hf => by
    have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_cast)
    have ih := iteratedDeriv_eq_zero_iff_exists_poly hf.deriv'
    constructor
    · intro h
      obtain ⟨q, hq_deg, hq_eval⟩ := ih.mp fun t ↦ by simpa [iteratedDeriv_succ'] using h t
      let p : Polynomial ℂ :=
        Polynomial.C (f 0) +
          ∑ i ∈ Finset.range k,
            Polynomial.C (q.coeff i / ((i : ℂ) + 1)) * Polynomial.X ^ (i + 1)
      have hp_deg : p.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
          (lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.zero_lt_succ k)))
          (lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
            ((Finset.sup_lt_iff (WithBot.bot_lt_coe (k + 1))).mpr fun i hi ↦ ?_)))
        rw [Finset.mem_range] at hi
        have hterm :
            (Polynomial.C (q.coeff i / ((i : ℂ) + 1)) * Polynomial.X ^ (i + 1)).degree ≤
              ((i + 1 : ℕ) : WithBot ℕ) := by
          refine le_trans (Polynomial.degree_mul_le _ _) ?_
          rw [Polynomial.degree_X_pow]
          exact add_le_of_nonpos_left Polynomial.degree_C_le
        exact lt_of_le_of_lt hterm (WithBot.coe_lt_coe.mpr (Nat.succ_lt_succ hi))
      have hp_deriv : p.derivative = q := by
        have hsum_deriv :
            (∑ i ∈ Finset.range k,
              Polynomial.C (q.coeff i / ((i : ℂ) + 1)) * Polynomial.X ^ (i + 1)).derivative =
              ∑ i ∈ Finset.range k, Polynomial.C (q.coeff i) * Polynomial.X ^ i := by
          rw [Polynomial.derivative_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.derivative_C_mul_X_pow]
          congr 1
          have hne : ((i : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero i
          push_cast; rw [div_mul_cancel₀ _ hne]
        have hp_d : p.derivative =
            ∑ i ∈ Finset.range k, Polynomial.C (q.coeff i) * Polynomial.X ^ i := by
          simp only [p, Polynomial.derivative_add, Polynomial.derivative_C, zero_add, hsum_deriv]
        rw [hp_d]; ext m
        change (Polynomial.lcoeff ℂ m)
          (∑ i ∈ Finset.range k, Polynomial.C (q.coeff i) * Polynomial.X ^ i) = q.coeff m
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hm : m < k
        · rw [Finset.sum_eq_single m]
          · simp
          · intro b _ hbm; simp [hbm.symm]
          · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hm))
        · have hqm : q.coeff m = 0 := Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_lt_of_le hq_deg (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)))
          rw [hqm, Finset.sum_eq_zero]
          intro b hb; rw [Finset.mem_range] at hb
          have hbm : b ≠ m := by omega
          simp [hbm.symm]
      refine ⟨p, hp_deg, fun t ↦ ?_⟩
      let diff : ℝ → ℂ := fun s ↦ f s - p.eval (s : ℂ)
      have hdiff_deriv : ∀ s : ℝ, HasDerivAt diff 0 s := by
        intro s
        have hp_s : HasDerivAt (fun r : ℝ ↦ p.eval (r : ℂ)) (p.derivative.eval (s : ℂ)) s := by
          convert (p.hasDerivAt (s : ℂ)).scomp s
            (Complex.ofRealCLM.hasFDerivAt (x := s)).hasDerivAt using 1
          all_goals first | rfl | simp
        have hsub := (hf_diff s).hasDerivAt.sub hp_s
        rw [hp_deriv, ← hq_eval s, sub_self] at hsub
        exact hsub
      have hconst := is_const_of_deriv_eq_zero
        (fun s ↦ (hdiff_deriv s).differentiableAt) (fun s ↦ (hdiff_deriv s).deriv) t 0
      have h0 : diff 0 = 0 := by
        have hev : (∑ i ∈ Finset.range k,
            Polynomial.C (q.coeff i / ((i : ℂ) + 1)) * Polynomial.X ^ (i + 1)).eval 0 = 0 := by
          change (Polynomial.evalRingHom 0) _ = 0
          rw [map_sum]
          simp
        simp [diff, p, Complex.ofReal_zero, hev]
      exact sub_eq_zero.mp (hconst.trans h0)
    · rintro ⟨p, hp_deg, hfp⟩
      let q := p.derivative
      have hq_deg : q.degree < (k : WithBot ℕ) := by
        by_cases hp0 : p = 0
        · simp [q, hp0]
        · rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hp_deg
          by_cases hnat : p.natDegree = 0
          · have hpC := Polynomial.eq_C_of_natDegree_eq_zero hnat
            dsimp only [q]
            rw [hpC, Polynomial.derivative_C, Polynomial.degree_zero]
            exact WithBot.bot_lt_coe k
          · have hle : p.degree ≤ (k : WithBot ℕ) := by
              rw [Polynomial.degree_eq_natDegree hp0]
              exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp hp_deg)
            exact lt_of_lt_of_le (Polynomial.degree_derivative_lt hp0) hle
      have hq_eval : ∀ t : ℝ, deriv f t = q.eval (t : ℂ) := by
        intro t
        have hf_eq : f = fun s : ℝ ↦ p.eval (s : ℂ) := funext hfp
        have hp_t : HasDerivAt (fun r : ℝ ↦ p.eval (r : ℂ)) (q.eval (t : ℂ)) t := by
          convert (p.hasDerivAt (t : ℂ)).scomp t
            (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt using 1
          all_goals first | rfl | simp [q]
        rw [hf_eq, hp_t.deriv]
      intro t; rw [iteratedDeriv_succ']
      exact ih.mpr ⟨q, hq_deg, hq_eval⟩ t

/-- **Polynomial-exponential kernel characterization of `Flow.iteratedDerivShift`**: for any
`C^k` function `g : ℝ → ℂ` with `1 ≤ k`, `(d/dt - μ)^k g = 0` everywhere on `ℝ` if and only if
`g t = Complex.exp (μ * t) * p.eval (t : ℂ)` for some complex polynomial `p` with
`p.degree < k`. -/
theorem iteratedDerivShift_eq_zero_iff_exists_poly {μ : ℂ} {k : ℕ} (hk : 1 ≤ k)
    {g : ℝ → ℂ} (hg : ContDiff ℝ k g) :
    (∀ t, iteratedDerivShift μ k g t = 0) ↔
      ∃ p : Polynomial ℂ, p.degree < k ∧ ∀ t : ℝ, g t = Complex.exp (μ * t) * p.eval (t : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let f : ℝ → ℂ := fun s ↦ Complex.exp (-μ * (s : ℂ)) * g s
  have hf : ContDiff ℝ (m + 1 : ℕ) f := (contDiff_exp_mul (-μ) (m + 1 : ℕ)).mul hg
  have hshift :
      (∀ t, iteratedDerivShift μ (m + 1) g t = 0) ↔ ∀ t, iteratedDeriv (m + 1) f t = 0 := by
    refine forall_congr' fun t ↦ ?_
    rw [iteratedDerivShift_eq_exp_mul_iteratedDeriv μ (m + 1) hg t]
    exact mul_eq_zero_iff_left (Complex.exp_ne_zero _)
  rw [hshift, iteratedDeriv_eq_zero_iff_exists_poly hf]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  constructor
  · intro h
    dsimp only [f] at h
    calc
      g t = Complex.exp (μ * (t : ℂ)) * (Complex.exp (-μ * (t : ℂ)) * g t) := by
        rw [← mul_assoc, ← Complex.exp_add]; simp
      _ = Complex.exp (μ * (t : ℂ)) * p.eval (t : ℂ) := by rw [h]
  · intro h
    calc
      Complex.exp (-μ * (t : ℂ)) * g t
          = Complex.exp (-μ * (t : ℂ)) * (Complex.exp (μ * (t : ℂ)) * p.eval (t : ℂ)) := by
        rw [h]
      _ = p.eval (t : ℂ) := by
        rw [← mul_assoc, ← Complex.exp_add]; simp

end IteratedDerivShift

/-! ### 4. Generalized Koopman eigenfunctions -/

section GenKoopmanEigenfunction

variable {X : Type*} [TopologicalSpace X]

/-- An observable `ψ : X → ℂ` is a **generalized Koopman eigenfunction** of `φ : Flow ℝ X` with
eigenvalue `μ : ℂ` and order `k : ℕ` if `1 ≤ k`, every trajectory `t ↦ ψ (φ t x)` is `C^k`, and
`iteratedDerivShift μ k (fun s ↦ ψ (φ s x)) t = 0` for all `x : X` and `t : ℝ`. -/
@[expose] def IsGenKoopmanEigenfunction (φ : Flow ℝ X) (ψ : X → ℂ) (μ : ℂ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ x, ContDiff ℝ k (fun t ↦ ψ (φ t x)) ∧
    ∀ t, iteratedDerivShift μ k (fun s ↦ ψ (φ s x)) t = 0

/-- Definitional unfolding of `Flow.IsGenKoopmanEigenfunction`. -/
lemma isGenKoopmanEigenfunction_def (φ : Flow ℝ X) (ψ : X → ℂ) (μ : ℂ) (k : ℕ) :
    φ.IsGenKoopmanEigenfunction ψ μ k =
      (1 ≤ k ∧ ∀ x, ContDiff ℝ k (fun t ↦ ψ (φ t x)) ∧
        ∀ t, iteratedDerivShift μ k (fun s ↦ ψ (φ s x)) t = 0) :=
  rfl

/-- Logical characterization of `Flow.IsGenKoopmanEigenfunction`. -/
lemma isGenKoopmanEigenfunction_iff {φ : Flow ℝ X} {ψ : X → ℂ} {μ : ℂ} {k : ℕ} :
    φ.IsGenKoopmanEigenfunction ψ μ k ↔
      1 ≤ k ∧ ∀ x, ContDiff ℝ k (fun t ↦ ψ (φ t x)) ∧
        ∀ t, iteratedDerivShift μ k (fun s ↦ ψ (φ s x)) t = 0 :=
  Iff.rfl

/-- Exponential-polynomial trajectory characterization of `Flow.IsGenKoopmanEigenfunction`. -/
theorem isGenKoopmanEigenfunction_iff_exists_poly {φ : Flow ℝ X} {ψ : X → ℂ} {μ : ℂ} {k : ℕ} :
    φ.IsGenKoopmanEigenfunction ψ μ k ↔
      1 ≤ k ∧ ∀ x, ContDiff ℝ k (fun t ↦ ψ (φ t x)) ∧
        ∃ p : Polynomial ℂ, p.degree < k ∧
          ∀ t : ℝ, ψ (φ t x) = Complex.exp (μ * t) * p.eval (t : ℂ) := by
  rw [isGenKoopmanEigenfunction_iff]
  refine and_congr_right fun hk ↦ forall_congr' fun x ↦ ?_
  exact and_congr_right fun hcont ↦ iteratedDerivShift_eq_zero_iff_exists_poly hk hcont

/-- Every ordinary continuous-time Koopman eigenfunction is a generalized Koopman eigenfunction of
order `1`. -/
theorem IsKoopmanEigenfunction.isGenKoopmanEigenfunction_one {φ : Flow ℝ X} {ψ : X → ℂ} {μ : ℂ}
    (hψ : φ.IsKoopmanEigenfunction ψ μ) :
    φ.IsGenKoopmanEigenfunction ψ μ 1 := by
  refine ⟨le_rfl, fun x ↦ ?_⟩
  have htraj : (fun t : ℝ ↦ ψ (φ t x)) = fun t : ℝ ↦ Complex.exp (μ * (t : ℂ)) * ψ x :=
    funext fun t ↦ hψ t x
  refine ⟨by rw [htraj]; exact (contDiff_exp_mul μ 1).mul contDiff_const, fun t ↦ ?_⟩
  rw [htraj, iteratedDerivShift_succ, iteratedDerivShift_zero,
    ((hasDerivAt_exp_ofReal_mul μ t).mul_const (ψ x)).deriv]
  ring

/-- **Order-`1` bridge**: for observables with `C^1` trajectories along `φ`, being a generalized
Koopman eigenfunction of order `1` is equivalent to being an ordinary continuous-time Koopman
eigenfunction. -/
theorem isGenKoopmanEigenfunction_one_iff {φ : Flow ℝ X} {ψ : X → ℂ} {μ : ℂ}
    (hcont : ∀ x, ContDiff ℝ 1 (fun t ↦ ψ (φ t x))) :
    φ.IsGenKoopmanEigenfunction ψ μ 1 ↔ φ.IsKoopmanEigenfunction ψ μ := by
  refine ⟨fun hgen t x ↦ ?_, fun hψ ↦ by have _ := hcont; exact hψ.isGenKoopmanEigenfunction_one⟩
  obtain ⟨_, p, hp_deg, hp_eval⟩ := (isGenKoopmanEigenfunction_iff_exists_poly.mp hgen).2 x
  have hp_le : p.degree ≤ 0 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [Polynomial.degree_eq_natDegree hp0] at hp_deg
      have hlt : p.natDegree < 1 := WithBot.coe_lt_coe.mp hp_deg
      have h0 : p.natDegree = 0 := Nat.lt_one_iff.mp hlt
      rw [Polynomial.degree_eq_natDegree hp0, h0]
      rfl
  rw [Polynomial.eq_C_of_degree_le_zero hp_le] at hp_eval
  have hx0 : ψ x = p.coeff 0 := by simpa using hp_eval 0
  simpa [hx0] using hp_eval t

/-- **Order monotonicity**: every generalized Koopman eigenfunction of order `k` is also a
generalized Koopman eigenfunction of every order `m ≥ k`. -/
theorem IsGenKoopmanEigenfunction.mono {φ : Flow ℝ X} {ψ : X → ℂ} {μ : ℂ} {k m : ℕ}
    (hψ : φ.IsGenKoopmanEigenfunction ψ μ k) (hkm : k ≤ m) :
    φ.IsGenKoopmanEigenfunction ψ μ m := by
  obtain ⟨hk, htraj⟩ := isGenKoopmanEigenfunction_iff_exists_poly.mp hψ
  refine isGenKoopmanEigenfunction_iff_exists_poly.mpr ⟨hk.trans hkm, fun x ↦ ?_⟩
  obtain ⟨_, p, hp_deg, hp_eval⟩ := htraj x
  have hfun : (fun t : ℝ ↦ ψ (φ t x)) = fun t : ℝ ↦ Complex.exp (μ * (t : ℂ)) * p.eval (t : ℂ) :=
    funext hp_eval
  exact ⟨by rw [hfun]; exact (contDiff_exp_mul μ m).mul (contDiff_poly_eval_ofReal p m),
    p, lt_of_lt_of_le hp_deg (WithBot.coe_le_coe.mpr hkm), hp_eval⟩

/-- Scalar multiples of a generalized Koopman eigenfunction remain generalized Koopman
eigenfunctions with the same eigenvalue and order. -/
theorem IsGenKoopmanEigenfunction.const_mul {φ : Flow ℝ X} {ψ : X → ℂ} {μ : ℂ} {k : ℕ}
    (hψ : φ.IsGenKoopmanEigenfunction ψ μ k) (c : ℂ) :
    φ.IsGenKoopmanEigenfunction (fun x ↦ c * ψ x) μ k := by
  refine ⟨hψ.1, fun x ↦ ⟨contDiff_const.mul (hψ.2 x).1, fun t ↦ ?_⟩⟩
  dsimp only
  rw [iteratedDerivShift_const_mul μ k c (hψ.2 x).1 t, (hψ.2 x).2 t, mul_zero]

/-- Sums of generalized Koopman eigenfunctions with a common eigenvalue and order remain
generalized Koopman eigenfunctions with that eigenvalue and order. -/
theorem IsGenKoopmanEigenfunction.add {φ : Flow ℝ X} {ψ₁ ψ₂ : X → ℂ} {μ : ℂ} {k : ℕ}
    (h₁ : φ.IsGenKoopmanEigenfunction ψ₁ μ k) (h₂ : φ.IsGenKoopmanEigenfunction ψ₂ μ k) :
    φ.IsGenKoopmanEigenfunction (fun x ↦ ψ₁ x + ψ₂ x) μ k := by
  refine ⟨h₁.1, fun x ↦ ⟨(h₁.2 x).1.add (h₂.2 x).1, fun t ↦ ?_⟩⟩
  dsimp only
  rw [iteratedDerivShift_add μ k (h₁.2 x).1 (h₂.2 x).1 t, (h₁.2 x).2 t, (h₂.2 x).2 t, add_zero]

/-- Pullback along a topological semiconjugacy preserves generalized Koopman eigenfunctions. -/
theorem IsGenKoopmanEigenfunction.comp_semiconjugacy {Y : Type*} [TopologicalSpace Y]
    {φ : Flow ℝ X} {χ : Flow ℝ Y} {π : X → Y} (hconj : _root_.Flow.IsSemiconjugacy π φ χ)
    {ψ : Y → ℂ} {μ : ℂ} {k : ℕ} (hψ : χ.IsGenKoopmanEigenfunction ψ μ k) :
    φ.IsGenKoopmanEigenfunction (ψ ∘ π) μ k := by
  refine ⟨hψ.1, fun x ↦ ?_⟩
  have hfun : (fun t : ℝ ↦ (ψ ∘ π) (φ t x)) = fun t : ℝ ↦ ψ (χ t (π x)) := by
    ext t; simp [hconj.semiconj t x]
  rw [hfun]
  exact hψ.2 (π x)

/-- **Topological conjugacy invariance of generalized Koopman eigenfunctions.** If `h : X ≃ₜ Y`
semiconjugates `φ` to `χ`, then `ψ ∘ h.symm` is a generalized Koopman eigenfunction of `χ` with
eigenvalue `μ` and order `k` if and only if `ψ` is a generalized Koopman eigenfunction of `φ`
with eigenvalue `μ` and order `k`. -/
theorem IsGenKoopmanEigenfunction.comp_homeomorph_symm {Y : Type*} [TopologicalSpace Y]
    {φ : Flow ℝ X} {χ : Flow ℝ Y} (h : X ≃ₜ Y)
    (hconj : _root_.Flow.IsSemiconjugacy h φ χ) {ψ : X → ℂ} {μ : ℂ} {k : ℕ} :
    χ.IsGenKoopmanEigenfunction (ψ ∘ h.symm) μ k ↔ φ.IsGenKoopmanEigenfunction ψ μ k := by
  constructor
  · intro ⟨hk, htraj⟩
    refine ⟨hk, fun x ↦ ?_⟩
    have hfun : (fun t : ℝ ↦ ψ (φ t x)) = fun t : ℝ ↦ (ψ ∘ h.symm) (χ t (h x)) := by
      ext t
      have hfx : φ t x = h.symm (χ t (h x)) := by
        rw [← hconj.semiconj t x, h.symm_apply_apply]
      rw [Function.comp_apply, hfx]
    rw [hfun]
    exact htraj (h x)
  · intro ⟨hk, htraj⟩
    refine ⟨hk, fun y ↦ ?_⟩
    have hfun : (fun t : ℝ ↦ (ψ ∘ h.symm) (χ t y)) = fun t : ℝ ↦ ψ (φ t (h.symm y)) := by
      ext t; simp [h.map_flow_symm hconj t y]
    rw [hfun]
    exact htraj (h.symm y)

end GenKoopmanEigenfunction

end Flow

/-! ### 5. Linear-system generalized Koopman eigenfunctions -/

namespace LinearFlow

/-- **Upper-triangular ODE generalized Koopman eigenfunctions.** Let `A : E →L[ℝ] E` be a bounded
linear operator on a real Banach space and let `ψ : E → Fin n → ℂ` satisfy an upper-triangular
linear differential system `d/dt ψ(A.flow t y)_i = ∑ j, J i j * ψ(A.flow t y)_j` along
orbits of `A.flow`, where `J` is upper triangular (`j < i → J i j = 0`) and off-diagonal
couplings respect diagonal eigenvalues (`J i j ≠ 0 → J j j = J i i`, as in Jordan normal form).
Then each coordinate observable `fun y ↦ ψ y i` is a generalized Koopman eigenfunction of
`A.flow` with eigenvalue `J i i` and order `n - i`. -/
theorem isGenKoopmanEigenfunction_of_upperTriangular_ode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (hJ : ∀ i j : Fin n, j < i → J i j = 0)
    (hdiag : ∀ i j : Fin n, J i j ≠ 0 → J j j = J i i)
    (ψ : E → Fin n → ℂ)
    (hcont : ∀ y i, ContDiff ℝ n (fun t ↦ ψ (A.flow t y) i))
    (hode : ∀ y t i, deriv (fun s ↦ ψ (A.flow s y) i) t = ∑ j, J i j * ψ (A.flow t y) j)
    (i : Fin n) :
    A.flow.IsGenKoopmanEigenfunction (fun y ↦ ψ y i) (J i i) (n - i) := by
  classical
  have hi_pos : 1 ≤ n - (i : ℕ) := by omega
  refine ⟨hi_pos, fun y ↦ ?_⟩
  let g : Fin n → ℝ → ℂ := fun j t ↦ ψ (A.flow t y) j
  have hcd_le : ∀ j : Fin n, ∀ m : ℕ, m ≤ n → ContDiff ℝ m (g j) := fun j m hm ↦
    (hcont y j).of_le (by exact_mod_cast hm)
  refine ⟨hcd_le i (n - i) (Nat.sub_le n i), ?_⟩
  suffices hmain : ∀ d : ℕ, ∀ j : Fin n, n - (j : ℕ) = d →
      ∀ t : ℝ, Flow.iteratedDerivShift (J j j) d (g j) t = 0 from
    hmain (n - i) i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro j hd_eq t
    have hj_pos : 1 ≤ d := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj_pos
    rw [Flow.iteratedDerivShift_succ]
    let S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ j < r ∧ J j r ≠ 0)
    have hdiff_eq : (fun s : ℝ ↦ deriv (g j) s - J j j * g j s) =
        fun s : ℝ ↦ ∑ r ∈ S, J j r * g r s := by
      ext s; rw [hode y s j]
      have hsplit : ∑ r : Fin n, J j r * g r s =
          J j j * g j s + ∑ r ∈ S, J j r * g r s := by
        rw [← Finset.add_sum_erase Finset.univ (fun r : Fin n ↦ J j r * g r s)
          (Finset.mem_univ j)]
        congr 1
        refine (Finset.sum_subset (fun r hr ↦ ?_) (fun r hr hnot ↦ ?_)).symm
        · rw [Finset.mem_filter] at hr
          exact Finset.mem_erase.mpr ⟨hr.2.1.ne', Finset.mem_univ r⟩
        · rw [Finset.mem_erase] at hr
          rw [Finset.mem_filter, not_and, not_and] at hnot
          rcases lt_trichotomy r j with hrj | rfl | hjr
          · simp [hJ j r hrj]
          · exact False.elim (hr.1 rfl)
          · simp [not_not.mp (hnot (Finset.mem_univ r) hjr)]
      rw [hsplit, add_sub_cancel_left]
    rw [hdiff_eq]
    have hm_le : m ≤ n := by omega
    rw [Flow.iteratedDerivShift_sum S (J j j) m (fun r s ↦ J j r * g r s)
      (fun r _ ↦ contDiff_const.mul (hcd_le r m hm_le)) t]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_filter] at hr
    rcases hr with ⟨_, hjr, hjr_ne⟩
    rw [Flow.iteratedDerivShift_const_mul (J j j) m (J j r) (hcd_le r m hm_le) t]
    have hdj : n - (r : ℕ) < m + 1 := by omega
    have hzero_r : ∀ s : ℝ, Flow.iteratedDerivShift (J r r) (n - (r : ℕ)) (g r) s = 0 :=
      ih (n - (r : ℕ)) hdj r rfl
    rw [hdiag j r hjr_ne] at hzero_r
    rw [Flow.iteratedDerivShift_eq_zero_of_le (by omega) hzero_r t, mul_zero]

/-- Specialization of `LinearFlow.isGenKoopmanEigenfunction_of_upperTriangular_ode` when the
upper-triangular matrix `J` has constant diagonal entries `J i i = μ`. -/
theorem isGenKoopmanEigenfunction_of_upperTriangular_const_diag
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (hJ : ∀ i j : Fin n, j < i → J i j = 0)
    (hdiag : ∀ i : Fin n, J i i = μ)
    (ψ : E → Fin n → ℂ)
    (hcont : ∀ y i, ContDiff ℝ n (fun t ↦ ψ (A.flow t y) i))
    (hode : ∀ y t i, deriv (fun s ↦ ψ (A.flow s y) i) t = ∑ j, J i j * ψ (A.flow t y) j)
    (i : Fin n) :
    A.flow.IsGenKoopmanEigenfunction (fun y ↦ ψ y i) μ (n - i) := by
  have h := isGenKoopmanEigenfunction_of_upperTriangular_ode A J hJ
    (fun r s _ ↦ (hdiag s).trans (hdiag r).symm) ψ hcont hode i
  simpa [hdiag i] using h

end LinearFlow

namespace Module.End

private lemma restrict_pow_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {p : Submodule K V} {f : Module.End K V} (hfp : ∀ x ∈ p, f x ∈ p) (m : ℕ) (x : p) :
    ((f.restrict hfp ^ m) x : V) = (f ^ m) (x : V) := by
  induction m generalizing x with
  | zero => simp
  | succ m ihm =>
    rw [pow_succ', pow_succ']
    change ((f.restrict hfp ((f.restrict hfp ^ m) x) : p) : V) = f ((f ^ m) (x : V))
    rw [LinearMap.coe_restrict_apply, ihm]

private lemma aeval_restrict_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {p : Submodule K V} {f : Module.End K V} (hfp : ∀ x ∈ p, f x ∈ p) (q : Polynomial K)
    (x : p) :
    (Polynomial.aeval (f.restrict hfp) q x : V) = Polynomial.aeval f q (x : V) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    change ((algebraMap K (Module.End K p) a ((f.restrict hfp ^ m) x) : p) : V) =
      (algebraMap K (Module.End K V) a) ((f ^ m) (x : V))
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, SetLike.val_smul,
      restrict_pow_apply]

private lemma iSup_maxGenEigenspace_eq_top_of_minpoly_splits
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : Module.End K V} (hf : (minpoly K f).Splits) :
    ⨆ μ : K, f.maxGenEigenspace μ = ⊤ := by
  suffices h : ∀ m : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = m → ∀ (g : Module.End K W),
      (minpoly K g).Splits → ⨆ μ : K, g.maxGenEigenspace μ = ⊤ from
    h (Module.finrank K V) V rfl f hf
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W _ _ _ hm g hg_splits
    rcases m with - | m
    · rw [← top_le_iff]
      simp only [Submodule.finrank_eq_zero.1 (Eq.trans (finrank_top _ _) hm), bot_le]
    · have : Nontrivial W := (Module.finrank_pos_iff (R := K)).1 (by omega)
      have hint : IsIntegral K g := Algebra.IsIntegral.isIntegral g
      have hdeg : (minpoly K g).degree ≠ 0 := by
        intro h0; have hpos := minpoly.natDegree_pos hint
        rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le] at hpos; omega
      obtain ⟨μ₀, hμ₀_root⟩ := hg_splits.exists_eval_eq_zero hdeg
      have hμ₀ : g.HasEigenvalue μ₀ := hasEigenvalue_of_isRoot hμ₀_root
      let ES := g.genEigenspace μ₀ (Module.finrank K W)
      let ER := g.genEigenrange μ₀ (Module.finrank K W)
      have hg_ER : ∀ x : W, x ∈ ER → g x ∈ ER := fun x hx ↦
        map_genEigenrange_le (Submodule.mem_map_of_mem hx)
      let g' : Module.End K ER := g.restrict hg_ER
      have h_dim_ES : 0 < Module.finrank K ES :=
        pos_finrank_genEigenspace_of_hasEigenvalue hμ₀ (by omega)
      have h_dim_add : Module.finrank K ER + Module.finrank K ES = Module.finrank K W := by
        have hES : ES = LinearMap.ker ((g - μ₀ • 1) ^ Module.finrank K W) :=
          genEigenspace_nat
        have hER : ER = LinearMap.range ((g - μ₀ • 1) ^ Module.finrank K W) :=
          genEigenrange_nat
        rw [hES, hER]; exact LinearMap.finrank_range_add_finrank_ker _
      have h_dim_ER : Module.finrank K ER < m + 1 := by omega
      have hdvd : minpoly K g' ∣ minpoly K g := by
        refine minpoly.dvd K g' (LinearMap.ext fun x ↦ Subtype.ext ?_)
        rw [aeval_restrict_eq hg_ER (minpoly K g) x, minpoly.aeval, LinearMap.zero_apply,
          LinearMap.zero_apply, ZeroMemClass.coe_zero]
      have hg'_splits : (minpoly K g').Splits := hg_splits.of_dvd (minpoly.ne_zero hint) hdvd
      have ih_ER : ⨆ μ : K, g'.maxGenEigenspace μ = ⊤ :=
        ih (Module.finrank K ER) h_dim_ER ER rfl g' hg'_splits
      have ih_ER' : ⨆ μ : K, (g'.maxGenEigenspace μ).map ER.subtype = ER := by
        simp only [(Submodule.map_iSup _ _).symm, ih_ER, Submodule.map_subtype_top ER]
      have hgg' : ∀ μ : K, (g'.maxGenEigenspace μ).map ER.subtype ≤ g.maxGenEigenspace μ := by
        intro μ; rw [maxGenEigenspace, genEigenspace_restrict]
        exact Submodule.map_comap_le ER.subtype _
      have hER : ER ≤ ⨆ μ : K, g.maxGenEigenspace μ := ih_ER' ▸ iSup_mono hgg'
      have hES : ES ≤ ⨆ μ : K, g.maxGenEigenspace μ :=
        ((g.genEigenspace μ₀).mono le_top).trans (le_iSup g.maxGenEigenspace μ₀)
      have hdisj : Disjoint ER ES := generalized_eigenvec_disjoint_range_ker g μ₀
      rw [← top_le_iff, ← Submodule.eq_top_of_disjoint ER ES h_dim_add.ge hdisj]
      exact sup_le hER hES

/-- If the characteristic polynomial of a finite-dimensional endomorphism `f` splits over the base
field `K`, then the maximal generalized eigenspaces of `f` span the whole space. -/
theorem iSup_maxGenEigenspace_eq_top_of_charpoly_splits
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : Module.End K V} (hf : f.charpoly.Splits) :
    ⨆ μ : K, f.maxGenEigenspace μ = ⊤ :=
  iSup_maxGenEigenspace_eq_top_of_minpoly_splits
    (hf.of_dvd f.charpoly_monic.ne_zero f.minpoly_dvd_charpoly)

end Module.End

namespace Matrix

/-! ### 6. Matrix exponential flows and generalized eigenvector bases -/

section ExpFlow

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The continuous-time linear flow `(t, y) ↦ NormedSpace.exp (t • A) *ᵥ y` on `Fin n → 𝕜`
generated by a square matrix `A : Matrix (Fin n) (Fin n) 𝕜`. -/
@[expose] noncomputable def expFlow (A : Matrix (Fin n) (Fin n) 𝕜) : Flow ℝ (Fin n → 𝕜) where
  toFun t y := NormedSpace.exp (t • A) *ᵥ y
  cont' := by
    open scoped Matrix.Norms.Operator in
    have hexp : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • A)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact (hexp.comp continuous_fst).matrix_mulVec continuous_snd
  map_add' t₁ t₂ y := by
    rw [add_smul, Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_left t₁ |>.smul_right t₂),
      Matrix.mulVec_mulVec]
  map_zero' y := by rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

/-- Definitional unfolding of `Matrix.expFlow`. -/
lemma expFlow_def (A : Matrix (Fin n) (Fin n) 𝕜) :
    A.expFlow = ⟨fun t y ↦ NormedSpace.exp (t • A) *ᵥ y,
      A.expFlow.cont', A.expFlow.map_add', A.expFlow.map_zero'⟩ :=
  rfl

/-- Pointwise evaluation of `Matrix.expFlow`: `A.expFlow t y = NormedSpace.exp (t • A) *ᵥ y`. -/
@[simp, grind =]
lemma expFlow_apply (A : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ) (y : Fin n → 𝕜) :
    A.expFlow t y = NormedSpace.exp (t • A) *ᵥ y :=
  rfl

end ExpFlow

private lemma clm_flow_eq_of_hasDerivAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (z : ℝ → Fin n → ℝ) (hz : ∀ s : ℝ, HasDerivAt z (A *ᵥ z s) s) (t : ℝ) :
    A.mulVecLin.toContinuousLinearMap.flow t (z 0) = z t := by
  rw [ContinuousLinearMap.flow_apply]
  rcases le_total 0 t with ht | ht
  · exact (ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      (A := A.mulVecLin.toContinuousLinearMap) (z := z)
      (fun s _ ↦ (hz s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hz s).hasDerivWithinAt) ht).symm
  · have ht_neg : 0 ≤ -t := neg_nonneg.mpr ht
    have hrev : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ z (-u))
        ((-A.mulVecLin.toContinuousLinearMap) (z (-s))) s := by
      intro s
      have hcomp : HasDerivAt (z ∘ fun u : ℝ ↦ -u) (-(A *ᵥ z (-s))) s := by
        simpa using (hz (-s)).scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def, Matrix.neg_mulVec, smul_neg] using hcomp
    have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      (A := -A.mulVecLin.toContinuousLinearMap) (z := fun u ↦ z (-u))
      (fun s _ ↦ (hrev s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hrev s).hasDerivWithinAt) ht_neg
    simpa [smul_neg, neg_smul] using heq.symm

section
open scoped Matrix.Norms.Operator

private lemma hasDerivAt_expFlow {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (y : Fin n → 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ A.expFlow s y) (A *ᵥ A.expFlow t y) t := by
  have hexp := (_root_.hasDerivAt_exp_smul_const (𝕂 := ℝ) A t).congr_deriv
    (Commute.smul_right (Commute.refl A) t).exp_right.symm.eq
  let evalMulVec : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] (Fin n → 𝕜) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ y
        map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ y
        map_smul' := fun r M ↦ by
          ext i
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, RCLike.real_smul_eq_coe_mul,
            mul_assoc] }
  have hmul : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ y)
      ((A * NormedSpace.exp (t • A)) *ᵥ y) t :=
    evalMulVec.hasFDerivAt.comp_hasDerivAt t hexp
  simpa only [expFlow_apply, Matrix.mulVec_mulVec] using hmul

end

/-- For any real square matrix `A : Matrix (Fin n) (Fin n) ℝ`, the operator flow
`A.mulVecLin.toContinuousLinearMap.flow` agrees with `A.expFlow`. -/
theorem toContinuousLinearMap_flow_eq_expFlow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.mulVecLin.toContinuousLinearMap.flow = A.expFlow := by
  apply Flow.ext; intro t y
  simpa using clm_flow_eq_of_hasDerivAt A (fun s ↦ A.expFlow s y) (hasDerivAt_expFlow A y) t

private lemma exp_smul_mulVec_of_pow_eq_zero {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (N : Matrix (Fin n) (Fin n) 𝕜) {v : Fin n → 𝕜} {k : ℕ} (hk : (N ^ k) *ᵥ v = 0)
    (t : ℝ) :
    NormedSpace.exp (t • N) *ᵥ v =
      ∑ m ∈ Finset.range k, (((m.factorial⁻¹ : ℚ) : ℝ) * t ^ m) • ((N ^ m) *ᵥ v) := by
  have hpow_zero : ∀ m : ℕ, k ≤ m → (N ^ m) *ᵥ v = 0 := by
    intro m hm; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_add, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero]
  ext r
  have hmul_sum : HasSum
      (fun m : ℕ ↦ ∑ j : Fin n, ((m.factorial⁻¹ : ℚ) • ((t • N) ^ m) r j) * v j)
      (∑ j : Fin n, NormedSpace.exp (t • N) r j * v j) :=
    hasSum_sum fun j _ ↦ (Matrix.exp_series_hasSum_exp_apply (t • N) r j).mul_right (v j)
  have heq_term : ∀ m : ℕ,
      (∑ j : Fin n, ((m.factorial⁻¹ : ℚ) • ((t • N) ^ m) r j) * v j) =
        (((m.factorial⁻¹ : ℚ) : ℝ) * t ^ m) • ((N ^ m) *ᵥ v) r := by
    intro m
    have hsmul : (t • N) ^ m = (t ^ m : ℝ) • N ^ m := by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, pow_succ, ihm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
    rw [hsmul]
    simp only [Matrix.smul_apply, Rat.smul_def, RCLike.real_smul_eq_coe_mul, Matrix.mulVec,
      dotProduct, Finset.mul_sum, map_mul, map_ratCast]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  simp_rw [heq_term] at hmul_sum
  have hfin_sum : HasSum
      (fun m : ℕ ↦ (((m.factorial⁻¹ : ℚ) : ℝ) * t ^ m) • ((N ^ m) *ᵥ v) r)
      (∑ m ∈ Finset.range k, ((((m.factorial⁻¹ : ℚ) : ℝ) * t ^ m) • ((N ^ m) *ᵥ v)) r) := by
    refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm; simp [hpow_zero m hm]
  simpa [Matrix.mulVec, dotProduct, Finset.sum_apply] using hmul_sum.unique hfin_sum

private lemma isGenKoopmanEigenfunction_of_hasGenEigenvector_aux
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (ι : 𝕜 →+* ℂ)
    (hι_exp : ∀ x : 𝕜, ι (NormedSpace.exp x) = Complex.exp (ι x))
    (hι_real : ∀ t : ℝ, ι (t : 𝕜) = (t : ℂ))
    (A : Matrix (Fin n) (Fin n) 𝕜) {v : Fin n → 𝕜} {μ : 𝕜} {k : ℕ}
    (hv : Module.End.HasGenEigenvector (Aᵀ.mulVecLin : Module.End 𝕜 (Fin n → 𝕜)) μ k v) :
    A.expFlow.IsGenKoopmanEigenfunction (fun y ↦ ι (∑ r, v r * y r)) (ι μ) k := by
  have hk_pos : 1 ≤ k := by
    by_contra h; obtain rfl : k = 0 := by omega
    exact hv.2 (by simpa using hv.1)
  have hk_mem := Module.End.mem_genEigenspace_nat.mp hv.1
  rw [LinearMap.mem_ker] at hk_mem
  let N : Matrix (Fin n) (Fin n) 𝕜 := Aᵀ - μ • (1 : Matrix (Fin n) (Fin n) 𝕜)
  have hN_eq : ∀ u : Fin n → 𝕜,
      ((Aᵀ.mulVecLin - μ • (1 : Module.End 𝕜 (Fin n → 𝕜))) ^ k) u = (N ^ k) *ᵥ u := by
    clear hk_mem hv hk_pos
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      have hNu : (Aᵀ.mulVecLin - μ • (1 : Module.End 𝕜 (Fin n → 𝕜))) u = N *ᵥ u := by
        simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVecLin_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Matrix.one_mulVec]
      rw [pow_succ, pow_succ, ← Matrix.mulVec_mulVec]
      change ((Aᵀ.mulVecLin - μ • (1 : Module.End 𝕜 (Fin n → 𝕜))) ^ k)
        ((Aᵀ.mulVecLin - μ • (1 : Module.End 𝕜 (Fin n → 𝕜))) u) = (N ^ k) *ᵥ (N *ᵥ u)
      rw [ih, hNu]
  have hNk : (N ^ k) *ᵥ v = 0 := (hN_eq v).symm.trans hk_mem
  refine Flow.isGenKoopmanEigenfunction_iff_exists_poly.mpr ⟨hk_pos, fun y ↦ ?_⟩
  let p : Polynomial ℂ :=
    ∑ m ∈ Finset.range k,
      Polynomial.C (ι (((m.factorial⁻¹ : ℚ) : 𝕜) * (((N ^ m) *ᵥ v) ⬝ᵥ y))) * Polynomial.X ^ m
  have hp_deg : p.degree < (k : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun m hm ↦ ?_)
    rw [Finset.mem_range] at hm
    have hterm : (Polynomial.C (ι (((m.factorial⁻¹ : ℚ) : 𝕜) * (((N ^ m) *ᵥ v) ⬝ᵥ y))) *
        Polynomial.X ^ m).degree ≤ (m : WithBot ℕ) := by
      refine le_trans (Polynomial.degree_mul_le _ _) ?_
      rw [Polynomial.degree_X_pow]
      exact add_le_of_nonpos_left Polynomial.degree_C_le
    exact lt_of_le_of_lt hterm (WithBot.coe_lt_coe.mpr hm)
  have hp_eval : ∀ t : ℝ, ι (∑ r, v r * (A.expFlow t y) r) =
      Complex.exp (ι μ * (t : ℂ)) * p.eval (t : ℂ) := by
    intro t
    have hdot : (∑ r, v r * (A.expFlow t y) r) = (NormedSpace.exp (t • Aᵀ) *ᵥ v) ⬝ᵥ y := by
      calc
        (∑ r, v r * (A.expFlow t y) r) = v ⬝ᵥ (NormedSpace.exp (t • A) *ᵥ y) := rfl
        _ = (v ᵥ* NormedSpace.exp (t • A)) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
        _ = (v ᵥ* (NormedSpace.exp (t • A))ᵀᵀ) ⬝ᵥ y := by rw [Matrix.transpose_transpose]
        _ = ((NormedSpace.exp (t • A))ᵀ *ᵥ v) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
        _ = (NormedSpace.exp (t • Aᵀ) *ᵥ v) ⬝ᵥ y := by
          rw [← Matrix.exp_transpose, Matrix.transpose_smul]
    have hsplit : t • Aᵀ = (t • μ) • (1 : Matrix (Fin n) (Fin n) 𝕜) + t • N := by
      simp [N, smul_sub]
    have hcomm : Commute ((t • μ) • (1 : Matrix (Fin n) (Fin n) 𝕜)) (t • N) :=
      (Commute.one_left N).smul_left (t • μ) |>.smul_right t
    have hdiag1 : (t • μ) • (1 : Matrix (Fin n) (Fin n) 𝕜) =
        Matrix.diagonal (fun _ ↦ t • μ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hexp_v : NormedSpace.exp (t • Aᵀ) *ᵥ v =
        NormedSpace.exp (t • μ) • (NormedSpace.exp (t • N) *ᵥ v) := by
      rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, ← Matrix.mulVec_mulVec, hdiag1,
        Matrix.exp_diagonal]
      ext r; simp [Matrix.mulVec_diagonal]
    have hdot_exp : (NormedSpace.exp (t • Aᵀ) *ᵥ v) ⬝ᵥ y =
        NormedSpace.exp (t • μ) *
          ∑ m ∈ Finset.range k, (((m.factorial⁻¹ : ℚ) : 𝕜) * (t : 𝕜) ^ m) *
            (((N ^ m) *ᵥ v) ⬝ᵥ y) := by
      rw [hexp_v, exp_smul_mulVec_of_pow_eq_zero N hNk t]
      simp only [dotProduct, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        RCLike.real_smul_eq_coe_mul, map_mul, map_ratCast, map_pow]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hdot, hdot_exp, map_mul, hι_exp (t • μ), map_sum]
    have hmu : ι (t • μ) = ι μ * (t : ℂ) := by
      rw [RCLike.real_smul_eq_coe_mul, map_mul, hι_real t, mul_comm]
    rw [hmu]
    congr 1
    change ∑ x ∈ Finset.range k,
      ι (((x.factorial⁻¹ : ℚ) : 𝕜) * (t : 𝕜) ^ x * (((N ^ x) *ᵥ v) ⬝ᵥ y)) =
      (Polynomial.evalRingHom (t : ℂ)) p
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [hι_real t, mul_comm, mul_assoc]
  refine ⟨?_, p, hp_deg, hp_eval⟩
  have hfun : (fun t : ℝ ↦ ι (∑ r, v r * (A.expFlow t y) r)) =
      fun t : ℝ ↦ Complex.exp (ι μ * (t : ℂ)) * p.eval (t : ℂ) :=
    funext hp_eval
  rw [hfun]
  exact (Flow.contDiff_exp_mul (ι μ) k).mul (Flow.contDiff_poly_eval_ofReal p k)

private lemma exists_basis_hasGenEigenvector_of_iSup_eq_top
    {n : ℕ} {𝕜 : Type*} [Field 𝕜] (f : Module.End 𝕜 (Fin n → 𝕜))
    (h_top : ⨆ μ : 𝕜, f.maxGenEigenspace μ = ⊤) :
    ∃ (w : Module.Basis (Fin n) 𝕜 (Fin n → 𝕜)) (μ : Fin n → 𝕜) (k : Fin n → ℕ),
      ∀ i, f.HasGenEigenvector (μ i) (k i) (w i) := by
  classical
  have hf_indep : iSupIndep f.maxGenEigenspace := Module.End.independent_maxGenEigenspace f
  have hfin : {lam : 𝕜 | f.maxGenEigenspace lam ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep hf_indep
  let F : Finset 𝕜 := hfin.toFinset
  let W : F → Submodule 𝕜 (Fin n → 𝕜) := fun lam ↦ f.maxGenEigenspace lam.val
  have hW_indep : iSupIndep W := hf_indep.comp Subtype.coe_injective
  have hW_top : ⨆ lam : F, W lam = ⊤ := by
    rw [eq_top_iff]
    calc
      (⊤ : Submodule 𝕜 (Fin n → 𝕜)) = ⨆ lam : 𝕜, f.maxGenEigenspace lam := h_top.symm
      _ ≤ ⨆ lam : F, W lam := by
        refine iSup_le fun lam ↦ ?_
        by_cases hbot : f.maxGenEigenspace lam = ⊥
        · rw [hbot]; exact bot_le
        · exact le_iSup W ⟨lam, hfin.mem_toFinset.mpr hbot⟩
  let e_sum : (Π₀ lam : F, W lam) ≃ₗ[𝕜] (Fin n → 𝕜) := hW_indep.linearEquiv hW_top
  let b_lam (lam : F) : Module.Basis (Fin (Module.finrank 𝕜 (W lam))) 𝕜 (W lam) :=
    Module.finBasis 𝕜 (W lam)
  let b₀ : Module.Basis (Σ lam : F, Fin (Module.finrank 𝕜 (W lam))) 𝕜 (Fin n → 𝕜) :=
    (DFinsupp.basis b_lam).map e_sum
  have hcard : Fintype.card (Σ lam : F, Fin (Module.finrank 𝕜 (W lam))) = n := by
    have h := Module.finrank_eq_card_basis b₀; rw [Module.finrank_fin_fun] at h; exact h.symm
  let e_idx : Fin n ≃ Σ lam : F, Fin (Module.finrank 𝕜 (W lam)) :=
    (finCongr hcard.symm).trans (Fintype.equivFin _).symm
  let w : Module.Basis (Fin n) 𝕜 (Fin n → 𝕜) := b₀.reindex e_idx.symm
  let μ : Fin n → 𝕜 := fun i ↦ (e_idx i).1.val
  have hw_mem : ∀ i, w i ∈ f.maxGenEigenspace (μ i) := by
    intro i
    have hwi : w i = ((b_lam (e_idx i).1 (e_idx i).2 : W (e_idx i).1) : Fin n → 𝕜) := by
      dsimp only [w, b₀]
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply]
      have hDF : DFinsupp.basis b_lam (e_idx i) =
          DFinsupp.single (e_idx i).1 (b_lam (e_idx i).1 (e_idx i).2) := by
        refine Module.Basis.apply_eq_iff.mpr ?_; ext ⟨lam', y⟩
        by_cases h : (e_idx i).1 = lam'
        · subst h; simp [DFinsupp.basis, Finsupp.single_apply_left sigma_mk_injective]
        · have hne : (⟨lam', y⟩ : Σ lam : F, Fin (Module.finrank 𝕜 (W lam))) ≠ e_idx i :=
            fun h' ↦ h (congrArg Sigma.fst h'.symm)
          simp [DFinsupp.basis, h, Finsupp.single_eq_of_ne hne]
      rw [hDF]; dsimp only [e_sum]; rw [iSupIndep.linearEquiv_apply, DFinsupp.sumAddHom_single]; rfl
    rw [hwi]; exact (b_lam (e_idx i).1 (e_idx i).2).property
  have hex : ∀ i, ∃ m : ℕ, ((f - μ i • (1 : Module.End 𝕜 (Fin n → 𝕜))) ^ m) (w i) = 0 :=
    fun i ↦ (Module.End.mem_maxGenEigenspace f (μ i) (w i)).mp (hw_mem i)
  let k : Fin n → ℕ := fun i ↦ Nat.find (hex i)
  exact ⟨w, μ, k, fun i ↦
    ⟨Module.End.mem_genEigenspace_nat.mpr (Nat.find_spec (hex i)), w.ne_zero i⟩⟩

/-- **Complex linear-system generalized Koopman eigenfunction basis.** For any complex square
matrix `A : Matrix (Fin n) (Fin n) ℂ`, there exist a basis `w : Module.Basis (Fin n) ℂ (Fin n → ℂ)`
of generalized eigenvectors of `Aᵀ`, eigenvalues `μ : Fin n → ℂ`, and orders `k : Fin n → ℕ`
such that each linear functional `y ↦ ∑ r, w i r * y r` is a generalized Koopman eigenfunction
of `A.expFlow` with eigenvalue `μ i` and order `k i`. -/
theorem exists_basis_genKoopmanEigenfunctions {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (w : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (μ : Fin n → ℂ) (k : Fin n → ℕ),
      (∀ i, Module.End.HasGenEigenvector
        (Aᵀ.mulVecLin : Module.End ℂ (Fin n → ℂ)) (μ i) (k i) (w i)) ∧
      (∀ i, A.expFlow.IsGenKoopmanEigenfunction (fun y ↦ ∑ r, w i r * y r) (μ i) (k i)) := by
  obtain ⟨w, μ, k, hw⟩ := exists_basis_hasGenEigenvector_of_iSup_eq_top
    (Aᵀ.mulVecLin : Module.End ℂ (Fin n → ℂ))
    (Module.End.iSup_maxGenEigenspace_eq_top (Aᵀ.mulVecLin : Module.End ℂ (Fin n → ℂ)))
  refine ⟨w, μ, k, hw, fun i ↦ ?_⟩
  simpa using isGenKoopmanEigenfunction_of_hasGenEigenvector_aux
    (RingHom.id ℂ) (fun z ↦ congrFun Complex.exp_eq_exp_ℂ.symm z) (fun _ ↦ rfl) A (hw i)

/-- Transported version of `Matrix.exists_basis_genKoopmanEigenfunctions` on
`EuclideanSpace ℂ (Fin n)` along `(EuclideanSpace.equiv (Fin n) ℂ).symm`. -/
theorem exists_basis_genKoopmanEigenfunctions_euclidean {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (w : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (μ : Fin n → ℂ) (k : Fin n → ℕ),
      (∀ i, Module.End.HasGenEigenvector
        (Aᵀ.mulVecLin : Module.End ℂ (Fin n → ℂ)) (μ i) (k i) (w i)) ∧
      (∀ i, ((EuclideanSpace.equiv (Fin n) ℂ).symm.toHomeomorph.conjFlow
        A.expFlow).IsGenKoopmanEigenfunction (fun y ↦ ∑ r, w i r * y r) (μ i) (k i)) := by
  obtain ⟨w, μ, k, hw, hgen⟩ := exists_basis_genKoopmanEigenfunctions A
  refine ⟨w, μ, k, hw, fun i ↦ ?_⟩
  let e : (Fin n → ℂ) ≃ₜ EuclideanSpace ℂ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℂ).symm.toHomeomorph
  have hconj : _root_.Flow.IsSemiconjugacy e A.expFlow (e.conjFlow A.expFlow) :=
    e.isSemiconjugacy_conjFlow A.expFlow
  exact (Flow.IsGenKoopmanEigenfunction.comp_homeomorph_symm e hconj).mpr (hgen i)

/-- **Real split linear-system generalized Koopman eigenfunction basis.** If the characteristic
polynomial of `A : Matrix (Fin n) (Fin n) ℝ` splits over `ℝ`, then there exist a real basis
`w : Module.Basis (Fin n) ℝ (Fin n → ℝ)` of generalized eigenvectors of `Aᵀ`, real eigenvalues
`μ : Fin n → ℝ`, and orders `k : Fin n → ℕ` such that each complexified linear functional
`y ↦ ∑ r, (w i r * y r : ℂ)` is a generalized Koopman eigenfunction of `A.expFlow` with
eigenvalue `(μ i : ℂ)` and order `k i`. -/
theorem exists_real_basis_genKoopmanEigenfunctions {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.charpoly.Splits) :
    ∃ (w : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (μ : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, Module.End.HasGenEigenvector
        (Aᵀ.mulVecLin : Module.End ℝ (Fin n → ℝ)) (μ i) (k i) (w i)) ∧
      (∀ i, A.expFlow.IsGenKoopmanEigenfunction
        (fun y ↦ ∑ r, (w i r * y r : ℂ)) (μ i : ℂ) (k i)) := by
  have hsplit : (Aᵀ.mulVecLin : Module.End ℝ (Fin n → ℝ)).charpoly.Splits := by
    rw [charpoly_mulVecLin, Matrix.charpoly_transpose]
    exact hA
  obtain ⟨w, μ, k, hw⟩ := exists_basis_hasGenEigenvector_of_iSup_eq_top
    (Aᵀ.mulVecLin : Module.End ℝ (Fin n → ℝ))
    (Module.End.iSup_maxGenEigenspace_eq_top_of_charpoly_splits hsplit)
  refine ⟨w, μ, k, hw, fun i ↦ ?_⟩
  have hgen := isGenKoopmanEigenfunction_of_hasGenEigenvector_aux
    Complex.ofRealHom (fun x ↦ by rw [← Real.exp_eq_exp_ℝ]; exact Complex.ofReal_exp x)
    (fun _ ↦ rfl) A (hw i)
  simpa only [Complex.ofRealHom_eq_coe, Complex.ofReal_sum, Complex.ofReal_mul] using hgen

/-- Continuous-linear-map flow version of `Matrix.exists_real_basis_genKoopmanEigenfunctions`
for `A.mulVecLin.toContinuousLinearMap.flow`. -/
theorem exists_real_basis_genKoopmanEigenfunctions_clm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.charpoly.Splits) :
    ∃ (w : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (μ : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, Module.End.HasGenEigenvector
        (Aᵀ.mulVecLin : Module.End ℝ (Fin n → ℝ)) (μ i) (k i) (w i)) ∧
      (∀ i, A.mulVecLin.toContinuousLinearMap.flow.IsGenKoopmanEigenfunction
        (fun y ↦ ∑ r, (w i r * y r : ℂ)) (μ i : ℂ) (k i)) := by
  rw [toContinuousLinearMap_flow_eq_expFlow]
  exact exists_real_basis_genKoopmanEigenfunctions A hA

end Matrix

/-! ### 7. Concrete positive and negative witnesses -/

namespace Dynamics

/-- The `2 × 2` Jordan shear matrix `[[1, 1], [0, 1]]` over `ℝ`. -/
@[expose] def jordanShearTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![0, 1]]

private lemma jordanShearTwo_exp_apply (t : ℝ) (y : Fin 2 → ℝ) :
    jordanShearTwo.expFlow t y = ![Real.exp t * (y 0 + t * y 1), Real.exp t * y 1] := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  have hJ : jordanShearTwo = 1 + N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jordanShearTwo, N]
  have hN2 : N ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, sq, Matrix.mul_apply]
  have hsplit : t • jordanShearTwo = t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • N := by
    rw [hJ, smul_add]
  have hcomm : Commute (t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (t • N) :=
    (Commute.one_left N).smul_left t |>.smul_right t
  have hdiag1 : t • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ t) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hexp1 : NormedSpace.exp (t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Matrix.diagonal (fun _ : Fin 2 ↦ Real.exp t) := by
    rw [hdiag1, Matrix.exp_diagonal]; simp [Real.exp_eq_exp_ℝ]
  have hexpN : NormedSpace.exp (t • N) = 1 + t • N := by
    have hpow : ∀ m : ℕ, 2 ≤ m → (t • N) ^ m = 0 := by
      intro m hm
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [pow_add, smul_pow, smul_pow, hN2, smul_zero, mul_zero]
    rw [NormedSpace.exp_eq_tsum_rat]
    have hsum : HasSum (fun m : ℕ ↦ (m.factorial⁻¹ : ℚ) • (t • N) ^ m)
        (∑ m ∈ Finset.range 2, (m.factorial⁻¹ : ℚ) • (t • N) ^ m) :=
      hasSum_sum_of_ne_finset_zero fun m hm ↦ by
        rw [Finset.mem_range, not_lt] at hm; simp [hpow m hm]
    dsimp only
    rw [hsum.tsum_eq]
    simp [Finset.sum_range_succ]
  rw [Matrix.expFlow_apply, hsplit, Matrix.exp_add_of_commute _ _ hcomm, hexp1, hexpN]
  ext i
  fin_cases i
  · simp [N, Matrix.mulVec, dotProduct]; ring
  · simp [N, Matrix.mulVec, dotProduct]

/-- **Positive order-`1` witness for the `2 × 2` Jordan shear block**: coordinate `1`
(`y ↦ (y 1 : ℂ)`) is both an ordinary continuous-time Koopman eigenfunction and an order-`1`
generalized Koopman eigenfunction with eigenvalue `1`. -/
theorem jordanShearTwo_coord_one_eigenfunction :
    jordanShearTwo.expFlow.IsKoopmanEigenfunction (fun y ↦ (y 1 : ℂ)) 1 ∧
      jordanShearTwo.expFlow.IsGenKoopmanEigenfunction (fun y ↦ (y 1 : ℂ)) 1 1 := by
  have h1 : jordanShearTwo.expFlow.IsKoopmanEigenfunction (fun y ↦ (y 1 : ℂ)) 1 := by
    intro t y; rw [jordanShearTwo_exp_apply]; simp [Complex.ofReal_exp]
  exact ⟨h1, h1.isGenKoopmanEigenfunction_one⟩

/-- **Order-`2` vs. order-`1` witness for the `2 × 2` Jordan shear block**: coordinate `0`
(`y ↦ (y 0 : ℂ)`) is a generalized Koopman eigenfunction of `jordanShearTwo.expFlow` with
eigenvalue `1` and order `2`, yet is NOT an order-`1` generalized Koopman eigenfunction (nor an
ordinary Koopman eigenfunction) for any complex eigenvalue `μ : ℂ`. -/
theorem jordanShearTwo_coord_zero_order_two :
    jordanShearTwo.expFlow.IsGenKoopmanEigenfunction (fun y ↦ (y 0 : ℂ)) 1 2 ∧
      (∀ μ : ℂ, ¬ jordanShearTwo.expFlow.IsGenKoopmanEigenfunction (fun y ↦ (y 0 : ℂ)) μ 1) ∧
      (∀ μ : ℂ, ¬ jordanShearTwo.expFlow.IsKoopmanEigenfunction (fun y ↦ (y 0 : ℂ)) μ) := by
  have hord2 : jordanShearTwo.expFlow.IsGenKoopmanEigenfunction (fun y ↦ (y 0 : ℂ)) 1 2 := by
    refine Flow.isGenKoopmanEigenfunction_iff_exists_poly.mpr ⟨by decide, fun y ↦ ?_⟩
    let p : Polynomial ℂ := Polynomial.C (y 0 : ℂ) + Polynomial.C (y 1 : ℂ) * Polynomial.X
    have hp_deg : p.degree < ((2 : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by decide))) ?_)
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      rw [Polynomial.degree_X]
      exact lt_of_le_of_lt (add_le_of_nonpos_left Polynomial.degree_C_le)
        (WithBot.coe_lt_coe.mpr (by decide))
    have hp_eval : ∀ t : ℝ, ((jordanShearTwo.expFlow t y) 0 : ℂ) =
        Complex.exp ((1 : ℂ) * (t : ℂ)) * p.eval (t : ℂ) := by
      intro t; rw [jordanShearTwo_exp_apply]
      simp only [Matrix.cons_val_zero, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_add, one_mul, p, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X]
      ring
    have hfun : (fun t : ℝ ↦ ((jordanShearTwo.expFlow t y) 0 : ℂ)) =
        fun t : ℝ ↦ Complex.exp ((1 : ℂ) * (t : ℂ)) * p.eval (t : ℂ) :=
      funext hp_eval
    exact ⟨by rw [hfun]; exact (Flow.contDiff_exp_mul 1 2).mul (Flow.contDiff_poly_eval_ofReal p 2),
      p, hp_deg, hp_eval⟩
  have hnot_eig : ∀ μ : ℂ,
      ¬ jordanShearTwo.expFlow.IsKoopmanEigenfunction (fun y ↦ (y 0 : ℂ)) μ := by
    intro μ hμ; have h1 := hμ 1 ![0, 1]; rw [jordanShearTwo_exp_apply] at h1; simp at h1
  have hnot_ord1 : ∀ μ : ℂ,
      ¬ jordanShearTwo.expFlow.IsGenKoopmanEigenfunction (fun y ↦ (y 0 : ℂ)) μ 1 := fun μ hgen ↦
    hnot_eig μ ((Flow.isGenKoopmanEigenfunction_one_iff
      (φ := jordanShearTwo.expFlow) (ψ := fun y ↦ (y 0 : ℂ)) fun y ↦ (hgen.2 y).1).mp hgen)
  exact ⟨hord2, hnot_ord1, hnot_eig⟩

/-- Upper-triangular `2 × 2` matrix `[[1, 1], [0, 2]]` with distinct diagonal entries. -/
@[expose] def upperTriangularDistinctDiag : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![0, 2]]

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r : ℝ ↦ (f r : ℂ)) (f' : ℂ) s := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x := f s)).hasDerivAt.scomp s hf
  convert h using 1; all_goals first | rfl | simp

private lemma hasDerivAt_real_exp_two_mul (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u)) (2 * Real.exp (2 * s)) s := by
  have hmul : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
  have h := (Real.hasDerivAt_exp (2 * s)).scomp s hmul
  convert h using 1
  rfl

private lemma upperTriangularDistinctDiag_expFlow_e1 (t : ℝ) :
    upperTriangularDistinctDiag.expFlow t ![0, 1] =
      ![Real.exp (2 * t) - Real.exp t, Real.exp (2 * t)] := by
  let z : ℝ → Fin 2 → ℝ := fun s ↦ ![Real.exp (2 * s) - Real.exp s, Real.exp (2 * s)]
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (Matrix.mulVec upperTriangularDistinctDiag (z s)) s := by
    intro s
    have h2 := hasDerivAt_real_exp_two_mul s
    have h0 := h2.sub (Real.hasDerivAt_exp s)
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · refine h0.congr_deriv ?_
      simp [upperTriangularDistinctDiag, z, Matrix.mulVec, dotProduct]; ring
    · refine h2.congr_deriv ?_
      simp [upperTriangularDistinctDiag, z, Matrix.mulVec, dotProduct]
  have hz0 : z 0 = ![0, 1] := by ext i; fin_cases i <;> simp [z]
  have heq := Matrix.clm_flow_eq_of_hasDerivAt upperTriangularDistinctDiag z hz_deriv t
  rw [Matrix.toContinuousLinearMap_flow_eq_expFlow, hz0] at heq
  exact heq

/-- **Sharpness counterexample for upper-triangular ODEs without diagonal block compatibility**:
`upperTriangularDistinctDiag = [[1, 1], [0, 2]]` is upper triangular, yet coordinate `0` is NOT
a generalized Koopman eigenfunction of eigenvalue `1` and order `2` along
`upperTriangularDistinctDiag.expFlow`. -/
theorem not_isGenKoopmanEigenfunction_upperTriangular_distinct_diag :
    (∀ i j : Fin 2, j < i → upperTriangularDistinctDiag i j = 0) ∧
      ¬ upperTriangularDistinctDiag.expFlow.IsGenKoopmanEigenfunction
        (fun y ↦ (y 0 : ℂ)) 1 2 := by
  refine ⟨fun i j hij ↦ ?_, fun hgen ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [upperTriangularDistinctDiag]
  · have h0 := (hgen.2 ![0, 1]).2 0
    have hfun : (fun s : ℝ ↦ ((upperTriangularDistinctDiag.expFlow s ![0, 1]) 0 : ℂ)) =
        fun s : ℝ ↦ ((Real.exp (2 * s) - Real.exp s : ℝ) : ℂ) := by
      ext s; rw [upperTriangularDistinctDiag_expFlow_e1]; simp
    rw [hfun, Flow.iteratedDerivShift_succ, Flow.iteratedDerivShift_succ,
      Flow.iteratedDerivShift_zero] at h0
    have hdsub : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r) - Real.exp r)
        (2 * Real.exp (2 * s) - Real.exp s) s :=
      fun s ↦ (hasDerivAt_real_exp_two_mul s).sub (Real.hasDerivAt_exp s)
    have hstep1 : (fun s : ℝ ↦
        deriv (fun r : ℝ ↦ ((Real.exp (2 * r) - Real.exp r : ℝ) : ℂ)) s -
          1 * ((Real.exp (2 * s) - Real.exp s : ℝ) : ℂ)) =
        fun s : ℝ ↦ ((Real.exp (2 * s) : ℝ) : ℂ) := by
      ext s; rw [(hasDerivAt_ofReal_comp (hdsub s)).deriv]; push_cast; ring
    rw [hstep1, (hasDerivAt_ofReal_comp (hasDerivAt_real_exp_two_mul 0)).deriv,
      (hasDerivAt_ofReal_comp (hdsub 0)).deriv] at h0
    norm_num at h0

/-- The `2 × 2` planar harmonic oscillator matrix `[[0, -1], [1, 0]]`. -/
@[expose] def planarHarmonicOscillator : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0]]

private lemma planarHarmonicOscillator_expFlow_apply (t : ℝ) (y : Fin 2 → ℝ) :
    planarHarmonicOscillator.expFlow t y =
      ![Real.cos t * y 0 - Real.sin t * y 1, Real.sin t * y 0 + Real.cos t * y 1] := by
  let z : ℝ → Fin 2 → ℝ :=
    fun s ↦ ![Real.cos s * y 0 - Real.sin s * y 1, Real.sin s * y 0 + Real.cos s * y 1]
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (Matrix.mulVec planarHarmonicOscillator (z s)) s := by
    intro s
    have h0 := ((Real.hasDerivAt_cos s).mul_const (y 0)).sub
      ((Real.hasDerivAt_sin s).mul_const (y 1))
    have h1 := ((Real.hasDerivAt_sin s).mul_const (y 0)).add
      ((Real.hasDerivAt_cos s).mul_const (y 1))
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · refine h0.congr_deriv ?_
      simp [planarHarmonicOscillator, z, Matrix.mulVec, dotProduct]; ring
    · refine h1.congr_deriv ?_
      simp [planarHarmonicOscillator, z, Matrix.mulVec, dotProduct]; ring
  have hz0 : z 0 = y := by ext i; fin_cases i <;> simp [z]
  have heq := Matrix.clm_flow_eq_of_hasDerivAt planarHarmonicOscillator z hz_deriv t
  rw [Matrix.toContinuousLinearMap_flow_eq_expFlow, hz0] at heq
  exact heq

/-- **Planar harmonic oscillator complex Koopman eigenfunction witness**: over `ℝ`,
`planarHarmonicOscillator` has no real eigenvalues, yet the complex observable
`y ↦ (y 0 : ℂ) - Complex.I * (y 1 : ℂ)` is a continuous-time Koopman eigenfunction of
`planarHarmonicOscillator.expFlow` with eigenvalue `-Complex.I`. -/
theorem planarHarmonicOscillator_complex_eigenfunction :
    (∀ μ : ℝ, ¬ Module.End.HasEigenvalue
      (planarHarmonicOscillator.mulVecLin : Module.End ℝ (Fin 2 → ℝ)) μ) ∧
      planarHarmonicOscillator.expFlow.IsKoopmanEigenfunction
        (fun y ↦ (y 0 : ℂ) - Complex.I * (y 1 : ℂ)) (-Complex.I) := by
  refine ⟨fun μ hμ ↦ ?_, fun t y ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have h0 : -v 1 = μ * v 0 := by
      simpa [planarHarmonicOscillator, Matrix.mulVec, dotProduct] using
        congrFun hv.apply_eq_smul 0
    have h1 : v 0 = μ * v 1 := by
      simpa [planarHarmonicOscillator, Matrix.mulVec, dotProduct] using
        congrFun hv.apply_eq_smul 1
    have hv1_zero : v 1 = 0 := by
      have hsq : (μ ^ 2 + 1) * v 1 = 0 := by
        calc
          (μ ^ 2 + 1) * v 1 = μ * (μ * v 1) + v 1 := by ring
          _ = μ * v 0 + v 1 := by rw [← h1]
          _ = -v 1 + v 1 := by rw [h0]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hsq).resolve_left (by positivity)
    have hv0_zero : v 0 = 0 := by rw [h1, hv1_zero, mul_zero]
    exact hv.2 (funext fun i ↦ by fin_cases i <;> simp [hv0_zero, hv1_zero])
  · rw [planarHarmonicOscillator_expFlow_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [neg_mul, mul_comm Complex.I (t : ℂ), Complex.exp_neg, Complex.exp_mul_I]
    have hinv : (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I)⁻¹ =
        Complex.cos (t : ℂ) - Complex.sin (t : ℂ) * Complex.I := by
      refine (eq_inv_of_mul_eq_one_right ?_).symm
      calc
        (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I) *
            (Complex.cos (t : ℂ) - Complex.sin (t : ℂ) * Complex.I)
            = Complex.cos (t : ℂ) ^ 2 - Complex.I ^ 2 * Complex.sin (t : ℂ) ^ 2 := by ring
        _ = Complex.cos (t : ℂ) ^ 2 + Complex.sin (t : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
        _ = 1 := Complex.cos_sq_add_sin_sq (t : ℂ)
    rw [hinv]
    linear_combination -Complex.I_mul_I * (Complex.sin (t : ℂ) * (y 1 : ℂ))

/-- **Non-smooth topological conjugacy witness**: conjugating `jordanShearTwo.expFlow` by the
piecewise-quadratic homeomorphism `h(y₀, y₁) = (sign(y₀) y₀², y₁)` (whose inverse
`h⁻¹(z₀, z₁) = (sign(z₀) √|z₀|, z₁)` fails to be differentiable at `0`) yields a continuous flow on
`Fin 2 → ℝ` admitting `(z₀, z₁) ↦ (h⁻¹(z₀, z₁)₀ : ℂ)` as an order-`2` generalized Koopman
eigenfunction with eigenvalue `1`. -/
example :
    let f : ℝ → ℝ := fun x ↦ if 0 ≤ x then x ^ 2 else -(x ^ 2)
    let g : ℝ → ℝ := fun y ↦ if 0 ≤ y then Real.sqrt y else -Real.sqrt (-y)
    let h : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
      { toFun := fun y ↦ ![f (y 0), y 1]
        invFun := fun y ↦ ![g (y 0), y 1]
        left_inv := fun y ↦ by
          ext i; fin_cases i
          · dsimp only [Matrix.cons_val_zero, f, g]
            by_cases hx : 0 ≤ y 0
            · simp [hx, sq_nonneg (y 0), Real.sqrt_sq hx]
            · have hxlt : y 0 < 0 := lt_of_not_ge hx
              have hx2 : ¬ (0 ≤ -(y 0 ^ 2)) := by nlinarith [sq_pos_of_neg hxlt]
              simp [hx, hx2, Real.sqrt_sq_eq_abs, abs_of_neg hxlt]
          · simp
        right_inv := fun y ↦ by
          ext i; fin_cases i
          · dsimp only [Matrix.cons_val_zero, f, g]
            by_cases hy : 0 ≤ y 0
            · simp [hy, Real.sqrt_nonneg (y 0), Real.sq_sqrt hy]
            · have hylt : y 0 < 0 := lt_of_not_ge hy
              have hs : ¬ (0 ≤ -Real.sqrt (-y 0)) := by
                have := Real.sqrt_pos.mpr (neg_pos.mpr hylt); linarith
              simp [hy, hs, Real.sq_sqrt (neg_nonneg.mpr hylt.le)]
          · simp
        continuous_toFun := by
          have hf_cont : Continuous f := continuous_if_le continuous_const continuous_id
            (continuous_id.pow 2).continuousOn (continuous_id.pow 2).neg.continuousOn
            (fun x hx ↦ by simp [← hx])
          exact continuous_pi fun i ↦ by
            fin_cases i <;> [exact hf_cont.comp (continuous_apply 0); exact continuous_apply 1]
        continuous_invFun := by
          have hg_cont : Continuous g := continuous_if_le continuous_const continuous_id
            Real.continuous_sqrt.continuousOn
            (Real.continuous_sqrt.comp continuous_neg).neg.continuousOn
            (fun y hy ↦ by simp [← hy])
          exact continuous_pi fun i ↦ by
            fin_cases i <;> [exact hg_cont.comp (continuous_apply 0); exact continuous_apply 1] }
    (h.conjFlow jordanShearTwo.expFlow).IsGenKoopmanEigenfunction
      (fun y ↦ (g (y 0) : ℂ)) 1 2 := by
  intro f g h
  have hobs : (fun y : Fin 2 → ℝ ↦ (g (y 0) : ℂ)) = (fun y : Fin 2 → ℝ ↦ (y 0 : ℂ)) ∘ h.symm := by
    ext y; simp [h]
  rw [hobs]
  exact (Flow.IsGenKoopmanEigenfunction.comp_homeomorph_symm h
    (h.isSemiconjugacy_conjFlow jordanShearTwo.expFlow)).mpr jordanShearTwo_coord_zero_order_two.1

end Dynamics
