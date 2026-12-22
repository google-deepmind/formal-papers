module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two-Dimensional Rectangular Dirichlet Laplacian and Weighted Discrete $L_2$ Space

This module develops the canonical weighted discrete $L_2$ Hilbert space on finite grids, the
two-dimensional rectangular five-point finite-difference Dirichlet Laplacian on `Fin m₁ × Fin m₂`
with step sizes `h₁, h₂`, and its spectral, positivity, and consistency theory:

1. **Weighted discrete $L_2$ space** (`NumericalAnalysis.DiscreteL2Space`):
   functions `ι → ℝ` equipped with `AddCommGroup` and `Module ℝ` for arbitrary weight `w : ℝ`,
   and under `[Fintype ι] [Fact (0 < w)]` with `NormedAddCommGroup`, `InnerProductSpace ℝ`
   (`⟪u, v⟫_ℝ = w * ∑ p : ι, u p * v p`, `‖u‖ ^ 2 = w * ∑ p : ι, u p ^ 2`), `CompleteSpace`,
   `FiniteDimensional ℝ`, and the scaling isometry
   `DiscreteL2Space.euclideanEquiv : DiscreteL2Space ι w ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι`.
2. **2D rectangular Dirichlet Laplacian**:
   the Kronecker-sum matrix `dirichletLaplacian2DMatrix`, the explicit five-point zero-extended
   stencil `dirichletLaplacian2DApply`, the equivalence
   `mulVec_dirichletLaplacian2DMatrix_eq_dirichletLaplacian2DApply`, and the bounded Hilbert-space
   operator `dirichletLaplacian2DCLM` on `DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)`.
3. **Self-adjointness, exact coercivity, and strict positivity**:
   symmetry and self-adjointness, the sharp DST-I spectral coercivity lower bound
   `((4 / h₁ ^ 2) * sin(π / (2(m₁ + 1))) ^ 2 + (4 / h₂ ^ 2) * sin(π / (2(m₂ + 1))) ^ 2) * ‖u‖ ^ 2`
   `≤ ⟪L u, u⟫_ℝ`, `IsStrictlyPositive`, and the exact `Matrix.PosDef` characterization for
   `m₁, m₂ ≥ 1`.
4. **Second-order $\mathcal{O}(h_1^2 + h_2^2)$ truncation consistency on $[0, 1]^2$**:
   a 1D third-order Lagrange Taylor bound `centeredSecondDiff_sub_iteratedDeriv_two_le` and the
   2D uniform error bound `(M₄ / 12) * (h₁ ^ 2 + h₂ ^ 2)` under homogeneous Dirichlet boundary
   conditions on $\partial([0, 1]^2)$.
5. **Non-vacuity and sharpness witnesses**:
   explicit `2 × 2` stencil evaluations, strict positivity for `m₁ = m₂ = 2, h₁ = h₂ = 1 / 3`,
   biquadratic exactness, and `h₁ = 0` / wrong-sign degeneracy checks.
6. **Unscaled 2D Dirichlet Poisson Kronecker matrix and five-point sparsity**:
   the general five-point grid sparsity bound
   `PaperLib.NumericalAnalysis.nnz_le_of_fivePoint_support`, the unscaled Kronecker-sum matrix
   `PaperLib.NumericalAnalysis.poissonKronecker2D`, its mesh-scaling relation with
   `NumericalAnalysis.dirichletLaplacian2DMatrix`, symmetry, positive definiteness, Z-matrix,
   Stieltjes, nonsingular M-matrix, and strict `< 5 * (m₁ * m₂)` sparsity properties.

## Main declarations

* `NumericalAnalysis.DiscreteL2Space`, `NumericalAnalysis.DiscreteL2Space.euclideanEquiv`,
  `NumericalAnalysis.DiscreteL2Space.inner_eq_sum`,
  `NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum`.
* `Matrix.kroneckerSum_mulVec_apply`, `Matrix.dotProduct_kroneckerSum_mulVec`.
* `NumericalAnalysis.dirichletLaplacian2DMatrix`, `NumericalAnalysis.dirichletLaplacian2DApply`,
  `NumericalAnalysis.mulVec_dirichletLaplacian2DMatrix_eq_dirichletLaplacian2DApply`,
  `NumericalAnalysis.dirichletLaplacian2DCLM`.
* `NumericalAnalysis.isSymm_dirichletLaplacian2DMatrix`,
  `NumericalAnalysis.isSelfAdjoint_dirichletLaplacian2DCLM`,
  `NumericalAnalysis.dotProduct_dirichletLaplacian2DMatrix_ge`,
  `NumericalAnalysis.posDef_dirichletLaplacian2DMatrix_iff`,
  `NumericalAnalysis.inner_dirichletLaplacian2DCLM_ge`,
  `NumericalAnalysis.isStrictlyPositive_dirichletLaplacian2DCLM`.
* `NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le`,
  `NumericalAnalysis.dirichletLaplacian2DApply_consistency`.
* `NumericalAnalysis.dirichletLaplacian2DApply_two_unitImpulse`,
  `NumericalAnalysis.dirichletLaplacian2DApply_two_const`,
  `NumericalAnalysis.isStrictlyPositive_dirichletLaplacian2DCLM_two`,
  `NumericalAnalysis.dirichletLaplacian2DApply_biquadratic_exact`,
  `NumericalAnalysis.not_posDef_dirichletLaplacian2DMatrix_zero_zero`,
  `NumericalAnalysis.posDef_dirichletLaplacian2DMatrix_zero_one_and_degenerate_coupling`,
  `NumericalAnalysis.not_posDef_neg_dirichletLaplacian2DMatrix_one_one`.
* `PaperLib.NumericalAnalysis.nnz_le_of_fivePoint_support`,
  `PaperLib.NumericalAnalysis.poissonKronecker2D`,
  `PaperLib.NumericalAnalysis.poissonKronecker2D_def`,
  `PaperLib.NumericalAnalysis.poissonKronecker2D_apply`,
  `PaperLib.NumericalAnalysis.poissonKronecker2D_eq_add_kronecker`,
  `PaperLib.NumericalAnalysis.smul_dirichletLaplacian2DMatrix_eq_poissonKronecker2D`,
  `PaperLib.NumericalAnalysis.isSymm_poissonKronecker2D`,
  `PaperLib.NumericalAnalysis.posDef_poissonKronecker2D`,
  `PaperLib.NumericalAnalysis.isZMatrix_poissonKronecker2D`,
  `PaperLib.NumericalAnalysis.isStieltjes_poissonKronecker2D`,
  `PaperLib.NumericalAnalysis.isNonsingularMMatrix_poissonKronecker2D`,
  `PaperLib.NumericalAnalysis.nnz_poissonKronecker2D_lt`.

## References

* Petr N. Vabishchevich, *Approximate solution of the Cauchy problem for a first-order
  integrodifferential equation with solution derivative memory*, arXiv:2111.05121 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Kronecker InnerProductSpace Matrix Interval

namespace Matrix

/-- Componentwise action of a Kronecker sum `kroneckerSum A B` on a product-indexed vector `u`:
`(kroneckerSum A B *ᵥ u) (i₁, i₂)` is the sum of the `A`-action on the `i₂`-slice and the
`B`-action on the `i₁`-slice. -/
theorem kroneckerSum_mulVec_apply {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (u : m × n → R) (i₁ : m) (i₂ : n) :
    (kroneckerSum A B *ᵥ u) (i₁, i₂) =
      (A *ᵥ (fun j₁ ↦ u (j₁, i₂))) i₁ + (B *ᵥ (fun j₂ ↦ u (i₁, j₂))) i₂ := by
  rw [kroneckerSum_def, add_mulVec, Pi.add_apply]
  have h1 : ((A ⊗ₖ (1 : Matrix n n R)) *ᵥ u) (i₁, i₂) = (A *ᵥ (fun j₁ ↦ u (j₁, i₂))) i₁ := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    simp
  have h2 : (((1 : Matrix m m R) ⊗ₖ B) *ᵥ u) (i₁, i₂) = (B *ᵥ (fun j₂ ↦ u (i₁, j₂))) i₂ := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro j₁ _ hj₁
      simp [Ne.symm hj₁]
    · intro hi₁
      exact (hi₁ (Finset.mem_univ i₁)).elim
  rw [h1, h2]

/-- Slice decomposition of the quadratic form of a Kronecker sum:
`u ⬝ᵥ (kroneckerSum A B *ᵥ u)` decomposes into the sum of slice quadratic forms of `A` over `n`
and of `B` over `m`. -/
theorem dotProduct_kroneckerSum_mulVec {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (u : m × n → R) :
    dotProduct u (kroneckerSum A B *ᵥ u) =
      (∑ i₂ : n, dotProduct (fun i₁ ↦ u (i₁, i₂)) (A *ᵥ fun i₁ ↦ u (i₁, i₂))) +
        (∑ i₁ : m, dotProduct (fun i₂ ↦ u (i₁, i₂)) (B *ᵥ fun i₂ ↦ u (i₁, i₂))) := by
  simp only [dotProduct, Fintype.sum_prod_type, kroneckerSum_mulVec_apply, mul_add,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]

end Matrix

namespace NumericalAnalysis

/-! ### 1. Weighted Discrete $L_2$ Hilbert Space -/

/-- Canonical finite-grid weighted $L_2$ space on index type `ι` with mesh weight `w : ℝ`.
As a vector space over `ℝ` (`AddCommGroup`, `Module ℝ`), it consists of functions `ι → ℝ` for
every `w : ℝ`. When `[Fintype ι] [Fact (0 < w)]`, it carries the weighted inner product
`⟪u, v⟫_ℝ = w * ∑ p : ι, u p * v p` and induced Hilbert space structure. -/
structure DiscreteL2Space (ι : Type*) (w : ℝ) where
  /-- The underlying grid function `ι → ℝ`. -/
  toFun : ι → ℝ

namespace DiscreteL2Space

section VectorSpace

variable {ι : Type*} {w : ℝ}

/-- Coercion from `DiscreteL2Space ι w` to functions `ι → ℝ`. -/
instance instFunLike : FunLike (DiscreteL2Space ι w) ι ℝ where
  coe := DiscreteL2Space.toFun
  coe_injective := by rintro ⟨_⟩ ⟨_⟩ rfl; rfl

/-- Two elements of `DiscreteL2Space ι w` are equal iff they agree at every grid point. -/
@[ext]
theorem ext {u v : DiscreteL2Space ι w} (h : ∀ p : ι, u p = v p) : u = v :=
  DFunLike.ext u v h

/-- Coercion of `DiscreteL2Space.mk f` to `ι → ℝ` is `f`. -/
theorem coe_mk (f : ι → ℝ) : ⇑(⟨f⟩ : DiscreteL2Space ι w) = f :=
  rfl

@[simp, grind =]
theorem mk_apply (f : ι → ℝ) (p : ι) : (⟨f⟩ : DiscreteL2Space ι w) p = f p :=
  rfl

/-- Unfolding `DiscreteL2Space.toFun` to function coercion. -/
theorem toFun_eq_coe (u : DiscreteL2Space ι w) : u.toFun = u :=
  rfl

/-- Zero element of `DiscreteL2Space ι w`. -/
instance instZero : Zero (DiscreteL2Space ι w) := ⟨⟨0⟩⟩

/-- Pointwise addition on `DiscreteL2Space ι w`. -/
instance instAdd : Add (DiscreteL2Space ι w) := ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩

/-- Pointwise negation on `DiscreteL2Space ι w`. -/
instance instNeg : Neg (DiscreteL2Space ι w) := ⟨fun u ↦ ⟨-u.toFun⟩⟩

/-- Pointwise subtraction on `DiscreteL2Space ι w`. -/
instance instSub : Sub (DiscreteL2Space ι w) := ⟨fun u v ↦ ⟨u.toFun - v.toFun⟩⟩

/-- Pointwise `ℕ`-scalar multiplication on `DiscreteL2Space ι w`. -/
instance instSMulNat : SMul ℕ (DiscreteL2Space ι w) := ⟨fun n u ↦ ⟨n • u.toFun⟩⟩

/-- Pointwise `ℤ`-scalar multiplication on `DiscreteL2Space ι w`. -/
instance instSMulInt : SMul ℤ (DiscreteL2Space ι w) := ⟨fun n u ↦ ⟨n • u.toFun⟩⟩

/-- Pointwise `ℝ`-scalar multiplication on `DiscreteL2Space ι w`. -/
instance instSMulReal : SMul ℝ (DiscreteL2Space ι w) := ⟨fun r u ↦ ⟨r • u.toFun⟩⟩

@[simp, grind =]
theorem zero_apply (p : ι) : (0 : DiscreteL2Space ι w) p = 0 :=
  rfl

@[simp, grind =]
theorem add_apply (u v : DiscreteL2Space ι w) (p : ι) : (u + v) p = u p + v p :=
  rfl

@[simp, grind =]
theorem neg_apply (u : DiscreteL2Space ι w) (p : ι) : (-u) p = -u p :=
  rfl

@[simp, grind =]
theorem sub_apply (u v : DiscreteL2Space ι w) (p : ι) : (u - v) p = u p - v p :=
  rfl

@[simp, grind =]
theorem smul_apply (r : ℝ) (u : DiscreteL2Space ι w) (p : ι) : (r • u) p = r * u p :=
  rfl

/-- Additive commutative group structure on `DiscreteL2Space ι w` for arbitrary `w : ℝ`. -/
instance instAddCommGroup : AddCommGroup (DiscreteL2Space ι w) :=
  Function.Injective.addCommGroup DiscreteL2Space.toFun
    (fun _ _ h ↦ DiscreteL2Space.ext (congrFun h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space (`Module ℝ`) structure on `DiscreteL2Space ι w` for arbitrary `w : ℝ`. -/
instance instModule : Module ℝ (DiscreteL2Space ι w) :=
  Function.Injective.module ℝ
    (AddMonoidHom.mk' DiscreteL2Space.toFun fun _ _ ↦ rfl)
    (fun _ _ h ↦ DiscreteL2Space.ext (congrFun h))
    (fun _ _ ↦ rfl)

/-- Canonical `ℝ`-linear equivalence between `DiscreteL2Space ι w` and `ι → ℝ`. -/
def toFunLinearEquiv : DiscreteL2Space ι w ≃ₗ[ℝ] (ι → ℝ) where
  toFun := DiscreteL2Space.toFun
  invFun := DiscreteL2Space.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `DiscreteL2Space.toFunLinearEquiv`. -/
theorem toFunLinearEquiv_def :
    (toFunLinearEquiv (ι := ι) (w := w) : DiscreteL2Space ι w ≃ₗ[ℝ] (ι → ℝ)) =
      { toFun := DiscreteL2Space.toFun
        invFun := DiscreteL2Space.mk
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :=
  rfl

@[simp, grind =]
theorem toFunLinearEquiv_apply (u : DiscreteL2Space ι w) (p : ι) :
    toFunLinearEquiv u p = u p :=
  rfl

@[simp, grind =]
theorem toFunLinearEquiv_symm_apply (f : ι → ℝ) (p : ι) :
    (toFunLinearEquiv (ι := ι) (w := w)).symm f p = f p :=
  rfl

/-- Finite-dimensionality of `DiscreteL2Space ι w` over `ℝ` when `ι` is finite. -/
instance instFiniteDimensional [Finite ι] : FiniteDimensional ℝ (DiscreteL2Space ι w) :=
  Module.Finite.equiv (toFunLinearEquiv (ι := ι) (w := w)).symm

/-- Linear scaling map `u ↦ (p ↦ √w * u p)` from `DiscreteL2Space ι w` into
`EuclideanSpace ℝ ι`. -/
noncomputable def toEuclideanLinear (ι : Type*) (w : ℝ) :
    DiscreteL2Space ι w →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun u := WithLp.toLp 2 fun p ↦ Real.sqrt w * u p
  map_add' u v := by
    ext p
    simp [mul_add]
  map_smul' r u := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, smul_apply, RingHom.id_apply]
    ring

/-- Definitional unfolding of `DiscreteL2Space.toEuclideanLinear`. -/
theorem toEuclideanLinear_def :
    toEuclideanLinear ι w =
      { toFun := fun u ↦ WithLp.toLp 2 fun p ↦ Real.sqrt w * u p
        map_add' := fun u v ↦ by ext p; simp [mul_add]
        map_smul' := fun r u ↦ by
          ext p
          simp only [PiLp.smul_apply, smul_eq_mul, smul_apply, RingHom.id_apply]
          ring } :=
  rfl

@[simp, grind =]
theorem toEuclideanLinear_apply (u : DiscreteL2Space ι w) (p : ι) :
    toEuclideanLinear ι w u p = Real.sqrt w * u p :=
  rfl

/-- Injectivity of `DiscreteL2Space.toEuclideanLinear` when `0 < w`. -/
theorem toEuclideanLinear_injective [Fact (0 < w)] :
    Function.Injective (toEuclideanLinear ι w) := by
  intro u v huv
  ext p
  have hw : 0 < Real.sqrt w := Real.sqrt_pos.mpr Fact.out
  have hp : Real.sqrt w * u p = Real.sqrt w * v p := by
    simpa [toEuclideanLinear_apply] using congrArg (fun x : EuclideanSpace ℝ ι ↦ x p) huv
  exact mul_left_cancel₀ hw.ne' hp

end VectorSpace

section HilbertSpace

variable {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]

/-- Normed additive commutative group structure on `DiscreteL2Space ι w` induced by
`toEuclideanLinear` when `0 < w`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (DiscreteL2Space ι w) :=
  fast_instance% NormedAddCommGroup.induced _ _
    (toEuclideanLinear ι w) toEuclideanLinear_injective

/-- Real inner product space structure on `DiscreteL2Space ι w` induced by `toEuclideanLinear`
when `0 < w`. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (DiscreteL2Space ι w) :=
  fast_instance% InnerProductSpace.induced (toEuclideanLinear ι w)

/-- Weighted `L^2` inner product formula: `⟪u, v⟫_ℝ = w * ∑ p : ι, u p * v p`. -/
theorem inner_eq_sum (u v : DiscreteL2Space ι w) :
    ⟪u, v⟫_ℝ = w * ∑ p : ι, u p * v p := by
  have hw : 0 ≤ w := (Fact.out : 0 < w).le
  change ⟪toEuclideanLinear ι w u, toEuclideanLinear ι w v⟫_ℝ = w * ∑ p : ι, u p * v p
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, toEuclideanLinear_apply]
  have hsq : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw
  calc (Real.sqrt w * v p) * (Real.sqrt w * u p)
      = (Real.sqrt w * Real.sqrt w) * (u p * v p) := by ring
    _ = w * (u p * v p) := by rw [hsq]

/-- Weighted `L^2` inner product expressed as `w * dotProduct u v`. -/
theorem inner_eq_dotProduct (u v : DiscreteL2Space ι w) :
    ⟪u, v⟫_ℝ = w * dotProduct u v :=
  inner_eq_sum u v

/-- Weighted `L^2` squared norm formula: `‖u‖ ^ 2 = w * ∑ p : ι, u p ^ 2`. -/
theorem norm_sq_eq_sum (u : DiscreteL2Space ι w) :
    ‖u‖ ^ 2 = w * ∑ p : ι, u p ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  simp only [sq]

/-- Linear isometric equivalence `DiscreteL2Space ι w ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι` scaling each
grid value by `√w`. -/
noncomputable def euclideanEquiv : DiscreteL2Space ι w ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toLinearEquiv :=
    { toLinearMap := toEuclideanLinear ι w
      invFun := fun y ↦ ⟨fun p ↦ (Real.sqrt w)⁻¹ * y p⟩
      left_inv := fun u ↦ by
        ext p
        have hsqrt : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr Fact.out).ne'
        simp [toEuclideanLinear_apply, inv_mul_cancel_left₀ hsqrt]
      right_inv := fun y ↦ by
        ext p
        have hsqrt : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr Fact.out).ne'
        simp [toEuclideanLinear_apply, mul_inv_cancel_left₀ hsqrt] }
  norm_map' _ := rfl

/-- Definitional unfolding of `DiscreteL2Space.euclideanEquiv`. -/
theorem euclideanEquiv_def :
    (euclideanEquiv (ι := ι) (w := w) : DiscreteL2Space ι w ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) =
      { toLinearEquiv :=
          { toLinearMap := toEuclideanLinear ι w
            invFun := fun y ↦ ⟨fun p ↦ (Real.sqrt w)⁻¹ * y p⟩
            left_inv := fun u ↦ by
              ext p
              have hsqrt : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr Fact.out).ne'
              simp [toEuclideanLinear_apply, inv_mul_cancel_left₀ hsqrt]
            right_inv := fun y ↦ by
              ext p
              have hsqrt : Real.sqrt w ≠ 0 := (Real.sqrt_pos.mpr Fact.out).ne'
              simp [toEuclideanLinear_apply, mul_inv_cancel_left₀ hsqrt] }
        norm_map' := fun _ ↦ rfl } :=
  rfl

@[simp, grind =]
theorem euclideanEquiv_apply (u : DiscreteL2Space ι w) (p : ι) :
    euclideanEquiv u p = Real.sqrt w * u p :=
  rfl

@[simp, grind =]
theorem euclideanEquiv_symm_apply (y : EuclideanSpace ℝ ι) (p : ι) :
    (euclideanEquiv (ι := ι) (w := w)).symm y p = (Real.sqrt w)⁻¹ * y p :=
  rfl

/-- Completeness of `DiscreteL2Space ι w` under `[Fintype ι] [Fact (0 < w)]`. -/
instance instCompleteSpace : CompleteSpace (DiscreteL2Space ι w) :=
  (euclideanEquiv (ι := ι) (w := w)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

end HilbertSpace

end DiscreteL2Space

/-! ### 2. Two-Dimensional Rectangular Dirichlet Laplacian -/

section Operators

/-- Two-dimensional rectangular five-point finite-difference Dirichlet Laplacian matrix on
`Fin m₁ × Fin m₂` with grid spacings `h₁, h₂ : ℝ`, defined as the Kronecker sum
`Matrix.kroneckerSum (Matrix.dirichletLaplacian1D m₁ h₁) (Matrix.dirichletLaplacian1D m₂ h₂)`. -/
noncomputable def dirichletLaplacian2DMatrix (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  Matrix.kroneckerSum (Matrix.dirichletLaplacian1D m₁ h₁) (Matrix.dirichletLaplacian1D m₂ h₂)

/-- Definitional unfolding of `NumericalAnalysis.dirichletLaplacian2DMatrix`. -/
theorem dirichletLaplacian2DMatrix_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ =
      Matrix.kroneckerSum (Matrix.dirichletLaplacian1D m₁ h₁)
        (Matrix.dirichletLaplacian1D m₂ h₂) :=
  rfl

/-- Entrywise formula for `NumericalAnalysis.dirichletLaplacian2DMatrix`. -/
@[simp, grind =]
theorem dirichletLaplacian2DMatrix_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (p q : Fin m₁ × Fin m₂) :
    dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ p q =
      (if p.2 = q.2 then Matrix.dirichletLaplacian1D m₁ h₁ p.1 q.1 else 0) +
        (if p.1 = q.1 then Matrix.dirichletLaplacian1D m₂ h₂ p.2 q.2 else 0) := by
  rw [dirichletLaplacian2DMatrix_def, Matrix.kroneckerSum_apply]

/-- Explicit five-point finite-difference Dirichlet Laplacian stencil action with zero boundary
extension on `Fin m₁ × Fin m₂`:
`-(u(i₁+1, i₂) - 2 u(i₁, i₂) + u(i₁-1, i₂)) / h₁²`
`- (u(i₁, i₂+1) - 2 u(i₁, i₂) + u(i₁, i₂-1)) / h₂²`. -/
noncomputable def dirichletLaplacian2DApply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ)
    (u : Fin m₁ × Fin m₂ → ℝ) (p : Fin m₁ × Fin m₂) : ℝ :=
  let uXp := if h : p.1.val + 1 < m₁ then u (⟨p.1.val + 1, h⟩, p.2) else 0;
  let uXm := if h : 0 < p.1.val then u (⟨p.1.val - 1, by omega⟩, p.2) else 0;
  let uYp := if h : p.2.val + 1 < m₂ then u (p.1, ⟨p.2.val + 1, h⟩) else 0;
  let uYm := if h : 0 < p.2.val then u (p.1, ⟨p.2.val - 1, by omega⟩) else 0;
  -(uXp - 2 * u p + uXm) / h₁ ^ 2 - (uYp - 2 * u p + uYm) / h₂ ^ 2

/-- Definitional unfolding of `NumericalAnalysis.dirichletLaplacian2DApply`. -/
theorem dirichletLaplacian2DApply_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ)
    (u : Fin m₁ × Fin m₂ → ℝ) (p : Fin m₁ × Fin m₂) :
    dirichletLaplacian2DApply m₁ m₂ h₁ h₂ u p =
      -((if h : p.1.val + 1 < m₁ then u (⟨p.1.val + 1, h⟩, p.2) else 0) - 2 * u p +
          (if h : 0 < p.1.val then u (⟨p.1.val - 1, by omega⟩, p.2) else 0)) / h₁ ^ 2 -
        ((if h : p.2.val + 1 < m₂ then u (p.1, ⟨p.2.val + 1, h⟩) else 0) - 2 * u p +
          (if h : 0 < p.2.val then u (p.1, ⟨p.2.val - 1, by omega⟩) else 0)) / h₂ ^ 2 :=
  rfl

private lemma dirichletLaplacian1D_mulVec_apply (m : ℕ) (h : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    (Matrix.dirichletLaplacian1D m h *ᵥ x) i =
      -((if hi : i.val + 1 < m then x ⟨i.val + 1, hi⟩ else 0) - 2 * x i +
          (if hi : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0)) / h ^ 2 := by
  let xR : ℝ := if hi : i.val + 1 < m then x ⟨i.val + 1, hi⟩ else 0
  let xL : ℝ := if hi : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0
  have h1 : (∑ j : Fin m, (if i.val = j.val then (2 : ℝ) else 0) * x j) = 2 * x i := by
    have hpt : ∀ j : Fin m, (if i.val = j.val then (2 : ℝ) else 0) * x j =
        if j = i then 2 * x j else 0 := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · have hne : i.val ≠ j.val := fun he ↦ hj (Fin.ext he.symm)
        simp [hj, hne]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (∑ j : Fin m, (if i.val + 1 = j.val then (-1 : ℝ) else 0) * x j) = -xR := by
    by_cases hi : i.val + 1 < m
    · let jR : Fin m := ⟨i.val + 1, hi⟩
      have hjR : xR = x jR := by dsimp [xR]; split_ifs; rfl
      have hpt : ∀ j : Fin m, (if i.val + 1 = j.val then (-1 : ℝ) else 0) * x j =
          if j = jR then -x j else 0 := fun j ↦ by
        by_cases hj : j = jR
        · subst hj; simp [jR]
        · have hne : i.val + 1 ≠ j.val := fun he ↦ hj (Fin.ext he.symm)
          simp [hj, hne]
      rw [hjR]
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hxR : xR = 0 := by dsimp [xR]; split_ifs; rfl
      have hpt : ∀ j : Fin m, (if i.val + 1 = j.val then (-1 : ℝ) else 0) * x j = 0 := fun j ↦ by
        have hne : i.val + 1 ≠ j.val := fun he ↦ hi (he ▸ j.isLt)
        simp [hne]
      rw [hxR, neg_zero]
      simp [hpt]
  have h3 : (∑ j : Fin m, (if j.val + 1 = i.val then (-1 : ℝ) else 0) * x j) = -xL := by
    by_cases hi : 0 < i.val
    · let jL : Fin m := ⟨i.val - 1, by omega⟩
      have hjL : xL = x jL := by dsimp [xL]; split_ifs; rfl
      have hpt : ∀ j : Fin m, (if j.val + 1 = i.val then (-1 : ℝ) else 0) * x j =
          if j = jL then -x j else 0 := fun j ↦ by
        by_cases hj : j = jL
        · subst hj; simp [jL, Nat.sub_add_cancel hi]
        · have hne : j.val + 1 ≠ i.val := fun he ↦ hj (Fin.ext (by dsimp [jL]; omega))
          simp [hj, hne]
      rw [hjL]
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hxL : xL = 0 := by dsimp [xL]; split_ifs; rfl
      have hpt : ∀ j : Fin m, (if j.val + 1 = i.val then (-1 : ℝ) else 0) * x j = 0 := fun j ↦ by
        have hne : j.val + 1 ≠ i.val := by omega
        simp [hne]
      rw [hxL, neg_zero]
      simp [hpt]
  have hpt : ∀ j : Fin m, Matrix.poissonTridiag m i j * x j =
      (if i.val = j.val then (2 : ℝ) else 0) * x j +
        (if i.val + 1 = j.val then (-1 : ℝ) else 0) * x j +
        (if j.val + 1 = i.val then (-1 : ℝ) else 0) * x j := fun j ↦ by
    rw [Matrix.poissonTridiag_apply]
    by_cases ha : i.val = j.val
    · simp [ha]
    · by_cases hb : i.val + 1 = j.val
      · have hc : j.val + 1 ≠ i.val := by omega
        simp [ha, hb, hc]
      · by_cases hc : j.val + 1 = i.val
        · simp [ha, hb, hc]
        · simp [ha, hb, hc]
  have hsum : (∑ j : Fin m, Matrix.poissonTridiag m i j * x j) = 2 * x i - xR - xL := by
    simp_rw [hpt, Finset.sum_add_distrib, h1, h2, h3]
    ring
  simp only [Matrix.mulVec, dotProduct, Matrix.dirichletLaplacian1D_apply, mul_assoc,
    ← Finset.mul_sum, hsum]
  change (1 / h ^ 2) * (2 * x i - xR - xL) = -(xR - 2 * x i + xL) / h ^ 2
  ring

/-- The matrix-vector action `dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u` coincides everywhere
with the five-point zero-extended stencil `dirichletLaplacian2DApply m₁ m₂ h₁ h₂ u`. -/
theorem mulVec_dirichletLaplacian2DMatrix_eq_dirichletLaplacian2DApply
    (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (u : Fin m₁ × Fin m₂ → ℝ) :
    dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u = dirichletLaplacian2DApply m₁ m₂ h₁ h₂ u := by
  ext ⟨i₁, i₂⟩
  rw [dirichletLaplacian2DMatrix_def, Matrix.kroneckerSum_mulVec_apply,
    dirichletLaplacian1D_mulVec_apply, dirichletLaplacian1D_mulVec_apply,
    dirichletLaplacian2DApply_def]
  ring

/-- Continuous linear operator on `DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)` given by the
2D rectangular finite-difference Dirichlet Laplacian. -/
noncomputable def dirichletLaplacian2DCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) →L[ℝ]
      DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ⟨dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u⟩
      map_add' := fun u v ↦ by
        ext p
        change (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ (⇑u + ⇑v)) p =
          (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u) p +
            (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ v) p
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun r u ↦ by
        ext p
        change (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ (r • ⇑u)) p =
          r * (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u) p
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }

/-- Definitional unfolding of `NumericalAnalysis.dirichletLaplacian2DCLM`. -/
theorem dirichletLaplacian2DCLM_def (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ =
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ ⟨dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u⟩
          map_add' := fun u v ↦ by
            ext p
            change (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ (⇑u + ⇑v)) p =
              (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u) p +
                (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ v) p
            rw [Matrix.mulVec_add, Pi.add_apply]
          map_smul' := fun r u ↦ by
            ext p
            change (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ (r • ⇑u)) p =
              r * (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u) p
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] } :=
  rfl

@[simp, grind =]
theorem dirichletLaplacian2DCLM_apply (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (p : Fin m₁ × Fin m₂) :
    dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ u p =
      (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u) p :=
  rfl

/-- Stencil form of `NumericalAnalysis.dirichletLaplacian2DCLM` evaluated at a grid node `p`. -/
theorem dirichletLaplacian2DCLM_apply_eq_stencil (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)]
    (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) (p : Fin m₁ × Fin m₂) :
    dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ u p =
      dirichletLaplacian2DApply m₁ m₂ h₁ h₂ u p := by
  rw [dirichletLaplacian2DCLM_apply,
    mulVec_dirichletLaplacian2DMatrix_eq_dirichletLaplacian2DApply]

end Operators

/-! ### 3. Self-Adjointness, Coercivity, and Strict Positive Definiteness -/

section Positivity

/-- `NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂` is symmetric. -/
theorem isSymm_dirichletLaplacian2DMatrix (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) :
    (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂).IsSymm := by
  rw [dirichletLaplacian2DMatrix_def]
  exact (Matrix.isSymm_dirichletLaplacian1D m₁ h₁).kroneckerSum
    (Matrix.isSymm_dirichletLaplacian1D m₂ h₂)

/-- `NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂` is self-adjoint on
`DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)`. -/
theorem isSelfAdjoint_dirichletLaplacian2DCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) [Fact (0 < h₁ * h₂)] :
    IsSelfAdjoint (dirichletLaplacian2DCLM m₁ m₂ h₁ h₂) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
  rw [DiscreteL2Space.inner_eq_dotProduct, DiscreteL2Space.inner_eq_dotProduct]
  congr 1
  change dotProduct (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u) v =
    dotProduct u (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ v)
  have hsym :
      (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂)ᵀ = dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ :=
    (isSymm_dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂).eq
  calc dotProduct (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u) v
      = dotProduct (v : Fin m₁ × Fin m₂ → ℝ) (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u) :=
        dotProduct_comm _ _
    _ = dotProduct ((v : Fin m₁ × Fin m₂ → ℝ) ᵥ* dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂) u :=
        Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct ((v : Fin m₁ × Fin m₂ → ℝ) ᵥ* (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂)ᵀ) u := by
        rw [hsym]
    _ = dotProduct (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ v) u := by
        rw [Matrix.vecMul_transpose]
    _ = dotProduct u (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ v) := dotProduct_comm _ _

private lemma quad_conj_symm_invol {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ)
    (hQsym : Qᵀ = Q) (hQsq : Q * Q = 1) (d : Fin m → ℝ) (x : Fin m → ℝ) :
    dotProduct x ((Q * Matrix.diagonal d * Q) *ᵥ x) = ∑ k : Fin m, d k * (Q *ᵥ x) k ^ 2 ∧
      dotProduct x x = ∑ k : Fin m, (Q *ᵥ x) k ^ 2 := by
  have hQx : x ᵥ* Q = Q *ᵥ x := by
    calc x ᵥ* Q = x ᵥ* Qᵀ := by rw [hQsym]
      _ = Q *ᵥ x := Matrix.vecMul_transpose Q x
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hQx]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · have hyy : dotProduct (Q *ᵥ x) (Q *ᵥ x) = dotProduct x x := by
      calc dotProduct (Q *ᵥ x) (Q *ᵥ x)
          = dotProduct (x ᵥ* Q) (Q *ᵥ x) := by rw [hQx]
        _ = dotProduct ((x ᵥ* Q) ᵥ* Q) x := Matrix.dotProduct_mulVec (x ᵥ* Q) Q x
        _ = dotProduct (x ᵥ* (Q * Q)) x := by rw [Matrix.vecMul_vecMul]
        _ = dotProduct x x := by rw [hQsq, Matrix.vecMul_one]
    rw [← hyy]
    simp only [dotProduct, sq]

private lemma dotProduct_dirichletLaplacian1D_ge (m : ℕ) (h : ℝ) (x : Fin m → ℝ) :
    ((4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2) * dotProduct x x ≤
      dotProduct x (Matrix.dirichletLaplacian1D m h *ᵥ x) := by
  let d : Fin m → ℝ := fun k ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig m k
  obtain ⟨hquad, hnorm⟩ := quad_conj_symm_invol (Matrix.dstOneMatrix m)
    (Matrix.isSymm_dstOneMatrix m).eq (Matrix.dstOneMatrix_mul_self m) d x
  rw [Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal]
  rw [hquad, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have ha0 : 0 ≤ Real.pi / (2 * ((m : ℝ) + 1)) := by positivity
  have hak :
      Real.pi / (2 * ((m : ℝ) + 1)) ≤ ((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [Real.pi_pos, (Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)]
  have hkm : ((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hk_nat : k.val + 1 ≤ m + 1 := Nat.le_succ_of_le (Nat.succ_le_of_lt k.isLt)
    have hk : (k.val : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast hk_nat
    nlinarith [Real.pi_pos]
  have hsin_le :
      Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ≤
        Real.sin (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hkm hak
  have hsin0 : 0 ≤ Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [hak.trans hkm, Real.pi_pos])
  have hsin_sq :
      Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 ≤
        Real.sin (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2 :=
    pow_le_pow_left₀ hsin0 hsin_le 2
  have hd_le : (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 ≤ d k := by
    dsimp [d]
    rw [Matrix.poissonTridiagEig_def]
    have hcoeff : 0 ≤ 4 / h ^ 2 := by positivity
    calc (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2
        ≤ (4 / h ^ 2) * Real.sin (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsin_sq hcoeff
      _ = (1 / h ^ 2) *
            (4 * Real.sin (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2) := by
          ring
  exact mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)

/-- Exact DST-I quadratic-form coercivity bound for `dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂`:
`((4 / h₁ ^ 2) * sin(π / (2(m₁ + 1))) ^ 2 + (4 / h₂ ^ 2) * sin(π / (2(m₂ + 1))) ^ 2) * (u ⬝ᵥ u)`
`≤ u ⬝ᵥ (L *ᵥ u)`. -/
theorem dotProduct_dirichletLaplacian2DMatrix_ge (m₁ m₂ : ℕ) (h₁ h₂ : ℝ)
    (u : Fin m₁ × Fin m₂ → ℝ) :
    ((4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
        (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2) * dotProduct u u ≤
      dotProduct u (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u) := by
  let μ₁ : ℝ := (4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2
  let μ₂ : ℝ := (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2
  rw [dirichletLaplacian2DMatrix_def, Matrix.dotProduct_kroneckerSum_mulVec]
  have h1 :
      μ₁ * (∑ i₂ : Fin m₂, dotProduct (fun i₁ ↦ u (i₁, i₂)) (fun i₁ ↦ u (i₁, i₂))) ≤
        ∑ i₂ : Fin m₂, dotProduct (fun i₁ ↦ u (i₁, i₂))
          (Matrix.dirichletLaplacian1D m₁ h₁ *ᵥ fun i₁ ↦ u (i₁, i₂)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i₂ _ ↦ dotProduct_dirichletLaplacian1D_ge m₁ h₁ _
  have h2 :
      μ₂ * (∑ i₁ : Fin m₁, dotProduct (fun i₂ ↦ u (i₁, i₂)) (fun i₂ ↦ u (i₁, i₂))) ≤
        ∑ i₁ : Fin m₁, dotProduct (fun i₂ ↦ u (i₁, i₂))
          (Matrix.dirichletLaplacian1D m₂ h₂ *ᵥ fun i₂ ↦ u (i₁, i₂)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i₁ _ ↦ dotProduct_dirichletLaplacian1D_ge m₂ h₂ _
  have hu1 :
      (∑ i₂ : Fin m₂, dotProduct (fun i₁ ↦ u (i₁, i₂)) (fun i₁ ↦ u (i₁, i₂))) =
        dotProduct u u := by
    simp only [dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hu2 :
      (∑ i₁ : Fin m₁, dotProduct (fun i₂ ↦ u (i₁, i₂)) (fun i₂ ↦ u (i₁, i₂))) =
        dotProduct u u := by
    simp only [dotProduct, Fintype.sum_prod_type]
  rw [hu1] at h1
  rw [hu2] at h2
  change (μ₁ + μ₂) * dotProduct u u ≤ _
  linarith

private lemma four_div_sq_mul_sin_sq_pos (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    0 < (4 / h ^ 2) * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 := by
  have hpos : 0 < Real.pi / (2 * ((m : ℝ) + 1)) := by positivity
  have hlt : Real.pi / (2 * ((m : ℝ) + 1)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hhsq : 0 < h ^ 2 := sq_pos_iff.mpr hh
  positivity

/-- `dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂` is symmetric positive definite whenever at least one
grid spacing `h₁` or `h₂` is nonzero. -/
theorem posDef_dirichletLaplacian2DMatrix_of_ne_zero (m₁ m₂ : ℕ) {h₁ h₂ : ℝ}
    (hne : h₁ ≠ 0 ∨ h₂ ≠ 0) :
    (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂))
    fun u hu ↦ ?_
  rw [star_trivial]
  have hu_pos : 0 < dotProduct u u := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := u)).mpr hu
  have hc_pos :
      0 < (4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
        (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2 := by
    rcases hne with hh₁ | hh₂
    · exact add_pos_of_pos_of_nonneg (four_div_sq_mul_sin_sq_pos m₁ hh₁) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (four_div_sq_mul_sin_sq_pos m₂ hh₂)
  exact lt_of_lt_of_le (mul_pos hc_pos hu_pos)
    (dotProduct_dirichletLaplacian2DMatrix_ge m₁ m₂ h₁ h₂ u)

/-- `dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂` is symmetric positive definite whenever `h₁ ≠ 0` and
`h₂ ≠ 0`. -/
theorem posDef_dirichletLaplacian2DMatrix (m₁ m₂ : ℕ) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂))
    fun u hu ↦ ?_
  rw [star_trivial]
  have hu_pos : 0 < dotProduct u u := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := u)).mpr hu
  have hc_pos :
      0 < (4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
        (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2 :=
    add_pos (four_div_sq_mul_sin_sq_pos m₁ hh₁) (four_div_sq_mul_sin_sq_pos m₂ hh₂)
  exact lt_of_lt_of_le (mul_pos hc_pos hu_pos)
    (dotProduct_dirichletLaplacian2DMatrix_ge m₁ m₂ h₁ h₂ u)

/-- For nonempty grids `m₁, m₂ ≥ 1` (`[NeZero m₁] [NeZero m₂]`),
`dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂` is positive definite iff `h₁ ≠ 0 ∨ h₂ ≠ 0`. -/
theorem posDef_dirichletLaplacian2DMatrix_iff (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (h₁ h₂ : ℝ) :
    (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂).PosDef ↔ h₁ ≠ 0 ∨ h₂ ≠ 0 := by
  refine ⟨fun hpd ↦ ?_, posDef_dirichletLaplacian2DMatrix_of_ne_zero m₁ m₂⟩
  by_contra hzero
  rw [not_or, not_ne_iff, not_ne_iff] at hzero
  rcases hzero with ⟨rfl, rfl⟩
  let p0 : Fin m₁ × Fin m₂ := (⟨0, NeZero.pos m₁⟩, ⟨0, NeZero.pos m₂⟩)
  have hdiag : 0 < dirichletLaplacian2DMatrix m₁ m₂ 0 0 p0 p0 := hpd.diag_pos
  simp [dirichletLaplacian2DMatrix_apply] at hdiag

/-- Exact DST-I coercivity bound for `dirichletLaplacian2DCLM m₁ m₂ h₁ h₂` on
`DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)` when `0 < h₁` and `0 < h₂`. -/
theorem inner_dirichletLaplacian2DCLM_ge (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    [Fact (0 < h₁ * h₂)] (u : DiscreteL2Space (Fin m₁ × Fin m₂) (h₁ * h₂)) :
    ((4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
        (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2) * ‖u‖ ^ 2 ≤
      ⟪dirichletLaplacian2DCLM m₁ m₂ h₁ h₂ u, u⟫_ℝ := by
  have hw : 0 ≤ h₁ * h₂ := (mul_pos hh₁ hh₂).le
  rw [DiscreteL2Space.norm_sq_eq_sum, DiscreteL2Space.inner_eq_dotProduct]
  have hdot : (∑ p : Fin m₁ × Fin m₂, u p ^ 2) = dotProduct u u := by
    simp only [dotProduct, sq]
  rw [hdot]
  have hle := dotProduct_dirichletLaplacian2DMatrix_ge m₁ m₂ h₁ h₂ u
  change _ ≤ (h₁ * h₂) * dotProduct (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u) u
  rw [dotProduct_comm (dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ *ᵥ u) u]
  nlinarith [mul_le_mul_of_nonneg_left hle hw]

/-- `NumericalAnalysis.dirichletLaplacian2DCLM m₁ m₂ h₁ h₂` is strictly positive in the sense of
`IsStrictlyPositive` whenever `0 < h₁` and `0 < h₂`. -/
theorem isStrictlyPositive_dirichletLaplacian2DCLM (m₁ m₂ : ℕ) (h₁ h₂ : ℝ)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) [Fact (0 < h₁ * h₂)] :
    IsStrictlyPositive (dirichletLaplacian2DCLM m₁ m₂ h₁ h₂) := by
  rw [ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive]
  refine ⟨isSelfAdjoint_dirichletLaplacian2DCLM m₁ m₂ h₁ h₂,
    (4 / h₁ ^ 2) * Real.sin (Real.pi / (2 * ((m₁ : ℝ) + 1))) ^ 2 +
      (4 / h₂ ^ 2) * Real.sin (Real.pi / (2 * ((m₂ : ℝ) + 1))) ^ 2,
    add_pos (four_div_sq_mul_sin_sq_pos m₁ hh₁.ne') (four_div_sq_mul_sin_sq_pos m₂ hh₂.ne'),
    fun u ↦ ?_⟩
  simpa only [RCLike.re_to_real, real_inner_comm] using
    inner_dirichletLaplacian2DCLM_ge m₁ m₂ h₁ h₂ hh₁ hh₂ u

end Positivity

/-! ### 4. Second-Order $\mathcal{O}(h_1^2 + h_2^2)$ Truncation Consistency on $[0, 1]^2$ -/

section Consistency

private lemma taylorWithinEval_three_eq_sum {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x)
    (hf : ContDiffAt ℝ 4 f a) :
    taylorWithinEval f 3 (Set.uIcc a x) a x =
      f a + iteratedDeriv 1 f a * (x - a) +
        (1 / 2 : ℝ) * iteratedDeriv 2 f a * (x - a) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 f a * (x - a) ^ 3 := by
  have hu : UniqueDiffOn ℝ (Set.uIcc a x) := uniqueDiffOn_uIcc hx
  have hmem : a ∈ Set.uIcc a x := Set.left_mem_uIcc
  have hid : ∀ k ≤ 3, iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a := by
    intro k hk
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk))
        hmem]
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one,
    hid 0 (by omega), hid 1 (by omega), hid 2 (by omega), hid 3 (by omega), iteratedDeriv_zero]
  norm_num [Nat.factorial]
  ring

/-- One-dimensional second-order centered-difference truncation error bound via third-order
Lagrange Taylor remainder: if `f` is `C⁴` on `[a - h, a + h]` with `0 < h` and
`|f⁽⁴⁾| ≤ M₄` on `[a - h, a + h]`, then
`|(f(a + h) - 2 f(a) + f(a - h)) / h² - f''(a)| ≤ (M₄ / 12) * h²`. -/
theorem centeredSecondDiff_sub_iteratedDeriv_two_le {f : ℝ → ℝ} {a h M₄ : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 4 f (Set.Icc (a - h) (a + h)))
    (hM : ∀ t ∈ Set.Icc (a - h) (a + h), |iteratedDeriv 4 f t| ≤ M₄) :
    |(f (a + h) - 2 * f a + f (a - h)) / h ^ 2 - iteratedDeriv 2 f a| ≤
      (M₄ / 12) * h ^ 2 := by
  have hfa : ContDiffAt ℝ 4 f a :=
    hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_p : Set.uIcc a (a + h) ⊆ Set.Icc (a - h) (a + h) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hsub_m : Set.uIcc a (a - h) ⊆ Set.Icc (a - h) (a + h) := by
    rw [Set.uIcc_of_ge (by linarith)]
    exact Set.Icc_subset_Icc le_rfl (by linarith)
  have hne_p : a ≠ a + h := by linarith
  have hne_m : a ≠ a - h := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_p
    (hf.mono hsub_p)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_m
    (hf.mono hsub_m)
  rw [taylorWithinEval_three_eq_sum hne_p hfa] at hξ₁
  rw [taylorWithinEval_three_eq_sum hne_m hfa] at hξ₂
  have hξ₁_bound : |iteratedDeriv 4 f ξ₁| ≤ M₄ :=
    hM ξ₁ (hsub_p (Set.Ioo_subset_Icc_self hξ₁_mem))
  have hξ₂_bound : |iteratedDeriv 4 f ξ₂| ≤ M₄ :=
    hM ξ₂ (hsub_m (Set.Ioo_subset_Icc_self hξ₂_mem))
  have hh_ne : h ≠ 0 := hh.ne'
  have hdiff_eq :
      (f (a + h) - 2 * f a + f (a - h)) / h ^ 2 - iteratedDeriv 2 f a =
        (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) * h ^ 2 / 24 := by
    have hrem1 :
        f (a + h) - (f a + iteratedDeriv 1 f a * h + (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2 +
            (1 / 6 : ℝ) * iteratedDeriv 3 f a * h ^ 3) =
          iteratedDeriv 4 f ξ₁ * h ^ 4 / 24 := by
      have hfac : ((3 + 1 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
      simpa only [add_sub_cancel_left, hfac] using hξ₁
    have hrem2 :
        f (a - h) - (f a - iteratedDeriv 1 f a * h + (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2 -
            (1 / 6 : ℝ) * iteratedDeriv 3 f a * h ^ 3) =
          iteratedDeriv 4 f ξ₂ * h ^ 4 / 24 := by
      have hfac : ((3 + 1 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
      have hsub : (a - h) - a = -h := by ring
      rw [hsub] at hξ₂
      calc f (a - h) - (f a - iteratedDeriv 1 f a * h +
              (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2 -
              (1 / 6 : ℝ) * iteratedDeriv 3 f a * h ^ 3)
          = f (a - h) - (f a + iteratedDeriv 1 f a * (-h) +
              (1 / 2 : ℝ) * iteratedDeriv 2 f a * (-h) ^ 2 +
              (1 / 6 : ℝ) * iteratedDeriv 3 f a * (-h) ^ 3) := by ring
        _ = iteratedDeriv 4 f ξ₂ * (-h) ^ (3 + 1) / ((3 + 1 : ℕ).factorial : ℝ) := hξ₂
        _ = iteratedDeriv 4 f ξ₂ * h ^ 4 / 24 := by rw [hfac]; ring
    have hsum :
        f (a + h) - 2 * f a + f (a - h) - iteratedDeriv 2 f a * h ^ 2 =
          (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) * h ^ 4 / 24 := by
      linarith
    field_simp
    linarith
  rw [hdiff_eq, abs_div, abs_mul, abs_pow, abs_of_pos hh, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  calc |iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂| * h ^ 2 / 24
      ≤ (|iteratedDeriv 4 f ξ₁| + |iteratedDeriv 4 f ξ₂|) * h ^ 2 / 24 := by
        gcongr
        exact abs_add_le _ _
    _ ≤ (M₄ + M₄) * h ^ 2 / 24 := by gcongr
    _ = (M₄ / 12) * h ^ 2 := by ring

private lemma unitInterval_node_mem (m : ℕ) (i : Fin m) :
    ((i : ℝ) + 1) * (1 / ((m : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hi_le : (i : ℝ) + 1 ≤ (m : ℝ) + 1 := by
    have : i.val + 1 ≤ m + 1 := Nat.le_succ_of_le (Nat.succ_le_of_lt i.isLt)
    exact_mod_cast this
  refine ⟨by positivity, ?_⟩
  calc ((i : ℝ) + 1) * (1 / ((m : ℝ) + 1))
      ≤ ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_right hi_le (by positivity)
    _ = 1 := by field_simp

private lemma unitInterval_grid_stencil_error {f : ℝ → ℝ} (m : ℕ) (M₄ : ℝ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf : ContDiffOn ℝ 4 f (Set.Icc 0 1))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 4 f t| ≤ M₄) (i : Fin m) :
    let h : ℝ := 1 / ((m : ℝ) + 1)
    let x : ℝ := ((i : ℝ) + 1) * h
    let g : Fin m → ℝ := fun j ↦ f (((j : ℝ) + 1) * h)
    let fR : ℝ := if hi : i.val + 1 < m then g ⟨i.val + 1, hi⟩ else 0
    let fL : ℝ := if hi : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0
    |(fR - 2 * g i + fL) / h ^ 2 - iteratedDeriv 2 f x| ≤ (M₄ / 12) * h ^ 2 := by
  intro h x g fR fL
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hx_lo : 0 ≤ x - h := by
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.val
    dsimp [x]
    nlinarith
  have hx_hi : x + h ≤ 1 := by
    have hi : (i : ℝ) + 2 ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ i.isLt)
    have hx_add : x + h = ((i : ℝ) + 2) * h := by dsimp [x]; ring
    rw [hx_add]
    calc ((i : ℝ) + 2) * h ≤ ((m : ℝ) + 1) * h := mul_le_mul_of_nonneg_right hi hh_pos.le
      _ = 1 := by dsimp [h]; field_simp
  have hsub : Set.Icc (x - h) (x + h) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc hx_lo hx_hi
  have hfR : fR = f (x + h) := by
    dsimp [fR]
    by_cases hi : i.val + 1 < m
    · split_ifs
      dsimp [g, x]
      congr 1
      push_cast
      ring
    · split_ifs
      have him : i.val + 1 = m := by omega
      have hx_end : x + h = 1 := by
        dsimp [x, h]
        have : ((i : ℝ) + 1) + 1 = (m : ℝ) + 1 := by exact_mod_cast congrArg Nat.succ him
        calc ((i : ℝ) + 1) * (1 / ((m : ℝ) + 1)) + 1 / ((m : ℝ) + 1)
            = (((i : ℝ) + 1) + 1) * (1 / ((m : ℝ) + 1)) := by ring
          _ = ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by rw [this]
          _ = 1 := by field_simp
      rw [hx_end, hf1]
  have hfL : fL = f (x - h) := by
    dsimp [fL]
    by_cases hi : 0 < i.val
    · split_ifs
      dsimp [g, x]
      congr 1
      rw [Nat.cast_pred hi]
      ring
    · split_ifs
      have hi0 : i.val = 0 := by omega
      have hx_start : x - h = 0 := by dsimp [x]; rw [hi0]; simp
      rw [hx_start, hf0]
  have hgi : g i = f x := rfl
  rw [hfR, hfL, hgi]
  exact centeredSecondDiff_sub_iteratedDeriv_two_le hh_pos (hf.mono hsub)
    fun t ht ↦ hM t (hsub ht)

/-- **Second-order $\mathcal{O}(h_1^2 + h_2^2)$ truncation consistency on $[0, 1]^2$**:
for a function `u : ℝ × ℝ → ℝ` vanishing on $\partial([0, 1]^2)$ that is $C^4$ along horizontal
and vertical lines in $[0, 1]$ with fourth partial derivatives bounded by `M₄`, the five-point
finite-difference operator `dirichletLaplacian2DApply` approximates `-(∂ₓ² u + ∂ᵧ² u)` at every
interior grid node `(x₁, x₂)` to within `(M₄ / 12) * (h₁ ^ 2 + h₂ ^ 2)`. -/
theorem dirichletLaplacian2DApply_consistency (m₁ m₂ : ℕ) (u : ℝ × ℝ → ℝ) (M₄ : ℝ)
    (hbc_left : ∀ y ∈ Set.Icc (0 : ℝ) 1, u (0, y) = 0)
    (hbc_right : ∀ y ∈ Set.Icc (0 : ℝ) 1, u (1, y) = 0)
    (hbc_bot : ∀ x ∈ Set.Icc (0 : ℝ) 1, u (x, 0) = 0)
    (hbc_top : ∀ x ∈ Set.Icc (0 : ℝ) 1, u (x, 1) = 0)
    (hux : ∀ y ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 4 (fun x ↦ u (x, y)) (Set.Icc 0 1))
    (huy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ 4 (fun y ↦ u (x, y)) (Set.Icc 0 1))
    (hM_x : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv 4 (fun t ↦ u (t, y)) x| ≤ M₄)
    (hM_y : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv 4 (fun t ↦ u (x, t)) y| ≤ M₄)
    (i₁ : Fin m₁) (i₂ : Fin m₂) :
    let h₁ : ℝ := 1 / ((m₁ : ℝ) + 1)
    let h₂ : ℝ := 1 / ((m₂ : ℝ) + 1)
    let x₁ : ℝ := ((i₁ : ℝ) + 1) * h₁
    let x₂ : ℝ := ((i₂ : ℝ) + 1) * h₂
    let uGrid : Fin m₁ × Fin m₂ → ℝ := fun p ↦
      u (((p.1 : ℝ) + 1) * h₁, ((p.2 : ℝ) + 1) * h₂)
    |dirichletLaplacian2DApply m₁ m₂ h₁ h₂ uGrid (i₁, i₂) -
        (-(iteratedDeriv 2 (fun x ↦ u (x, x₂)) x₁ +
          iteratedDeriv 2 (fun y ↦ u (x₁, y)) x₂))| ≤
      (M₄ / 12) * (h₁ ^ 2 + h₂ ^ 2) := by
  intro h₁ h₂ x₁ x₂ uGrid
  have hx₁_mem : x₁ ∈ Set.Icc (0 : ℝ) 1 := unitInterval_node_mem m₁ i₁
  have hx₂_mem : x₂ ∈ Set.Icc (0 : ℝ) 1 := unitInterval_node_mem m₂ i₂
  have hx_err := unitInterval_grid_stencil_error (f := fun x ↦ u (x, x₂)) m₁ M₄
    (hbc_left x₂ hx₂_mem) (hbc_right x₂ hx₂_mem) (hux x₂ hx₂_mem)
    (fun t ht ↦ hM_x t ht x₂ hx₂_mem) i₁
  have hy_err := unitInterval_grid_stencil_error (f := fun y ↦ u (x₁, y)) m₂ M₄
    (hbc_bot x₁ hx₁_mem) (hbc_top x₁ hx₁_mem) (huy x₁ hx₁_mem)
    (fun t ht ↦ hM_y x₁ hx₁_mem t ht) i₂
  let dx : ℝ :=
    ((if h : i₁.val + 1 < m₁ then uGrid (⟨i₁.val + 1, h⟩, i₂) else 0) - 2 * uGrid (i₁, i₂) +
      (if h : 0 < i₁.val then uGrid (⟨i₁.val - 1, by omega⟩, i₂) else 0)) / h₁ ^ 2
  let dy : ℝ :=
    ((if h : i₂.val + 1 < m₂ then uGrid (i₁, ⟨i₂.val + 1, h⟩) else 0) - 2 * uGrid (i₁, i₂) +
      (if h : 0 < i₂.val then uGrid (i₁, ⟨i₂.val - 1, by omega⟩) else 0)) / h₂ ^ 2
  have hdef : dirichletLaplacian2DApply m₁ m₂ h₁ h₂ uGrid (i₁, i₂) = -dx - dy := by
    rw [dirichletLaplacian2DApply_def]
    dsimp only [dx, dy]
    ring
  have hrewrite :
      -dx - dy -
          (-(iteratedDeriv 2 (fun x ↦ u (x, x₂)) x₁ + iteratedDeriv 2 (fun y ↦ u (x₁, y)) x₂)) =
        -((dx - iteratedDeriv 2 (fun x ↦ u (x, x₂)) x₁) +
          (dy - iteratedDeriv 2 (fun y ↦ u (x₁, y)) x₂)) := by
    ring
  rw [hdef, hrewrite, abs_neg]
  calc |(dx - iteratedDeriv 2 (fun x ↦ u (x, x₂)) x₁) +
        (dy - iteratedDeriv 2 (fun y ↦ u (x₁, y)) x₂)|
      ≤ |dx - iteratedDeriv 2 (fun x ↦ u (x, x₂)) x₁| +
        |dy - iteratedDeriv 2 (fun y ↦ u (x₁, y)) x₂| := abs_add_le _ _
    _ ≤ (M₄ / 12) * h₁ ^ 2 + (M₄ / 12) * h₂ ^ 2 := add_le_add hx_err hy_err
    _ = (M₄ / 12) * (h₁ ^ 2 + h₂ ^ 2) := by ring

end Consistency

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive `2 × 2` stencil witness (`h₁ = h₂ = 1 / 3`): applying `dirichletLaplacian2DApply`
to the unit impulse at `(0, 0)` evaluates to `(36, -9, -9, 0)`. -/
theorem dirichletLaplacian2DApply_two_unitImpulse :
    let e₀₀ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
    dirichletLaplacian2DApply 2 2 (1 / 3) (1 / 3) e₀₀ (0, 0) = 36 ∧
      dirichletLaplacian2DApply 2 2 (1 / 3) (1 / 3) e₀₀ (1, 0) = -9 ∧
      dirichletLaplacian2DApply 2 2 (1 / 3) (1 / 3) e₀₀ (0, 1) = -9 ∧
      dirichletLaplacian2DApply 2 2 (1 / 3) (1 / 3) e₀₀ (1, 1) = 0 := by
  intro e₀₀
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [dirichletLaplacian2DApply_def, e₀₀]
    norm_num

/-- Positive `2 × 2` eigenvector witness (`h₁ = h₂ = 1 / 3`): the constant grid vector `1`
satisfies `dirichletLaplacian2DApply 2 2 (1 / 3) (1 / 3) (fun _ ↦ 1) p = 18` at all four interior
nodes, matching the exact coercivity eigenvalue
`4 * 9 * sin²(π / 6) + 4 * 9 * sin²(π / 6) = 18`. -/
theorem dirichletLaplacian2DApply_two_const (p : Fin 2 × Fin 2) :
    dirichletLaplacian2DApply 2 2 (1 / 3) (1 / 3) (fun _ ↦ 1) p = 18 := by
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
  · simp only [dirichletLaplacian2DApply_def]
    norm_num

/-- Non-vacuity witness on `DiscreteL2Space (Fin 2 × Fin 2) ((1 / 3) * (1 / 3))`:
`dirichletLaplacian2DCLM 2 2 (1 / 3) (1 / 3)` is strictly positive and its underlying matrix is
symmetric positive definite. -/
theorem isStrictlyPositive_dirichletLaplacian2DCLM_two :
    let hfact : Fact (0 < (1 / 3 : ℝ) * (1 / 3)) := ⟨by norm_num⟩
    IsStrictlyPositive (dirichletLaplacian2DCLM 2 2 (1 / 3) (1 / 3)) ∧
      (dirichletLaplacian2DMatrix 2 2 (1 / 3) (1 / 3)).PosDef := by
  intro hfact
  exact ⟨isStrictlyPositive_dirichletLaplacian2DCLM 2 2 (1 / 3) (1 / 3)
      (by norm_num) (by norm_num),
    posDef_dirichletLaplacian2DMatrix 2 2 (by norm_num) (by norm_num)⟩

private lemma iteratedDeriv_four_quadratic (a b c t : ℝ) :
    iteratedDeriv 4 (fun s : ℝ ↦ a * s ^ 2 + b * s + c) t = 0 := by
  have hd1 : iteratedDeriv 1 (fun s : ℝ ↦ a * s ^ 2 + b * s + c) = fun s ↦ 2 * a * s + b := by
    ext s
    rw [iteratedDeriv_one]
    have hderiv :
        HasDerivAt (fun s : ℝ ↦ a * s ^ 2 + b * s + c) (2 * a * s + b) s := by
      have h1 : HasDerivAt (fun s : ℝ ↦ a * s ^ 2) (a * (2 * s ^ 1)) s :=
        (hasDerivAt_pow 2 s).const_mul a
      have h2 : HasDerivAt (fun s : ℝ ↦ b * s) (b * 1) s :=
        (hasDerivAt_id s).const_mul b
      convert (h1.add h2).add_const c using 1
      ring
    exact hderiv.deriv
  have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ a * s ^ 2 + b * s + c) = fun _ ↦ 2 * a := by
    ext s
    rw [iteratedDeriv_succ, hd1]
    have hderiv : HasDerivAt (fun s : ℝ ↦ 2 * a * s + b) (2 * a * 1) s :=
      ((hasDerivAt_id s).const_mul (2 * a)).add_const b
    simp [hderiv.deriv]
  have hd3 : iteratedDeriv 3 (fun s : ℝ ↦ a * s ^ 2 + b * s + c) = fun _ ↦ 0 := by
    ext s
    rw [iteratedDeriv_succ, hd2, deriv_const]
  rw [iteratedDeriv_succ, hd3, deriv_const]

/-- Biquadratic non-vacuity and exactness witness for `dirichletLaplacian2DApply_consistency`:
the bubble function `u (x, y) = x * (1 - x) * y * (1 - y)` vanishes on $\partial([0, 1]^2)$, has
vanishing fourth coordinate derivatives (`M₄ = 0`), and has zero truncation error at every grid
node `(i₁, i₂) : Fin m₁ × Fin m₂`. -/
theorem dirichletLaplacian2DApply_biquadratic_exact (m₁ m₂ : ℕ) (i₁ : Fin m₁) (i₂ : Fin m₂) :
    let u : ℝ × ℝ → ℝ := fun z ↦ z.1 * (1 - z.1) * z.2 * (1 - z.2)
    let h₁ : ℝ := 1 / ((m₁ : ℝ) + 1)
    let h₂ : ℝ := 1 / ((m₂ : ℝ) + 1)
    let x₁ : ℝ := ((i₁ : ℝ) + 1) * h₁
    let x₂ : ℝ := ((i₂ : ℝ) + 1) * h₂
    let uGrid : Fin m₁ × Fin m₂ → ℝ := fun p ↦
      u (((p.1 : ℝ) + 1) * h₁, ((p.2 : ℝ) + 1) * h₂)
    dirichletLaplacian2DApply m₁ m₂ h₁ h₂ uGrid (i₁, i₂) =
      -(iteratedDeriv 2 (fun x ↦ u (x, x₂)) x₁ + iteratedDeriv 2 (fun y ↦ u (x₁, y)) x₂) := by
  intro u h₁ h₂ x₁ x₂ uGrid
  have hx_eq : ∀ y : ℝ, (fun x : ℝ ↦ u (x, y)) =
      fun x ↦ (-(y * (1 - y))) * x ^ 2 + (y * (1 - y)) * x + 0 := fun y ↦ by
    ext x; dsimp [u]; ring
  have hy_eq : ∀ x : ℝ, (fun y : ℝ ↦ u (x, y)) =
      fun y ↦ (-(x * (1 - x))) * y ^ 2 + (x * (1 - x)) * y + 0 := fun x ↦ by
    ext y; dsimp [u]; ring
  have hcons := dirichletLaplacian2DApply_consistency m₁ m₂ u 0
    (fun y _ ↦ by dsimp [u]; ring)
    (fun y _ ↦ by dsimp [u]; ring)
    (fun x _ ↦ by dsimp [u]; ring)
    (fun x _ ↦ by dsimp [u]; ring)
    (fun y _ ↦ by dsimp [u]; fun_prop)
    (fun x _ ↦ by dsimp [u]; fun_prop)
    (fun x _ y _ ↦ by rw [hx_eq y, iteratedDeriv_four_quadratic]; simp)
    (fun x _ y _ ↦ by rw [hy_eq x, iteratedDeriv_four_quadratic]; simp)
    i₁ i₂
  simp only [zero_div, zero_mul, abs_nonpos_iff, sub_eq_zero] at hcons
  exact hcons

/-- Sharpness witness when both grid spacings vanish: `dirichletLaplacian2DMatrix 2 2 0 0 = 0`,
which is not positive definite. -/
theorem not_posDef_dirichletLaplacian2DMatrix_zero_zero :
    ¬ (dirichletLaplacian2DMatrix 2 2 0 0).PosDef := by
  rw [posDef_dirichletLaplacian2DMatrix_iff]
  simp

/-- Sharpness witness for `h₁ = 0, h₂ = 1`: `dirichletLaplacian2DMatrix 2 2 0 1` remains positive
definite (because `1 ⊗ₖ dirichletLaplacian1D 2 1` preserves `y`-diffusion), yet its `x`-coupling
entry `((0, 0), (1, 0))` vanishes and the quadrature weight `0 * 1` fails `0 < w`. -/
theorem posDef_dirichletLaplacian2DMatrix_zero_one_and_degenerate_coupling :
    (dirichletLaplacian2DMatrix 2 2 0 1).PosDef ∧
      dirichletLaplacian2DMatrix 2 2 0 1 (0, 0) (1, 0) = 0 ∧
      ¬ (0 < (0 : ℝ) * 1) := by
  refine ⟨posDef_dirichletLaplacian2DMatrix_of_ne_zero 2 2 (Or.inr one_ne_zero), ?_, by norm_num⟩
  simp [dirichletLaplacian2DMatrix_apply]

/-- Sign-sharpness witness: negating `dirichletLaplacian2DMatrix 2 2 1 1` destroys positive
definiteness. -/
theorem not_posDef_neg_dirichletLaplacian2DMatrix_one_one :
    ¬ (-dirichletLaplacian2DMatrix 2 2 1 1).PosDef := by
  intro hpd
  have hdiag : 0 < (-dirichletLaplacian2DMatrix 2 2 1 1) (0, 0) (0, 0) := hpd.diag_pos
  simp only [Matrix.neg_apply, dirichletLaplacian2DMatrix_apply, ite_true,
    Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply] at hdiag
  norm_num at hdiag

end Witnesses

end NumericalAnalysis

/-! ### 6. Unscaled 2D Dirichlet Poisson Kronecker Matrix and Five-Point Sparsity -/

namespace PaperLib.NumericalAnalysis

open Matrix

section PoissonKronecker2D

/-- Five-point grid sparsity bound: any real matrix on `Fin m₁ × Fin m₂` whose nonzero
entries lie on the diagonal or at cardinal 4-neighbors satisfies
`A.nnz ≤ m₁ * m₂ + 2 * (m₁ * (m₂ - 1)) + 2 * ((m₁ - 1) * m₂)`. -/
theorem nnz_le_of_fivePoint_support {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ)
    (hsupp : ∀ p q : Fin m₁ × Fin m₂, A p q ≠ 0 →
      p = q ∨
        (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨ (p.1 = q.1 ∧ q.2.val + 1 = p.2.val) ∨
        (p.2 = q.2 ∧ p.1.val + 1 = q.1.val) ∨ (p.2 = q.2 ∧ q.1.val + 1 = p.1.val)) :
    A.nnz ≤ m₁ * m₂ + 2 * (m₁ * (m₂ - 1)) + 2 * ((m₁ - 1) * m₂) := by
  let F₀ : Finset ((Fin m₁ × Fin m₂) × (Fin m₁ × Fin m₂)) :=
    Finset.univ.image fun p : Fin m₁ × Fin m₂ ↦ (p, p)
  let F₁ : Finset ((Fin m₁ × Fin m₂) × (Fin m₁ × Fin m₂)) :=
    Finset.univ.image fun pk : Fin m₁ × Fin (m₂ - 1) ↦
      ((pk.1, ⟨pk.2.val, by omega⟩), (pk.1, ⟨pk.2.val + 1, by omega⟩))
  let F₂ : Finset ((Fin m₁ × Fin m₂) × (Fin m₁ × Fin m₂)) :=
    Finset.univ.image fun pk : Fin m₁ × Fin (m₂ - 1) ↦
      ((pk.1, ⟨pk.2.val + 1, by omega⟩), (pk.1, ⟨pk.2.val, by omega⟩))
  let F₃ : Finset ((Fin m₁ × Fin m₂) × (Fin m₁ × Fin m₂)) :=
    Finset.univ.image fun rk : Fin (m₁ - 1) × Fin m₂ ↦
      ((⟨rk.1.val, by omega⟩, rk.2), (⟨rk.1.val + 1, by omega⟩, rk.2))
  let F₄ : Finset ((Fin m₁ × Fin m₂) × (Fin m₁ × Fin m₂)) :=
    Finset.univ.image fun rk : Fin (m₁ - 1) × Fin m₂ ↦
      ((⟨rk.1.val + 1, by omega⟩, rk.2), (⟨rk.1.val, by omega⟩, rk.2))
  let F : Finset ((Fin m₁ × Fin m₂) × (Fin m₁ × Fin m₂)) := F₀ ∪ F₁ ∪ F₂ ∪ F₃ ∪ F₄
  have hsub : A.sparsityPattern ⊆ (F : Set ((Fin m₁ × Fin m₂) × (Fin m₁ × Fin m₂))) := by
    rintro ⟨p, q⟩ hpq
    rw [mem_sparsityPattern_iff] at hpq
    rw [Finset.mem_coe]
    rcases hsupp p q hpq with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩))))
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(p.1, ⟨p.2.val, by omega⟩), Finset.mem_univ _, ?_⟩))))
      ext <;> simp [h1, h2]
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(p.1, ⟨q.2.val, by omega⟩), Finset.mem_univ _, ?_⟩)))
      ext <;> simp [h1, h2]
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(⟨p.1.val, by omega⟩, p.2), Finset.mem_univ _, ?_⟩))
      ext <;> simp [h1, h2]
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(⟨q.1.val, by omega⟩, p.2), Finset.mem_univ _, ?_⟩)
      ext <;> simp [h1, h2]
  have hncard : A.nnz ≤ F.card := by
    rw [nnz_def, ← Set.ncard_coe_finset F]
    exact Set.ncard_le_ncard hsub F.finite_toSet
  have hcard : F.card ≤ F₀.card + F₁.card + F₂.card + F₃.card + F₄.card := by
    have h1 := Finset.card_union_le (F₀ ∪ F₁ ∪ F₂ ∪ F₃) F₄
    have h2 := Finset.card_union_le (F₀ ∪ F₁ ∪ F₂) F₃
    have h3 := Finset.card_union_le (F₀ ∪ F₁) F₂
    have h4 := Finset.card_union_le F₀ F₁
    dsimp only [F]
    omega
  have hc0 : F₀.card ≤ m₁ * m₂ := by
    simpa [F₀] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m₁ × Fin m₂))))
  have hc1 : F₁.card ≤ m₁ * (m₂ - 1) := by
    simpa [F₁] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m₁ × Fin (m₂ - 1)))))
  have hc2 : F₂.card ≤ m₁ * (m₂ - 1) := by
    simpa [F₂] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m₁ × Fin (m₂ - 1)))))
  have hc3 : F₃.card ≤ (m₁ - 1) * m₂ := by
    simpa [F₃] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin (m₁ - 1) × Fin m₂))))
  have hc4 : F₄.card ≤ (m₁ - 1) * m₂ := by
    simpa [F₄] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin (m₁ - 1) × Fin m₂))))
  omega

/-- Unscaled two-dimensional discrete Dirichlet Laplacian matrix on `Fin m₁ × Fin m₂`:
`Matrix.kroneckerSum (poissonTridiag m₁) (poissonTridiag m₂)`. -/
def poissonKronecker2D (m₁ m₂ : ℕ) : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  Matrix.kroneckerSum (poissonTridiag m₁) (poissonTridiag m₂)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.poissonKronecker2D`. -/
theorem poissonKronecker2D_def (m₁ m₂ : ℕ) :
    poissonKronecker2D m₁ m₂ = Matrix.kroneckerSum (poissonTridiag m₁) (poissonTridiag m₂) :=
  (rfl)

/-- Entrywise formula for `PaperLib.NumericalAnalysis.poissonKronecker2D`. -/
@[simp, grind =]
theorem poissonKronecker2D_apply (m₁ m₂ : ℕ) (p q : Fin m₁ × Fin m₂) :
    poissonKronecker2D m₁ m₂ p q =
      (if p.2 = q.2 then poissonTridiag m₁ p.1 q.1 else 0) +
        (if p.1 = q.1 then poissonTridiag m₂ p.2 q.2 else 0) := by
  rw [poissonKronecker2D_def, Matrix.kroneckerSum_apply]

/-- Kronecker-product decomposition of `PaperLib.NumericalAnalysis.poissonKronecker2D m₁ m₂`. -/
theorem poissonKronecker2D_eq_add_kronecker (m₁ m₂ : ℕ) :
    poissonKronecker2D m₁ m₂ =
      (poissonTridiag m₁ ⊗ₖ (1 : Matrix (Fin m₂) (Fin m₂) ℝ)) +
        ((1 : Matrix (Fin m₁) (Fin m₁) ℝ) ⊗ₖ poissonTridiag m₂) := by
  rw [poissonKronecker2D_def, Matrix.kroneckerSum_def]

/-- Scaling relation with the mesh-scaled 2D Dirichlet Laplacian
`NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h h` for nonzero grid spacing `h ≠ 0`. -/
theorem smul_dirichletLaplacian2DMatrix_eq_poissonKronecker2D (m₁ m₂ : ℕ) {h : ℝ} (hh : h ≠ 0) :
    h ^ 2 • _root_.NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h h =
      poissonKronecker2D m₁ m₂ := by
  rw [_root_.NumericalAnalysis.dirichletLaplacian2DMatrix_def, poissonKronecker2D_def,
    dirichletLaplacian1D_def, dirichletLaplacian1D_def, Matrix.smul_kroneckerSum, smul_smul,
    smul_smul]
  have hmul : h ^ 2 * (1 / h ^ 2) = 1 := by field_simp
  rw [hmul, one_smul, one_smul]

/-- `PaperLib.NumericalAnalysis.poissonKronecker2D m₁ m₂` is symmetric for all `m₁, m₂ : ℕ`. -/
theorem isSymm_poissonKronecker2D (m₁ m₂ : ℕ) : (poissonKronecker2D m₁ m₂).IsSymm := by
  rw [poissonKronecker2D_def]
  exact (isSymm_poissonTridiag m₁).kroneckerSum (isSymm_poissonTridiag m₂)

/-- `PaperLib.NumericalAnalysis.poissonKronecker2D m₁ m₂` is symmetric positive definite for all
`m₁, m₂ : ℕ`. -/
theorem posDef_poissonKronecker2D (m₁ m₂ : ℕ) : (poissonKronecker2D m₁ m₂).PosDef := by
  have heq :
      poissonKronecker2D m₁ m₂ = _root_.NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ 1 1 := by
    simpa using (smul_dirichletLaplacian2DMatrix_eq_poissonKronecker2D m₁ m₂ one_ne_zero).symm
  rw [heq]
  exact _root_.NumericalAnalysis.posDef_dirichletLaplacian2DMatrix m₁ m₂ one_ne_zero one_ne_zero

private lemma isZMatrix_poissonTridiag (m : ℕ) : (poissonTridiag m).IsZMatrix := by
  rw [isZMatrix_iff]
  intro i j hij
  simp only [poissonTridiag_apply]
  by_cases heq : i.val = j.val
  · exact absurd (Fin.ext heq) hij
  · rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim)]
    split_ifs <;> norm_num

/-- `PaperLib.NumericalAnalysis.poissonKronecker2D m₁ m₂` is a Z-matrix for all `m₁, m₂ : ℕ`. -/
theorem isZMatrix_poissonKronecker2D (m₁ m₂ : ℕ) : (poissonKronecker2D m₁ m₂).IsZMatrix := by
  rw [isZMatrix_iff]
  intro p q hpq
  rw [poissonKronecker2D_apply]
  have h1 : (if p.2 = q.2 then poissonTridiag m₁ p.1 q.1 else 0) ≤ 0 := by
    split_ifs with h
    · exact (isZMatrix_poissonTridiag m₁).offDiag_nonpos fun h1' ↦ hpq (Prod.ext h1' h)
    · exact le_rfl
  have h2 : (if p.1 = q.1 then poissonTridiag m₂ p.2 q.2 else 0) ≤ 0 := by
    split_ifs with h
    · exact (isZMatrix_poissonTridiag m₂).offDiag_nonpos fun h2' ↦ hpq (Prod.ext h h2')
    · exact le_rfl
  exact add_nonpos h1 h2

/-- `PaperLib.NumericalAnalysis.poissonKronecker2D m₁ m₂` is a Stieltjes matrix for all
`m₁, m₂ : ℕ`. -/
theorem isStieltjes_poissonKronecker2D (m₁ m₂ : ℕ) : (poissonKronecker2D m₁ m₂).IsStieltjes :=
  isStieltjes_iff_posDef.mpr ⟨isZMatrix_poissonKronecker2D m₁ m₂, posDef_poissonKronecker2D m₁ m₂⟩

/-- `PaperLib.NumericalAnalysis.poissonKronecker2D m₁ m₂` is a nonsingular M-matrix for all
`m₁, m₂ : ℕ`. -/
theorem isNonsingularMMatrix_poissonKronecker2D (m₁ m₂ : ℕ) :
    (poissonKronecker2D m₁ m₂).IsNonsingularMMatrix :=
  isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨isZMatrix_poissonKronecker2D m₁ m₂, isPMatrix_of_posDef (posDef_poissonKronecker2D m₁ m₂)⟩

private lemma support_poissonKronecker2D (m₁ m₂ : ℕ) (p q : Fin m₁ × Fin m₂)
    (hpq : poissonKronecker2D m₁ m₂ p q ≠ 0) :
    p = q ∨
      (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨ (p.1 = q.1 ∧ q.2.val + 1 = p.2.val) ∨
      (p.2 = q.2 ∧ p.1.val + 1 = q.1.val) ∨ (p.2 = q.2 ∧ q.1.val + 1 = p.1.val) := by
  by_cases heq : p = q
  · exact Or.inl heq
  · right
    rw [poissonKronecker2D_apply] at hpq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h ↦ heq (Prod.ext h1 h)
      have h2v : p.2.val ≠ q.2.val := fun h ↦ h2 (Fin.ext h)
      have hp2 : poissonTridiag m₂ p.2 q.2 ≠ 0 := fun h0 ↦
        hpq (by rw [ite_eq_right h2, ite_eq_left h1, h0, add_zero])
      simp only [poissonTridiag_apply, h2v, ite_false] at hp2
      have hadj : p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val := by
        by_contra hnot
        exact hp2 (ite_eq_right hnot)
      rcases hadj with ha | ha
      · exact Or.inl ⟨h1, ha⟩
      · exact Or.inr (Or.inl ⟨h1, ha⟩)
    · by_cases h2 : p.2 = q.2
      · have h1v : p.1.val ≠ q.1.val := fun h ↦ h1 (Fin.ext h)
        have hp1 : poissonTridiag m₁ p.1 q.1 ≠ 0 := fun h0 ↦
          hpq (by rw [ite_eq_left h2, ite_eq_right h1, h0, zero_add])
        simp only [poissonTridiag_apply, h1v, ite_false] at hp1
        have hadj : p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val := by
          by_contra hnot
          exact hp1 (ite_eq_right hnot)
        rcases hadj with ha | ha
        · exact Or.inr (Or.inr (Or.inl ⟨h2, ha⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h2, ha⟩))
      · exfalso; exact hpq (by rw [ite_eq_right h2, ite_eq_right h1, add_zero])

/-- Strict five-point sparsity bound for `PaperLib.NumericalAnalysis.poissonKronecker2D m₁ m₂` on
every nonempty grid (`1 ≤ m₁`, `1 ≤ m₂`): `nnz < 5 * (m₁ * m₂)`. -/
theorem nnz_poissonKronecker2D_lt (m₁ m₂ : ℕ) (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) :
    (poissonKronecker2D m₁ m₂).nnz < 5 * (m₁ * m₂) := by
  have hle := nnz_le_of_fivePoint_support (poissonKronecker2D m₁ m₂)
    (support_poissonKronecker2D m₁ m₂)
  have hsub1 : m₁ * (m₂ - 1) + m₁ = m₁ * m₂ := by
    calc m₁ * (m₂ - 1) + m₁ = m₁ * ((m₂ - 1) + 1) := by ring
      _ = m₁ * m₂ := by rw [Nat.sub_add_cancel h₂]
  have hsub2 : (m₁ - 1) * m₂ + m₂ = m₁ * m₂ := by
    calc (m₁ - 1) * m₂ + m₂ = ((m₁ - 1) + 1) * m₂ := by ring
      _ = m₁ * m₂ := by rw [Nat.sub_add_cancel h₁]
  omega

end PoissonKronecker2D

end PaperLib.NumericalAnalysis
