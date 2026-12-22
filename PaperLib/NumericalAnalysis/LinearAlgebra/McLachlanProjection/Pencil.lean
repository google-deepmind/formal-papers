module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Complex Frame Pencils, Orthogonal Range Projectors, and McLachlan Projection

This module formalizes complex frame matrix pencils `(Vᴴ * V, Vᴴ * H * V)`, orthogonal range and
complement projectors, the McLachlan time-dependent variational principle and four-way Galerkin
equivalence, Gram-norm conservation and reduced exponential flows, and the a posteriori projection
defect and variation-of-constants trajectory error bound for linear Schrödinger equations.

## Main declarations

* `PaperLib.Matrix.mclachlanGram`, `PaperLib.Matrix.mclachlanProjOp`,
  `PaperLib.Matrix.mclachlanRangeProj`, `PaperLib.Matrix.mclachlanComplProj`,
  `PaperLib.Matrix.mclachlanGenerator`: the frame Gram matrix `Vᴴ * V`, projected operator
  `Vᴴ * H * V`, orthogonal range and complement projectors, and reduced pencil generator
  `(mclachlanGram V)⁻¹ * mclachlanProjOp V H`.
* `PaperLib.Matrix.mclachlanResidual`, `PaperLib.Matrix.galerkinLinearResidual`: McLachlan
  variational and general linear Galerkin velocity residuals on `EuclideanSpace ℂ κ`.
* `PaperLib.Matrix.mclachlanDefect`, `PaperLib.Matrix.mclachlanCumulError`: instantaneous
  projection defect and cumulative a posteriori error bound.
* `PaperLib.Matrix.mclachlanCoeffFlow`, `PaperLib.Matrix.mclachlanStateFlow`: reduced coefficient
  propagator flow and lifted state trajectory.
* `PaperLib.Matrix.mclachlanResidual_eq_add`, `PaperLib.Matrix.mclachlan_variational_tfae`,
  `PaperLib.Matrix.existsUnique_mclachlanResidual_minimizer`: exact Pythagorean residual splitting,
  four-way variational/Galerkin equivalence, and unique velocity minimizer.
* `PaperLib.Matrix.hasDerivAt_inner_mclachlanGram_eq_zero`,
  `PaperLib.Matrix.inner_mclachlanGram_conserved`,
  `PaperLib.Matrix.eq_mclachlanCoeffFlow_of_ode`,
  `PaperLib.Matrix.eq_mclachlanStateFlow_of_ode`: Gram-norm conservation and global ODE uniqueness
  of reduced and lifted McLachlan flows.
* `PaperLib.Matrix.norm_mclachlanComplProj_arnoldi`,
  `PaperLib.Matrix.schrodingerFlow_sub_eq_duhamel`,
  `PaperLib.Matrix.norm_schrodingerFlow_sub_le_mclachlanCumulError`,
  `PaperLib.Matrix.mclachlanCumulError_eq_zero_of_invariant`: Arnoldi defect identity, exact
  Duhamel error formula, variation-of-constants defect bound, and exactness on `H`-invariant
  subspaces.

## References

* Jeongbin Jo, *McLachlan-projected reduced dynamics for ill-posed Schrödingerized backward
  diffusion*, arXiv:2605.17996 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator
open Matrix

namespace PaperLib.Matrix

/-! ### Definitions and Basic Simp API -/

section DefsNoDecEq

variable {ι κ : Type*} [Fintype ι]

/-- The frame Gram (overlap) matrix `S_V = Vᴴ * V` associated with a complex frame `V`. -/
noncomputable def mclachlanGram (V : Matrix ι κ ℂ) : Matrix κ κ ℂ := Vᴴ * V

/-- Definitional expansion of `PaperLib.Matrix.mclachlanGram`. -/
theorem mclachlanGram_def (V : Matrix ι κ ℂ) : mclachlanGram V = Vᴴ * V := by rfl

@[simp, grind =]
theorem mclachlanGram_apply (V : Matrix ι κ ℂ) (j k : κ) :
    mclachlanGram V j k = ∑ i : ι, star (V i j) * V i k := by
  rw [mclachlanGram_def, Matrix.mul_apply]; rfl

/-- The projected operator `H_V = Vᴴ * H * V` associated with a complex frame `V` and matrix `H`. -/
noncomputable def mclachlanProjOp (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  Vᴴ * H * V

/-- Definitional expansion of `PaperLib.Matrix.mclachlanProjOp`. -/
theorem mclachlanProjOp_def (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) :
    mclachlanProjOp V H = Vᴴ * H * V := by rfl

@[simp, grind =]
theorem mclachlanProjOp_zero (V : Matrix ι κ ℂ) :
    mclachlanProjOp V (0 : Matrix ι ι ℂ) = 0 := by simp [mclachlanProjOp_def]

@[simp, grind =]
theorem mclachlanProjOp_one [DecidableEq ι] (V : Matrix ι κ ℂ) :
    mclachlanProjOp V (1 : Matrix ι ι ℂ) = mclachlanGram V := by
  simp [mclachlanProjOp_def, mclachlanGram_def]

@[simp, grind =]
theorem mclachlanProjOp_add (V : Matrix ι κ ℂ) (H₁ H₂ : Matrix ι ι ℂ) :
    mclachlanProjOp V (H₁ + H₂) = mclachlanProjOp V H₁ + mclachlanProjOp V H₂ := by
  rw [mclachlanProjOp_def, Matrix.mul_add, Matrix.add_mul, ← mclachlanProjOp_def,
    ← mclachlanProjOp_def]

@[simp, grind =]
theorem mclachlanProjOp_smul (V : Matrix ι κ ℂ) (α : ℂ) (H : Matrix ι ι ℂ) :
    mclachlanProjOp V (α • H) = α • mclachlanProjOp V H := by simp [mclachlanProjOp_def]

end DefsNoDecEq

section DefsKappaDecEq

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The orthogonal range projector `P_V = V * (mclachlanGram V)⁻¹ * Vᴴ` onto the column space
of `V` when `V` has full column rank. -/
noncomputable def mclachlanRangeProj (V : Matrix ι κ ℂ) : Matrix ι ι ℂ :=
  V * (mclachlanGram V)⁻¹ * Vᴴ

/-- Definitional expansion of `PaperLib.Matrix.mclachlanRangeProj`. -/
theorem mclachlanRangeProj_def (V : Matrix ι κ ℂ) :
    mclachlanRangeProj V = V * (mclachlanGram V)⁻¹ * Vᴴ := by rfl

@[simp, grind =]
theorem zero_mclachlanRangeProj : mclachlanRangeProj (0 : Matrix ι κ ℂ) = 0 := by
  simp [mclachlanRangeProj_def]

/-- The reduced pencil generator `G_{V, H} = (mclachlanGram V)⁻¹ * mclachlanProjOp V H`. -/
noncomputable def mclachlanGenerator (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  (mclachlanGram V)⁻¹ * mclachlanProjOp V H

/-- Definitional expansion of `PaperLib.Matrix.mclachlanGenerator`. -/
theorem mclachlanGenerator_def (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) :
    mclachlanGenerator V H = (mclachlanGram V)⁻¹ * mclachlanProjOp V H := by rfl

@[simp, grind =]
theorem mclachlanGenerator_zero (V : Matrix ι κ ℂ) :
    mclachlanGenerator V (0 : Matrix ι ι ℂ) = 0 := by simp [mclachlanGenerator_def]

@[simp, grind =]
theorem mclachlanGenerator_add (V : Matrix ι κ ℂ) (H₁ H₂ : Matrix ι ι ℂ) :
    mclachlanGenerator V (H₁ + H₂) = mclachlanGenerator V H₁ + mclachlanGenerator V H₂ := by
  rw [mclachlanGenerator_def, mclachlanProjOp_add, Matrix.mul_add, ← mclachlanGenerator_def,
    ← mclachlanGenerator_def]

@[simp, grind =]
theorem mclachlanGenerator_smul (V : Matrix ι κ ℂ) (α : ℂ) (H : Matrix ι ι ℂ) :
    mclachlanGenerator V (α • H) = α • mclachlanGenerator V H := by simp [mclachlanGenerator_def]

/-- The reduced coefficient flow `t ↦ exp(-i t G_{V, H}) c₀` solving the reduced McLachlan
equation `i S_V c'(t) = H_V c(t)` when `V` has full column rank. -/
noncomputable def mclachlanCoeffFlow (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (c₀ : EuclideanSpace ℂ κ) (t : ℝ) : EuclideanSpace ℂ κ :=
  (NormedSpace.exp ((-Complex.I * t) • mclachlanGenerator V H)).toEuclideanLin c₀

/-- Definitional expansion of `PaperLib.Matrix.mclachlanCoeffFlow`. -/
theorem mclachlanCoeffFlow_def (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (c₀ : EuclideanSpace ℂ κ) (t : ℝ) :
    mclachlanCoeffFlow V H c₀ t =
      (NormedSpace.exp ((-Complex.I * t) • mclachlanGenerator V H)).toEuclideanLin c₀ := by rfl

@[simp, grind =]
theorem mclachlanCoeffFlow_zero (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (c₀ : EuclideanSpace ℂ κ) : mclachlanCoeffFlow V H c₀ 0 = c₀ := by simp [mclachlanCoeffFlow_def]

@[simp, grind =]
theorem mclachlanCoeffFlow_map_zero (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) (t : ℝ) :
    mclachlanCoeffFlow V H 0 t = 0 := by simp [mclachlanCoeffFlow_def]

end DefsKappaDecEq

section DefsFullDecEq

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The complementary orthogonal range projector `Q_V = 1 - mclachlanRangeProj V`. -/
noncomputable def mclachlanComplProj (V : Matrix ι κ ℂ) : Matrix ι ι ℂ :=
  1 - mclachlanRangeProj V

/-- Definitional expansion of `PaperLib.Matrix.mclachlanComplProj`. -/
theorem mclachlanComplProj_def (V : Matrix ι κ ℂ) :
    mclachlanComplProj V = 1 - mclachlanRangeProj V := by rfl

@[simp, grind =]
theorem zero_mclachlanComplProj : mclachlanComplProj (0 : Matrix ι κ ℂ) = 1 := by
  simp [mclachlanComplProj_def]

@[simp, grind =]
theorem mclachlanRangeProj_add_mclachlanComplProj (V : Matrix ι κ ℂ) :
    mclachlanRangeProj V + mclachlanComplProj V = 1 := by simp [mclachlanComplProj_def]

/-- The McLachlan variational velocity residual functional `‖V dc + i H V c‖_2 ^ 2` for a reduced
state `c` and candidate velocity `dc`. -/
noncomputable def mclachlanResidual (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (dc c : EuclideanSpace ℂ κ) : ℝ :=
  ‖V.toEuclideanLin dc + Complex.I • H.toEuclideanLin (V.toEuclideanLin c)‖ ^ 2

/-- Definitional expansion of `PaperLib.Matrix.mclachlanResidual`. -/
theorem mclachlanResidual_def (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (dc c : EuclideanSpace ℂ κ) :
    mclachlanResidual V H dc c =
      ‖V.toEuclideanLin dc + Complex.I • H.toEuclideanLin (V.toEuclideanLin c)‖ ^ 2 := by rfl

@[simp, grind =]
theorem mclachlanResidual_zero_zero (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) :
    mclachlanResidual V H 0 0 = 0 := by simp [mclachlanResidual_def]

/-- The general linear Galerkin velocity residual functional `‖V dc - A V c‖_2 ^ 2` associated
with the linear evolution equation `u' = A u`. -/
noncomputable def galerkinLinearResidual (V : Matrix ι κ ℂ) (A : Matrix ι ι ℂ)
    (dc c : EuclideanSpace ℂ κ) : ℝ :=
  ‖V.toEuclideanLin dc - A.toEuclideanLin (V.toEuclideanLin c)‖ ^ 2

/-- Definitional expansion of `PaperLib.Matrix.galerkinLinearResidual`. -/
theorem galerkinLinearResidual_def (V : Matrix ι κ ℂ) (A : Matrix ι ι ℂ)
    (dc c : EuclideanSpace ℂ κ) :
    galerkinLinearResidual V A dc c =
      ‖V.toEuclideanLin dc - A.toEuclideanLin (V.toEuclideanLin c)‖ ^ 2 := by rfl

@[simp, grind =]
theorem galerkinLinearResidual_zero_zero (V : Matrix ι κ ℂ) (A : Matrix ι ι ℂ) :
    galerkinLinearResidual V A 0 0 = 0 := by simp [galerkinLinearResidual_def]

/-- The instantaneous a posteriori projection defect `‖Q_V H Ψ_m(t)‖_2` of a state trajectory
`Ψ_m` at time `t`. -/
noncomputable def mclachlanDefect (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (Ψ_m : ℝ → EuclideanSpace ℂ ι) (t : ℝ) : ℝ :=
  ‖(mclachlanComplProj V).toEuclideanLin (H.toEuclideanLin (Ψ_m t))‖

/-- Definitional expansion of `PaperLib.Matrix.mclachlanDefect`. -/
theorem mclachlanDefect_def (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (Ψ_m : ℝ → EuclideanSpace ℂ ι) (t : ℝ) :
    mclachlanDefect V H Ψ_m t =
      ‖(mclachlanComplProj V).toEuclideanLin (H.toEuclideanLin (Ψ_m t))‖ := by rfl

@[simp, grind =]
theorem mclachlanDefect_zero_right (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) (t : ℝ) :
    mclachlanDefect V H (fun _ ↦ 0) t = 0 := by simp [mclachlanDefect_def]

/-- The cumulative a posteriori projection error bound
`‖Q_V Ψ₀‖_2 + ∫ s in 0..t, mclachlanDefect V H Ψ_m s`. -/
noncomputable def mclachlanCumulError (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (Ψ₀ : EuclideanSpace ℂ ι) (Ψ_m : ℝ → EuclideanSpace ℂ ι) (t : ℝ) : ℝ :=
  ‖(mclachlanComplProj V).toEuclideanLin Ψ₀‖ + ∫ s in (0 : ℝ)..t, mclachlanDefect V H Ψ_m s

/-- Definitional expansion of `PaperLib.Matrix.mclachlanCumulError`. -/
theorem mclachlanCumulError_def (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (Ψ₀ : EuclideanSpace ℂ ι) (Ψ_m : ℝ → EuclideanSpace ℂ ι) (t : ℝ) :
    mclachlanCumulError V H Ψ₀ Ψ_m t =
      ‖(mclachlanComplProj V).toEuclideanLin Ψ₀‖ +
        ∫ s in (0 : ℝ)..t, mclachlanDefect V H Ψ_m s := by rfl

@[simp, grind =]
theorem mclachlanCumulError_zero (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (Ψ₀ : EuclideanSpace ℂ ι) (Ψ_m : ℝ → EuclideanSpace ℂ ι) :
    mclachlanCumulError V H Ψ₀ Ψ_m 0 = ‖(mclachlanComplProj V).toEuclideanLin Ψ₀‖ := by
  simp [mclachlanCumulError_def]

/-- The lifted reduced McLachlan state trajectory
`t ↦ V (mclachlanCoeffFlow V H ((S_V⁻¹ * Vᴴ) Ψ₀) t)` in `EuclideanSpace ℂ ι`. -/
noncomputable def mclachlanStateFlow (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (Ψ₀ : EuclideanSpace ℂ ι) (t : ℝ) : EuclideanSpace ℂ ι :=
  V.toEuclideanLin (mclachlanCoeffFlow V H (((mclachlanGram V)⁻¹ * Vᴴ).toEuclideanLin Ψ₀) t)

/-- Definitional expansion of `PaperLib.Matrix.mclachlanStateFlow`. -/
theorem mclachlanStateFlow_def (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (Ψ₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    mclachlanStateFlow V H Ψ₀ t =
      V.toEuclideanLin
        (mclachlanCoeffFlow V H (((mclachlanGram V)⁻¹ * Vᴴ).toEuclideanLin Ψ₀) t) := by rfl

@[simp, grind =]
theorem mclachlanStateFlow_zero (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (Ψ₀ : EuclideanSpace ℂ ι) :
    mclachlanStateFlow V H Ψ₀ 0 = (mclachlanRangeProj V).toEuclideanLin Ψ₀ := by
  simp [mclachlanStateFlow_def, mclachlanRangeProj_def, Matrix.mul_assoc]

@[simp, grind =]
theorem mclachlanStateFlow_map_zero (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) (t : ℝ) :
    mclachlanStateFlow V H 0 t = 0 := by simp [mclachlanStateFlow_def]

end DefsFullDecEq

/-! ### Frame Gram Matrix and Orthogonal Range Projector -/

section Injectivity

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A matrix `V` induces an injective linear map on `EuclideanSpace ℂ κ` if and only if
`V.mulVec` is injective on `κ → ℂ`. -/
theorem injective_toEuclideanLin_iff_mulVec (V : Matrix ι κ ℂ) :
    Function.Injective V.toEuclideanLin ↔ Function.Injective V.mulVec := by
  constructor
  · intro h x y hxy
    have heq : V.toEuclideanLin (WithLp.toLp 2 x) = V.toEuclideanLin (WithLp.toLp 2 y) := by
      simpa only [toLpLin_toLp, mulVecLin_apply] using congrArg (WithLp.toLp 2) hxy
    exact congrArg WithLp.ofLp (h heq)
  · intro h x y hxy
    have heq : V *ᵥ x.ofLp = V *ᵥ y.ofLp := by
      simpa only [ofLp_toLpLin, mulVecLin_apply] using congrArg WithLp.ofLp hxy
    exact WithLp.ofLp_injective 2 (h heq)

/-- Right-multiplying a full-column-rank frame `V` by a nonsingular basis-change matrix `R`
preserves full column rank. -/
theorem mulVec_injective_mul_of_isUnit {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec)
    {R : Matrix κ κ ℂ} (hR : IsUnit R) :
    Function.Injective (V * R).mulVec := fun _ _ hxy ↦
  mulVec_injective_of_isUnit hR (hV (by rwa [mulVec_mulVec, mulVec_mulVec]))

end Injectivity

section GramSymmetry

variable {ι κ : Type*} [Fintype ι]

/-- The frame Gram matrix `mclachlanGram V = Vᴴ * V` is always Hermitian. -/
theorem isHermitian_mclachlanGram (V : Matrix ι κ ℂ) : (mclachlanGram V).IsHermitian :=
  isHermitian_conjTranspose_mul_self V

/-- If `H` is Hermitian, then the projected operator `mclachlanProjOp V H = Vᴴ * H * V` is
Hermitian. -/
theorem isHermitian_mclachlanProjOp (V : Matrix ι κ ℂ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) : (mclachlanProjOp V H).IsHermitian :=
  isHermitian_conjTranspose_mul_mul V hH

/-- For an orthonormal-column frame (`Vᴴ * V = 1`), the Gram matrix is the identity. -/
theorem mclachlanGram_of_conjTranspose_mul_self_eq_one [DecidableEq κ] {V : Matrix ι κ ℂ}
    (hV : Vᴴ * V = 1) : mclachlanGram V = 1 := hV

end GramSymmetry

section GramPosDef

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- If `V` has full column rank (`Function.Injective V.mulVec`), its Gram matrix `mclachlanGram V`
is Hermitian positive definite. -/
theorem posDef_mclachlanGram {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec) :
    (mclachlanGram V).PosDef :=
  PosDef.conjTranspose_mul_self V hV

end GramPosDef

section ProjectorAlgebra

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- If `V` has full column rank, its Gram matrix `mclachlanGram V` is invertible (`IsUnit`). -/
theorem isUnit_mclachlanGram {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec) :
    IsUnit (mclachlanGram V) :=
  (posDef_mclachlanGram hV).isUnit

/-- The orthogonal range projector `mclachlanRangeProj V` is Hermitian for every frame `V`. -/
theorem isHermitian_mclachlanRangeProj (V : Matrix ι κ ℂ) :
    (mclachlanRangeProj V).IsHermitian := by
  rw [IsHermitian, mclachlanRangeProj_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, (isHermitian_mclachlanGram V).eq,
    Matrix.mul_assoc]

/-- If `V` has full column rank, `mclachlanRangeProj V` acts as a left identity on `V`. -/
theorem mclachlanRangeProj_mul_frame {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec) :
    mclachlanRangeProj V * V = V := by
  rw [mclachlanRangeProj_def, Matrix.mul_assoc (V * (mclachlanGram V)⁻¹), ← mclachlanGram_def,
    Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_mclachlanGram hV)),
    Matrix.mul_one]

/-- If `V` has full column rank, `mclachlanRangeProj V` acts as a right identity on `Vᴴ`. -/
theorem conjTranspose_mul_mclachlanRangeProj {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) :
    Vᴴ * mclachlanRangeProj V = Vᴴ := by
  rw [mclachlanRangeProj_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mclachlanGram_def,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_mclachlanGram hV)), Matrix.one_mul]

/-- If `V` has full column rank, `mclachlanRangeProj V` satisfies `P_V * P_V = P_V`. -/
theorem mclachlanRangeProj_mul_self {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec) :
    mclachlanRangeProj V * mclachlanRangeProj V = mclachlanRangeProj V := by
  calc
    mclachlanRangeProj V * mclachlanRangeProj V
        = (mclachlanRangeProj V * V) * (mclachlanGram V)⁻¹ * Vᴴ := by
          nth_rw 2 [mclachlanRangeProj_def]; simp only [Matrix.mul_assoc]
    _ = mclachlanRangeProj V := by rw [mclachlanRangeProj_mul_frame hV, mclachlanRangeProj_def]

/-- If `V` has full column rank, `mclachlanRangeProj V` is an idempotent matrix. -/
theorem isIdempotentElem_mclachlanRangeProj {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) :
    IsIdempotentElem (mclachlanRangeProj V) :=
  mclachlanRangeProj_mul_self hV

/-- **Basis-change invariance of the orthogonal range projector**: for any nonsingular `R`,
`mclachlanRangeProj (V * R) = mclachlanRangeProj V` when `V` has full column rank. -/
theorem mclachlanRangeProj_mul_isUnit {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec)
    {R : Matrix κ κ ℂ} (hR : IsUnit R) :
    mclachlanRangeProj (V * R) = mclachlanRangeProj V := by
  have hS : IsUnit (mclachlanGram V) := isUnit_mclachlanGram hV
  have hRh : IsUnit Rᴴ := star_eq_conjTranspose R ▸ hR.star
  have hgram : mclachlanGram (V * R) = Rᴴ * (mclachlanGram V * R) := by
    rw [mclachlanGram_def, conjTranspose_mul, mclachlanGram_def, Matrix.mul_assoc, Matrix.mul_assoc]
  have hinv : (mclachlanGram (V * R))⁻¹ = R⁻¹ * (mclachlanGram V)⁻¹ * (Rᴴ)⁻¹ := by
    have _ := hS.mul hR; rw [hgram, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  calc
    mclachlanRangeProj (V * R)
        = V * (R * (R⁻¹ * ((mclachlanGram V)⁻¹ * ((Rᴴ)⁻¹ * (Rᴴ * Vᴴ))))) := by
          rw [mclachlanRangeProj_def, hinv, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = mclachlanRangeProj V := by
          rw [← Matrix.mul_assoc (Rᴴ)⁻¹,
            nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hRh), Matrix.one_mul,
            ← Matrix.mul_assoc R,
            mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hR), Matrix.one_mul,
            mclachlanRangeProj_def, Matrix.mul_assoc]

/-- An orthonormal-column frame (`Vᴴ * V = 1`) has full column rank
(`Function.Injective V.mulVec`). -/
theorem mulVec_injective_of_conjTranspose_mul_self_eq_one {V : Matrix ι κ ℂ}
    (hV : Vᴴ * V = 1) : Function.Injective V.mulVec := by
  intro x y hxy
  have h1 : (Vᴴ * V) *ᵥ x = (Vᴴ * V) *ᵥ y := by rw [← mulVec_mulVec, hxy, mulVec_mulVec]
  simpa only [hV, one_mulVec] using h1

/-- For an orthonormal-column frame (`Vᴴ * V = 1`), the orthogonal range projector simplifies to
`V * Vᴴ`. -/
theorem mclachlanRangeProj_of_conjTranspose_mul_self_eq_one {V : Matrix ι κ ℂ}
    (hV : Vᴴ * V = 1) : mclachlanRangeProj V = V * Vᴴ := by
  rw [mclachlanRangeProj_def, mclachlanGram_def, hV, inv_one, Matrix.mul_one]

/-- Intertwining identity `V * G_{V, H} = P_V * H * V` relating the reduced generator to the
projected state operator. -/
theorem mul_mclachlanGenerator (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) :
    V * mclachlanGenerator V H = mclachlanRangeProj V * H * V := by
  simp only [mclachlanGenerator_def, mclachlanProjOp_def, mclachlanRangeProj_def, Matrix.mul_assoc]

/-- **Orthonormal generator reduction**: if `V` has orthonormal columns (`Vᴴ * V = 1`), then
`mclachlanGenerator V H = mclachlanProjOp V H`. -/
theorem mclachlanGenerator_of_conjTranspose_mul_self_eq_one {V : Matrix ι κ ℂ}
    (hV : Vᴴ * V = 1) (H : Matrix ι ι ℂ) :
    mclachlanGenerator V H = mclachlanProjOp V H := by
  rw [mclachlanGenerator_def, mclachlanGram_def, hV, inv_one, Matrix.one_mul]

/-- Equivalence between `dc = (-i) • G_{V, H} c` and the projected pencil equation
`i • S_V dc = H_V c` when `V` has full column rank. -/
theorem eq_neg_I_smul_mclachlanGenerator_iff {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) (H : Matrix ι ι ℂ) (dc c : EuclideanSpace ℂ κ) :
    dc = (-Complex.I) • (mclachlanGenerator V H).toEuclideanLin c ↔
      Complex.I • (mclachlanGram V).toEuclideanLin dc = (mclachlanProjOp V H).toEuclideanLin c := by
  have hS : IsUnit (mclachlanGram V) := isUnit_mclachlanGram hV
  constructor
  · rintro rfl
    rw [map_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, mclachlanGenerator_def,
      toLpLin_mul_same, LinearMap.comp_apply, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS), toLpLin_one, LinearMap.id_apply]
  · intro h
    have h1 := congrArg (fun x ↦ (-Complex.I) • (mclachlanGram V)⁻¹.toEuclideanLin x) h
    simpa only [map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
      ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS), toLpLin_one, LinearMap.id_apply,
      mclachlanGenerator_def] using h1

end ProjectorAlgebra

section ProjectorMetric

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The complementary range projector `mclachlanComplProj V = 1 - P_V` is Hermitian. -/
theorem isHermitian_mclachlanComplProj (V : Matrix ι κ ℂ) :
    (mclachlanComplProj V).IsHermitian :=
  isHermitian_one.sub (isHermitian_mclachlanRangeProj V)

/-- If `V` has full column rank, `mclachlanComplProj V` annihilates `V` on the right. -/
theorem mclachlanComplProj_mul_frame {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec) :
    mclachlanComplProj V * V = 0 := by
  rw [mclachlanComplProj_def, Matrix.sub_mul, Matrix.one_mul, mclachlanRangeProj_mul_frame hV,
    sub_self]

/-- If `V` has full column rank, `Vᴴ` annihilates `mclachlanComplProj V` on the left. -/
theorem conjTranspose_mul_mclachlanComplProj {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) :
    Vᴴ * mclachlanComplProj V = 0 := by
  rw [mclachlanComplProj_def, Matrix.mul_sub, Matrix.mul_one,
    conjTranspose_mul_mclachlanRangeProj hV, sub_self]

/-- If `V` has full column rank, `P_V * Q_V = 0`. -/
theorem mclachlanRangeProj_mul_mclachlanComplProj {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) :
    mclachlanRangeProj V * mclachlanComplProj V = 0 := by
  rw [mclachlanComplProj_def, Matrix.mul_sub, Matrix.mul_one, mclachlanRangeProj_mul_self hV,
    sub_self]

/-- If `V` has full column rank, `Q_V * P_V = 0`. -/
theorem mclachlanComplProj_mul_mclachlanRangeProj {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) :
    mclachlanComplProj V * mclachlanRangeProj V = 0 := by
  rw [mclachlanComplProj_def, Matrix.sub_mul, Matrix.one_mul, mclachlanRangeProj_mul_self hV,
    sub_self]

/-- If `V` has full column rank, `mclachlanComplProj V` satisfies `Q_V * Q_V = Q_V`. -/
theorem mclachlanComplProj_mul_self {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec) :
    mclachlanComplProj V * mclachlanComplProj V = mclachlanComplProj V :=
  (isIdempotentElem_mclachlanRangeProj hV).one_sub

/-- If `V` has full column rank, `mclachlanComplProj V` is an idempotent matrix. -/
theorem isIdempotentElem_mclachlanComplProj {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) :
    IsIdempotentElem (mclachlanComplProj V) :=
  mclachlanComplProj_mul_self hV

/-- Decomposition of any vector `w : EuclideanSpace ℂ ι` into its range and complement
components. -/
theorem eq_mclachlanRangeProj_add_mclachlanComplProj_apply (V : Matrix ι κ ℂ)
    (w : EuclideanSpace ℂ ι) :
    w = (mclachlanRangeProj V).toEuclideanLin w + (mclachlanComplProj V).toEuclideanLin w := by
  calc
    w = (mclachlanRangeProj V + mclachlanComplProj V).toEuclideanLin w := by
          rw [mclachlanRangeProj_add_mclachlanComplProj]; simp
    _ = (mclachlanRangeProj V).toEuclideanLin w + (mclachlanComplProj V).toEuclideanLin w := by
          rw [map_add, LinearMap.add_apply]

/-- **Orthogonality of range and complement projections**: if `V` has full column rank,
`⟪P_V x, Q_V y⟫ = 0` for all `x, y : EuclideanSpace ℂ ι`. -/
theorem inner_mclachlanRangeProj_mclachlanComplProj {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) (x y : EuclideanSpace ℂ ι) :
    ⟪(mclachlanRangeProj V).toEuclideanLin x, (mclachlanComplProj V).toEuclideanLin y⟫_ℂ = 0 := by
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
    (isHermitian_mclachlanRangeProj V).eq, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    mclachlanRangeProj_mul_mclachlanComplProj hV, map_zero, LinearMap.zero_apply, inner_zero_right]

/-- **Pythagorean identity for the range projector**: if `V` has full column rank,
`‖w‖ ^ 2 = ‖P_V w‖ ^ 2 + ‖Q_V w‖ ^ 2` for every `w : EuclideanSpace ℂ ι`. -/
theorem norm_sq_eq_mclachlanRangeProj_add_mclachlanComplProj {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) (w : EuclideanSpace ℂ ι) :
    ‖w‖ ^ 2 = ‖(mclachlanRangeProj V).toEuclideanLin w‖ ^ 2 +
      ‖(mclachlanComplProj V).toEuclideanLin w‖ ^ 2 := by
  conv_lhs => rw [eq_mclachlanRangeProj_add_mclachlanComplProj_apply V w]
  simp only [sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_mclachlanRangeProj_mclachlanComplProj hV w w)

/-- Pointwise contraction bound `‖P_V w‖ ≤ ‖w‖` for full-column-rank `V`. -/
theorem norm_toEuclideanLin_mclachlanRangeProj_le {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) (w : EuclideanSpace ℂ ι) :
    ‖(mclachlanRangeProj V).toEuclideanLin w‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_mclachlanRangeProj_add_mclachlanComplProj hV w]
  linarith [sq_nonneg ‖(mclachlanComplProj V).toEuclideanLin w‖]

/-- Pointwise contraction bound `‖Q_V w‖ ≤ ‖w‖` for full-column-rank `V`. -/
theorem norm_toEuclideanLin_mclachlanComplProj_le {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) (w : EuclideanSpace ℂ ι) :
    ‖(mclachlanComplProj V).toEuclideanLin w‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_mclachlanRangeProj_add_mclachlanComplProj hV w]
  linarith [sq_nonneg ‖(mclachlanRangeProj V).toEuclideanLin w‖]

/-- **Contraction bound for `P_V`**: `‖mclachlanRangeProj V‖ ≤ 1` in the Euclidean spectral
operator norm (including on empty index types). -/
theorem l2_opNorm_mclachlanRangeProj_le_one {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) :
    ‖mclachlanRangeProj V‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul, toEuclideanCLM_apply]; exact norm_toEuclideanLin_mclachlanRangeProj_le hV w

/-- **Contraction bound for `Q_V`**: `‖mclachlanComplProj V‖ ≤ 1` in the Euclidean spectral
operator norm (including on empty index types). -/
theorem l2_opNorm_mclachlanComplProj_le_one {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) :
    ‖mclachlanComplProj V‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul, toEuclideanCLM_apply]; exact norm_toEuclideanLin_mclachlanComplProj_le hV w

/-- If `V` has full column rank, the Euclidean range of `mclachlanRangeProj V` equals the
Euclidean range of `V`. -/
theorem range_toEuclideanLin_mclachlanRangeProj {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) :
    LinearMap.range (mclachlanRangeProj V).toEuclideanLin = LinearMap.range V.toEuclideanLin := by
  ext w; simp only [LinearMap.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨((mclachlanGram V)⁻¹ * Vᴴ).toEuclideanLin x, by
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc, ← mclachlanRangeProj_def]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨V.toEuclideanLin c, by
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mclachlanRangeProj_mul_frame hV]⟩

/-- If `V` has full column rank, `P_V w = w` if and only if
`w ∈ LinearMap.range V.toEuclideanLin`. -/
theorem toEuclideanLin_mclachlanRangeProj_eq_self_iff {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) (w : EuclideanSpace ℂ ι) :
    (mclachlanRangeProj V).toEuclideanLin w = w ↔ w ∈ LinearMap.range V.toEuclideanLin := by
  rw [← range_toEuclideanLin_mclachlanRangeProj hV, LinearMap.mem_range]
  refine ⟨fun hw ↦ ⟨w, hw⟩, ?_⟩
  rintro ⟨x, rfl⟩
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mclachlanRangeProj_mul_self hV]

/-- For every frame `V`, `P_V w = w` if and only if `Q_V w = 0`. -/
theorem toEuclideanLin_mclachlanRangeProj_eq_self_iff_compl_eq_zero (V : Matrix ι κ ℂ)
    (w : EuclideanSpace ℂ ι) :
    (mclachlanRangeProj V).toEuclideanLin w = w ↔
      (mclachlanComplProj V).toEuclideanLin w = 0 := by
  rw [mclachlanComplProj_def, map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, eq_comm]

/-- If `V` has full column rank, `w ∈ LinearMap.range V.toEuclideanLin` if and only if
`Q_V w = 0`. -/
theorem mem_range_toEuclideanLin_iff_mclachlanComplProj_eq_zero {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) (w : EuclideanSpace ℂ ι) :
    w ∈ LinearMap.range V.toEuclideanLin ↔ (mclachlanComplProj V).toEuclideanLin w = 0 := by
  rw [← toEuclideanLin_mclachlanRangeProj_eq_self_iff hV,
    toEuclideanLin_mclachlanRangeProj_eq_self_iff_compl_eq_zero]

end ProjectorMetric

/-! ### McLachlan Variational Principle and Four-Way Galerkin Equivalence -/

section Variational

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Pythagorean splitting of the general linear Galerkin residual**: for any full-column-rank
frame `V` and matrix `A`, `galerkinLinearResidual` decomposes into the irreducible complement
defect `‖Q_V A V c‖ ^ 2` plus `‖V (dc - S_V⁻¹ Vᴴ A V c)‖ ^ 2`. -/
theorem galerkinLinearResidual_eq_add {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec)
    (A : Matrix ι ι ℂ) (dc c : EuclideanSpace ℂ κ) :
    galerkinLinearResidual V A dc c =
      ‖(mclachlanComplProj V).toEuclideanLin (A.toEuclideanLin (V.toEuclideanLin c))‖ ^ 2 +
        ‖V.toEuclideanLin (dc - ((mclachlanGram V)⁻¹ * (Vᴴ * A * V)).toEuclideanLin c)‖ ^ 2 := by
  set w_star : EuclideanSpace ℂ κ := ((mclachlanGram V)⁻¹ * (Vᴴ * A * V)).toEuclideanLin c
  have hVw : V.toEuclideanLin w_star =
      (mclachlanRangeProj V).toEuclideanLin (A.toEuclideanLin (V.toEuclideanLin c)) := by
    simp only [w_star, mclachlanRangeProj_def, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      Matrix.mul_assoc]
  have hdecomp : V.toEuclideanLin dc - A.toEuclideanLin (V.toEuclideanLin c) =
      V.toEuclideanLin (dc - w_star) -
        (mclachlanComplProj V).toEuclideanLin (A.toEuclideanLin (V.toEuclideanLin c)) := by
    rw [map_sub, hVw, mclachlanComplProj_def, map_sub, toLpLin_one, LinearMap.sub_apply,
      LinearMap.id_apply]; abel
  have horth : ⟪V.toEuclideanLin (dc - w_star),
      -((mclachlanComplProj V).toEuclideanLin (A.toEuclideanLin (V.toEuclideanLin c)))⟫_ℂ = 0 := by
    rw [inner_neg_right, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← toLpLin_mul_same, conjTranspose_mul_mclachlanComplProj hV,
      map_zero, LinearMap.zero_apply, inner_zero_right, neg_zero]
  rw [galerkinLinearResidual_def, hdecomp, sub_eq_add_neg]; simp only [sq]
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_neg, add_comm]

/-- **Optimality condition for the general linear Galerkin residual**: for a full-column-rank
frame `V`, `dc` minimizes `galerkinLinearResidual V A · c` if and only if
`S_V dc = (Vᴴ * A * V) c`. -/
theorem galerkinLinearResidual_min_iff {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec)
    (A : Matrix ι ι ℂ) (dc c : EuclideanSpace ℂ κ) :
    (∀ w : EuclideanSpace ℂ κ,
        galerkinLinearResidual V A dc c ≤ galerkinLinearResidual V A w c) ↔
      (mclachlanGram V).toEuclideanLin dc = (Vᴴ * A * V).toEuclideanLin c := by
  set w_star : EuclideanSpace ℂ κ := ((mclachlanGram V)⁻¹ * (Vᴴ * A * V)).toEuclideanLin c
  have hinj : Function.Injective V.toEuclideanLin := (injective_toEuclideanLin_iff_mulVec V).mpr hV
  have hS : IsUnit (mclachlanGram V) := isUnit_mclachlanGram hV
  have heq_wstar : dc = w_star ↔
      (mclachlanGram V).toEuclideanLin dc = (Vᴴ * A * V).toEuclideanLin c := by
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro rfl
      simp only [w_star, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS), Matrix.one_mul]
    · simpa only [w_star, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← Matrix.mul_assoc,
        nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS), Matrix.one_mul, toLpLin_one,
        LinearMap.id_apply] using congrArg (mclachlanGram V)⁻¹.toEuclideanLin h
  rw [← heq_wstar]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := hmin w_star
    rw [galerkinLinearResidual_eq_add hV A dc c,
      galerkinLinearResidual_eq_add hV A w_star c] at hle
    simp only [w_star, sub_self, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hle
    have hnorm0 : ‖V.toEuclideanLin (dc - w_star)‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    exact sub_eq_zero.mp (hinj (by rw [norm_eq_zero.mp hnorm0, map_zero]))
  · rintro rfl w
    rw [galerkinLinearResidual_eq_add hV A w_star c, galerkinLinearResidual_eq_add hV A w c]
    simp only [w_star, sub_self, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    linarith [sq_nonneg ‖V.toEuclideanLin
      (w - ((mclachlanGram V)⁻¹ * (Vᴴ * A * V)).toEuclideanLin c)‖]

/-- The McLachlan velocity residual `mclachlanResidual V H` equals the general linear Galerkin
velocity residual `galerkinLinearResidual V ((-Complex.I) • H)`. -/
theorem mclachlanResidual_eq_galerkinLinearResidual (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (dc c : EuclideanSpace ℂ κ) :
    mclachlanResidual V H dc c = galerkinLinearResidual V ((-Complex.I) • H) dc c := by
  rw [mclachlanResidual_def, galerkinLinearResidual_def, map_smul, LinearMap.smul_apply, neg_smul,
    sub_neg_eq_add]

/-- **Exact Pythagorean splitting of the McLachlan residual**: for a full-column-rank frame `V`,
`mclachlanResidual V H dc c` equals the squared projection defect `‖Q_V H V c‖ ^ 2` plus
`‖V (dc - (-i) G_{V, H} c)‖ ^ 2`. -/
theorem mclachlanResidual_eq_add {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec)
    (H : Matrix ι ι ℂ) (dc c : EuclideanSpace ℂ κ) :
    mclachlanResidual V H dc c =
      ‖(mclachlanComplProj V).toEuclideanLin (H.toEuclideanLin (V.toEuclideanLin c))‖ ^ 2 +
        ‖V.toEuclideanLin (dc - (-Complex.I) • (mclachlanGenerator V H).toEuclideanLin c)‖ ^ 2 := by
  rw [mclachlanResidual_eq_galerkinLinearResidual, galerkinLinearResidual_eq_add hV]
  congr 1
  · simp only [map_smul, LinearMap.smul_apply, norm_smul, norm_neg, Complex.norm_I, one_mul]
  · congr 2
    simp only [mclachlanGenerator_def, mclachlanProjOp_def, Matrix.mul_smul, Matrix.smul_mul,
      map_smul, LinearMap.smul_apply]

/-- Minimum value of the McLachlan residual at the optimal reduced velocity `-i G_{V, H} c`. -/
theorem mclachlanResidual_optimal_eq_sq_defect {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) (H : Matrix ι ι ℂ) (c : EuclideanSpace ℂ κ) :
    mclachlanResidual V H ((-Complex.I) • (mclachlanGenerator V H).toEuclideanLin c) c =
      ‖(mclachlanComplProj V).toEuclideanLin (H.toEuclideanLin (V.toEuclideanLin c))‖ ^ 2 := by
  rw [mclachlanResidual_eq_add hV]; simp

/-- **McLachlan Variational Principle and Four-Way Galerkin Equivalence**: for a full-column-rank
frame `V`, the following four conditions on `(dc, c)` are equivalent:
1. `dc` globally minimizes `mclachlanResidual V H · c`;
2. the projected pencil equation `i S_V dc = H_V c` holds;
3. the projected state equation `i V dc = P_V H V c` holds;
4. the Galerkin orthogonality condition `Vᴴ (V dc + i H V c) = 0` holds. -/
theorem mclachlan_variational_tfae {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec)
    (H : Matrix ι ι ℂ) (dc c : EuclideanSpace ℂ κ) :
    List.TFAE
      [∀ w : EuclideanSpace ℂ κ, mclachlanResidual V H dc c ≤ mclachlanResidual V H w c,
       Complex.I • (mclachlanGram V).toEuclideanLin dc = (mclachlanProjOp V H).toEuclideanLin c,
       Complex.I • V.toEuclideanLin dc =
         (mclachlanRangeProj V).toEuclideanLin (H.toEuclideanLin (V.toEuclideanLin c)),
       Vᴴ.toEuclideanLin
         (V.toEuclideanLin dc + Complex.I • H.toEuclideanLin (V.toEuclideanLin c)) = 0] := by
  have hS : IsUnit (mclachlanGram V) := isUnit_mclachlanGram hV
  tfae_have 1 ↔ 2 := by
    simp_rw [mclachlanResidual_eq_galerkinLinearResidual]
    rw [galerkinLinearResidual_min_iff hV]
    simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, LinearMap.smul_apply,
      ← mclachlanProjOp_def]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    · rw [← h, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  tfae_have 2 → 3 := fun h ↦ by
    simpa only [map_smul, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS), Matrix.mul_one, mclachlanProjOp_def,
      mclachlanRangeProj_def] using congrArg (V * (mclachlanGram V)⁻¹).toEuclideanLin h
  tfae_have 3 → 2 := fun h ↦ by
    have hmul : Vᴴ * (mclachlanRangeProj V * (H * V)) = mclachlanProjOp V H := by
      rw [← Matrix.mul_assoc, conjTranspose_mul_mclachlanRangeProj hV, mclachlanProjOp_def,
        Matrix.mul_assoc]
    simpa only [map_smul, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← mclachlanGram_def,
      hmul] using congrArg Vᴴ.toEuclideanLin h
  tfae_have 2 ↔ 4 := by
    have h4 : Vᴴ.toEuclideanLin
        (V.toEuclideanLin dc + Complex.I • H.toEuclideanLin (V.toEuclideanLin c)) =
        (mclachlanGram V).toEuclideanLin dc +
          Complex.I • (mclachlanProjOp V H).toEuclideanLin c := by
      rw [map_add, map_smul, ← LinearMap.comp_apply, ← toLpLin_mul_same, ← mclachlanGram_def,
        ← LinearMap.comp_apply, ← toLpLin_mul_same, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        ← mclachlanProjOp_def]
    rw [h4]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]
    · have h1 := congrArg (Complex.I • ·) h
      simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero] at h1
      exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h1)
  tfae_finish

/-- Direct equivalence between McLachlan residual minimization and the projected pencil equation. -/
theorem mclachlanResidual_min_iff {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec)
    (H : Matrix ι ι ℂ) (dc c : EuclideanSpace ℂ κ) :
    (∀ w : EuclideanSpace ℂ κ, mclachlanResidual V H dc c ≤ mclachlanResidual V H w c) ↔
      Complex.I • (mclachlanGram V).toEuclideanLin dc = (mclachlanProjOp V H).toEuclideanLin c :=
  (mclachlan_variational_tfae hV H dc c).out 1 2

/-- Direct equivalence between the projected pencil equation and Galerkin orthogonality. -/
theorem mclachlan_pencil_eq_iff_galerkin_orthogonality {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) (H : Matrix ι ι ℂ) (dc c : EuclideanSpace ℂ κ) :
    Complex.I • (mclachlanGram V).toEuclideanLin dc = (mclachlanProjOp V H).toEuclideanLin c ↔
      Vᴴ.toEuclideanLin
        (V.toEuclideanLin dc + Complex.I • H.toEuclideanLin (V.toEuclideanLin c)) = 0 :=
  (mclachlan_variational_tfae hV H dc c).out 2 4

/-- Direct equivalence between the projected pencil equation and the projected state equation. -/
theorem mclachlan_pencil_eq_iff_projected_state_eq {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) (H : Matrix ι ι ℂ) (dc c : EuclideanSpace ℂ κ) :
    Complex.I • (mclachlanGram V).toEuclideanLin dc = (mclachlanProjOp V H).toEuclideanLin c ↔
      Complex.I • V.toEuclideanLin dc =
        (mclachlanRangeProj V).toEuclideanLin (H.toEuclideanLin (V.toEuclideanLin c)) :=
  (mclachlan_variational_tfae hV H dc c).out 2 3

/-- **Existence and uniqueness of the McLachlan velocity minimizer**: for a full-column-rank frame
`V`, `(-i) • G_{V, H} c` is the unique global minimizer of `mclachlanResidual V H · c`. -/
theorem existsUnique_mclachlanResidual_minimizer {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) (H : Matrix ι ι ℂ) (c : EuclideanSpace ℂ κ) :
    ∃! dc : EuclideanSpace ℂ κ,
      ∀ w : EuclideanSpace ℂ κ, mclachlanResidual V H dc c ≤ mclachlanResidual V H w c := by
  refine ⟨(-Complex.I) • (mclachlanGenerator V H).toEuclideanLin c, ?_, ?_⟩
  · change ∀ w : EuclideanSpace ℂ κ,
      mclachlanResidual V H ((-Complex.I) • (mclachlanGenerator V H).toEuclideanLin c) c ≤
        mclachlanResidual V H w c
    rw [mclachlanResidual_min_iff hV, ← eq_neg_I_smul_mclachlanGenerator_iff hV]
  · intro dc hdc
    change ∀ w : EuclideanSpace ℂ κ, mclachlanResidual V H dc c ≤ mclachlanResidual V H w c at hdc
    rwa [mclachlanResidual_min_iff hV, ← eq_neg_I_smul_mclachlanGenerator_iff hV] at hdc

end Variational

/-! ### Gram-Norm Conservation, Propagator Flows, and ODE Uniqueness -/

section ConservationCoeff

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Quadratic identity `⟪c, S_V c⟫ = ‖V c‖ ^ 2` relating the Gram inner product on reduced
coordinates to the ambient Euclidean norm of `V c`. -/
theorem inner_mclachlanGram_eq_norm_sq (V : Matrix ι κ ℂ) (c : EuclideanSpace ℂ κ) :
    ⟪c, (mclachlanGram V).toEuclideanLin c⟫_ℂ = ((‖V.toEuclideanLin c‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [mclachlanGram_def, toLpLin_mul_same, LinearMap.comp_apply,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  push_cast; rfl

/-- **Instantaneous Gram-form conservation**: for any frame `V` (even rank-deficient) and Hermitian
`H`, if `c` has derivative `dc` at `t` satisfying `i S_V dc = H_V c(t)`, then
`s ↦ ⟪c s, S_V (c s)⟫` has zero derivative at `t`. -/
theorem hasDerivAt_inner_mclachlanGram_eq_zero (V : Matrix ι κ ℂ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {c : ℝ → EuclideanSpace ℂ κ} {dc : EuclideanSpace ℂ κ} {t : ℝ}
    (hc : HasDerivAt c dc t)
    (heq : Complex.I • (mclachlanGram V).toEuclideanLin dc =
      (mclachlanProjOp V H).toEuclideanLin (c t)) :
    HasDerivAt (fun s ↦ ⟪c s, (mclachlanGram V).toEuclideanLin (c s)⟫_ℂ) 0 t := by
  have hSdc : (mclachlanGram V).toEuclideanLin dc =
      (-Complex.I) • (mclachlanProjOp V H).toEuclideanLin (c t) := by
    rw [← heq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  let Sclm : EuclideanSpace ℂ κ →L[ℝ] EuclideanSpace ℂ κ :=
    (toEuclideanCLM (n := κ) (𝕜 := ℂ) (mclachlanGram V)).restrictScalars ℝ
  have hSc : HasDerivAt (fun s ↦ (mclachlanGram V).toEuclideanLin (c s))
      ((mclachlanGram V).toEuclideanLin dc) t :=
    (Sclm.hasFDerivAt.comp_hasDerivAt t hc).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [Sclm])
  have hderiv := hc.inner ℂ hSc
  have hsymmS : ⟪dc, (mclachlanGram V).toEuclideanLin (c t)⟫_ℂ =
      ⟪(mclachlanGram V).toEuclideanLin dc, c t⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      (isHermitian_mclachlanGram V).eq]
  have hsymmH : ⟪(mclachlanProjOp V H).toEuclideanLin (c t), c t⟫_ℂ =
      ⟪c t, (mclachlanProjOp V H).toEuclideanLin (c t)⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      (isHermitian_mclachlanProjOp V hH).eq]
  have hzero : ⟪c t, (mclachlanGram V).toEuclideanLin dc⟫_ℂ +
      ⟪dc, (mclachlanGram V).toEuclideanLin (c t)⟫_ℂ = 0 := by
    rw [hsymmS, hSdc, inner_smul_right, inner_smul_left, map_neg, Complex.conj_I,
      neg_neg, hsymmH]; ring
  rwa [hzero] at hderiv

/-- **Instantaneous projected-norm conservation**: under the hypotheses of
`hasDerivAt_inner_mclachlanGram_eq_zero`, `s ↦ ‖V (c s)‖ ^ 2` has zero derivative at `t`. -/
theorem hasDerivAt_norm_sq_projected_eq_zero (V : Matrix ι κ ℂ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {c : ℝ → EuclideanSpace ℂ κ} {dc : EuclideanSpace ℂ κ} {t : ℝ}
    (hc : HasDerivAt c dc t)
    (heq : Complex.I • (mclachlanGram V).toEuclideanLin dc =
      (mclachlanProjOp V H).toEuclideanLin (c t)) :
    HasDerivAt (fun s ↦ ‖V.toEuclideanLin (c s)‖ ^ 2) 0 t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_inner_mclachlanGram_eq_zero V hH hc heq)
  simp only [map_zero] at hre
  refine hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [inner_mclachlanGram_eq_norm_sq, Complex.ofReal_re]

/-- **Global Gram-form conservation**: if `c` solves `i S_V c'(s) = H_V c(s)` everywhere on `ℝ`
for Hermitian `H`, then `⟪c t, S_V (c t)⟫ = ⟪c 0, S_V (c 0)⟫` for all `t : ℝ`. -/
theorem inner_mclachlanGram_conserved (V : Matrix ι κ ℂ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {c : ℝ → EuclideanSpace ℂ κ}
    (hc : ∀ s : ℝ, ∃ dc : EuclideanSpace ℂ κ, HasDerivAt c dc s ∧
      Complex.I • (mclachlanGram V).toEuclideanLin dc =
        (mclachlanProjOp V H).toEuclideanLin (c s))
    (t : ℝ) :
    ⟪c t, (mclachlanGram V).toEuclideanLin (c t)⟫_ℂ =
      ⟪c 0, (mclachlanGram V).toEuclideanLin (c 0)⟫_ℂ := by
  have hd (s : ℝ) : HasDerivAt (fun r ↦ ⟪c r, (mclachlanGram V).toEuclideanLin (c r)⟫_ℂ) 0 s := by
    obtain ⟨dc, hdc, heq⟩ := hc s
    exact hasDerivAt_inner_mclachlanGram_eq_zero V hH hdc heq
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- **Global projected-norm conservation**: if `c` solves `i S_V c'(s) = H_V c(s)` everywhere on `ℝ`
for Hermitian `H`, then `‖V (c t)‖ = ‖V (c 0)‖` for all `t : ℝ`. -/
theorem norm_projected_conserved (V : Matrix ι κ ℂ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) {c : ℝ → EuclideanSpace ℂ κ}
    (hc : ∀ s : ℝ, ∃ dc : EuclideanSpace ℂ κ, HasDerivAt c dc s ∧
      Complex.I • (mclachlanGram V).toEuclideanLin dc =
        (mclachlanProjOp V H).toEuclideanLin (c s))
    (t : ℝ) :
    ‖V.toEuclideanLin (c t)‖ = ‖V.toEuclideanLin (c 0)‖ := by
  have h := inner_mclachlanGram_conserved V hH hc t
  rw [inner_mclachlanGram_eq_norm_sq, inner_mclachlanGram_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)

/-- Matrix-to-real-CLM algebra map `M ↦ (toEuclideanCLM M).restrictScalars ℝ` as a continuous
`ℝ`-linear map. -/
private noncomputable def toRealEuclideanCLM (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →L[ℝ] (EuclideanSpace ℂ n →L[ℝ] EuclideanSpace ℂ n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (toEuclideanCLM (n := n) (𝕜 := ℂ) M).restrictScalars ℝ
      map_add' := fun M N ↦ by ext x; simp
      map_smul' := fun r M ↦ by
        ext1 x
        simp only [ContinuousLinearMap.coe_restrictScalars', RingHom.id_apply,
          FunLike.coe_smul, Pi.smul_apply, toEuclideanCLM_apply]
        exact DFunLike.congr_fun (map_smul (toEuclideanLin.restrictScalars ℝ) r M) x }

private lemma toRealEuclideanCLM_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    toRealEuclideanCLM n M x = M.toEuclideanLin x := by simp [toRealEuclideanCLM]

/-- Derivative of `s ↦ NormedSpace.exp ((α * s) • M)` with respect to `s : ℝ`. -/
private lemma hasDerivAt_exp_mul_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℂ) (M : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((α * (s : ℂ)) • M))
      (α • (M * NormedSpace.exp ((α * (t : ℂ)) • M))) t := by
  let g : ℝ →L[ℝ] ℂ := α • Complex.ofRealCLM
  have hg : HasDerivAt g α t := by simpa [g] using (g.hasFDerivAt (x := t)).hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) α t :=
    hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [g])
  exact (hasDerivAt_exp_smul_const' M (α * (t : ℂ))).scomp t hlin

/-- Continuity of `s ↦ NormedSpace.exp ((α * s) • M)` for `s : ℝ`. -/
private lemma continuous_exp_mul_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℂ) (M : Matrix n n ℂ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp ((α * (s : ℂ)) • M)) :=
  Differentiable.continuous fun s ↦ (hasDerivAt_exp_mul_ofReal α M s).differentiableAt

/-- General derivative of a matrix-exponential flow `t ↦ (exp ((α * t) • M)).toEuclideanLin v`. -/
private lemma hasDerivAt_exp_mul_ofReal_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℂ) (M : Matrix n n ℂ) (v : EuclideanSpace ℂ n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((α * (s : ℂ)) • M)).toEuclideanLin v)
      (α • M.toEuclideanLin ((NormedSpace.exp ((α * (t : ℂ)) • M)).toEuclideanLin v)) t := by
  have hclm := (toRealEuclideanCLM n).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_mul_ofReal α M t)
  have happ := hclm.clm_apply (hasDerivAt_const t v)
  have htarget_eq :
      toRealEuclideanCLM n (α • (M * NormedSpace.exp ((α * (t : ℂ)) • M))) v +
        (toRealEuclideanCLM n ∘ fun s : ℝ ↦ NormedSpace.exp ((α * (s : ℂ)) • M)) t 0 =
      α • M.toEuclideanLin ((NormedSpace.exp ((α * (t : ℂ)) • M)).toEuclideanLin v) := by
    simp [toRealEuclideanCLM_apply, ← LinearMap.comp_apply, ← toLpLin_mul_same]
  rw [htarget_eq] at happ
  exact happ.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [toRealEuclideanCLM_apply])

/-- Global uniqueness for linear autonomous ODEs `u'(s) = α • M u(s)` on `EuclideanSpace ℂ n`. -/
private lemma eq_exp_toEuclideanLin_of_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℂ) (M : Matrix n n ℂ) {u : ℝ → EuclideanSpace ℂ n}
    (hu : ∀ s : ℝ, HasDerivAt u (α • M.toEuclideanLin (u s)) s) (t : ℝ) :
    u t = (NormedSpace.exp ((α * (t : ℂ)) • M)).toEuclideanLin (u 0) := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  set g : ℝ → EuclideanSpace ℂ n :=
    fun s ↦ (NormedSpace.exp (((-α) * (s : ℂ)) • M)).toEuclideanLin (u s) with hg_def
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have hclm := (toRealEuclideanCLM n).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_mul_ofReal (-α) M s)
    have hprod := hclm.clm_apply (hu s)
    have hcomm : M * NormedSpace.exp (((-α) * (s : ℂ)) • M) =
        NormedSpace.exp (((-α) * (s : ℂ)) • M) * M :=
      ((Commute.refl M).smul_right ((-α) * (s : ℂ))).exp_right
    have htarget_eq :
        toRealEuclideanCLM n ((-α) • (M * NormedSpace.exp (((-α) * (s : ℂ)) • M))) (u s) +
          (toRealEuclideanCLM n ∘ fun r : ℝ ↦ NormedSpace.exp (((-α) * (r : ℂ)) • M)) s
            (α • M.toEuclideanLin (u s)) = 0 := by
      dsimp only [Function.comp_apply]
      rw [toRealEuclideanCLM_apply, toRealEuclideanCLM_apply, hcomm]
      simp [← LinearMap.comp_apply, ← toLpLin_mul_same]
    rw [htarget_eq] at hprod
    exact hprod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by simp [g, toRealEuclideanCLM_apply])
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv)
    t 0
  simp only [hg_def, Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero,
    toLpLin_one, LinearMap.id_apply] at hconst
  have hexp_cancel : NormedSpace.exp ((α * (t : ℂ)) • M) *
      NormedSpace.exp (((-α) * (t : ℂ)) • M) = 1 := by
    have hneg : ((-α) * (t : ℂ)) • M = -((α * (t : ℂ)) • M) := by rw [neg_mul, neg_smul]
    rw [hneg, exp_mul_exp_neg]
  simpa only [← LinearMap.comp_apply, ← toLpLin_mul_same, hexp_cancel, toLpLin_one,
    LinearMap.id_apply] using congrArg (NormedSpace.exp ((α * (t : ℂ)) • M)).toEuclideanLin hconst

/-- Time derivative of `mclachlanCoeffFlow V H c₀`:
`d/dt (mclachlanCoeffFlow V H c₀ t) = (-i) • G_{V, H} (mclachlanCoeffFlow V H c₀ t)`. -/
theorem hasDerivAt_mclachlanCoeffFlow (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (c₀ : EuclideanSpace ℂ κ) (t : ℝ) :
    HasDerivAt (mclachlanCoeffFlow V H c₀)
      ((-Complex.I) • (mclachlanGenerator V H).toEuclideanLin (mclachlanCoeffFlow V H c₀ t)) t :=
  hasDerivAt_exp_mul_ofReal_toEuclideanLin (-Complex.I) (mclachlanGenerator V H) c₀ t

/-- If `V` has full column rank, `mclachlanCoeffFlow V H c₀` satisfies the projected pencil ODE
`i S_V c'(t) = H_V c(t)` for every `t : ℝ`. -/
theorem mclachlanCoeffFlow_pencil_ode {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec)
    (H : Matrix ι ι ℂ) (c₀ : EuclideanSpace ℂ κ) (t : ℝ) :
    Complex.I • (mclachlanGram V).toEuclideanLin
        ((-Complex.I) • (mclachlanGenerator V H).toEuclideanLin (mclachlanCoeffFlow V H c₀ t)) =
      (mclachlanProjOp V H).toEuclideanLin (mclachlanCoeffFlow V H c₀ t) :=
  (eq_neg_I_smul_mclachlanGenerator_iff hV H _ _).mp rfl

/-- **Global uniqueness of the reduced coefficient ODE**: for a full-column-rank frame `V`, any
differentiable trajectory `c : ℝ → EuclideanSpace ℂ κ` solving `i S_V c'(s) = H_V c(s)` with
`c 0 = c₀` equals `mclachlanCoeffFlow V H c₀`. -/
theorem eq_mclachlanCoeffFlow_of_ode {V : Matrix ι κ ℂ} (hV : Function.Injective V.mulVec)
    (H : Matrix ι ι ℂ) {c : ℝ → EuclideanSpace ℂ κ} {c₀ : EuclideanSpace ℂ κ}
    (hc0 : c 0 = c₀)
    (hc : ∀ s : ℝ, ∃ dc : EuclideanSpace ℂ κ, HasDerivAt c dc s ∧
      Complex.I • (mclachlanGram V).toEuclideanLin dc =
        (mclachlanProjOp V H).toEuclideanLin (c s))
    (t : ℝ) :
    c t = mclachlanCoeffFlow V H c₀ t := by
  have hderiv (s : ℝ) :
      HasDerivAt c ((-Complex.I) • (mclachlanGenerator V H).toEuclideanLin (c s)) s := by
    obtain ⟨dc, hdc, heq⟩ := hc s
    rwa [← (eq_neg_I_smul_mclachlanGenerator_iff hV H dc (c s)).mpr heq]
  rw [mclachlanCoeffFlow_def, ← hc0]
  exact eq_exp_toEuclideanLin_of_hasDerivAt (-Complex.I) (mclachlanGenerator V H) hderiv t

/-- If `K` is a Hermitian matrix, then `NormedSpace.exp ((-i * t) • K)` is unitary for all
real `t`. -/
theorem exp_neg_I_mul_ofReal_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • K) ∈ unitaryGroup n ℂ := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hstar : (NormedSpace.exp ((-Complex.I * (t : ℂ)) • K))ᴴ =
      NormedSpace.exp (-((-Complex.I * (t : ℂ)) • K)) := by
    rw [← exp_conjTranspose, conjTranspose_smul, hK.eq, ← neg_smul]; congr 2; simp [Complex.conj_I]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hstar, exp_mul_exp_neg]

/-- For a Hermitian matrix `K`, the Euclidean propagator `(exp ((-i * t) • K)).toEuclideanLin`
preserves Euclidean vector norms for every `t : ℝ`. -/
theorem norm_exp_neg_I_mul_ofReal_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K.IsHermitian) (t : ℝ) (v : EuclideanSpace ℂ n) :
    ‖(NormedSpace.exp ((-Complex.I * (t : ℂ)) • K)).toEuclideanLin v‖ = ‖v‖ := by
  let U : unitaryGroup n ℂ := ⟨NormedSpace.exp ((-Complex.I * (t : ℂ)) • K),
    exp_neg_I_mul_ofReal_mem_unitaryGroup hK t⟩
  have hact : (NormedSpace.exp ((-Complex.I * (t : ℂ)) • K)).toEuclideanLin v =
      UnitaryGroup.toLinearIsometryEquiv U v := by
    rw [UnitaryGroup.toLinearIsometryEquiv_apply, toLpLin_apply]
  rw [hact, LinearIsometryEquiv.norm_map]

/-- **Orthonormal norm conservation**: when `Vᴴ * V = 1` and `H` is Hermitian, the reduced
coefficient flow `mclachlanCoeffFlow V H c₀` is unitary and preserves `‖c₀‖` for all `t : ℝ`. -/
theorem norm_mclachlanCoeffFlow_of_orthonormal {V : Matrix ι κ ℂ} (hV : Vᴴ * V = 1)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c₀ : EuclideanSpace ℂ κ) (t : ℝ) :
    ‖mclachlanCoeffFlow V H c₀ t‖ = ‖c₀‖ := by
  rw [mclachlanCoeffFlow_def, mclachlanGenerator_of_conjTranspose_mul_self_eq_one hV]
  exact norm_exp_neg_I_mul_ofReal_toEuclideanLin (isHermitian_mclachlanProjOp V hH) t c₀

end ConservationCoeff

section ConservationState

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Time derivative of `mclachlanStateFlow V H Ψ₀`:
`d/dt Ψ_m(t) = (-i) • P_V H Ψ_m(t)`. -/
theorem hasDerivAt_mclachlanStateFlow (V : Matrix ι κ ℂ)
    (H : Matrix ι ι ℂ) (Ψ₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    HasDerivAt (mclachlanStateFlow V H Ψ₀)
      ((-Complex.I) • (mclachlanRangeProj V).toEuclideanLin
        (H.toEuclideanLin (mclachlanStateFlow V H Ψ₀ t))) t := by
  set c₀ := ((mclachlanGram V)⁻¹ * Vᴴ).toEuclideanLin Ψ₀
  let Vclm : EuclideanSpace ℂ κ →L[ℝ] EuclideanSpace ℂ ι :=
    (V.toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ
  have hVderiv := Vclm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mclachlanCoeffFlow V H c₀ t)
  have hrew : Vclm ((-Complex.I) • (mclachlanGenerator V H).toEuclideanLin
      (mclachlanCoeffFlow V H c₀ t)) =
      (-Complex.I) • (mclachlanRangeProj V).toEuclideanLin
        (H.toEuclideanLin (mclachlanStateFlow V H Ψ₀ t)) := by
    change V.toEuclideanLin ((-Complex.I) • (mclachlanGenerator V H).toEuclideanLin
      (mclachlanCoeffFlow V H c₀ t)) = _
    rw [map_smul, ← LinearMap.comp_apply, ← toLpLin_mul_same, mul_mclachlanGenerator,
      toLpLin_mul_same, toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
      mclachlanStateFlow_def]
  rwa [hrew] at hVderiv

/-- `mclachlanStateFlow V H Ψ₀` satisfies the projected state ODE `i Ψ_m'(t) = P_V H Ψ_m(t)`
everywhere. -/
theorem mclachlanStateFlow_ode (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (Ψ₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    ∃ dΨ : EuclideanSpace ℂ ι,
      HasDerivAt (mclachlanStateFlow V H Ψ₀) dΨ t ∧
        Complex.I • dΨ = (mclachlanRangeProj V).toEuclideanLin
          (H.toEuclideanLin (mclachlanStateFlow V H Ψ₀ t)) :=
  ⟨(-Complex.I) • (mclachlanRangeProj V).toEuclideanLin
      (H.toEuclideanLin (mclachlanStateFlow V H Ψ₀ t)),
    hasDerivAt_mclachlanStateFlow V H Ψ₀ t,
    by rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]⟩

/-- **Global uniqueness of the projected state ODE**: any trajectory `Ψ_m : ℝ → EuclideanSpace ℂ ι`
solving `i Ψ_m'(s) = P_V H Ψ_m(s)` with `Ψ_m 0 = P_V Ψ₀` equals `mclachlanStateFlow V H Ψ₀`. -/
theorem eq_mclachlanStateFlow_of_ode (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    {Ψ_m : ℝ → EuclideanSpace ℂ ι} {Ψ₀ : EuclideanSpace ℂ ι}
    (hΨ0 : Ψ_m 0 = (mclachlanRangeProj V).toEuclideanLin Ψ₀)
    (hΨ : ∀ s : ℝ, ∃ dΨ : EuclideanSpace ℂ ι, HasDerivAt Ψ_m dΨ s ∧
      Complex.I • dΨ = (mclachlanRangeProj V).toEuclideanLin (H.toEuclideanLin (Ψ_m s)))
    (t : ℝ) :
    Ψ_m t = mclachlanStateFlow V H Ψ₀ t := by
  have hd1 (s : ℝ) : HasDerivAt Ψ_m
      ((-Complex.I) • (mclachlanRangeProj V * H).toEuclideanLin (Ψ_m s)) s := by
    obtain ⟨dΨ, hd, heq⟩ := hΨ s
    have hdΨ : dΨ = (-Complex.I) • (mclachlanRangeProj V * H).toEuclideanLin (Ψ_m s) := by
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same] at heq
      rw [← heq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rwa [hdΨ] at hd
  have hd2 (s : ℝ) : HasDerivAt (mclachlanStateFlow V H Ψ₀)
      ((-Complex.I) • (mclachlanRangeProj V * H).toEuclideanLin
        (mclachlanStateFlow V H Ψ₀ s)) s := by
    simpa only [toLpLin_mul_same, LinearMap.comp_apply] using
      hasDerivAt_mclachlanStateFlow V H Ψ₀ s
  rw [eq_exp_toEuclideanLin_of_hasDerivAt (-Complex.I) (mclachlanRangeProj V * H) hd1 t,
    eq_exp_toEuclideanLin_of_hasDerivAt (-Complex.I) (mclachlanRangeProj V * H) hd2 t,
    hΨ0, mclachlanStateFlow_zero]

end ConservationState

/-! ### Projection Defect, Arnoldi Identity, and Variation-of-Constants Error Bound -/

section DefectAndErrorBound

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- If `Ψ_m : ℝ → EuclideanSpace ℂ ι` is continuous, then `t ↦ mclachlanDefect V H Ψ_m t` is
continuous on `ℝ`. -/
theorem continuous_mclachlanDefect (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    {Ψ_m : ℝ → EuclideanSpace ℂ ι} (hΨ : Continuous Ψ_m) :
    Continuous (mclachlanDefect V H Ψ_m) :=
  ((toEuclideanCLM (n := ι) (𝕜 := ℂ) (mclachlanComplProj V * H)).continuous.comp hΨ).norm.congr
    fun s ↦ by simp [mclachlanDefect_def]

/-- If `Ψ_m` is continuous, the projection defect `mclachlanDefect V H Ψ_m` is interval-integrable
on `[a, b]` for all `a, b : ℝ`. -/
theorem intervalIntegrable_mclachlanDefect (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    {Ψ_m : ℝ → EuclideanSpace ℂ ι} (hΨ : Continuous Ψ_m) (a b : ℝ) :
    IntervalIntegrable (mclachlanDefect V H Ψ_m) MeasureTheory.volume a b :=
  (continuous_mclachlanDefect V H hΨ).intervalIntegrable a b

/-- For `0 ≤ t`, the cumulative projection error bound `mclachlanCumulError V H Ψ₀ Ψ_m t` is
nonnegative. -/
theorem mclachlanCumulError_nonneg (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (Ψ₀ : EuclideanSpace ℂ ι) (Ψ_m : ℝ → EuclideanSpace ℂ ι) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ mclachlanCumulError V H Ψ₀ Ψ_m t := by
  rw [mclachlanCumulError_def]
  exact add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg ht fun s _ ↦ by rw [mclachlanDefect_def]; exact norm_nonneg _)

/-- **Orthonormal Arnoldi Krylov defect identity**: if `V` has orthonormal columns (`Vᴴ * V = 1`),
`v_next` is a unit vector orthogonal to `Ran(V)` (`Vᴴ v_next = 0`, `‖v_next‖ = 1`), and `H`
satisfies the Arnoldi relation `H V c = V H_V c + (β * ⟪b, c⟫) • v_next`, then
`‖Q_V H (V c)‖ = ‖β‖ * ‖⟪b, c⟫‖` for every `c`. -/
theorem norm_mclachlanComplProj_arnoldi {V : Matrix ι κ ℂ} (hV : Vᴴ * V = 1)
    (H : Matrix ι ι ℂ) {v_next : EuclideanSpace ℂ ι} (horth : Vᴴ.toEuclideanLin v_next = 0)
    (hunit : ‖v_next‖ = 1) (β : ℂ) (b : EuclideanSpace ℂ κ)
    (harnoldi : ∀ c : EuclideanSpace ℂ κ,
      H.toEuclideanLin (V.toEuclideanLin c) =
        V.toEuclideanLin ((mclachlanProjOp V H).toEuclideanLin c) + (β * ⟪b, c⟫_ℂ) • v_next)
    (c : EuclideanSpace ℂ κ) :
    ‖(mclachlanComplProj V).toEuclideanLin (H.toEuclideanLin (V.toEuclideanLin c))‖ =
      ‖β‖ * ‖⟪b, c⟫_ℂ‖ := by
  have hinj : Function.Injective V.mulVec := mulVec_injective_of_conjTranspose_mul_self_eq_one hV
  have hQV : (mclachlanComplProj V).toEuclideanLin
      (V.toEuclideanLin ((mclachlanProjOp V H).toEuclideanLin c)) = 0 := by
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mclachlanComplProj_mul_frame hinj,
      map_zero, LinearMap.zero_apply]
  have hQv : (mclachlanComplProj V).toEuclideanLin v_next = v_next := by
    rw [mclachlanComplProj_def, mclachlanRangeProj_of_conjTranspose_mul_self_eq_one hV,
      map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, toLpLin_mul_same,
      LinearMap.comp_apply, horth, map_zero, sub_zero]
  rw [harnoldi c, map_add, hQV, zero_add, map_smul, hQv, norm_smul, hunit, mul_one, norm_mul]

/-- **Exact Duhamel variation-of-constants error representation**: for any trajectory `Ψ_m`
solving `i Ψ_m'(s) = P_V H Ψ_m(s)` with `Ψ_m 0 = P_V Ψ₀`, the error against the exact flow
`exp(-i t H) Ψ₀` satisfies
`exp(-i t H) Ψ₀ - Ψ_m(t) = exp(-i t H) Q_V Ψ₀ - i ∫ s in 0..t, exp(-i(t - s)H) Q_V H Ψ_m(s)`. -/
theorem schrodingerFlow_sub_eq_duhamel (V : Matrix ι κ ℂ) (H : Matrix ι ι ℂ)
    (Ψ₀ : EuclideanSpace ℂ ι) {Ψ_m : ℝ → EuclideanSpace ℂ ι}
    (hΨ0 : Ψ_m 0 = (mclachlanRangeProj V).toEuclideanLin Ψ₀)
    (hΨ : ∀ s : ℝ, ∃ dΨ : EuclideanSpace ℂ ι, HasDerivAt Ψ_m dΨ s ∧
      Complex.I • dΨ = (mclachlanRangeProj V).toEuclideanLin (H.toEuclideanLin (Ψ_m s)))
    (t : ℝ) :
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)).toEuclideanLin Ψ₀ - Ψ_m t =
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)).toEuclideanLin
        ((mclachlanComplProj V).toEuclideanLin Ψ₀) -
      Complex.I • ∫ s in (0 : ℝ)..t,
        (NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H)).toEuclideanLin
          ((mclachlanComplProj V).toEuclideanLin (H.toEuclideanLin (Ψ_m s))) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ (Matrix ι ι ℂ)
  have hΨ_deriv (s : ℝ) : HasDerivAt Ψ_m
      ((-Complex.I) • (mclachlanRangeProj V).toEuclideanLin (H.toEuclideanLin (Ψ_m s))) s := by
    obtain ⟨dΨ, hd, heq⟩ := hΨ s
    have hdΨ : dΨ =
        (-Complex.I) • (mclachlanRangeProj V).toEuclideanLin (H.toEuclideanLin (Ψ_m s)) := by
      rw [← heq, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rwa [hdΨ] at hd
  have hΨ_cont : Continuous Ψ_m :=
    Differentiable.continuous fun s ↦ (hΨ_deriv s).differentiableAt
  set w : ℝ → EuclideanSpace ℂ ι :=
    fun s ↦ Ψ₀ - (NormedSpace.exp ((Complex.I * (s : ℂ)) • H)).toEuclideanLin (Ψ_m s) with hw_def
  set f : ℝ → EuclideanSpace ℂ ι := fun s ↦
    (-Complex.I) • (NormedSpace.exp ((Complex.I * (s : ℂ)) • H)).toEuclideanLin
      ((mclachlanComplProj V).toEuclideanLin (H.toEuclideanLin (Ψ_m s))) with hf_def
  have hw_deriv (s : ℝ) : HasDerivAt w (f s) s := by
    have hclm := (toRealEuclideanCLM ι).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_mul_ofReal Complex.I H s)
    have hneg := (hasDerivAt_const s Ψ₀).sub (hclm.clm_apply (hΨ_deriv s))
    have hcomm : H * NormedSpace.exp ((Complex.I * (s : ℂ)) • H) =
        NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * H :=
      ((Commute.refl H).smul_right (Complex.I * (s : ℂ))).exp_right
    have htarget_eq :
        0 - (toRealEuclideanCLM ι (Complex.I • (H * NormedSpace.exp ((Complex.I * (s : ℂ)) • H)))
            (Ψ_m s) +
          (toRealEuclideanCLM ι ∘ fun r : ℝ ↦ NormedSpace.exp ((Complex.I * (r : ℂ)) • H)) s
            ((-Complex.I) • (mclachlanRangeProj V).toEuclideanLin
              (H.toEuclideanLin (Ψ_m s)))) = f s := by
      dsimp only [Function.comp_apply]
      rw [zero_sub, toRealEuclideanCLM_apply, toRealEuclideanCLM_apply, hcomm, hf_def,
        mclachlanComplProj_def]
      simp only [map_smul, LinearMap.smul_apply, toLpLin_mul_same, LinearMap.comp_apply,
        map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, smul_sub, neg_smul,
        map_neg, neg_add_rev, neg_neg]; abel
    rw [htarget_eq] at hneg
    exact hneg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by simp [w, toRealEuclideanCLM_apply])
  have hf_cont : Continuous f := by
    have h1 := (toRealEuclideanCLM ι).continuous.comp (continuous_exp_mul_ofReal Complex.I H)
    have h2 := (toRealEuclideanCLM ι (mclachlanComplProj V * H)).continuous.comp hΨ_cont
    refine ((continuous_const (y := (-Complex.I : ℂ))).smul (h1.clm_apply h2)).congr fun s ↦ ?_
    simp [hf_def, toRealEuclideanCLM_apply]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s _ ↦ hw_deriv s) (hf_cont.intervalIntegrable 0 t)
  have hw0 : w 0 = (mclachlanComplProj V).toEuclideanLin Ψ₀ := by
    simp [hw_def, hΨ0, mclachlanComplProj_def]
  let LR : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
    toRealEuclideanCLM ι (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))
  have happ := congrArg LR hftc
  rw [← LR.intervalIntegral_comp_comm (hf_cont.intervalIntegrable 0 t), map_sub, hw0] at happ
  have hLw : LR (w t) =
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)).toEuclideanLin Ψ₀ - Ψ_m t := by
    have hexp_cancel : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • H) = 1 := by
      have hneg : (-Complex.I * (t : ℂ)) • H = -((Complex.I * (t : ℂ)) • H) := by
        rw [neg_mul, neg_smul]
      rw [hneg, exp_neg_mul_exp]
    simp only [LR, hw_def, map_sub, toRealEuclideanCLM_apply, ← LinearMap.comp_apply,
      ← toLpLin_mul_same, hexp_cancel, toLpLin_one, LinearMap.id_apply]
  have hLf (s : ℝ) : LR (f s) =
      (-Complex.I) • (NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H)).toEuclideanLin
        ((mclachlanComplProj V).toEuclideanLin (H.toEuclideanLin (Ψ_m s))) := by
    have hexp_add : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) *
        NormedSpace.exp ((Complex.I * (s : ℂ)) • H) =
        NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H) := by
      rw [← NormedSpace.exp_add_smul, Complex.ofReal_sub]; congr 2; ring
    dsimp only [LR, hf_def]
    rw [toRealEuclideanCLM_apply, map_smul, ← LinearMap.comp_apply, ← toLpLin_mul_same, hexp_add]
  simp_rw [hLf, neg_smul] at happ
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul, hLw] at happ
  calc
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)).toEuclideanLin Ψ₀ - Ψ_m t
        = LR ((mclachlanComplProj V).toEuclideanLin Ψ₀) +
            -(Complex.I • ∫ s in (0 : ℝ)..t,
              (NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H)).toEuclideanLin
                ((mclachlanComplProj V).toEuclideanLin (H.toEuclideanLin (Ψ_m s)))) :=
          (eq_add_of_sub_eq happ.symm).trans (add_comm _ _)
    _ = _ := by simp [LR, toRealEuclideanCLM_apply, sub_eq_add_neg]

/-- **A posteriori variation-of-constants trajectory error bound**: for a Hermitian Hamiltonian `H`
and any trajectory `Ψ_m` solving `i Ψ_m'(s) = P_V H Ψ_m(s)` with `Ψ_m 0 = P_V Ψ₀`, for all
`0 ≤ t`, `‖exp(-i t H) Ψ₀ - Ψ_m(t)‖ ≤ mclachlanCumulError V H Ψ₀ Ψ_m t`. -/
theorem norm_schrodingerFlow_sub_le_mclachlanCumulError (V : Matrix ι κ ℂ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (Ψ₀ : EuclideanSpace ℂ ι) {Ψ_m : ℝ → EuclideanSpace ℂ ι}
    (hΨ0 : Ψ_m 0 = (mclachlanRangeProj V).toEuclideanLin Ψ₀)
    (hΨ : ∀ s : ℝ, ∃ dΨ : EuclideanSpace ℂ ι, HasDerivAt Ψ_m dΨ s ∧
      Complex.I • dΨ = (mclachlanRangeProj V).toEuclideanLin (H.toEuclideanLin (Ψ_m s)))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖(NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)).toEuclideanLin Ψ₀ - Ψ_m t‖ ≤
      mclachlanCumulError V H Ψ₀ Ψ_m t := by
  rw [schrodingerFlow_sub_eq_duhamel V H Ψ₀ hΨ0 hΨ t, mclachlanCumulError_def]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp_neg_I_mul_ofReal_toEuclideanLin hH, norm_smul, Complex.norm_I, one_mul]
  gcongr
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans_eq ?_
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [norm_exp_neg_I_mul_ofReal_toEuclideanLin hH, mclachlanDefect_def]

/-- **A posteriori trajectory error bound specialized to `mclachlanStateFlow`**: for Hermitian `H`
and `0 ≤ t`, `‖exp(-i t H) Ψ₀ - mclachlanStateFlow V H Ψ₀ t‖ ≤`
`mclachlanCumulError V H Ψ₀ (mclachlanStateFlow V H Ψ₀) t`. -/
theorem norm_schrodingerFlow_sub_mclachlanStateFlow_le (V : Matrix ι κ ℂ) {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (Ψ₀ : EuclideanSpace ℂ ι) {t : ℝ} (ht : 0 ≤ t) :
    ‖(NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)).toEuclideanLin Ψ₀ -
        mclachlanStateFlow V H Ψ₀ t‖ ≤
      mclachlanCumulError V H Ψ₀ (mclachlanStateFlow V H Ψ₀) t :=
  norm_schrodingerFlow_sub_le_mclachlanCumulError V hH Ψ₀
    (mclachlanStateFlow_zero V H Ψ₀) (mclachlanStateFlow_ode V H Ψ₀) ht

/-- **Exactness on `H`-invariant subspaces**: if `V` has full column rank, `Ψ₀ ∈ Ran(V)`, and
`Q_V * H * V = 0` (meaning `H(Ran(V)) ⊆ Ran(V)`), then the cumulative projection error of any
trajectory `Ψ_m` solving `i Ψ_m'(s) = P_V H Ψ_m(s)` with `Ψ_m 0 = P_V Ψ₀` vanishes for all `t`. -/
theorem mclachlanCumulError_eq_zero_of_invariant {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) (H : Matrix ι ι ℂ)
    {Ψ₀ : EuclideanSpace ℂ ι} (hΨ₀ : Ψ₀ ∈ LinearMap.range V.toEuclideanLin)
    (hinv : mclachlanComplProj V * H * V = 0)
    {Ψ_m : ℝ → EuclideanSpace ℂ ι}
    (hΨ0 : Ψ_m 0 = (mclachlanRangeProj V).toEuclideanLin Ψ₀)
    (hΨ : ∀ s : ℝ, ∃ dΨ : EuclideanSpace ℂ ι, HasDerivAt Ψ_m dΨ s ∧
      Complex.I • dΨ = (mclachlanRangeProj V).toEuclideanLin (H.toEuclideanLin (Ψ_m s)))
    (t : ℝ) :
    mclachlanCumulError V H Ψ₀ Ψ_m t = 0 := by
  have hQ0 : (mclachlanComplProj V).toEuclideanLin Ψ₀ = 0 :=
    (mem_range_toEuclideanLin_iff_mclachlanComplProj_eq_zero hV Ψ₀).mp hΨ₀
  have hdefect (s : ℝ) : mclachlanDefect V H Ψ_m s = 0 := by
    rw [mclachlanDefect_def, eq_mclachlanStateFlow_of_ode V H hΨ0 hΨ s, mclachlanStateFlow_def,
      ← LinearMap.comp_apply, ← toLpLin_mul_same, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      hinv, map_zero, LinearMap.zero_apply, norm_zero]
  simp [mclachlanCumulError_def, hQ0, hdefect]

/-- **Exactness of `mclachlanStateFlow` on `H`-invariant subspaces**: if `V` has full column rank,
`H` is Hermitian, `Ψ₀ ∈ Ran(V)`, and `Q_V * H * V = 0`, then `mclachlanStateFlow V H Ψ₀ t` agrees
identically with the exact Schrödinger trajectory `exp(-i t H) Ψ₀` for all `0 ≤ t`. -/
theorem mclachlanStateFlow_eq_schrodingerFlow_of_invariant {V : Matrix ι κ ℂ}
    (hV : Function.Injective V.mulVec) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {Ψ₀ : EuclideanSpace ℂ ι} (hΨ₀ : Ψ₀ ∈ LinearMap.range V.toEuclideanLin)
    (hinv : mclachlanComplProj V * H * V = 0) {t : ℝ} (ht : 0 ≤ t) :
    mclachlanStateFlow V H Ψ₀ t =
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)).toEuclideanLin Ψ₀ := by
  have hbound := norm_schrodingerFlow_sub_mclachlanStateFlow_le V hH Ψ₀ ht
  rw [mclachlanCumulError_eq_zero_of_invariant hV H hΨ₀ hinv
    (mclachlanStateFlow_zero V H Ψ₀) (mclachlanStateFlow_ode V H Ψ₀) t] at hbound
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hbound)).symm

end DefectAndErrorBound

/-! ### Non-Degenerate Concrete Benchmarks (`Fin 3` / `Fin 2`) -/

section ConcreteBenchmarks

/-- Canonical `3 × 2` orthonormal coordinate-embedding frame spanning the first two coordinates
of `ℂ³`. -/
def mclachlanBenchmarkFrame : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Definitional expansion of `PaperLib.Matrix.mclachlanBenchmarkFrame`. -/
theorem mclachlanBenchmarkFrame_def :
    mclachlanBenchmarkFrame = Matrix.of fun i j ↦ if i.val = j.val then (1 : ℂ) else 0 := by rfl

@[simp, grind =]
theorem mclachlanBenchmarkFrame_apply (i : Fin 3) (j : Fin 2) :
    mclachlanBenchmarkFrame i j = if i.val = j.val then 1 else 0 := by rfl

/-- The `3 × 2` benchmark frame `mclachlanBenchmarkFrame` has orthonormal columns (`Vᴴ * V = 1`). -/
theorem conjTranspose_mul_self_mclachlanBenchmarkFrame :
    mclachlanBenchmarkFrameᴴ * mclachlanBenchmarkFrame = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Full column rank of `mclachlanBenchmarkFrame`. -/
theorem mulVec_injective_mclachlanBenchmarkFrame :
    Function.Injective mclachlanBenchmarkFrame.mulVec :=
  mulVec_injective_of_conjTranspose_mul_self_eq_one conjTranspose_mul_self_mclachlanBenchmarkFrame

/-- Concrete `3 × 3` Hermitian Hamiltonian coupling coordinates `1` and `2` out of `Ran(V)`. -/
def mclachlanCoupledHamiltonian : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

/-- Definitional expansion of `PaperLib.Matrix.mclachlanCoupledHamiltonian`. -/
theorem mclachlanCoupledHamiltonian_def :
    mclachlanCoupledHamiltonian =
      Matrix.of fun i j ↦ if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 : ℂ) else 0 := by rfl

@[simp, grind =]
theorem mclachlanCoupledHamiltonian_apply (i j : Fin 3) :
    mclachlanCoupledHamiltonian i j =
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by rfl

/-- The coupled benchmark Hamiltonian `mclachlanCoupledHamiltonian` is Hermitian. -/
theorem isHermitian_mclachlanCoupledHamiltonian :
    mclachlanCoupledHamiltonian.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Positive-defect benchmark on `ℂ³` / `ℂ²`: at initial state `(0, 1, 0) ∈ Ran(V)`, the
instantaneous projection defect of `mclachlanCoupledHamiltonian` equals `1 > 0`. -/
theorem mclachlanDefect_coupled_benchmark_pos :
    mclachlanDefect mclachlanBenchmarkFrame mclachlanCoupledHamiltonian
        (mclachlanStateFlow mclachlanBenchmarkFrame mclachlanCoupledHamiltonian
          (WithLp.toLp 2 ![0, 1, 0])) 0 = 1 := by
  have horth := conjTranspose_mul_self_mclachlanBenchmarkFrame
  have hv_in : (WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℂ)) =
      mclachlanBenchmarkFrame.toEuclideanLin (WithLp.toLp 2 (![0, 1] : Fin 2 → ℂ)) := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hP0 : (mclachlanRangeProj mclachlanBenchmarkFrame).toEuclideanLin
      (WithLp.toLp 2 ![0, 1, 0]) = WithLp.toLp 2 ![0, 1, 0] := by
    rw [hv_in, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mclachlanRangeProj_mul_frame mulVec_injective_mclachlanBenchmarkFrame]
  have hvec : (mclachlanComplProj mclachlanBenchmarkFrame).toEuclideanLin
      (mclachlanCoupledHamiltonian.toEuclideanLin (WithLp.toLp 2 ![0, 1, 0])) =
      EuclideanSpace.single (2 : Fin 3) (1 : ℂ) := by
    rw [mclachlanComplProj_def, mclachlanRangeProj_of_conjTranspose_mul_self_eq_one horth]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.mul_apply, EuclideanSpace.single]
  rw [mclachlanDefect_def, mclachlanStateFlow_zero, hP0, hvec]
  simp [EuclideanSpace.single, PiLp.norm_single]

/-- Concrete `3 × 3` block-diagonal Hermitian Hamiltonian leaving `Ran(mclachlanBenchmarkFrame)`
invariant. -/
def mclachlanInvariantHamiltonian : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal ![1, 2, 3]

/-- Definitional expansion of `PaperLib.Matrix.mclachlanInvariantHamiltonian`. -/
theorem mclachlanInvariantHamiltonian_def :
    mclachlanInvariantHamiltonian = diagonal ![1, 2, 3] := by rfl

@[simp, grind =]
theorem mclachlanInvariantHamiltonian_apply_diag (i : Fin 3) :
    mclachlanInvariantHamiltonian i i = (![1, 2, 3] : Fin 3 → ℂ) i := by
  simp [mclachlanInvariantHamiltonian_def]

/-- The block-diagonal benchmark Hamiltonian `mclachlanInvariantHamiltonian` is Hermitian. -/
theorem isHermitian_mclachlanInvariantHamiltonian :
    mclachlanInvariantHamiltonian.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mclachlanInvariantHamiltonian_def]

/-- Invariant-subspace exactness benchmark on `ℂ³` / `ℂ²`: `mclachlanInvariantHamiltonian` maps
`Ran(mclachlanBenchmarkFrame)` into itself, so for `Ψ₀ = V (1, 1) ∈ Ran(V)` the lifted McLachlan
flow agrees identically with the exact 3-state Schrödinger evolution for all `t ≥ 0`. -/
theorem mclachlanStateFlow_eq_schrodingerFlow_invariant_benchmark {t : ℝ} (ht : 0 ≤ t) :
    let Ψ₀ : EuclideanSpace ℂ (Fin 3) :=
      mclachlanBenchmarkFrame.toEuclideanLin (WithLp.toLp 2 ![1, 1])
    mclachlanStateFlow mclachlanBenchmarkFrame mclachlanInvariantHamiltonian Ψ₀ t =
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • mclachlanInvariantHamiltonian)).toEuclideanLin
        Ψ₀ := by
  intro Ψ₀
  have hinv : mclachlanComplProj mclachlanBenchmarkFrame *
      mclachlanInvariantHamiltonian * mclachlanBenchmarkFrame = 0 := by
    rw [mclachlanComplProj_def,
      mclachlanRangeProj_of_conjTranspose_mul_self_eq_one
        conjTranspose_mul_self_mclachlanBenchmarkFrame]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mclachlanInvariantHamiltonian_def, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two]
  exact mclachlanStateFlow_eq_schrodingerFlow_of_invariant
    mulVec_injective_mclachlanBenchmarkFrame isHermitian_mclachlanInvariantHamiltonian
    ⟨WithLp.toLp 2 ![1, 1], rfl⟩ hinv ht

end ConcreteBenchmarks

end PaperLib.Matrix
