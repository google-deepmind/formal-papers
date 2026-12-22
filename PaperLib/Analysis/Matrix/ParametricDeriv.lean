/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Parametric Matrix Derivative Calculus and Exponential Laplace Identities

Block-concatenated parametric derivatives of `A : (ι → ℝ) → Matrix m n 𝕂` over `[RCLike 𝕂]`
(`ℝ` or `ℂ`), Kronecker product/inverse/resolvent/power calculus rules, block concatenation with
the canonical column-block shuffle, Duhamel's exponential derivative formula, entrywise
exponential growth bounds, improper Laplace transforms of matrix exponentials, and the
Laplace--derivative identity relating `∫ x in Ioi 0, e^{-v x} ∂_θ exp (x • A θ)` to
`(A θ - v • 1)⁻¹ * (∂_θ A θ) * (1 ⊗ₖ (A θ - v • 1)⁻¹)`.

## Main declarations

* `Matrix.coordMatrixDeriv`, `Matrix.paramDeriv`, `Matrix.HasParamDerivAt`,
  `Matrix.IsParamDiffAt`: coordinate-slice and block-concatenated parametric derivatives, Fréchet
  bridges (`HasFDerivAt.hasParamDerivAt`, `DifferentiableAt.isParamDiffAt`), `[Unique ι]` bridges,
  and `ℝ → ℂ` cast compatibility (`Matrix.paramDeriv_map_ofReal`).
* `Matrix.mul_one_kronecker_right_apply`, `Matrix.mul_one_kronecker_assoc_right`: Kronecker helpers.
* `Matrix.HasParamDerivAt.mul`, `Matrix.HasParamDerivAt.inv`, `Matrix.HasParamDerivAt.inv_one_sub`,
  `Matrix.HasParamDerivAt.inv_sub_smul_one`, `Matrix.HasParamDerivAt.inv_smul_one_sub`,
  `Matrix.HasParamDerivAt.pow_succ`, `Matrix.HasParamDerivAt.pow`: block calculus rules.
* `Matrix.hcat`, `Matrix.vcat`, `Matrix.colBlockShuffle`, `Matrix.HasParamDerivAt.hcat`,
  `Matrix.HasParamDerivAt.vcat`, `Matrix.HasParamDerivAt.fromBlocks`: block concatenation (bridged
  to `Matrix.fromCols` and `Matrix.fromRows`), column-block shuffle, and block derivative rules.
* `Matrix.HasParamDerivAt.exp_smul`, `Matrix.coordMatrixDeriv_exp_eq_fromBlocks`: Duhamel
  formula for parametric matrix exponentials and Van Loan block exponential representation.
* `Matrix.HasExpGrowthBound`, `Matrix.exists_hasExpGrowthBound`,
  `Matrix.HasExpGrowthBound.laplace_exp_smul_eq`,
  `Matrix.HasParamDerivAt.laplace_paramDeriv_exp_smul_eq`: growth bounds and Laplace identities.
* `Matrix.paramDeriv_mul_kronecker_sharpness_witness`, `Matrix.paramDeriv_inv_fin_two_witness`,
  `Matrix.colBlockShuffle_sharpness_witness`, `Matrix.laplace_paramDeriv_exp_fin_two_witness`:
  concrete `Fin 2` witnesses and sharpness separations.

## References

* Anna Aksamit, Małgorzata M. O'Reilly, Zbigniew Palmowski, *Sensitivity analysis of Stochastic
  Fluid Models: Stationary and transient quantities with applications*, arXiv:2605.21209 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped Kronecker Matrix Topology

namespace Matrix

/-! ### 1. Block-Concatenated Parametric Matrix Derivatives -/
section Defs

variable {ι m n 𝕂 : Type*} [RCLike 𝕂]

/-- The `k`-th coordinate matrix derivative `∂_{θ_k} A(θ)` obtained by differentiating each
entry `(i, j)` along the `k`-th coordinate line `t ↦ A (Function.update θ k t) i j`. -/
def coordMatrixDeriv [DecidableEq ι] (A : (ι → ℝ) → Matrix m n 𝕂) (θ : ι → ℝ) (k : ι) :
    Matrix m n 𝕂 :=
  fun i j ↦ deriv (fun t : ℝ ↦ A (Function.update θ k t) i j) (θ k)

/-- The block-concatenated parametric matrix derivative `∂_θ A(θ) : Matrix m (ι × n) 𝕂`
stacking the coordinate slices `∂_{θ_k} A(θ)` horizontally across `k : ι`. -/
def paramDeriv [DecidableEq ι] (A : (ι → ℝ) → Matrix m n 𝕂) (θ : ι → ℝ) : Matrix m (ι × n) 𝕂 :=
  fun i kj ↦ deriv (fun t : ℝ ↦ A (Function.update θ kj.1 t) i kj.2) (θ kj.1)

/-- Predicate asserting that `DA : Matrix m (ι × n) 𝕂` is the parametric derivative of `A` at
`θ` along every coordinate line and matrix entry. -/
def HasParamDerivAt [DecidableEq ι] (A : (ι → ℝ) → Matrix m n 𝕂) (DA : Matrix m (ι × n) 𝕂)
    (θ : ι → ℝ) : Prop :=
  ∀ (k : ι) (i : m) (j : n),
    HasDerivAt (fun t : ℝ ↦ A (Function.update θ k t) i j) (DA i (k, j)) (θ k)

/-- Predicate asserting that `A` is differentiable along every coordinate line and matrix entry
at `θ`. -/
def IsParamDiffAt [DecidableEq ι] (A : (ι → ℝ) → Matrix m n 𝕂) (θ : ι → ℝ) : Prop :=
  ∀ (k : ι) (i : m) (j : n),
    DifferentiableAt ℝ (fun t : ℝ ↦ A (Function.update θ k t) i j) (θ k)
section CoordAPI

variable [DecidableEq ι]

/-- Definitional expansion of `Matrix.coordMatrixDeriv`. -/
theorem coordMatrixDeriv_def (A : (ι → ℝ) → Matrix m n 𝕂) (θ : ι → ℝ) (k : ι) :
    coordMatrixDeriv A θ k = fun i j ↦ deriv (fun t : ℝ ↦ A (Function.update θ k t) i j) (θ k) :=
  rfl
@[simp, grind =] theorem coordMatrixDeriv_apply (A : (ι → ℝ) → Matrix m n 𝕂)
    (θ : ι → ℝ) (k : ι) (i : m) (j : n) :
    coordMatrixDeriv A θ k i j = deriv (fun t : ℝ ↦ A (Function.update θ k t) i j) (θ k) := rfl
@[simp] theorem coordMatrixDeriv_const (C : Matrix m n 𝕂) (θ : ι → ℝ) (k : ι) :
    coordMatrixDeriv (fun _ ↦ C) θ k = 0 := by ext i j; simp
/-- Definitional expansion of `Matrix.paramDeriv`. -/
theorem paramDeriv_def (A : (ι → ℝ) → Matrix m n 𝕂) (θ : ι → ℝ) :
    paramDeriv A θ =
      fun i kj ↦ deriv (fun t : ℝ ↦ A (Function.update θ kj.1 t) i kj.2) (θ kj.1) := rfl
@[simp, grind =] theorem paramDeriv_apply (A : (ι → ℝ) → Matrix m n 𝕂) (θ : ι → ℝ)
    (i : m) (kj : ι × n) :
    paramDeriv A θ i kj = deriv (fun t : ℝ ↦ A (Function.update θ kj.1 t) i kj.2) (θ kj.1) := rfl
theorem paramDeriv_apply_eq_coordMatrixDeriv (A : (ι → ℝ) → Matrix m n 𝕂) (θ : ι → ℝ)
    (i : m) (k : ι) (j : n) : paramDeriv A θ i (k, j) = coordMatrixDeriv A θ k i j := rfl
@[simp] theorem paramDeriv_const (C : Matrix m n 𝕂) (θ : ι → ℝ) :
    paramDeriv (fun _ ↦ C) θ = 0 := by ext i kj; simp
/-- Definitional characterization of `Matrix.HasParamDerivAt`. -/
theorem hasParamDerivAt_def (A : (ι → ℝ) → Matrix m n 𝕂) (DA : Matrix m (ι × n) 𝕂) (θ : ι → ℝ) :
    HasParamDerivAt A DA θ = ∀ (k : ι) (i : m) (j : n),
      HasDerivAt (fun t : ℝ ↦ A (Function.update θ k t) i j) (DA i (k, j)) (θ k) := rfl
theorem hasParamDerivAt_iff (A : (ι → ℝ) → Matrix m n 𝕂) (DA : Matrix m (ι × n) 𝕂) (θ : ι → ℝ) :
    HasParamDerivAt A DA θ ↔ ∀ (k : ι) (i : m) (j : n),
      HasDerivAt (fun t : ℝ ↦ A (Function.update θ k t) i j) (DA i (k, j)) (θ k) := Iff.rfl
/-- Definitional characterization of `Matrix.IsParamDiffAt`. -/
theorem isParamDiffAt_def (A : (ι → ℝ) → Matrix m n 𝕂) (θ : ι → ℝ) :
    IsParamDiffAt A θ = ∀ (k : ι) (i : m) (j : n),
      DifferentiableAt ℝ (fun t : ℝ ↦ A (Function.update θ k t) i j) (θ k) := rfl
theorem isParamDiffAt_iff (A : (ι → ℝ) → Matrix m n 𝕂) (θ : ι → ℝ) :
    IsParamDiffAt A θ ↔ ∀ (k : ι) (i : m) (j : n),
      DifferentiableAt ℝ (fun t : ℝ ↦ A (Function.update θ k t) i j) (θ k) := Iff.rfl
section
variable {A B : (ι → ℝ) → Matrix m n 𝕂} {DA DB : Matrix m (ι × n) 𝕂} {θ : ι → ℝ}
theorem HasParamDerivAt.isParamDiffAt (h : HasParamDerivAt A DA θ) : IsParamDiffAt A θ :=
  fun k i j ↦ (h k i j).differentiableAt
theorem HasParamDerivAt.paramDeriv_eq (h : HasParamDerivAt A DA θ) : paramDeriv A θ = DA := by
  ext i ⟨k, j⟩; exact (h k i j).deriv
theorem HasParamDerivAt.coordMatrixDeriv_eq (h : HasParamDerivAt A DA θ) (k : ι) :
    coordMatrixDeriv A θ k = fun i j ↦ DA i (k, j) := by ext i j; exact (h k i j).deriv
theorem IsParamDiffAt.hasParamDerivAt (h : IsParamDiffAt A θ) :
    HasParamDerivAt A (paramDeriv A θ) θ := fun k i j ↦ (h k i j).hasDerivAt
theorem hasParamDerivAt_paramDeriv_iff :
    HasParamDerivAt A (paramDeriv A θ) θ ↔ IsParamDiffAt A θ :=
  ⟨HasParamDerivAt.isParamDiffAt, IsParamDiffAt.hasParamDerivAt⟩
theorem HasParamDerivAt.coord_hasDerivAt (h : HasParamDerivAt A DA θ) (k : ι) (i : m) (j : n) :
    HasDerivAt (fun t : ℝ ↦ A (Function.update θ k t) i j) (DA i (k, j)) (θ k) := h k i j
theorem HasParamDerivAt.unique (h₁ : HasParamDerivAt A DA θ) (h₂ : HasParamDerivAt A DB θ) :
    DA = DB := h₁.paramDeriv_eq.symm.trans h₂.paramDeriv_eq
theorem HasParamDerivAt.congr_deriv (h : HasParamDerivAt A DA θ) (heq : DA = DB) :
    HasParamDerivAt A DB θ := heq ▸ h
@[simp] theorem hasParamDerivAt_const (C : Matrix m n 𝕂) (θ : ι → ℝ) :
    HasParamDerivAt (fun _ ↦ C) 0 θ := fun _ _ _ ↦ hasDerivAt_const _ _
@[simp] theorem isParamDiffAt_const (C : Matrix m n 𝕂) (θ : ι → ℝ) :
    IsParamDiffAt (fun _ ↦ C) θ := (hasParamDerivAt_const C θ).isParamDiffAt

/-- Each coordinate-line entry map is continuous at `θ k` when `A` is parametrically
differentiable at `θ`. -/
theorem IsParamDiffAt.continuousAt_update (h : IsParamDiffAt A θ) (k : ι) (i : m) (j : n) :
    ContinuousAt (fun t : ℝ ↦ A (Function.update θ k t) i j) (θ k) := (h k i j).continuousAt
theorem HasParamDerivAt.continuousAt_update (h : HasParamDerivAt A DA θ) (k : ι) (i : m) (j : n) :
    ContinuousAt (fun t : ℝ ↦ A (Function.update θ k t) i j) (θ k) :=
  h.isParamDiffAt.continuousAt_update k i j
private lemma continuousAt_update (θ : ι → ℝ) (k : ι) :
    ContinuousAt (Function.update θ k) (θ k) := continuousAt_pi.mpr fun a ↦ by
  by_cases ha : a = k
  · subst ha
    have hfun : (fun t : ℝ ↦ Function.update θ a t a) = id := by ext t; simp
    rw [hfun]; exact continuousAt_id
  · simpa only [Function.update_of_ne ha] using continuousAt_const

omit [RCLike 𝕂] in
private lemma update_eventuallyEq_entry (hAB : A =ᶠ[𝓝 θ] B) (k : ι) (i : m) (j : n) :
    (fun t : ℝ ↦ A (Function.update θ k t) i j) =ᶠ[𝓝 (θ k)]
      fun t : ℝ ↦ B (Function.update θ k t) i j := by
  have hcont : Tendsto (Function.update θ k) (𝓝 (θ k)) (𝓝 θ) := by
    simpa only [Function.update_eq_self] using (continuousAt_update θ k).tendsto
  exact (hcont.eventually hAB).mono fun t ht ↦ congrArg (fun M : Matrix m n 𝕂 ↦ M i j) ht

/-- Local agreement in a neighborhood of `θ` preserves `HasParamDerivAt`. -/
theorem HasParamDerivAt.congr_of_eventuallyEq (hB : HasParamDerivAt B DA θ) (hAB : A =ᶠ[𝓝 θ] B) :
    HasParamDerivAt A DA θ :=
  fun k i j ↦ (hB k i j).congr_of_eventuallyEq (update_eventuallyEq_entry hAB k i j)
theorem isParamDiffAt_congr_of_eventuallyEq (hAB : A =ᶠ[𝓝 θ] B) :
    IsParamDiffAt A θ ↔ IsParamDiffAt B θ :=
  ⟨fun h ↦ (h.hasParamDerivAt.congr_of_eventuallyEq hAB.symm).isParamDiffAt,
   fun h ↦ (h.hasParamDerivAt.congr_of_eventuallyEq hAB).isParamDiffAt⟩
theorem paramDeriv_congr_of_eventuallyEq (hAB : A =ᶠ[𝓝 θ] B) : paramDeriv A θ = paramDeriv B θ := by
  ext i ⟨k, j⟩; exact (update_eventuallyEq_entry hAB k i j).deriv_eq
end
end CoordAPI
end Defs

/-! #### Fréchet Derivative Bridges, Single-Parameter Specialization, and `ℝ → ℂ` Casts -/
section FrechetBridge

/-- A jointly Fréchet differentiable matrix-valued map at `θ` has parametric derivative given
by evaluating the Fréchet differential on standard basis vectors `Pi.single k 1`. -/
theorem _root_.HasFDerivAt.hasParamDerivAt {ι m n 𝕂 : Type*} [DecidableEq ι] [RCLike 𝕂]
    {A : (ι → ℝ) → Matrix m n 𝕂} {L : (ι → ℝ) →L[ℝ] Matrix m n 𝕂} {θ : ι → ℝ}
    (hA : HasFDerivAt A L θ) :
    HasParamDerivAt A (Matrix.of fun i kj ↦ L (Pi.single kj.1 (1 : ℝ)) i kj.2) θ := by
  intro k i j
  let pi_i : Matrix m n 𝕂 →L[ℝ] (n → 𝕂) :=
    ContinuousLinearMap.proj (R := ℝ) (ι := m) (φ := fun _ ↦ n → 𝕂) i
  let pi_j : (n → 𝕂) →L[ℝ] 𝕂 :=
    ContinuousLinearMap.proj (R := ℝ) (ι := n) (φ := fun _ ↦ 𝕂) j
  let Lij : (ι → ℝ) →L[ℝ] 𝕂 := pi_j.comp (pi_i.comp L)
  have hij : HasFDerivAt (fun θ' ↦ A θ' i j) Lij θ := by
    refine hasFDerivAt_iff_isLittleOTVS.mpr ?_
    refine ((pi_j.comp pi_i).isBigOTVS_comp.trans_isLittleOTVS
      hA.isLittleOTVS).congr_left fun θ' ↦ ?_
    simp only [Function.comp_apply, ContinuousLinearMap.coe_comp, map_sub, Lij]
    rfl
  let φ : ℝ →L[ℝ] (ι → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single k (1 : ℝ))
  have hupd (t : ℝ) : Function.update θ k t - θ = φ (t - θ k) := by
    ext a; by_cases ha : a = k <;> simp [φ, ha]
  have htend : Tendsto (Function.update θ k) (𝓝 (θ k)) (𝓝 θ) := by
    simpa only [Function.update_eq_self] using (continuousAt_update θ k).tendsto
  have ho : (fun t : ℝ ↦ A (Function.update θ k t) i j - A θ i j -
      (t - θ k) • L (Pi.single k (1 : ℝ)) i j) =o[𝓝 (θ k)] (fun t ↦ t - θ k) := by
    refine Asymptotics.isLittleOTVS_iff_isLittleO.mp <|
      ((hij.isLittleOTVS.comp_tendsto htend).trans_isBigOTVS
        ((φ.isBigOTVS_comp (f := fun t ↦ t - θ k)).congr_left
          fun t ↦ (hupd t).symm)).congr_left fun t ↦ ?_
    simp only [Function.comp_def, hupd t, φ, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, map_smul, Lij, ContinuousLinearMap.coe_comp]
    rfl
  exact hasDerivAt_iff_isLittleO.mpr
    (by simpa only [Function.update_eq_self, Matrix.of_apply] using ho)

/-- Joint Fréchet differentiability at `θ` implies parametric differentiability. -/
theorem _root_.DifferentiableAt.isParamDiffAt {ι m n 𝕂 : Type*} [DecidableEq ι] [RCLike 𝕂]
    {A : (ι → ℝ) → Matrix m n 𝕂} {θ : ι → ℝ} (hA : DifferentiableAt ℝ A θ) :
    IsParamDiffAt A θ := hA.hasFDerivAt.hasParamDerivAt.isParamDiffAt
end FrechetBridge
section SingleParam

variable {ι m n 𝕂 : Type*} [RCLike 𝕂]

/-- Single-parameter equivalence: when `ι` is `Unique`, `HasParamDerivAt` reduces to ordinary
one-variable derivatives along `t ↦ A (fun _ ↦ t) i j`. -/
theorem hasParamDerivAt_iff_unique [Unique ι] [DecidableEq ι] (A : (ι → ℝ) → Matrix m n 𝕂)
    (DA : Matrix m (ι × n) 𝕂) (θ : ι → ℝ) :
    HasParamDerivAt A DA θ ↔ ∀ (i : m) (j : n),
      HasDerivAt (fun t : ℝ ↦ A (fun _ ↦ t) i j) (DA i (default, j)) (θ default) := by
  have hupd (k : ι) (t : ℝ) : Function.update θ k t = fun _ ↦ t := by
    ext a; simp [Unique.eq_default a, Unique.eq_default k]
  refine ⟨fun h i j ↦ ?_, fun h k i j ↦ ?_⟩
  · simpa only [hupd default] using h default i j
  · rw [Unique.eq_default k]; simpa only [hupd default] using h i j

/-- Evaluating the single-parameter block derivative at `k = default`. -/
theorem paramDeriv_unique_apply [Unique ι] [DecidableEq ι] (A : (ι → ℝ) → Matrix m n 𝕂)
    (θ : ι → ℝ) (i : m) (k : ι) (j : n) :
    paramDeriv A θ i (k, j) = deriv (fun t : ℝ ↦ A (fun _ ↦ t) i j) (θ default) := by
  obtain rfl : k = default := Unique.eq_default k
  have hupd : (fun t : ℝ ↦ A (Function.update θ default t) i j) =
      fun t : ℝ ↦ A (fun _ ↦ t) i j := by funext t; congr 1; ext a; simp [Unique.eq_default a]
  rw [paramDeriv_apply, hupd]

/-- Specialization of `Matrix.hasParamDerivAt_iff_unique` to `ι = Unit` and scalar `a : ℝ`. -/
theorem hasParamDerivAt_unit_iff (B : ℝ → Matrix m n 𝕂) (DB : Matrix m (Unit × n) 𝕂) (a : ℝ) :
    HasParamDerivAt (fun θ : Unit → ℝ ↦ B (θ ())) DB (fun _ ↦ a) ↔
      ∀ (i : m) (j : n), HasDerivAt (fun t : ℝ ↦ B t i j) (DB i ((), j)) a :=
  hasParamDerivAt_iff_unique (fun θ : Unit → ℝ ↦ B (θ ())) DB (fun _ ↦ a)
theorem paramDeriv_unit_apply (B : ℝ → Matrix m n 𝕂) (a : ℝ) (i : m) (u : Unit) (j : n) :
    paramDeriv (fun θ : Unit → ℝ ↦ B (θ ())) (fun _ ↦ a) i (u, j) =
      deriv (fun t : ℝ ↦ B t i j) a :=
  paramDeriv_unique_apply (fun θ : Unit → ℝ ↦ B (θ ())) (fun _ ↦ a) i u j
end SingleParam
section RealToComplex

variable {ι m n : Type*} [DecidableEq ι]
private lemma deriv_comp_ofReal (f : ℝ → ℝ) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ (f t : ℂ)) t₀ = ((deriv f t₀ : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f t₀
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t₀ hf.hasDerivAt).deriv
  · have hnf : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (f t : ℂ)) t₀ := fun hc ↦ hf <| by
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hc.hasDerivAt).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnf,
      Complex.ofReal_zero]

/-- Unconditional compatibility of `Matrix.coordMatrixDeriv` with `ℝ → ℂ` entrywise casting. -/
theorem coordMatrixDeriv_map_ofReal (A : (ι → ℝ) → Matrix m n ℝ) (θ : ι → ℝ) (k : ι) :
    coordMatrixDeriv (fun θ' ↦ (A θ').map Complex.ofRealHom) θ k =
      (coordMatrixDeriv A θ k).map Complex.ofRealHom := by
  ext i j; simpa only [coordMatrixDeriv_apply, map_apply, Complex.ofRealHom_eq_coe] using
    deriv_comp_ofReal (fun t : ℝ ↦ A (Function.update θ k t) i j) (θ k)

/-- Unconditional compatibility of `Matrix.paramDeriv` with `ℝ → ℂ` entrywise casting. -/
theorem paramDeriv_map_ofReal (A : (ι → ℝ) → Matrix m n ℝ) (θ : ι → ℝ) :
    paramDeriv (fun θ' ↦ (A θ').map Complex.ofRealHom) θ =
      (paramDeriv A θ).map Complex.ofRealHom := by
  ext i ⟨k, j⟩; simpa only [paramDeriv_apply, map_apply, Complex.ofRealHom_eq_coe] using
    deriv_comp_ofReal (fun t : ℝ ↦ A (Function.update θ k t) i j) (θ k)
theorem HasParamDerivAt.map_ofReal {A : (ι → ℝ) → Matrix m n ℝ} {DA : Matrix m (ι × n) ℝ}
    {θ : ι → ℝ} (h : HasParamDerivAt A DA θ) :
    HasParamDerivAt (fun θ' ↦ (A θ').map Complex.ofRealHom) (DA.map Complex.ofRealHom) θ :=
  fun k i j ↦ by
    simpa only [Function.comp_def, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (θ k) (h k i j)
theorem isParamDiffAt_map_ofReal_iff (A : (ι → ℝ) → Matrix m n ℝ) (θ : ι → ℝ) :
    IsParamDiffAt (fun θ' ↦ (A θ').map Complex.ofRealHom) θ ↔ IsParamDiffAt A θ := by
  refine ⟨fun h k i j ↦ ?_, fun h ↦ h.hasParamDerivAt.map_ofReal.isParamDiffAt⟩
  simpa only [Function.comp_def, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.reCLM_apply, Complex.ofReal_re] using
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ k) (h k i j).hasDerivAt).differentiableAt
theorem IsParamDiffAt.map_ofReal {A : (ι → ℝ) → Matrix m n ℝ} {θ : ι → ℝ}
    (h : IsParamDiffAt A θ) : IsParamDiffAt (fun θ' ↦ (A θ').map Complex.ofRealHom) θ :=
  (isParamDiffAt_map_ofReal_iff A θ).mpr h
end RealToComplex

/-! ### 2. Kronecker Right-Multiplication Helpers -/
section Kronecker

variable {R ι m n p q : Type*} [Semiring R]

@[simp] theorem mul_one_kronecker_right_apply [Fintype ι] [DecidableEq ι] [Fintype n]
    (M : Matrix m (ι × n) R) (B : Matrix n p R) (i : m) (k : ι) (l : p) :
    (M * ((1 : Matrix ι ι R) ⊗ₖ B)) i (k, l) = ∑ j : n, M i (k, j) * B j l := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_eq]
  · intro a _ hak; simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hak]
  · simp

/-- Right associativity of multiplying by block-diagonal Kronecker embeddings `1 ⊗ₖ B`. -/
theorem mul_one_kronecker_assoc_right [Fintype ι] [DecidableEq ι] [Fintype n] [Fintype p]
    (M : Matrix m (ι × n) R) (B : Matrix n p R) (C : Matrix p q R) :
    M * ((1 : Matrix ι ι R) ⊗ₖ B) * ((1 : Matrix ι ι R) ⊗ₖ C) =
      M * ((1 : Matrix ι ι R) ⊗ₖ (B * C)) := by
  ext i ⟨k, r⟩; simp only [mul_one_kronecker_right_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
end Kronecker

/-! ### 3. Algebraic Calculus Rules, Inverses, Resolvents, and Powers -/
section AlgebraRules

variable {ι m m' n n' p 𝕂 : Type*} [RCLike 𝕂] [DecidableEq ι]
  {A B : (ι → ℝ) → Matrix m n 𝕂} {DA DB : Matrix m (ι × n) 𝕂} {θ : ι → ℝ}
theorem HasParamDerivAt.zero (θ : ι → ℝ) :
    HasParamDerivAt (fun _ : ι → ℝ ↦ (0 : Matrix m n 𝕂)) 0 θ := hasParamDerivAt_const 0 θ
theorem isParamDiffAt_zero (θ : ι → ℝ) :
    IsParamDiffAt (fun _ : ι → ℝ ↦ (0 : Matrix m n 𝕂)) θ := isParamDiffAt_const 0 θ
theorem paramDeriv_zero (θ : ι → ℝ) :
    paramDeriv (fun _ : ι → ℝ ↦ (0 : Matrix m n 𝕂)) θ = 0 := paramDeriv_const 0 θ
theorem HasParamDerivAt.add (hA : HasParamDerivAt A DA θ) (hB : HasParamDerivAt B DB θ) :
    HasParamDerivAt (fun θ' ↦ A θ' + B θ') (DA + DB) θ := fun k i j ↦ (hA k i j).add (hB k i j)
theorem IsParamDiffAt.add (hA : IsParamDiffAt A θ) (hB : IsParamDiffAt B θ) :
    IsParamDiffAt (fun θ' ↦ A θ' + B θ') θ :=
  (hA.hasParamDerivAt.add hB.hasParamDerivAt).isParamDiffAt
theorem paramDeriv_add (hA : IsParamDiffAt A θ) (hB : IsParamDiffAt B θ) :
    paramDeriv (fun θ' ↦ A θ' + B θ') θ = paramDeriv A θ + paramDeriv B θ :=
  (hA.hasParamDerivAt.add hB.hasParamDerivAt).paramDeriv_eq
theorem HasParamDerivAt.sub (hA : HasParamDerivAt A DA θ) (hB : HasParamDerivAt B DB θ) :
    HasParamDerivAt (fun θ' ↦ A θ' - B θ') (DA - DB) θ := fun k i j ↦ (hA k i j).sub (hB k i j)
theorem IsParamDiffAt.sub (hA : IsParamDiffAt A θ) (hB : IsParamDiffAt B θ) :
    IsParamDiffAt (fun θ' ↦ A θ' - B θ') θ :=
  (hA.hasParamDerivAt.sub hB.hasParamDerivAt).isParamDiffAt
theorem paramDeriv_sub (hA : IsParamDiffAt A θ) (hB : IsParamDiffAt B θ) :
    paramDeriv (fun θ' ↦ A θ' - B θ') θ = paramDeriv A θ - paramDeriv B θ :=
  (hA.hasParamDerivAt.sub hB.hasParamDerivAt).paramDeriv_eq
theorem HasParamDerivAt.neg (hA : HasParamDerivAt A DA θ) :
    HasParamDerivAt (fun θ' ↦ -A θ') (-DA) θ := fun k i j ↦ (hA k i j).neg
theorem IsParamDiffAt.neg (hA : IsParamDiffAt A θ) : IsParamDiffAt (fun θ' ↦ -A θ') θ :=
  hA.hasParamDerivAt.neg.isParamDiffAt
theorem paramDeriv_neg (hA : IsParamDiffAt A θ) : paramDeriv (fun θ' ↦ -A θ') θ = -paramDeriv A θ :=
  hA.hasParamDerivAt.neg.paramDeriv_eq
theorem HasParamDerivAt.const_smul (c : 𝕂) (hA : HasParamDerivAt A DA θ) :
    HasParamDerivAt (fun θ' ↦ c • A θ') (c • DA) θ := fun k i j ↦ (hA k i j).const_mul c
theorem IsParamDiffAt.const_smul (c : 𝕂) (hA : IsParamDiffAt A θ) :
    IsParamDiffAt (fun θ' ↦ c • A θ') θ := (hA.hasParamDerivAt.const_smul c).isParamDiffAt
theorem paramDeriv_const_smul (c : 𝕂) (hA : IsParamDiffAt A θ) :
    paramDeriv (fun θ' ↦ c • A θ') θ = c • paramDeriv A θ :=
  (hA.hasParamDerivAt.const_smul c).paramDeriv_eq

/-- Product rule for multiplying a matrix-valued map by a parameter-dependent scalar function
`φ : (ι → ℝ) → 𝕂`. -/
theorem HasParamDerivAt.smul {φ : (ι → ℝ) → 𝕂} {dφ : ι → 𝕂}
    (hφ : ∀ k : ι, HasDerivAt (fun t : ℝ ↦ φ (Function.update θ k t)) (dφ k) (θ k))
    (hA : HasParamDerivAt A DA θ) :
    HasParamDerivAt (fun θ' ↦ φ θ' • A θ')
      (Matrix.of fun i kj ↦ dφ kj.1 * A θ i kj.2 + φ θ * DA i kj) θ := fun k i j ↦ by
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Function.update_eq_self] using
    (hφ k).fun_mul (hA k i j)
theorem IsParamDiffAt.smul {φ : (ι → ℝ) → 𝕂}
    (hφ : ∀ k : ι, DifferentiableAt ℝ (fun t : ℝ ↦ φ (Function.update θ k t)) (θ k))
    (hA : IsParamDiffAt A θ) : IsParamDiffAt (fun θ' ↦ φ θ' • A θ') θ :=
  (HasParamDerivAt.smul (fun k ↦ (hφ k).hasDerivAt) hA.hasParamDerivAt).isParamDiffAt
theorem HasParamDerivAt.transpose (hA : HasParamDerivAt A DA θ) :
    HasParamDerivAt (fun θ' ↦ (A θ')ᵀ) (Matrix.of fun j ki ↦ DA ki.2 (ki.1, j)) θ :=
  fun k j i ↦ hA k i j
theorem IsParamDiffAt.transpose (hA : IsParamDiffAt A θ) : IsParamDiffAt (fun θ' ↦ (A θ')ᵀ) θ :=
  hA.hasParamDerivAt.transpose.isParamDiffAt
theorem coordMatrixDeriv_transpose (k : ι) :
    coordMatrixDeriv (fun θ' ↦ (A θ')ᵀ) θ k = (coordMatrixDeriv A θ k)ᵀ := rfl
theorem paramDeriv_transpose :
    paramDeriv (fun θ' ↦ (A θ')ᵀ) θ = Matrix.of fun j ki ↦ paramDeriv A θ ki.2 (ki.1, j) := rfl
theorem HasParamDerivAt.submatrix (r : m' → m) (c : n' → n) (hA : HasParamDerivAt A DA θ) :
    HasParamDerivAt (fun θ' ↦ (A θ').submatrix r c) (DA.submatrix r (Prod.map id c)) θ :=
  fun k i j ↦ hA k (r i) (c j)
theorem IsParamDiffAt.submatrix (r : m' → m) (c : n' → n) (hA : IsParamDiffAt A θ) :
    IsParamDiffAt (fun θ' ↦ (A θ').submatrix r c) θ :=
  (hA.hasParamDerivAt.submatrix r c).isParamDiffAt
theorem paramDeriv_submatrix (r : m' → m) (c : n' → n) :
    paramDeriv (fun θ' ↦ (A θ').submatrix r c) θ =
      (paramDeriv A θ).submatrix r (Prod.map id c) := rfl
private lemma hasDerivAt_mul_coord [Fintype n] {B : (ι → ℝ) → Matrix n p 𝕂}
    {DB : Matrix n (ι × p) 𝕂} (hA : HasParamDerivAt A DA θ) (hB : HasParamDerivAt B DB θ)
    (k : ι) (i : m) (l : p) :
    HasDerivAt (fun t : ℝ ↦ (A (Function.update θ k t) * B (Function.update θ k t)) i l)
      (∑ j : n, DA i (k, j) * B θ j l + ∑ j : n, A θ i j * DB j (k, l)) (θ k) := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j : n, A (Function.update θ k t) i j * B (Function.update θ k t) j l)
      (∑ j : n, (DA i (k, j) * B θ j l + A θ i j * DB j (k, l))) (θ k) :=
    HasDerivAt.fun_sum fun j _ ↦ by
      simpa only [Function.update_eq_self] using (hA k i j).fun_mul (hB k j l)
  simpa only [Matrix.mul_apply, Finset.sum_add_distrib] using hsum

/-- Matrix product rule in block-concatenated form:
`∂_θ (A * B) = (∂_θ A) * (1 ⊗ₖ B θ) + A θ * (∂_θ B)`. -/
theorem HasParamDerivAt.mul [Fintype ι] [Fintype n] {B : (ι → ℝ) → Matrix n p 𝕂}
    {DB : Matrix n (ι × p) 𝕂} (hA : HasParamDerivAt A DA θ) (hB : HasParamDerivAt B DB θ) :
    HasParamDerivAt (fun θ' ↦ A θ' * B θ') (DA * ((1 : Matrix ι ι 𝕂) ⊗ₖ B θ) + A θ * DB) θ :=
  fun k i l ↦ (hasDerivAt_mul_coord hA hB k i l).congr_deriv <| by
    rw [Matrix.add_apply, mul_one_kronecker_right_apply, Matrix.mul_apply]
theorem IsParamDiffAt.mul [Fintype n] {B : (ι → ℝ) → Matrix n p 𝕂}
    (hA : IsParamDiffAt A θ) (hB : IsParamDiffAt B θ) : IsParamDiffAt (fun θ' ↦ A θ' * B θ') θ :=
  fun k i l ↦ (hasDerivAt_mul_coord hA.hasParamDerivAt hB.hasParamDerivAt k i l).differentiableAt
theorem paramDeriv_mul [Fintype ι] [Fintype n] {B : (ι → ℝ) → Matrix n p 𝕂}
    (hA : IsParamDiffAt A θ) (hB : IsParamDiffAt B θ) :
    paramDeriv (fun θ' ↦ A θ' * B θ') θ =
      paramDeriv A θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ B θ) + A θ * paramDeriv B θ :=
  (hA.hasParamDerivAt.mul hB.hasParamDerivAt).paramDeriv_eq
theorem coordMatrixDeriv_mul [Fintype n] {B : (ι → ℝ) → Matrix n p 𝕂}
    (hA : IsParamDiffAt A θ) (hB : IsParamDiffAt B θ) (k : ι) :
    coordMatrixDeriv (fun θ' ↦ A θ' * B θ') θ k =
      coordMatrixDeriv A θ k * B θ + A θ * coordMatrixDeriv B θ k := by
  ext i l; simpa only [coordMatrixDeriv_apply, paramDeriv_apply, Matrix.add_apply,
    Matrix.mul_apply] using (hasDerivAt_mul_coord hA.hasParamDerivAt hB.hasParamDerivAt k i l).deriv
end AlgebraRules
section SquareCalculus

open scoped Matrix.Norms.L2Operator

variable {ι n 𝕂 : Type*} [RCLike 𝕂] [DecidableEq ι] [Fintype n] [DecidableEq n]

private def matrixEntryCLM (i j : n) : Matrix n n 𝕂 →L[ℝ] 𝕂 :=
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  (Matrix.entryLinearMap ℝ 𝕂 i j).mkContinuous 1 fun M ↦ by
    simpa only [one_mul, Matrix.entryLinearMap_apply] using Matrix.norm_apply_le_l2_opNorm M i j

@[simp] private lemma matrixEntryCLM_apply (i j : n) (M : Matrix n n 𝕂) :
    matrixEntryCLM i j M = M i j := rfl

private def matrixSmulSingleCLM (C : Matrix n n 𝕂) : 𝕂 →L[ℝ] Matrix n n 𝕂 :=
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  LinearMap.mkContinuous
    { toFun := fun c ↦ c • C, map_add' := fun a b ↦ add_smul a b C,
      map_smul' := fun r c ↦ by simp [RCLike.real_smul_eq_coe_mul, mul_smul] }
    ‖C‖ fun c ↦ (norm_smul_le c C).trans_eq (mul_comm _ _)
private lemma matrix_eq_sum_smul_single (M : Matrix n n 𝕂) :
    M = ∑ a : n, ∑ b : n, M a b • Matrix.single a b (1 : 𝕂) := by
  ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
private lemma hasDerivAt_matrix_fun {B : ℝ → Matrix n n 𝕂} {DB : Matrix n n 𝕂} {t₀ : ℝ}
    (hB : ∀ i j : n, HasDerivAt (fun t : ℝ ↦ B t i j) (DB i j) t₀) :
    let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
    HasDerivAt B DB t₀ := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ a : n, ∑ b : n, B t a b • Matrix.single a b (1 : 𝕂))
      (∑ a : n, ∑ b : n, DB a b • Matrix.single a b (1 : 𝕂)) t₀ :=
    HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
      (matrixSmulSingleCLM (Matrix.single a b (1 : 𝕂))).hasFDerivAt.comp_hasDerivAt t₀ (hB a b)
  exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
    matrix_eq_sum_smul_single (B t))).congr_deriv (matrix_eq_sum_smul_single DB).symm
private lemma hasDerivAt_inv_coord {B : ℝ → Matrix n n 𝕂} {DB : Matrix n n 𝕂} {t₀ : ℝ}
    (hB : ∀ i j : n, HasDerivAt (fun t : ℝ ↦ B t i j) (DB i j) t₀) (hu : IsUnit (B t₀)) :
    ∀ i j : n, HasDerivAt (fun t : ℝ ↦ (B t)⁻¹ i j) ((-(B t₀)⁻¹ * DB * (B t₀)⁻¹) i j) t₀ := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨u, hu_eq⟩ := hu
  have huinv : ((u⁻¹ : (Matrix n n 𝕂)ˣ) : Matrix n n 𝕂) = (B t₀)⁻¹ := by
    rw [← hu_eq, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  have hinv : HasDerivAt (fun t : ℝ ↦ Ring.inverse (B t)) (-((B t₀)⁻¹ * DB * (B t₀)⁻¹)) t₀ := by
    refine ((hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t₀
      (hasDerivAt_matrix_fun hB) hu_eq).congr_deriv ?_
    rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply, huinv, ← neg_mul]
  intro i j; simpa only [Function.comp_def, matrixEntryCLM_apply, Matrix.nonsing_inv_eq_ringInverse,
    ← neg_mul] using (matrixEntryCLM (n := n) (𝕂 := 𝕂) i j).hasFDerivAt.comp_hasDerivAt t₀ hinv
section
variable {A : (ι → ℝ) → Matrix n n 𝕂} {DA : Matrix n (ι × n) 𝕂} {θ : ι → ℝ}

/-- Invertibility persists along every coordinate line in a neighborhood of `θ k` whenever
`A` is parametrically differentiable at `θ` and `A θ` is invertible. -/
theorem IsParamDiffAt.eventually_isUnit_update (hA : IsParamDiffAt A θ) (hu : IsUnit (A θ))
    (k : ι) : ∀ᶠ t in 𝓝 (θ k), IsUnit (A (Function.update θ k t)) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ (A (Function.update θ k t)).det) (θ k) :=
    continuous_id.matrix_det.continuousAt.comp <|
      continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ hA.continuousAt_update k i j
  have hdet0 : (A (Function.update θ k (θ k))).det ≠ 0 := by
    rw [Function.update_eq_self]; exact ((Matrix.isUnit_iff_isUnit_det (A θ)).mp hu).ne_zero
  exact (hcont.eventually_ne hdet0).mono fun _ ht ↦ (Matrix.isUnit_iff_isUnit_det _).mpr ht.isUnit

theorem HasParamDerivAt.eventually_isUnit_update (hA : HasParamDerivAt A DA θ) (hu : IsUnit (A θ))
    (k : ι) : ∀ᶠ t in 𝓝 (θ k), IsUnit (A (Function.update θ k t)) :=
  hA.isParamDiffAt.eventually_isUnit_update hu k

/-- Nonsingular matrix inverse rule in block-concatenated form:
`∂_θ (A⁻¹) = -(A θ)⁻¹ * (∂_θ A) * (1 ⊗ₖ (A θ)⁻¹)`. -/
theorem HasParamDerivAt.inv [Fintype ι] (hA : HasParamDerivAt A DA θ) (hu : IsUnit (A θ)) :
    HasParamDerivAt (fun θ' ↦ (A θ')⁻¹) (-(A θ)⁻¹ * DA * ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ)⁻¹)) θ := by
  intro k i j
  refine (hasDerivAt_inv_coord (B := fun t ↦ A (Function.update θ k t))
    (DB := Matrix.of fun a b ↦ DA a (k, b)) (fun a b ↦ hA k a b)
    (by simpa only [Function.update_eq_self] using hu) i j).congr_deriv ?_
  rw [mul_one_kronecker_right_apply]
  simp only [Function.update_eq_self, neg_mul, Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply,
    Finset.sum_neg_distrib]

theorem IsParamDiffAt.inv (hA : IsParamDiffAt A θ) (hu : IsUnit (A θ)) :
    IsParamDiffAt (fun θ' ↦ (A θ')⁻¹) θ :=
  fun k i j ↦ (hasDerivAt_inv_coord (B := fun t ↦ A (Function.update θ k t))
    (DB := coordMatrixDeriv A θ k) (fun a b ↦ (hA k a b).hasDerivAt)
    (by simpa only [Function.update_eq_self] using hu) i j).differentiableAt

theorem paramDeriv_inv [Fintype ι] (hA : IsParamDiffAt A θ) (hu : IsUnit (A θ)) :
    paramDeriv (fun θ' ↦ (A θ')⁻¹) θ =
      -(A θ)⁻¹ * paramDeriv A θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ)⁻¹) :=
  (hA.hasParamDerivAt.inv hu).paramDeriv_eq

theorem coordMatrixDeriv_inv (hA : IsParamDiffAt A θ) (hu : IsUnit (A θ)) (k : ι) :
    coordMatrixDeriv (fun θ' ↦ (A θ')⁻¹) θ k = -(A θ)⁻¹ * coordMatrixDeriv A θ k * (A θ)⁻¹ := by
  ext i j; simpa only [coordMatrixDeriv_apply, Function.update_eq_self] using
    (hasDerivAt_inv_coord (B := fun t ↦ A (Function.update θ k t)) (DB := coordMatrixDeriv A θ k)
      (fun a b ↦ (hA k a b).hasDerivAt)
      (by simpa only [Function.update_eq_self] using hu) i j).deriv

/-- Positive-sign resolvent derivative rule for `(1 - R θ')⁻¹` when `IsUnit (1 - R θ)`. -/
theorem HasParamDerivAt.inv_one_sub [Fintype ι] {R : (ι → ℝ) → Matrix n n 𝕂}
    {DR : Matrix n (ι × n) 𝕂} (hR : HasParamDerivAt R DR θ) (hu : IsUnit (1 - R θ)) :
    HasParamDerivAt (fun θ' ↦ (1 - R θ')⁻¹)
      ((1 - R θ)⁻¹ * DR * ((1 : Matrix ι ι 𝕂) ⊗ₖ (1 - R θ)⁻¹)) θ :=
  (((hasParamDerivAt_const 1 θ).sub hR).inv hu).congr_deriv <| by
    ext i j; simp [Matrix.mul_apply]
theorem IsParamDiffAt.inv_one_sub {R : (ι → ℝ) → Matrix n n 𝕂} (hR : IsParamDiffAt R θ)
    (hu : IsUnit (1 - R θ)) : IsParamDiffAt (fun θ' ↦ (1 - R θ')⁻¹) θ :=
  ((isParamDiffAt_const 1 θ).sub hR).inv hu
theorem paramDeriv_inv_one_sub [Fintype ι] {R : (ι → ℝ) → Matrix n n 𝕂} (hR : IsParamDiffAt R θ)
    (hu : IsUnit (1 - R θ)) : paramDeriv (fun θ' ↦ (1 - R θ')⁻¹) θ =
      (1 - R θ)⁻¹ * paramDeriv R θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ (1 - R θ)⁻¹) :=
  (hR.hasParamDerivAt.inv_one_sub hu).paramDeriv_eq

/-- Shifted resolvent derivative rule for `(A θ' - s • 1)⁻¹` with constant `s : 𝕂`. -/
theorem HasParamDerivAt.inv_sub_smul_one [Fintype ι] (s : 𝕂) (hA : HasParamDerivAt A DA θ)
    (hu : IsUnit (A θ - s • (1 : Matrix n n 𝕂))) :
    HasParamDerivAt (fun θ' ↦ (A θ' - s • (1 : Matrix n n 𝕂))⁻¹)
      (-(A θ - s • (1 : Matrix n n 𝕂))⁻¹ * DA *
        ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ - s • (1 : Matrix n n 𝕂))⁻¹)) θ := by
  simpa only [sub_zero] using (hA.sub (hasParamDerivAt_const (s • 1) θ)).inv hu
theorem IsParamDiffAt.inv_sub_smul_one (s : 𝕂) (hA : IsParamDiffAt A θ)
    (hu : IsUnit (A θ - s • (1 : Matrix n n 𝕂))) :
    IsParamDiffAt (fun θ' ↦ (A θ' - s • (1 : Matrix n n 𝕂))⁻¹) θ :=
  (hA.sub (isParamDiffAt_const (s • 1) θ)).inv hu
theorem paramDeriv_inv_sub_smul_one [Fintype ι] (s : 𝕂) (hA : IsParamDiffAt A θ)
    (hu : IsUnit (A θ - s • (1 : Matrix n n 𝕂))) :
    paramDeriv (fun θ' ↦ (A θ' - s • (1 : Matrix n n 𝕂))⁻¹) θ =
      -(A θ - s • (1 : Matrix n n 𝕂))⁻¹ * paramDeriv A θ *
        ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ - s • (1 : Matrix n n 𝕂))⁻¹) :=
  (hA.hasParamDerivAt.inv_sub_smul_one s hu).paramDeriv_eq

/-- Positive-sign resolvent derivative rule for `(s • 1 - A θ')⁻¹` with constant `s : 𝕂`. -/
theorem HasParamDerivAt.inv_smul_one_sub [Fintype ι] (s : 𝕂) (hA : HasParamDerivAt A DA θ)
    (hu : IsUnit (s • (1 : Matrix n n 𝕂) - A θ)) :
    HasParamDerivAt (fun θ' ↦ (s • (1 : Matrix n n 𝕂) - A θ')⁻¹)
      ((s • (1 : Matrix n n 𝕂) - A θ)⁻¹ * DA *
        ((1 : Matrix ι ι 𝕂) ⊗ₖ (s • (1 : Matrix n n 𝕂) - A θ)⁻¹)) θ :=
  (((hasParamDerivAt_const (s • 1) θ).sub hA).inv hu).congr_deriv <| by
    ext i j; simp [Matrix.mul_apply]
theorem IsParamDiffAt.inv_smul_one_sub (s : 𝕂) (hA : IsParamDiffAt A θ)
    (hu : IsUnit (s • (1 : Matrix n n 𝕂) - A θ)) :
    IsParamDiffAt (fun θ' ↦ (s • (1 : Matrix n n 𝕂) - A θ')⁻¹) θ :=
  ((isParamDiffAt_const (s • 1) θ).sub hA).inv hu
theorem paramDeriv_inv_smul_one_sub [Fintype ι] (s : 𝕂) (hA : IsParamDiffAt A θ)
    (hu : IsUnit (s • (1 : Matrix n n 𝕂) - A θ)) :
    paramDeriv (fun θ' ↦ (s • (1 : Matrix n n 𝕂) - A θ')⁻¹) θ =
      (s • (1 : Matrix n n 𝕂) - A θ)⁻¹ * paramDeriv A θ *
        ((1 : Matrix ι ι 𝕂) ⊗ₖ (s • (1 : Matrix n n 𝕂) - A θ)⁻¹) :=
  (hA.hasParamDerivAt.inv_smul_one_sub s hu).paramDeriv_eq

private lemma sum_range_pow_mul_succ (B Dk : Matrix n n 𝕂) (r : ℕ) :
    (∑ q ∈ Finset.range r, B ^ q * Dk * B ^ (r - 1 - q)) * B + B ^ r * Dk =
      ∑ q ∈ Finset.range (r + 1), B ^ q * Dk * B ^ (r - q) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.mul_one, Finset.sum_mul]
  refine congrArg (· + B ^ r * Dk) (Finset.sum_congr rfl fun q hq ↦ ?_)
  have hqr : q < r := Finset.mem_range.mp hq
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← _root_.pow_succ, show r - 1 - q + 1 = r - q by omega,
    ← Matrix.mul_assoc]

/-- Recursive step for matrix power differentiation:
`∂_θ (A ^ (r + 1)) = ∂_θ (A ^ r) * (1 ⊗ₖ A θ) + (A θ) ^ r * ∂_θ A`. -/
theorem HasParamDerivAt.pow_succ [Fintype ι] {Dr : Matrix n (ι × n) 𝕂} (r : ℕ)
    (hA : HasParamDerivAt A DA θ) (hAr : HasParamDerivAt (fun θ' ↦ A θ' ^ r) Dr θ) :
    HasParamDerivAt (fun θ' ↦ A θ' ^ (r + 1)) (Dr * ((1 : Matrix ι ι 𝕂) ⊗ₖ A θ) + A θ ^ r * DA)
      θ := by simpa only [_root_.pow_succ] using hAr.mul hA

/-- Closed-form matrix power derivative:
`∂_θ (A ^ r) = ∑ q < r, (A θ) ^ q * (∂_θ A) * (1 ⊗ₖ (A θ) ^ (r - 1 - q))`. -/
theorem HasParamDerivAt.pow [Fintype ι] (hA : HasParamDerivAt A DA θ) (r : ℕ) :
    HasParamDerivAt (fun θ' ↦ A θ' ^ r)
      (∑ q ∈ Finset.range r, A θ ^ q * DA * ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ ^ (r - 1 - q)))) θ := by
  induction r with
  | zero => simpa only [pow_zero, Finset.range_zero, Finset.sum_empty] using
      hasParamDerivAt_const 1 θ
  | succ r ih =>
    refine (hA.pow_succ r ih).congr_deriv ?_
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero]
    rw [Matrix.one_kronecker_one, Matrix.mul_one]
    have hsum : (∑ q ∈ Finset.range r,
          A θ ^ q * DA * ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ ^ (r - 1 - q)))) *
          ((1 : Matrix ι ι 𝕂) ⊗ₖ A θ) =
        ∑ q ∈ Finset.range r, A θ ^ q * DA * ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ ^ (r - q))) := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqr : q < r := Finset.mem_range.mp hq
      rw [mul_one_kronecker_assoc_right, ← _root_.pow_succ, show r - 1 - q + 1 = r - q by omega]
    rw [hsum]

theorem IsParamDiffAt.pow (hA : IsParamDiffAt A θ) (r : ℕ) :
    IsParamDiffAt (fun θ' ↦ A θ' ^ r) θ := by
  induction r with
  | zero => simpa only [pow_zero] using isParamDiffAt_const (1 : Matrix n n 𝕂) θ
  | succ r ih => simpa only [_root_.pow_succ] using ih.mul hA
theorem paramDeriv_pow [Fintype ι] (hA : IsParamDiffAt A θ) (r : ℕ) :
    paramDeriv (fun θ' ↦ A θ' ^ r) θ =
      ∑ q ∈ Finset.range r,
        A θ ^ q * paramDeriv A θ * ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ ^ (r - 1 - q))) :=
  (hA.hasParamDerivAt.pow r).paramDeriv_eq
theorem coordMatrixDeriv_pow (hA : IsParamDiffAt A θ) (r : ℕ) (k : ι) :
    coordMatrixDeriv (fun θ' ↦ A θ' ^ r) θ k =
      ∑ q ∈ Finset.range r, A θ ^ q * coordMatrixDeriv A θ k * A θ ^ (r - 1 - q) := by
  induction r with
  | zero => simp [pow_zero]
  | succ r ih =>
    simp_rw [_root_.pow_succ, Nat.add_sub_cancel]
    rw [coordMatrixDeriv_mul (hA.pow r) hA k, ih, sum_range_pow_mul_succ]
end
end SquareCalculus
/-! ### 4. Block Concatenation and Column-Block Shuffle -/
section BlockConcat
variable {R ι m m₁ m₂ n n₁ n₂ p : Type*}
/-- Horizontal concatenation `[A₁ | A₂]` of two matrices with matching row index `m`. -/
def hcat (A₁ : Matrix m n₁ R) (A₂ : Matrix m n₂ R) : Matrix m (n₁ ⊕ n₂) R :=
  fun i j ↦ Sum.elim (A₁ i) (A₂ i) j
/-- Vertical concatenation `[B₁ ; B₂]` of two matrices with matching column index `n`. -/
def vcat (B₁ : Matrix m₁ n R) (B₂ : Matrix m₂ n R) : Matrix (m₁ ⊕ m₂) n R :=
  fun i j ↦ Sum.elim (fun i₁ ↦ B₁ i₁ j) (fun i₂ ↦ B₂ i₂ j) i
/-- Canonical column-block shuffle `(ι × n₁) ⊕ (ι × n₂) ≃ ι × (n₁ ⊕ n₂)` interleaving
horizontal derivative blocks across parameter coordinates `k : ι`. -/
def colBlockShuffle (ι n₁ n₂ : Type*) : (ι × n₁) ⊕ (ι × n₂) ≃ ι × (n₁ ⊕ n₂) :=
  (Equiv.prodSumDistrib ι n₁ n₂).symm
theorem hcat_def (A₁ : Matrix m n₁ R) (A₂ : Matrix m n₂ R) :
    hcat A₁ A₂ = fun i j ↦ Sum.elim (A₁ i) (A₂ i) j := rfl
@[simp, grind =] theorem hcat_apply (A₁ : Matrix m n₁ R) (A₂ : Matrix m n₂ R)
    (i : m) (j : n₁ ⊕ n₂) : hcat A₁ A₂ i j = Sum.elim (A₁ i) (A₂ i) j := rfl
theorem hcat_apply_inl (A₁ : Matrix m n₁ R) (A₂ : Matrix m n₂ R) (i : m) (j₁ : n₁) :
    hcat A₁ A₂ i (Sum.inl j₁) = A₁ i j₁ := rfl
theorem hcat_apply_inr (A₁ : Matrix m n₁ R) (A₂ : Matrix m n₂ R) (i : m) (j₂ : n₂) :
    hcat A₁ A₂ i (Sum.inr j₂) = A₂ i j₂ := rfl
/-- Bridge from `Matrix.hcat` to Mathlib's `Matrix.fromCols`. -/
theorem hcat_eq_fromCols (A₁ : Matrix m n₁ R) (A₂ : Matrix m n₂ R) :
    hcat A₁ A₂ = fromCols A₁ A₂ := rfl
theorem vcat_def (B₁ : Matrix m₁ n R) (B₂ : Matrix m₂ n R) :
    vcat B₁ B₂ = fun i j ↦ Sum.elim (fun i₁ ↦ B₁ i₁ j) (fun i₂ ↦ B₂ i₂ j) i := rfl
@[simp, grind =] theorem vcat_apply (B₁ : Matrix m₁ n R) (B₂ : Matrix m₂ n R)
    (i : m₁ ⊕ m₂) (j : n) :
    vcat B₁ B₂ i j = Sum.elim (fun i₁ ↦ B₁ i₁ j) (fun i₂ ↦ B₂ i₂ j) i := rfl
theorem vcat_apply_inl (B₁ : Matrix m₁ n R) (B₂ : Matrix m₂ n R) (i₁ : m₁) (j : n) :
    vcat B₁ B₂ (Sum.inl i₁) j = B₁ i₁ j := rfl
theorem vcat_apply_inr (B₁ : Matrix m₁ n R) (B₂ : Matrix m₂ n R) (i₂ : m₂) (j : n) :
    vcat B₁ B₂ (Sum.inr i₂) j = B₂ i₂ j := rfl
/-- Bridge from `Matrix.vcat` to Mathlib's `Matrix.fromRows`. -/
theorem vcat_eq_fromRows (B₁ : Matrix m₁ n R) (B₂ : Matrix m₂ n R) :
    vcat B₁ B₂ = fromRows B₁ B₂ := by ext (i | i) j <;> rfl
theorem hcat_vcat_eq_fromBlocks (B₁₁ : Matrix m₁ n₁ R) (B₁₂ : Matrix m₁ n₂ R)
    (B₂₁ : Matrix m₂ n₁ R) (B₂₂ : Matrix m₂ n₂ R) :
    hcat (vcat B₁₁ B₂₁) (vcat B₁₂ B₂₂) = fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
  rw [hcat_eq_fromCols, vcat_eq_fromRows, vcat_eq_fromRows, fromCols_fromRows_eq_fromBlocks]
theorem vcat_hcat_eq_fromBlocks (B₁₁ : Matrix m₁ n₁ R) (B₁₂ : Matrix m₁ n₂ R)
    (B₂₁ : Matrix m₂ n₁ R) (B₂₂ : Matrix m₂ n₂ R) :
    vcat (hcat B₁₁ B₁₂) (hcat B₂₁ B₂₂) = fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
  rw [vcat_eq_fromRows, hcat_eq_fromCols, hcat_eq_fromCols, fromRows_fromCols_eq_fromBlocks]
section SemiringBlocks
variable [Semiring R]
@[simp] theorem mul_hcat [Fintype n] (A : Matrix m n R) (B₁ : Matrix n n₁ R) (B₂ : Matrix n n₂ R) :
    A * hcat B₁ B₂ = hcat (A * B₁) (A * B₂) := by simp only [hcat_eq_fromCols, mul_fromCols]
@[simp] theorem vcat_mul [Fintype n] (A₁ : Matrix m₁ n R) (A₂ : Matrix m₂ n R) (B : Matrix n p R) :
    vcat A₁ A₂ * B = vcat (A₁ * B) (A₂ * B) := by simp only [vcat_eq_fromRows, fromRows_mul]
theorem hcat_mul_vcat [Fintype n₁] [Fintype n₂] (A₁ : Matrix m n₁ R) (A₂ : Matrix m n₂ R)
    (B₁ : Matrix n₁ p R) (B₂ : Matrix n₂ p R) : hcat A₁ A₂ * vcat B₁ B₂ = A₁ * B₁ + A₂ * B₂ := by
  rw [hcat_eq_fromCols, vcat_eq_fromRows, fromCols_mul_fromRows]
theorem vcat_mul_hcat [Fintype n] (A₁ : Matrix m₁ n R) (A₂ : Matrix m₂ n R)
    (B₁ : Matrix n n₁ R) (B₂ : Matrix n n₂ R) :
    vcat A₁ A₂ * hcat B₁ B₂ = fromBlocks (A₁ * B₁) (A₁ * B₂) (A₂ * B₁) (A₂ * B₂) := by
  rw [vcat_eq_fromRows, hcat_eq_fromCols, fromRows_mul_fromCols]
end SemiringBlocks

section ShuffleAPI
theorem colBlockShuffle_def : colBlockShuffle ι n₁ n₂ = (Equiv.prodSumDistrib ι n₁ n₂).symm := rfl
@[simp, grind =] theorem colBlockShuffle_inl (k : ι) (j₁ : n₁) :
    colBlockShuffle ι n₁ n₂ (Sum.inl (k, j₁)) = (k, Sum.inl j₁) := rfl
@[simp, grind =] theorem colBlockShuffle_inr (k : ι) (j₂ : n₂) :
    colBlockShuffle ι n₁ n₂ (Sum.inr (k, j₂)) = (k, Sum.inr j₂) := rfl
@[simp, grind =] theorem colBlockShuffle_symm_inl (k : ι) (j₁ : n₁) :
    (colBlockShuffle ι n₁ n₂).symm (k, Sum.inl j₁) = Sum.inl (k, j₁) := rfl
@[simp, grind =] theorem colBlockShuffle_symm_inr (k : ι) (j₂ : n₂) :
    (colBlockShuffle ι n₁ n₂).symm (k, Sum.inr j₂) = Sum.inr (k, j₂) := rfl
/-- For a singleton parameter space `[Unique ι]`, `colBlockShuffle` reduces to the identity on
`n₁ ⊕ n₂` under `Equiv.uniqueProd`. -/
theorem colBlockShuffle_unique [Unique ι] :
    ((colBlockShuffle ι n₁ n₂).trans (Equiv.uniqueProd (n₁ ⊕ n₂) ι)) =
      Equiv.sumCongr (Equiv.uniqueProd n₁ ι) (Equiv.uniqueProd n₂ ι) := by
  ext (⟨_, j₁⟩ | ⟨_, j₂⟩) <;> rfl
end ShuffleAPI

section BlockDeriv

variable {𝕂 : Type*} [RCLike 𝕂] [DecidableEq ι] {θ : ι → ℝ}

section
variable {A₁ : (ι → ℝ) → Matrix m n₁ 𝕂} {DA₁ : Matrix m (ι × n₁) 𝕂}
  {A₂ : (ι → ℝ) → Matrix m n₂ 𝕂} {DA₂ : Matrix m (ι × n₂) 𝕂}
/-- Parametric derivative of horizontal block concatenation `Matrix.hcat`. -/
theorem HasParamDerivAt.hcat (h₁ : HasParamDerivAt A₁ DA₁ θ) (h₂ : HasParamDerivAt A₂ DA₂ θ) :
    HasParamDerivAt (fun θ' ↦ hcat (A₁ θ') (A₂ θ'))
      (Matrix.reindex (Equiv.refl m) (colBlockShuffle ι n₁ n₂) (hcat DA₁ DA₂)) θ := by
  rintro k i (j₁ | j₂)
  · simpa only [hcat_apply_inl, reindex_apply, submatrix_apply, Equiv.refl_symm, Equiv.coe_refl,
      id_eq, colBlockShuffle_symm_inl] using h₁ k i j₁
  · simpa only [hcat_apply_inr, reindex_apply, submatrix_apply, Equiv.refl_symm, Equiv.coe_refl,
      id_eq, colBlockShuffle_symm_inr] using h₂ k i j₂
theorem IsParamDiffAt.hcat (h₁ : IsParamDiffAt A₁ θ) (h₂ : IsParamDiffAt A₂ θ) :
    IsParamDiffAt (fun θ' ↦ hcat (A₁ θ') (A₂ θ')) θ :=
  (h₁.hasParamDerivAt.hcat h₂.hasParamDerivAt).isParamDiffAt
theorem paramDeriv_hcat (h₁ : IsParamDiffAt A₁ θ) (h₂ : IsParamDiffAt A₂ θ) :
    paramDeriv (fun θ' ↦ hcat (A₁ θ') (A₂ θ')) θ =
      Matrix.reindex (Equiv.refl m) (colBlockShuffle ι n₁ n₂)
        (hcat (paramDeriv A₁ θ) (paramDeriv A₂ θ)) :=
  (h₁.hasParamDerivAt.hcat h₂.hasParamDerivAt).paramDeriv_eq
/-- Parametric derivative of Mathlib's `Matrix.fromCols`. -/
theorem HasParamDerivAt.fromCols (h₁ : HasParamDerivAt A₁ DA₁ θ) (h₂ : HasParamDerivAt A₂ DA₂ θ) :
    HasParamDerivAt (fun θ' ↦ fromCols (A₁ θ') (A₂ θ'))
      (Matrix.reindex (Equiv.refl m) (colBlockShuffle ι n₁ n₂) (fromCols DA₁ DA₂)) θ := h₁.hcat h₂
theorem paramDeriv_fromCols (h₁ : IsParamDiffAt A₁ θ) (h₂ : IsParamDiffAt A₂ θ) :
    paramDeriv (fun θ' ↦ fromCols (A₁ θ') (A₂ θ')) θ = Matrix.reindex (Equiv.refl m)
      (colBlockShuffle ι n₁ n₂) (fromCols (paramDeriv A₁ θ) (paramDeriv A₂ θ)) :=
  paramDeriv_hcat h₁ h₂
end
section
variable {B₁ : (ι → ℝ) → Matrix m₁ n 𝕂} {DB₁ : Matrix m₁ (ι × n) 𝕂}
  {B₂ : (ι → ℝ) → Matrix m₂ n 𝕂} {DB₂ : Matrix m₂ (ι × n) 𝕂}
/-- Parametric derivative of vertical block concatenation `Matrix.vcat`. -/
theorem HasParamDerivAt.vcat (h₁ : HasParamDerivAt B₁ DB₁ θ) (h₂ : HasParamDerivAt B₂ DB₂ θ) :
    HasParamDerivAt (fun θ' ↦ vcat (B₁ θ') (B₂ θ')) (vcat DB₁ DB₂) θ := by
  rintro k (i₁ | i₂) j; exacts [h₁ k i₁ j, h₂ k i₂ j]
theorem IsParamDiffAt.vcat (h₁ : IsParamDiffAt B₁ θ) (h₂ : IsParamDiffAt B₂ θ) :
    IsParamDiffAt (fun θ' ↦ vcat (B₁ θ') (B₂ θ')) θ :=
  (h₁.hasParamDerivAt.vcat h₂.hasParamDerivAt).isParamDiffAt
theorem paramDeriv_vcat (h₁ : IsParamDiffAt B₁ θ) (h₂ : IsParamDiffAt B₂ θ) :
    paramDeriv (fun θ' ↦ vcat (B₁ θ') (B₂ θ')) θ = vcat (paramDeriv B₁ θ) (paramDeriv B₂ θ) :=
  (h₁.hasParamDerivAt.vcat h₂.hasParamDerivAt).paramDeriv_eq
/-- Parametric derivative of Mathlib's `Matrix.fromRows`. -/
theorem HasParamDerivAt.fromRows (h₁ : HasParamDerivAt B₁ DB₁ θ) (h₂ : HasParamDerivAt B₂ DB₂ θ) :
    HasParamDerivAt (fun θ' ↦ fromRows (B₁ θ') (B₂ θ')) (fromRows DB₁ DB₂) θ := by
  simpa only [← vcat_eq_fromRows] using h₁.vcat h₂
theorem paramDeriv_fromRows (h₁ : IsParamDiffAt B₁ θ) (h₂ : IsParamDiffAt B₂ θ) :
    paramDeriv (fun θ' ↦ fromRows (B₁ θ') (B₂ θ')) θ =
      fromRows (paramDeriv B₁ θ) (paramDeriv B₂ θ) :=
  (h₁.hasParamDerivAt.fromRows h₂.hasParamDerivAt).paramDeriv_eq
end
section
variable {B₁₁ : (ι → ℝ) → Matrix m₁ n₁ 𝕂} {D₁₁ : Matrix m₁ (ι × n₁) 𝕂}
  {B₁₂ : (ι → ℝ) → Matrix m₁ n₂ 𝕂} {D₁₂ : Matrix m₁ (ι × n₂) 𝕂}
  {B₂₁ : (ι → ℝ) → Matrix m₂ n₁ 𝕂} {D₂₁ : Matrix m₂ (ι × n₁) 𝕂}
  {B₂₂ : (ι → ℝ) → Matrix m₂ n₂ 𝕂} {D₂₂ : Matrix m₂ (ι × n₂) 𝕂}
/-- Parametric derivative of a `2 × 2` block matrix `Matrix.fromBlocks`. -/
theorem HasParamDerivAt.fromBlocks (h₁₁ : HasParamDerivAt B₁₁ D₁₁ θ)
    (h₁₂ : HasParamDerivAt B₁₂ D₁₂ θ) (h₂₁ : HasParamDerivAt B₂₁ D₂₁ θ)
    (h₂₂ : HasParamDerivAt B₂₂ D₂₂ θ) :
    HasParamDerivAt (fun θ' ↦ fromBlocks (B₁₁ θ') (B₁₂ θ') (B₂₁ θ') (B₂₂ θ'))
      (Matrix.reindex (Equiv.refl (m₁ ⊕ m₂)) (colBlockShuffle ι n₁ n₂)
        (fromBlocks D₁₁ D₁₂ D₂₁ D₂₂)) θ := by
  simpa only [hcat_vcat_eq_fromBlocks] using (h₁₁.vcat h₂₁).hcat (h₁₂.vcat h₂₂)
theorem IsParamDiffAt.fromBlocks (h₁₁ : IsParamDiffAt B₁₁ θ) (h₁₂ : IsParamDiffAt B₁₂ θ)
    (h₂₁ : IsParamDiffAt B₂₁ θ) (h₂₂ : IsParamDiffAt B₂₂ θ) :
    IsParamDiffAt (fun θ' ↦ fromBlocks (B₁₁ θ') (B₁₂ θ') (B₂₁ θ') (B₂₂ θ')) θ :=
  (h₁₁.hasParamDerivAt.fromBlocks h₁₂.hasParamDerivAt h₂₁.hasParamDerivAt
    h₂₂.hasParamDerivAt).isParamDiffAt
theorem paramDeriv_fromBlocks (h₁₁ : IsParamDiffAt B₁₁ θ) (h₁₂ : IsParamDiffAt B₁₂ θ)
    (h₂₁ : IsParamDiffAt B₂₁ θ) (h₂₂ : IsParamDiffAt B₂₂ θ) :
    paramDeriv (fun θ' ↦ fromBlocks (B₁₁ θ') (B₁₂ θ') (B₂₁ θ') (B₂₂ θ')) θ =
      Matrix.reindex (Equiv.refl (m₁ ⊕ m₂)) (colBlockShuffle ι n₁ n₂)
        (fromBlocks (paramDeriv B₁₁ θ) (paramDeriv B₁₂ θ) (paramDeriv B₂₁ θ) (paramDeriv B₂₂ θ)) :=
  (h₁₁.hasParamDerivAt.fromBlocks h₁₂.hasParamDerivAt h₂₁.hasParamDerivAt
    h₂₂.hasParamDerivAt).paramDeriv_eq
end
end BlockDeriv
end BlockConcat

/-! ### 5. Duhamel Formula, Exponential Growth Bounds, and Laplace Identities -/

section ExponentialAndLaplace

open scoped Matrix.Norms.L2Operator

variable {ι n 𝕂 : Type*} [RCLike 𝕂]

private lemma hasDerivAt_exp_smul_coord [Fintype n] [DecidableEq n]
    {B : ℝ → Matrix n n 𝕂} {DB : Matrix n n 𝕂} {t₀ : ℝ}
    (hB : ∀ i j : n, HasDerivAt (fun t : ℝ ↦ B t i j) (DB i j) t₀) (x : ℝ) :
    ∀ i j : n, HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (x • B t) i j) (∫ u in (0 : ℝ)..x,
      (NormedSpace.exp (u • B t₀) * DB * NormedSpace.exp ((x - u) • B t₀)) i j) t₀ := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕂) := TauCeti.normedAlgebraRatOfReal
  have hexp := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (x • B t₀)).comp_hasDerivAt t₀
    ((hasDerivAt_matrix_fun hB).const_smul x)
  have hi : IntervalIntegrable (fun t : ℝ ↦
      NormedSpace.exp ((1 - t) • (x • B t₀)) * (x • DB) * NormedSpace.exp (t • (x • B t₀)))
      volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  intro i j
  refine ((matrixEntryCLM (n := n) (𝕂 := 𝕂) i j).hasFDerivAt.comp_hasDerivAt t₀ hexp).congr_deriv ?_
  simp only [TauCeti.expFDeriv_apply_eq_integral]
  have heval := (matrixEntryCLM (n := n) (𝕂 := 𝕂) i j).intervalIntegral_comp_comm hi
  simp only [matrixEntryCLM_apply] at heval ⊢; rw [← heval]
  let g : ℝ → 𝕂 := fun u ↦ (NormedSpace.exp (u • B t₀) * DB * NormedSpace.exp ((x - u) • B t₀)) i j
  have hint_eq : (fun t : ℝ ↦ (NormedSpace.exp ((1 - t) • (x • B t₀)) * (x • DB) *
      NormedSpace.exp (t • (x • B t₀))) i j) = fun t : ℝ ↦ x • g (x * (1 - t)) := by
    funext t; simp only [g, smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_smul]
    congr 3; ring_nf
  have hrefl : (∫ t in (0 : ℝ)..1, x • g (x * (1 - t))) = x • ∫ s in (0 : ℝ)..1, g (x * s) := by
    rw [← intervalIntegral.integral_smul]
    simpa only [sub_zero, sub_self] using
      intervalIntegral.integral_comp_sub_left (fun s ↦ x • g (x * s)) (1 : ℝ) (a := 0) (b := 1)
  have hscale : x • ∫ s in (0 : ℝ)..1, g (x * s) = ∫ u in (0 : ℝ)..x, g u := by
    simpa only [mul_zero, mul_one] using
      intervalIntegral.smul_integral_comp_mul_left g x (a := 0) (b := 1)
  rw [hint_eq, hrefl, hscale]

section
variable [DecidableEq ι] [Fintype n] [DecidableEq n]
  {A : (ι → ℝ) → Matrix n n 𝕂} {DA : Matrix n (ι × n) 𝕂} {θ : ι → ℝ}

/-- Duhamel's integral formula for the parametric derivative of `θ' ↦ exp (x • A θ')` at `θ`,
valid for all `x : ℝ`. -/
theorem HasParamDerivAt.exp_smul [Fintype ι] (hA : HasParamDerivAt A DA θ) (x : ℝ) :
    HasParamDerivAt (fun θ' ↦ NormedSpace.exp (x • A θ'))
      (Matrix.of fun i kj ↦ ∫ u in (0 : ℝ)..x, (NormedSpace.exp (u • A θ) * DA *
        ((1 : Matrix ι ι 𝕂) ⊗ₖ NormedSpace.exp ((x - u) • A θ))) i kj) θ := by
  intro k i j
  refine (hasDerivAt_exp_smul_coord (B := fun t ↦ A (Function.update θ k t))
    (DB := Matrix.of fun a b ↦ DA a (k, b)) (fun a b ↦ hA k a b) x i j).congr_deriv ?_
  rw [Function.update_eq_self, Matrix.of_apply]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [mul_one_kronecker_right_apply]; simp only [Matrix.mul_apply, Matrix.of_apply]

/-- Nonnegative `x ≥ 0` form of Duhamel's formula using the Lebesgue set integral over
`Set.Ioc 0 x`. -/
theorem HasParamDerivAt.exp_smul_of_nonneg [Fintype ι] (hA : HasParamDerivAt A DA θ)
    {x : ℝ} (hx : 0 ≤ x) :
    HasParamDerivAt (fun θ' ↦ NormedSpace.exp (x • A θ'))
      (Matrix.of fun i kj ↦ ∫ u in Set.Ioc 0 x, (NormedSpace.exp (u • A θ) * DA *
        ((1 : Matrix ι ι 𝕂) ⊗ₖ NormedSpace.exp ((x - u) • A θ))) i kj) θ :=
  (hA.exp_smul x).congr_deriv <| by
    ext i kj; rw [Matrix.of_apply, Matrix.of_apply, intervalIntegral.integral_of_le hx]

theorem IsParamDiffAt.exp_smul (hA : IsParamDiffAt A θ) (x : ℝ) :
    IsParamDiffAt (fun θ' ↦ NormedSpace.exp (x • A θ')) θ := fun k i j ↦
  (hasDerivAt_exp_smul_coord (B := fun t ↦ A (Function.update θ k t))
    (DB := coordMatrixDeriv A θ k) (fun a b ↦ (hA k a b).hasDerivAt) x i j).differentiableAt

theorem paramDeriv_exp_smul [Fintype ι] (hA : IsParamDiffAt A θ) (x : ℝ) :
    paramDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ =
      Matrix.of fun i kj ↦ ∫ u in (0 : ℝ)..x, (NormedSpace.exp (u • A θ) * paramDeriv A θ *
        ((1 : Matrix ι ι 𝕂) ⊗ₖ NormedSpace.exp ((x - u) • A θ))) i kj :=
  (hA.hasParamDerivAt.exp_smul x).paramDeriv_eq

/-- Duhamel's integral formula at `x = 1` for `θ' ↦ exp (A θ')`. -/
theorem HasParamDerivAt.exp [Fintype ι] (hA : HasParamDerivAt A DA θ) :
    HasParamDerivAt (fun θ' ↦ NormedSpace.exp (A θ'))
      (Matrix.of fun i kj ↦ ∫ u in (0 : ℝ)..1, (NormedSpace.exp (u • A θ) * DA *
        ((1 : Matrix ι ι 𝕂) ⊗ₖ NormedSpace.exp ((1 - u) • A θ))) i kj) θ := by
  simpa only [one_smul] using hA.exp_smul 1

theorem paramDeriv_exp [Fintype ι] (hA : IsParamDiffAt A θ) :
    paramDeriv (fun θ' ↦ NormedSpace.exp (A θ')) θ =
      Matrix.of fun i kj ↦ ∫ u in (0 : ℝ)..1, (NormedSpace.exp (u • A θ) * paramDeriv A θ *
        ((1 : Matrix ι ι 𝕂) ⊗ₖ NormedSpace.exp ((1 - u) • A θ))) i kj := by
  simpa only [one_smul] using paramDeriv_exp_smul hA 1
end

private lemma pow_fromBlocks_zero₂₁ [Fintype n] [DecidableEq n] (B Dk : Matrix n n 𝕂) (r : ℕ) :
    (fromBlocks B Dk 0 B) ^ r =
      fromBlocks (B ^ r) (∑ q ∈ Finset.range r, B ^ q * Dk * B ^ (r - 1 - q)) 0 (B ^ r) := by
  induction r with
  | zero => simp [fromBlocks_one]
  | succ r ih =>
    rw [_root_.pow_succ, ih, fromBlocks_multiply]
    simp only [Matrix.mul_zero, zero_mul, add_zero, zero_add, ← _root_.pow_succ, Nat.add_sub_cancel]
    rw [add_comm (B ^ r * Dk), sum_range_pow_mul_succ]

private lemma exp_fromBlocks_toBlocks₁₂ [Fintype n] [DecidableEq n] (B Dk : Matrix n n 𝕂) :
    (NormedSpace.exp (fromBlocks B Dk 0 B)).toBlocks₁₂ = ∑' r : ℕ,
      ((r + 1).factorial⁻¹ : ℝ) • ∑ q ∈ Finset.range (r + 1), B ^ (r - q) * Dk * B ^ q := by
  let : NormedAlgebra ℝ (Matrix (n ⊕ n) (n ⊕ n) 𝕂) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (n ⊕ n) (n ⊕ n) 𝕂) := TauCeti.normedAlgebraRatOfReal
  let toBlocks₁₂CLM : Matrix (n ⊕ n) (n ⊕ n) 𝕂 →L[ℝ] Matrix n n 𝕂 :=
    { toFun := Matrix.toBlocks₁₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := continuous_matrix fun i j ↦ continuous_apply_apply (Sum.inl i) (Sum.inr j) }
  have hM := toBlocks₁₂CLM.hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (fromBlocks B Dk 0 B))
  have hshift := (hasSum_nat_add_iff' 1).mpr hM
  have h0 : toBlocks₁₂CLM (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕂) = 0 := by
    ext i j; exact Matrix.one_apply_ne (Sum.inl_ne_inr : Sum.inl i ≠ Sum.inr j)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, h0, sub_zero] at hshift
  change toBlocks₁₂CLM (NormedSpace.exp (fromBlocks B Dk 0 B)) = _
  rw [← hshift.tsum_eq]; refine tsum_congr fun r ↦ ?_
  change ((r + 1).factorial⁻¹ : ℝ) • ((fromBlocks B Dk 0 B) ^ (r + 1)).toBlocks₁₂ = _
  rw [pow_fromBlocks_zero₂₁, toBlocks_fromBlocks₁₂]; congr 1
  simp only [Nat.add_sub_cancel]
  rw [← Finset.sum_range_reflect (fun q ↦ B ^ q * Dk * B ^ (r - q)) (r + 1)]
  exact Finset.sum_congr rfl fun q hq ↦ by
    have hqr : q ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hqr]

/-- Van Loan block-triangular exponential identity: the upper-right `n × n` block of
`exp (fromBlocks (A θ) (coordMatrixDeriv A θ k) 0 (A θ))` coincides with
`coordMatrixDeriv (fun θ' ↦ exp (A θ')) θ k`. -/
theorem coordMatrixDeriv_exp_eq_fromBlocks [DecidableEq ι] [Fintype n] [DecidableEq n]
    {A : (ι → ℝ) → Matrix n n 𝕂} {θ : ι → ℝ} (hA : IsParamDiffAt A θ) (k : ι) :
    coordMatrixDeriv (fun θ' ↦ NormedSpace.exp (A θ')) θ k =
      (NormedSpace.exp (fromBlocks (A θ) (coordMatrixDeriv A θ k) 0 (A θ))).toBlocks₁₂ := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕂) := TauCeti.normedAlgebraRatOfReal
  let Dk := coordMatrixDeriv A θ k
  have hd : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (A (Function.update θ k t)))
      (TauCeti.expFDeriv ℝ (A θ) Dk) (θ k) :=
    ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (A θ)).comp_hasDerivAt_of_eq (θ k)
      (hasDerivAt_matrix_fun fun a b ↦ (hA k a b).hasDerivAt)
      (congrArg A (Function.update_eq_self k θ).symm)).congr_deriv rfl
  have hL : coordMatrixDeriv (fun θ' ↦ NormedSpace.exp (A θ')) θ k =
      TauCeti.expFDeriv ℝ (A θ) Dk := by
    ext i j; simpa only [coordMatrixDeriv_apply, Function.comp_def, matrixEntryCLM_apply] using
      ((matrixEntryCLM (n := n) (𝕂 := 𝕂) i j).hasFDerivAt.comp_hasDerivAt (θ k) hd).deriv
  rw [hL, TauCeti.expFDeriv_apply, exp_fromBlocks_toBlocks₁₂]
  exact tsum_congr fun r ↦ TauCeti.expFDerivTerm_apply (𝕂 := ℝ) (A θ) Dk r

/-! #### Exponential Growth Bounds, Laplace Transform of `exp (x • B)`, and `(eq:exptrick)` -/

/-- Entrywise exponential growth bound on `[0, ∞)` for `exp (x • B)`:
`0 ≤ C` and `‖exp (x • B) i j‖ ≤ C * exp (M * x)` for all `x ≥ 0` and `i, j : n`. -/
def HasExpGrowthBound [Fintype n] [DecidableEq n] (B : Matrix n n 𝕂) (C M : ℝ) : Prop :=
  0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ∀ i j : n, ‖NormedSpace.exp (x • B) i j‖ ≤ C * Real.exp (M * x)

section GrowthBoundAPI

variable [Fintype n] [DecidableEq n]

theorem hasExpGrowthBound_def (B : Matrix n n 𝕂) (C M : ℝ) : HasExpGrowthBound B C M =
    (0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ∀ i j : n, ‖NormedSpace.exp (x • B) i j‖ ≤ C * Real.exp (M * x)) :=
  rfl
theorem hasExpGrowthBound_iff (B : Matrix n n 𝕂) (C M : ℝ) : HasExpGrowthBound B C M ↔
    0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → ∀ i j : n, ‖NormedSpace.exp (x • B) i j‖ ≤ C * Real.exp (M * x) :=
  Iff.rfl

/-- Every square matrix over `ℝ` or `ℂ` satisfies an exponential growth bound with `C = 1`
and `M = ‖B‖` in the `ℓ²` operator norm. -/
theorem exists_hasExpGrowthBound (B : Matrix n n 𝕂) : ∃ C M : ℝ, HasExpGrowthBound B C M := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕂) := TauCeti.normedAlgebraRatOfReal
  refine ⟨1, ‖B‖, zero_le_one, fun x hx i j ↦ ?_⟩; rw [one_mul]
  calc ‖NormedSpace.exp (x • B) i j‖
      ≤ ‖NormedSpace.exp (x • B)‖ := Matrix.norm_apply_le_l2_opNorm _ i j
    _ ≤ Real.exp ‖x • B‖ := TauCeti.norm_exp_le_exp_norm Matrix.l2_opNorm_one_le (x • B)
    _ ≤ Real.exp (‖B‖ * x) := Real.exp_le_exp.mpr <|
        (norm_smul_le x B).trans_eq (by rw [Real.norm_of_nonneg hx, mul_comm])

theorem HasExpGrowthBound.map_ofReal {B : Matrix n n ℝ} {C M : ℝ}
    (h : HasExpGrowthBound B C M) : HasExpGrowthBound (B.map Complex.ofRealHom) C M := by
  refine ⟨h.1, fun x hx i j ↦ ?_⟩
  let f : Matrix n n ℝ →A[ℝ] Matrix n n ℂ :=
    let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
    let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
    { (RingHom.mapMatrix Complex.ofRealHom : Matrix n n ℝ →+* Matrix n n ℂ) with
      commutes' := fun r ↦ by
        ext a b; by_cases hab : a = b <;>
          simp [hab, Algebra.algebraMap_eq_smul_one]
      cont := continuous_matrix fun a b ↦
        Complex.continuous_ofReal.comp (continuous_apply_apply a b) }
  have hexp : NormedSpace.exp (x • B.map Complex.ofRealHom) =
      (NormedSpace.exp (x • B)).map Complex.ofRealHom := by
    rw [show x • B.map Complex.ofRealHom = f (x • B) by ext a b; simp [f]]
    exact (NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f f.continuous (x • B) (by
      let : NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
      let : NormedAlgebra ℚ (Matrix n n ℝ) := TauCeti.normedAlgebraRatOfReal
      rw [Metric.mem_eball, expSeries_radius_eq_top]; exact edist_lt_top _ _)).symm
  rw [hexp, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.norm_real]; exact h.2 x hx i j

theorem HasExpGrowthBound.mono {B : Matrix n n 𝕂} {C C' M M' : ℝ}
    (h : HasExpGrowthBound B C M) (hC : C ≤ C') (hM : M ≤ M') : HasExpGrowthBound B C' M' :=
  ⟨h.1.trans hC, fun x hx i j ↦ (h.2 x hx i j).trans <| mul_le_mul hC
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM hx)) (Real.exp_pos _).le (h.1.trans hC)⟩

section
variable {B : Matrix n n 𝕂} {C M v : ℝ}

theorem HasExpGrowthBound.nonneg (h : HasExpGrowthBound B C M) : 0 ≤ C := h.1
theorem HasExpGrowthBound.entry_norm_le (h : HasExpGrowthBound B C M)
    {x : ℝ} (hx : 0 ≤ x) (i j : n) :
    ‖NormedSpace.exp (x • B) i j‖ ≤ C * Real.exp (M * x) := h.2 x hx i j

private lemma l2OpNorm_exp_le_of_growth (h : HasExpGrowthBound B C M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x →
      let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
      ‖NormedSpace.exp (x • B)‖ ≤ K * Real.exp (M * x) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  let K0 : ℝ := ∑ a : n, ∑ b : n, ‖Matrix.single a b (1 : 𝕂)‖
  refine ⟨K0 * C, mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    norm_nonneg _) h.1, fun x hx ↦ ?_⟩
  rw [matrix_eq_sum_smul_single (NormedSpace.exp (x • B))]
  calc ‖∑ a : n, ∑ b : n, NormedSpace.exp (x • B) a b • Matrix.single a b (1 : 𝕂)‖
      ≤ ∑ a : n, ∑ b : n, ‖NormedSpace.exp (x • B) a b • Matrix.single a b (1 : 𝕂)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
    _ ≤ ∑ a : n, ∑ b : n, (C * Real.exp (M * x)) * ‖Matrix.single a b (1 : 𝕂)‖ :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (h.2 x hx a b) (norm_nonneg _))
    _ = K0 * C * Real.exp (M * x) := by simp only [← Finset.mul_sum, K0]; ring

/-- Integrability on `(0, ∞)` of `x ↦ exp (-v * x) • exp (x • B)` (matrix-valued in `l2Op` and
entrywise) whenever `B` satisfies an exponential growth bound with rate `M < v`. -/
theorem HasExpGrowthBound.integrableOn_exp_neg_smul_exp_l2Op (h : HasExpGrowthBound B C M)
    (hv : M < v) : let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
    IntegrableOn (fun x : ℝ ↦ Real.exp (-v * x) • NormedSpace.exp (x • B)) (Set.Ioi 0) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕂) := TauCeti.normedAlgebraRatOfReal
  obtain ⟨K, _, hK⟩ := l2OpNorm_exp_le_of_growth h
  have hbig : (fun x : ℝ ↦ NormedSpace.exp (x • B)) =O[atTop] fun x : ℝ ↦ Real.exp (M * x) :=
    Asymptotics.IsBigO.of_bound K <| by
      filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
      simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using hK x hx
  exact (integrableOn_exp_neg_smul_of_isBigO_exp
    ((by fun_prop : Continuous fun x : ℝ ↦ NormedSpace.exp (x • B)).continuousOn.locallyIntegrableOn
      measurableSet_Ici) hbig hv).mono_set Ioi_subset_Ici_self

theorem HasExpGrowthBound.integrableOn_exp_neg_smul_exp (h : HasExpGrowthBound B C M)
    (hv : M < v) (i j : n) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-v * x) • NormedSpace.exp (x • B) i j) (Set.Ioi 0) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  rw [IntegrableOn]; simpa only [matrixEntryCLM_apply, Matrix.smul_apply] using
    (matrixEntryCLM (n := n) (𝕂 := 𝕂) i j).integrable_comp (h.integrableOn_exp_neg_smul_exp_l2Op hv)

private lemma hasDerivAt_exp_neg_smul_exp (B : Matrix n n 𝕂) (v x : ℝ) :
    let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
    HasDerivAt (fun t : ℝ ↦ Real.exp (-v * t) • NormedSpace.exp (t • B))
      ((Real.exp (-v * x) • NormedSpace.exp (x • B)) * (B - (v : 𝕂) • 1)) x := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕂) := TauCeti.normedAlgebraRatOfReal
  have hs : HasDerivAt (fun t : ℝ ↦ Real.exp (-v * t)) (-v * Real.exp (-v * x)) x := by
    simpa only [mul_one, mul_comm (-v) (Real.exp (-v * x))] using
      ((hasDerivAt_id' x).const_mul (-v)).exp
  refine (hs.smul (by simpa using hasDerivAt_exp_smul_const B x)).congr_deriv ?_
  rw [mul_sub, smul_mul_assoc, mul_smul_comm, mul_one]
  ext i j; simp [RCLike.real_smul_eq_coe_mul]; ring

private lemma tendsto_exp_neg_smul_exp_atTop (h : HasExpGrowthBound B C M) (hv : M < v) :
    let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
    Tendsto (fun x : ℝ ↦ Real.exp (-v * x) • NormedSpace.exp (x • B)) atTop (𝓝 0) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨K, _, hK⟩ := l2OpNorm_exp_le_of_growth h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (g := fun x : ℝ ↦ K * Real.exp ((M - v) * x))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    calc ‖Real.exp (-v * x) • NormedSpace.exp (x • B)‖
        = Real.exp (-v * x) * ‖NormedSpace.exp (x • B)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ Real.exp (-v * x) * (K * Real.exp (M * x)) :=
          mul_le_mul_of_nonneg_left (hK x hx) (Real.exp_pos _).le
      _ = K * Real.exp ((M - v) * x) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  · simpa only [mul_zero, Function.comp_def, id_eq] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hv)))

private lemma laplace_exp_smul_integral_eq (h : HasExpGrowthBound B C M) (hv : M < v) :
    let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
    let L := ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) • NormedSpace.exp (x • B)
    L * ((v : 𝕂) • (1 : Matrix n n 𝕂) - B) = 1 ∧ ((v : 𝕂) • (1 : Matrix n n 𝕂) - B) * L = 1 := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n 𝕂) := TauCeti.normedAlgebraRatOfReal
  let mulR := (ContinuousLinearMap.mul ℝ (Matrix n n 𝕂)).flip (B - (v : 𝕂) • 1)
  let mulL := ContinuousLinearMap.mul ℝ (Matrix n n 𝕂) (B - (v : 𝕂) • 1)
  have hGint := h.integrableOn_exp_neg_smul_exp_l2Op hv
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ ↦ hasDerivAt_exp_neg_smul_exp B v x) (mulR.integrable_comp hGint)
    (tendsto_exp_neg_smul_exp_atTop h hv)
  simp only [mul_zero, Real.exp_zero, zero_smul, NormedSpace.exp_zero, one_smul,
    zero_sub] at hFTC
  have hcomm (x : ℝ) : (Real.exp (-v * x) • NormedSpace.exp (x • B)) * (B - (v : 𝕂) • 1) =
      (B - (v : 𝕂) • 1) * (Real.exp (-v * x) • NormedSpace.exp (x • B)) := by
    have hBc := (hasDerivAt_exp_smul_const B x).unique (hasDerivAt_exp_smul_const' B x)
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      hBc, smul_comm (Real.exp (-v * x)) (v : 𝕂)]
  have hL_eq := (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hcomm x).trans
    (mulL.integral_comp_comm hGint)
  refine ⟨?_, ?_⟩
  · rw [← neg_sub B ((v : 𝕂) • 1), mul_neg]
    have hR_eq : mulR (∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) • NormedSpace.exp (x • B)) =
        ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-v * x) • NormedSpace.exp (x • B)) *
          (B - (v : 𝕂) • 1) :=
      (mulR.integral_comp_comm hGint).symm
    change -(mulR _) = 1; rw [hR_eq, hFTC, neg_neg]
  · rw [← neg_sub B ((v : 𝕂) • 1), neg_mul]; change -(mulL _) = 1
    rw [← hL_eq, hFTC, neg_neg]

/-- Invertibility of `v • 1 - B` under exponential growth bound `M < v`. -/
theorem HasExpGrowthBound.isUnit_smul_one_sub (h : HasExpGrowthBound B C M) (hv : M < v) :
    IsUnit ((v : 𝕂) • (1 : Matrix n n 𝕂) - B) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨hR, hL⟩ := laplace_exp_smul_integral_eq h hv; exact ⟨⟨(v : 𝕂) • 1 - B, _, hL, hR⟩, rfl⟩

theorem HasExpGrowthBound.isUnit_sub_smul_one (h : HasExpGrowthBound B C M) (hv : M < v) :
    IsUnit (B - (v : 𝕂) • (1 : Matrix n n 𝕂)) := by
  simpa only [neg_sub] using (h.isUnit_smul_one_sub hv).neg

theorem HasExpGrowthBound.laplace_exp_smul_l2Op (h : HasExpGrowthBound B C M) (hv : M < v) :
    let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) • NormedSpace.exp (x • B) =
      ((v : 𝕂) • (1 : Matrix n n 𝕂) - B)⁻¹ := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  exact (Matrix.inv_eq_left_inv (laplace_exp_smul_integral_eq h hv).1).symm

/-- Entrywise Laplace transform of `exp (x • B)` equals `(v • 1 - B)⁻¹`. -/
theorem HasExpGrowthBound.laplace_exp_smul_eq (h : HasExpGrowthBound B C M)
    (hv : M < v) (i j : n) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) • NormedSpace.exp (x • B) i j =
      ((v : 𝕂) • (1 : Matrix n n 𝕂) - B)⁻¹ i j := by
  let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
  simpa only [matrixEntryCLM_apply, Matrix.smul_apply, h.laplace_exp_smul_l2Op hv] using
    (matrixEntryCLM (n := n) (𝕂 := 𝕂) i j).integral_comp_comm
      (h.integrableOn_exp_neg_smul_exp_l2Op hv)

private lemma inv_neg_of_isUnit {M : Matrix n n 𝕂} (hu : IsUnit M) : (-M)⁻¹ = -M⁻¹ :=
  Matrix.inv_eq_right_inv (A := -M) (B := -M⁻¹) <| by
    rw [neg_mul_neg, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hu)]

theorem HasExpGrowthBound.laplace_exp_smul_eq_neg_inv (h : HasExpGrowthBound B C M)
    (hv : M < v) (i j : n) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) • NormedSpace.exp (x • B) i j =
      -((B - (v : 𝕂) • (1 : Matrix n n 𝕂))⁻¹ i j) := by
  rw [h.laplace_exp_smul_eq hv i j, ← Matrix.neg_apply,
    ← inv_neg_of_isUnit (h.isUnit_sub_smul_one hv), neg_sub]
end

private lemma convolution_Ioi_aux {f g : ℝ → 𝕂}
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn (fun x : ℝ ↦ ∫ u in Set.Ioc 0 x, f u * g (x - u)) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), (∫ u in Set.Ioc 0 x, f u * g (x - u)) =
        (∫ u in Set.Ioi (0 : ℝ), f u) * (∫ y in Set.Ioi (0 : ℝ), g y) := by
  let f0 : ℝ → 𝕂 := (Set.Ioi (0 : ℝ)).indicator f
  let g0 : ℝ → 𝕂 := (Set.Ioi (0 : ℝ)).indicator g
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun z ↦ (z.2, z.1 - z.2), invFun := fun z ↦ (z.1 + z.2, z.1),
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp,
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp,
      measurable_toFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd),
      measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_fst }
  have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) :=
    MeasureTheory.measurePreserving_prod_sub_swap volume volume
  have hcomp_int : Integrable (fun z : ℝ × ℝ ↦ f0 z.2 * g0 (z.1 - z.2)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (((integrable_indicator_iff measurableSet_Ioi).mpr hf).mul_prod
        ((integrable_indicator_iff measurableSet_Ioi).mpr hg))
  have h_all (x : ℝ) : (Set.Ioi (0 : ℝ)).indicator (fun x ↦ ∫ u in Set.Ioc 0 x, f u * g (x - u)) x =
      ∫ u : ℝ, f0 u * g0 (x - u) := by
    by_cases hx : 0 < x
    · have hfun : (fun u : ℝ ↦ f0 u * g0 (x - u)) =
          (Set.Ioo (0 : ℝ) x).indicator (fun u ↦ f u * g (x - u)) := by
        ext u; by_cases hu : u ∈ Set.Ioo (0 : ℝ) x
        · simp [f0, g0, hu, hu.1, sub_pos.mpr hu.2]
        · have : ¬ (0 < u ∧ 0 < x - u) := fun ⟨h1, h2⟩ ↦ hu ⟨h1, sub_pos.mp h2⟩
          simp [f0, g0, Set.indicator_apply, hu]; tauto
      rw [Set.indicator_of_mem hx, hfun, integral_indicator measurableSet_Ioo,
        integral_Ioc_eq_integral_Ioo]
    · have h0 : (fun u : ℝ ↦ f0 u * g0 (x - u)) = 0 := by
        ext u; by_cases hu : 0 < u
        · simp [g0, show ¬ (0 < x - u) by linarith]
        · simp [f0, hu]
      simp [hx, h0]
  refine ⟨hcomp_int.integral_prod_left.integrableOn.congr_fun (fun x hx ↦ by
    simpa [Set.indicator_of_mem hx] using (h_all x).symm) measurableSet_Ioi, ?_⟩
  rw [← integral_indicator measurableSet_Ioi, integral_congr_ae (ae_of_all _ h_all),
    ← integral_prod _ hcomp_int]
  exact (hmp.integral_comp' (fun p : ℝ × ℝ ↦ f0 p.1 * g0 p.2)).trans <| by
    rw [integral_prod_mul]; simp only [f0, g0, integral_indicator measurableSet_Ioi]

/-- Convolution integrability on `(0, ∞)`. -/
theorem integrableOn_convolution_Ioi {f g : ℝ → 𝕂}
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn (fun x : ℝ ↦ ∫ u in Set.Ioc 0 x, f u * g (x - u)) (Set.Ioi 0) :=
  (convolution_Ioi_aux hf hg).1

theorem integral_convolution_Ioi {f g : ℝ → 𝕂}
    (hf : IntegrableOn f (Set.Ioi 0)) (hg : IntegrableOn g (Set.Ioi 0)) :
    ∫ x in Set.Ioi (0 : ℝ), (∫ u in Set.Ioc 0 x, f u * g (x - u)) =
      (∫ u in Set.Ioi (0 : ℝ), f u) * (∫ y in Set.Ioi (0 : ℝ), g y) :=
  (convolution_Ioi_aux hf hg).2

/-- Laplace--derivative identity `(eq:exptrick)` for `HasParamDerivAt`:
`∫₀^∞ e^{-v x} ∂_θ exp (x • A θ) dx = (A θ - v • 1)⁻¹ * DA * (1 ⊗ₖ (A θ - v • 1)⁻¹)`. -/
theorem HasParamDerivAt.laplace_paramDeriv_exp_smul_eq [Fintype ι] [DecidableEq ι]
    {A : (ι → ℝ) → Matrix n n 𝕂} {θ : ι → ℝ} {DA : Matrix n (ι × n) 𝕂}
    (hA : HasParamDerivAt A DA θ) {C M v : ℝ}
    (hg : HasExpGrowthBound (A θ) C M) (hv : M < v) (i j : n) (k : ι) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ i (k, j)) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) •
          paramDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ i (k, j) =
        ((A θ - (v : 𝕂) • (1 : Matrix n n 𝕂))⁻¹ * DA *
          ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ - (v : 𝕂) • (1 : Matrix n n 𝕂))⁻¹)) i (k, j) := by
  let B := A θ
  let R := (B - (v : 𝕂) • (1 : Matrix n n 𝕂))⁻¹
  let gfn (a b : n) : ℝ → 𝕂 := fun x ↦ Real.exp (-v * x) • NormedSpace.exp (x • B) a b
  have hg_int (a b : n) := hg.integrableOn_exp_neg_smul_exp hv a b
  have hconv_int (a b : n) :=
    (integrableOn_convolution_Ioi (hg_int i a) (hg_int b j)).const_mul (DA a (k, b))
  have hsum_int : IntegrableOn (fun x : ℝ ↦
      ∑ a : n, ∑ b : n, DA a (k, b) * ∫ u in Set.Ioc 0 x, gfn i a u * gfn b j (x - u))
      (Set.Ioi 0) := integrable_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ hconv_int a b
  have hslice_eq : Set.EqOn (fun x : ℝ ↦ Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ i (k, j))
      (fun x : ℝ ↦ ∑ a : n, ∑ b : n,
        DA a (k, b) * ∫ u in Set.Ioc 0 x, gfn i a u * gfn b j (x - u)) (Set.Ioi 0) := by
    intro x hx
    have hduh := congrArg (fun M : Matrix n (ι × n) 𝕂 ↦ M i (k, j))
      (hA.exp_smul_of_nonneg hx.le).paramDeriv_eq
    have hexp_split (u : ℝ) : Real.exp (-v * x) = Real.exp (-v * u) * Real.exp (-v * (x - u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hint_ab (a b : n) :
        IntegrableOn (fun u : ℝ ↦ gfn i a u * gfn b j (x - u)) (Set.Ioc 0 x) := by
      let : NormedAlgebra ℝ (Matrix n n 𝕂) := Matrix.l2OpNormedAlgebraReal
      let : NormedAlgebra ℚ (Matrix n n 𝕂) := TauCeti.normedAlgebraRatOfReal
      exact ((by fun_prop : Continuous fun u : ℝ ↦
        gfn i a u * gfn b j (x - u)).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hintegrand : (fun u : ℝ ↦ Real.exp (-v * x) • (NormedSpace.exp (u • B) * DA *
          ((1 : Matrix ι ι 𝕂) ⊗ₖ NormedSpace.exp ((x - u) • B))) i (k, j)) =
        fun u : ℝ ↦ ∑ a : n, ∑ b : n, DA a (k, b) * (gfn i a u * gfn b j (x - u)) := by
      ext u; rw [RCLike.real_smul_eq_coe_mul (K := 𝕂), mul_one_kronecker_right_apply]
      simp only [B, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, RCLike.real_smul_eq_coe_mul,
        gfn, hexp_split u, RCLike.ofReal_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [Matrix.of_apply] at hduh ⊢
    rw [hduh, ← MeasureTheory.integral_smul, hintegrand, integral_finsetSum _ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hint_ab a b).const_mul (DA a (k, b))]
    exact Finset.sum_congr rfl fun a _ ↦
      (integral_finsetSum _ fun b _ ↦ (hint_ab a b).const_mul (DA a (k, b))).trans
        (Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _)
  refine ⟨hsum_int.congr_fun (fun x hx ↦ (hslice_eq hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hslice_eq, integral_finsetSum _ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ hconv_int a b]
  calc ∑ a : n, ∫ x in Set.Ioi (0 : ℝ), ∑ b : n,
          DA a (k, b) * ∫ u in Set.Ioc 0 x, gfn i a u * gfn b j (x - u)
      = ∑ a : n, ∑ b : n, DA a (k, b) * ((-(R i a)) * (-(R b j))) :=
          Finset.sum_congr rfl fun a _ ↦ (integral_finsetSum _ fun b _ ↦ hconv_int a b).trans <|
            Finset.sum_congr rfl fun b _ ↦ by
              rw [integral_const_mul, integral_convolution_Ioi (hg_int i a) (hg_int b j),
                hg.laplace_exp_smul_eq_neg_inv hv i a, hg.laplace_exp_smul_eq_neg_inv hv b j]
    _ = (R * DA * ((1 : Matrix ι ι 𝕂) ⊗ₖ R)) i (k, j) := by
          rw [mul_one_kronecker_right_apply]
          simp only [neg_mul_neg, Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem laplace_paramDeriv_exp_smul_eq [Fintype ι] [DecidableEq ι]
    {A : (ι → ℝ) → Matrix n n 𝕂} {θ : ι → ℝ} (hA : IsParamDiffAt A θ) {C M v : ℝ}
    (hg : HasExpGrowthBound (A θ) C M) (hv : M < v) (i j : n) (k : ι) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ i (k, j) =
      ((A θ - (v : 𝕂) • (1 : Matrix n n 𝕂))⁻¹ * paramDeriv A θ *
        ((1 : Matrix ι ι 𝕂) ⊗ₖ (A θ - (v : 𝕂) • (1 : Matrix n n 𝕂))⁻¹)) i (k, j) :=
  (hA.hasParamDerivAt.laplace_paramDeriv_exp_smul_eq hg hv i j k).2
/-- Resolvent-derivative form of the Laplace--derivative identity:
`∫₀^∞ e^{-v x} ∂_θ exp (x • A θ) dx = ∂_θ ((v • 1 - A)⁻¹)(θ)`. -/
theorem laplace_paramDeriv_exp_smul_eq_paramDeriv_inv [DecidableEq ι]
    {A : (ι → ℝ) → Matrix n n 𝕂} {θ : ι → ℝ} (hA : IsParamDiffAt A θ) {C M v : ℝ}
    (hg : HasExpGrowthBound (A θ) C M) (hv : M < v) (i j : n) (k : ι) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ i (k, j) =
      paramDeriv (fun θ' ↦ ((v : 𝕂) • (1 : Matrix n n 𝕂) - A θ')⁻¹) θ i (k, j) := by
  let B1 : (Unit → ℝ) → Matrix n n 𝕂 := fun s ↦ A (Function.update θ k (s ()))
  have hB1 : IsParamDiffAt B1 (fun _ ↦ θ k) := fun _ a b ↦ by
    simpa only [show (fun t : ℝ ↦ B1 (Function.update (fun _ ↦ θ k) () t) a b) =
      fun t : ℝ ↦ A (Function.update θ k t) a b by funext t; simp [B1]] using hA k a b
  have hg1 : HasExpGrowthBound (B1 (fun _ ↦ θ k)) C M := by
    simpa only [B1, Function.update_eq_self] using hg
  have hLHS : paramDeriv (fun θ' ↦ ((v : 𝕂) • (1 : Matrix n n 𝕂) - A θ')⁻¹) θ i (k, j) =
      paramDeriv (fun s ↦ ((v : 𝕂) • (1 : Matrix n n 𝕂) - B1 s)⁻¹) (fun _ ↦ θ k) i ((), j) := by
    rw [paramDeriv_apply, paramDeriv_apply]; congr 1
  have hR_eq : (fun x : ℝ ↦ Real.exp (-v * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ i (k, j)) =
      fun x : ℝ ↦ Real.exp (-v * x) •
        paramDeriv (fun s ↦ NormedSpace.exp (x • B1 s)) (fun _ ↦ θ k) i ((), j) := by
    funext x; rw [paramDeriv_apply, paramDeriv_apply]; congr 2
  have hinv : ((v : 𝕂) • (1 : Matrix n n 𝕂) - B1 (fun _ ↦ θ k))⁻¹ =
      -(B1 (fun _ ↦ θ k) - (v : 𝕂) • (1 : Matrix n n 𝕂))⁻¹ := by
    rw [← inv_neg_of_isUnit (hg1.isUnit_sub_smul_one hv), neg_sub]
  rw [hLHS, hR_eq, paramDeriv_inv_smul_one_sub (v : 𝕂) hB1 (hg1.isUnit_smul_one_sub hv), hinv,
    laplace_paramDeriv_exp_smul_eq hB1 hg1 hv i j (), mul_one_kronecker_right_apply,
    mul_one_kronecker_right_apply]
  simp only [Matrix.neg_apply, neg_mul, Matrix.mul_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
end GrowthBoundAPI
end ExponentialAndLaplace
/-! ### 6. Concrete `Fin 2` Witnesses and Sharpness Separations -/
section Witnesses

/-- Concrete `Fin 2` witness verifying `paramDeriv_mul` and showing strict necessity of the
right-Kronecker embedding `(1 ⊗ₖ B θ)` (both `B θ * DA` and `DA * (B θ ⊗ₖ 1)` fail). -/
theorem paramDeriv_mul_kronecker_sharpness_witness :
    let A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦ Matrix.diagonal θ
    let B : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.single 0 1 1
    let θ : Fin 2 → ℝ := ![1, 2]
    let DA := paramDeriv A θ
    paramDeriv (fun θ' ↦ A θ' * B θ') θ 0 (0, 1) = 1 ∧ (B θ * DA) 0 (0, 1) = 0 ∧
      (DA * (B θ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0 (0, 1) ≠ 1 := by
  intro A B θ DA
  have hmul : (fun θ' : Fin 2 → ℝ ↦ A θ' * B θ') =
      fun θ' ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then θ' 0 else 0 := by
    ext θ' i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  have hDA : ∀ a k b : Fin 2, DA a (k, b) = if a = k ∧ b = k then 1 else 0 := fun a k b ↦ by
    dsimp only [DA]; rw [paramDeriv_apply]; fin_cases a <;> fin_cases k <;> fin_cases b <;> simp [A]
  exact ⟨by rw [hmul, paramDeriv_apply]; simp, by simp [B, Matrix.mul_apply, hDA],
    by simp [B, Matrix.mul_apply, Matrix.kroneckerMap_apply, hDA]⟩

/-- Concrete non-diagonal `2 × 2` upper-triangular witness verifying `paramDeriv_inv`. -/
theorem paramDeriv_inv_fin_two_witness :
    let A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦ Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then θ 0 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then θ 1 else 0
    let θ : Fin 2 → ℝ := ![1, 2]
    IsUnit (A θ) ∧ paramDeriv (fun θ' ↦ (A θ')⁻¹) θ 0 (0, 0) = -1 ∧
      paramDeriv (fun θ' ↦ (A θ')⁻¹) θ 0 (0, 1) = (1 / 2 : ℝ) ∧
      paramDeriv (fun θ' ↦ (A θ')⁻¹) θ 0 (1, 1) = (1 / 4 : ℝ) ∧
      paramDeriv (fun θ' ↦ (A θ')⁻¹) θ 1 (1, 1) = (-1 / 4 : ℝ) := by
  intro A θ
  let invA : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -(1 / 2 : ℝ)], ![0, 1 / 2]]
  let ninvA : Matrix (Fin 2) (Fin 2) ℝ := ![![-1, 1 / 2], ![0, -(1 / 2 : ℝ)]]
  have hu : IsUnit (A θ) := (Matrix.isUnit_iff_isUnit_det (A θ)).mpr <| by
    rw [Matrix.det_fin_two]; simp [A, θ]
  have hA_diff : IsParamDiffAt A θ := fun k i j ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [A, differentiableAt_const]
  have hDA : paramDeriv A θ =
      Matrix.of fun a (kb : Fin 2 × Fin 2) ↦ if a = kb.1 ∧ kb.2 = kb.1 then 1 else 0 := by
    ext a ⟨k, b⟩; rw [paramDeriv_apply]; fin_cases a <;> fin_cases k <;> fin_cases b <;> simp [A]
  have hinv_eq : (A θ)⁻¹ = invA := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [A, invA, θ]
  have hninv_eq : -invA = ninvA := neg_eq_iff_add_eq_zero.mpr <| by
    ext i j; rw [Matrix.add_apply]; fin_cases i <;> fin_cases j <;> simp [invA, ninvA]
  rw [paramDeriv_inv hA_diff hu, hinv_eq, hninv_eq, hDA]
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [mul_one_kronecker_right_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ninvA, invA]
  all_goals norm_num

/-- Sharpness witness for `Matrix.colBlockShuffle`: on `ι = Fin 2`, sequential flattening of
`hcat (paramDeriv A₁ θ) (paramDeriv A₂ θ)` disagrees with the row-major flattening of
`paramDeriv (fun θ' ↦ hcat (A₁ θ') (A₂ θ')) θ` at column `1`. -/
theorem colBlockShuffle_sharpness_witness :
    let A₁ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ :=
      fun θ ↦ Matrix.of fun i _ ↦ if i = 0 then θ 0 else 0
    let A₂ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ :=
      fun θ ↦ Matrix.of fun i _ ↦ if i = 0 then θ 0 else θ 1
    let θ : Fin 2 → ℝ := ![0, 0]
    let seqIdx : Fin 4 → (Fin 2 × Fin 1) ⊕ (Fin 2 × Fin 1) :=
      ![Sum.inl (0, 0), Sum.inl (1, 0), Sum.inr (0, 0), Sum.inr (1, 0)]
    let shufIdx : Fin 4 → Fin 2 × (Fin 1 ⊕ Fin 1) :=
      ![(0, Sum.inl 0), (0, Sum.inr 0), (1, Sum.inl 0), (1, Sum.inr 0)]
    (fun j : Fin 4 ↦ paramDeriv (fun θ' ↦ hcat (A₁ θ') (A₂ θ')) θ 0 (shufIdx j)) ≠
      fun j : Fin 4 ↦ hcat (paramDeriv A₁ θ) (paramDeriv A₂ θ) 0 (seqIdx j) := by
  intro A₁ A₂ θ seqIdx shufIdx h
  have h1 := congrFun h 1
  simp only [shufIdx, seqIdx, Matrix.cons_val_one, Matrix.cons_val_zero, paramDeriv_apply,
    hcat_apply, Sum.elim_inr, Sum.elim_inl] at h1
  simp [A₁, A₂, θ] at h1

/-- Off-diagonal Laplace--derivative witness for `(eq:exptrick)` on `2 × 2` real matrices:
for `A θ = [[-1, θ 0], [θ 1, -2]]` at `θ = ![0, 0]` and `v = 1`, `HasExpGrowthBound (A θ) 1 (-1)`
holds and both off-diagonal Laplace integrals equal `1 / 6`. -/
theorem laplace_paramDeriv_exp_fin_two_witness :
    let A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun θ ↦ Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then θ 0
      else if i = 1 ∧ j = 0 then θ 1 else -2
    let θ : Fin 2 → ℝ := ![0, 0]
    HasExpGrowthBound (A θ) 1 (-1) ∧
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-1 * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ 0 (0, 1)) = (1 / 6 : ℝ) ∧
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-1 * x) •
        paramDeriv (fun θ' ↦ NormedSpace.exp (x • A θ')) θ 1 (1, 0)) = (1 / 6 : ℝ) := by
  intro A θ
  have hdiag : A θ = Matrix.diagonal ![-1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, θ]
  have hg : HasExpGrowthBound (A θ) 1 (-1) := by
    refine ⟨zero_le_one, fun x hx i j ↦ ?_⟩
    have hsmul : x • A θ = Matrix.diagonal ![-x, -2 * x] := by
      rw [hdiag, ← Matrix.diagonal_smul]; ext a b; fin_cases a <;> fin_cases b <;> simp; ring
    rw [hsmul, Matrix.exp_diagonal, Real.norm_eq_abs, one_mul]
    fin_cases i <;> fin_cases j
    · simp [← Real.exp_eq_exp_ℝ, abs_of_pos (Real.exp_pos _)]
    · simp [Real.exp_nonneg]
    · simp [Real.exp_nonneg]
    · simp [← Real.exp_eq_exp_ℝ, abs_of_pos (Real.exp_pos _)]; linarith
  have hdiff : IsParamDiffAt A θ := fun k i j ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [A, differentiableAt_const]
  have hDA : paramDeriv A θ = Matrix.of fun a (kb : Fin 2 × Fin 2) ↦
      if (a = 0 ∧ kb.1 = 0 ∧ kb.2 = 1) ∨ (a = 1 ∧ kb.1 = 1 ∧ kb.2 = 0) then 1 else 0 := by
    ext a ⟨k, b⟩; rw [paramDeriv_apply]; fin_cases a <;> fin_cases k <;> fin_cases b <;> simp [A]
  have hres : (A θ - ((1 : ℝ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      Matrix.diagonal ![-1 / 2, -1 / 3] := by
    rw [hdiag, one_smul]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp <;> norm_num
  have h01 := laplace_paramDeriv_exp_smul_eq hdiff hg (by norm_num : (-1 : ℝ) < 1) 0 1 0
  have h10 := laplace_paramDeriv_exp_smul_eq hdiff hg (by norm_num : (-1 : ℝ) < 1) 1 0 1
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h01 h10
  have hrhs01 : ((A θ - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * paramDeriv A θ *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
        (A θ - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹)) 0 (0, 1) = (1 / 6 : ℝ) := by
    rw [mul_one_kronecker_right_apply, hres, hDA]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply]; norm_num
  have hrhs10 : ((A θ - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * paramDeriv A θ *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
        (A θ - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹)) 1 (1, 0) = (1 / 6 : ℝ) := by
    rw [mul_one_kronecker_right_apply, hres, hDA]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply]; norm_num
  exact ⟨hg, h01.trans hrhs01, h10.trans hrhs10⟩
end Witnesses
end Matrix
