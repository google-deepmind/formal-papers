/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import PaperLib.Analysis.ODE.Wronskian
public import TauCeti.Analysis.Matrix.Normed

import PaperLib.Analysis.ODE.HamiltonianRiccati
import PaperLib.Analysis.ODE.OperatorRiccati
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.ODE.Gronwall

/-!
# Rectangular Matrix Riccati Equations and Radon's Lemma

Theory of rectangular matrix Riccati differential equations
`W'(t) = M₂₁(t) + M₂₂(t) W(t) - W(t) M₁₁(t) - W(t) M₁₂(t) W(t)` (over `ℝ`, and over any
`[RCLike 𝕜]` via `ODE.IsMatrixRiccatiSolOnOver`) and Radon's (1927) linearization correspondence
with `Q'(t) = M₁₁(t) Q(t) + M₁₂(t) P(t)`, `P'(t) = M₂₁(t) Q(t) + M₂₂(t) P(t)`:

0. **Entrywise and block matrix calculus**: `ODE.hasDerivWithinAt_matrix_iff`,
   `ODE.hasDerivAt_matrix_iff`, `ODE.hasDerivWithinAt_matrix_mul`, `ODE.hasDerivAt_matrix_mul`,
   `ODE.hasDerivWithinAt_fromRows_iff`, `ODE.hasDerivAt_fromRows_iff`,
   `ODE.hasDerivWithinAt_fromBlocks_iff`, `ODE.continuousOn_matrix_iff`,
   `ODE.continuousOn_matrix_mul`, `ODE.continuousOn_fromBlocks`.
1. **Matrix Riccati and Radon linear predicates**: `ODE.riccatiRHS`,
   `ODE.IsMatrixRiccatiSolOnOver`, `ODE.IsMatrixRiccatiSolOn`, `ODE.IsMatrixRiccatiSol`,
   `ODE.IsRadonLinearSolOn`, `ODE.IsRadonLinearSol`, `_def`/`_iff`/`.mono`/`.congr`/
   `.continuousOn`/`.continuous` APIs, block matrix equivalence with
   `Y'(t) = Matrix.fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * Y t` via `Matrix.fromRows`,
   and compact-interval linear uniqueness.
2. **Radon's Lemma**: forward lift `W(t) = P(t) Q(t)⁻¹` on any `S ⊆ ℝ` with `det (Q t) ≠ 0`,
   compatibility along linear trajectories (`ODE.mul_eq_of_isRadonLinearSolOn`), converse lifting
   on `[a, b]` and on arbitrary order-connected intervals `J ⊆ ℝ` with arbitrary invertible
   `Q₀` (`ODE.exists_isRadonLinearSolOn_of_isMatrixRiccatiSolOn_init`), propagator construction
   `ODE.radonFundamental`, equivalence, and uniqueness.
3. **Vector specialization (`n = Fin 1`)**: `ODE.IsVectorRiccatiSolOn`, `ODE.IsVectorRiccatiSol`,
   two-component specialization, and forward/converse Radon theorems for `w(t) = q(t)⁻¹ • p(t)`.
4. **Positive and sharpness witnesses**: `1 × 1` tangent solution lifted from `(cos, sin)` on
   `[0, π / 4]`, `2 × 1` vector witness `(cos t, ![sin t, cos t - 1])`, and blowup at `t = π / 2`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `ODE.riccatiRHS`, `ODE.IsMatrixRiccatiSolOnOver`, `ODE.IsMatrixRiccatiSolOn`,
  `ODE.IsMatrixRiccatiSol`, `ODE.IsRadonLinearSolOn`, `ODE.IsRadonLinearSol`,
  `ODE.isRadonLinearSolOn_iff_fromRows`,
  `ODE.hasDerivWithinAt_fromBlocks_mul_iff_isRadonLinearSolOn`,
  `ODE.eqOn_Icc_of_isRadonLinearSolOn`.
* `ODE.hasDerivWithinAt_mul_inv_of_radon`, `ODE.isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn`,
  `ODE.isMatrixRiccatiSol_mul_inv_of_isRadonLinearSol`, `ODE.mul_eq_of_isRadonLinearSolOn`,
  `ODE.exists_isRadonLinearSolOn_Icc_of_isMatrixRiccatiSolOn`,
  `ODE.exists_isRadonLinearSolOn_of_isMatrixRiccatiSolOn_init`,
  `ODE.isMatrixRiccatiSolOn_Icc_iff_exists_isRadonLinearSolOn`,
  `ODE.isMatrixRiccatiSolOn_iff_exists_isRadonLinearSolOn`, `ODE.radonFundamental`,
  `ODE.isMatrixRiccatiSolOn_radonFundamental`, `ODE.eqOn_Icc_of_isMatrixRiccatiSolOn`.
* `ODE.IsVectorRiccatiSolOn`, `ODE.IsVectorRiccatiSol`,
  `ODE.isVectorRiccatiSolOn_iff_matrixRiccatiSolOn`, `ODE.isVectorRiccatiSolOn_fin_two_iff`,
  `ODE.isVectorRiccatiSolOn_smul_inv_of_linear`, `ODE.exists_linear_of_isVectorRiccatiSolOn`.
* `ODE.tanRiccatiMatrix`, `ODE.radonCosMatrix`, `ODE.radonSinMatrix`,
  `ODE.radonCosSin_isRadonLinearSol`, `ODE.tanRiccatiMatrix_isMatrixRiccatiSolOn`,
  `ODE.radonVecTwoM12`--`ODE.radonVecTwoW`, `ODE.radonVecTwo_isVectorRiccatiSolOn`,
  `ODE.radonCosMatrix_pi_div_two_det`, `ODE.tendsto_radonSin_mul_radonCos_inv_pi_div_two`,
  `ODE.not_exists_isMatrixRiccatiSolOn_tan_Icc_pi_div_two`.

## References

* Olga S. Rozanova, *Criterion of singularity formation for radial solutions of the pressureless
  Euler-Poisson equations in exceptional dimension*, arXiv:2408.13794 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Operator

namespace ODE

/-! ### 0. Entrywise Matrix Calculus Helpers -/

section MatrixHelpers

private lemma hasDerivWithinAt_univ_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] {f : ℝ → F} {f' : F} {t : ℝ} :
    HasDerivWithinAt f f' Set.univ t ↔ HasDerivAt f f' t := by
  simp only [HasDerivWithinAt, HasDerivAt, nhdsWithin_univ]

private lemma hasDerivWithinAt_matrix_toLinfty {m n : Type*} [Fintype m] [Fintype n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt X X' S t) :
    @HasDerivWithinAt ℝ _ (Matrix m n ℝ) Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule _ _ X X' S t := h

private lemma hasDerivWithinAt_matrix_ofLinfty {m n : Type*} [Fintype m] [Fintype n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {S : Set ℝ} {t : ℝ}
    (h : @HasDerivWithinAt ℝ _ (Matrix m n ℝ) Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule _ _ X X' S t) : HasDerivWithinAt X X' S t := h

private noncomputable def evalMatrixCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun A ↦ by
      change |A i j| ≤ 1 * ‖A‖; rw [one_mul, ← Real.norm_eq_abs]
      exact Matrix.norm_apply_le_linfty_opNorm A i j)

/-- Equivalence between `HasDerivWithinAt` on a real matrix path and entrywise
`HasDerivWithinAt` across all `(i, j)`. -/
theorem hasDerivWithinAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' S t ↔ ∀ i j, HasDerivWithinAt (fun s ↦ X s i j) (X' i j) S t := by
  have : Fintype m := Fintype.ofFinite m; have : Fintype n := Fintype.ofFinite n
  classical
  refine ⟨fun h i j ↦ (evalMatrixCLM i j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hd : HasDerivWithinAt (fun s ↦ ∑ i, ∑ j, X s i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℝ)) S t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℝ))
  have hsum : ∀ M : Matrix m n ℝ, (∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ)) = M := fun M ↦ by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using (Matrix.matrix_eq_sum_single M).symm
  simpa only [hsum] using hd

/-- Equivalence between `HasDerivAt` on a real matrix path and entrywise `HasDerivAt`. -/
theorem hasDerivAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt X X' t ↔ ∀ i j, HasDerivAt (fun s ↦ X s i j) (X' i j) t :=
  ⟨fun h i j ↦ hasDerivWithinAt_univ_tvs.1
    ((hasDerivWithinAt_matrix_iff.1 (hasDerivWithinAt_univ_tvs.2 h)) i j),
   fun h ↦ hasDerivWithinAt_univ_tvs.1
    (hasDerivWithinAt_matrix_iff.2 fun i j ↦ hasDerivWithinAt_univ_tvs.2 (h i j))⟩

/-- Product rule for `HasDerivWithinAt` of matrix multiplication. -/
theorem hasDerivWithinAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ} {A' : Matrix l m ℝ} {B' : Matrix m n ℝ}
    {S : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A A' S t) (hB : HasDerivWithinAt B B' S t) :
    HasDerivWithinAt (fun s ↦ A s * B s) (A' * B t + A t * B') S t := by
  rw [hasDerivWithinAt_matrix_iff]; intro i j
  have hsum : HasDerivWithinAt (fun s ↦ ∑ k : m, A s i k * B s k j)
      (∑ k : m, (A' i k * B t k j + A t i k * B' k j)) S t :=
    HasDerivWithinAt.fun_sum fun k _ ↦
      (hasDerivWithinAt_matrix_iff.1 hA i k).mul (hasDerivWithinAt_matrix_iff.1 hB k j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

/-- Product rule for `HasDerivAt` of matrix multiplication. -/
theorem hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ} {A' : Matrix l m ℝ} {B' : Matrix m n ℝ}
    {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t :=
  hasDerivWithinAt_univ_tvs.1
    (hasDerivWithinAt_matrix_mul (hasDerivWithinAt_univ_tvs.2 hA)
      (hasDerivWithinAt_univ_tvs.2 hB))

/-- Characterization of `HasDerivWithinAt` for a vertically stacked block matrix
`Matrix.fromRows (A₁ s) (A₂ s)`. -/
theorem hasDerivWithinAt_fromRows_iff {m₁ m₂ n : Type*} [Finite m₁] [Finite m₂] [Finite n]
    {A₁ : ℝ → Matrix m₁ n ℝ} {A₂ : ℝ → Matrix m₂ n ℝ} {A₁' : Matrix m₁ n ℝ}
    {A₂' : Matrix m₂ n ℝ} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun s ↦ Matrix.fromRows (A₁ s) (A₂ s)) (Matrix.fromRows A₁' A₂') S t ↔
      HasDerivWithinAt A₁ A₁' S t ∧ HasDerivWithinAt A₂ A₂' S t := by
  simp only [hasDerivWithinAt_matrix_iff, Sum.forall, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr]

/-- Characterization of `HasDerivAt` for a vertically stacked block matrix
`Matrix.fromRows (A₁ s) (A₂ s)`. -/
theorem hasDerivAt_fromRows_iff {m₁ m₂ n : Type*} [Finite m₁] [Finite m₂] [Finite n]
    {A₁ : ℝ → Matrix m₁ n ℝ} {A₂ : ℝ → Matrix m₂ n ℝ} {A₁' : Matrix m₁ n ℝ}
    {A₂' : Matrix m₂ n ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ Matrix.fromRows (A₁ s) (A₂ s)) (Matrix.fromRows A₁' A₂') t ↔
      HasDerivAt A₁ A₁' t ∧ HasDerivAt A₂ A₂' t := by
  simp only [hasDerivAt_matrix_iff, Sum.forall, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr]

/-- Characterization of `HasDerivWithinAt` for a `2 × 2` block matrix
`Matrix.fromBlocks (A s) (B s) (C s) (D s)`. -/
theorem hasDerivWithinAt_fromBlocks_iff {n m l k : Type*}
    [Finite n] [Finite m] [Finite l] [Finite k]
    {A : ℝ → Matrix n l ℝ} {B : ℝ → Matrix n k ℝ}
    {C : ℝ → Matrix m l ℝ} {D : ℝ → Matrix m k ℝ}
    {A' : Matrix n l ℝ} {B' : Matrix n k ℝ} {C' : Matrix m l ℝ} {D' : Matrix m k ℝ}
    {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun s ↦ Matrix.fromBlocks (A s) (B s) (C s) (D s))
        (Matrix.fromBlocks A' B' C' D') S t ↔
      HasDerivWithinAt A A' S t ∧ HasDerivWithinAt B B' S t ∧
        HasDerivWithinAt C C' S t ∧ HasDerivWithinAt D D' S t := by
  simp only [hasDerivWithinAt_matrix_iff, Sum.forall, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ (h1 i).1 j, fun i j ↦ (h1 i).2 j,
      fun i j ↦ (h2 i).1 j, fun i j ↦ (h2 i).2 j⟩,
    fun ⟨hA, hB, hC, hD⟩ ↦ ⟨fun i ↦ ⟨hA i, hB i⟩, fun i ↦ ⟨hC i, hD i⟩⟩⟩

/-- Equivalence between `ContinuousOn` for a real matrix path and entrywise `ContinuousOn`. -/
theorem continuousOn_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℝ} {S : Set ℝ} :
    ContinuousOn A S ↔ ∀ i j, ContinuousOn (fun t ↦ A t i j) S := by
  have : Fintype m := Fintype.ofFinite m; have : Fintype n := Fintype.ofFinite n
  classical
  refine ⟨fun h i j ↦ (evalMatrixCLM i j).continuous.comp_continuousOn h, fun h ↦ ?_⟩
  have hsum : ∀ M : Matrix m n ℝ, (∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ)) = M := fun M ↦ by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using (Matrix.matrix_eq_sum_single M).symm
  have hc : ContinuousOn (fun t ↦ ∑ i, ∑ j, A t i j • Matrix.single i j (1 : ℝ)) S :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦ (h i j).smul continuousOn_const
  simpa only [hsum] using hc

/-- Continuity on `S` of a matrix product `t ↦ A t * B t`. -/
theorem continuousOn_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ} {S : Set ℝ}
    (hA : ContinuousOn A S) (hB : ContinuousOn B S) : ContinuousOn (fun t ↦ A t * B t) S :=
  continuousOn_matrix_iff.2 fun i j ↦ continuousOn_finsetSum Finset.univ fun k _ ↦
    (continuousOn_matrix_iff.1 hA i k).mul (continuousOn_matrix_iff.1 hB k j)

/-- Continuity on `S` of a `2 × 2` block matrix path from continuity of its four blocks. -/
theorem continuousOn_fromBlocks {m₁ m₂ n₁ n₂ : Type*}
    [Finite m₁] [Finite m₂] [Finite n₁] [Finite n₂]
    {A : ℝ → Matrix m₁ n₁ ℝ} {B : ℝ → Matrix m₁ n₂ ℝ}
    {C : ℝ → Matrix m₂ n₁ ℝ} {D : ℝ → Matrix m₂ n₂ ℝ} {S : Set ℝ}
    (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (hC : ContinuousOn C S) (hD : ContinuousOn D S) :
    ContinuousOn (fun t ↦ Matrix.fromBlocks (A t) (B t) (C t) (D t)) S := by
  rw [continuousOn_matrix_iff]; rintro (i | i) (j | j)
  · exact continuousOn_matrix_iff.1 hA i j
  · exact continuousOn_matrix_iff.1 hB i j
  · exact continuousOn_matrix_iff.1 hC i j
  · exact continuousOn_matrix_iff.1 hD i j

private lemma inv_fin_one_matrix {a : ℝ} (ha : a ≠ 0) :
    (Matrix.of fun (_ _ : Fin 1) ↦ a)⁻¹ = Matrix.of fun (_ _ : Fin 1) ↦ a⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ ha]

end MatrixHelpers

/-! ### 1. Rectangular Matrix Riccati Equations -/

section MatrixRiccatiDefs

section RCLikeDefs

variable {𝕜 m n : Type*} [Fintype m] [Fintype n]

/-- Right-hand side of the non-symmetric rectangular `m × n` matrix Riccati ODE
`W'(t) = M₂₁(t) + M₂₂(t) * W(t) - W(t) * M₁₁(t) - W(t) * M₁₂(t) * W(t)`. -/
@[expose] def riccatiRHS [Ring 𝕜] (M₁₁ : ℝ → Matrix n n 𝕜) (M₁₂ : ℝ → Matrix n m 𝕜)
    (M₂₁ : ℝ → Matrix m n 𝕜) (M₂₂ : ℝ → Matrix m m 𝕜) (t : ℝ) (W : Matrix m n 𝕜) :
    Matrix m n 𝕜 :=
  M₂₁ t + M₂₂ t * W - W * M₁₁ t - W * M₁₂ t * W

/-- Definitional unfolding of `ODE.riccatiRHS`. -/
theorem riccatiRHS_def [Ring 𝕜] (M₁₁ : ℝ → Matrix n n 𝕜) (M₁₂ : ℝ → Matrix n m 𝕜)
    (M₂₁ : ℝ → Matrix m n 𝕜) (M₂₂ : ℝ → Matrix m m 𝕜) :
    riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ =
      fun t W ↦ M₂₁ t + M₂₂ t * W - W * M₁₁ t - W * M₁₂ t * W := rfl

@[simp, grind =]
theorem riccatiRHS_apply [Ring 𝕜] (M₁₁ : ℝ → Matrix n n 𝕜) (M₁₂ : ℝ → Matrix n m 𝕜)
    (M₂₁ : ℝ → Matrix m n 𝕜) (M₂₂ : ℝ → Matrix m m 𝕜) (t : ℝ) (W : Matrix m n 𝕜) :
    riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t W =
      M₂₁ t + M₂₂ t * W - W * M₁₁ t - W * M₁₂ t * W := rfl

/-- Classical `HasDerivWithinAt` rectangular matrix Riccati solution predicate on `S : Set ℝ`
over any scalar field `𝕜` (`[RCLike 𝕜]`). -/
@[expose] def IsMatrixRiccatiSolOnOver [RCLike 𝕜] (M₁₁ : ℝ → Matrix n n 𝕜)
    (M₁₂ : ℝ → Matrix n m 𝕜) (M₂₁ : ℝ → Matrix m n 𝕜) (M₂₂ : ℝ → Matrix m m 𝕜)
    (W : ℝ → Matrix m n 𝕜) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt W (M₂₁ t + M₂₂ t * W t - W t * M₁₁ t - W t * M₁₂ t * W t) S t

/-- Definitional unfolding of `ODE.IsMatrixRiccatiSolOnOver`. -/
theorem isMatrixRiccatiSolOnOver_def [RCLike 𝕜] (M₁₁ : ℝ → Matrix n n 𝕜)
    (M₁₂ : ℝ → Matrix n m 𝕜) (M₂₁ : ℝ → Matrix m n 𝕜) (M₂₂ : ℝ → Matrix m m 𝕜)
    (W : ℝ → Matrix m n 𝕜) (S : Set ℝ) :
    IsMatrixRiccatiSolOnOver M₁₁ M₁₂ M₂₁ M₂₂ W S = (∀ t ∈ S, HasDerivWithinAt W
      (M₂₁ t + M₂₂ t * W t - W t * M₁₁ t - W t * M₁₂ t * W t) S t) := rfl

@[grind =]
theorem isMatrixRiccatiSolOnOver_iff [RCLike 𝕜] {M₁₁ : ℝ → Matrix n n 𝕜}
    {M₁₂ : ℝ → Matrix n m 𝕜} {M₂₁ : ℝ → Matrix m n 𝕜} {M₂₂ : ℝ → Matrix m m 𝕜}
    {W : ℝ → Matrix m n 𝕜} {S : Set ℝ} :
    IsMatrixRiccatiSolOnOver M₁₁ M₁₂ M₂₁ M₂₂ W S ↔
      ∀ t ∈ S, HasDerivWithinAt W (M₂₁ t + M₂₂ t * W t - W t * M₁₁ t - W t * M₁₂ t * W t) S t :=
  Iff.rfl

/-- Subset monotonicity for `ODE.IsMatrixRiccatiSolOnOver`. -/
theorem IsMatrixRiccatiSolOnOver.mono [RCLike 𝕜] {M₁₁ : ℝ → Matrix n n 𝕜}
    {M₁₂ : ℝ → Matrix n m 𝕜} {M₂₁ : ℝ → Matrix m n 𝕜} {M₂₂ : ℝ → Matrix m m 𝕜}
    {W : ℝ → Matrix m n 𝕜} {S T : Set ℝ}
    (hW : IsMatrixRiccatiSolOnOver M₁₁ M₁₂ M₂₁ M₂₂ W T) (hST : S ⊆ T) :
    IsMatrixRiccatiSolOnOver M₁₁ M₁₂ M₂₁ M₂₂ W S := fun t ht ↦ (hW t (hST ht)).mono hST

/-- Continuity on `S` of any `ODE.IsMatrixRiccatiSolOnOver` solution. -/
theorem IsMatrixRiccatiSolOnOver.continuousOn [RCLike 𝕜] {M₁₁ : ℝ → Matrix n n 𝕜}
    {M₁₂ : ℝ → Matrix n m 𝕜} {M₂₁ : ℝ → Matrix m n 𝕜} {M₂₂ : ℝ → Matrix m m 𝕜}
    {W : ℝ → Matrix m n 𝕜} {S : Set ℝ}
    (hW : IsMatrixRiccatiSolOnOver M₁₁ M₁₂ M₂₁ M₂₂ W S) :
    ContinuousOn W S := fun t ht ↦ (hW t ht).continuousWithinAt

end RCLikeDefs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A matrix-valued function `W : ℝ → Matrix m n ℝ` solves the rectangular matrix Riccati ODE
`W'(t) = M₂₁ t + M₂₂ t * W t - W t * M₁₁ t - W t * M₁₂ t * W t` on `S : Set ℝ`. -/
@[expose] def IsMatrixRiccatiSolOn (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) (W : ℝ → Matrix m n ℝ) (S : Set ℝ) : Prop :=
  IsMatrixRiccatiSolOnOver M₁₁ M₁₂ M₂₁ M₂₂ W S

/-- Global rectangular matrix Riccati ODE solution on `ℝ`. -/
@[expose] def IsMatrixRiccatiSol (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) (W : ℝ → Matrix m n ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt W (M₂₁ t + M₂₂ t * W t - W t * M₁₁ t - W t * M₁₂ t * W t) t

section
variable {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
  {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ} {W : ℝ → Matrix m n ℝ} {S T : Set ℝ}

theorem isMatrixRiccatiSolOn_def (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) (W : ℝ → Matrix m n ℝ) (S : Set ℝ) :
    IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W S = (∀ t ∈ S, HasDerivWithinAt W
      (M₂₁ t + M₂₂ t * W t - W t * M₁₁ t - W t * M₁₂ t * W t) S t) := rfl

@[grind =] theorem isMatrixRiccatiSolOn_iff : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W S ↔
    ∀ t ∈ S, HasDerivWithinAt W (M₂₁ t + M₂₂ t * W t - W t * M₁₁ t - W t * M₁₂ t * W t) S t :=
  Iff.rfl

theorem isMatrixRiccatiSol_def (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) (W : ℝ → Matrix m n ℝ) :
    IsMatrixRiccatiSol M₁₁ M₁₂ M₂₁ M₂₂ W = (∀ t : ℝ, HasDerivAt W
      (M₂₁ t + M₂₂ t * W t - W t * M₁₁ t - W t * M₁₂ t * W t) t) := rfl

@[grind =] theorem isMatrixRiccatiSol_iff : IsMatrixRiccatiSol M₁₁ M₁₂ M₂₁ M₂₂ W ↔
    ∀ t : ℝ, HasDerivAt W (M₂₁ t + M₂₂ t * W t - W t * M₁₁ t - W t * M₁₂ t * W t) t := Iff.rfl

@[simp] theorem isMatrixRiccatiSolOn_univ :
    IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W Set.univ ↔ IsMatrixRiccatiSol M₁₁ M₁₂ M₂₁ M₂₂ W :=
  ⟨fun h t ↦ hasDerivWithinAt_univ_tvs.1 (h t (mem_univ t)),
   fun h t _ ↦ hasDerivWithinAt_univ_tvs.2 (h t)⟩

@[simp] theorem isMatrixRiccatiSolOn_empty (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) (W : ℝ → Matrix m n ℝ) :
    IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W ∅ := by simp [isMatrixRiccatiSolOn_iff]

theorem IsMatrixRiccatiSol.isMatrixRiccatiSolOn (hW : IsMatrixRiccatiSol M₁₁ M₁₂ M₂₁ M₂₂ W)
    (S : Set ℝ) : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W S := fun t _ ↦ (hW t).hasDerivWithinAt

/-- Subset monotonicity for `ODE.IsMatrixRiccatiSolOn`. -/
theorem IsMatrixRiccatiSolOn.mono (hW : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W T)
    (hST : S ⊆ T) : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W S := fun t ht ↦ (hW t (hST ht)).mono hST

/-- Congruence of `ODE.IsMatrixRiccatiSolOn` under pointwise equality on `S`. -/
theorem IsMatrixRiccatiSolOn.congr {N₁₁ : ℝ → Matrix n n ℝ} {N₁₂ : ℝ → Matrix n m ℝ}
    {N₂₁ : ℝ → Matrix m n ℝ} {N₂₂ : ℝ → Matrix m m ℝ} {V : ℝ → Matrix m n ℝ}
    (hW : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W S) (h₁₁ : EqOn M₁₁ N₁₁ S)
    (h₁₂ : EqOn M₁₂ N₁₂ S) (h₂₁ : EqOn M₂₁ N₂₁ S) (h₂₂ : EqOn M₂₂ N₂₂ S) (hWV : EqOn W V S) :
    IsMatrixRiccatiSolOn N₁₁ N₁₂ N₂₁ N₂₂ V S := fun t ht ↦
  ((hW t ht).congr hWV.symm (hWV ht).symm).congr_deriv <| by
    rw [h₁₁ ht, h₁₂ ht, h₂₁ ht, h₂₂ ht, hWV ht]

/-- Every matrix Riccati solution on `S` is continuous on `S`. -/
theorem IsMatrixRiccatiSolOn.continuousOn (hW : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W S) :
    ContinuousOn W S := fun t ht ↦ (hW t ht).continuousWithinAt

/-- Every global matrix Riccati solution is continuous on `ℝ`. -/
theorem IsMatrixRiccatiSol.continuous (hW : IsMatrixRiccatiSol M₁₁ M₁₂ M₂₁ M₂₂ W) :
    Continuous W := continuous_iff_continuousAt.mpr fun t ↦ (hW t).continuousAt
end

end MatrixRiccatiDefs

/-! ### 2. Homogeneous Block Linear Radon System and Block Equivalence -/

section RadonLinearDefs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A pair `(Q, P)` solves the associated homogeneous Radon linear system on `S : Set ℝ` if
`Q'(t) = M₁₁ t * Q t + M₁₂ t * P t` and `P'(t) = M₂₁ t * Q t + M₂₂ t * P t` within `S`. -/
@[expose] def IsRadonLinearSolOn (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, HasDerivWithinAt Q (M₁₁ t * Q t + M₁₂ t * P t) S t) ∧
    (∀ t ∈ S, HasDerivWithinAt P (M₂₁ t * Q t + M₂₂ t * P t) S t)

/-- Global homogeneous Radon linear system on `ℝ`. -/
@[expose] def IsRadonLinearSol (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt Q (M₁₁ t * Q t + M₁₂ t * P t) t) ∧
    (∀ t : ℝ, HasDerivAt P (M₂₁ t * Q t + M₂₂ t * P t) t)

section
variable {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
  {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
  {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {S T : Set ℝ}

theorem isRadonLinearSolOn_def (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ) (S : Set ℝ) :
    IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S =
      ((∀ t ∈ S, HasDerivWithinAt Q (M₁₁ t * Q t + M₁₂ t * P t) S t) ∧
        (∀ t ∈ S, HasDerivWithinAt P (M₂₁ t * Q t + M₂₂ t * P t) S t)) := rfl

@[grind =] theorem isRadonLinearSolOn_iff : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S ↔
    (∀ t ∈ S, HasDerivWithinAt Q (M₁₁ t * Q t + M₁₂ t * P t) S t) ∧
      (∀ t ∈ S, HasDerivWithinAt P (M₂₁ t * Q t + M₂₂ t * P t) S t) := Iff.rfl

theorem isRadonLinearSol_def (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ) :
    IsRadonLinearSol M₁₁ M₁₂ M₂₁ M₂₂ Q P =
      ((∀ t : ℝ, HasDerivAt Q (M₁₁ t * Q t + M₁₂ t * P t) t) ∧
        (∀ t : ℝ, HasDerivAt P (M₂₁ t * Q t + M₂₂ t * P t) t)) := rfl

@[grind =] theorem isRadonLinearSol_iff : IsRadonLinearSol M₁₁ M₁₂ M₂₁ M₂₂ Q P ↔
    (∀ t : ℝ, HasDerivAt Q (M₁₁ t * Q t + M₁₂ t * P t) t) ∧
      (∀ t : ℝ, HasDerivAt P (M₂₁ t * Q t + M₂₂ t * P t) t) := Iff.rfl

@[simp] theorem isRadonLinearSolOn_univ :
    IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P Set.univ ↔ IsRadonLinearSol M₁₁ M₁₂ M₂₁ M₂₂ Q P :=
  ⟨fun h ↦ ⟨fun t ↦ hasDerivWithinAt_univ_tvs.1 (h.1 t (mem_univ t)),
      fun t ↦ hasDerivWithinAt_univ_tvs.1 (h.2 t (mem_univ t))⟩,
   fun h ↦ ⟨fun t _ ↦ hasDerivWithinAt_univ_tvs.2 (h.1 t),
      fun t _ ↦ hasDerivWithinAt_univ_tvs.2 (h.2 t)⟩⟩

@[simp] theorem isRadonLinearSolOn_empty (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) (Q : ℝ → Matrix n n ℝ)
    (P : ℝ → Matrix m n ℝ) : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P ∅ := by
  simp [isRadonLinearSolOn_iff]

theorem IsRadonLinearSol.isRadonLinearSolOn (hQP : IsRadonLinearSol M₁₁ M₁₂ M₂₁ M₂₂ Q P)
    (S : Set ℝ) : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S :=
  ⟨fun t _ ↦ (hQP.1 t).hasDerivWithinAt, fun t _ ↦ (hQP.2 t).hasDerivWithinAt⟩

/-- Subset monotonicity for `ODE.IsRadonLinearSolOn`. -/
theorem IsRadonLinearSolOn.mono (hQP : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P T)
    (hST : S ⊆ T) : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S :=
  ⟨fun t ht ↦ (hQP.1 t (hST ht)).mono hST, fun t ht ↦ (hQP.2 t (hST ht)).mono hST⟩

/-- Congruence of `ODE.IsRadonLinearSolOn` under pointwise equality on `S`. -/
theorem IsRadonLinearSolOn.congr {N₁₁ : ℝ → Matrix n n ℝ} {N₁₂ : ℝ → Matrix n m ℝ}
    {N₂₁ : ℝ → Matrix m n ℝ} {N₂₂ : ℝ → Matrix m m ℝ}
    {Q₂ : ℝ → Matrix n n ℝ} {P₂ : ℝ → Matrix m n ℝ}
    (hQP : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S) (h₁₁ : EqOn M₁₁ N₁₁ S)
    (h₁₂ : EqOn M₁₂ N₁₂ S) (h₂₁ : EqOn M₂₁ N₂₁ S) (h₂₂ : EqOn M₂₂ N₂₂ S)
    (hQ : EqOn Q Q₂ S) (hP : EqOn P P₂ S) : IsRadonLinearSolOn N₁₁ N₁₂ N₂₁ N₂₂ Q₂ P₂ S :=
  ⟨fun t ht ↦ ((hQP.1 t ht).congr hQ.symm (hQ ht).symm).congr_deriv <| by
      rw [h₁₁ ht, h₁₂ ht, hQ ht, hP ht],
   fun t ht ↦ ((hQP.2 t ht).congr hP.symm (hP ht).symm).congr_deriv <| by
      rw [h₂₁ ht, h₂₂ ht, hQ ht, hP ht]⟩

theorem IsRadonLinearSolOn.continuousOn (hQP : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S) :
    ContinuousOn Q S ∧ ContinuousOn P S :=
  ⟨fun t ht ↦ (hQP.1 t ht).continuousWithinAt, fun t ht ↦ (hQP.2 t ht).continuousWithinAt⟩

theorem IsRadonLinearSol.continuous (hQP : IsRadonLinearSol M₁₁ M₁₂ M₂₁ M₂₂ Q P) :
    Continuous Q ∧ Continuous P :=
  ⟨continuous_iff_continuousAt.mpr fun t ↦ (hQP.1 t).continuousAt,
   continuous_iff_continuousAt.mpr fun t ↦ (hQP.2 t).continuousAt⟩

theorem isRadonLinearSolOn_zero (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) (S : Set ℝ) :
    IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ 0 0 S := by
  refine ⟨fun t _ ↦ hasDerivWithinAt_matrix_iff.2 fun _ _ ↦ ?_,
    fun t _ ↦ hasDerivWithinAt_matrix_iff.2 fun _ _ ↦ ?_⟩ <;>
    simpa only [Pi.zero_apply, Matrix.zero_apply, Matrix.mul_zero, add_zero] using
      hasDerivWithinAt_const t S (0 : ℝ)

theorem IsRadonLinearSolOn.add {Q₂ : ℝ → Matrix n n ℝ} {P₂ : ℝ → Matrix m n ℝ}
    (h₁ : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S)
    (h₂ : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q₂ P₂ S) :
    IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ (Q + Q₂) (P + P₂) S :=
  ⟨fun t ht ↦ ((h₁.1 t ht).add (h₂.1 t ht)).congr_deriv
      (by simp only [Pi.add_apply, Matrix.mul_add]; abel),
   fun t ht ↦ ((h₁.2 t ht).add (h₂.2 t ht)).congr_deriv
      (by simp only [Pi.add_apply, Matrix.mul_add]; abel)⟩

theorem IsRadonLinearSolOn.mul_const (hQP : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S)
    (C : Matrix n n ℝ) : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ Q t * C) (fun t ↦ P t * C) S :=
  ⟨fun t ht ↦ (hasDerivWithinAt_matrix_mul (hQP.1 t ht) (hasDerivWithinAt_const t S C)).congr_deriv
      (by simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_assoc]),
   fun t ht ↦ (hasDerivWithinAt_matrix_mul (hQP.2 t ht) (hasDerivWithinAt_const t S C)).congr_deriv
      (by simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_assoc])⟩

/-- **Block matrix equivalence for `ODE.IsRadonLinearSolOn`**: `(Q, P)` solves the Radon linear
system on `S` iff `Y(t) = Matrix.fromRows (Q t) (P t)` solves
`Y'(t) = Matrix.fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * Y(t)` within `S`. -/
theorem isRadonLinearSolOn_iff_fromRows : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S ↔
    ∀ t ∈ S, HasDerivWithinAt (fun s ↦ Matrix.fromRows (Q s) (P s))
      (Matrix.fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * Matrix.fromRows (Q t) (P t)) S t := by
  simp_rw [Matrix.fromBlocks_mul_fromRows, hasDerivWithinAt_fromRows_iff, forall_and,
    isRadonLinearSolOn_iff]

/-- **Global block matrix equivalence for `ODE.IsRadonLinearSol`**. -/
theorem isRadonLinearSol_iff_fromRows : IsRadonLinearSol M₁₁ M₁₂ M₂₁ M₂₂ Q P ↔
    ∀ t : ℝ, HasDerivAt (fun s ↦ Matrix.fromRows (Q s) (P s))
      (Matrix.fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * Matrix.fromRows (Q t) (P t)) t := by
  simp_rw [Matrix.fromBlocks_mul_fromRows, hasDerivAt_fromRows_iff, forall_and,
    isRadonLinearSol_iff]

/-- Equivalence between `Y'(t) = Matrix.fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * Y(t)` on `S`
and `ODE.IsRadonLinearSolOn` for `(Y.toRows₁, Y.toRows₂)`. -/
theorem hasDerivWithinAt_fromBlocks_mul_iff_isRadonLinearSolOn {Y : ℝ → Matrix (n ⊕ m) n ℝ} :
    (∀ t ∈ S, HasDerivWithinAt Y (Matrix.fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * Y t) S t) ↔
      IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ (Y t).toRows₁) (fun t ↦ (Y t).toRows₂) S := by
  rw [isRadonLinearSolOn_iff_fromRows]; simp only [Matrix.fromRows_toRows]

/-- Global equivalence between `Y'(t) = Matrix.fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * Y(t)`
and `ODE.IsRadonLinearSol` for `(Y.toRows₁, Y.toRows₂)`. -/
theorem hasDerivAt_fromBlocks_mul_iff_isRadonLinearSol {Y : ℝ → Matrix (n ⊕ m) n ℝ} :
    (∀ t : ℝ, HasDerivAt Y (Matrix.fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * Y t) t) ↔
      IsRadonLinearSol M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ (Y t).toRows₁) (fun t ↦ (Y t).toRows₂) := by
  rw [isRadonLinearSol_iff_fromRows]; simp only [Matrix.fromRows_toRows]
end
end RadonLinearDefs

section LinearIccUniqueness

private noncomputable def matrixMulBilinCLM (l m n : Type*) [Fintype l] [Fintype m] [Fintype n] :
    Matrix l m ℝ →L[ℝ] Matrix m n ℝ →L[ℝ] Matrix l n ℝ :=
  ({ add_left := fun _ _ _ ↦ Matrix.add_mul _ _ _, smul_left := fun _ _ _ ↦ Matrix.smul_mul _ _ _
     add_right := fun _ _ _ ↦ Matrix.mul_add _ _ _, smul_right := fun _ _ _ ↦ Matrix.mul_smul _ _ _
     bound := ⟨1, zero_lt_one, fun A X ↦ by
       rw [one_mul]; exact Matrix.linfty_opNorm_mul A X⟩ } :
    IsBoundedBilinearMap ℝ fun p : Matrix l m ℝ × Matrix m n ℝ ↦ p.1 * p.2).toContinuousLinearMap

private lemma eqOn_Icc_of_hasDerivWithinAt_matrix_mul_left {l m : Type*}
    [Fintype l] [Finite m] {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {A : ℝ → Matrix l l ℝ} (hA : ContinuousOn A (Icc a b)) {Y₁ Y₂ : ℝ → Matrix l m ℝ}
    (hY₁ : ∀ t ∈ Icc a b, HasDerivWithinAt Y₁ (A t * Y₁ t) (Icc a b) t)
    (hY₂ : ∀ t ∈ Icc a b, HasDerivWithinAt Y₂ (A t * Y₂ t) (Icc a b) t)
    (h0 : Y₁ t₀ = Y₂ t₀) : EqOn Y₁ Y₂ (Icc a b) := by
  have : Fintype m := Fintype.ofFinite m
  have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
  have hR : EqOn Y₁ Y₂ (Icc t₀ b) :=
    eqOn_Icc_of_hasDerivWithinAt_linear (f := 0)
      ((matrixMulBilinCLM l l m).continuous.comp_continuousOn (hA.mono hsub))
      (fun t ht ↦ hasDerivWithinAt_matrix_toLinfty <| ((hY₁ t (hsub ht)).mono hsub).congr_deriv
        (by simp only [Function.comp_apply, Pi.zero_apply, add_zero]; rfl))
      (fun t ht ↦ hasDerivWithinAt_matrix_toLinfty <| ((hY₂ t (hsub ht)).mono hsub).congr_deriv
        (by simp only [Function.comp_apply, Pi.zero_apply, add_zero]; rfl))
      h0
  have hL : EqOn Y₁ Y₂ (Icc a t₀) := by
    have hmaps : MapsTo Neg.neg (Icc (-t₀) (-a)) (Icc a b) :=
      fun s hs ↦ ⟨le_neg.mp hs.2, (neg_le.mp hs.1).trans ht₀.2⟩
    have hAL : ContinuousOn (fun s ↦ matrixMulBilinCLM l l m (-A (-s))) (Icc (-t₀) (-a)) :=
      (matrixMulBilinCLM l l m).continuous.comp_continuousOn
        ((hA.comp (t := Icc a b) continuous_neg.continuousOn hmaps).neg)
    have hrev {Y : ℝ → Matrix l m ℝ}
        (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y (A t * Y t) (Icc a b) t) :
        ∀ s ∈ Icc (-t₀) (-a), HasDerivWithinAt (fun u ↦ Y (-u))
          (matrixMulBilinCLM l l m (-A (-s)) (Y (-s)) + 0) (Icc (-t₀) (-a)) s := fun s hs ↦ by
      have hd := (hY (-s) (hmaps hs)).scomp s (hasDerivAt_id s).neg.hasDerivWithinAt hmaps
      refine hasDerivWithinAt_matrix_toLinfty <| hd.congr_deriv ?_
      change (-1 : ℝ) • (A (-s) * Y (-s)) = -A (-s) * Y (-s) + 0
      simp only [neg_smul, one_smul, Matrix.neg_mul, add_zero]
    have heq := eqOn_Icc_of_hasDerivWithinAt_linear hAL (hrev hY₁) (hrev hY₂)
      (by simpa only [neg_neg] using h0)
    intro t ht; simpa only [neg_neg] using heq ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  intro t ht; rcases le_total t t₀ with hle | hge
  · exact hL ⟨ht.1, hle⟩
  · exact hR ⟨hge, ht.2⟩

/-- **Uniqueness for the Radon linear system on compact intervals**: if `M₁₁, M₁₂, M₂₁, M₂₂` are
continuous on `[a, b]` and `(Q₁, P₁)`, `(Q₂, P₂)` both solve `ODE.IsRadonLinearSolOn` on
`[a, b]` with `Q₁ t₀ = Q₂ t₀` and `P₁ t₀ = P₂ t₀` at some `t₀ ∈ [a, b]`, then `Q₁ = Q₂` and
`P₁ = P₂` on `[a, b]`. -/
theorem eqOn_Icc_of_isRadonLinearSolOn {m n : Type*} [Fintype m] [Fintype n] {a b t₀ : ℝ}
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q₁ Q₂ : ℝ → Matrix n n ℝ} {P₁ P₂ : ℝ → Matrix m n ℝ}
    (hM₁₁ : ContinuousOn M₁₁ (Icc a b)) (hM₁₂ : ContinuousOn M₁₂ (Icc a b))
    (hM₂₁ : ContinuousOn M₂₁ (Icc a b)) (hM₂₂ : ContinuousOn M₂₂ (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (h₁ : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q₁ P₁ (Icc a b))
    (h₂ : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q₂ P₂ (Icc a b))
    (hQ₀ : Q₁ t₀ = Q₂ t₀) (hP₀ : P₁ t₀ = P₂ t₀) :
    EqOn Q₁ Q₂ (Icc a b) ∧ EqOn P₁ P₂ (Icc a b) := by
  have heq := eqOn_Icc_of_hasDerivWithinAt_matrix_mul_left ht₀
    (continuousOn_fromBlocks hM₁₁ hM₁₂ hM₂₁ hM₂₂)
    (isRadonLinearSolOn_iff_fromRows.1 h₁) (isRadonLinearSolOn_iff_fromRows.1 h₂)
    (by simp only [hQ₀, hP₀])
  exact ⟨fun t ht ↦ by simpa only [Matrix.toRows₁_fromRows] using congrArg Matrix.toRows₁ (heq ht),
    fun t ht ↦ by simpa only [Matrix.toRows₂_fromRows] using congrArg Matrix.toRows₂ (heq ht)⟩

end LinearIccUniqueness

/-! ### 3. Radon's Lemma (Forward, Converse, Equivalence, and Uniqueness) -/

section RadonLemma

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
  {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
  {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
  {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ}

/-- **Pointwise forward Radon derivative**: if `(Q, P)` satisfies the Radon linear derivatives at
`t` within `S` and `(Q t).det ≠ 0`, then `W s := P s * (Q s)⁻¹` satisfies the matrix Riccati
derivative at `t` within `S`. -/
theorem hasDerivWithinAt_mul_inv_of_radon {S : Set ℝ} {t : ℝ}
    (hQ : HasDerivWithinAt Q (M₁₁ t * Q t + M₁₂ t * P t) S t)
    (hP : HasDerivWithinAt P (M₂₁ t * Q t + M₂₂ t * P t) S t) (hdet : (Q t).det ≠ 0) :
    HasDerivWithinAt (fun s ↦ P s * (Q s)⁻¹)
      (M₂₁ t + M₂₂ t * (P t * (Q t)⁻¹) - (P t * (Q t)⁻¹) * M₁₁ t -
        (P t * (Q t)⁻¹) * M₁₂ t * (P t * (Q t)⁻¹)) S t := by
  have hQunit : IsUnit (Q t) := (Matrix.isUnit_iff_isUnit_det (Q t)).2 (isUnit_iff_ne_zero.2 hdet)
  refine (hasDerivWithinAt_matrix_mul hP (Matrix.hasDerivWithinAt_inv hQ hQunit)).congr_deriv ?_
  have hQQ : Q t * (Q t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  calc (M₂₁ t * Q t + M₂₂ t * P t) * (Q t)⁻¹ +
          P t * (-(Q t)⁻¹ * (M₁₁ t * Q t + M₁₂ t * P t) * (Q t)⁻¹)
      = M₂₁ t * (Q t * (Q t)⁻¹) + M₂₂ t * (P t * (Q t)⁻¹) -
          (P t * (Q t)⁻¹) * M₁₁ t * (Q t * (Q t)⁻¹) -
          (P t * (Q t)⁻¹) * M₁₂ t * (P t * (Q t)⁻¹) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
            Matrix.mul_assoc]; abel
    _ = M₂₁ t + M₂₂ t * (P t * (Q t)⁻¹) - (P t * (Q t)⁻¹) * M₁₁ t -
          (P t * (Q t)⁻¹) * M₁₂ t * (P t * (Q t)⁻¹) := by rw [hQQ, Matrix.mul_one, Matrix.mul_one]

/-- **Forward Radon Lemma on `S ⊆ ℝ`**: if `(Q, P)` solves `ODE.IsRadonLinearSolOn` on `S` and
`(Q t).det ≠ 0` for all `t ∈ S`, then `W t := P t * (Q t)⁻¹` solves `ODE.IsMatrixRiccatiSolOn`
on `S`. -/
theorem isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn {S : Set ℝ}
    (hQP : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S) (hdet : ∀ t ∈ S, (Q t).det ≠ 0) :
    IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) S :=
  fun t ht ↦ hasDerivWithinAt_mul_inv_of_radon (hQP.1 t ht) (hQP.2 t ht) (hdet t ht)

/-- **Global Forward Radon Lemma on `ℝ`**. -/
theorem isMatrixRiccatiSol_mul_inv_of_isRadonLinearSol (hQP : IsRadonLinearSol M₁₁ M₁₂ M₂₁ M₂₂ Q P)
    (hdet : ∀ t : ℝ, (Q t).det ≠ 0) :
    IsMatrixRiccatiSol M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) := by
  rw [← isMatrixRiccatiSolOn_univ]
  exact isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn
    (hQP.isRadonLinearSolOn Set.univ) (fun t _ ↦ hdet t)

/-- **Forward Radon Lemma with initial data**: if `(Q, P)` solves `ODE.IsRadonLinearSolOn` on `S`
with `(Q t).det ≠ 0` on `S`, `Q t₀ = 1`, and `P t₀ = W₀`, then `W t := P t * (Q t)⁻¹` solves
`ODE.IsMatrixRiccatiSolOn` on `S` and satisfies `W t₀ = W₀`. -/
theorem isMatrixRiccatiSolOn_mul_inv_and_eq_of_isRadonLinearSolOn {S : Set ℝ} {t₀ : ℝ}
    {W₀ : Matrix m n ℝ} (hQP : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P S)
    (hdet : ∀ t ∈ S, (Q t).det ≠ 0) (hQ₀ : Q t₀ = 1) (hP₀ : P t₀ = W₀) :
    IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) S ∧ P t₀ * (Q t₀)⁻¹ = W₀ :=
  ⟨isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn hQP hdet, by
    rw [hQ₀, hP₀, inv_one, Matrix.mul_one]⟩

/-- **Converse Radon Lemma on compact intervals `[a, b]`**: if `M₁₁, M₁₂` are continuous on
`Icc a b`, `t₀ ∈ Icc a b`, and `W` solves `ODE.IsMatrixRiccatiSolOn` on `Icc a b` with
`W t₀ = W₀`, then there exist `Q : ℝ → Matrix n n ℝ` and `P : ℝ → Matrix m n ℝ` solving
`ODE.IsRadonLinearSolOn` on `Icc a b` with `Q t₀ = 1`, `P t₀ = W₀`,
`∀ t ∈ Icc a b, (Q t).det ≠ 0`, and `∀ t ∈ Icc a b, W t = P t * (Q t)⁻¹`. -/
theorem exists_isRadonLinearSolOn_Icc_of_isMatrixRiccatiSolOn {a b t₀ : ℝ}
    {W : ℝ → Matrix m n ℝ} {W₀ : Matrix m n ℝ}
    (hM₁₁ : ContinuousOn M₁₁ (Icc a b)) (hM₁₂ : ContinuousOn M₁₂ (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (hW : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W (Icc a b))
    (hW₀ : W t₀ = W₀) :
    ∃ (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ),
      IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P (Icc a b) ∧ Q t₀ = 1 ∧ P t₀ = W₀ ∧
      (∀ t ∈ Icc a b, (Q t).det ≠ 0) ∧ ∀ t ∈ Icc a b, W t = P t * (Q t)⁻¹ := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  let A : ℝ → Matrix n n ℝ := fun t ↦ M₁₁ t + M₁₂ t * W t
  have hA_cont : ContinuousOn A (Icc a b) := hM₁₁.add (continuousOn_matrix_mul hM₁₂ hW.continuousOn)
  obtain ⟨Q₁, hQ₁a, hQ₁d_raw, -⟩ := exists_hasDerivWithinAt_linear_Icc hab
    ((matrixMulBilinCLM n n n).continuous.comp_continuousOn hA_cont)
    (continuousOn_const (c := (0 : Matrix n n ℝ))) 1
  have hQ₁d : ∀ t ∈ Icc a b, HasDerivWithinAt Q₁ (A t * Q₁ t) (Icc a b) t := fun t ht ↦
    (hasDerivWithinAt_matrix_ofLinfty (hQ₁d_raw t ht)).congr_deriv
      (by simp only [Function.comp_apply, add_zero]; rfl)
  have hQ₁_det : ∀ t ∈ Icc a b, (Q₁ t).det ≠ 0 := fun t ht ↦
    (Matrix.det_ne_zero_iff_of_hasDerivWithinAt_mul_left Set.ordConnected_Icc hA_cont
      hQ₁d ⟨le_rfl, hab⟩ ht).2 (by simp [hQ₁a])
  have hQ₁t₀_det : (Q₁ t₀).det ≠ 0 := hQ₁_det t₀ ht₀
  let Q : ℝ → Matrix n n ℝ := fun t ↦ Q₁ t * (Q₁ t₀)⁻¹
  let P : ℝ → Matrix m n ℝ := fun t ↦ W t * Q t
  have hQt₀ : Q t₀ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hQ₁t₀_det)
  have hQ_det : ∀ t ∈ Icc a b, (Q t).det ≠ 0 := fun t ht ↦ by
    rw [Matrix.det_mul]
    exact mul_ne_zero (hQ₁_det t ht)
      (isUnit_iff_ne_zero.1 ((Q₁ t₀).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.2 hQ₁t₀_det)))
  have hQ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt Q (M₁₁ t * Q t + M₁₂ t * P t) (Icc a b) t :=
    fun t ht ↦ (hasDerivWithinAt_matrix_mul (hQ₁d t ht)
      (hasDerivWithinAt_const t (Icc a b) (Q₁ t₀)⁻¹)).congr_deriv
      (by simp only [A, P, Q, Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_assoc])
  have hP_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt P (M₂₁ t * Q t + M₂₂ t * P t) (Icc a b) t :=
    fun t ht ↦ (hasDerivWithinAt_matrix_mul (hW t ht) (hQ_deriv t ht)).congr_deriv
      (by simp only [P, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel)
  refine ⟨Q, P, ⟨hQ_deriv, hP_deriv⟩, hQt₀, by simp only [P, hQt₀, Matrix.mul_one, hW₀],
    hQ_det, fun t ht ↦ ?_⟩
  simp only [P, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hQ_det t ht)),
    Matrix.mul_one]

/-- **Radon's Lemma (compact-interval equivalence)**: for continuous `M₁₁, M₁₂` on `[a, b]` and
`t₀ ∈ [a, b]`, `W` solves `ODE.IsMatrixRiccatiSolOn` on `[a, b]` with `W t₀ = W₀` iff there exists
a Radon linear solution `(Q, P)` on `[a, b]` with `Q t₀ = 1`, `P t₀ = W₀`, `(Q t).det ≠ 0`, and
`W t = P t * (Q t)⁻¹` on `[a, b]`. -/
theorem isMatrixRiccatiSolOn_Icc_iff_exists_isRadonLinearSolOn {a b t₀ : ℝ}
    {W : ℝ → Matrix m n ℝ} {W₀ : Matrix m n ℝ}
    (hM₁₁ : ContinuousOn M₁₁ (Icc a b)) (hM₁₂ : ContinuousOn M₁₂ (Icc a b)) (ht₀ : t₀ ∈ Icc a b) :
    (IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W (Icc a b) ∧ W t₀ = W₀) ↔
      ∃ (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ),
        IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P (Icc a b) ∧ Q t₀ = 1 ∧ P t₀ = W₀ ∧
        (∀ t ∈ Icc a b, (Q t).det ≠ 0) ∧ ∀ t ∈ Icc a b, W t = P t * (Q t)⁻¹ := by
  refine ⟨fun ⟨hW, hW₀⟩ ↦
    exists_isRadonLinearSolOn_Icc_of_isMatrixRiccatiSolOn hM₁₁ hM₁₂ ht₀ hW hW₀, ?_⟩
  rintro ⟨Q, P, hQP, hQt₀, hPt₀, hdet, hEq⟩
  refine ⟨(isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn hQP hdet).congr
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun t ht ↦ (hEq t ht).symm), ?_⟩
  rw [hEq t₀ ht₀, hQt₀, hPt₀, inv_one, Matrix.mul_one]

end RadonLemma

section OrdConnectedRadon

private lemma continuousOn_norm_matrix {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {S : Set ℝ} (hA : ContinuousOn A S) :
    ContinuousOn (fun s ↦ ‖A s‖) S :=
  hA.norm

private lemma hasDerivWithinAt_linearPropagator_matrix {k : Type*} [Fintype k] [DecidableEq k]
    {B : ℝ → Matrix k k ℝ} (hB : Continuous B) (t t₀ : ℝ) (S : Set ℝ) :
    HasDerivWithinAt (fun s ↦ TauCeti.linearPropagator B s t₀)
      (B t * TauCeti.linearPropagator B t t₀) S t := by
  exact hasDerivWithinAt_matrix_ofLinfty
    (@TauCeti.hasDerivAt_linearPropagator_left (Matrix k k ℝ) Matrix.linftyOpNormedRing
      Matrix.linftyOpNormedAlgebra _ B
      (by convert hB; exact Matrix.linftyOpTopologicalSpace_eq k k ℝ) t t₀).hasDerivWithinAt

private lemma linearPropagator_self_matrix {k : Type*} [Fintype k] [DecidableEq k]
    {B : ℝ → Matrix k k ℝ} (hB : Continuous B) (t₀ : ℝ) :
    TauCeti.linearPropagator B t₀ t₀ = 1 :=
  @TauCeti.linearPropagator_self (Matrix k k ℝ) Matrix.linftyOpNormedRing
    Matrix.linftyOpNormedAlgebra _ B
    (by convert hB; exact Matrix.linftyOpTopologicalSpace_eq k k ℝ) t₀

/-- **Compatibility along any Radon linear trajectory**: on an order-connected interval `J ⊆ ℝ`
containing `t₀`, if `W` solves `ODE.IsMatrixRiccatiSolOn` on `J`, `(Q, P)` solves
`ODE.IsRadonLinearSolOn` on `J`, `M₁₂` and `M₂₂` are continuous on `J`, and `P t₀ = W t₀ * Q t₀`,
then `P t = W t * Q t` for all `t ∈ J`. -/
theorem mul_eq_of_isRadonLinearSolOn {m n : Type*} [Fintype m] [Fintype n]
    {J : Set ℝ} (hJ : J.OrdConnected)
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (hM₁₂ : ContinuousOn M₁₂ J) (hM₂₂ : ContinuousOn M₂₂ J)
    (hW : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J)
    (hQP : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J)
    (hinit : P t₀ = W t₀ * Q t₀) :
    ∀ t ∈ J, P t = W t * Q t := by
  intro t ht
  set a : ℝ := min t₀ t
  set b : ℝ := max t₀ t
  have ha : a ∈ J := by rcases le_total t₀ t with h | h <;> simp [a, h, ht₀, ht]
  have hb : b ∈ J := by rcases le_total t₀ t with h | h <;> simp [b, h, ht₀, ht]
  have hsub : Icc a b ⊆ J := hJ.out ha hb
  let Z : ℝ → Matrix m n ℝ := fun s ↦ P s - W s * Q s
  let B : ℝ → Matrix m m ℝ := fun s ↦ M₂₂ s - W s * M₁₂ s
  obtain ⟨hQ_all, hP_all⟩ := isRadonLinearSolOn_iff.mp hQP
  have hZ_deriv : ∀ s ∈ Icc a b,
      @HasDerivWithinAt ℝ _ (Matrix m n ℝ) Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
        Matrix.linftyOpNormedSpace.toModule _ _ Z (B s * Z s) (Icc a b) s := by
    intro s hs
    have hsJ : s ∈ J := hsub hs
    have hsubd := ((hP_all s hsJ).mono hsub).sub
      (hasDerivWithinAt_matrix_mul ((hW s hsJ).mono hsub) ((hQ_all s hsJ).mono hsub))
    refine hasDerivWithinAt_matrix_toLinfty (hsubd.congr_deriv ?_)
    simp only [B, Z, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have hB_cont : ContinuousOn B (Icc a b) :=
    (hM₂₂.mono hsub).sub (continuousOn_matrix_mul (hW.continuousOn.mono hsub) (hM₁₂.mono hsub))
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (continuousOn_norm_matrix hB_cont)
  have hbound : ∀ s ∈ Icc a b, ‖B s * Z s‖ ≤ K * ‖Z s‖ := fun s hs ↦
    (Matrix.linfty_opNorm_mul (B s) (Z s)).trans
      (mul_le_mul_of_nonneg_right (hK (mem_image_of_mem _ hs)) (norm_nonneg _))
  have hZ0 : Z t₀ = 0 := sub_eq_zero.mpr hinit
  have ht_Icc : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have ht₀_Icc : t₀ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  exact sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hZ_deriv hbound ht₀_Icc hZ0 t ht_Icc)

private noncomputable def propIcc {k : Type*} [Fintype k] [DecidableEq k]
    (A : ℝ → Matrix k k ℝ) (a b : ℝ) (hab : a ≤ b) (t₀ : ℝ) (Q₀ : Matrix k k ℝ) (t : ℝ) :
    Matrix k k ℝ :=
  TauCeti.linearPropagator (fun s ↦ A (Set.projIcc a b hab s)) t t₀ * Q₀

private theorem continuous_projIcc_comp {E : Type*} [TopologicalSpace E] {A : ℝ → E}
    {J : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J) (hA : ContinuousOn A J) :
    Continuous (fun s ↦ A ((Set.projIcc a b hab s : ℝ))) :=
  (hA.mono hsub).comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    fun _ ↦ Subtype.coe_prop _

private theorem hasDerivWithinAt_propIcc {k : Type*} [Fintype k] [DecidableEq k]
    {A : ℝ → Matrix k k ℝ} {J : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J)
    (hA : ContinuousOn A J) (t₀ : ℝ) (Q₀ : Matrix k k ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (propIcc A a b hab t₀ Q₀) (A t * propIcc A a b hab t₀ Q₀ t)
      (Icc a b) t := by
  have hprop := hasDerivWithinAt_linearPropagator_matrix
    (continuous_projIcc_comp hab hsub hA) t t₀ (Icc a b)
  have hd := hasDerivWithinAt_matrix_mul hprop (hasDerivWithinAt_const t (Icc a b) Q₀)
  rw [Set.projIcc_of_mem hab ht, Matrix.mul_zero, add_zero, Matrix.mul_assoc] at hd
  exact hd

private theorem propIcc_congr {k : Type*} [Fintype k] [DecidableEq k]
    {A : ℝ → Matrix k k ℝ} {J : Set ℝ} {a₁ b₁ a₂ b₂ t₀ t : ℝ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (hsub₁ : Icc a₁ b₁ ⊆ J) (hsub₂ : Icc a₂ b₂ ⊆ J)
    (hsub₁₂ : Icc a₁ b₁ ⊆ Icc a₂ b₂) (hA : ContinuousOn A J) (Q₀ : Matrix k k ℝ)
    (ht₀ : t₀ ∈ Icc a₁ b₁) (ht : t ∈ Icc a₁ b₁) :
    propIcc A a₁ b₁ h₁ t₀ Q₀ t = propIcc A a₂ b₂ h₂ t₀ Q₀ t := by
  let Z : ℝ → Matrix k k ℝ := fun s ↦ propIcc A a₁ b₁ h₁ t₀ Q₀ s - propIcc A a₂ b₂ h₂ t₀ Q₀ s
  have hZ_deriv : ∀ s ∈ Icc a₁ b₁,
      @HasDerivWithinAt ℝ _ (Matrix k k ℝ) Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
        Matrix.linftyOpNormedSpace.toModule _ _ Z (A s * Z s) (Icc a₁ b₁) s := fun s hs ↦ by
    have hd₁ := hasDerivWithinAt_propIcc h₁ hsub₁ hA t₀ Q₀ hs
    have hd₂ := (hasDerivWithinAt_propIcc h₂ hsub₂ hA t₀ Q₀ (hsub₁₂ hs)).mono hsub₁₂
    exact hasDerivWithinAt_matrix_toLinfty ((hd₁.sub hd₂).congr_deriv (by simp [Z, mul_sub]))
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (continuousOn_norm_matrix (hA.mono hsub₁))
  have hbound : ∀ s ∈ Icc a₁ b₁, ‖A s * Z s‖ ≤ K * ‖Z s‖ := fun s hs ↦
    (Matrix.linfty_opNorm_mul (A s) (Z s)).trans
      (mul_le_mul_of_nonneg_right (hK (mem_image_of_mem _ hs)) (norm_nonneg _))
  have hZ0 : Z t₀ = 0 := by
    simp [Z, propIcc, linearPropagator_self_matrix (continuous_projIcc_comp h₁ hsub₁ hA) t₀,
      linearPropagator_self_matrix (continuous_projIcc_comp h₂ hsub₂ hA) t₀]
  exact sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hZ_deriv hbound ht₀ hZ0 t ht)

private theorem ordConnected_exists_Icc_mem_nhdsWithin {J : Set ℝ}
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    ∃ a b, a ∈ J ∧ b ∈ J ∧ a ≤ min t₀ t ∧ max t₀ t ≤ b ∧ Icc a b ∈ 𝓝[J] t := by
  by_cases hlt : ∃ x ∈ J, x < t
  · obtain ⟨x, hxJ, hxt⟩ := hlt
    by_cases hgt : ∃ y ∈ J, t < y
    · obtain ⟨y, hyJ, hty⟩ := hgt
      refine ⟨min t₀ x, max t₀ y, ?_, ?_, min_le_min le_rfl hxt.le, max_le_max le_rfl hty.le, ?_⟩
      · rcases le_total t₀ x with h | h <;> simp [h, ht₀, hxJ]
      · rcases le_total t₀ y with h | h <;> simp [h, ht₀, hyJ]
      · refine mem_nhdsWithin.mpr ⟨Ioo (min t₀ x) (max t₀ y), isOpen_Ioo,
          ⟨lt_of_le_of_lt (min_le_right _ _) hxt, lt_of_lt_of_le hty (le_max_right _ _)⟩,
          fun _ hz ↦ Ioo_subset_Icc_self hz.1⟩
    · have hmax : ∀ z ∈ J, z ≤ t := fun z hz ↦ not_lt.mp fun htz ↦ hgt ⟨z, hz, htz⟩
      refine ⟨min t₀ x, t, ?_, ht, min_le_min le_rfl hxt.le, max_le (hmax t₀ ht₀) le_rfl, ?_⟩
      · rcases le_total t₀ x with h | h <;> simp [h, ht₀, hxJ]
      · refine mem_nhdsWithin.mpr ⟨Ioi (min t₀ x), isOpen_Ioi,
          lt_of_le_of_lt (min_le_right _ _) hxt, fun z hz ↦ ⟨le_of_lt hz.1, hmax z hz.2⟩⟩
  · have hmin : ∀ z ∈ J, t ≤ z := fun z hz ↦ not_lt.mp fun hzt ↦ hlt ⟨z, hz, hzt⟩
    by_cases hgt : ∃ y ∈ J, t < y
    · obtain ⟨y, hyJ, hty⟩ := hgt
      refine ⟨t, max t₀ y, ht, ?_, le_min (hmin t₀ ht₀) le_rfl, max_le_max le_rfl hty.le, ?_⟩
      · rcases le_total t₀ y with h | h <;> simp [h, ht₀, hyJ]
      · refine mem_nhdsWithin.mpr ⟨Iio (max t₀ y), isOpen_Iio,
          lt_of_lt_of_le hty (le_max_right _ _), fun z hz ↦ ⟨hmin z hz.2, le_of_lt hz.1⟩⟩
    · have hsing : ∀ z ∈ J, z = t := fun z hz ↦
        le_antisymm (not_lt.mp fun htz ↦ hgt ⟨z, hz, htz⟩) (hmin z hz)
      refine ⟨t, t, ht, ht, le_min (le_of_eq (hsing t₀ ht₀).symm) le_rfl,
        max_le (le_of_eq (hsing t₀ ht₀)) le_rfl, ?_⟩
      exact mem_nhdsWithin.mpr ⟨univ, isOpen_univ, mem_univ _, fun z hz ↦ by
        simp [hsing z hz.2]⟩

/-- **Converse Radon Lemma on any order-connected interval `J ⊆ ℝ` with arbitrary invertible
`Q₀`**: if `M₁₁, M₁₂` are continuous on `J`, `t₀ ∈ J`, `W` solves `ODE.IsMatrixRiccatiSolOn` on
`J`, and `IsUnit Q₀`, then there exist `(Q, P)` solving `ODE.IsRadonLinearSolOn` on `J` with
`Q t₀ = Q₀`, `P t₀ = W t₀ * Q₀`, `IsUnit (Q t)` for all `t ∈ J`, and `W t = P t * (Q t)⁻¹` on
`J`. -/
theorem exists_isRadonLinearSolOn_of_isMatrixRiccatiSolOn_init
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : J.OrdConnected)
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hM₁₁ : ContinuousOn M₁₁ J) (hM₁₂ : ContinuousOn M₁₂ J)
    (hW : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J)
    (Q₀ : Matrix n n ℝ) (hQ₀ : IsUnit Q₀) :
    ∃ Q : ℝ → Matrix n n ℝ, ∃ P : ℝ → Matrix m n ℝ,
      IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J ∧
      Q t₀ = Q₀ ∧ P t₀ = W t₀ * Q₀ ∧
      (∀ t ∈ J, IsUnit (Q t)) ∧ (∀ t ∈ J, W t = P t * (Q t)⁻¹) := by
  let A : ℝ → Matrix n n ℝ := fun s ↦ M₁₁ s + M₁₂ s * W s
  have hA : ContinuousOn A J := hM₁₁.add (continuousOn_matrix_mul hM₁₂ hW.continuousOn)
  let Q : ℝ → Matrix n n ℝ := fun t ↦ propIcc A (min t₀ t) (max t₀ t) min_le_max t₀ Q₀ t
  let P : ℝ → Matrix m n ℝ := fun t ↦ W t * Q t
  have hQ_eq_on : ∀ {a b : ℝ}, a ∈ J → b ∈ J → (hab : a ≤ b) → t₀ ∈ Icc a b →
      Set.EqOn Q (propIcc A a b hab t₀ Q₀) (Icc a b) := by
    intro a b ha hb hab ht₀ab s hs
    have hsJ : s ∈ J := hJ.out ha hb hs
    have hminJ : min t₀ s ∈ J := by rcases le_total t₀ s with h | h <;> simp [h, ht₀, hsJ]
    have hmaxJ : max t₀ s ∈ J := by rcases le_total t₀ s with h | h <;> simp [h, ht₀, hsJ]
    have ha_le : a ≤ min t₀ s := le_min ht₀ab.1 hs.1
    have hb_le : max t₀ s ≤ b := max_le ht₀ab.2 hs.2
    exact propIcc_congr min_le_max hab (hJ.out hminJ hmaxJ)
      (hJ.out ha hb) (fun _ hx ↦ ⟨ha_le.trans hx.1, hx.2.trans hb_le⟩) hA Q₀
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hQ_deriv : ∀ t ∈ J, HasDerivWithinAt Q (A t * Q t) J t := by
    intro t ht
    obtain ⟨a, b, ha, hb, hmin, hmax, hnhds⟩ := ordConnected_exists_Icc_mem_nhdsWithin ht₀ ht
    have hab : a ≤ b := hmin.trans (min_le_max.trans hmax)
    have ht₀ab : t₀ ∈ Icc a b := ⟨hmin.trans (min_le_left _ _), (le_max_left _ _).trans hmax⟩
    have htab : t ∈ Icc a b := ⟨hmin.trans (min_le_right _ _), (le_max_right _ _).trans hmax⟩
    have heq := hQ_eq_on ha hb hab ht₀ab
    have hd := (hasDerivWithinAt_propIcc hab (hJ.out ha hb) hA t₀ Q₀ htab).congr heq (heq htab)
    rw [← heq htab] at hd
    exact hd.mono_of_mem_nhdsWithin hnhds
  have hQ_t₀ : Q t₀ = Q₀ := by
    dsimp [Q, propIcc]
    have hsub0 : Icc (min t₀ t₀) (max t₀ t₀) ⊆ J := by simpa using hJ.out ht₀ ht₀
    rw [linearPropagator_self_matrix (continuous_projIcc_comp min_le_max hsub0 hA) t₀,
      Matrix.one_mul]
  have hQP : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J := by
    rw [isRadonLinearSolOn_iff]
    refine ⟨fun t ht ↦ (hQ_deriv t ht).congr_deriv
        (by simp [A, P, Matrix.add_mul, Matrix.mul_assoc]),
      fun t ht ↦ (hasDerivWithinAt_matrix_mul (hW t ht) (hQ_deriv t ht)).congr_deriv ?_⟩
    simp only [P, A, sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
      Matrix.mul_assoc]
    abel
  have hQu : ∀ t ∈ J, IsUnit (Q t) := by
    intro t ht
    rw [Matrix.isUnit_iff_of_hasDerivWithinAt_mul_left hJ hA hQ_deriv ht₀ ht]
    simpa [hQ_t₀] using hQ₀
  refine ⟨Q, P, hQP, hQ_t₀, by simp [P, hQ_t₀], hQu, fun t ht ↦ ?_⟩
  have hQd : IsUnit (Q t).det := (Matrix.isUnit_iff_isUnit_det _).1 (hQu t ht)
  simp only [P, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQd, Matrix.mul_one]

/-- **Radon's Lemma (order-connected equivalence, unit form)**: for continuous `M₁₁, M₁₂` on an
order-connected interval `J` and `t₀ ∈ J`, `W` solves `ODE.IsMatrixRiccatiSolOn` on `J` iff
there exists `(Q, P)` solving `ODE.IsRadonLinearSolOn` on `J` with `Q t₀ = 1`, `P t₀ = W t₀`,
`IsUnit (Q t)` on `J`, and `W t = P t * (Q t)⁻¹` on `J`. -/
theorem isMatrixRiccatiSolOn_iff_exists_isRadonLinearSolOn
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : J.OrdConnected)
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hM₁₁ : ContinuousOn M₁₁ J) (hM₁₂ : ContinuousOn M₁₂ J) :
    IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J ↔
      ∃ Q : ℝ → Matrix n n ℝ, ∃ P : ℝ → Matrix m n ℝ,
        IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J ∧
        Q t₀ = 1 ∧ P t₀ = W t₀ ∧
        (∀ t ∈ J, IsUnit (Q t)) ∧ (∀ t ∈ J, W t = P t * (Q t)⁻¹) := by
  refine ⟨fun hW ↦ ?_, fun ⟨Q, P, hQP, _, _, hQu, hEq⟩ ↦ ?_⟩
  · obtain ⟨Q, P, hQP, hQ₀, hP₀, hQu, hEq⟩ :=
      exists_isRadonLinearSolOn_of_isMatrixRiccatiSolOn_init hJ ht₀ hM₁₁ hM₁₂ hW 1 isUnit_one
    exact ⟨Q, P, hQP, hQ₀, by simpa using hP₀, hQu, hEq⟩
  · have hdet : ∀ t ∈ J, (Q t).det ≠ 0 := fun t ht ↦
      isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (hQu t ht))
    exact (isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn hQP hdet).congr
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      fun s hs ↦ (hEq s hs).symm

/-- Fundamental `(n + m) × n` block trajectory generated by the two-parameter Dyson propagator of
`M = Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂` from initial state `Matrix.fromRows 1 W₀` at time `t₀`. -/
@[expose] noncomputable def radonFundamental {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (W₀ : Matrix m n ℝ) (t₀ t : ℝ) : Matrix (n ⊕ m) n ℝ :=
  TauCeti.linearPropagator (fun s ↦ Matrix.fromBlocks (M₁₁ s) (M₁₂ s) (M₂₁ s) (M₂₂ s)) t t₀ *
    Matrix.fromRows (1 : Matrix n n ℝ) W₀

/-- Definitional unfolding of `ODE.radonFundamental`. -/
theorem radonFundamental_def {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (W₀ : Matrix m n ℝ) (t₀ t : ℝ) :
    radonFundamental M₁₁ M₁₂ M₂₁ M₂₂ W₀ t₀ t =
      TauCeti.linearPropagator (fun s ↦ Matrix.fromBlocks (M₁₁ s) (M₁₂ s) (M₂₁ s) (M₂₂ s)) t t₀ *
        Matrix.fromRows (1 : Matrix n n ℝ) W₀ := rfl

/-- **Dyson propagator construction for the rectangular Riccati Cauchy problem**:
for continuous `M₁₁, M₁₂, M₂₁, M₂₂` on `ℝ`, the upper and lower block rows `Q` and `P` of
`ODE.radonFundamental` solve `ODE.IsRadonLinearSolOn` globally on `ℝ` with `Q t₀ = 1` and
`P t₀ = W₀`, and `P t * (Q t)⁻¹` solves `ODE.IsMatrixRiccatiSolOn` on any set `J ⊆ ℝ` where `Q`
stays invertible. -/
theorem isMatrixRiccatiSolOn_radonFundamental {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    (hM₁₁ : Continuous M₁₁) (hM₁₂ : Continuous M₁₂)
    (hM₂₁ : Continuous M₂₁) (hM₂₂ : Continuous M₂₂)
    (W₀ : Matrix m n ℝ) (t₀ : ℝ) :
    let Y := radonFundamental M₁₁ M₁₂ M₂₁ M₂₂ W₀ t₀
    let Q := fun t ↦ (Y t).toRows₁
    let P := fun t ↦ (Y t).toRows₂
    IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P univ ∧
      Q t₀ = 1 ∧ P t₀ = W₀ ∧
      ∀ {J : Set ℝ}, (∀ t ∈ J, IsUnit (Q t)) →
        IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) J := by
  intro Y Q P
  let M : ℝ → Matrix (n ⊕ m) (n ⊕ m) ℝ :=
    fun s ↦ Matrix.fromBlocks (M₁₁ s) (M₁₂ s) (M₂₁ s) (M₂₂ s)
  have hM_cont : Continuous M := continuousOn_univ.mp <|
    continuousOn_fromBlocks hM₁₁.continuousOn hM₁₂.continuousOn
      hM₂₁.continuousOn hM₂₂.continuousOn
  have hY₀ : Y t₀ = Matrix.fromRows (1 : Matrix n n ℝ) W₀ := by
    change TauCeti.linearPropagator M t₀ t₀ * Matrix.fromRows (1 : Matrix n n ℝ) W₀ = _
    rw [linearPropagator_self_matrix hM_cont t₀, Matrix.one_mul]
  have hBL : IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P univ := by
    rw [isRadonLinearSolOn_iff_fromRows]
    intro t _
    have hfun : (fun τ ↦ Matrix.fromRows (Q τ) (P τ)) = Y :=
      funext fun τ ↦ Matrix.fromRows_toRows (Y τ)
    rw [hfun, Matrix.fromRows_toRows]
    have hd := hasDerivWithinAt_linearPropagator_matrix hM_cont t t₀ univ
    refine (hasDerivWithinAt_matrix_mul hd
      (hasDerivWithinAt_const t univ (Matrix.fromRows (1 : Matrix n n ℝ) W₀))).congr_deriv ?_
    change M t * TauCeti.linearPropagator M t t₀ * Matrix.fromRows (1 : Matrix n n ℝ) W₀ +
      TauCeti.linearPropagator M t t₀ * 0 = M t * Y t
    rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc]
    rfl
  refine ⟨hBL, ?_, ?_, fun hQu ↦ isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn
    (hBL.mono (subset_univ _)) fun t ht ↦
      isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (hQu t ht))⟩
  · change (Y t₀).toRows₁ = 1; rw [hY₀]; simp
  · change (Y t₀).toRows₂ = W₀; rw [hY₀]; simp

end OrdConnectedRadon

section MatrixRiccatiUniqueness

/-- **Uniqueness for matrix Riccati solutions on `[a, b]`**: if `M₁₁, M₁₂, M₂₁, M₂₂` are
continuous on `[a, b]` and two solutions `W₁, W₂` of `ODE.IsMatrixRiccatiSolOn` on `[a, b]`
agree at some `t₀ ∈ [a, b]`, then they agree throughout `[a, b]`. -/
theorem eqOn_Icc_of_isMatrixRiccatiSolOn {m n : Type*} [Fintype m] [Fintype n] {a b t₀ : ℝ}
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ} {W₁ W₂ : ℝ → Matrix m n ℝ}
    (hM₁₁ : ContinuousOn M₁₁ (Icc a b)) (hM₁₂ : ContinuousOn M₁₂ (Icc a b))
    (hM₂₁ : ContinuousOn M₂₁ (Icc a b)) (hM₂₂ : ContinuousOn M₂₂ (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (hW₁ : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W₁ (Icc a b))
    (hW₂ : IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W₂ (Icc a b)) (h0 : W₁ t₀ = W₂ t₀) :
    EqOn W₁ W₂ (Icc a b) := by
  classical
  obtain ⟨Q₁, P₁, hQP₁, hQ₁₀, hP₁₀, _, hEq₁⟩ :=
    exists_isRadonLinearSolOn_Icc_of_isMatrixRiccatiSolOn hM₁₁ hM₁₂ ht₀ hW₁ rfl
  obtain ⟨Q₂, P₂, hQP₂, hQ₂₀, hP₂₀, _, hEq₂⟩ :=
    exists_isRadonLinearSolOn_Icc_of_isMatrixRiccatiSolOn hM₁₁ hM₁₂ ht₀ hW₂ h0.symm
  obtain ⟨hQeq, hPeq⟩ := eqOn_Icc_of_isRadonLinearSolOn hM₁₁ hM₁₂ hM₂₁ hM₂₂ ht₀ hQP₁ hQP₂
    (hQ₁₀.trans hQ₂₀.symm) (hP₁₀.trans hP₂₀.symm)
  intro t ht; rw [hEq₁ t ht, hEq₂ t ht, hQeq ht, hPeq ht]

end MatrixRiccatiUniqueness

/-! ### 4. Vector Specialization (`n = Fin 1`) -/

section VectorRiccati

variable {m : Type*} [Fintype m]

/-- A vector-valued curve `w : ℝ → m → ℝ` solves the vector Riccati ODE
`w'(t) = m₂₁ t + m₂₂ t *ᵥ w t - m₁₁ t • w t - (m₁₂ t ⬝ᵥ w t) • w t` on `S : Set ℝ`. -/
@[expose] def IsVectorRiccatiSolOn (m₁₁ : ℝ → ℝ) (m₁₂ m₂₁ : ℝ → m → ℝ)
    (m₂₂ : ℝ → Matrix m m ℝ) (w : ℝ → m → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt w (m₂₁ t + m₂₂ t *ᵥ w t - m₁₁ t • w t - (m₁₂ t ⬝ᵥ w t) • w t) S t

/-- Global vector Riccati ODE solution on `ℝ`. -/
@[expose] def IsVectorRiccatiSol (m₁₁ : ℝ → ℝ) (m₁₂ m₂₁ : ℝ → m → ℝ)
    (m₂₂ : ℝ → Matrix m m ℝ) (w : ℝ → m → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt w (m₂₁ t + m₂₂ t *ᵥ w t - m₁₁ t • w t - (m₁₂ t ⬝ᵥ w t) • w t) t

section
variable {m₁₁ : ℝ → ℝ} {m₁₂ m₂₁ : ℝ → m → ℝ} {m₂₂ : ℝ → Matrix m m ℝ}
  {w : ℝ → m → ℝ} {S T : Set ℝ}

theorem isVectorRiccatiSolOn_def (m₁₁ : ℝ → ℝ) (m₁₂ m₂₁ : ℝ → m → ℝ)
    (m₂₂ : ℝ → Matrix m m ℝ) (w : ℝ → m → ℝ) (S : Set ℝ) :
    IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ w S = (∀ t ∈ S, HasDerivWithinAt w
      (m₂₁ t + m₂₂ t *ᵥ w t - m₁₁ t • w t - (m₁₂ t ⬝ᵥ w t) • w t) S t) := rfl

@[grind =] theorem isVectorRiccatiSolOn_iff : IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ w S ↔
    ∀ t ∈ S, HasDerivWithinAt w (m₂₁ t + m₂₂ t *ᵥ w t - m₁₁ t • w t - (m₁₂ t ⬝ᵥ w t) • w t) S t :=
  Iff.rfl

theorem isVectorRiccatiSol_def (m₁₁ : ℝ → ℝ) (m₁₂ m₂₁ : ℝ → m → ℝ)
    (m₂₂ : ℝ → Matrix m m ℝ) (w : ℝ → m → ℝ) :
    IsVectorRiccatiSol m₁₁ m₁₂ m₂₁ m₂₂ w = (∀ t : ℝ, HasDerivAt w
      (m₂₁ t + m₂₂ t *ᵥ w t - m₁₁ t • w t - (m₁₂ t ⬝ᵥ w t) • w t) t) := rfl

@[grind =] theorem isVectorRiccatiSol_iff : IsVectorRiccatiSol m₁₁ m₁₂ m₂₁ m₂₂ w ↔
    ∀ t : ℝ, HasDerivAt w (m₂₁ t + m₂₂ t *ᵥ w t - m₁₁ t • w t - (m₁₂ t ⬝ᵥ w t) • w t) t := Iff.rfl

@[simp] theorem isVectorRiccatiSolOn_univ :
    IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ w Set.univ ↔ IsVectorRiccatiSol m₁₁ m₁₂ m₂₁ m₂₂ w := by
  simp [isVectorRiccatiSolOn_iff, isVectorRiccatiSol_iff]

@[simp] theorem isVectorRiccatiSolOn_empty (m₁₁ : ℝ → ℝ) (m₁₂ m₂₁ : ℝ → m → ℝ)
    (m₂₂ : ℝ → Matrix m m ℝ) (w : ℝ → m → ℝ) :
    IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ w ∅ := by simp [isVectorRiccatiSolOn_iff]

theorem IsVectorRiccatiSol.isVectorRiccatiSolOn (hw : IsVectorRiccatiSol m₁₁ m₁₂ m₂₁ m₂₂ w)
    (S : Set ℝ) : IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ w S := fun t _ ↦ (hw t).hasDerivWithinAt

/-- Subset monotonicity for `ODE.IsVectorRiccatiSolOn`. -/
theorem IsVectorRiccatiSolOn.mono (hw : IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ w T)
    (hST : S ⊆ T) : IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ w S := fun t ht ↦ (hw t (hST ht)).mono hST

/-- Congruence of `ODE.IsVectorRiccatiSolOn` under pointwise equality on `S`. -/
theorem IsVectorRiccatiSolOn.congr {n₁₁ : ℝ → ℝ} {n₁₂ n₂₁ : ℝ → m → ℝ}
    {n₂₂ : ℝ → Matrix m m ℝ} {v : ℝ → m → ℝ} (hw : IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ w S)
    (h₁₁ : EqOn m₁₁ n₁₁ S) (h₁₂ : EqOn m₁₂ n₁₂ S) (h₂₁ : EqOn m₂₁ n₂₁ S) (h₂₂ : EqOn m₂₂ n₂₂ S)
    (hwv : EqOn w v S) : IsVectorRiccatiSolOn n₁₁ n₁₂ n₂₁ n₂₂ v S := fun t ht ↦
  ((hw t ht).congr hwv.symm (hwv ht).symm).congr_deriv <| by
    rw [h₁₁ ht, h₁₂ ht, h₂₁ ht, h₂₂ ht, hwv ht]

theorem IsVectorRiccatiSolOn.continuousOn (hw : IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ w S) :
    ContinuousOn w S := fun t ht ↦ (hw t ht).continuousWithinAt

theorem IsVectorRiccatiSol.continuous (hw : IsVectorRiccatiSol m₁₁ m₁₂ m₂₁ m₂₂ w) :
    Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw t).continuousAt
end

section
variable {m₁₁ : ℝ → ℝ} {m₁₂ m₂₁ : ℝ → m → ℝ} {m₂₂ : ℝ → Matrix m m ℝ}

/-- Equivalence between `ODE.IsVectorRiccatiSolOn` and the `m × Fin 1` rectangular matrix
Riccati ODE `ODE.IsMatrixRiccatiSolOn` via `Matrix.replicateCol (Fin 1)`. -/
theorem isVectorRiccatiSolOn_iff_matrixRiccatiSolOn {w : ℝ → m → ℝ} {S : Set ℝ} :
    IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ w S ↔
      IsMatrixRiccatiSolOn (fun t ↦ Matrix.of fun (_ _ : Fin 1) ↦ m₁₁ t)
        (fun t ↦ Matrix.replicateRow (Fin 1) (m₁₂ t))
        (fun t ↦ Matrix.replicateCol (Fin 1) (m₂₁ t))
        m₂₂ (fun t ↦ Matrix.replicateCol (Fin 1) (w t)) S := by
  have hpi : ∀ t,
      (Matrix.replicateCol (Fin 1) (m₂₁ t) + m₂₂ t * Matrix.replicateCol (Fin 1) (w t) -
        Matrix.replicateCol (Fin 1) (w t) * (Matrix.of fun (_ _ : Fin 1) ↦ m₁₁ t) -
        Matrix.replicateCol (Fin 1) (w t) * Matrix.replicateRow (Fin 1) (m₁₂ t) *
          Matrix.replicateCol (Fin 1) (w t)) =
      Matrix.replicateCol (Fin 1)
        (m₂₁ t + m₂₂ t *ᵥ w t - m₁₁ t • w t - (m₁₂ t ⬝ᵥ w t) • w t) := by
    intro t; ext i j; fin_cases j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.replicateCol_apply, Matrix.mul_apply,
      Matrix.of_apply, Matrix.replicateRow_apply, Matrix.mulVec, dotProduct, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one]
    simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  simp only [isVectorRiccatiSolOn_iff, isMatrixRiccatiSolOn_iff, hpi]
  exact ⟨fun hw t ht ↦ hasDerivWithinAt_matrix_iff.2 fun i _ ↦ by
      simpa only [Matrix.replicateCol_apply] using hasDerivWithinAt_pi.1 (hw t ht) i,
    fun hW t ht ↦ hasDerivWithinAt_pi.2 fun i ↦ by
      simpa only [Matrix.replicateCol_apply] using hasDerivWithinAt_matrix_iff.1 (hW t ht) i 0⟩

/-- **Forward vector Radon lemma**: if `(q, p)` solves
`q' = m₁₁ * q + ∑ j, m₁₂ j * p j`, `p' i = m₂₁ i * q + ∑ j, m₂₂ i j * p j` on `S` with
`∀ t ∈ S, q t ≠ 0`, then `w(t) = (q t)⁻¹ • p t` solves `ODE.IsVectorRiccatiSolOn` on `S`. -/
theorem isVectorRiccatiSolOn_smul_inv_of_linear {q : ℝ → ℝ} {p : ℝ → m → ℝ} {S : Set ℝ}
    (hq : ∀ t ∈ S, HasDerivWithinAt q (m₁₁ t * q t + ∑ j, m₁₂ t j * p t j) S t)
    (hp : ∀ t ∈ S, ∀ i, HasDerivWithinAt (fun s ↦ p s i)
      (m₂₁ t i * q t + ∑ j, m₂₂ t i j * p t j) S t) (hq0 : ∀ t ∈ S, q t ≠ 0) :
    IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ (fun t ↦ (q t)⁻¹ • p t) S := by
  let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ q t
  let P : ℝ → Matrix m (Fin 1) ℝ := fun t ↦ Matrix.replicateCol (Fin 1) (p t)
  have hQP : IsRadonLinearSolOn (fun t ↦ Matrix.of fun (_ _ : Fin 1) ↦ m₁₁ t)
      (fun t ↦ Matrix.replicateRow (Fin 1) (m₁₂ t))
      (fun t ↦ Matrix.replicateCol (Fin 1) (m₂₁ t)) m₂₂ Q P S :=
    ⟨fun t ht ↦ hasDerivWithinAt_matrix_iff.2 fun _ _ ↦ by
        simpa only [Q, P, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
          Matrix.replicateRow_apply, Matrix.replicateCol_apply, Fin.sum_univ_one] using hq t ht,
     fun t ht ↦ hasDerivWithinAt_matrix_iff.2 fun i _ ↦ by
        simpa only [Q, P, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
          Matrix.replicateCol_apply, Fin.sum_univ_one] using hp t ht i⟩
  have hdet : ∀ t ∈ S, (Q t).det ≠ 0 := fun t ht ↦ by
    simpa only [Q, Matrix.det_fin_one, Matrix.of_apply] using hq0 t ht
  rw [isVectorRiccatiSolOn_iff_matrixRiccatiSolOn]
  refine (isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn hQP hdet).congr
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun t ht ↦ ?_
  ext i j; fin_cases j; simp [P, Q, inv_fin_one_matrix (hq0 t ht), Matrix.mul_apply, mul_comm]

/-- **Global forward vector Radon lemma** on `ℝ`. -/
theorem isVectorRiccatiSol_smul_inv_of_linear {q : ℝ → ℝ} {p : ℝ → m → ℝ}
    (hq : ∀ t : ℝ, HasDerivAt q (m₁₁ t * q t + ∑ j, m₁₂ t j * p t j) t)
    (hp : ∀ t : ℝ, ∀ i, HasDerivAt (fun s ↦ p s i)
      (m₂₁ t i * q t + ∑ j, m₂₂ t i j * p t j) t) (hq0 : ∀ t : ℝ, q t ≠ 0) :
    IsVectorRiccatiSol m₁₁ m₁₂ m₂₁ m₂₂ (fun t ↦ (q t)⁻¹ • p t) := by
  rw [← isVectorRiccatiSolOn_univ]
  exact isVectorRiccatiSolOn_smul_inv_of_linear
    (fun t _ ↦ (hq t).hasDerivWithinAt) (fun t _ i ↦ (hp t i).hasDerivWithinAt) (fun t _ ↦ hq0 t)

/-- **Converse vector Radon lemma on compact intervals `[a, b]`**: if `m₁₁, m₁₂` are continuous
on `Icc a b`, `t₀ ∈ Icc a b`, and `w : ℝ → m → ℝ` solves `ODE.IsVectorRiccatiSolOn` on
`Icc a b` with `w t₀ = w₀`, then there exist `q : ℝ → ℝ` and `p : ℝ → m → ℝ` solving
`q' = m₁₁ * q + ∑ j, m₁₂ j * p j`, `p' i = m₂₁ i * q + ∑ j, m₂₂ i j * p j` on `Icc a b` with
`q t₀ = 1`, `p t₀ = w₀`, `∀ t ∈ Icc a b, q t ≠ 0`, and `∀ t ∈ Icc a b, w t = (q t)⁻¹ • p t`. -/
theorem exists_linear_of_isVectorRiccatiSolOn {a b t₀ : ℝ} {w : ℝ → m → ℝ} {w₀ : m → ℝ}
    (hm₁₁ : ContinuousOn m₁₁ (Icc a b)) (hm₁₂ : ContinuousOn m₁₂ (Icc a b)) (ht₀ : t₀ ∈ Icc a b)
    (hw : IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ w (Icc a b)) (hw₀ : w t₀ = w₀) :
    ∃ (q : ℝ → ℝ) (p : ℝ → m → ℝ),
      (∀ t ∈ Icc a b, HasDerivWithinAt q (m₁₁ t * q t + ∑ j, m₁₂ t j * p t j) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ∀ i, HasDerivWithinAt (fun s ↦ p s i)
        (m₂₁ t i * q t + ∑ j, m₂₂ t i j * p t j) (Icc a b) t) ∧
      q t₀ = 1 ∧ p t₀ = w₀ ∧ (∀ t ∈ Icc a b, q t ≠ 0) ∧
      ∀ t ∈ Icc a b, w t = (q t)⁻¹ • p t := by
  have hM₁₁ : ContinuousOn (fun t ↦ Matrix.of fun (_ _ : Fin 1) ↦ m₁₁ t) (Icc a b) :=
    continuousOn_matrix_iff.2 fun _ _ ↦ hm₁₁
  have hM₁₂ : ContinuousOn (fun t ↦ Matrix.replicateRow (Fin 1) (m₁₂ t)) (Icc a b) :=
    continuousOn_matrix_iff.2 fun _ j ↦ (continuousOn_pi.1 hm₁₂) j
  have hW := isVectorRiccatiSolOn_iff_matrixRiccatiSolOn.1 hw
  have hW₀ : Matrix.replicateCol (Fin 1) (w t₀) = Matrix.replicateCol (Fin 1) w₀ := by rw [hw₀]
  obtain ⟨Q, P, hQP, hQt₀, hPt₀, hdet, hEq⟩ :=
    exists_isRadonLinearSolOn_Icc_of_isMatrixRiccatiSolOn hM₁₁ hM₁₂ ht₀ hW hW₀
  let q : ℝ → ℝ := fun t ↦ Q t 0 0
  let p : ℝ → m → ℝ := fun t i ↦ P t i 0
  have hq0 : ∀ t ∈ Icc a b, q t ≠ 0 := fun t ht ↦ by
    simpa only [q, Matrix.det_fin_one] using hdet t ht
  refine ⟨q, p, fun t ht ↦ ?_, fun t ht i ↦ ?_, by simp [q, hQt₀],
    by ext i; simp [p, hPt₀], hq0, fun t ht ↦ ?_⟩
  · simpa only [q, p, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.replicateRow_apply, Fin.sum_univ_one] using
      hasDerivWithinAt_matrix_iff.1 (hQP.1 t ht) 0 0
  · simpa only [q, p, Matrix.add_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Fin.sum_univ_one] using hasDerivWithinAt_matrix_iff.1 (hQP.2 t ht) i 0
  · have hQ_eq : Q t = Matrix.of fun (_ _ : Fin 1) ↦ q t := by
      ext i j; fin_cases i; fin_cases j; rfl
    have hQinv : (Q t)⁻¹ = Matrix.of fun (_ _ : Fin 1) ↦ (q t)⁻¹ := by
      rw [hQ_eq, inv_fin_one_matrix (hq0 t ht)]
    ext i; have hi := congrFun (congrFun (hEq t ht) i) 0
    simpa only [Matrix.replicateCol_apply, hQinv, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, p, mul_comm (q t)⁻¹] using hi
end

/-- Componentwise characterization of the `2`-component (`m = Fin 2`) vector Riccati system. -/
theorem isVectorRiccatiSolOn_fin_two_iff {m₁₁ : ℝ → ℝ} {m₁₂ m₂₁ : ℝ → Fin 2 → ℝ}
    {m₂₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {w : ℝ → Fin 2 → ℝ} {S : Set ℝ} :
    IsVectorRiccatiSolOn m₁₁ m₁₂ m₂₁ m₂₂ w S ↔
      ∀ t ∈ S,
        HasDerivWithinAt (fun s ↦ w s 0)
          (m₂₁ t 0 + m₂₂ t 0 0 * w t 0 + m₂₂ t 0 1 * w t 1 - m₁₁ t * w t 0 -
            (m₁₂ t 0 * w t 0 + m₁₂ t 1 * w t 1) * w t 0) S t ∧
        HasDerivWithinAt (fun s ↦ w s 1)
          (m₂₁ t 1 + m₂₂ t 1 0 * w t 0 + m₂₂ t 1 1 * w t 1 - m₁₁ t * w t 1 -
            (m₁₂ t 0 * w t 0 + m₁₂ t 1 * w t 1) * w t 1) S t := by
  simp only [isVectorRiccatiSolOn_iff, hasDerivWithinAt_pi, Fin.forall_fin_two,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  exact ⟨fun hw t ht ↦ ⟨(hw t ht).1.congr_deriv (by ring), (hw t ht).2.congr_deriv (by ring)⟩,
    fun hw t ht ↦ ⟨(hw t ht).1.congr_deriv (by ring), (hw t ht).2.congr_deriv (by ring)⟩⟩

end VectorRiccati

/-! ### 5. Positive and Sharpness Witnesses -/

section Witnesses

/-- Explicit `1 × 1` tangent, cosine, and sine matrix curves. -/
@[expose] noncomputable def tanRiccatiMatrix (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ Real.tan t

theorem tanRiccatiMatrix_def (t : ℝ) :
    tanRiccatiMatrix t = Matrix.of fun (_ _ : Fin 1) ↦ Real.tan t := rfl

@[simp, grind =] theorem tanRiccatiMatrix_apply (t : ℝ) (i j : Fin 1) :
    tanRiccatiMatrix t i j = Real.tan t := rfl

/-- Explicit `1 × 1` cosine matrix curve `t ↦ Matrix.of fun _ _ ↦ Real.cos t`. -/
@[expose] noncomputable def radonCosMatrix (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ Real.cos t

theorem radonCosMatrix_def (t : ℝ) :
    radonCosMatrix t = Matrix.of fun (_ _ : Fin 1) ↦ Real.cos t := rfl

@[simp, grind =] theorem radonCosMatrix_apply (t : ℝ) (i j : Fin 1) :
    radonCosMatrix t i j = Real.cos t := rfl

/-- Explicit `1 × 1` sine matrix curve `t ↦ Matrix.of fun _ _ ↦ Real.sin t`. -/
@[expose] noncomputable def radonSinMatrix (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ Real.sin t

theorem radonSinMatrix_def (t : ℝ) :
    radonSinMatrix t = Matrix.of fun (_ _ : Fin 1) ↦ Real.sin t := rfl

@[simp, grind =] theorem radonSinMatrix_apply (t : ℝ) (i j : Fin 1) :
    radonSinMatrix t i j = Real.sin t := rfl

/-- The pair `(radonCosMatrix, radonSinMatrix)` solves the global `1 × 1` Radon linear system
with constant coefficients `(0, -1, 1, 0)`, satisfies `Q(0) = 1` and `P(0) = 0`, has nonvanishing
determinant on `[0, π / 4]`, and lifts to `ODE.tanRiccatiMatrix` via `P * Q⁻¹`. -/
theorem radonCosSin_isRadonLinearSol :
    IsRadonLinearSol (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ -1)
      (fun _ ↦ 1) (fun _ ↦ 0) radonCosMatrix radonSinMatrix ∧
    radonCosMatrix 0 = 1 ∧ radonSinMatrix 0 = 0 ∧
    (∀ t ∈ Icc 0 (Real.pi / 4), (radonCosMatrix t).det ≠ 0) ∧
    ∀ t ∈ Icc 0 (Real.pi / 4), radonSinMatrix t * (radonCosMatrix t)⁻¹ = tanRiccatiMatrix t := by
  have hcos_pos : ∀ t ∈ Icc 0 (Real.pi / 4), 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], by linarith [Real.pi_pos, ht.2]⟩
  refine ⟨⟨fun t ↦ hasDerivAt_matrix_iff.2 fun _ _ ↦ by
      simpa only [radonCosMatrix_apply, Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, zero_add,
        Matrix.neg_apply, radonSinMatrix_apply] using Real.hasDerivAt_cos t,
    fun t ↦ hasDerivAt_matrix_iff.2 fun _ _ ↦ by
      simpa only [radonSinMatrix_apply, Matrix.one_mul, Matrix.zero_mul, add_zero,
        radonCosMatrix_apply] using Real.hasDerivAt_sin t⟩,
    by ext i j; fin_cases i; fin_cases j; simp, by ext i j; fin_cases i; fin_cases j; simp,
    fun t ht ↦ by simpa only [Matrix.det_fin_one, radonCosMatrix_apply] using (hcos_pos t ht).ne',
    fun t ht ↦ ?_⟩
  have hcos_ne : Real.cos t ≠ 0 := (hcos_pos t ht).ne'
  have hcos_eq : radonCosMatrix t = Matrix.of fun (_ _ : Fin 1) ↦ Real.cos t := rfl
  ext i j; fin_cases i; fin_cases j
  simp [hcos_eq, inv_fin_one_matrix hcos_ne, Matrix.mul_apply, Real.tan_eq_sin_div_cos,
    div_eq_mul_inv]

/-- **Positive `1 × 1` matrix witness**: `ODE.tanRiccatiMatrix` solves
`W'(t) = 1 + W(t)^2` on `[0, π / 4]` with `W(0) = 0`, lifted from `(cos, sin)`. -/
theorem tanRiccatiMatrix_isMatrixRiccatiSolOn :
    IsMatrixRiccatiSolOn (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ -1)
      (fun _ ↦ 1) (fun _ ↦ 0) tanRiccatiMatrix (Icc 0 (Real.pi / 4)) ∧
    tanRiccatiMatrix 0 = 0 := by
  obtain ⟨hlin, _, _, hdet, hEq⟩ := radonCosSin_isRadonLinearSol
  refine ⟨(isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn
      (hlin.isRadonLinearSolOn (Icc 0 (Real.pi / 4))) hdet).congr
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hEq, ?_⟩
  ext i j; fin_cases i; fin_cases j; simp

/-- Upper-right row vector `[-1, 0]` for the `2 × 1` vector Radon witness. -/
@[expose] def radonVecTwoM12 : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 0

theorem radonVecTwoM12_def : radonVecTwoM12 = fun j : Fin 2 ↦ if j = 0 then -1 else 0 := rfl

@[simp, grind =] theorem radonVecTwoM12_apply (j : Fin 2) :
    radonVecTwoM12 j = if j = 0 then -1 else 0 := rfl

/-- Lower-left column vector `[1, 0]` for the `2 × 1` vector Radon witness. -/
@[expose] def radonVecTwoM21 : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0

theorem radonVecTwoM21_def : radonVecTwoM21 = fun i : Fin 2 ↦ if i = 0 then 1 else 0 := rfl

@[simp, grind =] theorem radonVecTwoM21_apply (i : Fin 2) :
    radonVecTwoM21 i = if i = 0 then 1 else 0 := rfl

/-- Lower-right `2 × 2` coupling matrix `[[0, 0], [-1, 0]]` for the `2 × 1` vector witness. -/
@[expose] def radonVecTwoM22 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -1 else 0

theorem radonVecTwoM22_def :
    radonVecTwoM22 = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then -1 else 0 := rfl

@[simp, grind =] theorem radonVecTwoM22_apply (i j : Fin 2) :
    radonVecTwoM22 i j = if i = 1 ∧ j = 0 then -1 else 0 := rfl

/-- Two-component numerator curve `p(t) = ![sin t, cos t - 1]`. -/
@[expose] noncomputable def radonVecTwoP (t : ℝ) : Fin 2 → ℝ := ![Real.sin t, Real.cos t - 1]

theorem radonVecTwoP_def (t : ℝ) : radonVecTwoP t = ![Real.sin t, Real.cos t - 1] := rfl

@[simp, grind =] theorem radonVecTwoP_zero (t : ℝ) : radonVecTwoP t 0 = Real.sin t := rfl

@[simp, grind =] theorem radonVecTwoP_one (t : ℝ) : radonVecTwoP t 1 = Real.cos t - 1 := rfl

/-- Vector Riccati witness `w(t) = (cos t)⁻¹ • ![sin t, cos t - 1]`. -/
@[expose] noncomputable def radonVecTwoW (t : ℝ) : Fin 2 → ℝ := (Real.cos t)⁻¹ • radonVecTwoP t

theorem radonVecTwoW_def (t : ℝ) : radonVecTwoW t = (Real.cos t)⁻¹ • radonVecTwoP t := rfl

/-- **Positive `2 × 1` vector witness**: `(cos t, ![sin t, cos t - 1])` solves the coupled linear
system on `ℝ` with `p(π / 4) 1 ≠ 0`, and `w(t) = (cos t)⁻¹ • ![sin t, cos t - 1]` solves the
2-component vector Riccati equation on `[0, π / 4]` and agrees with `![tan t, 1 - (cos t)⁻¹]`. -/
theorem radonVecTwo_isVectorRiccatiSolOn :
    (∀ t : ℝ, HasDerivAt Real.cos (0 * Real.cos t + ∑ j, radonVecTwoM12 j * radonVecTwoP t j) t) ∧
    (∀ t : ℝ, ∀ i, HasDerivAt (fun s ↦ radonVecTwoP s i)
      (radonVecTwoM21 i * Real.cos t + ∑ j, radonVecTwoM22 i j * radonVecTwoP t j) t) ∧
    Real.cos 0 = 1 ∧ radonVecTwoP 0 = 0 ∧ radonVecTwoP (Real.pi / 4) 1 ≠ 0 ∧
    IsVectorRiccatiSolOn 0 (fun _ ↦ radonVecTwoM12) (fun _ ↦ radonVecTwoM21)
      (fun _ ↦ radonVecTwoM22) radonVecTwoW (Icc 0 (Real.pi / 4)) ∧
    ∀ t ∈ Icc 0 (Real.pi / 4), radonVecTwoW t = ![Real.tan t, 1 - (Real.cos t)⁻¹] := by
  have hcos_pos : ∀ t ∈ Icc 0 (Real.pi / 4), 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], by linarith [Real.pi_pos, ht.2]⟩
  have hq : ∀ t : ℝ, HasDerivAt Real.cos
      (0 * Real.cos t + ∑ j, radonVecTwoM12 j * radonVecTwoP t j) t := fun t ↦
    (Real.hasDerivAt_cos t).congr_deriv (by simp)
  have hp : ∀ t : ℝ, ∀ i, HasDerivAt (fun s ↦ radonVecTwoP s i)
      (radonVecTwoM21 i * Real.cos t + ∑ j, radonVecTwoM22 i j * radonVecTwoP t j) t := by
    intro t i; fin_cases i
    · exact (Real.hasDerivAt_sin t).congr_deriv (by simp)
    · exact ((Real.hasDerivAt_cos t).sub_const 1).congr_deriv (by simp)
  refine ⟨hq, hp, Real.cos_zero, by ext i; fin_cases i <;> simp, ?_, ?_, ?_⟩
  · rw [radonVecTwoP_one, Real.cos_pi_div_four, sub_ne_zero]
    intro heq; have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq; norm_num [div_pow] at hsq
  · exact isVectorRiccatiSolOn_smul_inv_of_linear
      (fun t _ ↦ (hq t).hasDerivWithinAt) (fun t _ i ↦ (hp t i).hasDerivWithinAt)
      (fun t ht ↦ (hcos_pos t ht).ne')
  · intro t ht; have hcos_ne : Real.cos t ≠ 0 := (hcos_pos t ht).ne'
    ext i; fin_cases i
    · simp [radonVecTwoW_def, Real.tan_eq_sin_div_cos, div_eq_mul_inv, mul_comm]
    · simp only [radonVecTwoW_def, Pi.smul_apply, smul_eq_mul]
      change (Real.cos t)⁻¹ * (Real.cos t - 1) = 1 - (Real.cos t)⁻¹
      rw [mul_sub, inv_mul_cancel₀ hcos_ne, mul_one]

/-- At `t = π / 2`, `det (radonCosMatrix (π / 2)) = cos (π / 2) = 0`. -/
theorem radonCosMatrix_pi_div_two_det : (radonCosMatrix (Real.pi / 2)).det = 0 := by
  simp [Real.cos_pi_div_two]

/-- As `t → (π / 2)⁻`, `(radonSinMatrix t * (radonCosMatrix t)⁻¹) 0 0 = tan t → +∞`. -/
theorem tendsto_radonSin_mul_radonCos_inv_pi_div_two :
    (∀ t ∈ Ioo 0 (Real.pi / 2), (radonCosMatrix t).det ≠ 0 ∧
      (radonSinMatrix t * (radonCosMatrix t)⁻¹) 0 0 = Real.tan t) ∧
    Tendsto (fun t ↦ (radonSinMatrix t * (radonCosMatrix t)⁻¹) 0 0)
      (𝓝[<] (Real.pi / 2)) atTop := by
  have hmem : ∀ t ∈ Ioo 0 (Real.pi / 2), (radonCosMatrix t).det ≠ 0 ∧
      (radonSinMatrix t * (radonCosMatrix t)⁻¹) 0 0 = Real.tan t := by
    intro t ht
    have hcos_ne : Real.cos t ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩).ne'
    have hcos_eq : radonCosMatrix t = Matrix.of fun (_ _ : Fin 1) ↦ Real.cos t := rfl
    refine ⟨by simpa only [Matrix.det_fin_one, radonCosMatrix_apply] using hcos_ne, ?_⟩
    simp [hcos_eq, inv_fin_one_matrix hcos_ne, Matrix.mul_apply, Real.tan_eq_sin_div_cos,
      div_eq_mul_inv]
  refine ⟨hmem, Real.tendsto_tan_pi_div_two.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (div_pos Real.pi_pos two_pos)] with t ht
  exact (hmem t ht).2.symm

/-- **Sharpness / finite-time blowup counterexample**: no solution `W` of the `1 × 1` matrix
Riccati equation `W'(t) = 1 + W(t)^2` with `W(0) = 0` exists on `[0, π / 2]`. -/
theorem not_exists_isMatrixRiccatiSolOn_tan_Icc_pi_div_two :
    ¬ ∃ W : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      IsMatrixRiccatiSolOn (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ -1)
        (fun _ ↦ 1) (fun _ ↦ 0) W (Icc 0 (Real.pi / 2)) ∧ W 0 = 0 := by
  rintro ⟨W, hW, hW0⟩
  have hpi : 0 ≤ Real.pi / 2 := (div_pos Real.pi_pos two_pos).le
  obtain ⟨Q, P, hQP, hQ0, hP0, hdet, _⟩ :=
    exists_isRadonLinearSolOn_Icc_of_isMatrixRiccatiSolOn
      continuousOn_const continuousOn_const ⟨le_rfl, hpi⟩ hW hW0
  obtain ⟨hlin, hcos0, hsin0, _, _⟩ := radonCosSin_isRadonLinearSol
  obtain ⟨hQeq, _⟩ := eqOn_Icc_of_isRadonLinearSolOn
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    ⟨le_rfl, hpi⟩ hQP (hlin.isRadonLinearSolOn (Icc 0 (Real.pi / 2)))
    (hQ0.trans hcos0.symm) (hP0.trans hsin0.symm)
  have hdet_pi : (Q (Real.pi / 2)).det ≠ 0 := hdet (Real.pi / 2) ⟨hpi, le_rfl⟩
  rw [hQeq ⟨hpi, le_rfl⟩, radonCosMatrix_pi_div_two_det] at hdet_pi
  exact hdet_pi rfl

end Witnesses

end ODE

end
