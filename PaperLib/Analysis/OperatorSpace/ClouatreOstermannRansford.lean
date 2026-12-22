/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.FunctionAlgebra
public import PaperLib.Analysis.OperatorDilation.VonNeumannInequality
public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.Quantization
public import PaperLib.Analysis.OperatorSpace.SubalgebraClosure
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import TauCeti.Analysis.Normed.Algebra.Character.Basic

/-!
# Semilinear Matrix Amplifications and the Clouâtre–Ostermann–Ransford Conjecture

This module develops semilinear (including conjugate-linear) matrix amplifications between
operator spaces, the canonical uniform-algebra operator space structure on
`BanachFunctionAlgebra`, and the open **Clouâtre–Ostermann–Ransford conjecture** (`[COR23]`,
J. Operator Theory 90 (2023), 209–221, Conjecture 1), together with verified base cases and
explicit `2 × 2` matrix witnesses on `C(Bool, ℂ)`.

1. **Semilinear matrix amplifications** (`ContinuousLinearMap`): for an isometric ring
   endomorphism `σ : 𝕜 →+* 𝕜` (`[RingHomIsometric σ]`, e.g., complex conjugation
   `starRingEnd ℂ`) and a continuous `σ`-semilinear map `u : E →SL[σ] F`, `u.semiOpAmplify m n`
   acts entrywise on `OpMatrix 𝕜 m n E →SL[σ] OpMatrix 𝕜 m n F`, yielding the extended completely
   bounded norm `u.semiEcbNorm` and predicates `IsSemiCompletelyBounded` and
   `IsSemiCompleteContraction`, plus the linear twisted-adjoint map
   `ContinuousLinearMap.twistedAdjointSum α θ` sending `f ↦ θ f + star (θ (α f))`.
2. **Uniform-algebra operator space** (`BanachFunctionAlgebra`): for any uniform algebra
   `(A, hA)` on a compact Hausdorff space `X`, the linear isometry `A.toContinuousMapLI hA` into
   `C(X, ℂ)` pulls back the canonical C⋆-operator space structure to `A.uniformOperatorSpace hA`,
   matching `Subalgebra.instOperatorSpace A.carrier` via `A.carrierUniformEquiv hA` and showing
   `A.carrier` is closed in `C(X, ℂ)`.
3. **Clouâtre–Ostermann–Ransford conjecture and base cases** (`OperatorSpace`): canonical
   universe-polymorphic `Prop` formulations `ClouatreOstermannRansfordPartOne`,
   `ClouatreOstermannRansfordPartTwo`, and `ClouatreOstermannRansfordConjecture`, standard-axiom
   base cases for `C(X, ℂ)` `⋆`-homomorphisms, `Subsingleton` algebras, `n ≤ 1`, and scalar
   homomorphisms, a joint satisfiability witness on `C(Bool, ℂ)` with `‖Λ‖ = ‖Λ‖_cb = 2` and
   `‖θ‖ = ‖θ‖_cb = 1`, and a sharpness witness via the oblique rank-`1` idempotent
   `[[1, 4], [0, 0]]` where `‖θ‖ > 2` and `‖Λ‖ > 2`.

## Main declarations

- `Matrix.l2OpNorm_map_star`: entrywise `star` preserves `Matrix.l2OpNorm`.
- `ContinuousLinearMap.semiOpAmplify`, `ContinuousLinearMap.semiEcbNorm`,
  `ContinuousLinearMap.IsSemiCompletelyBounded`,
  `ContinuousLinearMap.IsSemiCompleteContraction`,
  `ContinuousLinearMap.twistedAdjointSum`.
- `CStarMatrix.toEuclideanCLMHom`, `CStarMatrix.isCompleteLinearIsometry_toEuclideanCLMHom`.
- `BanachFunctionAlgebra.toContinuousMapLI`, `BanachFunctionAlgebra.uniformOperatorSpace`,
  `BanachFunctionAlgebra.matrixNorm_uniformOperatorSpace_eq`,
  `BanachFunctionAlgebra.isClosed_carrier_of_isUniformAlgebra`,
  `BanachFunctionAlgebra.carrierUniformEquiv`, `BanachFunctionAlgebra.carrierUniformAlgEquiv`.
- `OperatorSpace.ClouatreOstermannRansfordPartOne`,
  `OperatorSpace.ClouatreOstermannRansfordPartTwo`,
  `OperatorSpace.ClouatreOstermannRansfordConjecture`,
  `OperatorSpace.norm_le_two_of_starAlgHom`, `OperatorSpace.ecbNorm_le_two_of_starAlgHom`,
  `OperatorSpace.exists_cor_conjecture_satisfiable_witness`,
  `OperatorSpace.exists_cor_homomorphism_norm_gt_two_when_lambda_unbounded`.

## References

* Michael Hartz, John E. McCarthy, *From Clouâtre-Ostermann-Ransford to Okubo-Ando*,
  arXiv:2606.02922 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal Matrix NNReal Topology

universe u v

/-! ### 1. Euclidean Operator Norm Under Entrywise Conjugation -/

namespace Matrix

/-- Entrywise `star` preserves the Euclidean operator norm `Matrix.l2OpNorm` of any finite
scalar matrix over `ℝ` or `ℂ`. -/
theorem l2OpNorm_map_star {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] (α : Matrix m n 𝕜) :
    l2OpNorm (α.map star) = l2OpNorm α := by
  classical
  rw [show α.map star = αᴴᵀ from by ext; simp, l2OpNorm_transpose, l2OpNorm_conjTranspose]

end Matrix

/-! ### 2. Semilinear Matrix Amplifications and Twisted Adjoint Sum -/

namespace ContinuousLinearMap

section SemiAmplify

variable {𝕜 : Type*} [RCLike 𝕜] {σ τ ρ : 𝕜 →+* 𝕜} {E F G : Type*}
  [RingHomIsometric σ] [RingHomIsometric τ] [RingHomIsometric ρ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [OperatorSpace 𝕜 G]

/-- Entrywise `(m, n)`-matrix amplification `OpMatrix 𝕜 m n E →SL[σ] OpMatrix 𝕜 m n F` of a
continuous `σ`-semilinear map `u : E →SL[σ] F`. -/
@[expose] def semiOpAmplify (m n : ℕ) (u : E →SL[σ] F) :
    OpMatrix 𝕜 m n E →SL[σ] OpMatrix 𝕜 m n F :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ OpMatrix.ofMatrix (y.toMatrix.map u)
      map_add' := fun _ _ ↦ OpMatrix.ext <| Matrix.map_add u u.map_add _ _
      map_smul' := fun c _ ↦ OpMatrix.ext <| Matrix.ext fun _ _ ↦ map_smulₛₗ u c _ }
    ((m : ℝ) * (n : ℝ) * ‖u‖) fun y ↦ by
      change OperatorSpace.matrixNorm 𝕜 m n (y.toMatrix.map u) ≤
        (m : ℝ) * (n : ℝ) * ‖u‖ * OperatorSpace.matrixNorm 𝕜 m n y.toMatrix
      calc OperatorSpace.matrixNorm 𝕜 m n (y.toMatrix.map u)
          ≤ ∑ i : Fin m, ∑ j : Fin n, ‖u (y.toMatrix i j)‖ :=
            OperatorSpace.matrixNorm_le_sum_norm _
        _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖u‖ * ‖y.toMatrix i j‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ u.le_opNorm _
        _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖u‖ * OperatorSpace.matrixNorm 𝕜 m n y.toMatrix :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (OperatorSpace.norm_entry_le_matrixNorm y.toMatrix i j)
                (norm_nonneg u)
        _ = (m : ℝ) * (n : ℝ) * ‖u‖ * OperatorSpace.matrixNorm 𝕜 m n y.toMatrix := by
            simp [mul_assoc]

/-- Definitional unfolding of `ContinuousLinearMap.semiOpAmplify` as entrywise matrix mapping. -/
theorem semiOpAmplify_def (m n : ℕ) (u : E →SL[σ] F) :
    (u.semiOpAmplify m n : OpMatrix 𝕜 m n E → OpMatrix 𝕜 m n F) =
      fun y ↦ OpMatrix.ofMatrix (y.toMatrix.map u) := rfl

/-- Applying `u.semiOpAmplify m n` to `y` yields `OpMatrix.ofMatrix (y.toMatrix.map u)`. -/
@[simp, grind =] theorem semiOpAmplify_apply (m n : ℕ) (u : E →SL[σ] F) (y : OpMatrix 𝕜 m n E) :
    u.semiOpAmplify m n y = OpMatrix.ofMatrix (y.toMatrix.map u) := rfl

/-- The `(m, n)`-semilinear amplification of the zero map is zero. -/
@[simp] theorem semiOpAmplify_zero (m n : ℕ) :
    (0 : E →SL[σ] F).semiOpAmplify m n = 0 := by
  ext1 y; apply OpMatrix.ext; ext i j; simp

/-- Semilinear matrix amplification is additive in the map. -/
theorem semiOpAmplify_add (m n : ℕ) (u v : E →SL[σ] F) :
    (u + v).semiOpAmplify m n = u.semiOpAmplify m n + v.semiOpAmplify m n := by
  ext1 y; apply OpMatrix.ext; ext i j; simp

/-- Semilinear matrix amplification is functorial under composition. -/
@[simp] theorem semiOpAmplify_comp (m n : ℕ) [RingHomCompTriple σ τ ρ]
    (v : F →SL[τ] G) (u : E →SL[σ] F) :
    (v.comp u).semiOpAmplify m n = (v.semiOpAmplify m n).comp (u.semiOpAmplify m n) :=
  ext fun _ ↦ OpMatrix.ext Matrix.map_map.symm

/-- The `(m, n)`-semilinear amplification of the identity map is the identity on
`OpMatrix 𝕜 m n E`. -/
@[simp] theorem semiOpAmplify_id (m n : ℕ) :
    (ContinuousLinearMap.id 𝕜 E).semiOpAmplify m n =
      ContinuousLinearMap.id 𝕜 (OpMatrix 𝕜 m n E) :=
  ext fun y ↦ OpMatrix.ext (Matrix.map_id y.toMatrix)

private lemma matrixNorm_map_le_semiOpAmplify (m n : ℕ) (u : E →SL[σ] F)
    (x : Matrix (Fin m) (Fin n) E) :
    OperatorSpace.matrixNorm 𝕜 m n (x.map u) ≤
      ‖u.semiOpAmplify m n‖ * OperatorSpace.matrixNorm 𝕜 m n x := by
  simpa only [semiOpAmplify_apply, OpMatrix.toMatrix_ofMatrix, OpMatrix.norm_ofMatrix] using
    (u.semiOpAmplify m n).le_opNorm (OpMatrix.ofMatrix x)

/-- Upper-bound characterization of `‖u.semiOpAmplify m n‖` via `OperatorSpace.matrixNorm`. -/
theorem norm_semiOpAmplify_le_iff {m n : ℕ} (u : E →SL[σ] F) {C : ℝ} (hC : 0 ≤ C) :
    ‖u.semiOpAmplify m n‖ ≤ C ↔
      ∀ x : Matrix (Fin m) (Fin n) E,
        OperatorSpace.matrixNorm 𝕜 m n (x.map u) ≤ C * OperatorSpace.matrixNorm 𝕜 m n x := by
  refine ⟨fun h x ↦ (matrixNorm_map_le_semiOpAmplify m n u x).trans
    (mul_le_mul_of_nonneg_right h (OperatorSpace.matrixNorm_nonneg x)),
    fun h ↦ (u.semiOpAmplify m n).opNorm_le_bound hC fun y ↦ ?_⟩
  change OperatorSpace.matrixNorm 𝕜 m n (y.toMatrix.map u) ≤
    C * OperatorSpace.matrixNorm 𝕜 m n y.toMatrix
  exact h y.toMatrix

private lemma norm_semiOpAmplify_le_mul (m n : ℕ) (u : E →SL[σ] F) :
    ‖u.semiOpAmplify m n‖ ≤ (m : ℝ) * (n : ℝ) * ‖u‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)) (norm_nonneg u)) _

/-- Dimensional monotonicity of semilinear amplification operator norms:
`‖u.semiOpAmplify m n‖ ≤ ‖u.semiOpAmplify m' n'‖` whenever `m ≤ m'` and `n ≤ n'`. -/
theorem norm_semiOpAmplify_mono {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (u : E →SL[σ] F) :
    ‖u.semiOpAmplify m n‖ ≤ ‖u.semiOpAmplify m' n'‖ := by
  rw [norm_semiOpAmplify_le_iff u (norm_nonneg _)]
  intro x
  calc OperatorSpace.matrixNorm 𝕜 m n (x.map u)
      = OperatorSpace.matrixNorm 𝕜 m' n' (OperatorSpace.padMatrix hm hn (x.map u)) :=
        (OperatorSpace.matrixNorm_padMatrix hm hn (x.map u)).symm
    _ = OperatorSpace.matrixNorm 𝕜 m' n' ((OperatorSpace.padMatrix hm hn x).map u) := by
        rw [OperatorSpace.map_padMatrix]
    _ ≤ ‖u.semiOpAmplify m' n'‖ *
          OperatorSpace.matrixNorm 𝕜 m' n' (OperatorSpace.padMatrix hm hn x) :=
        matrixNorm_map_le_semiOpAmplify m' n' u _
    _ = ‖u.semiOpAmplify m' n'‖ * OperatorSpace.matrixNorm 𝕜 m n x := by
        rw [OperatorSpace.matrixNorm_padMatrix]

/-- At level `(1, 1)`, the semilinear amplification operator norm coincides with `‖u‖`. -/
@[simp] theorem norm_semiOpAmplify_one_one (u : E →SL[σ] F) :
    ‖u.semiOpAmplify 1 1‖ = ‖u‖ := by
  refine le_antisymm (by simpa using norm_semiOpAmplify_le_mul 1 1 u)
    (u.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_)
  have h := matrixNorm_map_le_semiOpAmplify 1 1 u (Matrix.of fun _ _ ↦ v)
  rw [OperatorSpace.matrixNorm_one_one_eq, OperatorSpace.matrixNorm_one_one] at h
  simpa using h

/-- For `m, n ≥ 1`, `‖u‖` is bounded above by `‖u.semiOpAmplify m n‖`. -/
theorem norm_le_semiOpAmplify {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (u : E →SL[σ] F) :
    ‖u‖ ≤ ‖u.semiOpAmplify m n‖ := by
  rw [← norm_semiOpAmplify_one_one u]
  exact norm_semiOpAmplify_mono hm hn u

/-- For a `𝕜`-linear map `u : E →L[𝕜] F`, `u.semiOpAmplify m n` agrees with `u.opAmplify m n`. -/
theorem semiOpAmplify_eq_opAmplify (m n : ℕ) (u : E →L[𝕜] F) :
    u.semiOpAmplify m n = u.opAmplify m n := by
  ext1 y
  apply OpMatrix.ext
  rfl

/-- Extended completely bounded norm `‖u‖_cb ∈ [0, ∞]` of a continuous `σ`-semilinear map
`u : E →SL[σ] F`. -/
@[expose] def semiEcbNorm (u : E →SL[σ] F) : ℝ≥0∞ := ⨆ n : ℕ, (‖u.semiOpAmplify n n‖₊ : ℝ≥0∞)

/-- Definitional unfolding of `ContinuousLinearMap.semiEcbNorm`. -/
theorem semiEcbNorm_def (u : E →SL[σ] F) :
    u.semiEcbNorm = ⨆ n : ℕ, (‖u.semiOpAmplify n n‖₊ : ℝ≥0∞) := rfl

private lemma iSup_semiOpAmplify_eq_semiEcbNorm (u : E →SL[σ] F) :
    (⨆ (m : ℕ) (n : ℕ), (‖u.semiOpAmplify m n‖₊ : ℝ≥0∞)) = u.semiEcbNorm := by
  refine le_antisymm (iSup₂_le fun m n ↦ ?_)
    (iSup_le fun n ↦ le_iSup₂ (f := fun a b : ℕ ↦ (‖u.semiOpAmplify a b‖₊ : ℝ≥0∞)) n n)
  have hmono : (‖u.semiOpAmplify m n‖₊ : ℝ≥0∞) ≤ ‖u.semiOpAmplify (max m n) (max m n)‖₊ := by
    exact_mod_cast norm_semiOpAmplify_mono (le_max_left m n) (le_max_right m n) u
  exact hmono.trans (le_iSup (fun k : ℕ ↦ (‖u.semiOpAmplify k k‖₊ : ℝ≥0∞)) (max m n))

/-- Every rectangular `(m, n)` semilinear amplification `nnnorm` is bounded by `u.semiEcbNorm`. -/
theorem le_semiEcbNorm_semiOpAmplify (m n : ℕ) (u : E →SL[σ] F) :
    (‖u.semiOpAmplify m n‖₊ : ℝ≥0∞) ≤ u.semiEcbNorm := by
  rw [← iSup_semiOpAmplify_eq_semiEcbNorm]
  exact le_iSup₂ (f := fun a b : ℕ ↦ (‖u.semiOpAmplify a b‖₊ : ℝ≥0∞)) m n

/-- The operator `nnnorm` `‖u‖₊` is bounded above by `u.semiEcbNorm` in `ℝ≥0∞`. -/
theorem nnnorm_le_semiEcbNorm (u : E →SL[σ] F) : (‖u‖₊ : ℝ≥0∞) ≤ u.semiEcbNorm := by
  have h := le_semiEcbNorm_semiOpAmplify 1 1 u
  have h1 : (‖u.semiOpAmplify 1 1‖₊ : ℝ≥0∞) = ‖u‖₊ := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_semiOpAmplify_one_one, ← coe_nnNorm,
      ENNReal.ofReal_coe_nnreal]
  rwa [h1] at h

/-- Submultiplicativity of `semiEcbNorm` under composition of semilinear maps. -/
theorem semiEcbNorm_comp_le [RingHomCompTriple σ τ ρ] (v : F →SL[τ] G) (u : E →SL[σ] F) :
    (v.comp u).semiEcbNorm ≤ v.semiEcbNorm * u.semiEcbNorm := by
  refine iSup_le fun n ↦ ?_
  have h1 : (‖(v.comp u).semiOpAmplify n n‖₊ : ℝ≥0∞) ≤
      (‖v.semiOpAmplify n n‖₊ : ℝ≥0∞) * ‖u.semiOpAmplify n n‖₊ := by
    rw [semiOpAmplify_comp, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact (v.semiOpAmplify n n).opNorm_comp_le (u.semiOpAmplify n n)
  exact h1.trans (mul_le_mul' (le_semiEcbNorm_semiOpAmplify n n v)
    (le_semiEcbNorm_semiOpAmplify n n u))

/-- For a `𝕜`-linear map `u : E →L[𝕜] F`, `u.semiEcbNorm` equals `u.ecbNorm`. -/
theorem semiEcbNorm_eq_ecbNorm (u : E →L[𝕜] F) : u.semiEcbNorm = u.ecbNorm := by
  simp only [semiEcbNorm_def, ecbNorm_def]
  exact iSup_congr fun n ↦ by rw [semiOpAmplify_eq_opAmplify]

end SemiAmplify

section SemiPredicates

/-- A continuous `σ`-semilinear map `u : E →SL[σ] F` between operator spaces over `𝕜` is
completely bounded if `u.semiEcbNorm < ⊤`. -/
@[expose] def IsSemiCompletelyBounded (𝕜 : Type*) [RCLike 𝕜] {σ : 𝕜 →+* 𝕜} {E F : Type*}
    [RingHomIsometric σ]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
    (u : E →SL[σ] F) : Prop :=
  u.semiEcbNorm < ⊤

/-- A continuous `σ`-semilinear map `u : E →SL[σ] F` is a complete contraction if
`u.semiEcbNorm ≤ 1`. -/
@[expose] def IsSemiCompleteContraction (𝕜 : Type*) [RCLike 𝕜] {σ : 𝕜 →+* 𝕜} {E F : Type*}
    [RingHomIsometric σ]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]
    (u : E →SL[σ] F) : Prop :=
  u.semiEcbNorm ≤ 1

variable {𝕜 : Type*} [RCLike 𝕜] {σ : 𝕜 →+* 𝕜} {E F : Type*} [RingHomIsometric σ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [OperatorSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [OperatorSpace 𝕜 F]

/-- Characterization of `IsSemiCompletelyBounded` via `u.semiEcbNorm < ⊤`. -/
@[simp, grind =] theorem isSemiCompletelyBounded_iff_semiEcbNorm_lt_top (u : E →SL[σ] F) :
    u.IsSemiCompletelyBounded 𝕜 ↔ u.semiEcbNorm < ⊤ := Iff.rfl

/-- Characterization of `IsSemiCompleteContraction` via `u.semiEcbNorm ≤ 1`. -/
@[simp, grind =] theorem isSemiCompleteContraction_iff (u : E →SL[σ] F) :
    u.IsSemiCompleteContraction 𝕜 ↔ u.semiEcbNorm ≤ 1 := Iff.rfl

/-- A continuous semilinear map is a complete contraction if and only if every `(m, n)` matrix
amplification is contractive in `OperatorSpace.matrixNorm`. -/
theorem isSemiCompleteContraction_iff_forall_matrixNorm_le (u : E →SL[σ] F) :
    u.IsSemiCompleteContraction 𝕜 ↔
      ∀ (m n : ℕ) (x : Matrix (Fin m) (Fin n) E),
        OperatorSpace.matrixNorm 𝕜 m n (x.map u) ≤ OperatorSpace.matrixNorm 𝕜 m n x := by
  rw [isSemiCompleteContraction_iff, ← iSup_semiOpAmplify_eq_semiEcbNorm, iSup₂_le_iff]
  refine ⟨fun h m n x ↦ ?_, fun h m n ↦ ?_⟩
  · have hmn : ‖u.semiOpAmplify m n‖ ≤ 1 := by exact_mod_cast h m n
    simpa only [one_mul] using (norm_semiOpAmplify_le_iff u zero_le_one).mp hmn x
  · have hmn : ‖u.semiOpAmplify m n‖ ≤ 1 :=
      (norm_semiOpAmplify_le_iff u zero_le_one).mpr fun x ↦ by simpa only [one_mul] using h m n x
    exact_mod_cast hmn

/-- Every semilinear complete contraction is completely bounded. -/
theorem IsSemiCompleteContraction.isSemiCompletelyBounded {u : E →SL[σ] F}
    (hu : u.IsSemiCompleteContraction 𝕜) : u.IsSemiCompletelyBounded 𝕜 :=
  hu.trans_lt ENNReal.one_lt_top

end SemiPredicates

section TwistedAdjointSum

/-- Given a continuous conjugate-linear map `α : A →SL[starRingEnd ℂ] A` and a continuous
`ℂ`-linear map `θ : A →L[ℂ] B` into a non-unital C⋆-algebra `B`, the twisted adjoint sum
`Λ : A →L[ℂ] B` sends `f ↦ θ f + star (θ (α f))`. -/
@[expose] def twistedAdjointSum {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {B : Type*} [NonUnitalCStarAlgebra B]
    (α : A →SL[starRingEnd ℂ] A) (θ : A →L[ℂ] B) : A →L[ℂ] B where
  toFun f := θ f + star (θ (α f))
  map_add' f g := by
    simp only [map_add, star_add]
    abel
  map_smul' c f := by
    simp only [map_smul, map_smulₛₗ, starRingEnd_apply, star_smul, star_star, RingHom.id_apply,
      smul_add]
  cont := θ.continuous.add (continuous_star.comp (θ.continuous.comp α.continuous))

/-- Unapplied function equality for `ContinuousLinearMap.twistedAdjointSum`. -/
theorem twistedAdjointSum_def {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {B : Type*} [NonUnitalCStarAlgebra B]
    (α : A →SL[starRingEnd ℂ] A) (θ : A →L[ℂ] B) :
    (twistedAdjointSum α θ : A → B) = fun f ↦ θ f + star (θ (α f)) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.twistedAdjointSum α θ` at `f` is
`θ f + star (θ (α f))`. -/
@[simp, grind =] theorem twistedAdjointSum_apply {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] {B : Type*} [NonUnitalCStarAlgebra B]
    (α : A →SL[starRingEnd ℂ] A) (θ : A →L[ℂ] B) (f : A) :
    twistedAdjointSum α θ f = θ f + star (θ (α f)) := rfl

end TwistedAdjointSum

end ContinuousLinearMap

/-! ### 3. Faithful Euclidean Representation of `CStarMatrix` -/

namespace CStarMatrix

/-- Canonical unital `⋆`-homomorphism identifying `CStarMatrix (Fin n) (Fin n) ℂ` with
bounded linear operators on `EuclideanSpace ℂ (Fin n)`. -/
@[expose] def toEuclideanCLMHom (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  ((ofMatrixStarAlgEquiv (n := Fin n) (A := ℂ)).symm.trans Matrix.toEuclideanCLM).toStarAlgHom

/-- Definitional unfolding of `CStarMatrix.toEuclideanCLMHom`. -/
theorem toEuclideanCLMHom_def (n : ℕ) :
    toEuclideanCLMHom n =
      ((ofMatrixStarAlgEquiv (n := Fin n) (A := ℂ)).symm.trans
        Matrix.toEuclideanCLM).toStarAlgHom := rfl

/-- Pointwise evaluation of `CStarMatrix.toEuclideanCLMHom` agrees with `Matrix.toEuclideanCLM`. -/
@[simp, grind =] theorem toEuclideanCLMHom_apply (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) ℂ) :
    toEuclideanCLMHom n M = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (ofMatrix.symm M) := rfl

/-- The Euclidean operator representation `CStarMatrix.toEuclideanCLMHom n` is injective. -/
theorem injective_toEuclideanCLMHom (n : ℕ) :
    Function.Injective (toEuclideanCLMHom n) :=
  ((ofMatrixStarAlgEquiv (n := Fin n) (A := ℂ)).symm.trans Matrix.toEuclideanCLM).injective

/-- The Euclidean operator representation `CStarMatrix.toEuclideanCLMHom n` is an isometry. -/
theorem isometry_toEuclideanCLMHom (n : ℕ) :
    Isometry (toEuclideanCLMHom n) :=
  StarAlgEquiv.isometry ((ofMatrixStarAlgEquiv (n := Fin n) (A := ℂ)).symm.trans
    Matrix.toEuclideanCLM)

/-- The Euclidean operator representation `CStarMatrix.toEuclideanCLMHom n` is a complete linear
isometry into `EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)`. -/
theorem isCompleteLinearIsometry_toEuclideanCLMHom (n : ℕ) :
    (ContinuousLinearMap.mk (toEuclideanCLMHom n).toLinearMap
      (isometry_toEuclideanCLMHom n).continuous).IsCompleteLinearIsometry ℂ := by
  have heq : ContinuousLinearMap.mk (toEuclideanCLMHom n).toLinearMap
        (isometry_toEuclideanCLMHom n).continuous =
      (toEuclideanCLMHom n).toNonUnitalStarAlgHom.toContinuousLinearMap := by
    ext1 M
    change (toEuclideanCLMHom n) M =
      (toEuclideanCLMHom n).toNonUnitalStarAlgHom.toContinuousLinearMap M
    rw [NonUnitalStarAlgHom.coe_toContinuousLinearMap]
    rfl
  rw [heq]
  exact (toEuclideanCLMHom n).toNonUnitalStarAlgHom.isCompleteLinearIsometry_representation
    (injective_toEuclideanCLMHom n)

end CStarMatrix

/-! ### 4. Canonical Operator Space Structure on Uniform Algebras -/

namespace BanachFunctionAlgebra

section ContinuousMapInstance

/-- The full function algebra `C(X, ℂ)` on a compact Hausdorff space `X` viewed as a
`BanachFunctionAlgebra X`. -/
@[expose] def continuousMap (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    BanachFunctionAlgebra X where
  carrier := ⊤
  separatesPoints x y hxy := by
    obtain ⟨f, hfx, hfy, _⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hxy)
    refine ⟨⟨fun p ↦ (f p : ℂ), Complex.continuous_ofReal.comp f.continuous⟩, trivial, ?_⟩
    have hx : (f x : ℂ) = 0 := by simp [hfx (Set.mem_singleton x)]
    have hy : (f y : ℂ) = 1 := by simp [hfy (Set.mem_singleton y)]
    change (f x : ℂ) ≠ (f y : ℂ)
    rw [hx, hy]
    exact zero_ne_one
  normedCommRing := inferInstance
  normedAlgebra := inferInstance
  completeSpace := isClosed_univ.completeSpace_coe

/-- The full function algebra `BanachFunctionAlgebra.continuousMap X` is a uniform algebra. -/
theorem isUniformAlgebra_continuousMap (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : (continuousMap X).IsUniformAlgebra := fun _ ↦ rfl

end ContinuousMapInstance

section UniformOperatorSpace

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- For a uniform algebra `A` on `X`, the canonical embedding `A.toContinuousMap` bundled as a
`ℂ`-linear isometry `A →ₗᵢ[ℂ] C(X, ℂ)`. -/
@[expose] def toContinuousMapLI (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) :
    A →ₗᵢ[ℂ] C(X, ℂ) where
  toLinearMap := A.toContinuousMap.toLinearMap
  norm_map' f := (hA f).symm

/-- Definitional characterization of `BanachFunctionAlgebra.toContinuousMapLI`. -/
theorem toContinuousMapLI_def (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) :
    (A.toContinuousMapLI hA : A → C(X, ℂ)) = A.toContinuousMap := rfl

/-- Pointwise evaluation of `BanachFunctionAlgebra.toContinuousMapLI` equals
`A.toContinuousMap`. -/
@[simp, grind =] theorem toContinuousMapLI_apply (A : BanachFunctionAlgebra X)
    (hA : A.IsUniformAlgebra) (f : A) :
    A.toContinuousMapLI hA f = A.toContinuousMap f := rfl

/-- Canonical operator space structure on a uniform algebra `(A, hA)` obtained by pulling back
the C⋆-operator space structure of `C(X, ℂ)` along `A.toContinuousMapLI hA`. -/
@[expose, instance_reducible] def uniformOperatorSpace (A : BanachFunctionAlgebra X)
    (hA : A.IsUniformAlgebra) : OperatorSpace ℂ A :=
  PaperLib.OperatorSpace.comap CStarAlgebra.instOperatorSpace (A.toContinuousMapLI hA)

/-- The `(m, n)` matrix norm on `A.uniformOperatorSpace hA` is computed via entrywise embedding
into `C(X, ℂ)`. -/
@[simp] theorem matrixNorm_uniformOperatorSpace_apply (A : BanachFunctionAlgebra X)
    (hA : A.IsUniformAlgebra) (m n : ℕ) (F : Matrix (Fin m) (Fin n) A) :
    (A.uniformOperatorSpace hA).matrixNorm m n F =
      OperatorSpace.matrixNorm ℂ m n (F.map (A.toContinuousMapLI hA)) := rfl

/-- Exact `(m, n)` matrix-norm formula for `A.uniformOperatorSpace hA` on a nonempty compact
Hausdorff space `X`: `‖[f_{ij}]‖_{m,n} = sup_{x ∈ X} ‖[f_{ij}(x)]‖_{M_{m,n}(ℂ)}`. -/
theorem matrixNorm_uniformOperatorSpace_eq [Nonempty X] (A : BanachFunctionAlgebra X)
    (hA : A.IsUniformAlgebra) (m n : ℕ) (F : Matrix (Fin m) (Fin n) A) :
    (A.uniformOperatorSpace hA).matrixNorm m n F =
      ⨆ x : X, Matrix.l2OpNorm (F.map fun f ↦ A.toContinuousMap f x) := by
  change OperatorSpace.matrixNorm ℂ m n (F.map (A.toContinuousMapLI hA)) = _
  rw [CStarAlgebra.matrixNorm_continuousMap_eq]
  rfl

/-- On an empty compact Hausdorff space `X`, every matrix over `A.uniformOperatorSpace hA` has
operator-space norm `0`. -/
theorem matrixNorm_uniformOperatorSpace_of_isEmpty [IsEmpty X] (A : BanachFunctionAlgebra X)
    (hA : A.IsUniformAlgebra) (m n : ℕ) (F : Matrix (Fin m) (Fin n) A) :
    (A.uniformOperatorSpace hA).matrixNorm m n F = 0 :=
  CStarAlgebra.matrixNorm_continuousMap_of_isEmpty m n (F.map (A.toContinuousMapLI hA))

/-- Linear isometric equivalence identifying a uniform algebra `A` with its underlying subalgebra
`A.carrier ≤ C(X, ℂ)`. -/
@[expose] def carrierUniformEquiv (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) :
    A ≃ₗᵢ[ℂ] A.carrier where
  toFun f := f.val
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := (hA f).symm

/-- Unapplied function equality for `BanachFunctionAlgebra.carrierUniformEquiv`. -/
theorem carrierUniformEquiv_def (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) :
    (A.carrierUniformEquiv hA : A → A.carrier) = Elem.val := rfl

/-- Pointwise evaluation of `BanachFunctionAlgebra.carrierUniformEquiv` returns `f.val`. -/
@[simp, grind =] theorem carrierUniformEquiv_apply (A : BanachFunctionAlgebra X)
    (hA : A.IsUniformAlgebra) (f : A) :
    A.carrierUniformEquiv hA f = f.val := rfl

/-- Pointwise evaluation of `(A.carrierUniformEquiv hA).symm` wraps `g` as `⟨g⟩`. -/
@[simp] theorem carrierUniformEquiv_symm_apply (A : BanachFunctionAlgebra X)
    (hA : A.IsUniformAlgebra) (g : A.carrier) :
    (A.carrierUniformEquiv hA).symm g = ⟨g⟩ := rfl

/-- Unital `ℂ`-algebra equivalence identifying a uniform algebra `A` with `A.carrier`. -/
@[expose] def carrierUniformAlgEquiv (A : BanachFunctionAlgebra X) (_hA : A.IsUniformAlgebra) :
    A ≃ₐ[ℂ] A.carrier where
  toFun f := f.val
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unapplied function equality for `BanachFunctionAlgebra.carrierUniformAlgEquiv`. -/
theorem carrierUniformAlgEquiv_def (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) :
    (A.carrierUniformAlgEquiv hA : A → A.carrier) = Elem.val := rfl

/-- Pointwise evaluation of `BanachFunctionAlgebra.carrierUniformAlgEquiv` returns `f.val`. -/
@[simp, grind =] theorem carrierUniformAlgEquiv_apply (A : BanachFunctionAlgebra X)
    (hA : A.IsUniformAlgebra) (f : A) :
    A.carrierUniformAlgEquiv hA f = f.val := rfl

/-- Pointwise evaluation of `(A.carrierUniformAlgEquiv hA).symm` wraps `g` as `⟨g⟩`. -/
@[simp] theorem carrierUniformAlgEquiv_symm_apply (A : BanachFunctionAlgebra X)
    (hA : A.IsUniformAlgebra) (g : A.carrier) :
    (A.carrierUniformAlgEquiv hA).symm g = ⟨g⟩ := rfl

/-- The underlying subalgebra `A.carrier` of any uniform algebra `(A, hA)` is norm-closed in
`C(X, ℂ)`. -/
theorem isClosed_carrier_of_isUniformAlgebra (A : BanachFunctionAlgebra X)
    (hA : A.IsUniformAlgebra) : IsClosed (A.carrier : Set C(X, ℂ)) := by
  have : CompleteSpace A.carrier :=
    ((A.carrierUniformEquiv hA).isometry.isUniformInducing.completeSpace_congr
      (A.carrierUniformEquiv hA).surjective).mp inferInstance
  exact completeSpace_coe_iff_isComplete.mp inferInstance |>.isClosed

/-- Compatibility of `A.uniformOperatorSpace hA` with `Subalgebra.instOperatorSpace A.carrier`
at every rectangular matrix level `(m, n)`. -/
theorem matrixNorm_uniformOperatorSpace_eq_carrier (A : BanachFunctionAlgebra X)
    (hA : A.IsUniformAlgebra) (m n : ℕ) (F : Matrix (Fin m) (Fin n) A) :
    (A.uniformOperatorSpace hA).matrixNorm m n F =
      OperatorSpace.matrixNorm ℂ m n (F.map (A.carrierUniformEquiv hA)) := by
  rw [Subalgebra.matrixNorm_apply]
  rfl

/-- Under `A.uniformOperatorSpace hA`, `A.carrierUniformEquiv hA` is a complete linear isometry
onto `A.carrier` equipped with `Subalgebra.instOperatorSpace A.carrier`. -/
theorem isCompleteLinearIsometry_carrierUniformEquiv (A : BanachFunctionAlgebra X)
    (hA : A.IsUniformAlgebra) :
    let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
    (A.carrierUniformEquiv hA).toLinearIsometry.toContinuousLinearMap.IsCompleteLinearIsometry
      ℂ := by
  dsimp only
  intro m n F
  exact (matrixNorm_uniformOperatorSpace_eq_carrier A hA m n F).symm

end UniformOperatorSpace

end BanachFunctionAlgebra

/-! ### 5. The Clouâtre–Ostermann–Ransford Conjecture, Base Cases, and Witnesses -/

namespace OperatorSpace

section Conjecture

/-- **Clouâtre–Ostermann–Ransford Conjecture, Part (i)** (`[COR23]`, Conjecture 1(i)):
for any uniform algebra `A` on a compact Hausdorff space `X`, any contractive unital
conjugate-linear map `α : A →SL[starRingEnd ℂ] A`, and any continuous unital algebra homomorphism
`θ : A →ₐ[ℂ] M_n(ℂ)`, if `Λ(f) = θ(f) + θ(α(f))^*` satisfies `‖Λ‖ ≤ 2`, then `‖θ‖ ≤ 2`. -/
@[expose] def ClouatreOstermannRansfordPartOne : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X), A.IsUniformAlgebra →
    ∀ (α : A →SL[starRingEnd ℂ] A), α 1 = 1 → ‖α‖ ≤ 1 →
    ∀ (n : ℕ) (θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) (hθ : Continuous θ),
      let θCLM : A →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
        ContinuousLinearMap.mk θ.toLinearMap hθ
      let Λ := ContinuousLinearMap.twistedAdjointSum α θCLM
      ‖Λ‖ ≤ 2 → ‖θCLM‖ ≤ 2

/-- Definitional unfolding of `OperatorSpace.ClouatreOstermannRansfordPartOne`. -/
theorem clouatreOstermannRansfordPartOne_def :
    ClouatreOstermannRansfordPartOne.{u} =
      (∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (A : BanachFunctionAlgebra X), A.IsUniformAlgebra →
        ∀ (α : A →SL[starRingEnd ℂ] A), α 1 = 1 → ‖α‖ ≤ 1 →
        ∀ (n : ℕ) (θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) (hθ : Continuous θ),
          let θCLM : A →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
            ContinuousLinearMap.mk θ.toLinearMap hθ
          let Λ := ContinuousLinearMap.twistedAdjointSum α θCLM
          ‖Λ‖ ≤ 2 → ‖θCLM‖ ≤ 2) := rfl

/-- Characterization of `OperatorSpace.ClouatreOstermannRansfordPartOne`. -/
@[grind =] theorem clouatreOstermannRansfordPartOne_iff :
    ClouatreOstermannRansfordPartOne.{u} ↔
      ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (A : BanachFunctionAlgebra X), A.IsUniformAlgebra →
        ∀ (α : A →SL[starRingEnd ℂ] A), α 1 = 1 → ‖α‖ ≤ 1 →
        ∀ (n : ℕ) (θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) (hθ : Continuous θ),
          ‖ContinuousLinearMap.twistedAdjointSum α
            (ContinuousLinearMap.mk θ.toLinearMap hθ)‖ ≤ 2 →
          ‖ContinuousLinearMap.mk θ.toLinearMap hθ‖ ≤ 2 := Iff.rfl

/-- **Clouâtre–Ostermann–Ransford Conjecture, Part (ii)** (`[COR23]`, Conjecture 1(ii)):
under `A.uniformOperatorSpace hA`, for any completely contractive unital conjugate-linear map
`α : A →SL[starRingEnd ℂ] A` and any continuous completely bounded unital algebra homomorphism
`θ : A →ₐ[ℂ] M_n(ℂ)`, if `Λ(f) = θ(f) + θ(α(f))^*` satisfies `‖Λ‖_cb ≤ 2`, then
`‖θ‖_cb ≤ 2`. -/
@[expose] def ClouatreOstermannRansfordPartTwo : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra),
    let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
    ∀ (α : A →SL[starRingEnd ℂ] A), α 1 = 1 → α.IsSemiCompleteContraction ℂ →
    ∀ (n : ℕ) (θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) (hθ : Continuous θ),
      let θCLM : A →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
        ContinuousLinearMap.mk θ.toLinearMap hθ
      let Λ := ContinuousLinearMap.twistedAdjointSum α θCLM
      θCLM.IsCompletelyBounded ℂ → Λ.ecbNorm ≤ 2 → θCLM.ecbNorm ≤ 2

/-- Definitional unfolding of `OperatorSpace.ClouatreOstermannRansfordPartTwo`. -/
theorem clouatreOstermannRansfordPartTwo_def :
    ClouatreOstermannRansfordPartTwo.{u} =
      (∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra),
        let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
        ∀ (α : A →SL[starRingEnd ℂ] A), α 1 = 1 → α.IsSemiCompleteContraction ℂ →
        ∀ (n : ℕ) (θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) (hθ : Continuous θ),
          let θCLM : A →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
            ContinuousLinearMap.mk θ.toLinearMap hθ
          let Λ := ContinuousLinearMap.twistedAdjointSum α θCLM
          θCLM.IsCompletelyBounded ℂ → Λ.ecbNorm ≤ 2 → θCLM.ecbNorm ≤ 2) := rfl

/-- Characterization of `OperatorSpace.ClouatreOstermannRansfordPartTwo`. -/
@[grind =] theorem clouatreOstermannRansfordPartTwo_iff :
    ClouatreOstermannRansfordPartTwo.{u} ↔
      ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra),
        let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
        ∀ (α : A →SL[starRingEnd ℂ] A), α 1 = 1 → α.IsSemiCompleteContraction ℂ →
        ∀ (n : ℕ) (θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) (hθ : Continuous θ),
          (ContinuousLinearMap.mk θ.toLinearMap hθ).IsCompletelyBounded ℂ →
          (ContinuousLinearMap.twistedAdjointSum α
            (ContinuousLinearMap.mk θ.toLinearMap hθ)).ecbNorm ≤ 2 →
          (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm ≤ 2 := Iff.rfl

/-- **The Clouâtre–Ostermann–Ransford Conjecture** (`[COR23]`, Conjecture 1): conjunction of the
norm bound (`ClouatreOstermannRansfordPartOne`) and the completely bounded norm bound
(`ClouatreOstermannRansfordPartTwo`). -/
@[expose] def ClouatreOstermannRansfordConjecture : Prop :=
  ClouatreOstermannRansfordPartOne.{u} ∧ ClouatreOstermannRansfordPartTwo.{u}

/-- Definitional unfolding of `OperatorSpace.ClouatreOstermannRansfordConjecture`. -/
theorem clouatreOstermannRansfordConjecture_def :
    ClouatreOstermannRansfordConjecture.{u} =
      (ClouatreOstermannRansfordPartOne.{u} ∧ ClouatreOstermannRansfordPartTwo.{u}) := rfl

/-- Characterization of `OperatorSpace.ClouatreOstermannRansfordConjecture`. -/
@[grind =] theorem clouatreOstermannRansfordConjecture_iff :
    ClouatreOstermannRansfordConjecture.{u} ↔
      ClouatreOstermannRansfordPartOne.{u} ∧ ClouatreOstermannRansfordPartTwo.{u} := Iff.rfl

end Conjecture

section BaseCases

/-- Base case (`⋆`-homomorphisms on `C(X, ℂ)`): every unital `⋆`-algebra homomorphism
`θ : C(X, ℂ) →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ` is contractive, hence `‖θ‖ ≤ 2`. -/
theorem norm_le_two_of_starAlgHom {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {n : ℕ} (θ : C(X, ℂ) →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) :
    ‖θ.toNonUnitalStarAlgHom.toContinuousLinearMap‖ ≤ 2 := by
  have h1 : ‖θ.toNonUnitalStarAlgHom.toContinuousLinearMap‖ ≤ 1 :=
    NonUnitalStarAlgHom.norm_toContinuousLinearMap_le θ.toNonUnitalStarAlgHom
  linarith

/-- Base case (`⋆`-homomorphisms on `C(X, ℂ)`, CB norm): every unital `⋆`-algebra homomorphism
`θ : C(X, ℂ) →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ` is completely contractive, hence
`θ.ecbNorm ≤ 2`. -/
theorem ecbNorm_le_two_of_starAlgHom {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {n : ℕ} (θ : C(X, ℂ) →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) :
    θ.toNonUnitalStarAlgHom.toContinuousLinearMap.ecbNorm ≤ 2 := by
  have h1 : θ.toNonUnitalStarAlgHom.toContinuousLinearMap.ecbNorm ≤ 1 :=
    (ContinuousLinearMap.isCompleteContraction_iff _).mp
      θ.toNonUnitalStarAlgHom.isCompleteContraction_toContinuousLinearMap
  exact h1.trans one_le_two

/-- Base case (`Subsingleton` domain): when `[Subsingleton A]`, every continuous `θ` vanishes
and hence satisfies `‖θ‖ ≤ 2`. -/
theorem norm_le_two_of_subsingleton {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X) [Subsingleton A] (n : ℕ)
    (θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) (hθ : Continuous θ) :
    ‖ContinuousLinearMap.mk θ.toLinearMap hθ‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun f ↦ by
    rw [Subsingleton.elim f 0]
    simp

/-- Base case (`Subsingleton` domain, CB norm): when `[Subsingleton A]`, every continuous `θ`
vanishes and hence satisfies `θ.ecbNorm ≤ 2`. -/
theorem ecbNorm_le_two_of_subsingleton {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) [Subsingleton A]
    (n : ℕ) (θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) (hθ : Continuous θ) :
    let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
    (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm ≤ 2 := by
  dsimp only
  let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
  have h0 : ContinuousLinearMap.mk θ.toLinearMap hθ = 0 := by
    ext f; rw [Subsingleton.elim f 0]; simp
  rw [h0, @ContinuousLinearMap.ecbNorm_zero]
  exact zero_le_two

/-- Base case (`n = 0`): for `0 × 0` matrices, every continuous homomorphism has norm `0 ≤ 2`. -/
theorem norm_le_two_of_fin_zero {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X) (θ : A →ₐ[ℂ] CStarMatrix (Fin 0) (Fin 0) ℂ)
    (hθ : Continuous θ) :
    ‖ContinuousLinearMap.mk θ.toLinearMap hθ‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun f ↦ by
    have h0 : θ f = 0 := by ext i; exact i.elim0
    change ‖θ f‖ ≤ 2 * ‖f‖
    rw [h0, norm_zero]
    positivity

/-- Base case (`n = 0`, CB norm): for `0 × 0` matrices, every continuous homomorphism has
`ecbNorm = 0 ≤ 2`. -/
theorem ecbNorm_le_two_of_fin_zero {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    (θ : A →ₐ[ℂ] CStarMatrix (Fin 0) (Fin 0) ℂ) (hθ : Continuous θ) :
    let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
    (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm ≤ 2 := by
  dsimp only
  let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
  have h0 : ContinuousLinearMap.mk θ.toLinearMap hθ = 0 := by
    ext f i; exact i.elim0
  rw [h0, @ContinuousLinearMap.ecbNorm_zero]
  exact zero_le_two

private noncomputable def scalarMatrixStarHom (n : ℕ) :
    ℂ →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ where
  toFun c := c • 1
  map_one' := one_smul ℂ 1
  map_mul' a b := by rw [smul_mul_smul_comm, mul_one]
  map_zero' := zero_smul ℂ 1
  map_add' a b := add_smul a b 1
  commutes' c := by
    change c • (1 : CStarMatrix (Fin n) (Fin n) ℂ) = algebraMap ℂ _ c
    rw [Algebra.algebraMap_eq_smul_one]
  map_star' c := by rw [star_smul, star_one]

/-- Base case (scalar homomorphisms): any homomorphism `θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ`
factoring as `f ↦ ψ f • 1` through a character `ψ : A →ₐ[ℂ] ℂ` is contractive, hence `‖θ‖ ≤ 2`.
-/
theorem norm_le_two_of_scalar_algHom {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X) (n : ℕ)
    (θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) (hθ : Continuous θ)
    (ψ : A →ₐ[ℂ] ℂ) (hfact : ∀ f : A, θ f = ψ f • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) :
    ‖ContinuousLinearMap.mk θ.toLinearMap hθ‖ ≤ 2 := by
  have h1 : ‖ContinuousLinearMap.mk θ.toLinearMap hθ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]
    change ‖θ f‖ ≤ ‖f‖
    rw [hfact f, norm_smul]
    have hψ : ‖ψ f‖ ≤ ‖f‖ := NonUnitalAlgHom.norm_apply_le_self ψ.toNonUnitalAlgHom f
    have h1_le : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h0 : (1 : CStarMatrix (Fin 0) (Fin 0) ℂ) = 0 := by ext i; exact i.elim0
        rw [h0, norm_zero]
        exact zero_le_one
      · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        rw [norm_one]
    exact (mul_le_mul hψ h1_le (norm_nonneg _) (norm_nonneg f)).trans_eq (mul_one _)
  linarith

/-- Base case (scalar homomorphisms, CB norm): any homomorphism
`θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ` factoring as `f ↦ ψ f • 1` through a character
`ψ : A →ₐ[ℂ] ℂ` is completely contractive, hence `θ.ecbNorm ≤ 2`. -/
theorem ecbNorm_le_two_of_scalar_algHom {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra) (n : ℕ)
    (θ : A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) ℂ) (hθ : Continuous θ)
    (ψ : A →ₐ[ℂ] ℂ) (hfact : ∀ f : A, θ f = ψ f • (1 : CStarMatrix (Fin n) (Fin n) ℂ)) :
    let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
    (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm ≤ 2 := by
  let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
  have hψ_bound : ∀ f : A, ‖ψ.toLinearMap f‖ ≤ 1 * ‖f‖ := fun f ↦ by
    rw [one_mul]
    exact NonUnitalAlgHom.norm_apply_le_self ψ.toNonUnitalAlgHom f
  let ψCLM : A →L[ℂ] ℂ := LinearMap.mkContinuous ψ.toLinearMap 1 hψ_bound
  let ιCLM : ℂ →L[ℂ] CStarMatrix (Fin n) (Fin n) ℂ :=
    (scalarMatrixStarHom n).toNonUnitalStarAlgHom.toContinuousLinearMap
  have hcomp : ContinuousLinearMap.mk θ.toLinearMap hθ = ιCLM.comp ψCLM := by
    ext1 f
    change θ f = ιCLM (ψCLM f)
    dsimp only [ιCLM, ψCLM]
    rw [NonUnitalStarAlgHom.coe_toContinuousLinearMap]
    exact hfact f
  have hψ_le : ψCLM.ecbNorm ≤ 1 := by
    rw [ContinuousLinearMap.ecbNorm_to_self]
    exact_mod_cast LinearMap.mkContinuous_norm_le ψ.toLinearMap zero_le_one hψ_bound
  have hι_le : ιCLM.ecbNorm ≤ 1 :=
    (ContinuousLinearMap.isCompleteContraction_iff _).mp
      (scalarMatrixStarHom n).toNonUnitalStarAlgHom.isCompleteContraction_toContinuousLinearMap
  have h1 : (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm ≤ 1 := by
    rw [hcomp]
    exact (ιCLM.ecbNorm_comp_le ψCLM).trans ((mul_le_mul' hι_le hψ_le).trans_eq (mul_one _))
  exact h1.trans one_le_two

private def finOneToScalarAlgHom {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : BanachFunctionAlgebra X} (θ : A →ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ) :
    A →ₐ[ℂ] ℂ :=
  ((CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm.toAlgEquiv.toAlgHom).comp θ

private lemma finOne_eq_smul_one {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A : BanachFunctionAlgebra X} (θ : A →ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ) (f : A) :
    θ f = finOneToScalarAlgHom θ f • (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  change θ f 0 0 = (θ f 0 0) • (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) 0 0
  simp

/-- Base case (`n = 1`): every continuous unital homomorphism
`θ : A →ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ` is a scalar character and hence satisfies `‖θ‖ ≤ 2`. -/
theorem norm_le_two_of_fin_one {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X) (θ : A →ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ)
    (hθ : Continuous θ) :
    ‖ContinuousLinearMap.mk θ.toLinearMap hθ‖ ≤ 2 :=
  norm_le_two_of_scalar_algHom A 1 θ hθ (finOneToScalarAlgHom θ) (finOne_eq_smul_one θ)

/-- Base case (`n = 1`, CB norm): every continuous unital homomorphism
`θ : A →ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ` satisfies `θ.ecbNorm ≤ 2`. -/
theorem ecbNorm_le_two_of_fin_one {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : BanachFunctionAlgebra X) (hA : A.IsUniformAlgebra)
    (θ : A →ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ) (hθ : Continuous θ) :
    let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
    (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm ≤ 2 :=
  ecbNorm_le_two_of_scalar_algHom A hA 1 θ hθ (finOneToScalarAlgHom θ) (finOne_eq_smul_one θ)

end BaseCases

section Witnesses

private def boolStarCLM :
    BanachFunctionAlgebra.continuousMap Bool →SL[starRingEnd ℂ]
      BanachFunctionAlgebra.continuousMap Bool :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨⟨star (f.val : C(Bool, ℂ)), trivial⟩⟩
      map_add' := fun f g ↦ BanachFunctionAlgebra.Elem.ext <| Subtype.ext <| by
        change star ((f.val : C(Bool, ℂ)) + (g.val : C(Bool, ℂ))) = _
        exact star_add _ _
      map_smul' := fun c f ↦ BanachFunctionAlgebra.Elem.ext <| Subtype.ext <| by
        change star (c • (f.val : C(Bool, ℂ))) = starRingEnd ℂ c • star (f.val : C(Bool, ℂ))
        exact star_smul c (f.val : C(Bool, ℂ)) }
    1 fun f ↦ by
      rw [one_mul]
      change ‖star (f.val : C(Bool, ℂ))‖ ≤ ‖(f.val : C(Bool, ℂ))‖
      rw [norm_star]

private lemma boolStarCLM_apply (f : BanachFunctionAlgebra.continuousMap Bool) (b : Bool) :
    (BanachFunctionAlgebra.continuousMap Bool).toContinuousMap (boolStarCLM f) b =
      star ((BanachFunctionAlgebra.continuousMap Bool).toContinuousMap f b) := rfl

private lemma boolStarCLM_one : boolStarCLM 1 = 1 := by
  ext1; apply Subtype.ext; ext b
  change star (((1 : BanachFunctionAlgebra.continuousMap Bool).val : C(Bool, ℂ)) b) = 1
  simp

private lemma norm_boolStarCLM_le : ‖boolStarCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma isSemiCompleteContraction_boolStarCLM :
    let A := BanachFunctionAlgebra.continuousMap Bool
    let _ : OperatorSpace ℂ A :=
      A.uniformOperatorSpace (BanachFunctionAlgebra.isUniformAlgebra_continuousMap Bool)
    boolStarCLM.IsSemiCompleteContraction ℂ := by
  let A := BanachFunctionAlgebra.continuousMap Bool
  let hA := BanachFunctionAlgebra.isUniformAlgebra_continuousMap Bool
  let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
  rw [ContinuousLinearMap.isSemiCompleteContraction_iff_forall_matrixNorm_le]
  intro m n F
  rw [A.matrixNorm_uniformOperatorSpace_eq hA, A.matrixNorm_uniformOperatorSpace_eq hA]
  refine le_of_eq <| iSup_congr fun b ↦ ?_
  have hmat : (F.map boolStarCLM).map (fun f ↦ A.toContinuousMap f b) =
      (F.map fun f ↦ A.toContinuousMap f b).map star := by
    ext i j; rfl
  rw [hmat, Matrix.l2OpNorm_map_star]

private def boolDiagStarHom :
    C(Bool, ℂ) →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ where
  toFun g := CStarMatrix.ofMatrix (Matrix.diagonal ![g false, g true])
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' f g := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.mul_apply, Fin.sum_univ_two]
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' f g := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  commutes' c := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.algebraMap_apply]
  map_star' f := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.star_apply]

private def boolDiagAlgHom :
    BanachFunctionAlgebra.continuousMap Bool →ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
  boolDiagStarHom.toAlgHom.comp (BanachFunctionAlgebra.continuousMap Bool).toContinuousMap

private lemma continuous_boolDiagAlgHom : Continuous boolDiagAlgHom := by
  have hcont : Continuous boolDiagStarHom := by
    have hnorm : ∀ g : C(Bool, ℂ), ‖boolDiagStarHom g‖ ≤ 1 * ‖g‖ := fun g ↦ by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le boolDiagStarHom.toNonUnitalStarAlgHom g
    exact (boolDiagStarHom.toLinearMap.mkContinuous 1 hnorm).continuous
  have hcont2 : Continuous (BanachFunctionAlgebra.continuousMap Bool).toContinuousMap :=
    ((BanachFunctionAlgebra.continuousMap Bool).toContinuousMapLI
      (BanachFunctionAlgebra.isUniformAlgebra_continuousMap Bool)).continuous
  exact hcont.comp hcont2

private def boolObliqueP : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 4; 0, 0]

private lemma boolObliqueP_mul_self : boolObliqueP * boolObliqueP = boolObliqueP := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boolObliqueP, Matrix.mul_apply, Fin.sum_univ_two]

private def boolObliqueAlgHom :
    BanachFunctionAlgebra.continuousMap Bool →ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ where
  toFun f :=
    let A := BanachFunctionAlgebra.continuousMap Bool
    CStarMatrix.ofMatrix
      ((A.toContinuousMap f false) • boolObliqueP +
        (A.toContinuousMap f true) • (1 - boolObliqueP))
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [boolObliqueP]
  map_mul' f g := by
    let A := BanachFunctionAlgebra.continuousMap Bool
    set a₁ := A.toContinuousMap f false
    set b₁ := A.toContinuousMap f true
    set a₂ := A.toContinuousMap g false
    set b₂ := A.toContinuousMap g true
    have h1P : boolObliqueP * (1 - boolObliqueP) = 0 := by
      rw [mul_sub, mul_one, boolObliqueP_mul_self, sub_self]
    have hP1 : (1 - boolObliqueP) * boolObliqueP = 0 := by
      rw [sub_mul, one_mul, boolObliqueP_mul_self, sub_self]
    have h11 : (1 - boolObliqueP) * (1 - boolObliqueP) = 1 - boolObliqueP := by
      rw [sub_mul, one_mul, mul_sub, mul_one, boolObliqueP_mul_self, sub_self, sub_zero]
    have hmul :
        (a₁ • boolObliqueP + b₁ • (1 - boolObliqueP)) *
          (a₂ • boolObliqueP + b₂ • (1 - boolObliqueP)) =
        (a₁ * a₂) • boolObliqueP + (b₁ * b₂) • (1 - boolObliqueP) := by
      rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
        smul_mul_smul_comm, smul_mul_smul_comm, boolObliqueP_mul_self, h1P, hP1, h11,
        smul_zero, smul_zero, add_zero, zero_add]
    change CStarMatrix.ofMatrix
      ((a₁ * a₂) • boolObliqueP + (b₁ * b₂) • (1 - boolObliqueP)) = _
    rw [← hmul]
    rfl
  map_zero' := by
    ext i j
    change (0 : C(Bool, ℂ)) false * boolObliqueP i j +
      (0 : C(Bool, ℂ)) true * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j - boolObliqueP i j) = 0
    simp
  map_add' f g := by
    ext i j; simp [add_smul]; ring
  commutes' c := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [boolObliqueP, CStarMatrix.algebraMap_apply]

private lemma continuous_boolObliqueAlgHom : Continuous boolObliqueAlgHom := by
  let A := BanachFunctionAlgebra.continuousMap Bool
  have hev : ∀ b : Bool, Continuous fun f : A ↦ A.toContinuousMap f b := fun b ↦
    AddMonoidHomClass.continuous_of_bound (A.evalAlgHom b) 1 fun f ↦ by
      rw [one_mul, A.evalAlgHom_apply]
      exact (ContinuousMap.norm_coe_le_norm (A.toContinuousMap f) b).trans (A.supNorm_le_norm f)
  have hmat : Continuous fun f : A ↦
      (A.toContinuousMap f false) • boolObliqueP +
        (A.toContinuousMap f true) • (1 - boolObliqueP) :=
    ((hev false).smul continuous_const).add ((hev true).smul continuous_const)
  exact CStarMatrix.ofMatrixL.continuous.comp hmat

/-- **Joint satisfiability witness for the Clouâtre–Ostermann–Ransford Conjecture**: on the
nontrivial uniform algebra `C(Bool, ℂ)` with `α = star` and the diagonal representation
`θ(f) = diag(f(false), f(true)) : M_2(ℂ)`, every hypothesis of Parts (i) and (ii) holds jointly,
with `‖Λ‖ = 2`, `Λ.ecbNorm = 2`, `‖θ‖ = 1 ≤ 2`, and `θ.ecbNorm = 1 ≤ 2`. -/
theorem exists_cor_conjecture_satisfiable_witness :
    ∃ (A : BanachFunctionAlgebra Bool) (hA : A.IsUniformAlgebra),
      let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
      ∃ (α : A →SL[starRingEnd ℂ] A)
        (θ : A →ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) (hθ : Continuous θ),
        Nontrivial A ∧
        α 1 = 1 ∧ ‖α‖ ≤ 1 ∧ α.IsSemiCompleteContraction ℂ ∧
        (ContinuousLinearMap.mk θ.toLinearMap hθ).IsCompletelyBounded ℂ ∧
        ‖ContinuousLinearMap.twistedAdjointSum α
          (ContinuousLinearMap.mk θ.toLinearMap hθ)‖ = 2 ∧
        (ContinuousLinearMap.twistedAdjointSum α
          (ContinuousLinearMap.mk θ.toLinearMap hθ)).ecbNorm = 2 ∧
        ‖ContinuousLinearMap.mk θ.toLinearMap hθ‖ = 1 ∧
        (ContinuousLinearMap.mk θ.toLinearMap hθ).ecbNorm = 1 := by
  let A := BanachFunctionAlgebra.continuousMap Bool
  let hA := BanachFunctionAlgebra.isUniformAlgebra_continuousMap Bool
  let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
  let θCLM := ContinuousLinearMap.mk boolDiagAlgHom.toLinearMap continuous_boolDiagAlgHom
  let Λ := ContinuousLinearMap.twistedAdjointSum boolStarCLM θCLM
  have hθ_star : ∀ f : A, boolDiagAlgHom (boolStarCLM f) = star (boolDiagAlgHom f) := fun f ↦ by
    change boolDiagStarHom (star (A.toContinuousMap f)) =
      star (boolDiagStarHom (A.toContinuousMap f))
    exact map_star boolDiagStarHom (A.toContinuousMap f)
  have hΛ_eq : Λ = (2 : ℂ) • θCLM := by
    ext1 f
    rw [ContinuousLinearMap.twistedAdjointSum_apply, smul_apply,
      show θCLM (boolStarCLM f) = boolDiagAlgHom (boolStarCLM f) from rfl, hθ_star f, star_star,
      two_smul]
    rfl
  have hθ_norm_le : ‖θCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul]
    change ‖boolDiagStarHom (A.toContinuousMap f)‖ ≤ ‖f‖
    exact (NonUnitalStarAlgHom.norm_apply_le boolDiagStarHom.toNonUnitalStarAlgHom _).trans_eq
      (hA f).symm
  have hθ_norm_ge : 1 ≤ ‖θCLM‖ := by
    have h1 := θCLM.le_opNorm (1 : A)
    have hnorm1 : ‖(1 : A)‖ = 1 := by change ‖(1 : C(Bool, ℂ))‖ = 1; exact norm_one
    have hθ1 : ‖θCLM (1 : A)‖ = 1 := by
      change ‖boolDiagAlgHom 1‖ = 1
      rw [map_one, norm_one]
    rwa [hnorm1, mul_one, hθ1] at h1
  have hθ_norm : ‖θCLM‖ = 1 := le_antisymm hθ_norm_le hθ_norm_ge
  have hθ_cc : θCLM.IsCompleteContraction ℂ := by
    rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
    intro m n F
    change OperatorSpace.matrixNorm ℂ m n (F.map θCLM) ≤
      (A.uniformOperatorSpace hA).matrixNorm m n F
    have hmap : F.map θCLM = (F.map (A.toContinuousMapLI hA)).map
        boolDiagStarHom.toNonUnitalStarAlgHom.toContinuousLinearMap :=
      Matrix.ext fun i j ↦ by
        simp only [Matrix.map_apply, NonUnitalStarAlgHom.coe_toContinuousLinearMap]
        rfl
    rw [hmap]
    exact (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le _).mp
      boolDiagStarHom.toNonUnitalStarAlgHom.isCompleteContraction_toContinuousLinearMap
      m n (F.map (A.toContinuousMapLI hA))
  have hθ_ecb : θCLM.ecbNorm = 1 := by
    refine le_antisymm ((ContinuousLinearMap.isCompleteContraction_iff _).mp hθ_cc) ?_
    have hle := θCLM.nnnorm_le_ecbNorm
    have hnn : (‖θCLM‖₊ : ℝ≥0∞) = 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hθ_norm, ENNReal.ofReal_one]
    rwa [hnn] at hle
  have hΛ_norm : ‖Λ‖ = 2 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun f ↦ ?_) ?_
    · rw [hΛ_eq, smul_apply, norm_smul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left ((θCLM.le_opNorm f).trans_eq (by rw [hθ_norm, one_mul]))
        zero_le_two
    · have h1 := Λ.le_opNorm (1 : A)
      have hnorm1 : ‖(1 : A)‖ = 1 := by change ‖(1 : C(Bool, ℂ))‖ = 1; exact norm_one
      have hΛ1 : ‖Λ (1 : A)‖ = 2 := by
        rw [hΛ_eq, smul_apply, norm_smul, Complex.norm_ofNat]
        change (2 : ℝ) * ‖boolDiagAlgHom 1‖ = 2
        rw [map_one, norm_one, mul_one]
      rwa [hnorm1, mul_one, hΛ1] at h1
  have hΛ_ecb : Λ.ecbNorm = 2 := by
    rw [hΛ_eq, ContinuousLinearMap.ecbNorm_smul, hθ_ecb, mul_one]
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_ofNat, ENNReal.ofReal_ofNat]
  have hNontriv : Nontrivial A := ⟨⟨1, 0, fun h ↦ by
    have hval := congrArg (fun f : A ↦ A.toContinuousMap f false) h
    rw [map_one, map_zero] at hval
    simp at hval⟩⟩
  exact ⟨A, hA, boolStarCLM, boolDiagAlgHom, continuous_boolDiagAlgHom, hNontriv,
    boolStarCLM_one, norm_boolStarCLM_le, isSemiCompleteContraction_boolStarCLM,
    hθ_cc.isCompletelyBounded, hΛ_norm, hΛ_ecb, hθ_norm, hθ_ecb⟩

/-- **Sharpness witness for the bound `‖Λ‖ ≤ 2`**: on `C(Bool, ℂ)` with `α = star` and the
oblique rank-`1` idempotent homomorphism `θ(f) = f(false) P + f(true) (I - P)` where
`P = [[1, 4], [0, 0]]`, both `‖θ‖ > 2` and `‖Λ‖ > 2` (in fact both exceed `4`), showing the
hypothesis `‖Λ‖ ≤ 2` in the Clouâtre–Ostermann–Ransford conjecture cannot be dropped. -/
theorem exists_cor_homomorphism_norm_gt_two_when_lambda_unbounded :
    ∃ (A : BanachFunctionAlgebra Bool) (hA : A.IsUniformAlgebra),
      let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
      ∃ (α : A →SL[starRingEnd ℂ] A)
        (θ : A →ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) (hθ : Continuous θ),
        Nontrivial A ∧
        α 1 = 1 ∧ ‖α‖ ≤ 1 ∧ α.IsSemiCompleteContraction ℂ ∧
        2 < ‖ContinuousLinearMap.mk θ.toLinearMap hθ‖ ∧
        2 < ‖ContinuousLinearMap.twistedAdjointSum α
          (ContinuousLinearMap.mk θ.toLinearMap hθ)‖ := by
  let A := BanachFunctionAlgebra.continuousMap Bool
  let hA := BanachFunctionAlgebra.isUniformAlgebra_continuousMap Bool
  let _ : OperatorSpace ℂ A := A.uniformOperatorSpace hA
  let θCLM := ContinuousLinearMap.mk boolObliqueAlgHom.toLinearMap continuous_boolObliqueAlgHom
  let Λ := ContinuousLinearMap.twistedAdjointSum boolStarCLM θCLM
  let f₀ : A := ⟨⟨⟨fun b ↦ if b then 0 else 1, continuous_of_discreteTopology⟩, trivial⟩⟩
  have hf₀_norm : ‖f₀‖ = 1 := by
    change ‖(f₀.val : C(Bool, ℂ))‖ = 1
    refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun b ↦ ?_) ?_
    · cases b <;> simp [f₀]
    · simpa [f₀] using ContinuousMap.norm_coe_le_norm (f₀.val : C(Bool, ℂ)) false
  have hθf₀_01 : (θCLM f₀) 0 1 = 4 := by
    change ((A.toContinuousMap f₀ false) • boolObliqueP +
      (A.toContinuousMap f₀ true) • (1 - boolObliqueP)) 0 1 = 4
    simp [f₀, boolObliqueP]
  have hθ_gt : 2 < ‖θCLM‖ := by
    have h4 : (4 : ℝ) ≤ ‖θCLM f₀‖ := by
      have hentry := CStarMatrix.norm_entry_le_norm (M := θCLM f₀) (i := 0) (j := 1)
      rw [hθf₀_01] at hentry
      simpa using hentry
    have hle := θCLM.le_opNorm f₀
    rw [hf₀_norm, mul_one] at hle
    linarith
  have hαf₀ : boolStarCLM f₀ = f₀ := by
    ext1; apply Subtype.ext; ext b; cases b <;> simp [boolStarCLM, f₀]
  have hΛf₀_01 : (Λ f₀) 0 1 = 4 := by
    rw [ContinuousLinearMap.twistedAdjointSum_apply, hαf₀]
    change (θCLM f₀) 0 1 + star ((θCLM f₀) 1 0) = 4
    have h10 : (θCLM f₀) 1 0 = 0 := by
      change ((A.toContinuousMap f₀ false) • boolObliqueP +
        (A.toContinuousMap f₀ true) • (1 - boolObliqueP)) 1 0 = 0
      simp [f₀, boolObliqueP]
    rw [hθf₀_01, h10, star_zero, add_zero]
  have hΛ_gt : 2 < ‖Λ‖ := by
    have h4 : (4 : ℝ) ≤ ‖Λ f₀‖ := by
      have hentry := CStarMatrix.norm_entry_le_norm (M := Λ f₀) (i := 0) (j := 1)
      rw [hΛf₀_01] at hentry
      simpa using hentry
    have hle := Λ.le_opNorm f₀
    rw [hf₀_norm, mul_one] at hle
    linarith
  have hNontriv : Nontrivial A := ⟨⟨1, 0, fun h ↦ by
    have hval := congrArg (fun f : A ↦ A.toContinuousMap f false) h
    rw [map_one, map_zero] at hval
    simp at hval⟩⟩
  exact ⟨A, hA, boolStarCLM, boolObliqueAlgHom, continuous_boolObliqueAlgHom, hNontriv,
    boolStarCLM_one, norm_boolStarCLM_le, isSemiCompleteContraction_boolStarCLM, hθ_gt, hΛ_gt⟩

end Witnesses

end OperatorSpace

end
