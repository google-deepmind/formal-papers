/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Infinitesimal Contraction Theory and $P$-Weighted Logarithmic Norms

Develops Bullo's contraction theory for nonlinear dynamical systems and $P$-weighted matrix
logarithmic norms (F. Bullo, *Contraction Theory for Dynamical Systems*, 2026, Lemma 2.7,
Definition 3.8, Theorems 3.9 and 3.12), extending `PaperLib.Analysis.ODE.LogarithmicNorm`,
`PaperLib.Analysis.ODE.LyapunovComparison`, `PaperLib.Analysis.Matrix.Loewner.Basic`, and
`TauCeti.Dynamics.Flow.OfLipschitz`:

1. **`Matrix.WeightedEuclidean P` and Loewner norm equivalence**: dedicated real vector-space
   carrier over `n → ℝ` with linear equivalences `Matrix.toWeightedEuclidean` and
   `Matrix.ofWeightedEuclidean`, positive-definite inner product `x ⬝ᵥ (P *ᵥ y)`
   (`[Fact P.PosDef]`), continuous linear equivalence `Matrix.weightedEuclideanEquivLp` with
   `EuclideanSpace ℝ n`, completeness, properness, and Loewner-order norm bounds.
2. **$P$-weighted matrix logarithmic norm and Lyapunov LMI**: induced continuous linear endomorphism
   `Matrix.toWeightedCLM P A`, weighted logarithmic norm `Matrix.PosDef.weightedLogNorm`, sublinear
   calculus, identity-weight bridge to `Matrix.lpLogNorm 2`, and Bullo's LMI equivalence
   `hP.weightedLogNorm A ≤ b ↔ P * A + Aᵀ * P ≤ (2 * b) • P` with `IsLeast` characterization.
3. **Strong infinitesimal contraction (smooth and Rademacher regimes)**:
   `ODE.IsStronglyContractingOn` and `ODE.IsStronglyContractingAutonomousOn` on arbitrary real
   normed spaces, the differentiable Ascoli--Mazur mean-value bridge
   `ODE.normTangentPos_sub_le_of_fderiv_logNorm_le`, and the finite-dimensional Rademacher locally
   Lipschitz contraction bridge `ODE.normTangentPos_sub_le_of_locallyLipschitzOn_fderiv_logNorm_le`.
4. **Trajectory contraction, unique equilibria, and ISS**: unconditional normed right-hand norm
   derivative `NormedSpace.hasDerivWithinAt_norm_of_hasDerivWithinAt`, incremental exponential
   contraction and additive-disturbance bounds, strict contraction of `TauCeti.flowOfLipschitz`,
   unique equilibrium existence `ODE.existsUnique_equilibrium_of_normTangentPos_le`, and global
   exponential convergence and ISS bounds.
5. **Metric-separation, nonsmooth, and sharpness witnesses**: concrete `Fin 2` matrices separating
   Euclidean, diagonal-weighted, and off-diagonal-weighted contraction, a nonsmooth piecewise-linear
   contracting field on `ℝ`, and sharpness counterexamples at `c = 0`.

## Main declarations

* `Matrix.WeightedEuclidean`, `Matrix.toWeightedEuclidean`, `Matrix.ofWeightedEuclidean`,
  `Matrix.inner_weightedEuclidean_apply`, `Matrix.norm_weightedEuclidean_apply`,
  `Matrix.norm_sq_weightedEuclidean_apply`, `Matrix.weightedEuclideanEquivLp`,
  `Matrix.norm_weightedEuclideanEquivLp_bounds`.
* `Matrix.toWeightedCLM`, `Matrix.PosDef.weightedLogNorm`,
  `Matrix.weightedLogNorm_one_eq_lpLogNorm_two`, `Matrix.two_mul_inner_toWeightedCLM`,
  `Matrix.PosDef.weightedLogNorm_le_iff_posSemidef`, `Matrix.PosDef.weightedLogNorm_le_iff`,
  `Matrix.PosDef.isLeast_weightedLogNorm`.
* `NormedSpace.hasDerivWithinAt_norm_of_hasDerivWithinAt`.
* `ODE.IsStronglyContractingOn`, `ODE.IsStronglyContractingAutonomousOn`,
  `ODE.normTangentPos_sub_le_of_fderiv_logNorm_le`,
  `ODE.normTangentPos_sub_le_of_locallyLipschitzOn_fderiv_logNorm_le`,
  `ODE.normTangentPos_sub_le_of_lipschitzOnWith_fderiv_logNorm_le`,
  `ODE.normTangentPos_sub_le_of_lipschitzWith_fderiv_logNorm_le`.
* `ODE.norm_sub_le_exp_mul_of_normTangentPos_le_Icc`,
  `ODE.norm_sub_le_exp_mul_of_normTangentPos_le`,
  `ODE.norm_sub_le_of_normTangentPos_le_of_disturbance`,
  `ODE.norm_sub_le_exp_mul_of_isStronglyContractingOn`,
  `ODE.norm_sub_le_exp_mul_of_locallyLipschitzOn_fderiv_logNorm_le`,
  `ODE.norm_sub_le_exp_mul_of_lipschitzWith_fderiv_logNorm_le`,
  `ODE.contractingWith_flowOfLipschitz_of_normTangentPos_le`,
  `ODE.existsUnique_equilibrium_of_normTangentPos_le`, `ODE.norm_sub_equilibrium_le_exp_mul`,
  `ODE.norm_sub_equilibrium_le_of_disturbance`,
  `ODE.existsUnique_equilibrium_of_isStronglyContractingAutonomousOn`,
  `ODE.existsUnique_equilibrium_of_lipschitzWith_fderiv_logNorm_le`,
  `ODE.isStronglyContractingAutonomousOn_toWeightedCLM_of_lmi`.
* `Matrix.upperTriangularContractionMatrix`, `Matrix.dampedCompanionMatrix`,
  `ODE.nonsmoothPiecewiseLinearContraction`, `ODE.contraction_rate_pos_sharp_zero_and_skew`.

## References

* Veronica Centorrino, Rawan Hoteit, Efe C. Balta, John Lygeros, *A Unified Control-Theoretic
  Framework for Saddle-Point Dynamics in Constrained Optimization*, arXiv:2604.09252 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

/-! ### 1. Positive-Definite Weighted Euclidean Spaces and Loewner Norm Bounds -/

namespace Matrix

section WeightedEuclideanCarrier

variable {n : Type*} {P : Matrix n n ℝ}

/-- Dedicated vector-space carrier over `n → ℝ` associated with a weight matrix
`P : Matrix n n ℝ`. When `P` is positive definite (`[Fact P.PosDef]`), `WeightedEuclidean P`
carries the `P`-weighted real inner product `x ⬝ᵥ (P *ᵥ y)` and norm `√(x ⬝ᵥ (P *ᵥ x))`. -/
@[ext]
structure WeightedEuclidean {n : Type*} (P : Matrix n n ℝ) where
  /-- Underlying coordinate vector in `n → ℝ`. -/
  val : n → ℝ

/-- Zero coordinate vector in `WeightedEuclidean P`. -/
instance instZeroWeightedEuclidean : Zero (WeightedEuclidean P) := ⟨⟨0⟩⟩

/-- Coordinatewise addition on `WeightedEuclidean P`. -/
instance instAddWeightedEuclidean : Add (WeightedEuclidean P) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Coordinatewise negation on `WeightedEuclidean P`. -/
instance instNegWeightedEuclidean : Neg (WeightedEuclidean P) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Coordinatewise subtraction on `WeightedEuclidean P`. -/
instance instSubWeightedEuclidean : Sub (WeightedEuclidean P) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication on `WeightedEuclidean P` inherited from `n → ℝ`. -/
instance instSMulWeightedEuclidean {R : Type*} [SMul R (n → ℝ)] :
    SMul R (WeightedEuclidean P) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

/-- Additive commutative group structure on `WeightedEuclidean P`. -/
instance instAddCommGroupWeightedEuclidean : AddCommGroup (WeightedEuclidean P) :=
  Function.Injective.addCommGroup WeightedEuclidean.val
    (fun _ _ ↦ WeightedEuclidean.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector-space structure on `WeightedEuclidean P`. -/
instance instModuleWeightedEuclidean : Module ℝ (WeightedEuclidean P) :=
  Function.Injective.module ℝ
    { toFun := WeightedEuclidean.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ WeightedEuclidean.ext) (fun _ _ ↦ rfl)

/-- Canonical `ℝ`-linear equivalence from `n → ℝ` onto `WeightedEuclidean P`. -/
def toWeightedEuclidean : (n → ℝ) ≃ₗ[ℝ] WeightedEuclidean P where
  toFun v := ⟨v⟩
  invFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `ℝ`-linear equivalence from `WeightedEuclidean P` onto `n → ℝ`. -/
def ofWeightedEuclidean : WeightedEuclidean P ≃ₗ[ℝ] (n → ℝ) := toWeightedEuclidean.symm

@[simp, grind =] theorem toWeightedEuclidean_symm :
    (toWeightedEuclidean (n := n) (P := P)).symm = ofWeightedEuclidean := by rfl

@[simp, grind =] theorem ofWeightedEuclidean_symm :
    (ofWeightedEuclidean (n := n) (P := P)).symm = toWeightedEuclidean := by rfl

@[simp, grind =] theorem ofWeightedEuclidean_toWeightedEuclidean (v : n → ℝ) :
    ofWeightedEuclidean (toWeightedEuclidean (P := P) v) = v := by rfl

@[simp, grind =] theorem toWeightedEuclidean_ofWeightedEuclidean (x : WeightedEuclidean P) :
    toWeightedEuclidean (ofWeightedEuclidean x) = x := by rfl

/-- Extensionality of `WeightedEuclidean P` via `ofWeightedEuclidean`. -/
theorem weightedEuclidean_ext_iff {x y : WeightedEuclidean P} :
    x = y ↔ ofWeightedEuclidean x = ofWeightedEuclidean y :=
  ofWeightedEuclidean.injective.eq_iff.symm

/-- `WeightedEuclidean P` is a subsingleton over an empty index type. -/
instance instSubsingletonWeightedEuclidean [IsEmpty n] : Subsingleton (WeightedEuclidean P) :=
  (ofWeightedEuclidean (n := n) (P := P)).toEquiv.subsingleton

/-- `WeightedEuclidean P` has a unique element over an empty index type. -/
instance instUniqueWeightedEuclidean [IsEmpty n] : Unique (WeightedEuclidean P) :=
  (ofWeightedEuclidean (n := n) (P := P)).toEquiv.unique

/-- `WeightedEuclidean P` is nontrivial over any nonempty index type. -/
instance instNontrivialWeightedEuclidean [Nonempty n] : Nontrivial (WeightedEuclidean P) :=
  (ofWeightedEuclidean (n := n) (P := P)).toEquiv.nontrivial

/-- Decidable equality on `WeightedEuclidean P` when `(n → ℝ)` has decidable equality. -/
instance instDecidableEqWeightedEuclidean [DecidableEq (n → ℝ)] :
    DecidableEq (WeightedEuclidean P) :=
  (ofWeightedEuclidean (n := n) (P := P)).toEquiv.decidableEq

/-- `WeightedEuclidean P` is finite-dimensional over `ℝ` whenever `n` is finite. -/
instance instModuleFiniteWeightedEuclidean [Finite n] : Module.Finite ℝ (WeightedEuclidean P) :=
  Module.Finite.equiv (toWeightedEuclidean (n := n) (P := P))

/-- `WeightedEuclidean P` is a free `ℝ`-module whenever `n` is finite. -/
instance instModuleFreeWeightedEuclidean [Finite n] : Module.Free ℝ (WeightedEuclidean P) :=
  Module.Free.of_equiv (toWeightedEuclidean (n := n) (P := P))

/-- The real dimension of `WeightedEuclidean P` equals `Fintype.card n`. -/
theorem finrank_weightedEuclidean [Fintype n] (P : Matrix n n ℝ) :
    Module.finrank ℝ (WeightedEuclidean P) = Fintype.card n := by
  rw [(ofWeightedEuclidean (n := n) (P := P)).finrank_eq, Module.finrank_pi]

end WeightedEuclideanCarrier

private lemma transpose_eq_self_of_posDef {n : Type*} {P : Matrix n n ℝ} (hP : P.PosDef) :
    Pᵀ = P := by simpa using hP.isHermitian.eq

section WeightedInnerProduct

variable {n : Type*} [Fintype n]

/-- `InnerProductSpace.Core` structure on `WeightedEuclidean P` for positive-definite `P`,
with inner product `x ⬝ᵥ (P *ᵥ y)`. -/
noncomputable instance instInnerProductSpaceCoreWeightedEuclidean
    {P : Matrix n n ℝ} [Fact P.PosDef] :
    InnerProductSpace.Core ℝ (WeightedEuclidean P) where
  inner x y := ofWeightedEuclidean x ⬝ᵥ (P *ᵥ ofWeightedEuclidean y)
  conj_inner_symm x y := by
    have hP : P.PosDef := Fact.out
    simp only [starRingEnd_apply, star_trivial]
    rw [dotProduct_comm, ← vecMul_transpose, transpose_eq_self_of_posDef hP, dotProduct_mulVec]
  re_inner_nonneg x := by
    have hP : P.PosDef := Fact.out
    simpa using hP.posSemidef.dotProduct_mulVec_nonneg (ofWeightedEuclidean x)
  definite x hx := by
    have hP : P.PosDef := Fact.out
    by_contra hx0
    have hv0 : ofWeightedEuclidean x ≠ 0 :=
      (map_ne_zero_iff ofWeightedEuclidean ofWeightedEuclidean.injective).mpr hx0
    exact (by simpa using hP.dotProduct_mulVec_pos hv0 :
      0 < ofWeightedEuclidean x ⬝ᵥ (P *ᵥ ofWeightedEuclidean x)).ne' hx
  add_left x y z := by simp [map_add, add_dotProduct]
  smul_left x y r := by simp [map_smul, smul_dotProduct, smul_eq_mul]

/-- Normed additive group structure on `WeightedEuclidean P` induced by positive-definite `P`. -/
noncomputable instance instNormedAddCommGroupWeightedEuclidean
    {P : Matrix n n ℝ} [Fact P.PosDef] : NormedAddCommGroup (WeightedEuclidean P) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- Real inner-product space structure on `WeightedEuclidean P` induced by positive-definite `P`. -/
noncomputable instance instInnerProductSpaceWeightedEuclidean
    {P : Matrix n n ℝ} [Fact P.PosDef] : InnerProductSpace ℝ (WeightedEuclidean P) :=
  InnerProductSpace.ofCore _

@[simp, grind =] theorem inner_weightedEuclidean_apply {P : Matrix n n ℝ} [Fact P.PosDef]
    (x y : WeightedEuclidean P) :
    ⟪x, y⟫_ℝ = ofWeightedEuclidean x ⬝ᵥ (P *ᵥ ofWeightedEuclidean y) := by rfl

@[simp, grind =] theorem norm_weightedEuclidean_apply {P : Matrix n n ℝ} [Fact P.PosDef]
    (x : WeightedEuclidean P) :
    ‖x‖ = Real.sqrt (ofWeightedEuclidean x ⬝ᵥ (P *ᵥ ofWeightedEuclidean x)) := by
  rw [norm_eq_sqrt_real_inner, inner_weightedEuclidean_apply]

/-- Squared `P`-weighted norm formula `‖x‖ ^ 2 = x ⬝ᵥ (P *ᵥ x)`. -/
theorem norm_sq_weightedEuclidean_apply {P : Matrix n n ℝ} [Fact P.PosDef]
    (x : WeightedEuclidean P) :
    ‖x‖ ^ 2 = ofWeightedEuclidean x ⬝ᵥ (P *ᵥ ofWeightedEuclidean x) := by
  rw [← real_inner_self_eq_norm_sq, inner_weightedEuclidean_apply]

/-- Continuous `ℝ`-linear equivalence between standard `EuclideanSpace ℝ n` and
`WeightedEuclidean P` sending `x ↦ toWeightedEuclidean x.ofLp`. -/
noncomputable def weightedEuclideanEquivLp (P : Matrix n n ℝ) [Fact P.PosDef] :
    EuclideanSpace ℝ n ≃L[ℝ] WeightedEuclidean P :=
  ((WithLp.linearEquiv 2 ℝ (n → ℝ)).trans (toWeightedEuclidean (P := P))).toContinuousLinearEquiv

/-- Definitional unfolding of `Matrix.weightedEuclideanEquivLp`. -/
theorem weightedEuclideanEquivLp_def (P : Matrix n n ℝ) [Fact P.PosDef] :
    weightedEuclideanEquivLp P =
      ((WithLp.linearEquiv 2 ℝ (n → ℝ)).trans
        (toWeightedEuclidean (P := P))).toContinuousLinearEquiv := by rfl

@[simp, grind =] theorem weightedEuclideanEquivLp_apply (P : Matrix n n ℝ) [Fact P.PosDef]
    (x : EuclideanSpace ℝ n) :
    weightedEuclideanEquivLp P x = toWeightedEuclidean x.ofLp := by rfl

@[simp, grind =] theorem weightedEuclideanEquivLp_symm_apply (P : Matrix n n ℝ) [Fact P.PosDef]
    (x : WeightedEuclidean P) :
    (weightedEuclideanEquivLp P).symm x = WithLp.toLp 2 (ofWeightedEuclidean x) := by rfl

/-- Underlying coordinate tuple of `weightedEuclideanEquivLp P x`. -/
@[grind =] theorem ofWeightedEuclidean_weightedEuclideanEquivLp (P : Matrix n n ℝ)
    [Fact P.PosDef] (x : EuclideanSpace ℝ n) :
    ofWeightedEuclidean (weightedEuclideanEquivLp P x) = x.ofLp := by rfl

/-- `WeightedEuclidean P` is a complete Hilbert space for positive-definite `P`. -/
theorem completeSpace_weightedEuclidean (P : Matrix n n ℝ) [Fact P.PosDef] :
    CompleteSpace (WeightedEuclidean P) := inferInstance

/-- `WeightedEuclidean P` is a proper metric space for positive-definite `P`. -/
theorem properSpace_weightedEuclidean (P : Matrix n n ℝ) [Fact P.PosDef] :
    ProperSpace (WeightedEuclidean P) := inferInstance

private lemma euclideanSpace_norm_sq_eq_dotProduct (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

/-- Lower Loewner norm comparison: `c₁ • 1 ≤ P` implies
`√c₁ * ‖x‖ ≤ ‖weightedEuclideanEquivLp P x‖` for all `x : EuclideanSpace ℝ n`. -/
theorem sqrt_mul_norm_le_norm_weightedEuclideanEquivLp [DecidableEq n]
    {P : Matrix n n ℝ} [Fact P.PosDef] {c₁ : ℝ}
    (hlow : c₁ • (1 : Matrix n n ℝ) ≤ P) (x : EuclideanSpace ℝ n) :
    Real.sqrt c₁ * ‖x‖ ≤ ‖weightedEuclideanEquivLp P x‖ := by
  rcases le_or_gt c₁ 0 with hc₁ | hc₁
  · rw [Real.sqrt_eq_zero_of_nonpos hc₁, zero_mul]; exact norm_nonneg _
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have hnn : 0 ≤ x.ofLp ⬝ᵥ ((P - c₁ • (1 : Matrix n n ℝ)) *ᵥ x.ofLp) := by
      simpa using (Matrix.le_iff.mp hlow).dotProduct_mulVec_nonneg x.ofLp
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn
    rw [mul_pow, Real.sq_sqrt hc₁.le, euclideanSpace_norm_sq_eq_dotProduct,
      norm_sq_weightedEuclidean_apply, ofWeightedEuclidean_weightedEuclideanEquivLp]
    linarith

/-- Upper Loewner norm comparison: `0 ≤ c₂` and `P ≤ c₂ • 1` imply
`‖weightedEuclideanEquivLp P x‖ ≤ √c₂ * ‖x‖` for all `x : EuclideanSpace ℝ n`. -/
theorem norm_weightedEuclideanEquivLp_le_sqrt_mul_norm [DecidableEq n]
    {P : Matrix n n ℝ} [Fact P.PosDef] {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hup : P ≤ c₂ • (1 : Matrix n n ℝ)) (x : EuclideanSpace ℝ n) :
    ‖weightedEuclideanEquivLp P x‖ ≤ Real.sqrt c₂ * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hnn : 0 ≤ x.ofLp ⬝ᵥ ((c₂ • (1 : Matrix n n ℝ) - P) *ᵥ x.ofLp) := by
    simpa using (Matrix.le_iff.mp hup).dotProduct_mulVec_nonneg x.ofLp
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn
  rw [mul_pow, Real.sq_sqrt hc₂, euclideanSpace_norm_sq_eq_dotProduct,
    norm_sq_weightedEuclidean_apply, ofWeightedEuclidean_weightedEuclideanEquivLp]
  linarith

/-- Two-sided Loewner norm sandwich and inverse norm bound for `weightedEuclideanEquivLp P` under
`0 < c₁`, `0 ≤ c₂`, `c₁ • 1 ≤ P`, and `P ≤ c₂ • 1`. -/
theorem norm_weightedEuclideanEquivLp_bounds [DecidableEq n]
    {P : Matrix n n ℝ} [Fact P.PosDef] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hlow : c₁ • (1 : Matrix n n ℝ) ≤ P) (hup : P ≤ c₂ • (1 : Matrix n n ℝ)) :
    (∀ x : EuclideanSpace ℝ n,
      Real.sqrt c₁ * ‖x‖ ≤ ‖weightedEuclideanEquivLp P x‖ ∧
        ‖weightedEuclideanEquivLp P x‖ ≤ Real.sqrt c₂ * ‖x‖) ∧
      ∀ y : WeightedEuclidean P,
        ‖(weightedEuclideanEquivLp P).symm y‖ ≤ (Real.sqrt c₁)⁻¹ * ‖y‖ := by
  refine ⟨fun x ↦ ⟨sqrt_mul_norm_le_norm_weightedEuclideanEquivLp hlow x,
    norm_weightedEuclideanEquivLp_le_sqrt_mul_norm hc₂ hup x⟩, fun y ↦ ?_⟩
  have h := sqrt_mul_norm_le_norm_weightedEuclideanEquivLp hlow
    ((weightedEuclideanEquivLp P).symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc₁)).mpr h

end WeightedInnerProduct

/-! ### 2. $P$-Weighted Matrix Logarithmic Norms and Bullo's LMI Characterization -/

section WeightedLogNorm

variable {n : Type*} [Fintype n]

/-- Continuous `ℝ`-linear endomorphism on `WeightedEuclidean P` induced by `A : Matrix n n ℝ`. -/
noncomputable def toWeightedCLM (P : Matrix n n ℝ) [Fact P.PosDef] (A : Matrix n n ℝ) :
    WeightedEuclidean P →L[ℝ] WeightedEuclidean P :=
  (toWeightedEuclidean.toLinearMap.comp
    ((Matrix.mulVecLin A).comp ofWeightedEuclidean.toLinearMap)).toContinuousLinearMap

/-- Definitional unfolding of `Matrix.toWeightedCLM`. -/
theorem toWeightedCLM_def (P : Matrix n n ℝ) [Fact P.PosDef] (A : Matrix n n ℝ) :
    toWeightedCLM P A =
      (toWeightedEuclidean.toLinearMap.comp
        ((Matrix.mulVecLin A).comp ofWeightedEuclidean.toLinearMap)).toContinuousLinearMap := by
  rfl

@[simp, grind =] theorem toWeightedCLM_apply (P : Matrix n n ℝ) [Fact P.PosDef] (A : Matrix n n ℝ)
    (x : WeightedEuclidean P) :
    toWeightedCLM P A x = toWeightedEuclidean (A *ᵥ ofWeightedEuclidean x) := by rfl

/-- Coordinate action of `Matrix.toWeightedCLM P A`. -/
@[grind =] theorem ofWeightedEuclidean_toWeightedCLM (P : Matrix n n ℝ) [Fact P.PosDef]
    (A : Matrix n n ℝ) (x : WeightedEuclidean P) :
    ofWeightedEuclidean (toWeightedCLM P A x) = A *ᵥ ofWeightedEuclidean x := by rfl

@[simp, grind =] theorem toWeightedCLM_zero (P : Matrix n n ℝ) [Fact P.PosDef] :
    toWeightedCLM P (0 : Matrix n n ℝ) = 0 := by ext x i; simp [toWeightedCLM_apply]

@[simp, grind =] theorem toWeightedCLM_one [DecidableEq n] (P : Matrix n n ℝ) [Fact P.PosDef] :
    toWeightedCLM P (1 : Matrix n n ℝ) = 1 := by ext x i; simp [toWeightedCLM_apply]

@[simp, grind =] theorem toWeightedCLM_add (P : Matrix n n ℝ) [Fact P.PosDef]
    (A B : Matrix n n ℝ) : toWeightedCLM P (A + B) = toWeightedCLM P A + toWeightedCLM P B := by
  ext x i; simp [toWeightedCLM_apply, add_mulVec]

@[simp, grind =] theorem toWeightedCLM_neg (P : Matrix n n ℝ) [Fact P.PosDef] (A : Matrix n n ℝ) :
    toWeightedCLM P (-A) = -toWeightedCLM P A := by ext x i; simp [toWeightedCLM_apply, neg_mulVec]

@[simp, grind =] theorem toWeightedCLM_sub (P : Matrix n n ℝ) [Fact P.PosDef]
    (A B : Matrix n n ℝ) : toWeightedCLM P (A - B) = toWeightedCLM P A - toWeightedCLM P B := by
  ext x i; simp [toWeightedCLM_apply, sub_mulVec]

@[simp, grind =] theorem toWeightedCLM_smul (P : Matrix n n ℝ) [Fact P.PosDef] (c : ℝ)
    (A : Matrix n n ℝ) : toWeightedCLM P (c • A) = c • toWeightedCLM P A := by
  ext x i; simp [toWeightedCLM_apply, smul_mulVec]

@[simp, grind =] theorem toWeightedCLM_mul (P : Matrix n n ℝ) [Fact P.PosDef]
    (A B : Matrix n n ℝ) : toWeightedCLM P (A * B) = toWeightedCLM P A ∘L toWeightedCLM P B := by
  ext x i; simp [toWeightedCLM_apply, mulVec_mulVec]

/-- Continuity of `A ↦ Matrix.toWeightedCLM P A`. -/
theorem continuous_toWeightedCLM (P : Matrix n n ℝ) [Fact P.PosDef] :
    Continuous (toWeightedCLM P : Matrix n n ℝ → WeightedEuclidean P →L[ℝ] WeightedEuclidean P) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := toWeightedCLM P, map_add' := toWeightedCLM_add P, map_smul' := toWeightedCLM_smul P }

/-- The **$P$-weighted matrix logarithmic norm** of `A : Matrix n n ℝ` with respect to a positive
definite weight matrix `P : Matrix n n ℝ`, defined as `(Matrix.toWeightedCLM P A).logNorm`. -/
noncomputable def PosDef.weightedLogNorm {P : Matrix n n ℝ} (hP : P.PosDef) (A : Matrix n n ℝ) :
    ℝ :=
  let _ : Fact P.PosDef := ⟨hP⟩; (toWeightedCLM P A).logNorm

/-- Definitional unfolding of `Matrix.PosDef.weightedLogNorm`. -/
theorem PosDef.weightedLogNorm_def {P : Matrix n n ℝ} (hP : P.PosDef) (A : Matrix n n ℝ) :
    hP.weightedLogNorm A = (let _ : Fact P.PosDef := ⟨hP⟩; (toWeightedCLM P A).logNorm) := by rfl

/-- Evaluation of `hP.weightedLogNorm` when `[Fact P.PosDef]` is already in context. -/
theorem PosDef.weightedLogNorm_eq_logNorm {P : Matrix n n ℝ} [Fact P.PosDef]
    (hP : P.PosDef) (A : Matrix n n ℝ) : hP.weightedLogNorm A = (toWeightedCLM P A).logNorm := by
  rfl

@[simp, grind =] theorem PosDef.weightedLogNorm_zero {P : Matrix n n ℝ} (hP : P.PosDef) :
    hP.weightedLogNorm (0 : Matrix n n ℝ) = 0 := by
  let _ : Fact P.PosDef := ⟨hP⟩
  rw [hP.weightedLogNorm_eq_logNorm, toWeightedCLM_zero, ContinuousLinearMap.logNorm_zero]

@[simp, grind =] theorem PosDef.weightedLogNorm_one [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) : hP.weightedLogNorm (1 : Matrix n n ℝ) = 1 := by
  let _ : Fact P.PosDef := ⟨hP⟩
  rw [hP.weightedLogNorm_eq_logNorm, toWeightedCLM_one, ContinuousLinearMap.logNorm_one]

/-- Right-hand difference-quotient limit `(‖1 + h • toWeightedCLM P A‖ - 1) / h → weightedLogNorm`
on a nonempty index type. -/
theorem PosDef.tendsto_div_norm_one_add_smul_sub_one_weightedLogNorm [Nonempty n]
    {P : Matrix n n ℝ} [Fact P.PosDef] (hP : P.PosDef) (A : Matrix n n ℝ) :
    Tendsto
      (fun h : ℝ ↦
        (‖(1 : WeightedEuclidean P →L[ℝ] WeightedEuclidean P) + h • toWeightedCLM P A‖ - 1) / h)
      (𝓝[>] 0) (𝓝 (hP.weightedLogNorm A)) := by
  rw [hP.weightedLogNorm_eq_logNorm]
  exact ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT (toWeightedCLM P A)

/-- Subadditivity of `Matrix.PosDef.weightedLogNorm`. -/
theorem PosDef.weightedLogNorm_add_le {P : Matrix n n ℝ} (hP : P.PosDef) (A B : Matrix n n ℝ) :
    hP.weightedLogNorm (A + B) ≤ hP.weightedLogNorm A + hP.weightedLogNorm B := by
  let _ : Fact P.PosDef := ⟨hP⟩
  simp only [PosDef.weightedLogNorm_eq_logNorm, toWeightedCLM_add]
  exact ContinuousLinearMap.logNorm_add_le _ _

/-- Positive homogeneity of `Matrix.PosDef.weightedLogNorm`. -/
theorem PosDef.weightedLogNorm_smul_of_nonneg {P : Matrix n n ℝ} (hP : P.PosDef) {c : ℝ}
    (hc : 0 ≤ c) (A : Matrix n n ℝ) : hP.weightedLogNorm (c • A) = c * hP.weightedLogNorm A := by
  let _ : Fact P.PosDef := ⟨hP⟩
  simp only [PosDef.weightedLogNorm_eq_logNorm, toWeightedCLM_smul]
  exact ContinuousLinearMap.logNorm_smul_of_nonneg hc _

/-- Scalar-identity shift `hP.weightedLogNorm (A + c • 1) = hP.weightedLogNorm A + c`. -/
theorem PosDef.weightedLogNorm_add_smul_one [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (A : Matrix n n ℝ) (c : ℝ) :
    hP.weightedLogNorm (A + c • (1 : Matrix n n ℝ)) = hP.weightedLogNorm A + c := by
  let _ : Fact P.PosDef := ⟨hP⟩
  rw [hP.weightedLogNorm_eq_logNorm, toWeightedCLM_add, toWeightedCLM_smul, toWeightedCLM_one,
    ContinuousLinearMap.logNorm_add_smul_one, ← hP.weightedLogNorm_eq_logNorm]

/-- Operator-norm bound `|hP.weightedLogNorm A| ≤ ‖toWeightedCLM P A‖`. -/
theorem PosDef.abs_weightedLogNorm_le_norm {P : Matrix n n ℝ} [Fact P.PosDef]
    (hP : P.PosDef) (A : Matrix n n ℝ) : |hP.weightedLogNorm A| ≤ ‖toWeightedCLM P A‖ :=
  ContinuousLinearMap.abs_logNorm_le_norm (toWeightedCLM P A)

/-- Continuity of `A ↦ hP.weightedLogNorm A`. -/
theorem PosDef.continuous_weightedLogNorm {P : Matrix n n ℝ} (hP : P.PosDef) :
    Continuous (hP.weightedLogNorm : Matrix n n ℝ → ℝ) := by
  let _ : Fact P.PosDef := ⟨hP⟩
  exact ContinuousLinearMap.continuous_logNorm.comp (continuous_toWeightedCLM P)

/-- At the identity weight `P = 1`, `weightedLogNorm` coincides with `Matrix.lpLogNorm 2 A`. -/
theorem weightedLogNorm_one_eq_lpLogNorm_two [DecidableEq n] (A : Matrix n n ℝ) :
    (PosDef.one : (1 : Matrix n n ℝ).PosDef).weightedLogNorm A = lpLogNorm 2 A := by
  let _ : Fact (1 : Matrix n n ℝ).PosDef := ⟨PosDef.one⟩
  let e : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] WeightedEuclidean (1 : Matrix n n ℝ) :=
    { (WithLp.linearEquiv 2 ℝ (n → ℝ)).trans (toWeightedEuclidean (P := 1)) with
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [norm_sq_weightedEuclidean_apply, euclideanSpace_norm_sq_eq_dotProduct]; simp }
  have hnorm : ∀ h : ℝ,
      ‖(1 : WeightedEuclidean (1 : Matrix n n ℝ) →L[ℝ] WeightedEuclidean (1 : Matrix n n ℝ)) +
          h • toWeightedCLM (1 : Matrix n n ℝ) A‖ =
        ‖(1 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) + h • toLpCLM 2 A‖ := fun h ↦ by
    let S := (1 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) + h • toLpCLM 2 A
    let T := (1 : WeightedEuclidean (1 : Matrix n n ℝ) →L[ℝ]
      WeightedEuclidean (1 : Matrix n n ℝ)) + h • toWeightedCLM (1 : Matrix n n ℝ) A
    have hST : T = e.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
      ext x i; simp [S, T, toWeightedCLM_apply, toLpCLM_apply]; rfl
    change ‖T‖ = ‖S‖; rw [hST]
    exact le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun y ↦ by
        simpa [ContinuousLinearMap.comp_apply, e.norm_map, e.symm.norm_map] using
          S.le_opNorm (e.symm y))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
        have hx := (e.toContinuousLinearEquiv.toContinuousLinearMap ∘L S ∘L
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e x)
        simpa [ContinuousLinearMap.comp_apply, e.norm_map] using hx)
  rw [PosDef.weightedLogNorm_eq_logNorm, lpLogNorm_def, ContinuousLinearMap.logNorm_eq_sInf,
    ContinuousLinearMap.logNorm_eq_sInf]
  have hid := hnorm 0; simp only [ zero_smul, add_zero] at hid
  congr 1; ext r; simp only [Set.mem_image]
  exact exists_congr fun h ↦ and_congr_right fun _ ↦ by rw [hnorm h, hid]

/-- Symmetrized quadratic-form identity on `WeightedEuclidean P`:
`2 * ⟪x, toWeightedCLM P A x⟫_ℝ = x ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ x)`. -/
theorem two_mul_inner_toWeightedCLM {P : Matrix n n ℝ} [Fact P.PosDef]
    (A : Matrix n n ℝ) (x : WeightedEuclidean P) :
    2 * ⟪x, toWeightedCLM P A x⟫_ℝ =
      ofWeightedEuclidean x ⬝ᵥ ((P * A + Aᵀ * P) *ᵥ ofWeightedEuclidean x) := by
  have hP : P.PosDef := Fact.out
  set v := ofWeightedEuclidean x
  have hPA_tr : (P * A)ᵀ = Aᵀ * P := by rw [transpose_mul, transpose_eq_self_of_posDef hP]
  have hsymm : v ⬝ᵥ ((Aᵀ * P) *ᵥ v) = v ⬝ᵥ ((P * A) *ᵥ v) := by
    rw [← hPA_tr, dotProduct_comm, ← vecMul_transpose, transpose_transpose, dotProduct_mulVec]
  rw [inner_weightedEuclidean_apply, ofWeightedEuclidean_toWeightedCLM, mulVec_mulVec,
    add_mulVec, dotProduct_add, hsymm, two_mul]

/-- **Bullo's Lemma 2.7 (positive-semidefinite form)**: on a nonempty finite index type,
`hP.weightedLogNorm A ≤ b` if and only if `(2 * b) • P - (P * A + Aᵀ * P)` is positive
semidefinite. -/
theorem PosDef.weightedLogNorm_le_iff_posSemidef [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (A : Matrix n n ℝ) (b : ℝ) :
    hP.weightedLogNorm A ≤ b ↔ ((2 * b) • P - (P * A + Aᵀ * P)).PosSemidef := by
  let _ : Fact P.PosDef := ⟨hP⟩
  have hHerm : ((2 * b) • P - (P * A + Aᵀ * P)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
      transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      transpose_eq_self_of_posDef hP, add_comm (Aᵀ * P) (P * A)]
  rw [PosDef.weightedLogNorm_eq_logNorm, posSemidef_iff_dotProduct_mulVec, and_iff_right hHerm]
  constructor
  · intro hle v
    let x : WeightedEuclidean P := toWeightedEuclidean v
    have hxb : ⟪x, toWeightedCLM P A x⟫_ℝ ≤ b * ‖x‖ ^ 2 :=
      (ContinuousLinearMap.inner_le_logNorm_mul_norm_sq (toWeightedCLM P A) x).trans
        (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖))
    have h2 := two_mul_inner_toWeightedCLM A x
    rw [norm_sq_weightedEuclidean_apply] at hxb
    simp only [x, ofWeightedEuclidean_toWeightedEuclidean, star_trivial, sub_mulVec, smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hxb h2 ⊢
    linarith
  · intro hquad
    obtain ⟨u, hu⟩ := exists_ne (0 : WeightedEuclidean P)
    have hu_sph : (‖u‖⁻¹ • u) ∈ Metric.sphere (0 : WeightedEuclidean P) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    rw [ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
    refine csSup_le ⟨_, ‖u‖⁻¹ • u, hu_sph, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hq := hquad (ofWeightedEuclidean x)
    simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hq
    have h2 := two_mul_inner_toWeightedCLM A x
    have hnsq := norm_sq_weightedEuclidean_apply x
    rw [hx1, one_pow] at hnsq
    rw [← hnsq, mul_one] at hq
    linarith

/-- **Bullo's Lemma 2.7 (Loewner LMI form)**: on a nonempty finite index type,
`hP.weightedLogNorm A ≤ b ↔ P * A + Aᵀ * P ≤ (2 * b) • P`. -/
theorem PosDef.weightedLogNorm_le_iff [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (A : Matrix n n ℝ) (b : ℝ) :
    hP.weightedLogNorm A ≤ b ↔ P * A + Aᵀ * P ≤ (2 * b) • P := by
  rw [hP.weightedLogNorm_le_iff_posSemidef, Matrix.le_iff]

/-- **Variational `IsLeast` characterization of `weightedLogNorm`**: `hP.weightedLogNorm A` is the
minimum `b : ℝ` satisfying `P * A + Aᵀ * P ≤ (2 * b) • P`. -/
theorem PosDef.isLeast_weightedLogNorm [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (A : Matrix n n ℝ) :
    IsLeast {b : ℝ | P * A + Aᵀ * P ≤ (2 * b) • P} (hP.weightedLogNorm A) :=
  ⟨(hP.weightedLogNorm_le_iff A (hP.weightedLogNorm A)).mp le_rfl,
    fun b hb ↦ (hP.weightedLogNorm_le_iff A b).mpr hb⟩

end WeightedLogNorm

end Matrix

/-! ### 3. Unconditional Normed Norm Right-Derivative Bridge -/

namespace NormedSpace

/-- In any real normed space `E`, if a curve `z : ℝ → E` has right-hand derivative `v` at `t`
within `Ici t`, then `u ↦ ‖z u‖` has right-hand derivative `normTangentPos (z t) v` at `t` within
`Ici t` (without smoothness of the norm or completeness). -/
theorem hasDerivWithinAt_norm_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {z : ℝ → E} {v : E} {t : ℝ}
    (hz : HasDerivWithinAt z v (Ici t) t) :
    HasDerivWithinAt (fun u ↦ ‖z u‖) (normTangentPos (z t) v) (Ici t) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hz ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have htan := (tendsto_norm_sub_div_nhdsGT_zero (z t) v).eventually
    (Metric.closedBall_mem_nhds _ hε2)
  rw [eventually_nhdsWithin_iff] at htan
  have hsub : Tendsto (fun u : ℝ ↦ u - t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using ((by fun_prop : Continuous fun u : ℝ ↦ u - t).tendsto t)
  have htan' : ∀ᶠ u in 𝓝[Ici t] t,
      |‖z t + (u - t) • v‖ - ‖z t‖ - (u - t) * normTangentPos (z t) v| ≤
        (ε / 2) * ‖u - t‖ := by
    filter_upwards [nhdsWithin_le_nhds (hsub.eventually htan), self_mem_nhdsWithin]
      with u hu (htu : t ≤ u)
    rcases eq_or_lt_of_le htu with rfl | hlt
    · simp
    · have hpos : 0 < u - t := sub_pos.mpr hlt
      have h1 : |(‖z t + (u - t) • v‖ - ‖z t‖) / (u - t) - normTangentPos (z t) v| ≤ ε / 2 := by
        simpa [Real.dist_eq] using hu hpos
      have h2 :
          |((‖z t + (u - t) • v‖ - ‖z t‖) / (u - t) - normTangentPos (z t) v) * (u - t)| ≤
            (ε / 2) * ‖u - t‖ := by
        rw [abs_mul, abs_of_pos hpos, Real.norm_of_nonneg hpos.le]
        exact mul_le_mul_of_nonneg_right h1 hpos.le
      rwa [sub_mul, div_mul_cancel₀ _ hpos.ne', mul_comm (normTangentPos (z t) v)] at h2
  filter_upwards [hz hε2, htan'] with u hzu hut
  rw [Real.norm_eq_abs, smul_eq_mul]
  have htri : |‖z u‖ - ‖z t‖ - (u - t) * normTangentPos (z t) v| ≤
      |‖z u‖ - ‖z t + (u - t) • v‖| +
        |‖z t + (u - t) • v‖ - ‖z t‖ - (u - t) * normTangentPos (z t) v| := by
    have heq : ‖z u‖ - ‖z t‖ - (u - t) * normTangentPos (z t) v =
        (‖z u‖ - ‖z t + (u - t) • v‖) +
          (‖z t + (u - t) • v‖ - ‖z t‖ - (u - t) * normTangentPos (z t) v) := by ring
    rw [heq]; exact abs_add_le _ _
  have hrev : |‖z u‖ - ‖z t + (u - t) • v‖| ≤ ‖z u - z t - (u - t) • v‖ := by
    simpa [sub_sub] using abs_norm_sub_norm_le (z u) (z t + (u - t) • v)
  linarith

end NormedSpace

/-! ### 4. Strong Infinitesimal Contraction: Smooth and Rademacher Bridges -/

namespace ODE

section ContractionDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Strong infinitesimal contraction** (Bullo, Definition 3.8): `f : ℝ → E → E` is strongly
infinitesimally contracting on `C : Set E` with contraction rate `c : ℝ` if `0 < c` and
`(fderiv ℝ (f t) x).logNorm ≤ -c` for all `t ≥ 0` and all `x ∈ C`. -/
def IsStronglyContractingOn (C : Set E) (c : ℝ) (f : ℝ → E → E) : Prop :=
  0 < c ∧ ∀ t ≥ 0, ∀ x ∈ C, (fderiv ℝ (f t) x).logNorm ≤ -c

/-- Definitional unfolding of `ODE.IsStronglyContractingOn`. -/
theorem isStronglyContractingOn_def (C : Set E) (c : ℝ) (f : ℝ → E → E) :
    IsStronglyContractingOn C c f =
      (0 < c ∧ ∀ t ≥ 0, ∀ x ∈ C, (fderiv ℝ (f t) x).logNorm ≤ -c) := by rfl

@[simp, grind =] theorem isStronglyContractingOn_iff {C : Set E} {c : ℝ} {f : ℝ → E → E} :
    IsStronglyContractingOn C c f ↔
      0 < c ∧ ∀ t ≥ 0, ∀ x ∈ C, (fderiv ℝ (f t) x).logNorm ≤ -c := by rfl

/-- Positivity of the contraction rate for `ODE.IsStronglyContractingOn`. -/
theorem IsStronglyContractingOn.pos {C : Set E} {c : ℝ} {f : ℝ → E → E}
    (hf : IsStronglyContractingOn C c f) : 0 < c := hf.1

/-- Pointwise Jacobian logarithmic-norm bound for `ODE.IsStronglyContractingOn`. -/
theorem IsStronglyContractingOn.logNorm_fderiv_le {C : Set E} {c : ℝ} {f : ℝ → E → E}
    (hf : IsStronglyContractingOn C c f) {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ C) :
    (fderiv ℝ (f t) x).logNorm ≤ -c := hf.2 t ht x hx

/-- Subset monotonicity of `ODE.IsStronglyContractingOn`. -/
theorem IsStronglyContractingOn.mono_set {C₁ C₂ : Set E} {c : ℝ} {f : ℝ → E → E}
    (hf : IsStronglyContractingOn C₂ c f) (hC : C₁ ⊆ C₂) : IsStronglyContractingOn C₁ c f :=
  ⟨hf.1, fun t ht x hx ↦ hf.2 t ht x (hC hx)⟩

/-- Rate monotonicity of `ODE.IsStronglyContractingOn`. -/
theorem IsStronglyContractingOn.mono_rate {C : Set E} {c₁ c₂ : ℝ} {f : ℝ → E → E}
    (hf : IsStronglyContractingOn C c₂ f) (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) :
    IsStronglyContractingOn C c₁ f :=
  ⟨hc₁, fun t ht x hx ↦ (hf.2 t ht x hx).trans (neg_le_neg hle)⟩

/-- **Strong autonomous infinitesimal contraction**: `F : E → E` is strongly infinitesimally
contracting on `C : Set E` with contraction rate `c : ℝ` if `(fun _ ↦ F)` satisfies
`ODE.IsStronglyContractingOn C c (fun _ ↦ F)`. -/
def IsStronglyContractingAutonomousOn (C : Set E) (c : ℝ) (F : E → E) : Prop :=
  IsStronglyContractingOn C c (fun _ ↦ F)

/-- Definitional unfolding of `ODE.IsStronglyContractingAutonomousOn`. -/
theorem isStronglyContractingAutonomousOn_def (C : Set E) (c : ℝ) (F : E → E) :
    IsStronglyContractingAutonomousOn C c F = IsStronglyContractingOn C c (fun _ ↦ F) := by rfl

@[simp, grind =] theorem isStronglyContractingAutonomousOn_iff {C : Set E} {c : ℝ} {F : E → E} :
    IsStronglyContractingAutonomousOn C c F ↔
      0 < c ∧ ∀ x ∈ C, (fderiv ℝ F x).logNorm ≤ -c :=
  ⟨fun ⟨hc, h⟩ ↦ ⟨hc, h 0 le_rfl⟩, fun ⟨hc, h⟩ ↦ ⟨hc, fun _ _ ↦ h⟩⟩

/-- Positivity of the contraction rate for `ODE.IsStronglyContractingAutonomousOn`. -/
theorem IsStronglyContractingAutonomousOn.pos {C : Set E} {c : ℝ} {F : E → E}
    (hF : IsStronglyContractingAutonomousOn C c F) : 0 < c := hF.1

/-- Pointwise Jacobian logarithmic-norm bound for `ODE.IsStronglyContractingAutonomousOn`. -/
theorem IsStronglyContractingAutonomousOn.logNorm_fderiv_le {C : Set E} {c : ℝ} {F : E → E}
    (hF : IsStronglyContractingAutonomousOn C c F) {x : E} (hx : x ∈ C) :
    (fderiv ℝ F x).logNorm ≤ -c := hF.2 0 le_rfl x hx

/-- Viewing an autonomous strongly contracting field as a time-invariant contracting field. -/
theorem IsStronglyContractingAutonomousOn.isStronglyContractingOn {C : Set E} {c : ℝ} {F : E → E}
    (hF : IsStronglyContractingAutonomousOn C c F) :
    IsStronglyContractingOn C c (fun _ ↦ F) := hF

/-- Subset monotonicity of `ODE.IsStronglyContractingAutonomousOn`. -/
theorem IsStronglyContractingAutonomousOn.mono_set {C₁ C₂ : Set E} {c : ℝ} {F : E → E}
    (hF : IsStronglyContractingAutonomousOn C₂ c F) (hC : C₁ ⊆ C₂) :
    IsStronglyContractingAutonomousOn C₁ c F := IsStronglyContractingOn.mono_set hF hC

/-- Rate monotonicity of `ODE.IsStronglyContractingAutonomousOn`. -/
theorem IsStronglyContractingAutonomousOn.mono_rate {C : Set E} {c₁ c₂ : ℝ} {F : E → E}
    (hF : IsStronglyContractingAutonomousOn C c₂ F) (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) :
    IsStronglyContractingAutonomousOn C c₁ F := IsStronglyContractingOn.mono_rate hF hc₁ hle

end ContractionDefs

section InfinitesimalBridge

/-- **Differentiable Ascoli--Mazur mean-value contraction bridge**: if `C` is convex, `g : E → E`
is differentiable at every point of `C`, and `(fderiv ℝ g z).logNorm ≤ b` for all `z ∈ C`, then
`NormedSpace.normTangentPos (x - y) (g x - g y) ≤ b * ‖x - y‖` for all `x, y ∈ C` (valid in any
real normed vector space without completeness or norm smoothness). -/
theorem normTangentPos_sub_le_of_fderiv_logNorm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {g : E → E} {b : ℝ}
    (hC : Convex ℝ C) (hg_diff : ∀ z ∈ C, DifferentiableAt ℝ g z)
    (hg_log : ∀ z ∈ C, (fderiv ℝ g z).logNorm ≤ b)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    NormedSpace.normTangentPos (x - y) (g x - g y) ≤ b * ‖x - y‖ := by
  set v := x - y
  obtain ⟨ℓ, ⟨hℓ_norm, hℓ_v⟩, hℓ_g⟩ :=
    (NormedSpace.isGreatest_normTangentPos v (g x - g y)).1
  let γ : ℝ → E := fun s ↦ y + s • v
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ C := fun s hs ↦ hC.add_smul_sub_mem hy hx hs
  let Φ : ℝ → ℝ := fun s ↦ ℓ (g (γ s)) - (b * ‖v‖) * s
  have hΦ_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt Φ (ℓ (fderiv ℝ g (γ s) v) - b * ‖v‖) s ∧
        ℓ (fderiv ℝ g (γ s) v) - b * ‖v‖ ≤ 0 := fun s hs ↦ by
    have hγd : HasDerivAt γ v s :=
      ((hasDerivAt_const s y).add ((hasDerivAt_id s).smul_const v)).congr_deriv (by simp)
    have hgd : HasDerivAt (fun r ↦ g (γ r)) (fderiv ℝ g (γ s) v) s :=
      (hg_diff (γ s) (hγ_mem s hs)).hasFDerivAt.comp_hasDerivAt s hγd
    have hψd : HasDerivAt (fun r ↦ ℓ (g (γ r))) (ℓ (fderiv ℝ g (γ s) v)) s :=
      ℓ.hasFDerivAt.comp_hasDerivAt s hgd
    have hlin : HasDerivAt (fun r : ℝ ↦ (b * ‖v‖) * r) (b * ‖v‖) s := by
      simpa using (hasDerivAt_id s).const_mul (b * ‖v‖)
    have hbound : ℓ (fderiv ℝ g (γ s) v) ≤ b * ‖v‖ :=
      (NormedSpace.apply_le_normTangentPos_of_norm_le_one hℓ_norm hℓ_v _).trans <|
        (ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm _ v).trans <|
          mul_le_mul_of_nonneg_right (hg_log (γ s) (hγ_mem s hs)) (norm_nonneg v)
    exact ⟨hψd.sub hlin, sub_nonpos.mpr hbound⟩
  have hanti : AntitoneOn Φ (Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
      (fun s hs ↦ (hΦ_deriv s hs).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hΦ_deriv s (interior_subset hs)).1.hasDerivWithinAt)
      (fun s hs ↦ (hΦ_deriv s (interior_subset hs)).2)
  have h10 : Φ 1 ≤ Φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hdiff_eq : ℓ (g x - g y) = ℓ (g (γ 1)) - ℓ (g (γ 0)) := by simp [γ, v, map_sub]
  dsimp [Φ] at h10
  linarith [hℓ_g, hdiff_eq]

private lemma ae_ae_add_smul_notMem_of_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {N : Set E}
    (hN_meas : MeasurableSet N) (hN_zero : μ N = 0) (v : E) :
    ∀ᵐ w ∂μ, ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), w + s • v ∉ N := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let M : Set (E × ℝ) := {p : E × ℝ | p.1 + p.2 • v ∈ N}
  have hM_meas : MeasurableSet M :=
    hN_meas.preimage (by fun_prop : Measurable fun p : E × ℝ ↦ p.1 + p.2 • v)
  have hprod_zero : (μ.prod ν) M = 0 := by
    rw [Measure.prod_apply_symm hM_meas]
    have hslice : ∀ s : ℝ, μ ((fun w : E ↦ (w, s)) ⁻¹' M) = 0 := fun s ↦ by
      change μ ((· + s • v) ⁻¹' N) = 0; rw [measure_preimage_add_right, hN_zero]
    simp [hslice]
  rw [Measure.prod_apply hM_meas, lintegral_eq_zero_iff (measurable_measure_prodMk_left hM_meas)]
    at hprod_zero
  filter_upwards [hprod_zero] with w hw
  simp only [Pi.zero_apply] at hw
  rw [ae_iff]
  convert hw using 2
  ext a; simp [M]

/-- **Rademacher locally Lipschitz contraction bridge in finite dimension**: if `E` is
finite-dimensional, `C : Set E` is convex and open, `g : E → E` is locally Lipschitz on `C`, and
`(fderiv ℝ g z).logNorm ≤ b` at every `z ∈ C` where `g` is differentiable, then
`NormedSpace.normTangentPos (x - y) (g x - g y) ≤ b * ‖x - y‖` for all `x, y ∈ C`. -/
theorem normTangentPos_sub_le_of_locallyLipschitzOn_fderiv_logNorm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {g : E → E} {b : ℝ}
    (hC_conv : Convex ℝ C) (hC_open : IsOpen C) (hg_loc : LocallyLipschitzOn C g)
    (hg_log : ∀ z ∈ C, DifferentiableAt ℝ g z → (fderiv ℝ g z).logNorm ≤ b)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    NormedSpace.normTangentPos (x - y) (g x - g y) ≤ b * ‖x - y‖ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := (Module.Basis.ofVectorSpace ℝ E).addHaar
  set v := x - y
  obtain ⟨ℓ, ⟨hℓ_norm, hℓ_v⟩, hℓ_g⟩ :=
    (NormedSpace.isGreatest_normTangentPos v (g x - g y)).1
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hC_open.mem_nhds hx)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hC_open.mem_nhds hy)
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  let T : Set E := (fun p : E × ℝ ↦ p.1 + p.2 • v) '' (Metric.closedBall y r ×ˢ Icc (0 : ℝ) 1)
  have hT_compact : IsCompact T :=
    ((isCompact_closedBall y r).prod isCompact_Icc).image (by fun_prop)
  have hT_sub : T ⊆ C := by
    rintro _ ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
    have hwC : w ∈ C := hr₂_sub (Metric.closedBall_subset_closedBall (min_le_right r₁ r₂) hw)
    have hwvC : w + v ∈ C := by
      apply hr₁_sub
      rw [Metric.mem_closedBall, dist_eq_norm, show w + v - x = w - y by simp [v]; abel,
        ← dist_eq_norm]
      exact hw.trans (min_le_left r₁ r₂)
    simpa [v, smul_sub, sub_smul] using hC_conv.add_smul_sub_mem hwC hwvC hs
  obtain ⟨L, hL_lip⟩ := (hg_loc.mono hT_sub).exists_lipschitzOnWith_of_compact hT_compact
  let N₀ : Set E := {z : E | z ∈ T ∧ ¬ DifferentiableWithinAt ℝ g T z}
  have hN₀_null : μ N₀ = 0 := by
    rw [← compl_compl N₀, ← mem_ae_iff]
    filter_upwards [hL_lip.ae_differentiableWithinAt_of_mem] with z hz hzN₀
    exact hzN₀.2 (hz hzN₀.1)
  obtain ⟨N, hN₀_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hN₀_null
  have hae_w := ae_ae_add_smul_notMem_of_null μ hN_meas hN_zero v
  have hseg_ac_base : ∀ w : E, AbsolutelyContinuousOnInterval (fun s : ℝ ↦ w + s • v) 0 1 :=
    fun w ↦ (((LipschitzWith.const w).add
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).lipschitzWith)).lipschitzOnWith
        (s := uIcc 0 1)).absolutelyContinuousOnInterval
  have hball_bound : ∀ ε ∈ Ioo (0 : ℝ) r,
      ∃ w ∈ Metric.ball y ε, ℓ (g (w + v) - g w) ≤ b * ‖v‖ := by
    rintro ε ⟨hε_pos, hε_lt⟩
    have hpos_meas : μ (Metric.ball y ε) ≠ 0 :=
      Metric.isOpen_ball.measure_ne_zero μ (Metric.nonempty_ball.mpr hε_pos)
    have hex : (Metric.ball y ε ∩
        {w : E | ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), w + s • v ∉ N}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hpos_meas (measure_mono_null
        (Set.disjoint_iff_inter_eq_empty.mpr hempty |>.subset_compl_right)
        (mem_ae_iff.mp hae_w))
    obtain ⟨w, hw_ball, hw_ae⟩ := hex
    have hw_r : dist w y < r := hw_ball.trans hε_lt
    have hw_maps : MapsTo (fun s : ℝ ↦ w + s • v) (uIcc (0 : ℝ) 1) T := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      exact ⟨(w, s), ⟨hw_r.le, hs⟩, rfl⟩
    let ψ : ℝ → ℝ := fun s ↦ ℓ (g (w + s • v))
    have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 1 :=
      (ℓ.lipschitzWith.comp_lipschitzOnWith hL_lip).comp_absolutelyContinuousOnInterval
        hw_maps (hseg_ac_base w)
    have hψ_deriv_le : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1), deriv ψ s ≤ b * ‖v‖ := by
      filter_upwards [hw_ae, ae_restrict_mem measurableSet_Icc] with s hs_notN hs_Icc
      have hT_nhds : T ∈ 𝓝 (w + s • v) := by
        refine Filter.mem_of_superset (Metric.ball_mem_nhds _ (sub_pos.mpr hw_r)) fun z hz ↦ ?_
        refine ⟨(z - s • v, s), ⟨?_, hs_Icc⟩, sub_add_cancel z (s • v)⟩
        rw [Metric.mem_closedBall, dist_eq_norm,
          show z - s • v - y = (z - (w + s • v)) + (w - y) by abel]
        have h1 : ‖z - (w + s • v)‖ < r - dist w y := by simpa [dist_eq_norm] using hz
        linarith [norm_add_le (z - (w + s • v)) (w - y), dist_eq_norm w y]
      have hwsv_T : w + s • v ∈ T := mem_of_mem_nhds hT_nhds
      have hdiff_within : DifferentiableWithinAt ℝ g T (w + s • v) := by
        by_contra hnd; exact hs_notN (hN₀_sub ⟨hwsv_T, hnd⟩)
      have hdiff_at : DifferentiableAt ℝ g (w + s • v) := hdiff_within.differentiableAt hT_nhds
      have hγd : HasDerivAt (fun τ : ℝ ↦ w + τ • v) v s :=
        ((hasDerivAt_const s w).add ((hasDerivAt_id s).smul_const v)).congr_deriv (by simp)
      have hψd : HasDerivAt ψ (ℓ (fderiv ℝ g (w + s • v) v)) s :=
        ℓ.hasFDerivAt.comp_hasDerivAt s (hdiff_at.hasFDerivAt.comp_hasDerivAt s hγd)
      rw [hψd.deriv]
      exact (NormedSpace.apply_le_normTangentPos_of_norm_le_one hℓ_norm hℓ_v _).trans <|
        (ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm _ v).trans <|
          mul_le_mul_of_nonneg_right (hg_log (w + s • v) (hT_sub hwsv_T) hdiff_at) (norm_nonneg v)
    have hint_le : ψ 1 - ψ 0 ≤ b * ‖v‖ := by
      rw [← hψ_ac.integral_deriv_eq_sub]
      calc (∫ s in (0 : ℝ)..1, deriv ψ s)
        _ ≤ ∫ _ in (0 : ℝ)..1, b * ‖v‖ :=
          intervalIntegral.integral_mono_ae_restrict zero_le_one hψ_ac.intervalIntegrable_deriv
            intervalIntegrable_const hψ_deriv_le
        _ = b * ‖v‖ := by simp
    exact ⟨w, hw_ball, by simpa [ψ, map_sub] using hint_le⟩
  have hg_contOn : ContinuousOn g C := hg_loc.continuousOn
  have hg_cont_y : ContinuousAt g y := hg_contOn.continuousAt (hC_open.mem_nhds hy)
  have hg_cont_x : ContinuousAt g x := hg_contOn.continuousAt (hC_open.mem_nhds hx)
  have hφ_cont : ContinuousAt (fun w : E ↦ ℓ (g (w + v) - g w)) y := by
    have h1 : ContinuousAt (fun w : E ↦ g (w + v)) y :=
      ContinuousAt.comp (show ContinuousAt g (y + v) by simpa [v] using hg_cont_x)
        (continuous_id.add continuous_const).continuousAt
    exact ℓ.continuous.continuousAt.comp (h1.sub hg_cont_y)
  by_contra hnot; push Not at hnot
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hφ_cont ((ℓ (g x - g y) - b * ‖v‖) / 2) (by linarith [hℓ_g])
  let ε : ℝ := min (δ / 2) (r / 2)
  have hε_mem : ε ∈ Ioo (0 : ℝ) r :=
    ⟨lt_min (half_pos hδ_pos) (half_pos hr_pos), (min_le_right _ _).trans_lt (half_lt_self hr_pos)⟩
  obtain ⟨w, hw_ball, hw_le⟩ := hball_bound ε hε_mem
  have hw_δ : dist w y < δ := hw_ball.trans_le ((min_le_left _ _).trans (half_le_self hδ_pos.le))
  have hclose := hδ hw_δ
  rw [Real.dist_eq, show y + v = x by simp [v]] at hclose
  linarith [(abs_lt.mp hclose).1, hℓ_g]

/-- **Rademacher `LipschitzOnWith` contraction bridge** on a convex open subset of a
finite-dimensional real normed space. -/
theorem normTangentPos_sub_le_of_lipschitzOnWith_fderiv_logNorm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {g : E → E} {K : ℝ≥0} {b : ℝ}
    (hC_conv : Convex ℝ C) (hC_open : IsOpen C) (hg_lip : LipschitzOnWith K g C)
    (hg_log : ∀ z ∈ C, DifferentiableAt ℝ g z → (fderiv ℝ g z).logNorm ≤ b)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    NormedSpace.normTangentPos (x - y) (g x - g y) ≤ b * ‖x - y‖ :=
  normTangentPos_sub_le_of_locallyLipschitzOn_fderiv_logNorm_le hC_conv hC_open
    (fun _ _ ↦ ⟨K, C, self_mem_nhdsWithin, hg_lip⟩) hg_log hx hy

/-- **Rademacher global `LipschitzWith` contraction bridge** on a finite-dimensional real normed
space. -/
theorem normTangentPos_sub_le_of_lipschitzWith_fderiv_logNorm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → E} {K : ℝ≥0} {b : ℝ} (hg_lip : LipschitzWith K g)
    (hg_log : ∀ z : E, DifferentiableAt ℝ g z → (fderiv ℝ g z).logNorm ≤ b) (x y : E) :
    NormedSpace.normTangentPos (x - y) (g x - g y) ≤ b * ‖x - y‖ :=
  normTangentPos_sub_le_of_lipschitzOnWith_fderiv_logNorm_le convex_univ isOpen_univ
    hg_lip.lipschitzOnWith (fun z _ ↦ hg_log z) (mem_univ x) (mem_univ y)

end InfinitesimalBridge

/-! ### 5. Incremental Exponential Trajectory Convergence, Unique Equilibria, and ISS -/

section TrajectoryContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Compact-interval incremental trajectory bound**: on `[t₀, b]`, if
`NormedSpace.normTangentPos (x - y) (f t x - f t y) ≤ -c * ‖x - y‖` on `C`, then any two continuous
forward trajectories in `C` satisfy `‖x t - y t‖ ≤ exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖`. -/
theorem norm_sub_le_exp_mul_of_normTangentPos_le_Icc {C : Set E} {f : ℝ → E → E}
    {x y : ℝ → E} {t₀ b c : ℝ}
    (hcon : ∀ t ∈ Ico t₀ b, ∀ u ∈ C, ∀ v ∈ C,
      NormedSpace.normTangentPos (u - v) (f t u - f t v) ≤ -c * ‖u - v‖)
    (hx : ContinuousOn x (Icc t₀ b)) (hy : ContinuousOn y (Icc t₀ b))
    (hxC : ∀ t ∈ Ico t₀ b, x t ∈ C) (hyC : ∀ t ∈ Ico t₀ b, y t ∈ C)
    (hx' : ∀ t ∈ Ico t₀ b, HasDerivWithinAt x (f t (x t)) (Ici t) t)
    (hy' : ∀ t ∈ Ico t₀ b, HasDerivWithinAt y (f t (y t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc t₀ b) :
    ‖x t - y t‖ ≤ Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ := by
  have h := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ ‖x s - y s‖)
    (V' := fun s ↦ NormedSpace.normTangentPos (x s - y s) (f s (x s) - f s (y s)))
    (a := t₀) (b := b) (lam := c) (hx.sub hy).norm
    (fun s hs ↦ NormedSpace.hasDerivWithinAt_norm_of_hasDerivWithinAt
      ((hx' s hs).sub (hy' s hs)))
    (fun s hs ↦ hcon s hs (x s) (hxC s hs) (y s) (hyC s hs)) ht
  simpa only [neg_mul, mul_comm ‖x t₀ - y t₀‖] using h

/-- **Half-line incremental trajectory contraction**: on `[t₀, ∞)`, if
`NormedSpace.normTangentPos (x - y) (f t x - f t y) ≤ -c * ‖x - y‖` on `C`, then any two continuous
forward trajectories in `C` satisfy `‖x t - y t‖ ≤ exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖` for all
`t ≥ t₀`. -/
theorem norm_sub_le_exp_mul_of_normTangentPos_le {C : Set E} {f : ℝ → E → E}
    {x y : ℝ → E} {t₀ c : ℝ}
    (hcon : ∀ t ≥ t₀, ∀ u ∈ C, ∀ v ∈ C,
      NormedSpace.normTangentPos (u - v) (f t u - f t v) ≤ -c * ‖u - v‖)
    (hx : ContinuousOn x (Ici t₀)) (hy : ContinuousOn y (Ici t₀))
    (hxC : ∀ t ≥ t₀, x t ∈ C) (hyC : ∀ t ≥ t₀, y t ∈ C)
    (hx' : ∀ t ≥ t₀, HasDerivWithinAt x (f t (x t)) (Ici t) t)
    (hy' : ∀ t ≥ t₀, HasDerivWithinAt y (f t (y t)) (Ici t) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t - y t‖ ≤ Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ := by
  have h := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (g := fun s ↦ ‖x s - y s‖)
    (g' := fun s ↦ NormedSpace.normTangentPos (x s - y s) (f s (x s) - f s (y s)))
    (T := t₀) (lam := c) (hx.sub hy).norm
    (fun s hs ↦ NormedSpace.hasDerivWithinAt_norm_of_hasDerivWithinAt
      ((hx' s hs).sub (hy' s hs)))
    (fun s hs ↦ hcon s hs (x s) (hxC s hs) (y s) (hyC s hs)) ht
  simpa only [neg_mul, mul_comm ‖x t₀ - y t₀‖] using h

/-- **Perturbed two-trajectory incremental ISS bound**: under contraction rate `0 < c` and additive
disturbances `wx, wy` satisfying `‖wx t - wy t‖ ≤ W` for `t ≥ t₀`,
`‖x t - y t‖ ≤ exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ + (W / c) * (1 - exp (-c * (t - t₀)))`. -/
theorem norm_sub_le_of_normTangentPos_le_of_disturbance {C : Set E} {f : ℝ → E → E}
    {x y wx wy : ℝ → E} {t₀ c W : ℝ} (hc : 0 < c)
    (hcon : ∀ t ≥ t₀, ∀ u ∈ C, ∀ v ∈ C,
      NormedSpace.normTangentPos (u - v) (f t u - f t v) ≤ -c * ‖u - v‖)
    (hx : ContinuousOn x (Ici t₀)) (hy : ContinuousOn y (Ici t₀))
    (hxC : ∀ t ≥ t₀, x t ∈ C) (hyC : ∀ t ≥ t₀, y t ∈ C)
    (hx' : ∀ t ≥ t₀, HasDerivWithinAt x (f t (x t) + wx t) (Ici t) t)
    (hy' : ∀ t ≥ t₀, HasDerivWithinAt y (f t (y t) + wy t) (Ici t) t)
    (hw : ∀ t ≥ t₀, ‖wx t - wy t‖ ≤ W) {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t - y t‖ ≤ Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ +
      (W / c) * (1 - Real.exp (-c * (t - t₀))) := by
  have h := le_affine_exp_of_hasDerivWithinAt_le
    (V := fun s ↦ ‖x s - y s‖)
    (V' := fun s ↦
      NormedSpace.normTangentPos (x s - y s) ((f s (x s) - f s (y s)) + (wx s - wy s)))
    (a := t₀) (μ := c) (c := W) hc (hx.sub hy).norm
    (fun s hs ↦ by
      have hd := (hx' s hs).sub (hy' s hs)
      rw [show (f s (x s) + wx s) - (f s (y s) + wy s) =
        (f s (x s) - f s (y s)) + (wx s - wy s) by abel] at hd
      exact NormedSpace.hasDerivWithinAt_norm_of_hasDerivWithinAt hd)
    (fun s hs ↦ by
      have h1 := NormedSpace.normTangentPos_add_le (x s - y s)
        (f s (x s) - f s (y s)) (wx s - wy s)
      have h2 := hcon s hs (x s) (hxC s hs) (y s) (hyC s hs)
      have h3 := NormedSpace.normTangentPos_le_norm (x s - y s) (wx s - wy s)
      linarith [hw s hs]) ht
  rwa [mul_comm ‖x t₀ - y t₀‖] at h

/-- **Bullo Theorem 3.9 (differentiable case)**: if `C` is convex, `f` satisfies
`ODE.IsStronglyContractingOn C c f`, and `f t` is differentiable on `C` for `t ≥ t₀ ≥ 0`, then any
two trajectories in `C` satisfy `‖x t - y t‖ ≤ exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖` for `t ≥ t₀`.
-/
theorem norm_sub_le_exp_mul_of_isStronglyContractingOn {C : Set E} {f : ℝ → E → E}
    {x y : ℝ → E} {t₀ c : ℝ}
    (hC : Convex ℝ C) (hf : IsStronglyContractingOn C c f) (ht₀ : 0 ≤ t₀)
    (hf_diff : ∀ t ≥ t₀, ∀ z ∈ C, DifferentiableAt ℝ (f t) z)
    (hx : ContinuousOn x (Ici t₀)) (hy : ContinuousOn y (Ici t₀))
    (hxC : ∀ t ≥ t₀, x t ∈ C) (hyC : ∀ t ≥ t₀, y t ∈ C)
    (hx' : ∀ t ≥ t₀, HasDerivWithinAt x (f t (x t)) (Ici t) t)
    (hy' : ∀ t ≥ t₀, HasDerivWithinAt y (f t (y t)) (Ici t) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t - y t‖ ≤ Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ :=
  norm_sub_le_exp_mul_of_normTangentPos_le
    (fun s hs _ hu _ hv ↦
      normTangentPos_sub_le_of_fderiv_logNorm_le hC (hf_diff s hs)
        (fun _ hz ↦ hf.logNorm_fderiv_le (ht₀.trans hs) hz) hu hv)
    hx hy hxC hyC hx' hy' ht

/-- **Bullo Theorem 3.9 (finite-dimensional Rademacher locally Lipschitz case)**: on a convex open
set `C` in a finite-dimensional real normed space `E`, if `f t` is locally Lipschitz on `C` and
`(fderiv ℝ (f t) z).logNorm ≤ -c` wherever differentiable on `C` for `t ≥ t₀`, then
`‖x t - y t‖ ≤ exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖` for all `t ≥ t₀`. -/
theorem norm_sub_le_exp_mul_of_locallyLipschitzOn_fderiv_logNorm_le [FiniteDimensional ℝ E]
    {C : Set E} {f : ℝ → E → E} {x y : ℝ → E} {t₀ c : ℝ}
    (hC_conv : Convex ℝ C) (hC_open : IsOpen C) (hf_loc : ∀ t ≥ t₀, LocallyLipschitzOn C (f t))
    (hf_log : ∀ t ≥ t₀, ∀ z ∈ C, DifferentiableAt ℝ (f t) z → (fderiv ℝ (f t) z).logNorm ≤ -c)
    (hx : ContinuousOn x (Ici t₀)) (hy : ContinuousOn y (Ici t₀))
    (hxC : ∀ t ≥ t₀, x t ∈ C) (hyC : ∀ t ≥ t₀, y t ∈ C)
    (hx' : ∀ t ≥ t₀, HasDerivWithinAt x (f t (x t)) (Ici t) t)
    (hy' : ∀ t ≥ t₀, HasDerivWithinAt y (f t (y t)) (Ici t) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t - y t‖ ≤ Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ :=
  norm_sub_le_exp_mul_of_normTangentPos_le
    (fun s hs _ hu _ hv ↦
      normTangentPos_sub_le_of_locallyLipschitzOn_fderiv_logNorm_le hC_conv hC_open
        (hf_loc s hs) (hf_log s hs) hu hv)
    hx hy hxC hyC hx' hy' ht

/-- **Bullo Theorem 3.9 (finite-dimensional Rademacher global Lipschitz case)**: if `E` is
finite-dimensional, `LipschitzWith (K t) (f t)`, and `(fderiv ℝ (f t) z).logNorm ≤ -c` wherever
`f t` is differentiable for `t ≥ t₀`, then `‖x t - y t‖ ≤ exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖`
for all `t ≥ t₀`. -/
theorem norm_sub_le_exp_mul_of_lipschitzWith_fderiv_logNorm_le [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {K : ℝ → ℝ≥0} {x y : ℝ → E} {t₀ c : ℝ}
    (hf_lip : ∀ t ≥ t₀, LipschitzWith (K t) (f t))
    (hf_log : ∀ t ≥ t₀, ∀ z : E, DifferentiableAt ℝ (f t) z → (fderiv ℝ (f t) z).logNorm ≤ -c)
    (hx : ContinuousOn x (Ici t₀)) (hy : ContinuousOn y (Ici t₀))
    (hx' : ∀ t ≥ t₀, HasDerivWithinAt x (f t (x t)) (Ici t) t)
    (hy' : ∀ t ≥ t₀, HasDerivWithinAt y (f t (y t)) (Ici t) t)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖x t - y t‖ ≤ Real.exp (-c * (t - t₀)) * ‖x t₀ - y t₀‖ :=
  norm_sub_le_exp_mul_of_normTangentPos_le (C := univ)
    (fun s hs u _ v _ ↦
      normTangentPos_sub_le_of_lipschitzWith_fderiv_logNorm_le (hf_lip s hs) (hf_log s hs) u v)
    hx hy (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hx' hy' ht

end TrajectoryContraction

section AutonomousEquilibrium

/-- **Strict contraction of the positive-time flow** `TauCeti.flowOfLipschitz F hv t`: for `0 < c`,
`0 < t`, and `NormedSpace.normTangentPos (x - y) (F x - F y) ≤ -c * ‖x - y‖` on a Banach space `E`,
the time-`t` map of `F` is a strict contraction with factor `exp (-c * t) < 1`. -/
theorem contractingWith_flowOfLipschitz_of_normTangentPos_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {K : ℝ≥0} (hv : LipschitzWith K F) {c : ℝ} (hc : 0 < c)
    (hcon : ∀ x y : E, NormedSpace.normTangentPos (x - y) (F x - F y) ≤ -c * ‖x - y‖)
    {t : ℝ} (ht : 0 < t) :
    ContractingWith (Real.exp (-c * t)).toNNReal (TauCeti.flowOfLipschitz F hv t) := by
  have hexp_lt : Real.exp (-c * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hcoe : ((Real.exp (-c * t)).toNNReal : ℝ) = Real.exp (-c * t) :=
    Real.coe_toNNReal _ (Real.exp_nonneg _)
  refine ⟨by exact_mod_cast hcoe.trans_lt hexp_lt, LipschitzWith.of_dist_le_mul fun x₀ y₀ ↦ ?_⟩
  rw [hcoe, dist_eq_norm, dist_eq_norm]
  have h := norm_sub_le_exp_mul_of_normTangentPos_le (C := univ) (f := fun _ ↦ F) (t₀ := 0) (c := c)
    (fun _ _ u _ v _ ↦ hcon u v)
    (TauCeti.isIntegralCurve_flowOfLipschitz hv x₀).continuous.continuousOn
    (TauCeti.isIntegralCurve_flowOfLipschitz hv y₀).continuous.continuousOn
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
    (fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv x₀ s).hasDerivWithinAt)
    (fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv y₀ s).hasDerivWithinAt) ht.le
  simpa only [sub_zero, Flow.map_zero_apply] using h

/-- **Bullo Theorem 3.12 (unique equilibrium existence)**: if `F : E → E` is globally `K`-Lipschitz
on a Banach space `E` and satisfies `NormedSpace.normTangentPos (x - y) (F x - F y) ≤ -c * ‖x - y‖`
with `0 < c`, then `F` admits a unique equilibrium `zStar : E` with `F zStar = 0`. -/
theorem existsUnique_equilibrium_of_normTangentPos_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {K : ℝ≥0} (hv : LipschitzWith K F) {c : ℝ} (hc : 0 < c)
    (hcon : ∀ x y : E, NormedSpace.normTangentPos (x - y) (F x - F y) ≤ -c * ‖x - y‖) :
    ∃! zStar : E, F zStar = 0 := by
  let Φ : E → E := TauCeti.flowOfLipschitz F hv 1
  have hΦ : ContractingWith (Real.exp (-c * 1)).toNNReal Φ :=
    contractingWith_flowOfLipschitz_of_normTangentPos_le hv hc hcon zero_lt_one
  let zStar : E := ContractingWith.fixedPoint Φ hΦ
  have hz_fix : Φ zStar = zStar := hΦ.fixedPoint_isFixedPt
  have hz_all : ∀ s : ℝ, TauCeti.flowOfLipschitz F hv s zStar = zStar := fun s ↦ by
    apply hΦ.fixedPoint_unique
    change TauCeti.flowOfLipschitz F hv 1 (TauCeti.flowOfLipschitz F hv s zStar) =
      TauCeti.flowOfLipschitz F hv s zStar
    rw [← Flow.map_add, add_comm, Flow.map_add]
    exact congrArg (TauCeti.flowOfLipschitz F hv s) hz_fix
  have hz_zero : F zStar = 0 := (TauCeti.forall_flowOfLipschitz_eq_self_iff hv zStar).mp hz_all
  refine ⟨zStar, hz_zero, fun w hw ↦ ?_⟩
  have h0 : 0 ≤ -c * ‖w - zStar‖ := by simpa [hw, hz_zero] using hcon w zStar
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith))

/-- **Global exponential convergence to equilibrium**: for any equilibrium `F zStar = 0`, any
continuous forward trajectory `γ` of `F` on `[0, ∞)` satisfies
`‖γ t - zStar‖ ≤ exp (-c * t) * ‖γ 0 - zStar‖` for all `t ≥ 0`. -/
theorem norm_sub_equilibrium_le_exp_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {γ : ℝ → E} {zStar : E} {c : ℝ}
    (hcon : ∀ x y : E, NormedSpace.normTangentPos (x - y) (F x - F y) ≤ -c * ‖x - y‖)
    (hzStar : F zStar = 0) (hγ : ContinuousOn γ (Ici 0))
    (hγ' : ∀ t ≥ 0, HasDerivWithinAt γ (F (γ t)) (Ici t) t) {t : ℝ} (ht : 0 ≤ t) :
    ‖γ t - zStar‖ ≤ Real.exp (-c * t) * ‖γ 0 - zStar‖ := by
  simpa only [sub_zero] using
    norm_sub_le_exp_mul_of_normTangentPos_le (C := univ) (f := fun _ ↦ F) (y := fun _ ↦ zStar)
      (t₀ := 0) (c := c) (fun _ _ u _ v _ ↦ hcon u v) hγ continuousOn_const
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hγ'
      (fun s _ ↦ by simpa only [hzStar] using (hasDerivAt_const s zStar).hasDerivWithinAt) ht

/-- **Perturbed equilibrium ISS bound**: if `0 < c`, `F zStar = 0`, and `γ` solves
`HasDerivWithinAt γ (F (γ t) + w t) (Ici t) t` with `‖w t‖ ≤ W` on `[0, ∞)`, then
`‖γ t - zStar‖ ≤ exp (-c * t) * ‖γ 0 - zStar‖ + (W / c) * (1 - exp (-c * t))` for all `t ≥ 0`. -/
theorem norm_sub_equilibrium_le_of_disturbance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {γ w : ℝ → E} {zStar : E} {c W : ℝ} (hc : 0 < c)
    (hcon : ∀ x y : E, NormedSpace.normTangentPos (x - y) (F x - F y) ≤ -c * ‖x - y‖)
    (hzStar : F zStar = 0) (hγ : ContinuousOn γ (Ici 0))
    (hγ' : ∀ t ≥ 0, HasDerivWithinAt γ (F (γ t) + w t) (Ici t) t)
    (hw : ∀ t ≥ 0, ‖w t‖ ≤ W) {t : ℝ} (ht : 0 ≤ t) :
    ‖γ t - zStar‖ ≤ Real.exp (-c * t) * ‖γ 0 - zStar‖ + (W / c) * (1 - Real.exp (-c * t)) := by
  simpa only [sub_zero] using
    norm_sub_le_of_normTangentPos_le_of_disturbance (C := univ) (f := fun _ ↦ F)
      (y := fun _ ↦ zStar) (wx := w) (wy := fun _ ↦ 0) (t₀ := 0) (c := c) (W := W) hc
      (fun _ _ u _ v _ ↦ hcon u v) hγ continuousOn_const
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) hγ'
      (fun s _ ↦ by simpa only [hzStar, add_zero] using
        (hasDerivAt_const s zStar).hasDerivWithinAt)
      (fun s hs ↦ by simpa only [sub_zero] using hw s hs) ht

/-- **Bullo Theorem 3.12 (differentiable `IsStronglyContractingAutonomousOn` specialization)**:
for globally Lipschitz differentiable `F` on a Banach space `E` with
`ODE.IsStronglyContractingAutonomousOn univ c F`, there is a unique equilibrium `zStar` and all
perturbed trajectories satisfy the exponential ISS bound. -/
theorem existsUnique_equilibrium_of_isStronglyContractingAutonomousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {K : ℝ≥0} {c : ℝ}
    (hv : LipschitzWith K F) (hF_diff : ∀ z : E, DifferentiableAt ℝ F z)
    (hF_con : IsStronglyContractingAutonomousOn univ c F) :
    ∃ zStar : E, F zStar = 0 ∧ (∀ y : E, F y = 0 → y = zStar) ∧
      ∀ (γ w : ℝ → E) (W : ℝ), ContinuousOn γ (Ici 0) →
        (∀ t ≥ 0, HasDerivWithinAt γ (F (γ t) + w t) (Ici t) t) →
        (∀ t ≥ 0, ‖w t‖ ≤ W) →
        ∀ t ≥ 0, ‖γ t - zStar‖ ≤ Real.exp (-c * t) * ‖γ 0 - zStar‖ +
          (W / c) * (1 - Real.exp (-c * t)) := by
  have hcon : ∀ x y : E, NormedSpace.normTangentPos (x - y) (F x - F y) ≤ -c * ‖x - y‖ :=
    fun x y ↦ normTangentPos_sub_le_of_fderiv_logNorm_le convex_univ (fun z _ ↦ hF_diff z)
      (fun _ hz ↦ hF_con.logNorm_fderiv_le hz) (mem_univ x) (mem_univ y)
  obtain ⟨zStar, hz, hunique⟩ := existsUnique_equilibrium_of_normTangentPos_le hv hF_con.pos hcon
  exact ⟨zStar, hz, hunique, fun γ w W hγ hγ' hw t ht ↦
    norm_sub_equilibrium_le_of_disturbance hF_con.pos hcon hz hγ hγ' hw ht⟩

/-- **Bullo Theorem 3.12 (finite-dimensional Rademacher `LipschitzWith` specialization)**: if `E`
is finite-dimensional, `LipschitzWith K F`, `0 < c`, and `(fderiv ℝ F z).logNorm ≤ -c` wherever `F`
is differentiable, then `F` admits a unique equilibrium `zStar` with global exponential ISS. -/
theorem existsUnique_equilibrium_of_lipschitzWith_fderiv_logNorm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {K : ℝ≥0} {c : ℝ}
    (hv : LipschitzWith K F) (hc : 0 < c)
    (hF_log : ∀ z : E, DifferentiableAt ℝ F z → (fderiv ℝ F z).logNorm ≤ -c) :
    ∃ zStar : E, F zStar = 0 ∧ (∀ y : E, F y = 0 → y = zStar) ∧
      ∀ (γ w : ℝ → E) (W : ℝ), ContinuousOn γ (Ici 0) →
        (∀ t ≥ 0, HasDerivWithinAt γ (F (γ t) + w t) (Ici t) t) →
        (∀ t ≥ 0, ‖w t‖ ≤ W) →
        ∀ t ≥ 0, ‖γ t - zStar‖ ≤ Real.exp (-c * t) * ‖γ 0 - zStar‖ +
          (W / c) * (1 - Real.exp (-c * t)) := by
  have hcon : ∀ x y : E, NormedSpace.normTangentPos (x - y) (F x - F y) ≤ -c * ‖x - y‖ :=
    normTangentPos_sub_le_of_lipschitzWith_fderiv_logNorm_le hv hF_log
  obtain ⟨zStar, hz, hunique⟩ := existsUnique_equilibrium_of_normTangentPos_le hv hc hcon
  exact ⟨zStar, hz, hunique, fun γ w W hγ hγ' hw t ht ↦
    norm_sub_equilibrium_le_of_disturbance hc hcon hz hγ hγ' hw ht⟩

/-- **Lyapunov LMI to strong infinitesimal contraction bridge**: if `0 < c` and
`P * A + Aᵀ * P ≤ -(2 * c) • P`, then `Matrix.toWeightedCLM P A` satisfies
`ODE.IsStronglyContractingAutonomousOn univ c` on `Matrix.WeightedEuclidean P`. -/
theorem isStronglyContractingAutonomousOn_toWeightedCLM_of_lmi {n : Type*} [Fintype n] [Nonempty n]
    {P : Matrix n n ℝ} [Fact P.PosDef] {A : Matrix n n ℝ} {c : ℝ}
    (hc : 0 < c) (hlmi : P * A + Aᵀ * P ≤ -(2 * c) • P) :
    IsStronglyContractingAutonomousOn univ c (Matrix.toWeightedCLM P A) := by
  have hP : P.PosDef := Fact.out
  rw [isStronglyContractingAutonomousOn_iff]
  refine ⟨hc, fun _ _ ↦ ?_⟩
  rw [(Matrix.toWeightedCLM P A).fderiv, ← hP.weightedLogNorm_eq_logNorm, hP.weightedLogNorm_le_iff]
  simpa [mul_neg, neg_smul] using hlmi

end AutonomousEquilibrium

end ODE

/-! ### 6. Weighted-vs.-Unweighted Separation, Nonsmooth, and Sharpness Witnesses -/

namespace Matrix

/-- Non-normal upper-triangular `2 × 2` Hurwitz matrix `![![-1, 4], ![0, -1]]` whose unweighted
Euclidean logarithmic norm equals `+1 > 0` while its diagonal-weighted logarithmic norm is
`≤ -1 / 2 < 0`. -/
def upperTriangularContractionMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(-1 : ℝ), 4], ![0, -1]]

/-- Exact unweighted Euclidean logarithmic norm `lpLogNorm 2 upperTriangularContractionMatrix = 1`.
-/
theorem lpLogNorm_two_upperTriangularContractionMatrix :
    lpLogNorm 2 upperTriangularContractionMatrix = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← weightedLogNorm_one_eq_lpLogNorm_two, PosDef.one.weightedLogNorm_le_iff_posSemidef]
    have hHerm : ((2 * (1 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) * upperTriangularContractionMatrix +
          upperTriangularContractionMatrixᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ))).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply]
      fin_cases i <;> fin_cases j <;> norm_num [upperTriangularContractionMatrix]
    rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hHerm]
    intro v
    have hq : star v ⬝ᵥ (((2 * (1 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) * upperTriangularContractionMatrix +
          upperTriangularContractionMatrixᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ))) *ᵥ v) =
        4 * (v 0 - v 1) ^ 2 := by
      simp only [Fin.sum_univ_two, dotProduct, mulVec, upperTriangularContractionMatrix,
        Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial, smul_eq_mul]
      norm_num; ring
    rw [hq]; positivity
  · rw [lpLogNorm_def]
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    have hu_sq : ‖u‖ ^ 2 = 2 := by
      rw [euclideanSpace_norm_sq_eq_dotProduct]; simp [u, dotProduct, Fin.sum_univ_two]; norm_num
    have hu_in : ⟪u, toLpCLM 2 upperTriangularContractionMatrix u⟫_ℝ = 2 := by
      simp [u, PiLp.inner_apply, toLpCLM_apply, Fin.sum_univ_two, upperTriangularContractionMatrix]
      norm_num
    have hle := ContinuousLinearMap.inner_le_logNorm_mul_norm_sq
      (toLpCLM 2 upperTriangularContractionMatrix) u
    rw [hu_sq, hu_in] at hle; linarith

/-- Strict separation between weighted and unweighted logarithmic norms: for diagonal
`P = Matrix.diagonal ![1, 16]`, `P` is positive definite and
`hP.weightedLogNorm upperTriangularContractionMatrix ≤ -1 / 2 < 0` while
`lpLogNorm 2 upperTriangularContractionMatrix = 1 > 0`. -/
theorem weightedLogNorm_upperTriangularContractionMatrix_le :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 16]
    ∃ hP : P.PosDef,
      0 < lpLogNorm 2 upperTriangularContractionMatrix ∧
        hP.weightedLogNorm upperTriangularContractionMatrix ≤ -1 / 2 := by
  intro P
  have hPHerm : P.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.diagonal]
  have hP : P.PosDef := by
    rw [posDef_iff_dotProduct_mulVec, and_iff_right hPHerm]
    intro x hx
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hnot; push Not at hnot
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hnot.1, hnot.2])
    have hq : star x ⬝ᵥ (P *ᵥ x) = x 0 ^ 2 + 16 * x 1 ^ 2 := by
      simp [P, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
    rw [hq]
    rcases hx01 with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (by positivity)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  refine ⟨hP, by rw [lpLogNorm_two_upperTriangularContractionMatrix]; norm_num, ?_⟩
  rw [hP.weightedLogNorm_le_iff_posSemidef]
  have hQHerm : ((2 * (-1 / 2 : ℝ)) • P -
      (P * upperTriangularContractionMatrix +
        upperTriangularContractionMatrixᵀ * P)).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.diagonal, upperTriangularContractionMatrix, Matrix.mul_apply,
        Fin.sum_univ_two]
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hQHerm]
  intro v
  have hq : star v ⬝ᵥ (((2 * (-1 / 2 : ℝ)) • P -
      (P * upperTriangularContractionMatrix +
        upperTriangularContractionMatrixᵀ * P)) *ᵥ v) = (v 0 - 4 * v 1) ^ 2 := by
    simp only [P, Fin.sum_univ_two, dotProduct, mulVec, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      upperTriangularContractionMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_trivial, smul_eq_mul]
    norm_num; ring
  rw [hq]; positivity

/-- Hurwitz companion matrix `![![0, 1], ![-2, -3]]` of the damped oscillator `q'' + 3 q' + 2 q = 0`
(eigenvalues `-1` and `-2`), which fails contraction under every diagonal weight yet contracts under
an off-diagonal positive-definite weight. -/
def dampedCompanionMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![-2, -3]]

/-- Every positive diagonal weight `D = Matrix.diagonal d` satisfies
`0 ≤ hD.weightedLogNorm dampedCompanionMatrix`. -/
theorem weightedLogNorm_dampedCompanionMatrix_diagonal_nonneg {d : Fin 2 → ℝ}
    (hD : (Matrix.diagonal d).PosDef) : 0 ≤ hD.weightedLogNorm dampedCompanionMatrix := by
  let _ : Fact (Matrix.diagonal d).PosDef := ⟨hD⟩
  let e₀ : WeightedEuclidean (Matrix.diagonal d) := toWeightedEuclidean ![1, 0]
  have he₀_ne : (![(1 : ℝ), 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hd0_pos : 0 < ‖e₀‖ ^ 2 := by
    rw [norm_sq_weightedEuclidean_apply]; simpa [e₀] using hD.dotProduct_mulVec_pos he₀_ne
  have hin0 : ⟪e₀, toWeightedCLM (Matrix.diagonal d) dampedCompanionMatrix e₀⟫_ℝ = 0 := by
    rw [inner_weightedEuclidean_apply, ofWeightedEuclidean_toWeightedCLM]
    simp [e₀, mulVec_diagonal, dotProduct, Fin.sum_univ_two, dampedCompanionMatrix]
  have hle := ContinuousLinearMap.inner_le_logNorm_mul_norm_sq
    (toWeightedCLM (Matrix.diagonal d) dampedCompanionMatrix) e₀
  rw [hin0, ← hD.weightedLogNorm_eq_logNorm] at hle
  exact nonneg_of_mul_nonneg_left hle hd0_pos

/-- Off-diagonal positive-definite weight `Q = ![![5, 1], ![1, 1]]` achieves strict contraction
`hQ.weightedLogNorm dampedCompanionMatrix ≤ -1 / 3 < 0`. -/
theorem weightedLogNorm_dampedCompanionMatrix_offDiag_le :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(5 : ℝ), 1], ![1, 1]]
    ∃ hQ : Q.PosDef, hQ.weightedLogNorm dampedCompanionMatrix ≤ -1 / 3 := by
  intro Q
  have hQHerm : Q.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ : Q.PosDef := by
    rw [posDef_iff_dotProduct_mulVec, and_iff_right hQHerm]
    intro x hx
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hnot; push Not at hnot
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hnot.1, hnot.2])
    have hq : star x ⬝ᵥ (Q *ᵥ x) = 4 * x 0 ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [Q, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    rcases hx01 with h0 | h1
    · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
    · by_cases h0 : x 0 = 0
      · rw [h0]; simp [sq_pos_of_ne_zero h1]
      · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  refine ⟨hQ, ?_⟩
  rw [hQ.weightedLogNorm_le_iff_posSemidef]
  have hMHerm : ((2 * (-1 / 3 : ℝ)) • Q -
      (Q * dampedCompanionMatrix + dampedCompanionMatrixᵀ * Q)).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Q, dampedCompanionMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hMHerm]
  intro v
  have hq : star v ⬝ᵥ (((2 * (-1 / 3 : ℝ)) • Q -
      (Q * dampedCompanionMatrix + dampedCompanionMatrixᵀ * Q)) *ᵥ v) =
      (2 / 3 : ℝ) * (v 0 - v 1) ^ 2 + (8 / 3 : ℝ) * v 1 ^ 2 := by
    simp only [Q, Fin.sum_univ_two, dotProduct, mulVec, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, dampedCompanionMatrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_trivial, smul_eq_mul]
    norm_num; ring
  rw [hq]; positivity

end Matrix

namespace ODE

/-- Nonsmooth piecewise-linear contracting vector field `x ↦ -2 * x + |x|` on `ℝ`. -/
def nonsmoothPiecewiseLinearContraction (x : ℝ) : ℝ := -2 * x + |x|

/-- Active nonsmooth Rademacher contraction witness: `nonsmoothPiecewiseLinearContraction` is
`3`-Lipschitz, is not differentiable at `0`, satisfies `(fderiv ℝ F z).logNorm ≤ -1` wherever
differentiable, and admits a unique equilibrium `0`. -/
theorem nonsmoothPiecewiseLinearContraction_witness :
    LipschitzWith 3 nonsmoothPiecewiseLinearContraction ∧
      ¬ DifferentiableAt ℝ nonsmoothPiecewiseLinearContraction 0 ∧
      (∀ z : ℝ, DifferentiableAt ℝ nonsmoothPiecewiseLinearContraction z →
        (fderiv ℝ nonsmoothPiecewiseLinearContraction z).logNorm ≤ -1) ∧
      ∃! zStar : ℝ, nonsmoothPiecewiseLinearContraction zStar = 0 := by
  have hlip : LipschitzWith 3 nonsmoothPiecewiseLinearContraction := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [nonsmoothPiecewiseLinearContraction, NNReal.coe_ofNat, Real.dist_eq]
    calc |-2 * x + |x| - (-2 * y + |y|)|
      _ = |-2 * (x - y) + (|x| - |y|)| := by ring_nf
      _ ≤ |-2 * (x - y)| + |(|x| - |y|)| := abs_add_le _ _
      _ ≤ 2 * |x - y| + |x - y| := by
          rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
          linarith [abs_abs_sub_abs_le_abs_sub x y]
      _ = 3 * |x - y| := by ring
  have hnot_diff : ¬ DifferentiableAt ℝ nonsmoothPiecewiseLinearContraction 0 := by
    intro hd
    have habs : DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 :=
      (hd.add ((differentiableAt_id (x := (0 : ℝ))).const_mul 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp [nonsmoothPiecewiseLinearContraction]; ring)
    have h1 : deriv (fun x : ℝ ↦ |x|) 0 = 1 :=
      (uniqueDiffOn_Ici _ _ self_mem_Ici).eq_deriv _ habs.hasDerivAt.hasDerivWithinAt <|
        (hasDerivWithinAt_id _ _).congr_of_mem (fun _ hx ↦ abs_of_nonneg hx) self_mem_Ici
    have h2 : deriv (fun x : ℝ ↦ |x|) 0 = -1 :=
      (uniqueDiffOn_Iic _ _ self_mem_Iic).eq_deriv _ habs.hasDerivAt.hasDerivWithinAt <|
        (hasDerivWithinAt_neg _ _).congr_of_mem (fun _ hx ↦ abs_of_nonpos hx) self_mem_Iic
    linarith
  have hlog : ∀ z : ℝ, DifferentiableAt ℝ nonsmoothPiecewiseLinearContraction z →
      (fderiv ℝ nonsmoothPiecewiseLinearContraction z).logNorm ≤ -1 := by
    intro z hz
    rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
    · have hev : nonsmoothPiecewiseLinearContraction =ᶠ[𝓝 z] fun x : ℝ ↦ (-3 : ℝ) • x := by
        filter_upwards [Iio_mem_nhds hz_neg] with x (hx : x < 0)
        simp [nonsmoothPiecewiseLinearContraction, abs_of_neg hx, smul_eq_mul]; ring
      have hfd := ((-3 : ℝ) • (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.congr_of_eventuallyEq hev
      rw [hfd.fderiv, ContinuousLinearMap.logNorm_smul_one]; norm_num
    · exact (hnot_diff hz).elim
    · have hev : nonsmoothPiecewiseLinearContraction =ᶠ[𝓝 z] fun x : ℝ ↦ (-1 : ℝ) • x := by
        filter_upwards [Ioi_mem_nhds hz_pos] with x (hx : 0 < x)
        simp [nonsmoothPiecewiseLinearContraction, abs_of_pos hx, smul_eq_mul]; ring
      have hfd := ((-1 : ℝ) • (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.congr_of_eventuallyEq hev
      rw [hfd.fderiv, ContinuousLinearMap.logNorm_smul_one]
  exact ⟨hlip, hnot_diff, hlog, existsUnique_equilibrium_of_normTangentPos_le hlip zero_lt_one
    (normTangentPos_sub_le_of_lipschitzWith_fderiv_logNorm_le hlip hlog)⟩

/-- Sharpness of `0 < c`: at `c = 0`, (1) the zero vector field on any nontrivial normed space
satisfies the `c = 0` tangent bound yet fails equilibrium uniqueness, and (2) the skew-symmetric
generator `Matrix.planarSkewMatrix` on `EuclideanSpace ℝ (Fin 2)` has `lpLogNorm 2 = 0` and unique
equilibrium `0`, yet admits a unit-circle global solution whose norm stays identically `1`. -/
theorem contraction_rate_pos_sharp_zero_and_skew
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ((∀ x y : E, NormedSpace.normTangentPos (x - y) ((0 : E → E) x - (0 : E → E) y) ≤
        -(0 : ℝ) * ‖x - y‖) ∧ ¬ ∃! z : E, (0 : E → E) z = 0) ∧
    (Matrix.lpLogNorm 2 Matrix.planarSkewMatrix = 0 ∧
      (∃! z : EuclideanSpace ℝ (Fin 2), Matrix.toLpCLM 2 Matrix.planarSkewMatrix z = 0) ∧
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ t : ℝ, HasDerivAt γ (Matrix.toLpCLM 2 Matrix.planarSkewMatrix (γ t)) t) ∧
        (∀ t : ℝ, ‖γ t‖ = 1) ∧ ¬ Tendsto (fun t ↦ ‖γ t‖) atTop (𝓝 0)) := by
  refine ⟨⟨fun x y ↦ by simp, ?_⟩, ?_⟩
  · rintro ⟨z, -, hz_uniq⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv ((hz_uniq v rfl).trans (hz_uniq 0 rfl).symm)
  · have huniq : ∃! z : EuclideanSpace ℝ (Fin 2),
        Matrix.toLpCLM 2 Matrix.planarSkewMatrix z = 0 := by
      refine ⟨0, map_zero _, fun z hz ↦ ?_⟩
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hz
      have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hz
      simp [Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct] at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]
    let e₀ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 1 1
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.cos t • e₀ + Real.sin t • e₁
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (Matrix.toLpCLM 2 Matrix.planarSkewMatrix (γ t)) t := by
      intro t
      refine (((Real.hasDerivAt_cos t).smul_const e₀).add
        ((Real.hasDerivAt_sin t).smul_const e₁)).congr_deriv ?_
      ext i; fin_cases i <;> simp [e₀, e₁, γ, Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct]
    have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 1 := fun t ↦ by
      rw [EuclideanSpace.norm_eq]
      simp [e₀, e₁, γ, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    have hnot_tendsto : ¬ Tendsto (fun t ↦ ‖γ t‖) atTop (𝓝 0) := by
      simp only [hγ_norm]
      exact fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
    exact ⟨Matrix.lpLogNorm_two_planarSkewMatrix, huniq, γ, hγ_deriv, hγ_norm, hnot_tendsto⟩

end ODE
