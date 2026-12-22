module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Probability.Distributions.PhaseType.Absorption
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Probability.Distributions.Exponential

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Matrix-Exponential and Phase-Type Distributions

A continuous probability distribution on `(0, ∞)` is **matrix-exponential** if its Lebesgue density
takes the bilinear matrix-exponential form `f(x) = α ⬝ᵥ (exp (x • T) *ᵥ t)` for `x > 0`, where `α`
is an initial row vector, `T` is a Hurwitz-stable real matrix on a finite state type `ι`, and `t` is
a column exit vector. When `t = -T *ᵥ 1` and `α ⬝ᵥ 1 = 1`, the representation `(α, T)` is
**standardized** and its survival function is `S(x) = α ⬝ᵥ (exp (x • T) *ᵥ 1)` for `x ≥ 0`. When in
addition `α ≥ 0` entrywise and `T` is a Markov subgenerator (`T i j ≥ 0` for `i ≠ j` and
`-(T *ᵥ 1) ≥ 0`), `(α, T)` defines a continuous **phase-type** distribution modeling absorption
times of finite-state continuous-time Markov chains (Cox 1955; Neuts 1981; Asmussen and Bladt 1996;
Bladt and Nielsen 2017).

This module develops the general, standardized, and phase-type representation hierarchy on arbitrary
finite index types layered over the canonical phase-type absorption carriers in
`PaperLib.Probability.Distributions.PhaseType.Absorption`: it establishes Hurwitz resolvent
stability and exact matrix-resolvent Laplace transforms `(θ • 1 - T)⁻¹`, proves Cramer–adjugate
rationality of the Laplace–Stieltjes transform, establishes similarity and reindexing invariance
together with similarity standardization, proves strict positivity of every phase-type density on
`(0, ∞)`, and constructs an explicit standardized order-3 oscillatory matrix-exponential law whose
density `(5 / 3) * e ^ (-x) * cos² x` vanishes at `x = π / 2`, certifying strict inclusion of the
phase-type class inside the matrix-exponential class across all finite state spaces.

## Main declarations

* `ProbabilityTheory.matrixExpDensity`, `ProbabilityTheory.matrixExpSurvival`,
  `ProbabilityTheory.matrixExpMeasure`, `ProbabilityTheory.matrixExpLST`: Lebesgue density,
  survival function, Borel measure on `ℝ`, and matrix-resolvent Laplace–Stieltjes transform.
* `Matrix.IsHurwitzStable.isHurwitzStable_sub_smul_one`,
  `Matrix.IsHurwitzStable.isUnit_smul_one_sub`, `Matrix.IsHurwitzStable.det_smul_one_sub_ne_zero`,
  `Matrix.isHurwitzStable_conj_inv_iff`: Hurwitz stability of shifted matrices `T - θ • 1` for
  `θ ≥ 0`, invertibility of `θ • 1 - T`, and similarity invariance of Hurwitz stability.
* `ProbabilityTheory.IsMatrixExponentialRep`,
  `ProbabilityTheory.IsStandardizedMatrixExponentialRep`,
  `ProbabilityTheory.IsSubgenerator`, `ProbabilityTheory.IsPhaseTypeRep`: representation predicates
  and inclusion theorems `IsPhaseTypeRep.isStandardizedMatrixExponentialRep`,
  `IsStandardizedMatrixExponentialRep.isMatrixExponentialRep`, and
  `IsMatrixExponentialRep.isProbabilityMeasure`, together with strict positivity
  `IsPhaseTypeRep.density_pos_of_pos`.
* `ProbabilityTheory.integral_Ioi_exp_neg_mul_matrixExp`,
  `ProbabilityTheory.IsMatrixExponentialRep.integral_exp_neg_mul_matrixExpMeasure`,
  `ProbabilityTheory.matrixExpLSTNumer`, `ProbabilityTheory.exists_polynomial_matrixExpLST`:
  improper matrix-exponential Laplace transform identity and Cramer–adjugate rational
  characterization `P(θ) / Q(θ)` with `Q = T.charpoly`.
* `ProbabilityTheory.matrixExpDensity_conj_inv`, `ProbabilityTheory.matrixExpLST_conj_inv`,
  `ProbabilityTheory.isMatrixExponentialRep_conj_inv_iff`,
  `ProbabilityTheory.IsMatrixExponentialRep.isStandardizedMatrixExponentialRep_conj_inv`:
  similarity invariance and similarity reduction to standardized form.
* `ProbabilityTheory.expRepAlpha`, `ProbabilityTheory.expRepMatrix`,
  `ProbabilityTheory.cosineSqAlpha`, `ProbabilityTheory.cosineSqMatrix`,
  `ProbabilityTheory.not_exists_isPhaseTypeRep_eq_density_cosineSq`,
  `ProbabilityTheory.not_exists_isPhaseTypeRep_eq_measure_cosineSq`,
  `ProbabilityTheory.not_isMatrixExponentialRep_of_not_hurwitz`: order-1 exponential phase-type
  witness, order-3 non-phase-type standardized matrix-exponential witness, and Hurwitz sharpness.

## References

Following M. Bladt and B. F. Nielsen, *Matrix-Exponential Distributions in Applied Probability*,
Springer, 2017; D. R. Cox, 1955; M. F. Neuts, *Matrix-Geometric Solutions in Stochastic Models*,
1981; S. Asmussen and M. Bladt, 1996.
* module overview.
* `matrixExpDensity`, `matrixExpSurvival`, `matrixExpMeasure`,
  `matrixExpLST`, `continuousOn_matrixExpDensity_Ioi`, `ae_pos_matrixExpMeasure`,
  `instNullSingletonClassMatrixExpMeasure`, `matrixExpMeasure_singleton`.
* `IsMatrixExponentialRep`,
  `IsStandardizedMatrixExponentialRep`, `IsSubgenerator`, `IsPhaseTypeRep`.
* `integral_Ioi_matrixExpDensity_standardized`,
  `IsStandardizedMatrixExponentialRep.isMatrixExponentialRep`,
  `IsMatrixExponentialRep.isProbabilityMeasure`,
  `IsStandardizedMatrixExponentialRep.measureReal_Ioi_matrixExpMeasure`,
  `IsSubgenerator.exp_smul_apply_nonneg`,
  `IsPhaseTypeRep.isStandardizedMatrixExponentialRep`, `IsPhaseTypeRep.density_pos_of_pos`.
* `Matrix.IsHurwitzStable.isHurwitzStable_sub_smul_one`,
  `Matrix.IsHurwitzStable.isUnit_smul_one_sub`, `Matrix.IsHurwitzStable.det_smul_one_sub_ne_zero`,
  `integrableOn_exp_neg_mul_matrixExp_Ioi`, `integral_Ioi_exp_neg_mul_matrixExp`,
  `IsMatrixExponentialRep.integral_exp_neg_mul_matrixExpMeasure`,
  `IsMatrixExponentialRep.matrixExpLST_zero`, `matrixExpLSTNumer`,
  `degree_matrixExpLSTNumer_lt_charpoly`, `eq_zero_or_natDegree_matrixExpLSTNumer_lt`,
  `matrixExpLST_eq_eval_div_charpoly`, `exists_polynomial_matrixExpLST`.
* `Matrix.isHurwitzStable_conj_inv_iff`,
  `matrixExpDensity_conj_inv`, `matrixExpMeasure_conj_inv`, `matrixExpLST_conj_inv`,
  `isMatrixExponentialRep_conj_inv_iff`,
  `IsMatrixExponentialRep.isStandardizedMatrixExponentialRep_conj_inv`,
  `matrixExpDensity_reindex`, `matrixExpLST_reindex`, `isMatrixExponentialRep_reindex_iff`,
  `isPhaseTypeRep_reindex_iff`.
* `expRepAlpha`, `expRepMatrix`, `isPhaseTypeRep_expRep`,
  `matrixExpMeasure_expRep`, `matrixExpLST_expRep`, `cosineSqAlpha`, `cosineSqMatrix`,
  `isHurwitzStable_cosineSqMatrix`, `matrixExpDensity_cosineSq_of_pos`,
  `matrixExpDensity_cosineSq_pi_div_two`, `isStandardizedMatrixExponentialRep_cosineSq`,
  `not_exists_isPhaseTypeRep_eq_density_cosineSq`, `not_exists_isPhaseTypeRep_eq_measure_cosineSq`,
  `not_isMatrixExponentialRep_of_not_hurwitz`, `not_isMatrixExponentialRep_one_fin_one`.
* Osvaldo Angtuncio Hernández, Oscar Peralta, *Matrix Representations for Scale Functions of
  Spectrally Negative Lévy Processes with Rational Jumps*, arXiv:2604.08889 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

/-! ### 1. Hurwitz Resolvent Stability and Similarity Invariance -/

namespace Matrix

section HurwitzResolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Shifting a Hurwitz-stable real matrix `T` by `-θ • 1` with `θ ≥ 0` preserves Hurwitz
stability. -/
theorem IsHurwitzStable.isHurwitzStable_sub_smul_one {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable)
    {θ : ℝ} (hθ : 0 ≤ θ) : (T - θ • (1 : Matrix ι ι ℝ)).IsHurwitzStable := by
  rw [isHurwitzStable_iff_forall_eigenvector] at hT ⊢; intro z v hv hmv
  have hmap : (T - θ • (1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) =
      T.map (algebraMap ℝ ℂ) - (θ : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add,
    ← add_smul] at hmv
  have hre : (z + (θ : ℂ)).re < 0 := hT (z + (θ : ℂ)) v hv hmv
  simp only [Complex.add_re, Complex.ofReal_re] at hre; linarith

/-- For any Hurwitz-stable matrix `T` and `θ ≥ 0`, `θ • 1 - T` is a unit in `Matrix ι ι ℝ`. -/
theorem IsHurwitzStable.isUnit_smul_one_sub {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable)
    {θ : ℝ} (hθ : 0 ≤ θ) : IsUnit (θ • (1 : Matrix ι ι ℝ) - T) := by
  have hsub : θ • (1 : Matrix ι ι ℝ) - T = -(T - θ • (1 : Matrix ι ι ℝ)) := by abel
  exact hsub ▸ (hT.isHurwitzStable_sub_smul_one hθ).isUnit.neg

/-- For any Hurwitz-stable matrix `T` and `θ ≥ 0`, `det (θ • 1 - T) ≠ 0`. -/
theorem IsHurwitzStable.det_smul_one_sub_ne_zero {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable)
    {θ : ℝ} (hθ : 0 ≤ θ) : (θ • (1 : Matrix ι ι ℝ) - T).det ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det _).mp (hT.isUnit_smul_one_sub hθ) |>.ne_zero

/-- Conjugating a real square matrix by an invertible matrix preserves Hurwitz stability. -/
theorem isHurwitzStable_conj_inv_iff {M T : Matrix ι ι ℝ} (hM : IsUnit M) :
    (M⁻¹ * T * M).IsHurwitzStable ↔ T.IsHurwitzStable := by
  obtain ⟨u, rfl⟩ := hM
  have hchar : ((u : Matrix ι ι ℝ)⁻¹ * T * (u : Matrix ι ι ℝ)).charpoly = T.charpoly := by
    rw [← Matrix.coe_units_inv]; simp
  simp only [isHurwitzStable_iff, hchar]

end HurwitzResolvent

end Matrix

/-! ### 2. Matrix-Exponential Density, Survival Function, Measure, and Resolvent Transform -/

namespace ProbabilityTheory

section Carriers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real Lebesgue density `f(x) = α ⬝ᵥ (exp (x • T) *ᵥ t)` for `x > 0` (and `0` for `x ≤ 0`)
associated with parameters `(α, T, t)` on a finite index type `ι`. -/
noncomputable def matrixExpDensity (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t) else 0
theorem matrixExpDensity_def (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpDensity α T t =
      fun x ↦ if 0 < x then α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t) else 0 := by rfl
@[simp, grind =]
theorem matrixExpDensity_apply (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) (x : ℝ) :
    matrixExpDensity α T t x =
      if 0 < x then α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t) else 0 := by rfl
/-- On `(0, ∞)`, `matrixExpDensity α T t x` equals `α ⬝ᵥ (exp (x • T) *ᵥ t)`. -/
theorem matrixExpDensity_of_pos (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) {x : ℝ}
    (hx : 0 < x) :
    matrixExpDensity α T t x = α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t) := by
  rw [matrixExpDensity_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
/-- On `(-∞, 0]`, `matrixExpDensity α T t x` vanishes. -/
theorem matrixExpDensity_of_nonpos (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) {x : ℝ}
    (hx : x ≤ 0) :
    matrixExpDensity α T t x = 0 := by
  rw [matrixExpDensity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]
private lemma continuous_dotProduct_exp_smul_mulVec (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    Continuous fun x : ℝ ↦ α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t) := by
  let instNormedAlg : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  have hexp : Continuous fun x : ℝ ↦ NormedSpace.exp (x • T) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact continuous_const.dotProduct (hexp.matrix_mulVec continuous_const)
/-- The matrix-exponential density `matrixExpDensity α T t` is continuous on `(0, ∞)`. -/
theorem continuousOn_matrixExpDensity_Ioi (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    ContinuousOn (matrixExpDensity α T t) (Ioi 0) :=
  (continuous_dotProduct_exp_smul_mulVec α T t).continuousOn.congr fun _ hx ↦
    matrixExpDensity_of_pos α T t hx
/-- The matrix-exponential density `matrixExpDensity α T t` is Borel measurable on `ℝ`. -/
theorem measurable_matrixExpDensity (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    Measurable (matrixExpDensity α T t) := by
  rw [matrixExpDensity_def]
  exact Measurable.ite measurableSet_Ioi
    (continuous_dotProduct_exp_smul_mulVec α T t).measurable measurable_const

/-- Matrix-exponential survival function `S(x) = α ⬝ᵥ (exp (x • T) *ᵥ 1)` for `x ≥ 0` (and `1`
for `x < 0`). -/
noncomputable def matrixExpSurvival (α : ι → ℝ) (T : Matrix ι ι ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ (fun _ ↦ 1)) else 1
theorem matrixExpSurvival_def (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    matrixExpSurvival α T =
      fun x ↦ if 0 ≤ x then α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ (fun _ ↦ 1)) else 1 := by rfl
@[simp, grind =]
theorem matrixExpSurvival_apply (α : ι → ℝ) (T : Matrix ι ι ℝ) (x : ℝ) :
    matrixExpSurvival α T x =
      if 0 ≤ x then α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ (fun _ ↦ 1)) else 1 := by rfl
/-- On `[0, ∞)`, `matrixExpSurvival α T x` equals `α ⬝ᵥ (exp (x • T) *ᵥ 1)`. -/
theorem matrixExpSurvival_of_nonneg (α : ι → ℝ) (T : Matrix ι ι ℝ) {x : ℝ} (hx : 0 ≤ x) :
    matrixExpSurvival α T x = α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ (fun _ ↦ 1)) := by
  rw [matrixExpSurvival_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
/-- On `(-∞, 0)`, `matrixExpSurvival α T x` equals `1`. -/
theorem matrixExpSurvival_of_neg (α : ι → ℝ) (T : Matrix ι ι ℝ) {x : ℝ} (hx : x < 0) :
    matrixExpSurvival α T x = 1 := by
  rw [matrixExpSurvival_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]
/-- At `x = 0`, `matrixExpSurvival α T 0 = α ⬝ᵥ 1`. -/
theorem matrixExpSurvival_zero (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    matrixExpSurvival α T 0 = α ⬝ᵥ (fun _ ↦ 1) := by simp [matrixExpSurvival_apply]

/-- Borel measure on `ℝ` concentrated on `(0, ∞)` with Lebesgue density `matrixExpDensity α T t`. -/
noncomputable def matrixExpMeasure (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun x ↦ ENNReal.ofReal (matrixExpDensity α T t x))
theorem matrixExpMeasure_def (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpMeasure α T t =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (matrixExpDensity α T t x)) := by rfl
/-- `matrixExpMeasure α T t` assigns zero mass to `(-∞, 0]`. -/
theorem matrixExpMeasure_Iic_zero (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpMeasure α T t (Iic 0) = 0 := by
  rw [matrixExpMeasure_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hdisj : Iic (0 : ℝ) ∩ Ioi 0 = ∅ := by ext x; simp
  simp [hdisj]
/-- Almost every point under `matrixExpMeasure α T t` is strictly positive. -/
theorem ae_pos_matrixExpMeasure (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    ∀ᵐ x ∂matrixExpMeasure α T t, 0 < x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
  exact hset ▸ matrixExpMeasure_Iic_zero α T t
/-- Every singleton has measure zero under `matrixExpMeasure α T t`. -/
theorem matrixExpMeasure_singleton (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) (y : ℝ) :
    matrixExpMeasure α T t {y} = 0 := by
  rw [matrixExpMeasure_def, withDensity_apply _ (measurableSet_singleton y)]
  have hzero : (volume.restrict (Ioi (0 : ℝ))).restrict {y} = 0 := by
    rw [Measure.restrict_eq_zero, Measure.restrict_apply (measurableSet_singleton y)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  simp [hzero]
/-- `matrixExpMeasure α T t` assigns zero mass to every singleton. -/
instance instNullSingletonClassMatrixExpMeasure (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    NullSingletonClass (matrixExpMeasure α T t) :=
  ⟨matrixExpMeasure_singleton α T t⟩

private lemma matrix_neg_inv (A : Matrix ι ι ℝ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv A hA]
  · have hA0 : A.det = 0 := not_not.mp (isUnit_iff_ne_zero.not.mp hA)
    have hneg : ¬ IsUnit (-A).det := by simp [Matrix.det_neg, hA0]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hneg, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      neg_zero]

/-- Matrix-resolvent Laplace–Stieltjes transform `L(θ) = α ⬝ᵥ ((θ • 1 - T)⁻¹ *ᵥ t)`. -/
noncomputable def matrixExpLST (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) (θ : ℝ) : ℝ :=
  α ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ t)
theorem matrixExpLST_def (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpLST α T t = fun θ ↦ α ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ t) := by rfl
@[simp, grind =]
theorem matrixExpLST_apply (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) (θ : ℝ) :
    matrixExpLST α T t θ = α ⬝ᵥ ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ t) := by rfl
/-- At `θ = 0`, `matrixExpLST α T t 0 = -(α ⬝ᵥ (T⁻¹ *ᵥ t))`. -/
theorem matrixExpLST_zero (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpLST α T t 0 = -(α ⬝ᵥ (T⁻¹ *ᵥ t)) := by
  rw [matrixExpLST_apply, zero_smul, zero_sub, matrix_neg_inv, Matrix.neg_mulVec, dotProduct_neg]

/-- On `(0, ∞)`, `matrixExpDensity α T (-T *ᵥ 1)` agrees with `phaseTypePDF α T`. -/
theorem matrixExpDensity_eq_phaseTypePDF_of_pos (α : ι → ℝ) (T : Matrix ι ι ℝ) {x : ℝ}
    (hx : 0 < x) :
    matrixExpDensity α T (-T *ᵥ (fun _ ↦ 1)) x =
      PaperLib.ProbabilityTheory.phaseTypePDF α T x := by
  rw [matrixExpDensity_of_pos _ _ _ hx, PaperLib.ProbabilityTheory.phaseTypePDF_eq_dotProduct,
    PaperLib.ProbabilityTheory.phaseTypeExitRate_eq_neg_mulVec_one]

/-- On `[0, ∞)`, `matrixExpSurvival α T` agrees with `phaseTypeSurvival α T`. -/
theorem matrixExpSurvival_eq_phaseTypeSurvival_of_nonneg (α : ι → ℝ) (T : Matrix ι ι ℝ) {x : ℝ}
    (hx : 0 ≤ x) :
    matrixExpSurvival α T x = PaperLib.ProbabilityTheory.phaseTypeSurvival α T x := by
  rw [matrixExpSurvival_of_nonneg _ _ hx,
    PaperLib.ProbabilityTheory.phaseTypeSurvival_eq_dotProduct]

/-- The matrix-exponential measure with exit vector `-T *ᵥ 1` equals `phaseTypeMeasure α T`. -/
theorem matrixExpMeasure_eq_phaseTypeMeasure (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    matrixExpMeasure α T (-T *ᵥ (fun _ ↦ 1)) =
      PaperLib.ProbabilityTheory.phaseTypeMeasure α T := by
  rw [matrixExpMeasure_def, PaperLib.ProbabilityTheory.phaseTypeMeasure_def]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    ← lintegral_indicator (hs.inter measurableSet_Ioi), ← lintegral_indicator hs]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with x (hx : x ≠ 0)
  by_cases hxs : x ∈ s <;> by_cases hx0 : 0 < x
  · rw [Set.indicator_of_mem (Set.mem_inter hxs hx0), Set.indicator_of_mem hxs,
      Set.indicator_of_mem hx0.le, matrixExpDensity_eq_phaseTypePDF_of_pos α T hx0]
  · have hnot : ¬ (0 ≤ x) := fun h ↦ hx0 (lt_of_le_of_ne h hx.symm)
    simp [hxs, hx0, hnot]
  · simp [hxs]
  · simp [hxs]

/-- With exit vector `-T *ᵥ 1`, `matrixExpLST` pairs `α` with `phaseTypeResolvent T θ *ᵥ t₀`. -/
theorem matrixExpLST_eq_phaseTypeResolvent (α : ι → ℝ) (T : Matrix ι ι ℝ) (θ : ℝ) :
    matrixExpLST α T (-T *ᵥ (fun _ ↦ 1)) θ =
      α ⬝ᵥ (PaperLib.ProbabilityTheory.phaseTypeResolvent T θ *ᵥ
        PaperLib.ProbabilityTheory.phaseTypeExitRate T) := by
  rw [matrixExpLST_apply, PaperLib.ProbabilityTheory.phaseTypeResolvent_def,
    PaperLib.ProbabilityTheory.phaseTypeExitRate_eq_neg_mulVec_one]

end Carriers

/-! ### 3. Internal Matrix-Exponential Calculus & Power-Series Helpers -/

section MatrixExpHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasSum_dotProduct_exp_smul (α : ι → ℝ) (A : Matrix ι ι ℝ) (t : ι → ℝ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * x ^ k * (α ⬝ᵥ (A ^ k *ᵥ t)))
      (α ⬝ᵥ (NormedSpace.exp (x • A) *ᵥ t)) := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ α ⬝ᵥ (M *ᵥ t)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hcont : Continuous L :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (x • A)).map L hcont).congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, L, LinearMap.coe_mk, AddHom.coe_mk, smul_pow,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private lemma hasSum_exp_entry (A : Matrix ι ι ℝ) (i j : ι) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (A ^ k) i j) (NormedSpace.exp A i j) := by
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ i j
  simpa [Function.comp_def, L] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map L (continuous_apply_apply i j)

private lemma exp_smul_one_real (r : ℝ) :
    NormedSpace.exp (r • (1 : Matrix ι ι ℝ)) = Real.exp r • (1 : Matrix ι ι ℝ) := by
  ext i j
  have h1 := hasSum_exp_entry (r • (1 : Matrix ι ι ℝ)) i j
  have hreal : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * r ^ k) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [mul_comm, smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) r
  by_cases hij : i = j
  · subst hij
    have hpow : ∀ k : ℕ, ((r • (1 : Matrix ι ι ℝ)) ^ k) i i = r ^ k := fun k ↦ by
      rw [smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    simp only [hpow] at h1; simpa [Matrix.smul_apply] using h1.unique hreal
  · have hpow : ∀ k : ℕ, ((r • (1 : Matrix ι ι ℝ)) ^ k) i j = 0 := fun k ↦ by
      rw [smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
    simp only [hpow, mul_zero] at h1
    simpa [Matrix.smul_apply, Matrix.one_apply_ne hij] using h1.unique hasSum_zero

private lemma exp_smul_sub_smul_one (T : Matrix ι ι ℝ) (θ x : ℝ) :
    NormedSpace.exp (x • (T - θ • (1 : Matrix ι ι ℝ))) =
      Real.exp (-θ * x) • NormedSpace.exp (x • T) := by
  let instNormedAlg : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  have hsplit : x • (T - θ • (1 : Matrix ι ι ℝ)) = (-θ * x) • (1 : Matrix ι ι ℝ) + x • T := by
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hcomm : Commute ((-θ * x) • (1 : Matrix ι ι ℝ)) (x • T) :=
    (Commute.one_left (x • T)).smul_left (-θ * x)
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, exp_smul_one_real, Matrix.smul_mul,
    Matrix.one_mul]

private lemma hasDerivAt_dotProduct_exp_smul_mulVec (α : ι → ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ)
    (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ α ⬝ᵥ (NormedSpace.exp (s • A) *ᵥ v))
      (α ⬝ᵥ ((NormedSpace.exp (x • A) * A) *ᵥ v)) x := by
  let instNormedAlg : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let L : Matrix ι ι ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ α ⬝ᵥ (M *ᵥ v)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
      cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }
  exact HasFDerivAt.comp_hasDerivAt x L.hasFDerivAt (hasDerivAt_exp_smul_const A x)

private lemma integrableOn_dotProduct_exp_smul_Ioi {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    (α t : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ ↦ α ⬝ᵥ (NormedSpace.exp (x • A) *ᵥ t)) (Ioi a) := by
  obtain ⟨K, γ, _, hγ, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
  let C : ℝ := (∑ i : ι, ∑ j : ι, |α i| * |t j|) * K
  have hdom : IntegrableOn (fun x : ℝ ↦ C * Real.exp (-γ * x)) (Ioi a) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) a).const_mul C
  refine hdom.mono' (continuous_dotProduct_exp_smul_mulVec α A t).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hexp : ∀ i j : ι, |NormedSpace.exp (x • A) i j| ≤ K * Real.exp (-γ * x) := fun i j ↦
    (Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (x • A)) i j).trans
      (hdecay x (ha.trans hx.le))
  have hval : α ⬝ᵥ (NormedSpace.exp (x • A) *ᵥ t) =
      ∑ i : ι, ∑ j : ι, α i * NormedSpace.exp (x • A) i j * t j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [Real.norm_eq_abs, hval]
  calc |∑ i : ι, ∑ j : ι, α i * NormedSpace.exp (x • A) i j * t j|
      ≤ ∑ i : ι, |∑ j : ι, α i * NormedSpace.exp (x • A) i j * t j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, |α i * NormedSpace.exp (x • A) i j * t j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, (|α i| * |t j|) * (K * Real.exp (-γ * x)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hmul : |α i * NormedSpace.exp (x • A) i j * t j| =
            (|α i| * |t j|) * |NormedSpace.exp (x • A) i j| := by rw [abs_mul, abs_mul]; ring
        rw [hmul]; exact mul_le_mul_of_nonneg_left (hexp i j) (by positivity)
    _ = C * Real.exp (-γ * x) := by simp only [C, Finset.sum_mul, mul_assoc]

private lemma integral_Ioi_dotProduct_exp_smul {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    (α t : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi a, α ⬝ᵥ (NormedSpace.exp (x • A) *ᵥ t) =
      -(α ⬝ᵥ (NormedSpace.exp (a • A) *ᵥ (A⁻¹ *ᵥ t))) := by
  let g : ℝ → ℝ := fun x ↦ α ⬝ᵥ (NormedSpace.exp (x • A) *ᵥ (A⁻¹ *ᵥ t))
  have hderiv : ∀ x ∈ Ici a, HasDerivAt g (α ⬝ᵥ (NormedSpace.exp (x • A) *ᵥ t)) x := fun x _ ↦ by
    refine (hasDerivAt_dotProduct_exp_smul_mulVec α A (A⁻¹ *ᵥ t) x).congr_deriv ?_
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA.isUnit_det,
      Matrix.mul_one]
  have hlim : Tendsto g atTop (𝓝 0) := by
    let L : Matrix ι ι ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ α ⬝ᵥ (M *ᵥ (A⁻¹ *ᵥ t))
        map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
        cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }
    have hcomp := (L.continuous.tendsto 0).comp hA.tendsto_exp_smul_atTop_zero
    simpa [Function.comp_def, g, L] using hcomp
  simpa [g] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_dotProduct_exp_smul_Ioi hA α t ha) hlim

end MatrixExpHelpers

/-! ### 4. General ME, Standardized ME, and Phase-Type Representations -/

section Representations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(α, T, t)` is a **matrix-exponential representation** if `T` is Hurwitz stable, the density
`α ⬝ᵥ (exp (x • T) *ᵥ t)` is nonnegative on `(0, ∞)`, and its improper integral over `(0, ∞)`
equals `1`. -/
def IsMatrixExponentialRep (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) : Prop :=
  T.IsHurwitzStable ∧
    (∀ x > (0 : ℝ), 0 ≤ α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)) ∧
    ∫ x in Ioi (0 : ℝ), α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t) = 1

theorem isMatrixExponentialRep_def (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    IsMatrixExponentialRep α T t =
      (T.IsHurwitzStable ∧
        (∀ x > (0 : ℝ), 0 ≤ α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)) ∧
        ∫ x in Ioi (0 : ℝ), α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t) = 1) := by rfl

theorem isMatrixExponentialRep_iff {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ} :
    IsMatrixExponentialRep α T t ↔
      T.IsHurwitzStable ∧
        (∀ x > (0 : ℝ), 0 ≤ α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)) ∧
        ∫ x in Ioi (0 : ℝ), α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t) = 1 := by rfl

/-- Hurwitz stability projection from `IsMatrixExponentialRep`. -/
theorem IsMatrixExponentialRep.isHurwitzStable {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (h : IsMatrixExponentialRep α T t) : T.IsHurwitzStable := h.1

/-- Global nonnegativity of `matrixExpDensity α T t` on `ℝ` for a matrix-exponential
representation. -/
theorem IsMatrixExponentialRep.density_nonneg {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (h : IsMatrixExponentialRep α T t) (x : ℝ) : 0 ≤ matrixExpDensity α T t x := by
  rw [matrixExpDensity_apply]
  split_ifs with hx
  · exact h.2.1 x hx
  · exact le_rfl

/-- `matrixExpDensity α T t` is Lebesgue integrable on `(0, ∞)` when `IsMatrixExponentialRep α T t`
holds. -/
theorem IsMatrixExponentialRep.integrableOn_density_Ioi {α : ι → ℝ} {T : Matrix ι ι ℝ}
    {t : ι → ℝ} (h : IsMatrixExponentialRep α T t) :
    IntegrableOn (matrixExpDensity α T t) (Ioi 0) :=
  (integrableOn_dotProduct_exp_smul_Ioi h.1 α t le_rfl).congr_fun
    (fun _ hx ↦ (matrixExpDensity_of_pos α T t hx).symm) measurableSet_Ioi

/-- The integral of `matrixExpDensity α T t` on `(0, ∞)` equals `1`. -/
theorem IsMatrixExponentialRep.integral_density_Ioi {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (h : IsMatrixExponentialRep α T t) :
    ∫ x in Ioi (0 : ℝ), matrixExpDensity α T t x = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ matrixExpDensity_of_pos α T t hx]
  exact h.2.2

/-- Every matrix-exponential representation induces a Borel probability measure on `ℝ`. -/
theorem IsMatrixExponentialRep.isProbabilityMeasure {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (h : IsMatrixExponentialRep α T t) :
    IsProbabilityMeasure (matrixExpMeasure α T t) := by
  refine ⟨?_⟩
  rw [matrixExpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] matrixExpDensity α T t :=
    Filter.Eventually.of_forall h.density_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal h.integrableOn_density_Ioi hnn, h.integral_density_Ioi,
    ENNReal.ofReal_one]

/-- `(α, T)` is a **standardized matrix-exponential representation** (with exit vector
`t = -T *ᵥ 1`) if `T` is Hurwitz stable, `α ⬝ᵥ 1 = 1`, and `α ⬝ᵥ (exp (x • T) *ᵥ (-T *ᵥ 1)) ≥ 0`
for all `x > 0` (meaning no atom at `0`). -/
def IsStandardizedMatrixExponentialRep (α : ι → ℝ) (T : Matrix ι ι ℝ) : Prop :=
  T.IsHurwitzStable ∧
    α ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 ∧
    ∀ x > (0 : ℝ), 0 ≤ α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ (-T *ᵥ (fun _ ↦ 1)))

theorem isStandardizedMatrixExponentialRep_def (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    IsStandardizedMatrixExponentialRep α T =
      (T.IsHurwitzStable ∧
        α ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 ∧
        ∀ x > (0 : ℝ), 0 ≤ α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ (-T *ᵥ (fun _ ↦ 1)))) := by rfl

theorem isStandardizedMatrixExponentialRep_iff {α : ι → ℝ} {T : Matrix ι ι ℝ} :
    IsStandardizedMatrixExponentialRep α T ↔
      T.IsHurwitzStable ∧
        α ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 ∧
        ∀ x > (0 : ℝ), 0 ≤ α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ (-T *ᵥ (fun _ ↦ 1))) := by rfl

/-- For any Hurwitz-stable matrix `T` and `x ≥ 0`, integrating the standardized density
`matrixExpDensity α T (-T *ᵥ 1)` over `(x, ∞)` recovers `matrixExpSurvival α T x`. -/
theorem integral_Ioi_matrixExpDensity_standardized {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable)
    (α : ι → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ y in Ioi x, matrixExpDensity α T (-T *ᵥ (fun _ ↦ 1)) y = matrixExpSurvival α T x := by
  have hcongr : ∀ y ∈ Ioi x,
      matrixExpDensity α T (-T *ᵥ (fun _ ↦ 1)) y =
        α ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ (-T *ᵥ (fun _ ↦ 1))) :=
    fun y hy ↦ matrixExpDensity_of_pos α T _ (hx.trans_lt hy)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_dotProduct_exp_smul hT α (-T *ᵥ (fun _ ↦ 1)) hx,
    matrixExpSurvival_of_nonneg α T hx]
  have hinv : T⁻¹ *ᵥ (-T *ᵥ (fun _ : ι ↦ (1 : ℝ))) = -(fun _ : ι ↦ (1 : ℝ)) := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul T hT.isUnit_det, Matrix.one_mulVec]
  rw [hinv, Matrix.mulVec_neg, dotProduct_neg, neg_neg]

/-- Every standardized matrix-exponential representation `(α, T)` is a matrix-exponential
representation with exit vector `-T *ᵥ 1`. -/
theorem IsStandardizedMatrixExponentialRep.isMatrixExponentialRep {α : ι → ℝ}
    {T : Matrix ι ι ℝ} (h : IsStandardizedMatrixExponentialRep α T) :
    IsMatrixExponentialRep α T (-T *ᵥ (fun _ ↦ 1)) := by
  refine ⟨h.1, h.2.2, ?_⟩
  have h0 := integral_Ioi_matrixExpDensity_standardized h.1 α le_rfl
  rwa [setIntegral_congr_fun measurableSet_Ioi
    (fun y hy ↦ matrixExpDensity_of_pos α T _ hy), matrixExpSurvival_zero, h.2.1] at h0

/-- Every standardized matrix-exponential representation induces a Borel probability measure. -/
theorem IsStandardizedMatrixExponentialRep.isProbabilityMeasure {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (h : IsStandardizedMatrixExponentialRep α T) :
    IsProbabilityMeasure (matrixExpMeasure α T (-T *ᵥ (fun _ ↦ 1))) :=
  h.isMatrixExponentialRep.isProbabilityMeasure

/-- For a standardized matrix-exponential representation `(α, T)` and every `x : ℝ`, the tail
probability `(matrixExpMeasure α T (-T *ᵥ 1)).real (Ioi x)` equals `matrixExpSurvival α T x`. -/
theorem IsStandardizedMatrixExponentialRep.measureReal_Ioi_matrixExpMeasure {α : ι → ℝ}
    {T : Matrix ι ι ℝ} (h : IsStandardizedMatrixExponentialRep α T) (x : ℝ) :
    (matrixExpMeasure α T (-T *ᵥ (fun _ ↦ 1))).real (Ioi x) = matrixExpSurvival α T x := by
  have hprob := h.isProbabilityMeasure
  by_cases hx : 0 ≤ x
  · have hsub : Ioi x ∩ Ioi (0 : ℝ) = Ioi x := Set.inter_eq_left.mpr fun y hy ↦ hx.trans_lt hy
    rw [Measure.real, matrixExpMeasure_def, withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, hsub]
    have hint : IntegrableOn (matrixExpDensity α T (-T *ᵥ (fun _ ↦ 1))) (Ioi x) :=
      h.isMatrixExponentialRep.integrableOn_density_Ioi.mono_set fun y hy ↦ hx.trans_lt hy
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi x)] matrixExpDensity α T (-T *ᵥ (fun _ ↦ 1)) :=
      Filter.Eventually.of_forall h.isMatrixExponentialRep.density_nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_Ioi_matrixExpDensity_standardized h.1 α hx]
    have hsurv_nn : 0 ≤ matrixExpSurvival α T x := by
      rw [← integral_Ioi_matrixExpDensity_standardized h.1 α hx]
      exact setIntegral_nonneg measurableSet_Ioi fun y _ ↦
        h.isMatrixExponentialRep.density_nonneg y
    exact ENNReal.toReal_ofReal hsurv_nn
  · push Not at hx
    rw [matrixExpSurvival_of_neg α T hx]
    have hcompl : (Ioi x)ᶜ ⊆ Iic (0 : ℝ) := fun y hy ↦ (not_lt.mp hy).trans hx.le
    have hnull : matrixExpMeasure α T (-T *ᵥ (fun _ ↦ 1)) (Ioi x)ᶜ = 0 :=
      measure_mono_null hcompl (matrixExpMeasure_Iic_zero α T _)
    have huniv : matrixExpMeasure α T (-T *ᵥ (fun _ ↦ 1)) (Ioi x) = 1 :=
      (prob_compl_eq_zero_iff measurableSet_Ioi).mp hnull
    simp [Measure.real, huniv]

/-- Every phase-type subgenerator `T` in the sense of `PaperLib.ProbabilityTheory` is Hurwitz
stable. -/
theorem isHurwitzStable_of_isPhaseTypeSubgenerator {T : Matrix ι ι ℝ}
    (hT : PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator T) : T.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro z v hv hmv
  obtain ⟨i_ne, hi_ne⟩ := Function.ne_iff.mp hv
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖)
    ⟨i_ne, Finset.mem_univ i_ne⟩
  have hnorm_pos : 0 < ‖v i₀‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hi_ne) (hmax i_ne (Finset.mem_univ _))
  have hrow : (z - (T i₀ i₀ : ℂ)) * v i₀ =
      ∑ j ∈ Finset.univ.erase i₀, (T i₀ j : ℂ) * v j := by
    have hmul := congr_fun hmv i₀
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul] at hmul
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hmul
    linear_combination -hmul
  have hbound : ‖z - (T i₀ i₀ : ℂ)‖ * ‖v i₀‖ ≤
      (∑ j ∈ Finset.univ.erase i₀, T i₀ j) * ‖v i₀‖ := by
    calc ‖z - (T i₀ i₀ : ℂ)‖ * ‖v i₀‖
        = ‖(z - (T i₀ i₀ : ℂ)) * v i₀‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.erase i₀, (T i₀ j : ℂ) * v j‖ := by rw [hrow]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, ‖(T i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, T i₀ j * ‖v i₀‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
            (hT.offDiag (Finset.ne_of_mem_erase hj).symm)]
          exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j))
            (hT.offDiag (Finset.ne_of_mem_erase hj).symm)
      _ = (∑ j ∈ Finset.univ.erase i₀, T i₀ j) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
  have hnorm_le : ‖z - (T i₀ i₀ : ℂ)‖ ≤ -T i₀ i₀ := by
    have h1 := le_of_mul_le_mul_right hbound hnorm_pos
    have hsum := hT.row_sum_nonpos i₀
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum; linarith
  have hdiag : T i₀ i₀ < 0 := hT.diag_neg i₀
  by_contra hge
  push Not at hge
  have hre : ‖z - (T i₀ i₀ : ℂ)‖ ≥ z.re - T i₀ i₀ := by
    have ha := Complex.abs_re_le_norm (z - (T i₀ i₀ : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at ha; exact le_trans (le_abs_self _) ha
  have hzre : z.re = 0 := by linarith
  have hns : Complex.normSq (z - (T i₀ i₀ : ℂ)) ≤ (-T i₀ i₀) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, hzre] at hns
  have hzim : z.im = 0 := by nlinarith
  have hz0 : z = 0 := Complex.ext hzre hzim; rw [hz0, zero_smul] at hmv
  have hdetC : (T.map (algebraMap ℝ ℂ)).det ≠ 0 := by
    change ((algebraMap ℝ ℂ).mapMatrix T).det ≠ 0
    rw [← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit |>.map (algebraMap ℝ ℂ)).ne_zero
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero hdetC hmv)

/-- A real square matrix `T` on a finite state space `ι` is a **Markov subgenerator** (transient
sub-intensity matrix) if `T` is Hurwitz stable, its off-diagonal entries are nonnegative, and its
exit-rate vector `-(T *ᵥ 1)` is entrywise nonnegative. Factored onto
`PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator`. -/
def IsSubgenerator (T : Matrix ι ι ℝ) : Prop :=
  PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator T

theorem isSubgenerator_iff {T : Matrix ι ι ℝ} :
    IsSubgenerator T ↔
      T.IsHurwitzStable ∧ (∀ i j, i ≠ j → 0 ≤ T i j) ∧ ∀ i, 0 ≤ -(T *ᵥ (fun _ ↦ 1)) i := by
  constructor
  · intro hT
    refine ⟨isHurwitzStable_of_isPhaseTypeSubgenerator hT, fun _ _ hij ↦ hT.offDiag hij, fun i ↦ ?_⟩
    have h0 : -(T *ᵥ fun _ ↦ (1 : ℝ)) i = PaperLib.ProbabilityTheory.phaseTypeExitRate T i := by
      simp [Matrix.mulVec, dotProduct, PaperLib.ProbabilityTheory.phaseTypeExitRate_def]
    rw [h0]; exact PaperLib.ProbabilityTheory.phaseTypeExitRate_nonneg hT i
  · rintro ⟨hH, hoff, hexit⟩
    refine PaperLib.ProbabilityTheory.isPhaseTypeSubgenerator_iff.mpr
      ⟨Matrix.isMetzler_iff.mpr hoff, fun i ↦ ?_, hH.isUnit⟩
    have hi := hexit i; simp only [Matrix.mulVec, dotProduct, mul_one, neg_nonneg] at hi; exact hi

theorem isSubgenerator_def (T : Matrix ι ι ℝ) :
    IsSubgenerator T =
      (T.IsHurwitzStable ∧ (∀ i j, i ≠ j → 0 ≤ T i j) ∧ ∀ i, 0 ≤ -(T *ᵥ (fun _ ↦ 1)) i) :=
  propext isSubgenerator_iff

/-- For any subgenerator `T` and `x ≥ 0`, every entry of the transition semigroup `exp (x • T)` is
nonnegative. -/
theorem IsSubgenerator.exp_smul_apply_nonneg {T : Matrix ι ι ℝ} (hT : IsSubgenerator T)
    {x : ℝ} (hx : 0 ≤ x) (i j : ι) :
    0 ≤ NormedSpace.exp (x • T) i j :=
  PaperLib.ProbabilityTheory.exp_smul_apply_nonneg_of_isPhaseTypeSubgenerator hT hx i j

/-- `(α, T)` is a continuous **phase-type representation** (with no mass at `0`) if `T` is a
Markov subgenerator and `α` is an entrywise nonnegative probability vector (`α ⬝ᵥ 1 = 1`). -/
def IsPhaseTypeRep (α : ι → ℝ) (T : Matrix ι ι ℝ) : Prop :=
  PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator T ∧
    PaperLib.ProbabilityTheory.IsPhaseTypeInit α

theorem isPhaseTypeRep_iff {α : ι → ℝ} {T : Matrix ι ι ℝ} :
    IsPhaseTypeRep α T ↔
      IsSubgenerator T ∧ (∀ i, 0 ≤ α i) ∧ α ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1 := by
  change (PaperLib.ProbabilityTheory.IsPhaseTypeSubgenerator T ∧
      PaperLib.ProbabilityTheory.IsPhaseTypeInit α) ↔ _
  simp only [PaperLib.ProbabilityTheory.isPhaseTypeInit_iff, dotProduct, mul_one]; rfl

theorem isPhaseTypeRep_def (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    IsPhaseTypeRep α T =
      (IsSubgenerator T ∧ (∀ i, 0 ≤ α i) ∧ α ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 1) :=
  propext isPhaseTypeRep_iff

/-- Every phase-type representation `(α, T)` is a standardized matrix-exponential representation. -/
theorem IsPhaseTypeRep.isStandardizedMatrixExponentialRep {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (h : IsPhaseTypeRep α T) :
    IsStandardizedMatrixExponentialRep α T := by
  refine ⟨isHurwitzStable_of_isPhaseTypeSubgenerator h.1, ?_, fun x hx ↦ ?_⟩
  · simpa [dotProduct] using h.2.sum_eq_one
  · simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (h.2.nonneg i) ?_
    refine Finset.sum_nonneg fun j _ ↦
      mul_nonneg (IsSubgenerator.exp_smul_apply_nonneg h.1 (le_of_lt hx) i j) ?_
    change 0 ≤ (-T *ᵥ (fun _ ↦ (1 : ℝ))) j
    rw [← PaperLib.ProbabilityTheory.phaseTypeExitRate_eq_neg_mulVec_one]
    exact PaperLib.ProbabilityTheory.phaseTypeExitRate_nonneg h.1 j

/-- Every phase-type representation `(α, T)` is a matrix-exponential representation with exit
vector `-T *ᵥ 1`. -/
theorem IsPhaseTypeRep.isMatrixExponentialRep {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (h : IsPhaseTypeRep α T) :
    IsMatrixExponentialRep α T (-T *ᵥ (fun _ ↦ 1)) :=
  h.isStandardizedMatrixExponentialRep.isMatrixExponentialRep

/-- Every phase-type representation induces a Borel probability measure on `ℝ`. -/
theorem IsPhaseTypeRep.isProbabilityMeasure {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (h : IsPhaseTypeRep α T) :
    IsProbabilityMeasure (matrixExpMeasure α T (-T *ᵥ (fun _ ↦ 1))) :=
  h.isMatrixExponentialRep.isProbabilityMeasure

/-- **Strict positivity of phase-type densities on `(0, ∞)`**: for every finite index type `ι` and
every phase-type representation `(α, T)`, `0 < matrixExpDensity α T (-T *ᵥ 1) x` for all `x > 0`. -/
theorem IsPhaseTypeRep.density_pos_of_pos {α : ι → ℝ} {T : Matrix ι ι ℝ}
    (h : IsPhaseTypeRep α T) {x : ℝ} (hx : 0 < x) :
    0 < matrixExpDensity α T (-T *ᵥ (fun _ ↦ 1)) x := by
  have hrep := h.isMatrixExponentialRep
  refine lt_of_le_of_ne (hrep.density_nonneg x) fun hzero ↦ ?_
  obtain ⟨c, _, hA⟩ := (Matrix.isMetzler_iff_exists_add_smul_one_nonneg T).mp h.1.isMetzler
  let A : Matrix ι ι ℝ := T + c • (1 : Matrix ι ι ℝ)
  let s : ι → ℝ := -T *ᵥ (fun _ ↦ 1)
  have hs : ∀ j, 0 ≤ s j := fun j ↦ by
    dsimp [s]; rw [← PaperLib.ProbabilityTheory.phaseTypeExitRate_eq_neg_mulVec_one]
    exact PaperLib.ProbabilityTheory.phaseTypeExitRate_nonneg h.1 j
  have hT_eq : T = A - c • (1 : Matrix ι ι ℝ) := by simp [A]
  have hxA_zero : α ⬝ᵥ (NormedSpace.exp (x • A) *ᵥ s) = 0 := by
    have hd : α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ s) = 0 := by
      have hpos := matrixExpDensity_of_pos α T s hx; linarith
    rw [hT_eq, exp_smul_sub_smul_one A c x, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hd
    exact (mul_eq_zero.mp hd).resolve_left (Real.exp_pos _).ne'
  have hterm_nn : ∀ k : ℕ, 0 ≤ α ⬝ᵥ (A ^ k *ᵥ s) := fun k ↦ by
    simp only [dotProduct, Matrix.mulVec]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (h.2.nonneg i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg ((hA.pow k).apply i j) (hs j))
  have hsum_x := hasSum_dotProduct_exp_smul α A s x; rw [hxA_zero] at hsum_x
  have hpow_zero : ∀ k : ℕ, α ⬝ᵥ (A ^ k *ᵥ s) = 0 := fun k ↦ by
    have hk_nn : ∀ m : ℕ, 0 ≤ (m.factorial : ℝ)⁻¹ * x ^ m * (α ⬝ᵥ (A ^ m *ᵥ s)) := fun m ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg hx.le m))
        (hterm_nn m)
    have hle : (k.factorial : ℝ)⁻¹ * x ^ k * (α ⬝ᵥ (A ^ k *ᵥ s)) ≤ 0 :=
      (Summable.le_tsum hsum_x.summable k fun m _ ↦ hk_nn m).trans hsum_x.tsum_eq.le
    have heq : (k.factorial : ℝ)⁻¹ * x ^ k * (α ⬝ᵥ (A ^ k *ᵥ s)) = 0 :=
      le_antisymm hle (hk_nn k)
    have hpos_coeff : (k.factorial : ℝ)⁻¹ * x ^ k ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)) (pow_pos hx k).ne'
    exact (mul_eq_zero.mp heq).resolve_left hpos_coeff
  have hall_zero : ∀ y > (0 : ℝ), α ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ s) = 0 := fun y _ ↦ by
    have hyA : α ⬝ᵥ (NormedSpace.exp (y • A) *ᵥ s) = 0 := by
      have hsum_y := hasSum_dotProduct_exp_smul α A s y
      simp only [hpow_zero, mul_zero] at hsum_y; exact hsum_y.unique hasSum_zero
    rw [hT_eq, exp_smul_sub_smul_one A c y, Matrix.smul_mulVec, dotProduct_smul, hyA, smul_zero]
  have hint_zero : ∫ y in Ioi (0 : ℝ), α ⬝ᵥ (NormedSpace.exp (y • T) *ᵥ s) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hall_zero y hy]; simp
  linarith [hrep.2.2]

end Representations

/-! ### 5. Laplace–Stieltjes Transform and Cramer–Adjugate Rationality -/

section LaplaceAndRationality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Whenever `(T - θ • 1)` is Hurwitz stable, `x ↦ e ^ (-θ * x) * (α ⬝ᵥ (exp (x • T) *ᵥ t))` is
Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_matrixExp_Ioi_of_hurwitz_sub (α : ι → ℝ) {T : Matrix ι ι ℝ}
    (t : ι → ℝ) {θ : ℝ} (hTθ : (T - θ • (1 : Matrix ι ι ℝ)).IsHurwitzStable) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-θ * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)))
      (Ioi 0) := by
  refine (integrableOn_dotProduct_exp_smul_Ioi hTθ α t le_rfl).congr_fun (fun x _ ↦ ?_)
    measurableSet_Ioi
  dsimp only; rw [exp_smul_sub_smul_one T θ x, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Exact matrix-resolvent Laplace integral identity under `(T - θ • 1).IsHurwitzStable`. -/
theorem integral_Ioi_exp_neg_mul_matrixExp_of_hurwitz_sub (α : ι → ℝ) {T : Matrix ι ι ℝ}
    (t : ι → ℝ) {θ : ℝ} (hTθ : (T - θ • (1 : Matrix ι ι ℝ)).IsHurwitzStable) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)) =
      matrixExpLST α T t θ := by
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      Real.exp (-θ * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)) =
        α ⬝ᵥ (NormedSpace.exp (x • (T - θ • (1 : Matrix ι ι ℝ))) *ᵥ t) := fun x _ ↦ by
    rw [exp_smul_sub_smul_one T θ x, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_dotProduct_exp_smul hTθ α t le_rfl]
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, matrixExpLST_apply]
  have hneg : θ • (1 : Matrix ι ι ℝ) - T = -(T - θ • (1 : Matrix ι ι ℝ)) := by abel
  rw [hneg, matrix_neg_inv, Matrix.neg_mulVec, dotProduct_neg]

/-- For Hurwitz-stable `T` and `θ ≥ 0`, `x ↦ e ^ (-θ * x) * (α ⬝ᵥ (exp (x • T) *ᵥ t))` is
integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_matrixExp_Ioi (α : ι → ℝ) {T : Matrix ι ι ℝ}
    (hT : T.IsHurwitzStable) (t : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-θ * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) (Ioi 0) :=
  integrableOn_exp_neg_mul_matrixExp_Ioi_of_hurwitz_sub α t
    (hT.isHurwitzStable_sub_smul_one hθ)

/-- For Hurwitz-stable `T` and `θ ≥ 0`, the improper Laplace integral of
`α ⬝ᵥ (exp (x • T) *ᵥ t)` on `(0, ∞)` equals the resolvent form `matrixExpLST α T t θ`. -/
theorem integral_Ioi_exp_neg_mul_matrixExp (α : ι → ℝ) {T : Matrix ι ι ℝ}
    (hT : T.IsHurwitzStable) (t : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-θ * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)) =
      matrixExpLST α T t θ :=
  integral_Ioi_exp_neg_mul_matrixExp_of_hurwitz_sub α t
    (hT.isHurwitzStable_sub_smul_one hθ)

/-- For a matrix-exponential representation `(α, T, t)` and `θ ≥ 0`, the Bochner Laplace–Stieltjes
transform `∫ x, e ^ (-θ * x) ∂(matrixExpMeasure α T t)` equals `matrixExpLST α T t θ`. -/
theorem IsMatrixExponentialRep.integral_exp_neg_mul_matrixExpMeasure {α : ι → ℝ}
    {T : Matrix ι ι ℝ} {t : ι → ℝ} (h : IsMatrixExponentialRep α T t) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x, Real.exp (-θ * x) ∂(matrixExpMeasure α T t) = matrixExpLST α T t θ := by
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (matrixExpDensity α T t x) :=
    ENNReal.measurable_ofReal.comp (measurable_matrixExpDensity α T t)
  have hlt : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal (matrixExpDensity α T t x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [matrixExpMeasure_def, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      (ENNReal.ofReal (matrixExpDensity α T t x)).toReal • Real.exp (-θ * x) =
        Real.exp (-θ * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)) := fun x hx ↦ by
    rw [ENNReal.toReal_ofReal (h.density_nonneg x), matrixExpDensity_of_pos α T t hx,
      smul_eq_mul, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact integral_Ioi_exp_neg_mul_matrixExp α h.1 t hθ

/-- For any matrix-exponential representation `(α, T, t)`, `matrixExpLST α T t 0 = 1`. -/
theorem IsMatrixExponentialRep.matrixExpLST_zero {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (h : IsMatrixExponentialRep α T t) :
    matrixExpLST α T t 0 = 1 := by
  have h0 := integral_Ioi_exp_neg_mul_matrixExp α h.1 t le_rfl
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h0; exact h0.symm.trans h.2.2

/-- Numerator polynomial `P(X) = ∑ i, ∑ j, C (α i * t j) * adjugate(X • 1 - T.map C) i j` in the
Cramer–adjugate rational representation `matrixExpLST α T t θ = P(θ) / T.charpoly(θ)`. -/
noncomputable def matrixExpLSTNumer (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) : ℝ[X] :=
  ∑ i : ι, ∑ j : ι,
    Polynomial.C (α i * t j) *
      Matrix.adjugate
        ((Polynomial.X : ℝ[X]) • (1 : Matrix ι ι ℝ[X]) - T.map Polynomial.C) i j

theorem matrixExpLSTNumer_def (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpLSTNumer α T t =
      ∑ i : ι, ∑ j : ι,
        Polynomial.C (α i * t j) *
          Matrix.adjugate
            ((Polynomial.X : ℝ[X]) • (1 : Matrix ι ι ℝ[X]) -
              T.map Polynomial.C) i j := by rfl

private lemma charmatrix_eq_X_smul_one_sub (T : Matrix ι ι ℝ) :
    T.charmatrix = (Polynomial.X : ℝ[X]) • (1 : Matrix ι ι ℝ[X]) - T.map Polynomial.C := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma natDegree_charmatrix_adjugate_lt (T : Matrix ι ι ℝ) (i j : ι) :
    (Matrix.adjugate
      ((Polynomial.X : ℝ[X]) • (1 : Matrix ι ι ℝ[X]) -
        T.map Polynomial.C) i j).natDegree < Fintype.card ι := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [← charmatrix_eq_X_smul_one_sub T, Matrix.adjugate_apply, Matrix.det_apply]
  refine Nat.lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_lt]
  refine ⟨hcard, fun σ _ ↦ ?_⟩
  let B : Matrix ι ι ℝ[X] := T.charmatrix.updateRow j (Pi.single i 1)
  have hsign : (Equiv.Perm.sign σ • ∏ k : ι, B (σ k) k).natDegree ≤
      (∏ k : ι, B (σ k) k).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  refine hsign.trans_lt ?_
  let k₀ : ι := σ.symm j
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ B (σ k) k) (Finset.mem_univ k₀)]
  have hk₀ : (B (σ k₀) k₀).natDegree = 0 := by
    have hsk : σ k₀ = j := Equiv.apply_symm_apply σ j; simp only [B, hsk, Matrix.updateRow_self]
    by_cases hik : k₀ = i
    · subst hik; simp
    · simp [Pi.single_eq_of_ne hik]
  have hrem : (∏ k ∈ Finset.univ.erase k₀, B (σ k) k).natDegree ≤ Fintype.card ι - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ k ∈ Finset.univ.erase k₀, (B (σ k) k).natDegree
        ≤ ∑ _k ∈ Finset.univ.erase k₀, 1 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hne : σ k ≠ j := fun hsk ↦
            (Finset.mem_erase.mp hk).1 (by dsimp [k₀]; rw [← hsk, σ.symm_apply_apply])
          simp only [B, Matrix.updateRow_ne hne, Matrix.charmatrix_apply]
          by_cases hdiag : σ k = k
          · simp only [hdiag, Matrix.diagonal_apply_eq]
            exact (Polynomial.natDegree_X_sub_C (T k k)).le
          · simp [Matrix.diagonal_apply_ne _ hdiag]
      _ = Fintype.card ι - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ k₀)]
  exact Polynomial.natDegree_mul_le.trans_lt (by omega)

/-- Either `matrixExpLSTNumer α T t = 0` or its `natDegree` is strictly less than
`Fintype.card ι`. -/
theorem eq_zero_or_natDegree_matrixExpLSTNumer_lt (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpLSTNumer α T t = 0 ∨ (matrixExpLSTNumer α T t).natDegree < Fintype.card ι := by
  by_cases hempty : IsEmpty ι
  · left; rw [matrixExpLSTNumer_def]; simp
  · right
    rw [not_isEmpty_iff] at hempty
    have hcard : 0 < Fintype.card ι := Fintype.card_pos; rw [matrixExpLSTNumer_def]
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hcard, fun i _ ↦ (Polynomial.natDegree_sum_le _ _).trans_lt ?_⟩
    rw [Finset.fold_max_lt]
    exact ⟨hcard, fun j _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans_lt (natDegree_charmatrix_adjugate_lt T i j)⟩

/-- The polynomial degree of `matrixExpLSTNumer α T t` is strictly smaller than the degree of
`T.charpoly` for every finite index type `ι`. -/
theorem degree_matrixExpLSTNumer_lt_charpoly (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    (matrixExpLSTNumer α T t).degree < T.charpoly.degree := by
  have hQdeg : T.charpoly.degree = (Fintype.card ι : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree T.charpoly_monic.ne_zero, Matrix.charpoly_natDegree_eq_dim]
  rw [hQdeg]
  rcases eq_zero_or_natDegree_matrixExpLSTNumer_lt α T t with h0 | hlt
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)

/-- Whenever `θ • 1 - T` is invertible, `matrixExpLST α T t θ` equals the rational evaluation
`(matrixExpLSTNumer α T t).eval θ / T.charpoly.eval θ`. -/
theorem matrixExpLST_eq_eval_div_charpoly (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) {θ : ℝ}
    (hunit : IsUnit (θ • (1 : Matrix ι ι ℝ) - T)) :
    matrixExpLST α T t θ = (matrixExpLSTNumer α T t).eval θ / T.charpoly.eval θ := by
  have hdet_eq : T.charpoly.eval θ = (θ • (1 : Matrix ι ι ℝ) - T).det := by
    rw [Matrix.eval_charpoly]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hmap : (Polynomial.evalRingHom θ).mapMatrix
      ((Polynomial.X : ℝ[X]) • (1 : Matrix ι ι ℝ[X]) - T.map Polynomial.C) =
      θ • (1 : Matrix ι ι ℝ) - T := by ext i j; by_cases hij : i = j <;> simp [hij]
  have hadj : ∀ i j : ι,
      (Matrix.adjugate
        ((Polynomial.X : ℝ[X]) • (1 : Matrix ι ι ℝ[X]) -
          T.map Polynomial.C) i j).eval θ =
        (θ • (1 : Matrix ι ι ℝ) - T).adjugate i j := fun i j ↦ by
    have hm := congr_fun (congr_fun
      ((Polynomial.evalRingHom θ).map_adjugate
        ((Polynomial.X : ℝ[X]) • (1 : Matrix ι ι ℝ[X]) - T.map Polynomial.C)) i) j
    rwa [hmap] at hm
  have hdet_unit : IsUnit (θ • (1 : Matrix ι ι ℝ) - T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [matrixExpLST_apply, Matrix.inv_def, Ring.inverse_of_isUnit hdet_unit,
    Units.val_inv_eq_inv_val, IsUnit.unit_spec, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, hdet_eq, div_eq_inv_mul]
  congr 1
  rw [← Polynomial.coe_evalRingHom, matrixExpLSTNumer_def, map_sum]
  simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, hadj,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For Hurwitz-stable `T` and every `θ ≥ 0`, `matrixExpLST α T t θ` equals
`(matrixExpLSTNumer α T t).eval θ / T.charpoly.eval θ`. -/
theorem matrixExpLST_eq_eval_div_charpoly_of_nonneg (α : ι → ℝ) {T : Matrix ι ι ℝ}
    (hT : T.IsHurwitzStable) (t : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    matrixExpLST α T t θ = (matrixExpLSTNumer α T t).eval θ / T.charpoly.eval θ :=
  matrixExpLST_eq_eval_div_charpoly α T t (hT.isUnit_smul_one_sub hθ)

/-- **Cramer–adjugate rationality of `matrixExpLST`**: for any parameters `(α, T, t)`, there exist
real polynomials `P` and `Q` (`Q = T.charpoly`) such that `Q` is monic of degree `Fintype.card ι`,
`P.degree < Q.degree` (and `P = 0 ∨ P.natDegree < Fintype.card ι`), and
`matrixExpLST α T t θ = P.eval θ / Q.eval θ` whenever `θ • 1 - T` is invertible. -/
theorem exists_polynomial_matrixExpLST (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    ∃ P Q : ℝ[X],
      Q = T.charpoly ∧ Q.Monic ∧ Q.natDegree = Fintype.card ι ∧
      P.degree < Q.degree ∧ (P = 0 ∨ P.natDegree < Fintype.card ι) ∧
      ∀ θ : ℝ, IsUnit (θ • (1 : Matrix ι ι ℝ) - T) →
        matrixExpLST α T t θ = P.eval θ / Q.eval θ :=
  ⟨matrixExpLSTNumer α T t, T.charpoly, rfl, T.charpoly_monic,
    Matrix.charpoly_natDegree_eq_dim T, degree_matrixExpLSTNumer_lt_charpoly α T t,
    eq_zero_or_natDegree_matrixExpLSTNumer_lt α T t,
    fun _ hunit ↦ matrixExpLST_eq_eval_div_charpoly α T t hunit⟩

end LaplaceAndRationality

/-! ### 6. Similarity and Reindexing Invariance -/

section SimilarityInvariance

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private lemma dotProduct_exp_conj_inv {M : Matrix ι ι ℝ} (hM : IsUnit M) (α : ι → ℝ)
    (T : Matrix ι ι ℝ) (t : ι → ℝ) (x : ℝ) :
    (Mᵀ *ᵥ α) ⬝ᵥ (NormedSpace.exp (x • (M⁻¹ * T * M)) *ᵥ (M⁻¹ *ᵥ t)) =
      α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t) := by
  let instNormedAlg : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  obtain ⟨u, rfl⟩ := hM
  have hdet : IsUnit (u : Matrix ι ι ℝ).det := (Matrix.isUnit_iff_isUnit_det _).mp u.isUnit
  have hexp : NormedSpace.exp (x • ((u : Matrix ι ι ℝ)⁻¹ * T * (u : Matrix ι ι ℝ))) =
      (u : Matrix ι ι ℝ)⁻¹ * NormedSpace.exp (x • T) * (u : Matrix ι ι ℝ) := by
    have hsmul : x • ((u : Matrix ι ι ℝ)⁻¹ * T * (u : Matrix ι ι ℝ)) =
        (↑(u⁻¹) : Matrix ι ι ℝ) * (x • T) * (u : Matrix ι ι ℝ) := by
      rw [Matrix.coe_units_inv, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul, NormedSpace.exp_units_conj' u (x • T), Matrix.coe_units_inv]
  rw [hexp, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  congr 2
  calc (u : Matrix ι ι ℝ) * ((u : Matrix ι ι ℝ)⁻¹ * NormedSpace.exp (x • T) *
          (u : Matrix ι ι ℝ)) * (u : Matrix ι ι ℝ)⁻¹
      = ((u : Matrix ι ι ℝ) * (u : Matrix ι ι ℝ)⁻¹) * NormedSpace.exp (x • T) *
          ((u : Matrix ι ι ℝ) * (u : Matrix ι ι ℝ)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp (x • T) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_one]

/-- Similarity invariance of `matrixExpDensity` under an invertible matrix `M`. -/
theorem matrixExpDensity_conj_inv {M : Matrix ι ι ℝ} (hM : IsUnit M) (α : ι → ℝ)
    (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpDensity (Mᵀ *ᵥ α) (M⁻¹ * T * M) (M⁻¹ *ᵥ t) = matrixExpDensity α T t := by
  ext x; simp only [matrixExpDensity_apply]; split_ifs
  · exact dotProduct_exp_conj_inv hM α T t x
  · rfl

/-- Similarity invariance of `matrixExpMeasure` under an invertible matrix `M`. -/
theorem matrixExpMeasure_conj_inv {M : Matrix ι ι ℝ} (hM : IsUnit M) (α : ι → ℝ)
    (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpMeasure (Mᵀ *ᵥ α) (M⁻¹ * T * M) (M⁻¹ *ᵥ t) = matrixExpMeasure α T t := by
  simp only [matrixExpMeasure_def, matrixExpDensity_conj_inv hM]

private lemma inv_conj_inv {M : Matrix ι ι ℝ} (hM : IsUnit M) (A : Matrix ι ι ℝ) :
    (M⁻¹ * A * M)⁻¹ = M⁻¹ * A⁻¹ * M := by
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    calc (M⁻¹ * A * M) * (M⁻¹ * A⁻¹ * M)
        = M⁻¹ * (A * (M * M⁻¹) * A⁻¹) * M := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * (A * A⁻¹) * M := by rw [Matrix.mul_nonsing_inv M hdetM, Matrix.mul_one]
      _ = 1 := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one, Matrix.nonsing_inv_mul M hdetM]
  · have hnot : ¬ IsUnit (M⁻¹ * A * M).det := by
      intro hdet_conj
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
        Matrix.nonsing_inv_mul M hdetM, Matrix.det_one, one_mul] at hdet_conj
      exact hA hdet_conj
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      Matrix.mul_zero, Matrix.zero_mul]

/-- Similarity invariance of `matrixExpLST` under an invertible matrix `M`. -/
theorem matrixExpLST_conj_inv {M : Matrix ι ι ℝ} (hM : IsUnit M) (α : ι → ℝ)
    (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpLST (Mᵀ *ᵥ α) (M⁻¹ * T * M) (M⁻¹ *ᵥ t) = matrixExpLST α T t := by
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  ext θ; simp only [matrixExpLST_apply]
  have hsub : θ • (1 : Matrix ι ι ℝ) - M⁻¹ * T * M = M⁻¹ * (θ • 1 - T) * M := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.nonsing_inv_mul M hdetM]
  rw [hsub, inv_conj_inv hM (θ • 1 - T), Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 2
  calc M * (M⁻¹ * (θ • 1 - T)⁻¹ * M) * M⁻¹
      = (M * M⁻¹) * (θ • 1 - T)⁻¹ * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (θ • 1 - T)⁻¹ := by rw [Matrix.mul_nonsing_inv M hdetM, Matrix.one_mul, Matrix.mul_one]

/-- Similarity invariance of `IsMatrixExponentialRep` under an invertible matrix `M`. -/
theorem isMatrixExponentialRep_conj_inv_iff {M : Matrix ι ι ℝ} (hM : IsUnit M) (α : ι → ℝ)
    (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    IsMatrixExponentialRep (Mᵀ *ᵥ α) (M⁻¹ * T * M) (M⁻¹ *ᵥ t) ↔
      IsMatrixExponentialRep α T t := by
  simp only [isMatrixExponentialRep_iff, Matrix.isHurwitzStable_conj_inv_iff hM,
    dotProduct_exp_conj_inv hM]

/-- **Similarity reduction to standardized form**: if `(α, T, t)` is a matrix-exponential
representation and `M` is an invertible matrix satisfying `M *ᵥ 1 = -T⁻¹ *ᵥ t`, then
`M⁻¹ *ᵥ t = -(M⁻¹ * T * M) *ᵥ 1` and `(Mᵀ *ᵥ α, M⁻¹ * T * M)` is a standardized
matrix-exponential representation with the same density and law. -/
theorem IsMatrixExponentialRep.isStandardizedMatrixExponentialRep_conj_inv {α : ι → ℝ}
    {T : Matrix ι ι ℝ} {t : ι → ℝ} (hrep : IsMatrixExponentialRep α T t) {M : Matrix ι ι ℝ}
    (hM : IsUnit M) (hone : M *ᵥ (fun _ ↦ (1 : ℝ)) = -T⁻¹ *ᵥ t) :
    M⁻¹ *ᵥ t = -(M⁻¹ * T * M) *ᵥ (fun _ ↦ 1) ∧
      IsStandardizedMatrixExponentialRep (Mᵀ *ᵥ α) (M⁻¹ * T * M) := by
  have hexit : M⁻¹ *ᵥ t = -(M⁻¹ * T * M) *ᵥ (fun _ ↦ 1) := by
    rw [Matrix.neg_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hone, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hrep.1.isUnit_det, Matrix.one_mulVec,
      Matrix.mulVec_neg, neg_neg]
  refine ⟨hexit, (Matrix.isHurwitzStable_conj_inv_iff hM).mpr hrep.1, ?_, fun x hx ↦ ?_⟩
  · rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hone, Matrix.neg_mulVec,
      dotProduct_neg, ← ProbabilityTheory.matrixExpLST_zero α T t]
    exact hrep.matrixExpLST_zero
  · rw [← hexit, dotProduct_exp_conj_inv hM]
    exact hrep.2.1 x hx

/-- Reindexing invariance of `matrixExpDensity` along an equivalence `e : ι ≃ κ`. -/
theorem matrixExpDensity_reindex (e : ι ≃ κ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpDensity (α ∘ e.symm) (Matrix.reindex e e T) (t ∘ e.symm) =
      matrixExpDensity α T t := by
  ext x; simp only [matrixExpDensity_apply]
  split_ifs
  · have hexp : NormedSpace.exp (x • Matrix.reindex e e T) =
        Matrix.reindex e e (NormedSpace.exp (x • T)) := by
      have hsmul : x • Matrix.reindex e e T = Matrix.reindex e e (x • T) := by ext i j; simp
      rw [hsmul]
      ext i j
      have h1 := hasSum_exp_entry (Matrix.reindex e e (x • T)) i j
      have h2 := hasSum_exp_entry (x • T) (e.symm i) (e.symm j)
      have hpow : ∀ k : ℕ, ((Matrix.reindex e e (x • T)) ^ k) i j =
          ((x • T) ^ k) (e.symm i) (e.symm j) := fun k ↦ by
        have hm := map_pow (Matrix.reindexAlgEquiv ℝ ℝ e) (x • T) k
        simp only [Matrix.coe_reindexAlgEquiv] at hm
        rw [← hm, Matrix.reindex_apply, Matrix.submatrix_apply]
      simp only [hpow] at h1; exact h1.unique h2
    rw [hexp]
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    have hinner : ∀ i : κ,
        (∑ j : κ, NormedSpace.exp (x • T) (e.symm i) (e.symm j) * t (e.symm j)) =
          ∑ j : ι, NormedSpace.exp (x • T) (e.symm i) j * t j :=
      fun i ↦ Equiv.sum_comp e.symm (fun j ↦ NormedSpace.exp (x • T) (e.symm i) j * t j)
    simp only [hinner]
    exact Equiv.sum_comp e.symm (fun i ↦ α i * ∑ j : ι, NormedSpace.exp (x • T) i j * t j)
  · rfl

private lemma reindex_inv_eq (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    (Matrix.reindex e e A)⁻¹ = Matrix.reindex e e A⁻¹ := by
  have hdet_eq : (Matrix.reindex e e A).det = A.det := Matrix.det_reindex_self e A
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_right_inv ?_
    have hcoe := Matrix.coe_reindexAlgEquiv ℝ ℝ e
    rw [← congr_fun hcoe A, ← congr_fun hcoe A⁻¹, ← map_mul, Matrix.mul_nonsing_inv A hA, map_one]
  · have hnot : ¬ IsUnit (Matrix.reindex e e A).det := hdet_eq ▸ hA
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot, Matrix.nonsing_inv_apply_not_isUnit _ hA]
    ext i j; simp

/-- Reindexing invariance of `matrixExpLST` along an equivalence `e : ι ≃ κ`. -/
theorem matrixExpLST_reindex (e : ι ≃ κ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    matrixExpLST (α ∘ e.symm) (Matrix.reindex e e T) (t ∘ e.symm) = matrixExpLST α T t := by
  ext θ; simp only [matrixExpLST_apply]
  have hsub : θ • (1 : Matrix κ κ ℝ) - Matrix.reindex e e T =
      Matrix.reindex e e (θ • (1 : Matrix ι ι ℝ) - T) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsub, reindex_inv_eq]
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  have hinner : ∀ i : κ,
      (∑ j : κ, (θ • (1 : Matrix ι ι ℝ) - T)⁻¹ (e.symm i) (e.symm j) * t (e.symm j)) =
        ∑ j : ι, (θ • (1 : Matrix ι ι ℝ) - T)⁻¹ (e.symm i) j * t j :=
    fun i ↦ Equiv.sum_comp e.symm (fun j ↦ (θ • (1 : Matrix ι ι ℝ) - T)⁻¹ (e.symm i) j * t j)
  simp only [hinner]; exact Equiv.sum_comp e.symm (fun i ↦ α i * ∑ j : ι, (θ • 1 - T)⁻¹ i j * t j)

/-- Reindexing invariance of `IsMatrixExponentialRep` along `e : ι ≃ κ`. -/
theorem isMatrixExponentialRep_reindex_iff (e : ι ≃ κ) (α : ι → ℝ) (T : Matrix ι ι ℝ)
    (t : ι → ℝ) :
    IsMatrixExponentialRep (α ∘ e.symm) (Matrix.reindex e e T) (t ∘ e.symm) ↔
      IsMatrixExponentialRep α T t := by
  have hd : ∀ x > (0 : ℝ),
      (α ∘ e.symm) ⬝ᵥ (NormedSpace.exp (x • Matrix.reindex e e T) *ᵥ (t ∘ e.symm)) =
        α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t) := fun x hx ↦ by
    have hcongr := congr_fun (matrixExpDensity_reindex e α T t) x
    rwa [matrixExpDensity_of_pos _ _ _ hx, matrixExpDensity_of_pos _ _ _ hx] at hcongr
  refine ⟨fun ⟨hH, hnn, hint⟩ ↦ ?_, fun ⟨hH, hnn, hint⟩ ↦ ?_⟩
  · refine ⟨(Matrix.isHurwitzStable_reindex_iff e T).mp hH, fun x hx ↦ hd x hx ▸ hnn x hx, ?_⟩
    rwa [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hd x hx).symm]
  · refine ⟨(Matrix.isHurwitzStable_reindex_iff e T).mpr hH, fun x hx ↦ (hd x hx).symm ▸ hnn x hx,
      ?_⟩
    rwa [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hd x hx]

/-- Reindexing invariance of `IsPhaseTypeRep` along `e : ι ≃ κ`. -/
theorem isPhaseTypeRep_reindex_iff (e : ι ≃ κ) (α : ι → ℝ) (T : Matrix ι ι ℝ) :
    IsPhaseTypeRep (α ∘ e.symm) (Matrix.reindex e e T) ↔ IsPhaseTypeRep α T := by
  have hsub : IsSubgenerator (Matrix.reindex e e T) ↔ IsSubgenerator T := by
    simp only [isSubgenerator_iff, Matrix.isHurwitzStable_reindex_iff]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · exact ⟨fun h i j hij ↦ by simpa using h (e i) (e j) (e.injective.ne hij),
        fun h i j hij ↦ h (e.symm i) (e.symm j) (e.symm.injective.ne hij)⟩
    · have hexit : ∀ i : κ, (Matrix.reindex e e T *ᵥ (fun _ ↦ (1 : ℝ))) i =
          (T *ᵥ (fun _ ↦ (1 : ℝ))) (e.symm i) := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, mul_one]
        exact Equiv.sum_comp e.symm (fun j ↦ T (e.symm i) j)
      refine ⟨fun h i ↦ ?_, fun h i ↦ by rw [hexit]; exact h (e.symm i)⟩
      have hi := h (e i)
      rwa [hexit, e.symm_apply_apply] at hi
  simp only [isPhaseTypeRep_iff, hsub]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact ⟨fun h i ↦ by simpa using h (e i), fun h i ↦ h (e.symm i)⟩
  · have hsum : (α ∘ e.symm) ⬝ᵥ (fun _ : κ ↦ (1 : ℝ)) = α ⬝ᵥ (fun _ : ι ↦ (1 : ℝ)) := by
      simp only [dotProduct, Function.comp_apply, mul_one]; exact Equiv.sum_comp e.symm α
    rw [hsum]

end SimilarityInvariance

/-! ### 7. Concrete Witnesses & Strict Inclusion (`ME ⊋ PH`) -/

section Witnesses

/-- Initial probability vector `α = 1` on `Fin 1` for the order-1 exponential distribution. -/
def expRepAlpha : Fin 1 → ℝ := fun _ ↦ 1
theorem expRepAlpha_def : expRepAlpha = fun _ : Fin 1 ↦ (1 : ℝ) := by rfl
@[simp, grind =]
theorem expRepAlpha_apply (i : Fin 1) : expRepAlpha i = 1 := by rfl
/-- Order-1 subgenerator `T = (-μ)` on `Fin 1` for the rate-`μ` exponential distribution. -/
def expRepMatrix (μ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -μ
theorem expRepMatrix_def (μ : ℝ) : expRepMatrix μ = Matrix.of fun _ _ : Fin 1 ↦ -μ := by rfl
@[simp, grind =]
theorem expRepMatrix_apply (μ : ℝ) (i j : Fin 1) : expRepMatrix μ i j = -μ := by rfl
private lemma expRepMatrix_eq_smul_one (μ : ℝ) :
    expRepMatrix μ = (-μ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp
/-- For `μ > 0`, `(expRepAlpha, expRepMatrix μ)` is a phase-type representation on `Fin 1`. -/
theorem isPhaseTypeRep_expRep {μ : ℝ} (hμ : 0 < μ) :
    IsPhaseTypeRep expRepAlpha (expRepMatrix μ) := by
  refine isPhaseTypeRep_iff.mpr
    ⟨isSubgenerator_iff.mpr ⟨?_, ?_, ?_⟩, fun _ ↦ zero_le_one, by simp [dotProduct]⟩
  · rw [expRepMatrix_eq_smul_one, Matrix.isHurwitzStable_smul_one_iff]; linarith
  · intro i j hij; fin_cases i; fin_cases j; exact absurd rfl hij
  · intro i; fin_cases i; simp [Matrix.mulVec, dotProduct, hμ.le]
/-- For `μ > 0`, `(expRepAlpha, expRepMatrix μ)` is a standardized matrix-exponential
representation on `Fin 1`. -/
theorem isStandardizedMatrixExponentialRep_expRep {μ : ℝ} (hμ : 0 < μ) :
    IsStandardizedMatrixExponentialRep expRepAlpha (expRepMatrix μ) :=
  (isPhaseTypeRep_expRep hμ).isStandardizedMatrixExponentialRep
/-- For every `μ : ℝ`, the measure generated by `(expRepAlpha, expRepMatrix μ)` coincides with
`ProbabilityTheory.expMeasure μ`. -/
theorem matrixExpMeasure_expRep (μ : ℝ) :
    matrixExpMeasure expRepAlpha (expRepMatrix μ)
        (-expRepMatrix μ *ᵥ (fun _ ↦ 1)) = expMeasure μ := by
  rw [matrixExpMeasure_def, TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  rw [matrixExpDensity_of_pos _ _ _ hx0, exponentialPDF_of_nonneg hx0.le]; congr 1
  have hexp : NormedSpace.exp (x • expRepMatrix μ) =
      Real.exp (-μ * x) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [expRepMatrix_eq_smul_one, smul_smul, mul_comm x (-μ), exp_smul_one_real]
  rw [hexp]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, expRepAlpha_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.neg_apply, expRepMatrix_apply, smul_eq_mul]
  ring_nf
/-- For `μ > 0` and `θ ≥ 0`, the Laplace–Stieltjes transform of the order-1 exponential
representation equals `μ / (θ + μ)`. -/
theorem matrixExpLST_expRep {μ : ℝ} (hμ : 0 < μ) {θ : ℝ} (hθ : 0 ≤ θ) :
    matrixExpLST expRepAlpha (expRepMatrix μ) (-expRepMatrix μ *ᵥ (fun _ ↦ 1)) θ =
      μ / (θ + μ) := by
  have hne : θ + μ ≠ 0 := by linarith
  have hsub : θ • (1 : Matrix (Fin 1) (Fin 1) ℝ) - expRepMatrix μ =
      (θ + μ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [sub_neg_eq_add]
  have hinv : ((θ + μ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (θ + μ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [matrixExpLST_apply, hsub, hinv]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, expRepAlpha_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.neg_apply, expRepMatrix_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Initial vector `α₃ = (5 / 6, -1 / 12, 1 / 4)` on `Fin 3` for the standardized cosine-squared
matrix-exponential distribution (note `α₃ 1 < 0`). -/
noncomputable def cosineSqAlpha : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then 5 / 6 else if i = 1 then -1 / 12 else 1 / 4
theorem cosineSqAlpha_def :
    cosineSqAlpha = fun i : Fin 3 ↦
      if i = 0 then 5 / 6 else if i = 1 then -1 / 12 else 1 / 4 := by rfl
@[simp, grind =]
theorem cosineSqAlpha_apply (i : Fin 3) :
    cosineSqAlpha i = if i = 0 then 5 / 6 else if i = 1 then -1 / 12 else 1 / 4 := by rfl
/-- Order-3 Hurwitz-stable damped-oscillator matrix `T₃` on `Fin 3` with spectrum
`{-1, -1 + 2i, -1 - 2i}` generating the density `(5 / 3) * e ^ (-x) * cos² x`. -/
def cosineSqMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -1
    else if i = 1 ∧ j = 2 then 2
    else if i = 2 ∧ j = 1 then -2
    else 0
theorem cosineSqMatrix_def :
    cosineSqMatrix = Matrix.of fun i j : Fin 3 ↦
      if i = j then -1
      else if i = 1 ∧ j = 2 then 2
      else if i = 2 ∧ j = 1 then -2
      else 0 := by rfl
@[simp, grind =]
theorem cosineSqMatrix_apply (i j : Fin 3) :
    cosineSqMatrix i j =
      if i = j then -1
      else if i = 1 ∧ j = 2 then 2
      else if i = 2 ∧ j = 1 then -2
      else 0 := by rfl
/-- `cosineSqMatrix` is Hurwitz stable (verified via the `3 × 3` Routh–Hurwitz criterion:
`trace = -3 < 0`, `principalMinorSum 2 = 7 > 0`, `det = -5 < 0`, and `-21 < -5`). -/
theorem isHurwitzStable_cosineSqMatrix : cosineSqMatrix.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_three_iff_entries]
  have htr : cosineSqMatrix.trace = -3 := by simp [Matrix.trace]
  have hdet : cosineSqMatrix.det = -5 := by rw [Matrix.det_fin_three]; simp; norm_num
  rw [htr, hdet]; simp; norm_num
private lemma exp_smul_mulVec_eq_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {y : ℝ → ι → ℝ}
    (hy : ∀ (i : ι) (s : ℝ), HasDerivAt (fun r ↦ y r i) ((A *ᵥ y s) i) s) (x : ℝ) :
    NormedSpace.exp (x • A) *ᵥ y 0 = y x := by
  let instNormedAlg : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let g : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ y s
  have hg_deriv : ∀ (i : ι) (s : ℝ), HasDerivAt (fun r ↦ g r i) 0 s := fun i s ↦ by
    have hexp_neg : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
        (-(NormedSpace.exp ((-s) • A) * A)) s := by
      have hfn : (fun r : ℝ ↦ NormedSpace.exp ((-r) • A)) =
          fun r : ℝ ↦ NormedSpace.exp (r • (-A)) := funext fun r ↦ by rw [neg_smul, smul_neg]
      rw [hfn]
      refine (hasDerivAt_exp_smul_const (-A) s).congr_deriv ?_
      rw [smul_neg, ← neg_smul, Matrix.mul_neg]
    have hsum : HasDerivAt (fun r ↦ ∑ j : ι, NormedSpace.exp ((-r) • A) i j * y r j)
        (∑ j : ι, (-(NormedSpace.exp ((-s) • A) * A) i j * y s j +
          NormedSpace.exp ((-s) • A) i j * (A *ᵥ y s) j)) s := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      let Lij : Matrix ι ι ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
      have hij := HasFDerivAt.comp_hasDerivAt s Lij.hasFDerivAt hexp_neg
      exact (hij.mul (hy j s)).congr_deriv (by simp [Lij])
    refine hsum.congr_deriv ?_
    have hcancel := congr_fun (Matrix.mulVec_mulVec (y s) (NormedSpace.exp ((-s) • A)) A).symm i
    simp only [Matrix.mulVec, dotProduct] at hcancel ⊢; rw [Finset.sum_add_distrib]
    have hneg_sum : (∑ j : ι, -(NormedSpace.exp ((-s) • A) * A) i j * y s j) =
        -∑ j : ι, (NormedSpace.exp ((-s) • A) * A) i j * y s j := by
      simp [neg_mul, Finset.sum_neg_distrib]
    rw [hneg_sum, ← hcancel, neg_add_cancel]
  have hg_const : g x = g 0 := by
    ext i
    exact is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv i s).differentiableAt)
      (fun s ↦ (hg_deriv i s).deriv) x 0
  have hg0 : g 0 = y 0 := by simp [g]
  rw [← hg0, ← hg_const]; dsimp [g]
  have hcomm : Commute (x • A) ((-x) • A) := ((Commute.refl A).smul_left x).smul_right (-x)
  rw [Matrix.mulVec_mulVec, ← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_neg_cancel,
    zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
private lemma cosineSq_trajectory (x : ℝ) :
    cosineSqAlpha ⬝ᵥ (NormedSpace.exp (x • cosineSqMatrix) *ᵥ (-cosineSqMatrix *ᵥ (fun _ ↦ 1))) =
      (5 / 3 : ℝ) * Real.exp (-x) * Real.cos x ^ 2 := by
  let y : ℝ → Fin 3 → ℝ := fun s i ↦
    if i = 0 then Real.exp (-s)
    else if i = 1 then Real.exp (-s) * (-Real.cos (2 * s) + 3 * Real.sin (2 * s))
    else Real.exp (-s) * (Real.sin (2 * s) + 3 * Real.cos (2 * s))
  have hy0 : y 0 = -cosineSqMatrix *ᵥ (fun _ ↦ 1) := by
    ext i; fin_cases i <;> simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hy_deriv : ∀ (i : Fin 3) (s : ℝ), HasDerivAt (fun r ↦ y r i)
      ((cosineSqMatrix *ᵥ y s) i) s := fun i s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s :=
      ((hasDerivAt_id s).fun_neg.exp).congr_deriv (by simp)
    have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s :=
      ((hasDerivAt_id s).const_mul 2).congr_deriv (mul_one 2)
    have hcos : HasDerivAt (fun r ↦ Real.cos (2 * r)) (-Real.sin (2 * s) * 2) s := h2.cos
    have hsin : HasDerivAt (fun r ↦ Real.sin (2 * r)) (Real.cos (2 * s) * 2) s := h2.sin
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · have hfn : (fun r ↦ y r 0) = fun r ↦ Real.exp (-r) := funext fun r ↦ by simp [y]
      rw [hfn]
      exact hexp.congr_deriv (by simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    · have hfn : (fun r ↦ y r 1) =
          fun r ↦ Real.exp (-r) * (-Real.cos (2 * r) + 3 * Real.sin (2 * r)) :=
        funext fun r ↦ by simp [y]
      rw [hfn]
      refine (hexp.mul (hcos.fun_neg.fun_add (hsin.const_mul 3))).congr_deriv ?_
      simp only [y, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cosineSqMatrix_apply,
        Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq, and_self, and_false]; ring
    · have hfn : (fun r ↦ y r 2) =
          fun r ↦ Real.exp (-r) * (Real.sin (2 * r) + 3 * Real.cos (2 * r)) :=
        funext fun r ↦ by simp [y]
      rw [hfn]
      refine (hexp.mul (hsin.fun_add (hcos.const_mul 3))).congr_deriv ?_
      simp only [y, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cosineSqMatrix_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, and_self, and_false]; ring
  rw [← hy0, exp_smul_mulVec_eq_of_hasDerivAt hy_deriv x]
  simp only [dotProduct, Fin.sum_univ_three, cosineSqAlpha_apply, y, Fin.isValue, ↓reduceIte,
    one_ne_zero, Fin.reduceEq]
  rw [Real.cos_two_mul]; ring
/-- Explicit closed-form density `(5 / 3) * e ^ (-x) * cos² x` for `(cosineSqAlpha, cosineSqMatrix)`
on `(0, ∞)`. -/
theorem matrixExpDensity_cosineSq_of_pos {x : ℝ} (hx : 0 < x) :
    matrixExpDensity cosineSqAlpha cosineSqMatrix (-cosineSqMatrix *ᵥ (fun _ ↦ 1)) x =
      (5 / 3 : ℝ) * Real.exp (-x) * Real.cos x ^ 2 := by
  rw [matrixExpDensity_of_pos _ _ _ hx, cosineSq_trajectory]
/-- At the interior point `x = π / 2 > 0`, the density of `(cosineSqAlpha, cosineSqMatrix)`
vanishes. -/
theorem matrixExpDensity_cosineSq_pi_div_two :
    matrixExpDensity cosineSqAlpha cosineSqMatrix (-cosineSqMatrix *ᵥ (fun _ ↦ 1))
        (Real.pi / 2) = 0 := by
  rw [matrixExpDensity_cosineSq_of_pos (div_pos Real.pi_pos two_pos), Real.cos_pi_div_two]; ring
/-- `(cosineSqAlpha, cosineSqMatrix)` is a standardized matrix-exponential representation on
`Fin 3`. -/
theorem isStandardizedMatrixExponentialRep_cosineSq :
    IsStandardizedMatrixExponentialRep cosineSqAlpha cosineSqMatrix := by
  refine ⟨isHurwitzStable_cosineSqMatrix, ?_, fun x _ ↦ ?_⟩
  · simp only [dotProduct, Fin.sum_univ_three, cosineSqAlpha_apply]; norm_num
  · rw [cosineSq_trajectory]; positivity
/-- `(cosineSqAlpha, cosineSqMatrix, -cosineSqMatrix *ᵥ 1)` is a matrix-exponential
representation on `Fin 3`. -/
theorem isMatrixExponentialRep_cosineSq :
    IsMatrixExponentialRep cosineSqAlpha cosineSqMatrix (-cosineSqMatrix *ᵥ (fun _ ↦ 1)) :=
  isStandardizedMatrixExponentialRep_cosineSq.isMatrixExponentialRep

/-- **Strict inclusion `ME ⊋ PH` (density form)**: across all finite state types `κ`, no
phase-type representation `(β, S)` has the same density as the order-3 standardized
matrix-exponential representation `(cosineSqAlpha, cosineSqMatrix)`. -/
theorem not_exists_isPhaseTypeRep_eq_density_cosineSq (κ : Type*) [Fintype κ] [DecidableEq κ] :
    ¬ ∃ (β : κ → ℝ) (S : Matrix κ κ ℝ),
      IsPhaseTypeRep β S ∧
        matrixExpDensity β S (-S *ᵥ (fun _ ↦ 1)) =
          matrixExpDensity cosineSqAlpha cosineSqMatrix (-cosineSqMatrix *ᵥ (fun _ ↦ 1)) := by
  rintro ⟨β, S, hPH, heq⟩
  have hpos := hPH.density_pos_of_pos (div_pos Real.pi_pos two_pos)
  rw [congr_fun heq (Real.pi / 2), matrixExpDensity_cosineSq_pi_div_two] at hpos
  exact lt_irrefl 0 hpos

/-- **Strict inclusion `ME ⊋ PH` (measure form)**: across all finite state types `κ`, no
phase-type representation `(β, S)` generates the Borel probability measure
`matrixExpMeasure cosineSqAlpha cosineSqMatrix (-cosineSqMatrix *ᵥ 1)`. -/
theorem not_exists_isPhaseTypeRep_eq_measure_cosineSq (κ : Type*) [Fintype κ] [DecidableEq κ] :
    ¬ ∃ (β : κ → ℝ) (S : Matrix κ κ ℝ),
      IsPhaseTypeRep β S ∧
        matrixExpMeasure β S (-S *ᵥ (fun _ ↦ 1)) =
          matrixExpMeasure cosineSqAlpha cosineSqMatrix (-cosineSqMatrix *ᵥ (fun _ ↦ 1)) := by
  rintro ⟨β, S, hPH, hmeas⟩
  let x₀ : ℝ := Real.pi / 2
  have hx₀ : 0 < x₀ := div_pos Real.pi_pos two_pos
  let f : ℝ → ℝ := matrixExpDensity β S (-S *ᵥ (fun _ ↦ 1))
  let g : ℝ → ℝ :=
    matrixExpDensity cosineSqAlpha cosineSqMatrix (-cosineSqMatrix *ᵥ (fun _ ↦ 1))
  have hfx₀ : 0 < f x₀ := hPH.density_pos_of_pos hx₀
  have hgx₀ : g x₀ = 0 := matrixExpDensity_cosineSq_pi_div_two
  let c : ℝ := f x₀ / 4
  have hc : 0 < c := by dsimp [c]; linarith
  have hf_cont : ContinuousAt f x₀ :=
    (continuousOn_matrixExpDensity_Ioi β S _).continuousAt (Ioi_mem_nhds hx₀)
  have hg_cont : ContinuousAt g x₀ :=
    (continuousOn_matrixExpDensity_Ioi cosineSqAlpha cosineSqMatrix _).continuousAt
      (Ioi_mem_nhds hx₀)
  have hev_f : ∀ᶠ x in 𝓝 x₀, 2 * c ≤ f x :=
    hf_cont.eventually (Ici_mem_nhds (by dsimp [c]; linarith))
  have hev_g : ∀ᶠ x in 𝓝 x₀, g x ≤ c :=
    hg_cont.eventually (Iic_mem_nhds (by rw [hgx₀]; exact hc))
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ Ioi (0 : ℝ) ∧ 2 * c ≤ f x ∧ g x ≤ c :=
    Filter.inter_mem (Ioi_mem_nhds hx₀) (Filter.inter_mem hev_f hev_g)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let U : Set ℝ := Ioo (x₀ - δ) (x₀ + δ)
  have hU_mem : ∀ x ∈ U, x ∈ Metric.ball x₀ δ := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hU_sub : U ⊆ Ioi (0 : ℝ) := fun x hx ↦ (hball x (hU_mem x hx)).1
  have hvolU : volume U = ENNReal.ofReal (2 * δ) := by rw [Real.volume_Ioo]; congr 1; ring
  have hlow : ENNReal.ofReal (2 * c) * ENNReal.ofReal (2 * δ) ≤
      matrixExpMeasure β S (-S *ᵥ (fun _ ↦ 1)) U := by
    rw [matrixExpMeasure_def, withDensity_apply _ measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hU_sub, ← hvolU,
      ← setLIntegral_const]
    exact setLIntegral_mono (measurable_matrixExpDensity _ _ _).ennreal_ofReal fun x hx ↦
      ENNReal.ofReal_le_ofReal (hball x (hU_mem x hx)).2.1
  have hupp : matrixExpMeasure cosineSqAlpha cosineSqMatrix (-cosineSqMatrix *ᵥ (fun _ ↦ 1)) U ≤
      ENNReal.ofReal c * ENNReal.ofReal (2 * δ) := by
    rw [matrixExpMeasure_def, withDensity_apply _ measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hU_sub, ← hvolU,
      ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun x hx ↦
      ENNReal.ofReal_le_ofReal (hball x (hU_mem x hx)).2.2
  rw [hmeas] at hlow
  have hle := hlow.trans hupp
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  nlinarith

/-- **Hurwitz stability necessity**: if `T` is not Hurwitz stable, `(α, T, t)` cannot be a
matrix-exponential representation. -/
theorem not_isMatrixExponentialRep_of_not_hurwitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) {T : Matrix ι ι ℝ} (t : ι → ℝ) (hT : ¬ T.IsHurwitzStable) :
    ¬ IsMatrixExponentialRep α T t := fun h ↦ hT h.1

/-- **Sharpness witness on `Fin 1`**: for `T = 1 : Matrix (Fin 1) (Fin 1) ℝ` and `α = t = 1`, the
expression `α ⬝ᵥ (exp (x • T) *ᵥ t) = e ^ x` is strictly positive on `(0, ∞)`, yet `T` fails
Hurwitz stability, `x ↦ α ⬝ᵥ (exp (x • T) *ᵥ t)` fails to be integrable on `(0, ∞)`, and
`¬ IsMatrixExponentialRep α T t`. -/
theorem not_isMatrixExponentialRep_one_fin_one :
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let T : Matrix (Fin 1) (Fin 1) ℝ := 1
    let t : Fin 1 → ℝ := fun _ ↦ 1
    (∀ x > (0 : ℝ), 0 < α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)) ∧
      ¬ T.IsHurwitzStable ∧
      ¬ IntegrableOn (fun x : ℝ ↦ α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)) (Ioi 0) ∧
      ¬ IsMatrixExponentialRep α T t := by
  dsimp only
  have hval : ∀ x : ℝ,
      (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
          (NormedSpace.exp (x • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (fun _ ↦ 1)) =
        Real.exp x := fun x ↦ by
    rw [exp_smul_one_real]; simp [dotProduct, Matrix.mulVec]
  have hnotH : ¬ (1 : Matrix (Fin 1) (Fin 1) ℝ).IsHurwitzStable :=
    Matrix.not_isHurwitzStable_one
  refine ⟨fun x _ ↦ by rw [hval x]; exact Real.exp_pos x, hnotH, ?_,
    not_isMatrixExponentialRep_of_not_hurwitz _ _ hnotH⟩
  intro hint; rw [integrableOn_congr_fun (fun x _ ↦ hval x) measurableSet_Ioi] at hint
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) := by
    refine hint.mono' measurable_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_pos zero_lt_one]; exact Real.one_le_exp (le_of_lt hx)
  rcases (integrableOn_const_iff (C := (1 : ℝ))).mp hconst with h0 | hfin
  · simp at h0
  · simp at hfin

end Witnesses

end ProbabilityTheory
