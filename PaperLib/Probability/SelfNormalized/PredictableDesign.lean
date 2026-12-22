module

public import PaperLib.Probability.Martingale.Concentration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Martingale.QueueDrift
import PaperLib.Probability.Martingale.Transform.Isometry
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Inertia
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Quotient
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Predictable-Design Self-Normalized Martingale Concentration

This module develops the Abbasi-Yadkori–Pál–Szepesvári (2011) self-normalized martingale
concentration inequality for predictable covariates in `EuclideanSpace ℝ ι`:

1. **Design matrix and weighted sum**: `ProbabilityTheory.selfNormDesignMatrix`,
   `ProbabilityTheory.selfNormWeightedSum`, and `ProbabilityTheory.selfNormDesignNormSq`.
2. **Conditional sub-Gaussian noise**: `ProbabilityTheory.IsCondSubgaussian`,
   `of_condExp_eq_zero_of_abs_le`, and `ae_eq_zero_of_sigma_eq_zero`.
3. **Exponential supermartingale, Gaussian mixture, and concentration**:
   `ProbabilityTheory.selfNormExpWeight`, `ProbabilityTheory.selfNormExpMixture`,
   `ProbabilityTheory.supermartingale_selfNormExpWeight`,
   `ProbabilityTheory.supermartingale_selfNormExpMixture`, and anytime-valid, finite-horizon,
   random-time, and fixed-time self-normalized tail bounds.

## Main declarations

- `ProbabilityTheory.selfNormDesignMatrix`, `ProbabilityTheory.selfNormWeightedSum`,
  `ProbabilityTheory.selfNormDesignNormSq`, `ProbabilityTheory.IsCondSubgaussian`,
  `ProbabilityTheory.IsCondSubgaussian.of_condExp_eq_zero_of_abs_le`,
  `ProbabilityTheory.IsCondSubgaussian.ae_eq_zero_of_sigma_eq_zero`.
- `ProbabilityTheory.selfNormExpWeight`, `ProbabilityTheory.selfNormExpMixture`,
  `ProbabilityTheory.supermartingale_selfNormExpWeight`,
  `ProbabilityTheory.supermartingale_selfNormExpMixture`,
  `ProbabilityTheory.measureReal_exists_selfNormDesignNormSq_gt_le`,
  `ProbabilityTheory.measureReal_exists_selfNormDesignNormSq_ge_le`.

## References

* Jiaxuan Zou, Yaozhong Xiong, Yong Liu, *Capabilities and Fundamental Limits of Latent
  Chain-of-Thought*, arXiv:2602.01148 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix MatrixOrder InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Design matrix, weighted sum, and inverse-design quadratic form -/

section DesignMatrix

variable {Ω ι : Type*}

/-- Regularized design matrix
`selfNormDesignMatrix V X n ω = V + ∑ i ∈ Finset.range n, vecMulVec (X i ω).ofLp (X i ω).ofLp`. -/
noncomputable def selfNormDesignMatrix (V : Matrix ι ι ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  V + ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp

/-- Definitional expansion of `selfNormDesignMatrix`. -/
theorem selfNormDesignMatrix_def (V : Matrix ι ι ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (n : ℕ) (ω : Ω) : selfNormDesignMatrix V X n ω =
      V + ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp := rfl

/-- At `n = 0`, `selfNormDesignMatrix V X 0 ω = V`. -/
@[simp, grind =] theorem selfNormDesignMatrix_zero (V : Matrix ι ι ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (ω : Ω) : selfNormDesignMatrix V X 0 ω = V := by
  simp [selfNormDesignMatrix]

/-- Step-by-step update of `selfNormDesignMatrix`. -/
@[simp, grind =] theorem selfNormDesignMatrix_succ (V : Matrix ι ι ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    selfNormDesignMatrix V X (n + 1) ω =
      selfNormDesignMatrix V X n ω + Matrix.vecMulVec (X n ω).ofLp (X n ω).ofLp := by
  simp only [selfNormDesignMatrix, Finset.sum_range_succ, add_assoc]

/-- Noise-weighted covariate sum `selfNormWeightedSum X η n ω = ∑ i < n, η i ω • X i ω`. -/
noncomputable def selfNormWeightedSum (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ ι := ∑ i ∈ Finset.range n, η i ω • X i ω

/-- Definitional expansion of `selfNormWeightedSum`. -/
theorem selfNormWeightedSum_def (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    selfNormWeightedSum X η n ω = ∑ i ∈ Finset.range n, η i ω • X i ω := rfl

/-- At `n = 0`, `selfNormWeightedSum X η 0 ω = 0`. -/
@[simp, grind =] theorem selfNormWeightedSum_zero (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (η : ℕ → Ω → ℝ) (ω : Ω) : selfNormWeightedSum X η 0 ω = 0 := by simp [selfNormWeightedSum]

/-- Step-by-step update of `selfNormWeightedSum`. -/
@[simp, grind =] theorem selfNormWeightedSum_succ (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    selfNormWeightedSum X η (n + 1) ω = selfNormWeightedSum X η n ω + η n ω • X n ω := by
  simp only [selfNormWeightedSum, Finset.sum_range_succ]

private lemma posSemidef_vecMulVec_self_real (a : ι → ℝ) :
    (Matrix.vecMulVec a a).PosSemidef := by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star a

/-- `selfNormDesignMatrix V X n ω` is Hermitian when `V` is Hermitian. -/
theorem selfNormDesignMatrix_isHermitian {V : Matrix ι ι ℝ} (hV : V.IsHermitian)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    (selfNormDesignMatrix V X n ω).IsHermitian :=
  hV.add (Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_vecMulVec_self_real (X i ω).ofLp).isHermitian

/-- `selfNormDesignMatrix V X n ω` is positive semidefinite when `V` is. -/
theorem selfNormDesignMatrix_posSemidef {V : Matrix ι ι ℝ} (hV : V.PosSemidef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    (selfNormDesignMatrix V X n ω).PosSemidef :=
  hV.add (Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_vecMulVec_self_real (X i ω).ofLp)

/-- `selfNormDesignMatrix V X n ω` is positive definite when `V` is. -/
theorem selfNormDesignMatrix_posDef {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    (selfNormDesignMatrix V X n ω).PosDef :=
  hV.add_posSemidef (Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_vecMulVec_self_real (X i ω).ofLp)

private lemma measurable_selfNormDesignMatrix_aux [MeasurableSpace Ω] [Finite ι]
    (V : Matrix ι ι ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ)
    (hX : ∀ i < n, Measurable (X i)) : Measurable (selfNormDesignMatrix V X n) := by
  let _ := Fintype.ofFinite ι; rw [Matrix.measurable_iff]; intro a b
  simp only [selfNormDesignMatrix, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  refine measurable_const.add (Finset.measurable_sum _ fun i hi ↦ ?_)
  have hm := hX i (Finset.mem_range.mp hi)
  exact ((continuous_apply a).measurable.comp ((WithLp.measurable_ofLp 2 (ι → ℝ)).comp hm)).mul
    ((continuous_apply b).measurable.comp ((WithLp.measurable_ofLp 2 (ι → ℝ)).comp hm))

/-- Measurability of `selfNormDesignMatrix V X n` with respect to `m`. -/
theorem measurable_selfNormDesignMatrix [Finite ι] {m : MeasurableSpace Ω}
    (V : Matrix ι ι ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ)
    (hX : ∀ i < n, Measurable[m] (X i)) : Measurable[m] (selfNormDesignMatrix V X n) :=
  @measurable_selfNormDesignMatrix_aux Ω ι m _ V X n hX

/-- If `X` is strongly adapted to `ℱ`, then `selfNormDesignMatrix V X n` is `ℱ n`-measurable. -/
theorem measurable_selfNormDesignMatrix_filtration [Finite ι] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (V : Matrix ι ι ℝ) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    (hX : StronglyAdapted ℱ X) (n : ℕ) : Measurable[ℱ n] (selfNormDesignMatrix V X n) :=
  measurable_selfNormDesignMatrix V X n fun i hi ↦ (hX i).measurable.mono (ℱ.mono hi.le) le_rfl

private lemma measurable_selfNormWeightedSum_aux [MeasurableSpace Ω] [Finite ι]
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ) (n : ℕ)
    (hX : ∀ i < n, Measurable (X i)) (hη : ∀ i < n, Measurable (η i)) :
    Measurable (selfNormWeightedSum X η n) := by
  let _ := Fintype.ofFinite ι
  exact Finset.measurable_sum _ fun i hi ↦
    (hη i (Finset.mem_range.mp hi)).smul (hX i (Finset.mem_range.mp hi))

/-- Measurability of `selfNormWeightedSum X η n` with respect to `m`. -/
theorem measurable_selfNormWeightedSum [Finite ι] {m : MeasurableSpace Ω}
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ) (n : ℕ)
    (hX : ∀ i < n, Measurable[m] (X i)) (hη : ∀ i < n, Measurable[m] (η i)) :
    Measurable[m] (selfNormWeightedSum X η n) :=
  @measurable_selfNormWeightedSum_aux Ω ι m _ X η n hX hη

/-- If `X` is strongly adapted to `ℱ` and each `η i` is `ℱ (i + 1)`-measurable, then
`selfNormWeightedSum X η n` is `ℱ n`-measurable. -/
theorem measurable_selfNormWeightedSum_filtration [Finite ι] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hη : ∀ i, Measurable[ℱ (i + 1)] (η i)) (n : ℕ) :
    Measurable[ℱ n] (selfNormWeightedSum X η n) :=
  measurable_selfNormWeightedSum X η n
    (fun i hi ↦ (hX i).measurable.mono (ℱ.mono hi.le) le_rfl)
    (fun i hi ↦ (hη i).mono (ℱ.mono hi) le_rfl)

/-- Exact trace identity:
`(selfNormDesignMatrix V X n ω).trace = V.trace + ∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2`. -/
theorem selfNormDesignMatrix_trace_eq [Fintype ι] (V : Matrix ι ι ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    (selfNormDesignMatrix V X n ω).trace = V.trace + ∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2 := by
  rw [selfNormDesignMatrix_def, Matrix.trace_add, Matrix.trace_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_vecMulVec, EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

section FiniteDim

variable [Fintype ι] [DecidableEq ι]

/-- Squared inverse-design norm `selfNormDesignNormSq V v = ⟪v, V⁻¹.toEuclideanLin v⟫_ℝ`. -/
noncomputable def selfNormDesignNormSq (V : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  ⟪v, V⁻¹.toEuclideanLin v⟫_ℝ

/-- Definitional expansion of `selfNormDesignNormSq`. -/
theorem selfNormDesignNormSq_def (V : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    selfNormDesignNormSq V v = ⟪v, V⁻¹.toEuclideanLin v⟫_ℝ := rfl

/-- Coordinate dot-product formula for `selfNormDesignNormSq`. -/
theorem selfNormDesignNormSq_eq_dotProduct (V : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    selfNormDesignNormSq V v = v.ofLp ⬝ᵥ V⁻¹ *ᵥ v.ofLp := by
  rw [selfNormDesignNormSq_def, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]

/-- At `v = 0`, `selfNormDesignNormSq V 0 = 0`. -/
@[simp, grind =] theorem selfNormDesignNormSq_zero (V : Matrix ι ι ℝ) :
    selfNormDesignNormSq V 0 = 0 := by simp [selfNormDesignNormSq]

/-- Nonnegativity of `selfNormDesignNormSq V v` for positive-semidefinite `V`. -/
theorem selfNormDesignNormSq_nonneg {V : Matrix ι ι ℝ} (hV : V.PosSemidef)
    (v : EuclideanSpace ℝ ι) : 0 ≤ selfNormDesignNormSq V v := by
  rw [selfNormDesignNormSq_eq_dotProduct]; simpa using hV.inv.dotProduct_mulVec_nonneg v.ofLp

/-- The determinant of `selfNormDesignMatrix V X n ω` is positive when `V.PosDef`. -/
theorem selfNormDesignMatrix_det_pos {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    0 < (selfNormDesignMatrix V X n ω).det := (selfNormDesignMatrix_posDef hV X n ω).det_pos

/-- Determinant monotonicity: `V.det ≤ (selfNormDesignMatrix V X n ω).det` for `V.PosDef`. -/
theorem selfNormDesignMatrix_det_ge {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    V.det ≤ (selfNormDesignMatrix V X n ω).det := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Matrix.det_isEmpty]
  · set S := ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp
    have hS : S.PosSemidef :=
      Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_vecMulVec_self_real (X i ω).ofLp
    have hmink := Matrix.PosSemidef.det_rpow_add_det_rpow_le hV.posSemidef hS
    have hrpow : V.det ^ (Fintype.card ι : ℝ)⁻¹ ≤
        (selfNormDesignMatrix V X n ω).det ^ (Fintype.card ι : ℝ)⁻¹ := by
      change V.det ^ (Fintype.card ι : ℝ)⁻¹ ≤ (V + S).det ^ (Fintype.card ι : ℝ)⁻¹
      linarith [Real.rpow_nonneg hS.det_nonneg (Fintype.card ι : ℝ)⁻¹]
    have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hV.det_pos.le _) hrpow hc.le
    rwa [← Real.rpow_mul hV.det_pos.le, ← Real.rpow_mul (selfNormDesignMatrix_det_pos hV X n ω).le,
      inv_mul_cancel₀ hc.ne', Real.rpow_one, Real.rpow_one] at hpow

/-- Determinant ratio is at least `1` for positive-definite `V`. -/
theorem selfNormDesignMatrix_det_div_ge_one {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    1 ≤ (selfNormDesignMatrix V X n ω).det / V.det :=
  (one_le_div hV.det_pos).mpr (selfNormDesignMatrix_det_ge hV X n ω)

/-- Quadratic-form upper bound for a positive-definite matrix dominating `c * ‖w‖ ^ 2`. -/
theorem selfNormDesignNormSq_le_norm_sq_div {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : ℝ}
    (hc : 0 < c) (hlower : ∀ w : EuclideanSpace ℝ ι, c * ‖w‖ ^ 2 ≤ ⟪w, A.toEuclideanLin w⟫_ℝ)
    (v : EuclideanSpace ℝ ι) : selfNormDesignNormSq A v ≤ ‖v‖ ^ 2 / c := by
  let w : EuclideanSpace ℝ ι := A⁻¹.toEuclideanLin v
  have hAw : A.toEuclideanLin w = v := by
    dsimp only [w]; rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply]
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hA.det_pos.ne' v
  have hcw : c * ‖w‖ ^ 2 ≤ ‖v‖ * ‖w‖ := calc
    c * ‖w‖ ^ 2 ≤ ⟪w, A.toEuclideanLin w⟫_ℝ := hlower w
    _ = ⟪w, v⟫_ℝ := by rw [hAw]
    _ ≤ ‖w‖ * ‖v‖ := real_inner_le_norm w v
    _ = ‖v‖ * ‖w‖ := mul_comm _ _
  have hw_le : ‖w‖ ≤ ‖v‖ / c := by
    rcases (norm_nonneg w).eq_or_lt with hw0 | hw_pos
    · rw [← hw0]; positivity
    · rw [le_div_iff₀ hc, mul_comm]; exact le_of_mul_le_mul_right (by nlinarith) hw_pos
  calc selfNormDesignNormSq A v = ⟪v, w⟫_ℝ := rfl
    _ ≤ ‖v‖ * ‖w‖ := real_inner_le_norm v w
    _ ≤ ‖v‖ * (‖v‖ / c) := mul_le_mul_of_nonneg_left hw_le (norm_nonneg v)
    _ = ‖v‖ ^ 2 / c := by ring

/-- Quadratic-form upper bound on `selfNormDesignMatrix V X n ω` when `V` dominates
`c * ‖w‖ ^ 2`. -/
theorem selfNormDesignNormSq_designMatrix_le {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ w : EuclideanSpace ℝ ι, c * ‖w‖ ^ 2 ≤ ⟪w, V.toEuclideanLin w⟫_ℝ)
    (v : EuclideanSpace ℝ ι) :
    selfNormDesignNormSq (selfNormDesignMatrix V X n ω) v ≤ ‖v‖ ^ 2 / c := by
  refine selfNormDesignNormSq_le_norm_sq_div
    (selfNormDesignMatrix_posDef hV X n ω) hc (fun w ↦ ?_) v
  have hdiff :
      ⟪w, (selfNormDesignMatrix V X n ω).toEuclideanLin w⟫_ℝ - ⟪w, V.toEuclideanLin w⟫_ℝ =
      ⟪w, (∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp).toEuclideanLin w⟫_ℝ := by
    rw [selfNormDesignMatrix_def, map_add, LinearMap.add_apply, inner_add_right]; ring
  have hnn : 0 ≤ ⟪w, (∑ i ∈ Finset.range n,
      Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp).toEuclideanLin w⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    exact (Matrix.posSemidef_sum _ fun i _ ↦
      posSemidef_vecMulVec_self_real (X i ω).ofLp).dotProduct_mulVec_nonneg w.ofLp
  linarith [hlower w]

/-- If `c • 1 ≤ A` in the Loewner order with `0 < c`, then
`selfNormDesignNormSq A v ≤ ‖v‖ ^ 2 / c`. -/
theorem selfNormDesignNormSq_le_of_smul_one_le {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hAc : c • (1 : Matrix ι ι ℝ) ≤ A) (v : EuclideanSpace ℝ ι) :
    selfNormDesignNormSq A v ≤ ‖v‖ ^ 2 / c := by
  have hdiff_psd := Matrix.le_iff.mp hAc
  have hA_psd : A.PosSemidef := by
    simpa only [sub_add_cancel] using hdiff_psd.add (Matrix.PosSemidef.one.smul hc.le)
  have hlower : ∀ w : EuclideanSpace ℝ ι, c * ‖w‖ ^ 2 ≤ ⟪w, A.toEuclideanLin w⟫_ℝ := fun w ↦ by
    have h0 : 0 ≤ w.ofLp ⬝ᵥ (A - c • (1 : Matrix ι ι ℝ)) *ᵥ w.ofLp := by
      simpa using hdiff_psd.dotProduct_mulVec_nonneg w.ofLp
    have hdot : w.ofLp ⬝ᵥ (A - c • (1 : Matrix ι ι ℝ)) *ᵥ w.ofLp =
        ⟪w, A.toEuclideanLin w⟫_ℝ - c * ‖w‖ ^ 2 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
        EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    linarith
  have hA_pd : A.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hA_psd.isHermitian fun x hx ↦ by
    have hwx : (0 : ℝ) < ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [sq_pos_iff, norm_ne_zero_iff]
      intro h0; exact hx (funext fun i ↦ by simpa using congr_fun (congrArg WithLp.ofLp h0) i)
    have hxw := hlower (WithLp.toLp 2 x)
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM] at hxw
    simpa [star_trivial] using lt_of_lt_of_le (mul_pos hc hwx) hxw
  exact selfNormDesignNormSq_le_norm_sq_div hA_pd hc hlower v

private lemma measurable_selfNormDesignNormSq_comp [m : MeasurableSpace Ω]
    {A : Ω → Matrix ι ι ℝ} {v : Ω → EuclideanSpace ℝ ι} (hA : Measurable A) (hv : Measurable v) :
    Measurable fun ω ↦ selfNormDesignNormSq (A ω) (v ω) := by
  have heq : (fun ω ↦ selfNormDesignNormSq (A ω) (v ω)) =
      fun ω ↦ ∑ i : ι, (v ω).ofLp i * ∑ j : ι, (A ω)⁻¹ i j * (v ω).ofLp j := by
    ext ω; rw [selfNormDesignNormSq_eq_dotProduct]; simp [Matrix.mulVec, dotProduct]
  rw [heq]; refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hv' := (WithLp.measurable_ofLp 2 (ι → ℝ)).comp hv
  exact ((continuous_apply i).measurable.comp hv').mul (Finset.measurable_sum _ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp (TauCeti.measurable_matrix_inv.comp hA)).mul
      ((continuous_apply j).measurable.comp hv'))

/-- Joint measurability of `(A, v) ↦ selfNormDesignNormSq A v`. -/
@[fun_prop] theorem measurable_selfNormDesignNormSq :
    Measurable (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ selfNormDesignNormSq p.1 p.2) :=
  measurable_selfNormDesignNormSq_comp measurable_fst measurable_snd

/-- Measurability of `ω ↦ selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
(selfNormWeightedSum X η n ω)` with respect to `ℱ n`. -/
theorem measurable_selfNormDesignNormSq_filtration {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (V : Matrix ι ι ℝ) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X) (hη : ∀ i, Measurable[ℱ (i + 1)] (η i))
    (n : ℕ) : Measurable[ℱ n] (fun ω ↦
      selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (selfNormWeightedSum X η n ω)) :=
  measurable_selfNormDesignNormSq_comp (m := ℱ n)
    (measurable_selfNormDesignMatrix_filtration ℱ V hX n)
    (measurable_selfNormWeightedSum_filtration ℱ hX hη n)

end FiniteDim

end DesignMatrix

/-! ### 2. Conditional sub-Gaussian noise predicate -/

section CondSubgaussian

/-- A real noise sequence `η : ℕ → Ω → ℝ` is **conditionally `σ`-sub-Gaussian** with respect to
`(ℱ, P)` if each `η i` is `ℱ (i + 1)`-measurable and for every `r : ℝ`, `exp (r * η i)` is
`P`-integrable with `P[exp (r * η i) | ℱ i] ≤ᵐ[P] exp (r ^ 2 * σ ^ 2 / 2)`. -/
def IsCondSubgaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (η : ℕ → Ω → ℝ) (σ : ℝ) : Prop :=
  ∀ i : ℕ, Measurable[ℱ (i + 1)] (η i) ∧
    ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * η i ω)) P ∧
      P[fun ω ↦ Real.exp (r * η i ω) | ℱ i] ≤ᵐ[P] fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2)

/-- Definitional expansion of `IsCondSubgaussian`. -/
theorem isCondSubgaussian_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) (η : ℕ → Ω → ℝ) (σ : ℝ) : IsCondSubgaussian ℱ P η σ =
      (∀ i : ℕ, Measurable[ℱ (i + 1)] (η i) ∧
        ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * η i ω)) P ∧
          P[fun ω ↦ Real.exp (r * η i ω) | ℱ i] ≤ᵐ[P] fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2)) := rfl

/-- Logical equivalence characterizing `IsCondSubgaussian`. -/
@[simp, grind =] theorem isCondSubgaussian_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {η : ℕ → Ω → ℝ} {σ : ℝ} :
    IsCondSubgaussian ℱ P η σ ↔
      ∀ i : ℕ, Measurable[ℱ (i + 1)] (η i) ∧
        ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * η i ω)) P ∧
          P[fun ω ↦ Real.exp (r * η i ω) | ℱ i] ≤ᵐ[P] fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2) :=
  Iff.rfl

namespace IsCondSubgaussian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  {η : ℕ → Ω → ℝ} {σ : ℝ}

/-- Stepwise `ℱ (i + 1)`-measurability of a conditionally sub-Gaussian sequence. -/
theorem measurable (h : IsCondSubgaussian ℱ P η σ) (i : ℕ) : Measurable[ℱ (i + 1)] (η i) := (h i).1

/-- Exponential moment integrability for a conditionally sub-Gaussian sequence. -/
theorem integrable_exp_mul (h : IsCondSubgaussian ℱ P η σ) (i : ℕ) (r : ℝ) :
    Integrable (fun ω ↦ Real.exp (r * η i ω)) P := ((h i).2 r).1

/-- Conditional MGF bound for a conditionally sub-Gaussian sequence. -/
theorem condExp_exp_mul_le (h : IsCondSubgaussian ℱ P η σ) (i : ℕ) (r : ℝ) :
    P[fun ω ↦ Real.exp (r * η i ω) | ℱ i] ≤ᵐ[P] fun _ ↦ Real.exp (r ^ 2 * σ ^ 2 / 2) :=
  ((h i).2 r).2

/-- **Conditional Hoeffding criterion**: an `ℱ (i + 1)`-measurable sequence `η` on a probability
space satisfying `|η i| ≤ σ` a.e. and `P[η i | ℱ i] =ᵐ[P] 0` is conditionally `σ`-sub-Gaussian. -/
theorem of_condExp_eq_zero_of_abs_le [IsProbabilityMeasure P]
    (hmeas : ∀ i, Measurable[ℱ (i + 1)] (η i))
    (hbound : ∀ i, ∀ᵐ ω ∂P, |η i ω| ≤ σ) (hmean : ∀ i, P[η i | ℱ i] =ᵐ[P] 0) :
    IsCondSubgaussian ℱ P η σ := by
  have hσ : 0 ≤ σ := by obtain ⟨ω, hω⟩ := (hbound 0).exists; exact (abs_nonneg _).trans hω
  intro i; have hη_meas := (hmeas i).mono (ℱ.le (i + 1)) le_rfl
  have hη_int := Integrable.of_bound hη_meas.aestronglyMeasurable σ (hbound i)
  refine ⟨hmeas i, fun r ↦ ⟨?_, ?_⟩⟩
  · refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp (hη_meas.const_mul r)).aestronglyMeasurable
      (Real.exp (|r| * σ)) ?_
    filter_upwards [hbound i] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (le_abs_self _).trans <| by
      simpa only [abs_mul] using mul_le_mul_of_nonneg_left hω (abs_nonneg r)
  · exact ProbabilityTheory.condExp_exp_mul_le_of_abs_le (ℱ.le i) hσ hη_int (hbound i) (hmean i) r

/-- **Zero-variance vanishing**: if `η` is conditionally `0`-sub-Gaussian on a probability space,
then `η i =ᵐ[P] 0` for every `i`. -/
theorem ae_eq_zero_of_sigma_eq_zero [IsProbabilityMeasure P]
    (h : IsCondSubgaussian ℱ P η 0) (i : ℕ) : η i =ᵐ[P] 0 := by
  have hbd (r : ℝ) : ∫ ω, Real.exp (r * η i ω) ∂P ≤ 1 := by
    calc ∫ ω, Real.exp (r * η i ω) ∂P
      _ = ∫ ω, P[fun ω' ↦ Real.exp (r * η i ω') | ℱ i] ω ∂P := (integral_condExp (ℱ.le i)).symm
      _ ≤ ∫ _ : Ω, Real.exp (r ^ 2 * 0 ^ 2 / 2) ∂P :=
          integral_mono_ae integrable_condExp (integrable_const _) (h.condExp_exp_mul_le i r)
      _ = 1 := by simp
  have hp_int : Integrable (fun ω ↦ Real.exp (η i ω)) P := by simpa using h.integrable_exp_mul i 1
  have hm_int : Integrable (fun ω ↦ Real.exp (-η i ω)) P := by
    simpa using h.integrable_exp_mul i (-1)
  let g : Ω → ℝ := fun ω ↦ (Real.exp (η i ω) + Real.exp (-η i ω)) / 2
  have hg_int : Integrable g P := (hp_int.add hm_int).div_const 2
  let f : Ω → ℝ := fun ω ↦ g ω - 1
  have hf_sq (ω : Ω) : f ω = (Real.exp (η i ω / 2) - Real.exp (-(η i ω / 2))) ^ 2 / 2 := by
    have h1 : Real.exp (η i ω / 2) * Real.exp (η i ω / 2) = Real.exp (η i ω) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(η i ω / 2)) * Real.exp (-(η i ω / 2)) = Real.exp (-η i ω) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (η i ω / 2) * Real.exp (-(η i ω / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    dsimp only [f, g]; linear_combination -(h1 + h2 - 2 * h3) / 2
  have hf_nonneg : 0 ≤ f := fun ω ↦ by rw [hf_sq]; positivity
  have hf_le : ∫ ω, f ω ∂P ≤ 0 := by
    have hsub := integral_sub hg_int (integrable_const (1 : ℝ))
    have hdiv : ∫ ω, g ω ∂P = (∫ ω, (Real.exp (η i ω) + Real.exp (-η i ω)) ∂P) / 2 :=
      integral_div 2 _
    have hadd : ∫ ω, (Real.exp (η i ω) + Real.exp (-η i ω)) ∂P =
        (∫ ω, Real.exp (η i ω) ∂P) + ∫ ω, Real.exp (-η i ω) ∂P := integral_add hp_int hm_int
    have h1c : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
    change ∫ ω, (g ω - 1) ∂P ≤ 0; rw [hsub, hdiv, hadd, h1c]
    linarith [show ∫ ω, Real.exp (η i ω) ∂P ≤ 1 from by simpa using hbd 1,
      show ∫ ω, Real.exp (-η i ω) ∂P ≤ 1 from by simpa using hbd (-1)]
  have hf_ae : f =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg hf_nonneg (hg_int.sub (integrable_const 1))).mp
      (le_antisymm hf_le (integral_nonneg hf_nonneg))
  filter_upwards [hf_ae] with ω hω
  rw [hf_sq ω] at hω; simp only [Pi.zero_apply] at hω ⊢
  have hdiff : Real.exp (η i ω / 2) - Real.exp (-(η i ω / 2)) = 0 := by
    nlinarith [sq_nonneg (Real.exp (η i ω / 2) - Real.exp (-(η i ω / 2)))]
  linarith [Real.exp_injective (sub_eq_zero.mp hdiff)]

end IsCondSubgaussian

end CondSubgaussian

/-! ### 3. Exponential-weight supermartingale and method of mixtures -/

section ExpWeightAndMixture

variable {Ω ι : Type*} [Fintype ι]

/-- Exponential supermartingale weight
`selfNormExpWeight X η σ n z ω = exp (⟪z, S_n(ω)⟫ - σ ^ 2 * (∑ i < n, ⟪z, X_i(ω)⟫ ^ 2) / 2)`. -/
noncomputable def selfNormExpWeight (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (σ : ℝ) (n : ℕ) (z : EuclideanSpace ℝ ι) (ω : Ω) : ℝ :=
  Real.exp (⟪z, selfNormWeightedSum X η n ω⟫_ℝ -
    σ ^ 2 * (∑ i ∈ Finset.range n, ⟪z, X i ω⟫_ℝ ^ 2) / 2)

/-- Definitional expansion of `selfNormExpWeight`. -/
theorem selfNormExpWeight_def (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (σ : ℝ) (n : ℕ) (z : EuclideanSpace ℝ ι) (ω : Ω) :
    selfNormExpWeight X η σ n z ω = Real.exp (⟪z, selfNormWeightedSum X η n ω⟫_ℝ -
      σ ^ 2 * (∑ i ∈ Finset.range n, ⟪z, X i ω⟫_ℝ ^ 2) / 2) := rfl

/-- At `n = 0`, `selfNormExpWeight X η σ 0 z ω = 1`. -/
@[simp, grind =] theorem selfNormExpWeight_zero (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (η : ℕ → Ω → ℝ) (σ : ℝ) (z : EuclideanSpace ℝ ι) (ω : Ω) :
    selfNormExpWeight X η σ 0 z ω = 1 := by simp [selfNormExpWeight]

/-- Multiplicative step identity for `selfNormExpWeight`. -/
theorem selfNormExpWeight_succ (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (σ : ℝ) (n : ℕ) (z : EuclideanSpace ℝ ι) (ω : Ω) :
    selfNormExpWeight X η σ (n + 1) z ω = selfNormExpWeight X η σ n z ω *
      Real.exp (⟪z, X n ω⟫_ℝ * η n ω - σ ^ 2 * ⟪z, X n ω⟫_ℝ ^ 2 / 2) := by
  simp only [selfNormExpWeight_def, selfNormWeightedSum_succ, Finset.sum_range_succ,
    inner_add_right, real_inner_smul_right, ← Real.exp_add]; congr 1; ring

/-- `selfNormExpWeight` is everywhere strictly positive. -/
theorem selfNormExpWeight_pos (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (σ : ℝ) (n : ℕ) (z : EuclideanSpace ℝ ι) (ω : Ω) :
    0 < selfNormExpWeight X η σ n z ω := Real.exp_pos _

/-- `selfNormExpWeight` is everywhere nonnegative. -/
theorem selfNormExpWeight_nonneg (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ)
    (σ : ℝ) (n : ℕ) (z : EuclideanSpace ℝ ι) (ω : Ω) :
    0 ≤ selfNormExpWeight X η σ n z ω := (selfNormExpWeight_pos X η σ n z ω).le

private lemma measurable_inner_const [MeasurableSpace Ω] (z : EuclideanSpace ℝ ι)
    {g : Ω → EuclideanSpace ℝ ι} (hg : Measurable g) : Measurable fun ω ↦ ⟪z, g ω⟫_ℝ :=
  (innerSL ℝ z).continuous.measurable.comp hg

private lemma measurable_selfNormExpWeight_aux [MeasurableSpace Ω]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ} {n : ℕ}
    (hX : ∀ i < n, Measurable (X i)) (hS : Measurable (selfNormWeightedSum X η n))
    (σ : ℝ) (z : EuclideanSpace ℝ ι) : Measurable (selfNormExpWeight X η σ n z) :=
  ((measurable_inner_const z hS).sub (((Finset.measurable_sum _ fun i hi ↦
    (measurable_inner_const z (hX i (Finset.mem_range.mp hi))).pow_const 2).const_mul
      (σ ^ 2)).div_const 2)).exp

/-- Filtration measurability of `selfNormExpWeight X η σ n z` at time `n`. -/
theorem measurable_selfNormExpWeight_filtration {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hη : ∀ i, Measurable[ℱ (i + 1)] (η i))
    (σ : ℝ) (n : ℕ) (z : EuclideanSpace ℝ ι) : Measurable[ℱ n] (selfNormExpWeight X η σ n z) :=
  @measurable_selfNormExpWeight_aux Ω ι _ (ℱ n) X η n
    (fun i hi ↦ (hX i).measurable.mono (ℱ.mono hi.le) le_rfl)
    (measurable_selfNormWeightedSum_filtration ℱ hX hη n) σ z

/-- Joint measurability of `(z, ω) ↦ selfNormExpWeight X η σ n z ω`. -/
theorem measurable_selfNormExpWeight_uncurry {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hη : ∀ i, Measurable[ℱ (i + 1)] (η i))
    (σ : ℝ) (n : ℕ) : Measurable (Function.uncurry fun z ω ↦ selfNormExpWeight X η σ n z ω) := by
  have hsum := (measurable_selfNormWeightedSum_filtration ℱ hX hη n).mono (ℱ.le n) le_rfl
  have h1 : Measurable fun p : EuclideanSpace ℝ ι × Ω ↦ ⟪p.1, selfNormWeightedSum X η n p.2⟫_ℝ :=
    continuous_inner.measurable.comp (measurable_fst.prodMk (hsum.comp measurable_snd))
  have h2 : Measurable fun p : EuclideanSpace ℝ ι × Ω ↦
      ∑ i ∈ Finset.range n, ⟪p.1, X i p.2⟫_ℝ ^ 2 := Finset.measurable_sum _ fun i _ ↦
    (continuous_inner.measurable.comp (measurable_fst.prodMk
      (((hX i).measurable.mono (ℱ.le i) le_rfl).comp measurable_snd))).pow_const 2
  exact (h1.sub ((h2.const_mul (σ ^ 2)).div_const 2)).exp

private lemma measurable_uncurry_expWeight_scaled {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ}
    (hX : StronglyAdapted ℱ X) (hη : ∀ i, Measurable[ℱ (i + 1)] (η i))
    (σ : ℝ) (n : ℕ) : Measurable (Function.uncurry fun (ω : Ω) (z : EuclideanSpace ℝ ι) ↦
      ENNReal.ofReal (selfNormExpWeight X η σ n (σ⁻¹ • z) ω)) :=
  ((measurable_selfNormExpWeight_uncurry ℱ hX hη σ n).comp
    ((measurable_snd.const_smul σ⁻¹).prodMk measurable_fst)).ennreal_ofReal

private lemma exists_approx_finRange [MeasurableSpace Ω] {Z : Ω → ℝ} (hZ : Measurable Z) :
    ∃ (Zs : ℕ → Ω → ℝ) (Rs : ℕ → Finset ℝ),
      (∀ m ω, Zs m ω ∈ Rs m) ∧ (∀ m, ∀ r ∈ Rs m, MeasurableSet (Zs m ⁻¹' {r})) ∧
      (∀ m, Measurable (Zs m)) ∧ (∀ ω, Tendsto (fun m ↦ Zs m ω) atTop (𝓝 (Z ω))) :=
  let f := SimpleFunc.approxOn Z hZ Set.univ (0 : ℝ) (Set.mem_univ 0)
  ⟨fun k ω ↦ f k ω, fun k ↦ (f k).range, fun k ω ↦ (f k).mem_range_self ω,
    fun k r _ ↦ (f k).measurableSet_fiber r, fun k ↦ (f k).measurable,
    fun ω ↦ SimpleFunc.tendsto_approxOn hZ (Set.mem_univ 0) (by simp)⟩

section CondSubgaussianWeight

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ ι} {η : ℕ → Ω → ℝ} {σ : ℝ}

private lemma integrable_and_integral_le_one_of_lintegral
    {f : Ω → ℝ} (hf_meas : Measurable[mΩ] f) (hf_nn : ∀ ω, 0 ≤ f ω)
    (hlint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ 1) : Integrable f P ∧ ∫ ω, f ω ∂P ≤ 1 := by
  have hint : Integrable f P := ⟨hf_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_eNorm_of_nonneg hf_nn]
    exact hlint.trans_lt ENNReal.one_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn), ENNReal.ofReal_one]
  exact hlint

private lemma supermartingale_of_lintegral_set_succ_le [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℝ} (hM_meas : ∀ n, Measurable[ℱ n] (M n))
    (hM_nn : ∀ n ω, 0 ≤ M n ω) (hM_int : ∀ n, Integrable (M n) P)
    (hstep : ∀ n (s : Set Ω), MeasurableSet[ℱ n] s →
      ∫⁻ ω in s, ENNReal.ofReal (M (n + 1) ω) ∂P ≤ ∫⁻ ω in s, ENNReal.ofReal (M n ω) ∂P) :
    Supermartingale M ℱ P := by
  refine supermartingale_of_setIntegral_succ_le
    (fun n ↦ (hM_meas n).stronglyMeasurable) hM_int fun n s hs ↦ ?_
  have hle := hstep n s hs
  rw [← ofReal_integral_eq_lintegral_ofReal (hM_int (n + 1)).integrableOn
      (ae_of_all _ (hM_nn (n + 1))),
    ← ofReal_integral_eq_lintegral_ofReal (hM_int n).integrableOn
      (ae_of_all _ (hM_nn n))] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (setIntegral_nonneg (ℱ.le n s hs) fun ω _ ↦ hM_nn n ω)).mp hle

private lemma lintegral_exp_const_sub_le [IsProbabilityMeasure P]
    (hη : IsCondSubgaussian ℱ P η σ) (i : ℕ) (r : ℝ)
    {A : Set Ω} (hA : MeasurableSet[ℱ i] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (r * η i ω - σ ^ 2 * r ^ 2 / 2)) ∂P ≤ P A := by
  have hint := hη.integrable_exp_mul i r
  have hset_le : ∫ ω in A, Real.exp (r * η i ω) ∂P ≤
      P.real A * Real.exp (r ^ 2 * σ ^ 2 / 2) := by
    calc ∫ ω in A, Real.exp (r * η i ω) ∂P
      _ = ∫ ω in A, P[fun ω' ↦ Real.exp (r * η i ω') | ℱ i] ω ∂P :=
          (setIntegral_condExp (ℱ.le i) hint hA).symm
      _ ≤ ∫ _ in A, Real.exp (r ^ 2 * σ ^ 2 / 2) ∂P :=
          setIntegral_mono_ae integrable_condExp.integrableOn
            (integrableOn_const (hs := measure_ne_top P A)) (hη.condExp_exp_mul_le i r)
      _ = P.real A * Real.exp (r ^ 2 * σ ^ 2 / 2) := by rw [setIntegral_const, smul_eq_mul]
  have hfun : (fun ω ↦ Real.exp (r * η i ω - σ ^ 2 * r ^ 2 / 2)) =
      fun ω ↦ Real.exp (-(r ^ 2 * σ ^ 2 / 2)) * Real.exp (r * η i ω) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  have hscaled : ∫ ω in A, Real.exp (r * η i ω - σ ^ 2 * r ^ 2 / 2) ∂P ≤ P.real A := by
    rw [hfun, integral_const_mul]
    calc Real.exp (-(r ^ 2 * σ ^ 2 / 2)) * ∫ ω in A, Real.exp (r * η i ω) ∂P
      _ ≤ Real.exp (-(r ^ 2 * σ ^ 2 / 2)) * (P.real A * Real.exp (r ^ 2 * σ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hset_le (Real.exp_pos _).le
      _ = P.real A := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hint_sub : IntegrableOn (fun ω ↦ Real.exp (r * η i ω - σ ^ 2 * r ^ 2 / 2)) A P := by
    rw [IntegrableOn, hfun]; exact (hint.const_mul _).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact (ENNReal.ofReal_le_ofReal hscaled).trans_eq <| by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P A)]

private lemma lintegral_exp_finRange_sub_le [IsProbabilityMeasure P]
    (hη : IsCondSubgaussian ℱ P η σ) (i : ℕ) (Z : Ω → ℝ) (R : Finset ℝ)
    (hR : ∀ ω, Z ω ∈ R) (hZ : ∀ r ∈ R, MeasurableSet[ℱ i] (Z ⁻¹' {r}))
    {A : Set Ω} (hA : MeasurableSet[ℱ i] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Z ω * η i ω - σ ^ 2 * Z ω ^ 2 / 2)) ∂P ≤ P A := by
  classical
  let F : ℝ → Ω → ℝ≥0∞ := fun r ω ↦ ENNReal.ofReal (Real.exp (r * η i ω - σ ^ 2 * r ^ 2 / 2))
  have hpart : A = ⋃ r ∈ R, (A ∩ Z ⁻¹' {r}) := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, exists_prop]
    exact ⟨fun hω ↦ ⟨Z ω, hR ω, hω, rfl⟩, fun ⟨_, _, hω, _⟩ ↦ hω⟩
  have hdisj : Set.PairwiseDisjoint (R : Set ℝ) (fun r ↦ A ∩ Z ⁻¹' {r}) := by
    intro r _ s _ hrs; rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, hωr⟩ ⟨_, hωs⟩; exact hrs ((hωr : Z ω = r).symm.trans hωs)
  have hmeas : ∀ r ∈ R, MeasurableSet[mΩ] (A ∩ Z ⁻¹' {r}) := fun r hr ↦
    ℱ.le i _ (hA.inter (hZ r hr))
  calc ∫⁻ ω in A, F (Z ω) ω ∂P
    _ = ∫⁻ ω in ⋃ r ∈ R, (A ∩ Z ⁻¹' {r}), F (Z ω) ω ∂P := by rw [← hpart]
    _ = ∑ r ∈ R, ∫⁻ ω in A ∩ Z ⁻¹' {r}, F (Z ω) ω ∂P := lintegral_biUnion_finset hdisj hmeas _
    _ = ∑ r ∈ R, ∫⁻ ω in A ∩ Z ⁻¹' {r}, F r ω ∂P :=
        Finset.sum_congr rfl fun r hr ↦ setLIntegral_congr_fun (hmeas r hr)
          fun ω hω ↦ by have : Z ω = r := hω.2; simp [F, this]
    _ ≤ ∑ r ∈ R, P (A ∩ Z ⁻¹' {r}) :=
        Finset.sum_le_sum fun r hr ↦ lintegral_exp_const_sub_le hη i r (hA.inter (hZ r hr))
    _ = P (⋃ r ∈ R, (A ∩ Z ⁻¹' {r})) := (measure_biUnion_finset hdisj hmeas).symm
    _ = P A := by rw [← hpart]

private lemma lintegral_exp_measurable_sub_le [IsProbabilityMeasure P]
    (hη : IsCondSubgaussian ℱ P η σ) (i : ℕ)
    {Z : Ω → ℝ} (hZ : Measurable[ℱ i] Z) {A : Set Ω} (hA : MeasurableSet[ℱ i] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (Z ω * η i ω - σ ^ 2 * Z ω ^ 2 / 2)) ∂P ≤ P A := by
  obtain ⟨Zs, Rs, hmem, hfib, hZm, hten⟩ := @exists_approx_finRange Ω (ℱ i) Z hZ
  let F : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
    ENNReal.ofReal (Real.exp (Zs m ω * η i ω - σ ^ 2 * Zs m ω ^ 2 / 2))
  let Flim : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (Z ω * η i ω - σ ^ 2 * Z ω ^ 2 / 2))
  have hF_meas : ∀ m, Measurable[mΩ] (F m) := fun m ↦ by
    have hZm' : Measurable[mΩ] (Zs m) := (hZm m).mono (ℱ.le i) le_rfl
    have hηm : Measurable[mΩ] (η i) := (hη.measurable i).mono (ℱ.le (i + 1)) le_rfl
    exact ((hZm'.mul hηm).sub
      (((hZm'.pow_const 2).const_mul (σ ^ 2)).div_const 2)).exp.ennreal_ofReal
  have h_tendsto : ∀ ω, Tendsto (fun m ↦ F m ω) atTop (𝓝 (Flim ω)) := fun ω ↦
    ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (t * η i ω - σ ^ 2 * t ^ 2 / 2))).tendsto (Z ω)).comp (hten ω)
  have h_eq : Flim = fun ω ↦ liminf (fun m ↦ F m ω) atTop := by
    ext ω; exact (h_tendsto ω).liminf_eq.symm
  calc ∫⁻ ω in A, Flim ω ∂P
    _ = ∫⁻ ω in A, liminf (fun m ↦ F m ω) atTop ∂P := by rw [h_eq]
    _ ≤ liminf (fun m ↦ ∫⁻ ω in A, F m ω ∂P) atTop := lintegral_liminf_le hF_meas
    _ ≤ liminf (fun _ : ℕ ↦ P A) atTop := Filter.liminf_le_liminf (Eventually.of_forall fun m ↦
        lintegral_exp_finRange_sub_le hη i (Zs m) (Rs m) (hmem m) (hfib m) hA)
    _ = P A := Filter.liminf_const _

private lemma lintegral_mul_exp_measurable_sub_le [IsProbabilityMeasure P]
    (hη : IsCondSubgaussian ℱ P η σ) (i : ℕ)
    {Z : Ω → ℝ} (hZ : Measurable[ℱ i] Z) {W : Ω → ℝ≥0∞} (hW : Measurable[ℱ i] W) :
    ∫⁻ ω, W ω * ENNReal.ofReal (Real.exp (Z ω * η i ω - σ ^ 2 * Z ω ^ 2 / 2)) ∂P ≤
      ∫⁻ ω, W ω ∂P := by
  let F : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (Z ω * η i ω - σ ^ 2 * Z ω ^ 2 / 2))
  have hF_meas : Measurable[mΩ] F :=
    (((hZ.mono (ℱ.le i) le_rfl).mul ((hη.measurable i).mono (ℱ.le (i + 1)) le_rfl)).sub
      ((((hZ.mono (ℱ.le i) le_rfl).pow_const 2).const_mul (σ ^ 2)).div_const 2)).exp.ennreal_ofReal
  refine @Measurable.ennreal_induction Ω (ℱ i)
    (fun U ↦ ∫⁻ ω, U ω * F ω ∂P ≤ ∫⁻ ω, U ω ∂P) ?_ ?_ ?_ W hW
  · intro c s hs; have hsm := ℱ.le i s hs
    have hind : (fun ω ↦ s.indicator (fun _ ↦ c) ω * F ω) = fun ω ↦ c * s.indicator F ω := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    rw [lintegral_indicator_const hsm c]; simp_rw [hind]
    rw [lintegral_const_mul _ (hF_meas.indicator hsm), lintegral_indicator hsm]
    exact mul_le_mul_right (lintegral_exp_measurable_sub_le hη i hZ hs) c
  · intro f g _ hfm _ ihf ihg; have hfm' := hfm.mono (ℱ.le i) le_rfl
    have hadd : (fun ω ↦ (f + g) ω * F ω) = (fun ω ↦ f ω * F ω) + (fun ω ↦ g ω * F ω) := by
      ext ω; simp [add_mul]
    calc ∫⁻ ω, (f + g) ω * F ω ∂P
      _ = ∫⁻ ω, ((fun ω ↦ f ω * F ω) + (fun ω ↦ g ω * F ω)) ω ∂P := by rw [hadd]
      _ = (∫⁻ ω, f ω * F ω ∂P) + ∫⁻ ω, g ω * F ω ∂P := lintegral_add_left (hfm'.fun_mul hF_meas) _
      _ ≤ (∫⁻ ω, f ω ∂P) + ∫⁻ ω, g ω ∂P := add_le_add ihf ihg
      _ = ∫⁻ ω, (f + g) ω ∂P := (lintegral_add_left hfm' g).symm
  · intro f hfm hmono ih
    have hfm' : ∀ m, Measurable[mΩ] (f m) := fun m ↦ (hfm m).mono (ℱ.le i) le_rfl
    have hsup : (fun ω ↦ (⨆ m, f m ω) * F ω) = fun ω ↦ ⨆ m, f m ω * F ω := by
      ext ω; rw [ENNReal.iSup_mul]
    calc ∫⁻ ω, (⨆ m, f m ω) * F ω ∂P
      _ = ∫⁻ ω, ⨆ m, f m ω * F ω ∂P := by rw [hsup]
      _ = ⨆ m, ∫⁻ ω, f m ω * F ω ∂P := lintegral_iSup (fun m ↦ (hfm' m).fun_mul hF_meas)
          (fun a b hab ω ↦ mul_le_mul_left (hmono hab ω) (F ω))
      _ ≤ ⨆ m, ∫⁻ ω, f m ω ∂P := iSup_mono ih
      _ = ∫⁻ ω, ⨆ m, f m ω ∂P := (lintegral_iSup hfm' hmono).symm

/-- Set-wise `ℝ≥0∞` supermartingale inequality for `selfNormExpWeight` from `n` to `n + 1`. -/
theorem lintegral_selfNormExpWeight_set_succ_le [IsProbabilityMeasure P]
    (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (n : ℕ) (z : EuclideanSpace ℝ ι) {s : Set Ω} (hs : MeasurableSet[ℱ n] s) :
    ∫⁻ ω in s, ENNReal.ofReal (selfNormExpWeight X η σ (n + 1) z ω) ∂P ≤
      ∫⁻ ω in s, ENNReal.ofReal (selfNormExpWeight X η σ n z ω) ∂P := by
  have hsm := ℱ.le n s hs
  let W : Ω → ℝ≥0∞ := s.indicator fun ω ↦ ENNReal.ofReal (selfNormExpWeight X η σ n z ω)
  have hW : Measurable[ℱ n] W := (@Measurable.ennreal_ofReal Ω (ℱ n) _
    (measurable_selfNormExpWeight_filtration ℱ hX hη.measurable σ n z)).indicator hs
  have hZ : Measurable[ℱ n] fun ω ↦ ⟪z, X n ω⟫_ℝ :=
    @measurable_inner_const Ω ι _ (ℱ n) z (X n) (hX n).measurable
  have hlhs : ∫⁻ ω in s, ENNReal.ofReal (selfNormExpWeight X η σ (n + 1) z ω) ∂P =
      ∫⁻ ω, W ω *
        ENNReal.ofReal (Real.exp (⟪z, X n ω⟫_ℝ * η n ω - σ ^ 2 * ⟪z, X n ω⟫_ℝ ^ 2 / 2)) ∂P := by
    rw [← lintegral_indicator hsm]; refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ s
    · simp only [W, Set.indicator_of_mem hω, selfNormExpWeight_succ]
      rw [ENNReal.ofReal_mul (selfNormExpWeight_nonneg _ _ _ _ _ _)]
    · simp [W, Set.indicator_of_notMem hω]
  rw [hlhs, ← lintegral_indicator hsm]; exact lintegral_mul_exp_measurable_sub_le hη n hZ hW

/-- `ℝ≥0∞` unit-expectation bound for `selfNormExpWeight`. -/
theorem lintegral_selfNormExpWeight_le_one [IsProbabilityMeasure P]
    (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (n : ℕ) (z : EuclideanSpace ℝ ι) :
    ∫⁻ ω, ENNReal.ofReal (selfNormExpWeight X η σ n z ω) ∂P ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep := lintegral_selfNormExpWeight_set_succ_le hX hη k z MeasurableSet.univ
    simp only [Measure.restrict_univ] at hstep; exact hstep.trans ih

/-- Integrability of `selfNormExpWeight X η σ n z` under `P`. -/
theorem integrable_selfNormExpWeight [IsProbabilityMeasure P]
    (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (n : ℕ) (z : EuclideanSpace ℝ ι) : Integrable (selfNormExpWeight X η σ n z) P :=
  (integrable_and_integral_le_one_of_lintegral
    ((measurable_selfNormExpWeight_filtration ℱ hX hη.measurable σ n z).mono (ℱ.le n) le_rfl)
    (selfNormExpWeight_nonneg X η σ n z) (lintegral_selfNormExpWeight_le_one hX hη n z)).1

/-- Expectation bound `∫ ω, selfNormExpWeight X η σ n z ω ∂P ≤ 1`. -/
theorem integral_selfNormExpWeight_le_one [IsProbabilityMeasure P]
    (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (n : ℕ) (z : EuclideanSpace ℝ ι) : ∫ ω, selfNormExpWeight X η σ n z ω ∂P ≤ 1 :=
  (integrable_and_integral_le_one_of_lintegral
    ((measurable_selfNormExpWeight_filtration ℱ hX hη.measurable σ n z).mono (ℱ.le n) le_rfl)
    (selfNormExpWeight_nonneg X η σ n z) (lintegral_selfNormExpWeight_le_one hX hη n z)).2

/-- For any fixed `z : EuclideanSpace ℝ ι`, `n ↦ selfNormExpWeight X η σ n z` is a
supermartingale with respect to `(ℱ, P)`. -/
theorem supermartingale_selfNormExpWeight [IsProbabilityMeasure P]
    (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (z : EuclideanSpace ℝ ι) : Supermartingale (fun n ω ↦ selfNormExpWeight X η σ n z ω) ℱ P :=
  supermartingale_of_lintegral_set_succ_le
    (fun n ↦ measurable_selfNormExpWeight_filtration ℱ hX hη.measurable σ n z)
    (fun n ω ↦ selfNormExpWeight_nonneg X η σ n z ω)
    (fun n ↦ integrable_selfNormExpWeight hX hη n z)
    (fun n _ hs ↦ lintegral_selfNormExpWeight_set_succ_le hX hη n z hs)

end CondSubgaussianWeight

section GaussianMixture

variable [DecidableEq ι]

private lemma posDef_inv_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) : (A⁻¹)⁻¹ = A := by
  let _ := hA.isUnit.invertible; exact Matrix.inv_inv_of_invertible A

private lemma det_inv_rpow_neg_half {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (A⁻¹).det ^ (-(1 : ℝ) / 2) = Real.sqrt A.det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Real.inv_rpow hA.det_pos.le,
    ← Real.rpow_neg hA.det_pos.le, neg_div, neg_neg, Real.sqrt_eq_rpow]

private lemma measurable_exp_inner_sub_quad (V W : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) :
    Measurable (fun z : EuclideanSpace ℝ ι ↦
      Real.exp (⟪z, b⟫_ℝ - ⟪z, (W - V).toEuclideanLin z⟫_ℝ / 2)) := by
  have h1 : Continuous fun z : EuclideanSpace ℝ ι ↦ ⟪z, b⟫_ℝ := (innerSL ℝ).flip b |>.continuous
  have h2 : Continuous fun z : EuclideanSpace ℝ ι ↦ ⟪z, (W - V).toEuclideanLin z⟫_ℝ := by
    simp_rw [← Matrix.toEuclideanCLM_apply]; exact continuous_inner.comp
      (continuous_id.prodMk (Matrix.toEuclideanCLM (𝕜 := ℝ) (W - V)).continuous)
  exact (Real.continuous_exp.comp (h1.sub (h2.div_const 2))).measurable

/-- Exact Gaussian mixture `ℝ≥0∞`-integral identity for positive-definite `V, W : Matrix ι ι ℝ`. -/
theorem lintegral_exp_inner_sub_quad_multivariateGaussian
    {V W : Matrix ι ι ℝ} (hV : V.PosDef) (hW : W.PosDef) (b : EuclideanSpace ℝ ι) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (⟪z, b⟫_ℝ - ⟪z, (W - V).toEuclideanLin z⟫_ℝ / 2))
        ∂(multivariateGaussian 0 V⁻¹) =
      ENNReal.ofReal (Real.sqrt (V.det / W.det) * Real.exp (selfNormDesignNormSq W b / 2)) := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hV.inv 0,
    lintegral_withDensity_eq_lintegral_mul volume
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 V⁻¹)
      (measurable_exp_inner_sub_quad V W b).ennreal_ofReal]
  let m : EuclideanSpace ℝ ι := W⁻¹.toEuclideanLin b
  have hWm : W.toEuclideanLin m = b := by
    dsimp only [m]; rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply]
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hW.det_pos.ne' b
  have hmWz (z : EuclideanSpace ℝ ι) : ⟪m, W.toEuclideanLin z⟫_ℝ = ⟪z, b⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    have hsymm : m.ofLp ⬝ᵥ W *ᵥ z.ofLp = z.ofLp ⬝ᵥ W *ᵥ m.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        show Wᵀ = W from by simpa using hW.isHermitian.eq, dotProduct_comm]
    rw [hsymm, ← Matrix.inner_toEuclideanCLM, Matrix.toEuclideanCLM_apply, hWm, real_inner_comm]
  have hmWm : ⟪m, W.toEuclideanLin m⟫_ℝ = selfNormDesignNormSq W b := by
    rw [hWm, real_inner_comm]; rfl
  have hpt (z : EuclideanSpace ℝ ι) :
      TauCeti.Probability.multivariateGaussianPDF 0 V⁻¹ z *
          ENNReal.ofReal (Real.exp (⟪z, b⟫_ℝ - ⟪z, (W - V).toEuclideanLin z⟫_ℝ / 2)) =
        ENNReal.ofReal (Real.sqrt (V.det / W.det) * Real.exp (selfNormDesignNormSq W b / 2)) *
          TauCeti.Probability.multivariateGaussianPDF m W⁻¹ z := by
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDF_def]; dsimp only
    rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [sub_zero, posDef_inv_inv hV, posDef_inv_inv hW, det_inv_rpow_neg_half hV,
      det_inv_rpow_neg_half hW]
    have hV_det : Real.sqrt (V.det / W.det) * Real.sqrt W.det = Real.sqrt V.det := by
      rw [Real.sqrt_div hV.det_pos.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hW.det_pos).ne']
    have hquad_sub : ⟪z, (W - V).toEuclideanLin z⟫_ℝ =
        ⟪z, W.toEuclideanLin z⟫_ℝ - ⟪z, V.toEuclideanLin z⟫_ℝ := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right]
    have hsq : ⟪z - m, W.toEuclideanLin (z - m)⟫_ℝ =
        ⟪z, W.toEuclideanLin z⟫_ℝ - 2 * ⟪z, b⟫_ℝ + selfNormDesignNormSq W b := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hmWm, hWm, hmWz z]; ring
    have hexp : Real.exp (-⟪z, V.toEuclideanLin z⟫_ℝ / 2) *
        Real.exp (⟪z, b⟫_ℝ - ⟪z, (W - V).toEuclideanLin z⟫_ℝ / 2) =
        Real.exp (selfNormDesignNormSq W b / 2) *
          Real.exp (-⟪z - m, W.toEuclideanLin (z - m)⟫_ℝ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, hquad_sub, hsq]; congr 1; ring
    calc (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.sqrt V.det *
            Real.exp (-⟪z, V.toEuclideanLin z⟫_ℝ / 2) *
          Real.exp (⟪z, b⟫_ℝ - ⟪z, (W - V).toEuclideanLin z⟫_ℝ / 2)
      _ = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
            (Real.sqrt (V.det / W.det) * Real.sqrt W.det) *
            (Real.exp (selfNormDesignNormSq W b / 2) *
              Real.exp (-⟪z - m, W.toEuclideanLin (z - m)⟫_ℝ / 2)) := by
          rw [hV_det, mul_assoc (_ * Real.sqrt V.det), hexp]
      _ = Real.sqrt (V.det / W.det) * Real.exp (selfNormDesignNormSq W b / 2) *
            ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.sqrt W.det *
              Real.exp (-⟪z - m, W.toEuclideanLin (z - m)⟫_ℝ / 2)) := by ring
  change ∫⁻ z, TauCeti.Probability.multivariateGaussianPDF 0 V⁻¹ z *
      ENNReal.ofReal (Real.exp (⟪z, b⟫_ℝ - ⟪z, (W - V).toEuclideanLin z⟫_ℝ / 2)) ∂volume = _
  simp_rw [hpt]
  rw [lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF m W⁻¹)]
  have hprob : ∫⁻ z, TauCeti.Probability.multivariateGaussianPDF m W⁻¹ z ∂volume = 1 := by
    have hset := withDensity_apply (μ := (volume : Measure (EuclideanSpace ℝ ι)))
      (TauCeti.Probability.multivariateGaussianPDF m W⁻¹) MeasurableSet.univ
    rw [Measure.restrict_univ,
      ← TauCeti.Probability.multivariateGaussian_eq_withDensity hW.inv m, measure_univ] at hset
    exact hset.symm
  rw [hprob, mul_one]

/-- Bochner integral form of `lintegral_exp_inner_sub_quad_multivariateGaussian`. -/
theorem integral_exp_inner_sub_quad_multivariateGaussian
    {V W : Matrix ι ι ℝ} (hV : V.PosDef) (hW : W.PosDef) (b : EuclideanSpace ℝ ι) :
    Integrable (fun z ↦ Real.exp (⟪z, b⟫_ℝ - ⟪z, (W - V).toEuclideanLin z⟫_ℝ / 2))
        (multivariateGaussian 0 V⁻¹) ∧
      ∫ z, Real.exp (⟪z, b⟫_ℝ - ⟪z, (W - V).toEuclideanLin z⟫_ℝ / 2)
          ∂(multivariateGaussian 0 V⁻¹) =
        Real.sqrt (V.det / W.det) * Real.exp (selfNormDesignNormSq W b / 2) := by
  have hlint := lintegral_exp_inner_sub_quad_multivariateGaussian hV hW b
  have hint : Integrable (fun z ↦ Real.exp (⟪z, b⟫_ℝ - ⟪z, (W - V).toEuclideanLin z⟫_ℝ / 2))
      (multivariateGaussian 0 V⁻¹) :=
    ⟨(measurable_exp_inner_sub_quad V W b).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm, lintegral_eNorm_of_nonneg (fun _ ↦ (Real.exp_pos _).le),
        hlint]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  rw [hlint] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (by positivity)).mp hof

/-- Exact Gaussian mixture process
`selfNormExpMixture V X η σ n ω = √(V.det / V_n(ω).det) * exp (‖S_n(ω)‖_{V_n(ω)⁻¹}^2 / (2 σ^2))`. -/
noncomputable def selfNormExpMixture (V : Matrix ι ι ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (η : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (V.det / (selfNormDesignMatrix V X n ω).det) *
    Real.exp (selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
      (selfNormWeightedSum X η n ω) / (2 * σ ^ 2))

/-- Definitional expansion of `selfNormExpMixture`. -/
theorem selfNormExpMixture_def (V : Matrix ι ι ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (η : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) (ω : Ω) :
    selfNormExpMixture V X η σ n ω =
      Real.sqrt (V.det / (selfNormDesignMatrix V X n ω).det) *
        Real.exp (selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
          (selfNormWeightedSum X η n ω) / (2 * σ ^ 2)) := rfl

/-- At `n = 0`, `selfNormExpMixture V X η σ 0 ω = 1` whenever `V.PosDef`. -/
theorem selfNormExpMixture_zero {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ) (σ : ℝ) (ω : Ω) :
    selfNormExpMixture V X η σ 0 ω = 1 := by simp [selfNormExpMixture, div_self hV.det_pos.ne']

/-- `selfNormExpMixture` is everywhere nonnegative. -/
theorem selfNormExpMixture_nonneg (V : Matrix ι ι ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (η : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ selfNormExpMixture V X η σ n ω := by unfold selfNormExpMixture; positivity

private lemma measurable_selfNormExpMixture_aux [MeasurableSpace Ω]
    (V : Matrix ι ι ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ) (n : ℕ)
    (hdes : Measurable (selfNormDesignMatrix V X n))
    (hnorm : Measurable fun ω ↦
      selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (selfNormWeightedSum X η n ω))
    (σ : ℝ) : Measurable (selfNormExpMixture V X η σ n) :=
  ((measurable_const.div ((Continuous.matrix_det continuous_id).measurable.comp hdes)).sqrt).mul
    ((hnorm.div_const (2 * σ ^ 2)).exp)

/-- Filtration measurability of `selfNormExpMixture V X η σ n` at time `n`. -/
theorem measurable_selfNormExpMixture_filtration {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (V : Matrix ι ι ℝ) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    (hη : ∀ i, Measurable[ℱ (i + 1)] (η i)) (σ : ℝ) (n : ℕ) :
    Measurable[ℱ n] (selfNormExpMixture V X η σ n) :=
  @measurable_selfNormExpMixture_aux Ω ι _ _ (ℱ n) V X η n
    (measurable_selfNormDesignMatrix_filtration ℱ V hX n)
    (measurable_selfNormDesignNormSq_filtration ℱ V hX hη n) σ

/-- Exact representation of `ENNReal.ofReal (selfNormExpMixture V X η σ n ω)` as a Gaussian
mixture of `selfNormExpWeight X η σ n (σ⁻¹ • z) ω` when `V.PosDef` and `0 < σ`. -/
theorem ofReal_selfNormExpMixture_eq_lintegral {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (n : ℕ) (ω : Ω) : ENNReal.ofReal (selfNormExpMixture V X η σ n ω) =
      ∫⁻ z, ENNReal.ofReal (selfNormExpWeight X η σ n (σ⁻¹ • z) ω)
        ∂(multivariateGaussian 0 V⁻¹) := by
  let W := selfNormDesignMatrix V X n ω; let S := selfNormWeightedSum X η n ω
  have hW : W.PosDef := selfNormDesignMatrix_posDef hV X n ω
  have hquad_sum (z : EuclideanSpace ℝ ι) :
      ⟪z, (W - V).toEuclideanLin z⟫_ℝ = ∑ i ∈ Finset.range n, ⟪z, X i ω⟫_ℝ ^ 2 := by
    have hWV : W - V = ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp := by
      simp only [W, selfNormDesignMatrix_def, add_sub_cancel_left]
    rw [hWV, map_sum, LinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    have hcomm : ⟪z, X i ω⟫_ℝ = ∑ j : ι, z.ofLp j * (X i ω).ofLp j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [star_trivial, mul_comm]
    rw [hcomm, sq]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hweight (z : EuclideanSpace ℝ ι) :
      selfNormExpWeight X η σ n (σ⁻¹ • z) ω =
        Real.exp (⟪z, σ⁻¹ • S⟫_ℝ - ⟪z, (W - V).toEuclideanLin z⟫_ℝ / 2) := by
    rw [selfNormExpWeight_def]; congr 1
    rw [hquad_sum]; simp only [real_inner_smul_left, real_inner_smul_right]
    have hsq_sum : σ ^ 2 * (∑ i ∈ Finset.range n, (σ⁻¹ * ⟪z, X i ω⟫_ℝ) ^ 2) / 2 =
        (∑ i ∈ Finset.range n, ⟪z, X i ω⟫_ℝ ^ 2) / 2 := by
      have hterm : ∀ i ∈ Finset.range n,
          (σ⁻¹ * ⟪z, X i ω⟫_ℝ) ^ 2 = (σ ^ 2)⁻¹ * ⟪z, X i ω⟫_ℝ ^ 2 := fun i _ ↦ by
        rw [mul_pow, inv_pow]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 hσ.ne'), one_mul]
    dsimp only [S]; rw [hsq_sum]
  simp_rw [hweight]; rw [lintegral_exp_inner_sub_quad_multivariateGaussian hV hW (σ⁻¹ • S)]
  congr 1; simp only [selfNormExpMixture_def, W, S]; congr 2
  rw [selfNormDesignNormSq_def, selfNormDesignNormSq_def, map_smul, real_inner_smul_left,
    real_inner_smul_right]; field_simp [hσ.ne']

private lemma lintegral_selfNormExpMixture_set_succ_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ : ℝ} (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hσ : 0 < σ) (n : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ n] s) :
    ∫⁻ ω in s, ENNReal.ofReal (selfNormExpMixture V X η σ (n + 1) ω) ∂P ≤
      ∫⁻ ω in s, ENNReal.ofReal (selfNormExpMixture V X η σ n ω) ∂P := by
  simp_rw [ofReal_selfNormExpMixture_eq_lintegral hV X η hσ]
  rw [lintegral_lintegral_swap
      (measurable_uncurry_expWeight_scaled ℱ hX hη.measurable σ (n + 1)).aemeasurable,
    lintegral_lintegral_swap
      (measurable_uncurry_expWeight_scaled ℱ hX hη.measurable σ n).aemeasurable]
  exact lintegral_mono fun z ↦ lintegral_selfNormExpWeight_set_succ_le hX hη n (σ⁻¹ • z) hs

/-- `ℝ≥0∞` unit-expectation bound for `selfNormExpMixture` when `V.PosDef` and `0 < σ`. -/
theorem lintegral_selfNormExpMixture_le_one {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ : ℝ} (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hσ : 0 < σ) (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (selfNormExpMixture V X η σ n ω) ∂P ≤ 1 := by
  simp_rw [ofReal_selfNormExpMixture_eq_lintegral hV X η hσ]
  rw [lintegral_lintegral_swap
    (measurable_uncurry_expWeight_scaled ℱ hX hη.measurable σ n).aemeasurable]
  calc ∫⁻ z, ∫⁻ ω, ENNReal.ofReal (selfNormExpWeight X η σ n (σ⁻¹ • z) ω) ∂P
        ∂(multivariateGaussian 0 V⁻¹)
    _ ≤ ∫⁻ _ : EuclideanSpace ℝ ι, (1 : ℝ≥0∞) ∂(multivariateGaussian 0 V⁻¹) :=
        lintegral_mono fun z ↦ lintegral_selfNormExpWeight_le_one hX hη n (σ⁻¹ • z)
    _ = 1 := by simp

/-- Integrability of `selfNormExpMixture V X η σ n` when `V.PosDef` and `0 < σ`. -/
theorem integrable_selfNormExpMixture {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ : ℝ} (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hσ : 0 < σ) (n : ℕ) : Integrable (selfNormExpMixture V X η σ n) P :=
  (integrable_and_integral_le_one_of_lintegral
    ((measurable_selfNormExpMixture_filtration ℱ V hX hη.measurable σ n).mono (ℱ.le n) le_rfl)
    (selfNormExpMixture_nonneg V X η σ n) (lintegral_selfNormExpMixture_le_one hV hX hη hσ n)).1

/-- Expectation bound `∫ ω, selfNormExpMixture V X η σ n ω ∂P ≤ 1` when `V.PosDef` and `0 < σ`. -/
theorem integral_selfNormExpMixture_le_one {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ : ℝ} (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hσ : 0 < σ) (n : ℕ) : ∫ ω, selfNormExpMixture V X η σ n ω ∂P ≤ 1 :=
  (integrable_and_integral_le_one_of_lintegral
    ((measurable_selfNormExpMixture_filtration ℱ V hX hη.measurable σ n).mono (ℱ.le n) le_rfl)
    (selfNormExpMixture_nonneg V X η σ n) (lintegral_selfNormExpMixture_le_one hV hX hη hσ n)).2

/-- Supermartingale property for `selfNormExpMixture V X η σ` when `V.PosDef` and `0 < σ`. -/
theorem supermartingale_selfNormExpMixture {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ : ℝ} (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hσ : 0 < σ) : Supermartingale (selfNormExpMixture V X η σ) ℱ P :=
  supermartingale_of_lintegral_set_succ_le
    (fun n ↦ measurable_selfNormExpMixture_filtration ℱ V hX hη.measurable σ n)
    (fun n ω ↦ selfNormExpMixture_nonneg V X η σ n ω)
    (fun n ↦ integrable_selfNormExpMixture hV hX hη hσ n)
    (fun n _ hs ↦ lintegral_selfNormExpMixture_set_succ_le hV hX hη hσ n hs)

/-! ### Self-normalized martingale concentration inequalities (Abbasi-Yadkori et al. 2011) -/

private lemma selfNorm_threshold_le_iff_inv_le_mixture {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → Ω → ℝ) {σ δ : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ) (n : ℕ) (ω : Ω) :
    2 * σ ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / δ) ≤
        selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (selfNormWeightedSum X η n ω) ↔
      1 / δ ≤ selfNormExpMixture V X η σ n ω := by
  have hsqrt_pos : 0 < Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) :=
    Real.sqrt_pos.mpr (div_pos (selfNormDesignMatrix_det_pos hV X n ω) hV.det_pos)
  have hinv_sqrt : (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det))⁻¹ =
      Real.sqrt (V.det / (selfNormDesignMatrix V X n ω).det) := by rw [← Real.sqrt_inv, inv_div]
  rw [← le_div_iff₀' (by positivity : 0 < 2 * σ ^ 2),
    Real.log_le_iff_le_exp (div_pos hsqrt_pos hδ), div_eq_mul_one_div, mul_comm,
    ← le_div_iff₀ hsqrt_pos, div_eq_inv_mul (Real.exp _), hinv_sqrt, selfNormExpMixture_def]

/-- **Anytime-valid self-normalized martingale concentration inequality (weak threshold,
`0 < σ`)**. -/
theorem measureReal_exists_selfNormDesignNormSq_ge_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ δ : ℝ} (hX : StronglyAdapted ℱ X)
    (hη : IsCondSubgaussian ℱ P η σ) (hσ : 0 < σ) (hδ : 0 < δ) :
    P.real {ω | ∃ n : ℕ,
      2 * σ ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / δ) ≤
        selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (selfNormWeightedSum X η n ω)} ≤ δ := by
  have hville := (supermartingale_selfNormExpMixture hV hX hη hσ).measureReal_exists_ge_le
    (fun n ↦ ae_of_all _ (selfNormExpMixture_nonneg V X η σ n)) (one_div_pos.mpr hδ)
  have h0 : ∫ ω, selfNormExpMixture V X η σ 0 ω ∂P = 1 := by
    simp_rw [selfNormExpMixture_zero hV]; simp
  rw [h0, one_div_one_div] at hville
  refine (measureReal_mono fun ω hω ↦ ?_).trans hville; obtain ⟨n, hn⟩ := hω
  exact ⟨n, (selfNorm_threshold_le_iff_inv_le_mixture hV X η hσ hδ n ω).mp hn⟩

/-- **Anytime-valid self-normalized martingale concentration inequality (strict threshold,
arbitrary `σ`)**. -/
theorem measureReal_exists_selfNormDesignNormSq_gt_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ δ : ℝ} (hX : StronglyAdapted ℱ X)
    (hη : IsCondSubgaussian ℱ P η σ) (hδ : 0 < δ) :
    P.real {ω | ∃ n : ℕ,
      2 * σ ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / δ) <
        selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (selfNormWeightedSum X η n ω)} ≤ δ := by
  rcases lt_trichotomy σ 0 with hσ_neg | rfl | hσ_pos
  · have hη_neg : IsCondSubgaussian ℱ P η (-σ) := fun i ↦ ⟨hη.measurable i, fun r ↦
      ⟨hη.integrable_exp_mul i r, by simpa only [neg_sq] using hη.condExp_exp_mul_le i r⟩⟩
    have hge := measureReal_exists_selfNormDesignNormSq_ge_le hV hX hη_neg (neg_pos.mpr hσ_neg) hδ
    simp only [neg_sq] at hge
    refine (measureReal_mono fun ω hω ↦ ?_).trans hge; obtain ⟨n, hn⟩ := hω; exact ⟨n, hn.le⟩
  · have hae : ∀ᵐ ω ∂P, ∀ i : ℕ, η i ω = 0 := ae_all_iff.mpr hη.ae_eq_zero_of_sigma_eq_zero
    have hnull : P {ω | ∃ n : ℕ,
        2 * (0 : ℝ) ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / δ) <
          selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
            (selfNormWeightedSum X η n ω)} = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae); intro ω hω h0; obtain ⟨n, hn⟩ := hω
      have hS : selfNormWeightedSum X η n ω = 0 := by simp [selfNormWeightedSum_def, h0]
      simp [hS] at hn
    rw [Measure.real, hnull, ENNReal.toReal_zero]; exact hδ.le
  · refine (measureReal_mono fun ω hω ↦ ?_).trans
      (measureReal_exists_selfNormDesignNormSq_ge_le hV hX hη hσ_pos hδ)
    obtain ⟨n, hn⟩ := hω; exact ⟨n, hn.le⟩

/-- **Finite-horizon maximal self-normalized concentration inequality (weak threshold,
`0 < σ`)**. -/
theorem measureReal_exists_le_selfNormDesignNormSq_ge_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ δ : ℝ} (hX : StronglyAdapted ℱ X)
    (hη : IsCondSubgaussian ℱ P η σ) (hσ : 0 < σ) (N : ℕ) (hδ : 0 < δ) :
    P.real {ω | ∃ n ≤ N,
      2 * σ ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / δ) ≤
        selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (selfNormWeightedSum X η n ω)} ≤ δ :=
  (measureReal_mono fun _ hω ↦ by obtain ⟨n, _, hn⟩ := hω; exact ⟨n, hn⟩).trans
    (measureReal_exists_selfNormDesignNormSq_ge_le hV hX hη hσ hδ)

/-- **Finite-horizon maximal self-normalized concentration inequality (strict threshold,
arbitrary `σ`)**. -/
theorem measureReal_exists_le_selfNormDesignNormSq_gt_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ δ : ℝ} (hX : StronglyAdapted ℱ X)
    (hη : IsCondSubgaussian ℱ P η σ) (N : ℕ) (hδ : 0 < δ) :
    P.real {ω | ∃ n ≤ N,
      2 * σ ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / δ) <
        selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (selfNormWeightedSum X η n ω)} ≤ δ :=
  (measureReal_mono fun _ hω ↦ by obtain ⟨n, _, hn⟩ := hω; exact ⟨n, hn⟩).trans
    (measureReal_exists_selfNormDesignNormSq_gt_le hV hX hη hδ)

/-- **Random-time / stopping-time self-normalized concentration inequality**. -/
theorem measureReal_exists_eq_selfNormDesignNormSq_gt_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ δ : ℝ} (hX : StronglyAdapted ℱ X)
    (hη : IsCondSubgaussian ℱ P η σ) (τ : Ω → WithTop ℕ) (hδ : 0 < δ) :
    P.real {ω | ∃ n : ℕ, τ ω = (n : WithTop ℕ) ∧
      2 * σ ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / δ) <
        selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (selfNormWeightedSum X η n ω)} ≤ δ :=
  (measureReal_mono fun _ hω ↦ by obtain ⟨n, _, hn⟩ := hω; exact ⟨n, hn⟩).trans
    (measureReal_exists_selfNormDesignNormSq_gt_le hV hX hη hδ)

/-- **Fixed-time self-normalized concentration inequality (weak threshold, `0 < σ`)**. -/
theorem measureReal_selfNormDesignNormSq_ge_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ δ : ℝ} (hX : StronglyAdapted ℱ X)
    (hη : IsCondSubgaussian ℱ P η σ) (hσ : 0 < σ) (n : ℕ) (hδ : 0 < δ) :
    P.real {ω |
      2 * σ ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / δ) ≤
        selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (selfNormWeightedSum X η n ω)} ≤ δ := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_exists_selfNormDesignNormSq_ge_le hV hX hη hσ hδ); exact ⟨n, hω⟩

/-- **Fixed-time self-normalized concentration inequality (strict threshold, arbitrary `σ`)**. -/
theorem measureReal_selfNormDesignNormSq_gt_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ δ : ℝ} (hX : StronglyAdapted ℱ X)
    (hη : IsCondSubgaussian ℱ P η σ) (n : ℕ) (hδ : 0 < δ) :
    P.real {ω |
      2 * σ ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / δ) <
        selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (selfNormWeightedSum X η n ω)} ≤ δ := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_exists_selfNormDesignNormSq_gt_le hV hX hη hδ); exact ⟨n, hω⟩

end GaussianMixture

end ExpWeightAndMixture

end ProbabilityTheory
