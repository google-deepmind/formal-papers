module

public import PaperLib.Probability.SelfNormalized.PredictableDesign

import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Probability.Martingale.Transform.Isometry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Elliptical Potential Lemma and Determinant–Trace Bounds

This module develops the deterministic elliptical potential lemma (Abbasi-Yadkori, Pál, and
Szepesvári, 2011, Lemma 11) and AM–GM determinant–trace bounds for sequential ridge design
matrices `ProbabilityTheory.selfNormDesignMatrix`:

1. **Rank-one matrix determinant and updated-leverage identities**:
   `Matrix.PosDef.det_add_vecMulVec_self`, `Matrix.PosDef.selfNormDesignNormSq_add_vecMulVec_self`,
   and `Matrix.PosDef.selfNormDesignNormSq_add_vecMulVec_self_le_log_det_div`.
2. **Cumulative leverage energy and telescoping determinant identities**:
   `ProbabilityTheory.selfNormStepEnergy`, `selfNormDesignMatrix_det_eq_mul_prod`,
   `log_selfNormDesignMatrix_det_div_eq_sum`, and `sum_selfNormDesignNormSq_succ_le_log_det_div`.
3. **Elliptical potential inequalities**: concave log-ratio cap
   `ProbabilityTheory.sum_min_selfNormDesignNormSq_le_div_log`, unit cap
   `ProbabilityTheory.sum_min_selfNormDesignNormSq_one_le`, and ridge-regularized bound
   `ProbabilityTheory.selfNormStepEnergy_le_of_smul_one_le_of_norm_le`.
4. **AM–GM determinant–trace bounds**: `ProbabilityTheory.selfNormDesignMatrix_det_le_trace_pow`
   and `ProbabilityTheory.log_selfNormDesignMatrix_det_div_smul_one_le`.
5. **Non-vacuity and sharpness witnesses** on a nontrivial probability space over `Bool`.

## Main declarations

- `Matrix.PosDef.det_add_vecMulVec_self`,
  `Matrix.PosDef.selfNormDesignNormSq_add_vecMulVec_self`,
  `Matrix.PosDef.selfNormDesignNormSq_add_vecMulVec_self_le_log_det_div`.
- `ProbabilityTheory.selfNormStepEnergy`, `ProbabilityTheory.selfNormStepEnergy_def`,
  `ProbabilityTheory.selfNormStepEnergy_zero`, `ProbabilityTheory.selfNormStepEnergy_succ`,
  `ProbabilityTheory.selfNormDesignMatrix_det_eq_mul_prod`,
  `ProbabilityTheory.log_selfNormDesignMatrix_det_div_eq_sum`,
  `ProbabilityTheory.sum_selfNormDesignNormSq_succ_le_log_det_div`.
- `ProbabilityTheory.sum_min_selfNormDesignNormSq_le_div_log`,
  `ProbabilityTheory.sum_min_selfNormDesignNormSq_one_le`,
  `ProbabilityTheory.selfNormStepEnergy_le_of_le`,
  `ProbabilityTheory.selfNormStepEnergy_le_of_smul_one_le_of_norm_le`,
  `ProbabilityTheory.selfNormDesignMatrix_det_le_trace_pow`,
  `ProbabilityTheory.log_selfNormDesignMatrix_det_div_smul_one_le`.
- `ProbabilityTheory.exists_biased_noise_violating_selfNorm_concentration`.

## References

* Jiaxuan Zou, Yaozhong Xiong, Yong Liu, *Capabilities and Fundamental Limits of Latent
  Chain-of-Thought*, arXiv:2602.01148 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder

section MatrixDeterminantHelpers

/-- Rank-one determinant update for a positive-definite real matrix:
`(A + vecMulVec x.ofLp x.ofLp).det = A.det * (1 + selfNormDesignNormSq A x)`. -/
theorem Matrix.PosDef.det_add_vecMulVec_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (x : EuclideanSpace ℝ ι) :
    (A + Matrix.vecMulVec x.ofLp x.ofLp).det =
      A.det * (1 + ProbabilityTheory.selfNormDesignNormSq A x) := by
  have hadj : A.adjugate = A.det • A⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_inv_smul₀ hA.det_pos.ne']
  rw [Matrix.det_add_vecMulVec A x.ofLp x.ofLp, hadj, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, mul_add, mul_one, ProbabilityTheory.selfNormDesignNormSq_eq_dotProduct]

/-- Updated diagonal leverage score after a rank-one update:
`selfNormDesignNormSq (A + vecMulVec x.ofLp x.ofLp) x =
  selfNormDesignNormSq A x / (1 + selfNormDesignNormSq A x)`. -/
theorem Matrix.PosDef.selfNormDesignNormSq_add_vecMulVec_self {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ProbabilityTheory.selfNormDesignNormSq (A + Matrix.vecMulVec x.ofLp x.ofLp) x =
      ProbabilityTheory.selfNormDesignNormSq A x /
        (1 + ProbabilityTheory.selfNormDesignNormSq A x) := by
  have ha : 0 ≤ ProbabilityTheory.selfNormDesignNormSq A x :=
    ProbabilityTheory.selfNormDesignNormSq_nonneg hA.posSemidef x
  have hinv : (A + Matrix.vecMulVec x.ofLp x.ofLp)⁻¹ = A⁻¹ -
      (1 + ProbabilityTheory.selfNormDesignNormSq A x)⁻¹ •
        Matrix.vecMulVec (A⁻¹ *ᵥ x.ofLp) (x.ofLp ᵥ* A⁻¹) := by
    simpa only [star_trivial, ProbabilityTheory.selfNormDesignNormSq_eq_dotProduct] using
      hA.inv_add_vecMulVec_self_star x.ofLp
  rw [ProbabilityTheory.selfNormDesignNormSq_eq_dotProduct, hinv, Matrix.sub_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    ← ProbabilityTheory.selfNormDesignNormSq_eq_dotProduct]
  have hmul : Matrix.vecMulVec (A⁻¹ *ᵥ x.ofLp) (x.ofLp ᵥ* A⁻¹) *ᵥ x.ofLp =
      ((x.ofLp ᵥ* A⁻¹) ⬝ᵥ x.ofLp) • (A⁻¹ *ᵥ x.ofLp) := by
    let u : ι → ℝ := A⁻¹ *ᵥ x.ofLp
    change Matrix.vecMulVec u (x.ofLp ᵥ* A⁻¹) *ᵥ x.ofLp =
      ((x.ofLp ᵥ* A⁻¹) ⬝ᵥ x.ofLp) • u
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrow : (x.ofLp ᵥ* A⁻¹) ⬝ᵥ x.ofLp = ProbabilityTheory.selfNormDesignNormSq A x := by
    rw [ProbabilityTheory.selfNormDesignNormSq_eq_dotProduct, Matrix.dotProduct_mulVec]
  rw [hmul, dotProduct_smul, smul_eq_mul, hrow,
    ← ProbabilityTheory.selfNormDesignNormSq_eq_dotProduct]
  field_simp [show 1 + ProbabilityTheory.selfNormDesignNormSq A x ≠ 0 by linarith]; ring

/-- Single-step updated leverage bound against `Real.log (A'.det / A.det)`. -/
theorem Matrix.PosDef.selfNormDesignNormSq_add_vecMulVec_self_le_log_det_div {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ProbabilityTheory.selfNormDesignNormSq (A + Matrix.vecMulVec x.ofLp x.ofLp) x ≤
      Real.log ((A + Matrix.vecMulVec x.ofLp x.ofLp).det / A.det) := by
  have ha : 0 ≤ ProbabilityTheory.selfNormDesignNormSq A x :=
    ProbabilityTheory.selfNormDesignNormSq_nonneg hA.posSemidef x
  have hu : 0 < 1 + ProbabilityTheory.selfNormDesignNormSq A x := by linarith
  rw [hA.selfNormDesignNormSq_add_vecMulVec_self, hA.det_add_vecMulVec_self,
    mul_div_cancel_left₀ _ hA.det_pos.ne']
  have heq : ProbabilityTheory.selfNormDesignNormSq A x /
        (1 + ProbabilityTheory.selfNormDesignNormSq A x) =
      1 - (1 + ProbabilityTheory.selfNormDesignNormSq A x)⁻¹ := by
    field_simp [hu.ne']; ring
  linarith [Real.one_sub_inv_le_log_of_pos hu]

end MatrixDeterminantHelpers

namespace ProbabilityTheory

section EllipticalPotential

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of per-step leverage scores
`∑ i ∈ Finset.range n, selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω)`. -/
@[expose] noncomputable def selfNormStepEnergy (V : Matrix ι ι ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω)

/-- Definitional expansion of `selfNormStepEnergy`. -/
theorem selfNormStepEnergy_def (V : Matrix ι ι ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (n : ℕ) (ω : Ω) : selfNormStepEnergy V X n ω =
      ∑ i ∈ Finset.range n, selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω) := rfl

/-- At `n = 0`, `selfNormStepEnergy V X 0 ω = 0`. -/
@[simp, grind =] theorem selfNormStepEnergy_zero (V : Matrix ι ι ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (ω : Ω) : selfNormStepEnergy V X 0 ω = 0 := by
  simp [selfNormStepEnergy]

/-- Step-by-step update of `selfNormStepEnergy`. -/
@[simp, grind =] theorem selfNormStepEnergy_succ (V : Matrix ι ι ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    selfNormStepEnergy V X (n + 1) ω = selfNormStepEnergy V X n ω +
      selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (X n ω) := by
  simp [selfNormStepEnergy, Finset.sum_range_succ]

/-- Exact telescoping product formula for `(selfNormDesignMatrix V X n ω).det` when `V.PosDef`. -/
theorem selfNormDesignMatrix_det_eq_mul_prod {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    (selfNormDesignMatrix V X n ω).det = V.det * ∏ i ∈ Finset.range n,
      (1 + selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [selfNormDesignMatrix_succ, (selfNormDesignMatrix_posDef hV X k ω).det_add_vecMulVec_self,
      ih, Finset.prod_range_succ, mul_assoc]

/-- Exact logarithmic telescoping identity for `log (det V_n / det V)` when `V.PosDef`. -/
theorem log_selfNormDesignMatrix_det_div_eq_sum {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    Real.log ((selfNormDesignMatrix V X n ω).det / V.det) =
      ∑ i ∈ Finset.range n,
        Real.log (1 + selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω)) := by
  have hdiv : (selfNormDesignMatrix V X n ω).det / V.det =
      ∏ i ∈ Finset.range n,
        (1 + selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω)) := by
    rw [selfNormDesignMatrix_det_eq_mul_prod hV, mul_div_cancel_left₀ _ hV.det_pos.ne']
  rw [hdiv, Real.log_prod]; intro i _
  linarith [selfNormDesignNormSq_nonneg (selfNormDesignMatrix_posDef hV X i ω).posSemidef (X i ω)]

/-- **Elliptical potential lemma (updated leverage scores)**:
`∑ i ∈ Finset.range n, selfNormDesignNormSq (selfNormDesignMatrix V X (i + 1) ω) (X i ω) ≤
  Real.log ((selfNormDesignMatrix V X n ω).det / V.det)`. -/
theorem sum_selfNormDesignNormSq_succ_le_log_det_div {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range n,
        selfNormDesignNormSq (selfNormDesignMatrix V X (i + 1) ω) (X i ω) ≤
      Real.log ((selfNormDesignMatrix V X n ω).det / V.det) := by
  rw [log_selfNormDesignMatrix_det_div_eq_sum hV]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hVi := selfNormDesignMatrix_posDef hV X i ω
  have hstep := hVi.selfNormDesignNormSq_add_vecMulVec_self_le_log_det_div (X i ω)
  rw [hVi.det_add_vecMulVec_self, mul_div_cancel_left₀ _ hVi.det_pos.ne',
    ← selfNormDesignMatrix_succ] at hstep
  exact hstep

/-- Concave log-ratio bound: `min u C ≤ (C / Real.log (1 + C)) * Real.log (1 + u)`. -/
theorem min_le_div_log_mul_log_one_add {u C : ℝ} (hu : 0 ≤ u) (hC : 0 < C) :
    min u C ≤ (C / Real.log (1 + C)) * Real.log (1 + u) := by
  have hlogC_pos : 0 < Real.log (1 + C) := Real.log_pos (by linarith)
  rcases le_total u C with huC | hCu
  · rw [min_eq_left huC]
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith : 0 < 1 + C))
      (sub_nonneg.mpr ((div_le_one hC).mpr huC)) (div_nonneg hu hC.le) (by ring)
    have hpt : (1 - u / C) • (1 : ℝ) + (u / C) • (1 + C) = 1 + u := by
      simp only [smul_eq_mul]; field_simp [hC.ne']; ring
    rw [hpt, smul_eq_mul, smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
    rw [div_mul_eq_mul_div, le_div_iff₀ hlogC_pos]
    calc u * Real.log (1 + C) = C * ((u / C) * Real.log (1 + C)) := by field_simp [hC.ne']
      _ ≤ C * Real.log (1 + u) := mul_le_mul_of_nonneg_left hconc hC.le
  · rw [min_eq_right hCu]
    calc C = (C / Real.log (1 + C)) * Real.log (1 + C) := by field_simp [hlogC_pos.ne']
      _ ≤ (C / Real.log (1 + C)) * Real.log (1 + u) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
            (div_nonneg hC.le hlogC_pos.le)

/-- Standard unit elliptical-potential scalar inequality: `min u 1 ≤ 2 * Real.log (1 + u)`. -/
private lemma min_one_le_two_mul_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    min u 1 ≤ 2 * Real.log (1 + u) := by
  have hconc := min_le_div_log_mul_log_one_add hu zero_lt_one
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hdiv_le : (1 : ℝ) / Real.log (1 + 1) ≤ 2 := by
    rw [show (1 + 1 : ℝ) = 2 by norm_num, div_le_iff₀ (Real.log_pos one_lt_two)]; linarith
  exact hconc.trans (mul_le_mul_of_nonneg_right hdiv_le (Real.log_nonneg (by linarith)))

/-- **Elliptical potential lemma (threshold `C > 0`, sharp `C / log (1 + C)` constant)**. -/
theorem sum_min_selfNormDesignNormSq_le_div_log {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) {C : ℝ} (hC : 0 < C) :
    ∑ i ∈ Finset.range n,
        min (selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω)) C ≤
      (C / Real.log (1 + C)) * Real.log ((selfNormDesignMatrix V X n ω).det / V.det) := by
  rw [log_selfNormDesignMatrix_det_div_eq_sum hV, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ min_le_div_log_mul_log_one_add
    (selfNormDesignNormSq_nonneg (selfNormDesignMatrix_posDef hV X i ω).posSemidef (X i ω)) hC

/-- **Elliptical potential lemma (unit cap)**. -/
theorem sum_min_selfNormDesignNormSq_one_le {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range n,
        min (selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω)) 1 ≤
      2 * Real.log ((selfNormDesignMatrix V X n ω).det / V.det) := by
  rw [log_selfNormDesignMatrix_det_div_eq_sum hV, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ min_one_le_two_mul_log_one_add
    (selfNormDesignNormSq_nonneg (selfNormDesignMatrix_posDef hV X i ω).posSemidef (X i ω))

/-- **Elliptical potential lemma (bounded step scores)**. -/
theorem selfNormStepEnergy_le_of_le {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) {C : ℝ} (hC : 0 < C)
    (hstep : ∀ i < n, selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω) ≤ C) :
    selfNormStepEnergy V X n ω ≤
        (C / Real.log (1 + C)) * Real.log ((selfNormDesignMatrix V X n ω).det / V.det) ∧
      selfNormStepEnergy V X n ω ≤
        2 * max C 1 * Real.log ((selfNormDesignMatrix V X n ω).det / V.det) := by
  refine ⟨(Finset.sum_le_sum fun i hi ↦
      (min_eq_left (hstep i (Finset.mem_range.mp hi))).ge).trans
      (sum_min_selfNormDesignNormSq_le_div_log hV X n ω hC), ?_⟩
  have hterm : ∀ i ∈ Finset.range n,
      selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω) ≤
        max C 1 * min (selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω)) 1 := by
    intro i hi; set u := selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω)
    rcases le_total u 1 with hu1 | h1u
    · rw [min_eq_left hu1]
      exact le_mul_of_one_le_left (selfNormDesignNormSq_nonneg
        (selfNormDesignMatrix_posDef hV X i ω).posSemidef (X i ω)) (le_max_right C 1)
    · rw [min_eq_right h1u, mul_one]
      exact (hstep i (Finset.mem_range.mp hi)).trans (le_max_left C 1)
  calc selfNormStepEnergy V X n ω
    _ ≤ ∑ i ∈ Finset.range n,
          max C 1 * min (selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω)) 1 :=
        Finset.sum_le_sum hterm
    _ = max C 1 * ∑ i ∈ Finset.range n,
          min (selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω)) 1 := by
        rw [Finset.mul_sum]
    _ ≤ max C 1 * (2 * Real.log ((selfNormDesignMatrix V X n ω).det / V.det)) :=
        mul_le_mul_of_nonneg_left (sum_min_selfNormDesignNormSq_one_le hV X n ω)
          (le_trans zero_le_one (le_max_right C 1))
    _ = 2 * max C 1 * Real.log ((selfNormDesignMatrix V X n ω).det / V.det) := by ring

/-- **Elliptical potential lemma (Abbasi-Yadkori et al. 2011, Lemma 11)**. -/
theorem selfNormStepEnergy_le_of_smul_one_le_of_norm_le {V : Matrix ι ι ℝ}
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) {lam L : ℝ}
    (hlam : 0 < lam) (hVlam : lam • (1 : Matrix ι ι ℝ) ≤ V)
    (hX : ∀ i < n, ‖X i ω‖ ≤ L) :
    selfNormStepEnergy V X n ω ≤
      2 * max (L ^ 2 / lam) 1 * Real.log ((selfNormDesignMatrix V X n ω).det / V.det) := by
  have hV_psd : V.PosSemidef := by
    simpa only [sub_add_cancel] using
      (Matrix.le_iff.mp hVlam).add (Matrix.PosSemidef.one.smul hlam.le)
  have hV : V.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hV_psd.isHermitian fun x hx ↦ by
    have h0 : 0 ≤ x ⬝ᵥ (V - lam • 1) *ᵥ x := by
      simpa [star_trivial] using (Matrix.le_iff.mp hVlam).dotProduct_mulVec_nonneg x
    have hpos : 0 < x ⬝ᵥ x :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
        (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
    have h1 : x ⬝ᵥ (V - lam • 1) *ᵥ x = x ⬝ᵥ V *ᵥ x - lam * (x ⬝ᵥ x) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
    simpa only [star_trivial] using by linarith [mul_pos hlam hpos]
  have hstep : ∀ i < n, selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω) ≤
      max (L ^ 2 / lam) 1 := fun i hi ↦ by
    have hsmul : lam • (1 : Matrix ι ι ℝ) ≤ selfNormDesignMatrix V X i ω := by
      rw [Matrix.le_iff, selfNormDesignMatrix_def]
      have hsum_psd : (∑ j ∈ Finset.range i,
          Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp).PosSemidef := by
        refine Matrix.posSemidef_sum _ fun j _ ↦ ?_
        have hcol : Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp =
            (Matrix.replicateRow Unit (X j ω).ofLp)ᴴ *
              Matrix.replicateRow Unit (X j ω).ofLp := by
          ext a b; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
        rw [hcol]; exact Matrix.posSemidef_conjTranspose_mul_self _
      have hadd_eq : V + (∑ j ∈ Finset.range i,
          Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp) - lam • 1 =
          V - lam • 1 + ∑ j ∈ Finset.range i,
          Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp := by abel
      rw [hadd_eq]; exact (Matrix.le_iff.mp hVlam).add hsum_psd
    have hnorm : ‖X i ω‖ ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hX i hi) 2
    exact (selfNormDesignNormSq_le_of_smul_one_le hlam hsmul (X i ω)).trans
      ((div_le_div_iff_of_pos_right hlam).mpr hnorm |>.trans (le_max_left _ _))
  have hres := (selfNormStepEnergy_le_of_le hV X n ω (by positivity) hstep).2
  rwa [max_eq_left (le_max_right (L ^ 2 / lam) 1)] at hres

/-- Determinant–trace upper bound on `(selfNormDesignMatrix V X n ω).det` when `V.PosSemidef`. -/
theorem selfNormDesignMatrix_det_le_trace_pow {V : Matrix ι ι ℝ} (hV : V.PosSemidef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) {L : ℝ}
    (hX : ∀ i < n, ‖X i ω‖ ≤ L) :
    (selfNormDesignMatrix V X n ω).det ≤
      ((V.trace + (n : ℝ) * L ^ 2) / Fintype.card ι) ^ Fintype.card ι := by
  have hsum_psd : (∑ i ∈ Finset.range n,
      Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun i _ ↦ ?_
    have hcol : Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp =
        (Matrix.replicateRow Unit (X i ω).ofLp)ᴴ * Matrix.replicateRow Unit (X i ω).ofLp := by
      ext a b; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
    rw [hcol]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hpsd : (selfNormDesignMatrix V X n ω).PosSemidef := hV.add hsum_psd
  have htr : (selfNormDesignMatrix V X n ω).trace ≤ V.trace + (n : ℝ) * L ^ 2 := by
    rw [selfNormDesignMatrix_def, Matrix.trace_add, Matrix.trace_sum, add_le_add_iff_left]
    have hterm : ∀ i ∈ Finset.range n,
        (Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp).trace = ‖X i ω‖ ^ 2 := fun i _ ↦ by
      rw [Matrix.trace_vecMulVec, ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [star_trivial]
    rw [Finset.sum_congr rfl hterm]
    calc ∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2
      _ ≤ ∑ _ ∈ Finset.range n, L ^ 2 := Finset.sum_le_sum fun i hi ↦
          pow_le_pow_left₀ (norm_nonneg _) (hX i (Finset.mem_range.mp hi)) 2
      _ = (n : ℝ) * L ^ 2 := by simp
  exact hpsd.det_le_trace_div_card_pow.trans
    (pow_le_pow_left₀ (div_nonneg hpsd.trace_nonneg (Nat.cast_nonneg _))
      (div_le_div_of_nonneg_right htr (Nat.cast_nonneg _)) _)

/-- Ridge determinant–log upper bound for `V = lam • 1`. -/
theorem log_selfNormDesignMatrix_det_div_smul_one_le [Nonempty ι]
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) {lam L : ℝ}
    (hlam : 0 < lam) (hX : ∀ i < n, ‖X i ω‖ ≤ L) :
    Real.log ((selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω).det /
        (lam • (1 : Matrix ι ι ℝ)).det) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + (n : ℝ) * L ^ 2 / (lam * Fintype.card ι)) := by
  have hV : (lam • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  have hdetV : (lam • (1 : Matrix ι ι ℝ)).det = lam ^ Fintype.card ι := by simp
  have htrV : (lam • (1 : Matrix ι ι ℝ)).trace = (Fintype.card ι : ℝ) * lam := by
    simp [Matrix.trace_smul, mul_comm]
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdet_le := selfNormDesignMatrix_det_le_trace_pow hV.posSemidef X n ω hX
  rw [htrV] at hdet_le
  have hdiv_eq : ((Fintype.card ι : ℝ) * lam + (n : ℝ) * L ^ 2) / Fintype.card ι =
      lam * (1 + (n : ℝ) * L ^ 2 / (lam * Fintype.card ι)) := by
    field_simp [hcard_pos.ne', hlam.ne']
  have hratio_le : (selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω).det /
      (lam • (1 : Matrix ι ι ℝ)).det ≤
      (1 + (n : ℝ) * L ^ 2 / (lam * Fintype.card ι)) ^ Fintype.card ι := by
    rw [hdetV, div_le_iff₀ (pow_pos hlam _), ← mul_pow, mul_comm _ lam, ← hdiv_eq]
    exact hdet_le
  have hratio_pos : 0 < (selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω).det /
      (lam • (1 : Matrix ι ι ℝ)).det :=
    div_pos (selfNormDesignMatrix_det_pos hV X n ω) hV.det_pos
  calc Real.log ((selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω).det /
        (lam • (1 : Matrix ι ι ℝ)).det)
    _ ≤ Real.log ((1 + (n : ℝ) * L ^ 2 / (lam * Fintype.card ι)) ^ Fintype.card ι) :=
        Real.log_le_log hratio_pos hratio_le
    _ = (Fintype.card ι : ℝ) * Real.log (1 + (n : ℝ) * L ^ 2 / (lam * Fintype.card ι)) :=
        Real.log_pow _ _

end EllipticalPotential

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Bool` with fair Bernoulli measure and `EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_nontrivial_selfNorm_concentration_and_potential_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (V : Matrix (Fin 2) (Fin 2) ℝ) (X : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (η : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧ V.PosDef ∧ StronglyAdapted ℱ X ∧
      IsCondSubgaussian ℱ P η 1 ∧
      η 0 true ≠ η 0 false ∧ X 1 true ≠ X 1 false ∧
      (∀ ω, 0 < selfNormDesignNormSq (selfNormDesignMatrix V X 1 ω)
        (selfNormWeightedSum X η 1 ω)) ∧
      (∀ N δ : ℝ, 0 < δ → P.real {ω | ∃ n : ℕ, (n : ℝ) ≤ N ∧
          2 * 1 ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / δ) <
            selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
              (selfNormWeightedSum X η n ω)} ≤ δ) ∧
      (∀ n ω, ∑ i ∈ Finset.range n,
          min (selfNormDesignNormSq (selfNormDesignMatrix V X i ω) (X i ω)) 1 ≤
        2 * Real.log ((selfNormDesignMatrix V X n ω).det / V.det)) := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    MeasureTheory.fairCoinFiltration
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X : ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun i b ↦ if i = 0 then !₂[1, 0] else if b then !₂[0, 1] else !₂[1, 1]
  let η : ℕ → Bool → ℝ := fun i b ↦ if i = 0 then (if b then 1 else -1) else 0
  have hX : StronglyAdapted ℱ X := fun n ↦ by
    cases n with
    | zero => change StronglyMeasurable[MeasureTheory.fairCoinFiltration 0] (X 0)
              rw [MeasureTheory.fairCoinFiltration_zero]; exact stronglyMeasurable_const
    | succ k => change StronglyMeasurable[MeasureTheory.fairCoinFiltration (k + 1)] (X (k + 1))
                rw [MeasureTheory.fairCoinFiltration_succ]
                let : MeasurableSpace Bool := ⊤
                exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hη_meas : ∀ i, Measurable[ℱ (i + 1)] (η i) := fun i ↦ by
    change Measurable[MeasureTheory.fairCoinFiltration (i + 1)] (η i)
    rw [MeasureTheory.fairCoinFiltration_succ]; intro _ _; trivial
  have hη_bdd : ∀ i, ∀ᵐ ω ∂P, |η i ω| ≤ 1 := fun i ↦ ae_of_all _ fun b ↦ by
    cases i <;> cases b <;> norm_num [η]
  have hη_mean : ∀ i : ℕ, P[η i | ℱ i] =ᵐ[P] 0 := fun i ↦ by
    cases i with
    | zero =>
      change P[η 0 | MeasureTheory.fairCoinFiltration 0] =ᵐ[P] 0
      rw [MeasureTheory.fairCoinFiltration_zero]
      have hbot : P[η 0 | ⊥] = fun _ ↦ ∫ ω, η 0 ω ∂P := by simp
      rw [hbot]; refine ae_of_all _ fun _ ↦ ?_
      dsimp only [P, η]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num
    | succ k =>
      have hk : η (k + 1) = 0 := by ext b; simp [η]
      rw [hk, condExp_zero]
  have hη := IsCondSubgaussian.of_condExp_eq_zero_of_abs_le hη_meas hη_bdd hη_mean
  have hX_ne : X 1 true ≠ X 1 false := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [X] at h0
  have hquad_pos : ∀ ω, 0 < selfNormDesignNormSq (selfNormDesignMatrix V X 1 ω)
      (selfNormWeightedSum X η 1 ω) := fun ω ↦ by
    have hV1 : selfNormDesignMatrix V X 1 ω = Matrix.diagonal ![2, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [selfNormDesignMatrix_def, V, X]; norm_num
    have hV1_inv : (Matrix.diagonal ![(2 : ℝ), 1])⁻¹ = Matrix.diagonal ![2⁻¹, 1] :=
      Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    rw [selfNormDesignNormSq_eq_dotProduct, hV1, hV1_inv]
    cases ω <;> simp [selfNormWeightedSum_def, X, η, dotProduct, Matrix.mulVec_diagonal]
  refine ⟨P, ℱ, V, X, η, inferInstance, Matrix.PosDef.one, hX, hη, by norm_num [η], hX_ne,
    hquad_pos, ?_, fun n ω ↦ sum_min_selfNormDesignNormSq_one_le Matrix.PosDef.one X n ω⟩
  intro N δ hδ
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_exists_selfNormDesignNormSq_gt_le Matrix.PosDef.one hX hη hδ)
  obtain ⟨n, _, hn⟩ := hω; exact ⟨n, hn⟩

/-- Sharpness witness on `Bool`: without `IsCondSubgaussian`, self-normalized concentration
fails. -/
theorem exists_biased_noise_violating_selfNorm_concentration :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (V : Matrix (Fin 1) (Fin 1) ℝ) (X : ℕ → Bool → EuclideanSpace ℝ (Fin 1))
      (η : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧ V.PosDef ∧ StronglyAdapted ℱ X ∧
      (∀ i, Measurable[ℱ (i + 1)] (η i)) ∧ η 0 true ≠ η 0 false ∧
      ¬ IsCondSubgaussian ℱ P η 1 ∧
      (1 / 2 : ℝ) < P.real {ω | ∃ n ≤ 1,
        2 * 1 ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / (1 / 2)) <
          selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
            (selfNormWeightedSum X η n ω)} := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    MeasureTheory.fairCoinFiltration
  let V : Matrix (Fin 1) (Fin 1) ℝ := 1
  let X : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ !₂[1]
  let η : ℕ → Bool → ℝ := fun i b ↦ if i = 0 then (if b then 4 else 3) else 0
  have hX : StronglyAdapted ℱ X := fun _ ↦ stronglyMeasurable_const
  have hη_meas : ∀ i, Measurable[ℱ (i + 1)] (η i) := fun i ↦ by
    change Measurable[MeasureTheory.fairCoinFiltration (i + 1)] (η i)
    rw [MeasureTheory.fairCoinFiltration_succ]; intro _ _; trivial
  have hconst_int (c : ℝ) : ∫ _ : Bool, c ∂P = c := by
    rw [integral_const, probReal_univ, one_smul]
  have hnot : ¬ IsCondSubgaussian ℱ P η 1 := fun hsub ↦ by
    have hint : ∫ ω, Real.exp (1 * η 0 ω) ∂P ≤ Real.exp (1 ^ 2 * 1 ^ 2 / 2) := by
      calc ∫ ω, Real.exp (1 * η 0 ω) ∂P
        _ = ∫ ω, P[fun ω' ↦ Real.exp (1 * η 0 ω') | ℱ 0] ω ∂P :=
            (integral_condExp (ℱ.le 0)).symm
        _ ≤ ∫ _ : Bool, Real.exp (1 ^ 2 * 1 ^ 2 / 2) ∂P :=
            integral_mono_ae integrable_condExp (integrable_const _) (hsub.condExp_exp_mul_le 0 1)
        _ = Real.exp (1 ^ 2 * 1 ^ 2 / 2) := hconst_int _
    have hlow : Real.exp 3 ≤ ∫ ω, Real.exp (1 * η 0 ω) ∂P := by
      calc Real.exp 3 = ∫ _ : Bool, Real.exp 3 ∂P := (hconst_int _).symm
        _ ≤ ∫ b, Real.exp (1 * η 0 b) ∂P := integral_mono (integrable_const _)
            (hsub.integrable_exp_mul 0 1) fun b ↦ by cases b <;> simp [η]; norm_num
    linarith [Real.exp_lt_exp.mpr (by norm_num : (1 ^ 2 * 1 ^ 2 / 2 : ℝ) < 3)]
  have hset : {ω : Bool | ∃ n ≤ 1,
      2 * 1 ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / (1 / 2)) <
        selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (selfNormWeightedSum X η n ω)} =
      Set.univ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; refine ⟨1, le_rfl, ?_⟩
    have hV1 : selfNormDesignMatrix V X 1 b = Matrix.diagonal ![2] := by
      ext i j; fin_cases i; fin_cases j; simp [selfNormDesignMatrix_def, V, X]; norm_num
    have hdet1 : (selfNormDesignMatrix V X 1 b).det = 2 := by rw [hV1, Matrix.det_diagonal]; simp
    have hinv1 : (selfNormDesignMatrix V X 1 b)⁻¹ = Matrix.diagonal ![2⁻¹] := by
      rw [hV1]; exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp)
    have hquad_ge : (9 / 2 : ℝ) ≤ selfNormDesignNormSq (selfNormDesignMatrix V X 1 b)
        (selfNormWeightedSum X η 1 b) := by
      rw [selfNormDesignNormSq_eq_dotProduct, hinv1]
      cases b <;> simp [selfNormWeightedSum_def, X, η, dotProduct, Matrix.mulVec_diagonal]
      all_goals norm_num
    have hlog_lt : 2 * 1 ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X 1 b).det / V.det) /
        (1 / 2)) < 9 / 2 := by
      rw [hdet1, Matrix.det_one, div_one, one_pow, mul_one]
      have hsq : (Real.sqrt 2 / (1 / 2)) ^ 2 = 8 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h2log : 2 * Real.log (Real.sqrt 2 / (1 / 2)) = Real.log 8 := by
        calc 2 * Real.log (Real.sqrt 2 / (1 / 2))
          _ = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt 2 / (1 / 2)) := by norm_num
          _ = Real.log ((Real.sqrt 2 / (1 / 2)) ^ 2) := (Real.log_pow _ 2).symm
          _ = Real.log 8 := by rw [hsq]
      rw [h2log, Real.log_lt_iff_lt_exp (by positivity)]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h16 : (16 : ℝ) ≤ Real.exp 4 := by
        calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
          _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
      linarith [Real.exp_lt_exp.mpr (by norm_num : (4 : ℝ) < 9 / 2)]
    exact lt_of_lt_of_le hlog_lt hquad_ge
  refine ⟨P, ℱ, V, X, η, inferInstance, Matrix.PosDef.one, hX, hη_meas,
    by norm_num [η], hnot, ?_⟩
  rw [hset, probReal_univ]; norm_num

end Witnesses

end ProbabilityTheory
