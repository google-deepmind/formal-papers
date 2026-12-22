/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.Conductance
public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Reversible Markov Chain Bernstein Inequality and Weighted $L^2$ Operator Norm

Discrete weighted $L^2(\mu)$ operator norms, canonical finite-state Markov chain bridges to
`TauCeti.Probability.markovChainLaw`, and Paulin's Bernstein concentration inequality and $L^2$
variance bound for additive functionals of finite-state stationary reversible Markov chains.

## Main declarations

- `ProbabilityTheory.stationaryProj`, `ProbabilityTheory.weightedL2Inner`,
  `ProbabilityTheory.weightedL2Norm`, `ProbabilityTheory.weightedL2OpNorm`: stationary projection
  $E_\mu$, $\ell^2(\mu)$ inner product, norm, and operator norm (`weightedL2Norm_mulVec_le`,
  `weightedL2OpNorm_sub_stationaryProj_le_one`).
- `ProbabilityTheory.probVecMeasure`, `ProbabilityTheory.stochasticMatrixKernel`: canonical
  finite-state measure and `Matrix.rowStochastic.toKernel`-backed Markov kernel with reversibility
  and finite-path expectation/probability formulas (`integral_markovChainLaw_prefix`,
  `measureReal_markovChainLaw_prefix`).
- `ProbabilityTheory.reversible_markov_bernstein`,
  `ProbabilityTheory.reversible_markov_bernstein_two_distance`,
  `ProbabilityTheory.reversible_markov_sum_sq_integral_le`: Paulin's reversible Markov chain
  Bernstein inequality, two-distance increment corollary, and $L^2$ variance bound.
- `ProbabilityTheory.twoStateReversibleMatrix`, `ProbabilityTheory.twoStateUniformWeight`,
  `ProbabilityTheory.twoStateReversible_bernstein_witness`: non-vacuity witness on `Fin 2`.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace ProbabilityTheory
/-! ### 1. Stationary Projection, Weighted $L^2(\mu)$ Geometry, and Operator Norm -/
section WeightedL2
variable {V : Type*}
/-- The rank-one stationary projection matrix $E_\mu$ with entries $(E_\mu)_{u,v} = \mu(v)$. -/
def stationaryProj (μ : V → ℝ) : Matrix V V ℝ := Matrix.of fun _ v ↦ μ v
/-- Definitional unfolding of `ProbabilityTheory.stationaryProj`. -/
lemma stationaryProj_def (μ : V → ℝ) : stationaryProj μ = Matrix.of fun _ v ↦ μ v := rfl
@[simp, grind =] lemma stationaryProj_apply (μ : V → ℝ) (u v : V) :
    stationaryProj μ u v = μ v := rfl
lemma stationaryProj_mulVec [Fintype V] (μ f : V → ℝ) (u : V) :
    (stationaryProj μ).mulVec f u = ∑ v : V, μ v * f v := by
  simp [Matrix.mulVec, dotProduct, stationaryProj_apply]
lemma stationaryProj_mul_self [Fintype V] {μ : V → ℝ} (hμ_sum : ∑ v : V, μ v = 1) :
    stationaryProj μ * stationaryProj μ = stationaryProj μ := by
  ext u v; simp [Matrix.mul_apply, stationaryProj_apply, ← Finset.sum_mul, hμ_sum]
lemma mul_stationaryProj_of_row_sum [Fintype V] {A : Matrix V V ℝ} (μ : V → ℝ)
    (hA_row : ∀ u, ∑ v : V, A u v = 1) : A * stationaryProj μ = stationaryProj μ := by
  ext u v; simp [Matrix.mul_apply, stationaryProj_apply, ← Finset.sum_mul, hA_row u]
lemma stationaryProj_mul_of_invariant [Fintype V] {A : Matrix V V ℝ} {μ : V → ℝ}
    (hinv : ∀ v, ∑ u : V, μ u * A u v = μ v) : stationaryProj μ * A = stationaryProj μ := by
  ext u v; simp [Matrix.mul_apply, stationaryProj_apply, hinv v]
lemma stationaryProj_mul_pow [Fintype V] [DecidableEq V] {μ : V → ℝ} {A : Matrix V V ℝ}
    (hinv : ∀ v, ∑ u : V, μ u * A u v = μ v) (k : ℕ) :
    stationaryProj μ * A ^ k = stationaryProj μ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, stationaryProj_mul_of_invariant hinv]
lemma invariant_of_reversible [Fintype V] {A : Matrix V V ℝ} {μ : V → ℝ}
    (hA_row : ∀ u, ∑ v : V, A u v = 1) (hA_rev : ∀ u v, μ u * A u v = μ v * A v u) :
    ∀ v, ∑ u : V, μ u * A u v = μ v := fun v ↦ by
  rw [Finset.sum_congr rfl fun u _ ↦ hA_rev u v, ← Finset.mul_sum, hA_row v, mul_one]
/-- The discrete $\mu$-weighted inner product
$\langle f, g \rangle_\mu = \sum_v \mu(v) f(v) g(v)$. -/
def weightedL2Inner [Fintype V] (μ : V → ℝ) (f g : V → ℝ) : ℝ := ∑ v : V, μ v * f v * g v
/-- Definitional unfolding of `ProbabilityTheory.weightedL2Inner`. -/
lemma weightedL2Inner_def [Fintype V] (μ : V → ℝ) (f g : V → ℝ) :
    weightedL2Inner μ f g = ∑ v : V, μ v * f v * g v := rfl
lemma weightedL2Inner_comm [Fintype V] (μ : V → ℝ) (f g : V → ℝ) :
    weightedL2Inner μ f g = weightedL2Inner μ g f := Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] lemma weightedL2Inner_zero_left [Fintype V] (μ : V → ℝ) (g : V → ℝ) :
    weightedL2Inner μ 0 g = 0 := by simp [weightedL2Inner_def]
@[simp, grind =] lemma weightedL2Inner_zero_right [Fintype V] (μ : V → ℝ) (f : V → ℝ) :
    weightedL2Inner μ f 0 = 0 := by simp [weightedL2Inner_def]
lemma weightedL2Inner_self [Fintype V] (μ : V → ℝ) (f : V → ℝ) :
    weightedL2Inner μ f f = ∑ v : V, μ v * (f v) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
/-- The discrete $\mu$-weighted $L^2$ norm $\|f\|_{L^2(\mu)} = \sqrt{\sum_v \mu(v) f(v)^2}$. -/
def weightedL2Norm [Fintype V] (μ : V → ℝ) (f : V → ℝ) : ℝ :=
  Real.sqrt (∑ v : V, μ v * (f v) ^ 2)
/-- Definitional unfolding of `ProbabilityTheory.weightedL2Norm`. -/
lemma weightedL2Norm_def [Fintype V] (μ : V → ℝ) (f : V → ℝ) :
    weightedL2Norm μ f = Real.sqrt (∑ v : V, μ v * (f v) ^ 2) := rfl
@[simp, grind =] lemma weightedL2Norm_zero [Fintype V] (μ : V → ℝ) : weightedL2Norm μ 0 = 0 := by
  simp [weightedL2Norm_def]
lemma weightedL2Norm_nonneg [Fintype V] (μ : V → ℝ) (f : V → ℝ) : 0 ≤ weightedL2Norm μ f :=
  Real.sqrt_nonneg _
lemma weightedL2Norm_sq [Fintype V] {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (f : V → ℝ) :
    (weightedL2Norm μ f) ^ 2 = ∑ v : V, μ v * (f v) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun v _ ↦ mul_nonneg (hμ_nonneg v) (sq_nonneg _))
lemma weightedL2Norm_smul [Fintype V] (μ : V → ℝ) (c : ℝ) (f : V → ℝ) :
    weightedL2Norm μ (c • f) = |c| * weightedL2Norm μ f := by
  rw [weightedL2Norm_def, weightedL2Norm_def,
    show (∑ v : V, μ v * ((c • f) v) ^ 2) = c ^ 2 * ∑ v : V, μ v * (f v) ^ 2 from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
lemma weightedL2Norm_neg [Fintype V] (μ : V → ℝ) (f : V → ℝ) :
    weightedL2Norm μ (-f) = weightedL2Norm μ f := by simpa using weightedL2Norm_smul μ (-1) f
/-- Cauchy–Schwarz inequality for `ProbabilityTheory.weightedL2Inner`. -/
theorem abs_weightedL2Inner_le [Fintype V] {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v)
    (f g : V → ℝ) : |weightedL2Inner μ f g| ≤ weightedL2Norm μ f * weightedL2Norm μ g := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (weightedL2Norm_nonneg μ f) (weightedL2Norm_nonneg μ g))
  rw [mul_pow, weightedL2Norm_sq hμ_nonneg, weightedL2Norm_sq hμ_nonneg, weightedL2Inner_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun v : V ↦ Real.sqrt (μ v) * f v) (fun v : V ↦ Real.sqrt (μ v) * g v)
  have h2 : ∀ h : V → ℝ, (∑ v : V, (Real.sqrt (μ v) * h v) ^ 2) = ∑ v : V, μ v * (h v) ^ 2 :=
    fun h ↦ Finset.sum_congr rfl fun v _ ↦ by rw [mul_pow, Real.sq_sqrt (hμ_nonneg v)]
  rwa [show (∑ v : V, Real.sqrt (μ v) * f v * (Real.sqrt (μ v) * g v)) =
      ∑ v : V, μ v * f v * g v from Finset.sum_congr rfl fun v _ ↦ by
        rw [show Real.sqrt (μ v) * f v * (Real.sqrt (μ v) * g v) =
          (Real.sqrt (μ v) * Real.sqrt (μ v)) * f v * g v by ring,
          Real.mul_self_sqrt (hμ_nonneg v)], h2 f, h2 g] at hcs
/-- The $L^2(\mu) \to L^2(\mu)$ operator norm of a finite matrix `M`. -/
def weightedL2OpNorm [Fintype V] (μ : V → ℝ) (M : Matrix V V ℝ) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ f : V → ℝ, weightedL2Norm μ f ≤ 1 ∧ r = weightedL2Norm μ (M.mulVec f)})
/-- Definitional unfolding of `ProbabilityTheory.weightedL2OpNorm`. -/
lemma weightedL2OpNorm_def [Fintype V] (μ : V → ℝ) (M : Matrix V V ℝ) :
    weightedL2OpNorm μ M = sSup (insert 0
      {r : ℝ | ∃ f : V → ℝ, weightedL2Norm μ f ≤ 1 ∧ r = weightedL2Norm μ (M.mulVec f)}) := rfl
lemma bddAbove_weightedL2OpNorm_set [Fintype V] {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v)
    {M : Matrix V V ℝ} (hnull : ∀ u v, 0 < μ u → μ v = 0 → M u v = 0) :
    BddAbove (insert (0 : ℝ) {r : ℝ | ∃ f : V → ℝ, weightedL2Norm μ f ≤ 1 ∧
      r = weightedL2Norm μ (M.mulVec f)}) := by
  classical
  refine ⟨max 0 (Real.sqrt (∑ u : V, μ u *
      ∑ v : V, if 0 < μ v then (M u v) ^ 2 / μ v else 0)), ?_⟩
  rintro r (rfl | ⟨f, hf, rfl⟩)
  · exact le_max_left _ _
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun u _ ↦ ?_)) (le_max_right _ _)
  by_cases hμu : μ u = 0
  · simp [hμu]
  refine mul_le_mul_of_nonneg_left ?_ (hμ_nonneg u)
  rw [show M.mulVec f u =
      ∑ v : V, (if 0 < μ v then M u v / Real.sqrt (μ v) else 0) * (Real.sqrt (μ v) * f v) from
    Finset.sum_congr rfl fun v _ ↦ by
      by_cases hμv : 0 < μ v
      · simp only [hμv, ↓reduceIte]; field_simp [(Real.sqrt_pos.mpr hμv).ne']
      · simp [hμv, hnull u v (lt_of_le_of_ne (hμ_nonneg u) (Ne.symm hμu))
          (le_antisymm (not_lt.mp hμv) (hμ_nonneg v))]]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun v : V ↦ if 0 < μ v then M u v / Real.sqrt (μ v) else 0)
    (fun v : V ↦ Real.sqrt (μ v) * f v)
  rw [show (∑ v : V, (if 0 < μ v then M u v / Real.sqrt (μ v) else 0) ^ 2) =
      ∑ v : V, if 0 < μ v then (M u v) ^ 2 / μ v else 0 from Finset.sum_congr rfl fun v _ ↦ by
        split_ifs <;> simp [div_pow, Real.sq_sqrt (hμ_nonneg v)],
    show (∑ v : V, (Real.sqrt (μ v) * f v) ^ 2) = (weightedL2Norm μ f) ^ 2 from by
      rw [weightedL2Norm_sq hμ_nonneg]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [mul_pow, Real.sq_sqrt (hμ_nonneg v)]] at hcs
  exact (le_trans hcs (mul_le_mul_of_nonneg_left (by nlinarith [weightedL2Norm_nonneg μ f])
    (Finset.sum_nonneg fun v _ ↦ by
      split_ifs <;> [exact div_nonneg (sq_nonneg _) (hμ_nonneg v); exact le_rfl]))).trans_eq
    (mul_one _)
lemma weightedL2OpNorm_nonneg [Fintype V] {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v)
    {M : Matrix V V ℝ} (hnull : ∀ u v, 0 < μ u → μ v = 0 → M u v = 0) :
    0 ≤ weightedL2OpNorm μ M :=
  le_csSup (bddAbove_weightedL2OpNorm_set hμ_nonneg hnull) (Set.mem_insert 0 _)
/-- A matrix preserving `μ`-null vectors is bounded in `weightedL2Norm` by its
`weightedL2OpNorm`. -/
theorem weightedL2Norm_mulVec_le [Fintype V] {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v)
    {M : Matrix V V ℝ} (hnull : ∀ u v, 0 < μ u → μ v = 0 → M u v = 0) (f : V → ℝ) :
    weightedL2Norm μ (M.mulVec f) ≤ weightedL2OpNorm μ M * weightedL2Norm μ f := by
  by_cases hf : weightedL2Norm μ f = 0
  · have hzero : ∀ v, 0 < μ v → f v = 0 := fun v hv ↦ by
      have ht := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        mul_nonneg (hμ_nonneg w) (sq_nonneg _)).mp
        (by rw [← weightedL2Norm_sq hμ_nonneg, hf, zero_pow two_ne_zero]) v (Finset.mem_univ v)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left hv.ne')
    rw [hf, mul_zero, weightedL2Norm_def,
      show ∑ u : V, μ u * (M.mulVec f u) ^ 2 = 0 from Finset.sum_eq_zero fun u _ ↦ by
        by_cases hμu : μ u = 0
        · simp [hμu]
        rw [show M.mulVec f u = 0 from Finset.sum_eq_zero fun v _ ↦ by
          by_cases hμv : μ v = 0
          · simp [hnull u v (lt_of_le_of_ne (hμ_nonneg u) (Ne.symm hμu)) hμv]
          · simp [hzero v (lt_of_le_of_ne (hμ_nonneg v) (Ne.symm hμv))]]; simp, Real.sqrt_zero]
  · have hf_pos : 0 < weightedL2Norm μ f := lt_of_le_of_ne (weightedL2Norm_nonneg μ f) (Ne.symm hf)
    have hle : weightedL2Norm μ (M.mulVec ((weightedL2Norm μ f)⁻¹ • f)) ≤ weightedL2OpNorm μ M :=
      le_csSup (bddAbove_weightedL2OpNorm_set hμ_nonneg hnull) (Set.mem_insert_of_mem 0
        ⟨_, by rw [weightedL2Norm_smul, abs_of_pos (inv_pos.mpr hf_pos), inv_mul_cancel₀ hf], rfl⟩)
    rw [Matrix.mulVec_smul, weightedL2Norm_smul, abs_of_pos (inv_pos.mpr hf_pos)] at hle
    exact (mul_le_mul_of_nonneg_right hle hf_pos.le).trans_eq' (by field_simp [hf])
lemma weightedL2OpNorm_le_of_mulVec_le [Fintype V] {μ : V → ℝ} {M : Matrix V V ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ f : V → ℝ, weightedL2Norm μ (M.mulVec f) ≤ C * weightedL2Norm μ f) :
    weightedL2OpNorm μ M ≤ C := by
  rw [weightedL2OpNorm_def]; refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨f, hf, rfl⟩)
  · exact hC
  · exact le_trans (hbound f) (by nlinarith [weightedL2Norm_nonneg μ f])
/-- For any reversible row-stochastic matrix `A`, the operator norm of `A - E_μ` on $L^2(\mu)$
is at most `1`. -/
theorem weightedL2OpNorm_sub_stationaryProj_le_one [Fintype V] {μ : V → ℝ}
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hA_rev : ∀ u v, μ u * A u v = μ v * A v u) :
    weightedL2OpNorm μ (A - stationaryProj μ) ≤ 1 := by
  have hinv := invariant_of_reversible hA_row hA_rev
  refine weightedL2OpNorm_le_of_mulVec_le zero_le_one fun f ↦ ?_
  rw [one_mul, weightedL2Norm_def, weightedL2Norm_def]; refine Real.sqrt_le_sqrt ?_
  let c : ℝ := ∑ v : V, μ v * f v; let g : V → ℝ := fun v ↦ f v - c
  rw [show (A - stationaryProj μ).mulVec f = A.mulVec g from by
    ext u; rw [Matrix.sub_mulVec, Pi.sub_apply, stationaryProj_mulVec]
    simp only [Matrix.mulVec, dotProduct, g]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hA_row u, one_mul]; rfl]
  have hpt : ∀ u : V, (A.mulVec g u) ^ 2 ≤ ∑ v : V, A u v * (g v) ^ 2 := fun u ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun v : V ↦ Real.sqrt (A u v)) (fun v : V ↦ Real.sqrt (A u v) * g v)
    rwa [show (∑ v : V, Real.sqrt (A u v) * (Real.sqrt (A u v) * g v)) = A.mulVec g u from
          Finset.sum_congr rfl fun v _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hA_nonneg u v)],
        show (∑ v : V, (Real.sqrt (A u v)) ^ 2) = 1 from by
          simpa [Real.sq_sqrt (hA_nonneg u _)] using hA_row u,
        show (∑ v : V, (Real.sqrt (A u v) * g v) ^ 2) = ∑ v : V, A u v * (g v) ^ 2 from
          Finset.sum_congr rfl fun v _ ↦ by rw [mul_pow, Real.sq_sqrt (hA_nonneg u v)],
        one_mul] at hcs
  have hstep : ∑ u : V, μ u * (A.mulVec g u) ^ 2 ≤ ∑ v : V, μ v * (g v) ^ 2 :=
    (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hpt u) (hμ_nonneg u)).trans_eq (by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [← hinv v, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hvar : ∑ v : V, μ v * (g v) ^ 2 = (∑ v : V, μ v * (f v) ^ 2) - c ^ 2 := by
    simp_rw [show ∀ v : V, μ v * (g v) ^ 2 = μ v * (f v) ^ 2 - 2 * c * (μ v * f v) + c ^ 2 * μ v
      from fun v ↦ by simp only [g]; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hμ_sum]
    change (∑ v : V, μ v * (f v) ^ 2) - 2 * c * c + c ^ 2 * 1 = _; ring
  nlinarith [sq_nonneg c]

end WeightedL2

/-! ### 2. Canonical Finite-State Measure, Markov Kernel, and Path Law Bridges -/

section MarkovBridge

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Canonical finite-state probability measure associated with a probability weight vector `μ`. -/
def probVecMeasure (μ : V → ℝ) (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1) :
    Measure V :=
  (PMF.ofFintype (fun v ↦ ENNReal.ofReal (μ v)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hμ_nonneg v), hμ_sum,
      ENNReal.ofReal_one])).toMeasure

instance probVecMeasure_isProbabilityMeasure (μ : V → ℝ)
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1) :
    IsProbabilityMeasure (probVecMeasure μ hμ_nonneg hμ_sum) :=
  PMF.toMeasure.isProbabilityMeasure _
@[simp] lemma probVecMeasure_apply_singleton (μ : V → ℝ)
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1) (v : V) :
    probVecMeasure μ hμ_nonneg hμ_sum {v} = ENNReal.ofReal (μ v) := by
  simp [probVecMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v),
    PMF.ofFintype_apply]
@[simp] lemma probVecMeasure_real_singleton (μ : V → ℝ)
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1) (v : V) :
    (probVecMeasure μ hμ_nonneg hμ_sum).real {v} = μ v := by
  rw [Measure.real, probVecMeasure_apply_singleton, ENNReal.toReal_ofReal (hμ_nonneg v)]
lemma stationaryMean_probVecMeasure (μ : V → ℝ)
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1) (f : V → ℝ) :
    Kernel.stationaryMean (probVecMeasure μ hμ_nonneg hμ_sum) f = ∑ v : V, μ v * f v := by
  simp [Kernel.stationaryMean_def]
lemma stationaryInner_probVecMeasure (μ : V → ℝ)
    (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1) (f g : V → ℝ) :
    Kernel.stationaryInner (probVecMeasure μ hμ_nonneg hμ_sum) f g = weightedL2Inner μ f g := by
  simp only [Kernel.stationaryInner_def, probVecMeasure_real_singleton, weightedL2Inner_def]

/-- Canonical Markov kernel associated with a real row-stochastic matrix `A`, built via
`Matrix.rowStochastic.toKernel`. -/
def stochasticMatrixKernel [DecidableEq V] (A : Matrix V V ℝ)
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1) : Kernel V V :=
  Matrix.rowStochastic.toKernel
    ⟨Matrix.of fun u v ↦ (⟨A u v, hA_nonneg u v⟩ : ℝ≥0),
      Matrix.mem_rowStochastic_iff_sum.2
        ⟨fun u v ↦ NNReal.coe_le_coe.mp (hA_nonneg u v), fun u ↦
          NNReal.coe_injective (by simp only [NNReal.coe_sum, NNReal.coe_one]; exact hA_row u)⟩⟩

instance stochasticMatrixKernel_isMarkovKernel [DecidableEq V] (A : Matrix V V ℝ)
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1) :
    IsMarkovKernel (stochasticMatrixKernel A hA_nonneg hA_row) := by
  dsimp only [stochasticMatrixKernel]; infer_instance
@[simp] lemma stochasticMatrixKernel_apply_singleton [DecidableEq V] (A : Matrix V V ℝ)
    (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1) (u v : V) :
    stochasticMatrixKernel A hA_nonneg hA_row u {v} = ENNReal.ofReal (A u v) := by
  rw [stochasticMatrixKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal (hA_nonneg u v)]; rfl
lemma isReversible_stochasticMatrixKernel_probVecMeasure [DecidableEq V]
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hA_rev : ∀ u v, μ u * A u v = μ v * A v u) :
    (stochasticMatrixKernel A hA_nonneg hA_row).IsReversible
      (probVecMeasure μ hμ_nonneg hμ_sum) := by
  rw [Kernel.isReversible_iff_isSymm_diagonal_mul, Matrix.IsSymm.ext_iff]
  intro u v; apply NNReal.coe_injective
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Kernel.toMatrix_apply, probVecMeasure_apply_singleton,
    stochasticMatrixKernel_apply_singleton, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.toReal_ofReal (hμ_nonneg _), ENNReal.toReal_ofReal (hA_nonneg _ _)]
  exact hA_rev v u

/-- Exact finite-path expectation formula for `TauCeti.Probability.markovChainLaw` on a finite
state space. -/
theorem integral_markovChainLaw_prefix [DecidableEq V]
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (m : ℕ) (G : (Fin (m + 1) → V) → ℝ) :
    ∫ ω, G (fun i : Fin (m + 1) ↦ ω i)
      ∂(TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ_nonneg hμ_sum)
        (stochasticMatrixKernel A hA_nonneg hA_row)) =
      ∑ p : Fin (m + 1) → V, (μ (p 0) * ∏ i : Fin m, A (p i.castSucc) (p i.succ)) * G p := by
  have hproj : Measurable (fun (ω : ℕ → V) (i : Fin (m + 1)) ↦ ω i) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.val
  rw [← integral_map hproj.aemeasurable (Measurable.of_discrete (f := G)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_eq_mul]; congr 1
  rw [Measure.real, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
  simp only [probVecMeasure_apply_singleton, stochasticMatrixKernel_apply_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hA_nonneg _ _), ← ENNReal.ofReal_mul (hμ_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (hμ_nonneg _) (Finset.prod_nonneg fun i _ ↦ hA_nonneg _ _))]

/-- Exact finite-path probability formula for `TauCeti.Probability.markovChainLaw` on a finite
state space. -/
theorem measureReal_markovChainLaw_prefix [DecidableEq V]
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (m : ℕ) (E : Set (Fin (m + 1) → V)) :
    (TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ_nonneg hμ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)).real {ω | (fun i : Fin (m + 1) ↦ ω i) ∈ E} =
      ∑ p : Fin (m + 1) → V,
        E.indicator (fun p ↦ μ (p 0) * ∏ i : Fin m, A (p i.castSucc) (p i.succ)) p := by
  let P := TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ_nonneg hμ_sum)
    (stochasticMatrixKernel A hA_nonneg hA_row)
  let proj : (ℕ → V) → (Fin (m + 1) → V) := fun ω i ↦ ω i
  have hpre : MeasurableSet {ω | proj ω ∈ E} :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.val) MeasurableSet.of_discrete
  have hind : P.real {ω | proj ω ∈ E} = ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) (proj ω) ∂P := by
    rw [show (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) (proj ω)) =
        {ω | proj ω ∈ E}.indicator (fun _ ↦ (1 : ℝ)) from by
      ext ω; by_cases h : proj ω ∈ E <;> simp [h],
      integral_indicator_const _ hpre, smul_eq_mul, mul_one]
  rw [hind, integral_markovChainLaw_prefix hμ_nonneg hμ_sum hA_nonneg hA_row m]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p ∈ E <;> simp [hp]
end MarkovBridge
/-! ### 3. Elementary Exponential and Schur-Complement Estimates -/
section AnalyticHelpers

private lemma exp_sub_one_le_div {t : ℝ} (ht : t < 1) : Real.exp t - 1 ≤ t / (1 - t) := by
  have h1 : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos t) (sub_pos.mpr ht), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-t)]
  linarith [show (1 - t)⁻¹ - 1 = t / (1 - t) by field_simp [(sub_pos.mpr ht).ne']; ring]
private lemma exp_sub_one_sq_le_sq_div {u t : ℝ} (hut : |u| ≤ t) (ht : t < 1) :
    (Real.exp u - 1) ^ 2 ≤ u ^ 2 / (1 - t) ^ 2 := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht
  have habs : |Real.exp u - 1| ≤ |u| / (1 - t) := by
    by_cases hu : u ≤ 0
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu)), abs_of_nonpos hu,
        le_div_iff₀ h1]; nlinarith [Real.add_one_le_exp u, abs_nonneg u]
    · push Not at hu
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu.le)), abs_of_pos hu]
      exact le_trans (exp_sub_one_le_div (lt_of_le_of_lt (le_trans (le_abs_self u) hut) ht))
        (div_le_div_of_nonneg_left hu.le h1 (by linarith [le_abs_self u]))
  simpa [div_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
private lemma exp_sub_one_sub_le_sq_div {u t : ℝ} (hut : |u| ≤ t) (ht : t < 1) :
    Real.exp u - 1 - u ≤ u ^ 2 / (2 * (1 - t)) := by
  have h1 : 0 < 1 - t := sub_pos.mpr ht
  have hderiv : ∀ (c x : ℝ),
      deriv (fun y : ℝ ↦ y ^ 2 / (2 * c) - Real.exp y + 1 + y) x = x / c - Real.exp x + 1 :=
    fun c x ↦ (by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * c)) (x / c) x :=
        ((hasDerivAt_pow 2 x).div_const (2 * c)).congr_deriv (by
          by_cases hc : c = 0 <;> [simp [hc]; (field_simp [hc]; ring)])
      simpa [Pi.add_def, Pi.sub_def] using
        ((hsq.sub (Real.hasDerivAt_exp x)).add_const 1).add (hasDerivAt_id' x) :
        HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * c) - Real.exp y + 1 + y)
          (x / c - Real.exp x + 1) x).deriv
  by_cases hu : u ≤ 0
  · have h0 := (antitone_of_deriv_nonpos (f := fun y : ℝ ↦ y ^ 2 / (2 * 1) - Real.exp y + 1 + y)
      (by fun_prop) fun x ↦ by rw [hderiv 1 x, div_one]; linarith [Real.add_one_le_exp x]) hu
    simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, add_zero] at h0
    have hle : u ^ 2 / (2 * 1) ≤ u ^ 2 / (2 * (1 - t)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg u, le_trans (abs_nonneg u) hut]
    linarith
  · push Not at hu
    have hge := (monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (f := fun y : ℝ ↦ y ^ 2 / (2 * (1 - t)) - Real.exp y + 1 + y) (by fun_prop) (by fun_prop)
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [hderiv (1 - t) x]
        linarith [le_trans (exp_sub_one_le_div (lt_trans hx.2 ht))
          (div_le_div_of_nonneg_left hx.1.le h1 (by linarith [hx.2]))])
      ⟨le_rfl, le_trans (abs_nonneg u) hut⟩ ⟨hu.le, le_trans (le_abs_self u) hut⟩ hu.le
    simp only [zero_pow two_ne_zero, zero_div, Real.exp_zero, zero_sub, neg_add_cancel,
      add_zero] at hge
    linarith
private lemma schur_coeff_ineq {lam t : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (ht0 : 0 ≤ t) (ht : 5 * t < 1 - lam ^ 2) :
    (1 - lam + lam * t) / (1 - lam) *
      (1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t))) ≤
      2 / (1 - lam ^ 2 - 5 * t) := by
  set α : ℝ := 1 - lam ^ 2; set u : ℝ := 1 - lam; set c : ℝ := t / α
  have hu0 : 0 < u := sub_pos.mpr hlam1
  have hα_eq : α = u * (2 - u) := by simp only [α, u]; ring
  have hα_pos : 0 < α := by simp only [α]; nlinarith
  have hc0 : 0 ≤ c := div_nonneg ht0 hα_pos.le
  have ht_eq : t = c * α := (div_mul_cancel₀ t hα_pos.ne').symm
  have hc5 : 5 * c < 1 := by
    rw [show 5 * c = 5 * t / α by simp only [c]; ring, div_lt_one hα_pos]; exact ht
  have ht_le_c : t ≤ c := by rw [ht_eq]; simp only [α]; nlinarith
  have h1t : 0 < 1 - t := by linarith
  have h12c : 0 < 1 - 2 * c := by linarith
  have h15c : 0 < 1 - 5 * c := by linarith
  have h1_lam_t : u * (1 - 2 * c) ≤ 1 - lam - t := by
    rw [ht_eq, hα_eq, show 1 - lam - c * (u * (2 - u)) = u * (1 - c * (2 - u)) by
      simp only [u]; ring]; nlinarith
  have h1_lam_t_pos : 0 < 1 - lam - t := lt_of_lt_of_le (mul_pos hu0 h12c) h1_lam_t
  rw [show (1 - lam + lam * t) / (1 - lam) *
      (1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t))) =
      ((1 - lam + lam * t) * (1 + lam - t)) / (2 * (1 - lam) * (1 - t) * (1 - lam - t)) by
        field_simp [hu0.ne', h1t.ne', h1_lam_t_pos.ne']; ring,
    div_le_div_iff₀ (by positivity) (sub_pos.mpr ht)]
  have hbound1 : 1 - lam + lam * t ≤ u * (1 + 2 * c) := by
    have h1 : 1 - lam + lam * t ≤ u + t := by simp only [u]; nlinarith
    have h2 : u + t = u * (1 + c * (2 - u)) := by rw [ht_eq, hα_eq]; ring
    nlinarith
  calc (1 - lam + lam * t) * (1 + lam - t) * (α - 5 * t)
      ≤ u ^ 2 * (2 - u) ^ 2 * (1 - 5 * c) * (1 + 2 * c) := by
        rw [show α - 5 * t = u * (2 - u) * (1 - 5 * c) by rw [ht_eq, hα_eq]; ring]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul hbound1 (show 1 + lam - t ≤ 2 - u by
            simp only [u]; linarith) (by linarith) (by nlinarith))
          (mul_nonneg (mul_nonneg hu0.le (by simp only [u]; linarith)) h15c.le)).trans_eq (by ring)
    _ ≤ 4 * u ^ 2 * (1 - c) * (1 - 2 * c) := by
        have h1 := mul_le_mul_of_nonneg_right (show (2 - u) ^ 2 ≤ 4 by simp only [u]; nlinarith)
          (mul_nonneg (sq_nonneg u) (mul_nonneg h15c.le (show 0 ≤ 1 + 2 * c by linarith)))
        have h2 := mul_le_mul_of_nonneg_left
          (show (1 - 5 * c) * (1 + 2 * c) ≤ (1 - c) * (1 - 2 * c) by nlinarith)
          (by positivity : 0 ≤ 4 * u ^ 2)
        linarith
    _ ≤ 2 * (2 * (1 - lam) * (1 - t) * (1 - lam - t)) := by
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul (show 1 - c ≤ 1 - t by linarith) h1_lam_t (mul_pos hu0 h12c).le h1t.le)
          (by positivity : 0 ≤ 4 * u)
        simp only [u] at this ⊢; linarith

end AnalyticHelpers

/-! ### 4. Spectral Factorization, One-Step Schur Bound, and MGF Submultiplicativity -/

section SpectralMGF

section BasicVec

variable {S : Type*} [Fintype S]

private lemma dotProduct_mulVec_symm {M : Matrix S S ℝ} (hM : Mᵀ = M) (x y : S → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct (M *ᵥ x) y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]
private lemma dotProduct_self_nonneg (x : S → ℝ) : 0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun s _ ↦ mul_self_nonneg (x s)
private lemma abs_dotProduct_le_sqrt (x y : S → ℝ) :
    |dotProduct x y| ≤ Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (dotProduct_self_nonneg x), Real.sq_sqrt (dotProduct_self_nonneg y)]
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
private lemma symm_psd_norm_le_of_dual_quad {B_sqrt D_half : Matrix S S ℝ}
    (hBs : B_sqrtᵀ = B_sqrt) (hDh : D_halfᵀ = D_half) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ y : S → ℝ,
      dotProduct y ((D_half * (B_sqrt * B_sqrt) * D_half) *ᵥ y) ≤ C * dotProduct y y)
    (x : S → ℝ) :
    dotProduct ((B_sqrt * (D_half * D_half) * B_sqrt) *ᵥ x)
      ((B_sqrt * (D_half * D_half) * B_sqrt) *ᵥ x) ≤ C ^ 2 * dotProduct x x := by
  let T : Matrix S S ℝ := D_half * B_sqrt
  have hTt : Tᵀ = B_sqrt * D_half := by simp only [T, Matrix.transpose_mul, hBs, hDh]
  have hTt_bound : ∀ y : S → ℝ, dotProduct (Tᵀ *ᵥ y) (Tᵀ *ᵥ y) ≤ C * dotProduct y y := fun y ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, dotProduct_comm,
      show T * Tᵀ = D_half * (B_sqrt * B_sqrt) * D_half by simp only [T, hTt, Matrix.mul_assoc]]
    exact hquad y
  have hT_bound : ∀ z : S → ℝ, dotProduct (T *ᵥ z) (T *ᵥ z) ≤ C * dotProduct z z := fun z ↦ by
    by_cases h0 : dotProduct (T *ᵥ z) (T *ᵥ z) = 0
    · rw [h0]; exact mul_nonneg hC (dotProduct_self_nonneg z)
    have hpos : 0 < dotProduct (T *ᵥ z) (T *ᵥ z) :=
      lt_of_le_of_ne (dotProduct_self_nonneg _) (Ne.symm h0)
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_le_sqrt z (Tᵀ *ᵥ (T *ᵥ z))) 2
    rw [sq_abs, show dotProduct z (Tᵀ *ᵥ (T *ᵥ z)) = dotProduct (T *ᵥ z) (T *ᵥ z) from by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          dotProduct_comm], mul_pow, Real.sq_sqrt (dotProduct_self_nonneg _),
      Real.sq_sqrt (dotProduct_self_nonneg _)] at hsq1
    have := le_trans hsq1
      (mul_le_mul_of_nonneg_left (hTt_bound (T *ᵥ z)) (dotProduct_self_nonneg z))
    nlinarith
  rw [show B_sqrt * (D_half * D_half) * B_sqrt = Tᵀ * T by simp only [T, hTt, Matrix.mul_assoc],
    ← Matrix.mulVec_mulVec]
  exact (le_trans (hTt_bound (T *ᵥ x)) (mul_le_mul_of_nonneg_left (hT_bound x) hC)).trans_eq
    (by ring)
private lemma schur_sum_le_one {w g : S → ℝ} {lam r M : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hw_norm : ∑ s : S, (w s) ^ 2 = 1)
    (hmean : ∑ s : S, (w s) ^ 2 * g s = 0) (hbound : ∀ s : S, |g s| ≤ M)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (ht : 5 * (r * M) < 1 - lam ^ 2) :
    let σ_sq : ℝ := ∑ s : S, (w s) ^ 2 * (g s) ^ 2
    let δ : ℝ := 2 * σ_sq * r ^ 2 / (1 - lam ^ 2 - 5 * (r * M))
    (∀ s : S, 0 < (1 + δ) - lam * Real.exp (r * g s)) ∧
      (1 - lam) * ∑ s : S, (w s) ^ 2 * Real.exp (r * g s) /
        ((1 + δ) - lam * Real.exp (r * g s)) ≤ 1 := by
  intro σ_sq δ; set t : ℝ := r * M; set K : ℝ := 1 + δ; set D0 : ℝ := 1 - lam + δ
  have ht0 : 0 ≤ t := mul_nonneg hr hM
  have ht_lt1 : t < 1 := by nlinarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht_lt1
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1lam_t : 0 < 1 - lam - t := by nlinarith
  have hσ_nonneg : 0 ≤ σ_sq := Finset.sum_nonneg fun s _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hδ_nonneg : 0 ≤ δ := div_nonneg (by positivity) (sub_pos.mpr ht).le
  have hD0_pos : 0 < D0 := by positivity
  have hu_le : ∀ s : S, |r * g s| ≤ t := fun s ↦ by
    rw [abs_mul, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left (hbound s) hr
  have hDs_ge : ∀ s : S, (1 - lam - t) / (1 - t) ≤ K - lam * Real.exp (r * g s) := fun s ↦ by
    have hx := le_trans (sub_le_sub_right
      (Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hu_le s))) 1) (exp_sub_one_le_div ht_lt1)
    rw [show (1 - lam - t) / (1 - t) = (1 - lam) - lam * (t / (1 - t)) by
      field_simp [h1t.ne']; ring]
    have := mul_le_mul_of_nonneg_left hx hlam0
    linarith [show K - lam * Real.exp (r * g s) = (1 - lam) + δ - lam * (Real.exp (r * g s) - 1) by
      simp only [K]; ring]
  have hDs_pos : ∀ s : S, 0 < K - lam * Real.exp (r * g s) := fun s ↦
    lt_of_lt_of_le (div_pos h1lam_t h1t) (hDs_ge s)
  refine ⟨hDs_pos, ?_⟩
  suffices hsum_le : ∑ s : S, (w s) ^ 2 *
      ((1 - lam) * Real.exp (r * g s) / (K - lam * Real.exp (r * g s)) - 1) ≤ 0 by
    have hexp : ∑ s : S, (w s) ^ 2 *
        ((1 - lam) * Real.exp (r * g s) / (K - lam * Real.exp (r * g s)) - 1) =
        (1 - lam) * (∑ s : S, (w s) ^ 2 * Real.exp (r * g s) /
          (K - lam * Real.exp (r * g s))) - 1 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw_norm, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hsplit : ∀ s : S, (1 - lam) * Real.exp (r * g s) / (K - lam * Real.exp (r * g s)) - 1 =
      (1 / D0) * ((Real.exp (r * g s) - 1) +
        lam * (Real.exp (r * g s) - 1) ^ 2 / (K - lam * Real.exp (r * g s)) -
        δ * (D0 / (K - lam * Real.exp (r * g s)))) := fun s ↦ by
    field_simp [hD0_pos.ne', (hDs_pos s).ne']
    rw [show K - lam * Real.exp (r * g s) = D0 - lam * (Real.exp (r * g s) - 1) by
      simp only [K, D0]; ring]; simp only [D0]; ring
  simp_rw [hsplit, ← mul_assoc, mul_comm _ (1 / D0), mul_assoc, ← Finset.mul_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hD0_pos.le) ?_
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hterm1 : ∑ s : S, (w s) ^ 2 * (Real.exp (r * g s) - 1) ≤ r ^ 2 * σ_sq / (2 * (1 - t)) := by
    rw [show ∑ s : S, (w s) ^ 2 * (Real.exp (r * g s) - 1) =
        ∑ s : S, (w s) ^ 2 * (Real.exp (r * g s) - 1 - r * g s) from by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [show ∑ s : S, (w s) ^ 2 * (r * g s) = r * ∑ s : S, (w s) ^ 2 * g s from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hmean, mul_zero,
        sub_zero]]
    exact (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (exp_sub_one_sub_le_sq_div (hu_le s) ht_lt1) (sq_nonneg _)).trans_eq (by
        simp only [σ_sq]; rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hterm2 : ∑ s : S, (w s) ^ 2 * (lam * (Real.exp (r * g s) - 1) ^ 2 /
      (K - lam * Real.exp (r * g s))) ≤ r ^ 2 * σ_sq * (lam / ((1 - t) * (1 - lam - t))) :=
    (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (exp_sub_one_sq_le_sq_div (hu_le s) ht_lt1) hlam0)
      (div_pos h1lam_t h1t) (hDs_ge s)) (sq_nonneg _)).trans_eq (by
        simp only [σ_sq]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [h1t.ne', h1lam_t.ne'])
  have hterm3 : δ * ((1 - lam) / (1 - lam + lam * t)) ≤
      ∑ s : S, (w s) ^ 2 * (δ * (D0 / (K - lam * Real.exp (r * g s)))) := by
    rw [show δ * ((1 - lam) / (1 - lam + lam * t)) =
        ∑ s : S, (w s) ^ 2 * (δ * ((1 - lam) / (1 - lam + lam * t))) from by
      rw [← Finset.sum_mul, hw_norm, one_mul]]
    refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ hδ_nonneg) (sq_nonneg _)
    have hDs_le : K - lam * Real.exp (r * g s) ≤ D0 + lam * t := by
      have : -t ≤ Real.exp (r * g s) - 1 := by
        linarith [neg_le.mp (abs_le.mp (hu_le s)).1, Real.add_one_le_exp (r * g s)]
      rw [show K - lam * Real.exp (r * g s) = D0 - lam * (Real.exp (r * g s) - 1) by
        simp only [K, D0]; ring]; nlinarith
    refine le_trans ?_ (div_le_div_of_nonneg_left hD0_pos.le (hDs_pos s) hDs_le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hltδ : 0 ≤ lam * t * δ := by positivity
    simp only [D0]; nlinarith
  have hpos : 0 < 1 - lam + lam * t := by positivity
  have h1' : 1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t)) ≤
      ((1 - lam) / (1 - lam + lam * t)) * (2 / (1 - lam ^ 2 - 5 * t)) := by
    have hmul := mul_le_mul_of_nonneg_left (schur_coeff_ineq hlam0 hlam1 ht0 ht)
      (div_nonneg h1lam.le hpos.le)
    rwa [show (1 - lam) / (1 - lam + lam * t) * ((1 - lam + lam * t) / (1 - lam) *
        (1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t)))) =
        1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t)) by
      field_simp [h1lam.ne', hpos.ne']] at hmul
  have hfinal := (mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ r ^ 2 * σ_sq)).trans_eq
    (by simp only [δ, t]; ring : r ^ 2 * σ_sq * (((1 - lam) / (1 - lam + lam * t)) *
      (2 / (1 - lam ^ 2 - 5 * t))) = δ * ((1 - lam) / (1 - lam + lam * t)))
  linarith [show r ^ 2 * σ_sq / (2 * (1 - t)) + r ^ 2 * σ_sq * (lam / ((1 - t) * (1 - lam - t))) =
    r ^ 2 * σ_sq * (1 / (2 * (1 - t)) + lam / ((1 - t) * (1 - lam - t))) by ring]

end BasicVec

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma dotProduct_orth_mulVec {U : Matrix S S ℝ} (hU : Uᵀ * U = 1) (x y : S → ℝ) :
    dotProduct (U *ᵥ x) (U *ᵥ y) = dotProduct x y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]
private def chainMatrix (B : Matrix S S ℝ) : ∀ {m : ℕ}, (Fin (m + 1) → S → ℝ) → Matrix S S ℝ
  | 0, d => Matrix.diagonal (d 0)
  | _ + 1, d => Matrix.diagonal (d 0) * B * chainMatrix B (fun i ↦ d i.succ)
private lemma chainMatrix_const_one (B : Matrix S S ℝ) :
    ∀ k : ℕ, chainMatrix B (fun (_ : Fin (k + 1)) (_ : S) ↦ (1 : ℝ)) = B ^ k
  | 0 => by simp [chainMatrix]
  | k + 1 => by
      dsimp only [chainMatrix]
      rw [Matrix.diagonal_one, Matrix.one_mul, chainMatrix_const_one B k, pow_succ']
private def factoredChain (B_sqrt U_sign : Matrix S S ℝ) :
    ∀ {m : ℕ}, (Fin (m + 1) → S → ℝ) → Matrix S S ℝ
  | 0, d => B_sqrt * Matrix.diagonal (d 0) * B_sqrt
  | _ + 1, d => (B_sqrt * Matrix.diagonal (d 0) * B_sqrt) * U_sign *
      factoredChain B_sqrt U_sign (fun i ↦ d i.succ)
private lemma mul_chainMatrix_mul {B B_sqrt U_sign : Matrix S S ℝ}
    (hfac : B_sqrt * U_sign * B_sqrt = B) :
    ∀ {m : ℕ} (d : Fin (m + 1) → S → ℝ),
      B_sqrt * chainMatrix B d * B_sqrt = factoredChain B_sqrt U_sign d
  | 0, _ => rfl
  | m + 1, d => by
      dsimp only [chainMatrix, factoredChain]
      rw [← mul_chainMatrix_mul hfac (fun i : Fin (m + 1) ↦ d i.succ), ← hfac]
      simp only [Matrix.mul_assoc]
private lemma chainMatrix_mulVec_eq_sum (B : Matrix S S ℝ) (w : S → ℝ) :
    ∀ {m : ℕ} (d : Fin (m + 1) → S → ℝ) (s : S),
      (chainMatrix B d *ᵥ w) s =
        ∑ p : Fin (m + 1) → S, if p 0 = s then
          (∏ i : Fin m, B (p i.castSucc) (p i.succ)) * w (p (Fin.last m)) *
            ∏ i : Fin (m + 1), d i (p i) else 0
  | 0, d, s => by
      have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) S)
        (fun p : Fin 1 → S ↦ if p 0 = s then w (p 0) * d 0 (p 0) else 0)
        (fun x : S ↦ if x = s then w x * d 0 x else 0) (fun _ ↦ rfl)
      simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, one_mul, mul_one,
        Fin.last_zero]; rw [heq]; dsimp only [chainMatrix]; simp [Matrix.mulVec_diagonal, mul_comm]
  | m + 1, d, s => by
      have hih := chainMatrix_mulVec_eq_sum B w (fun i : Fin (m + 1) ↦ d i.succ)
      dsimp only [chainMatrix]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
        show (∑ t : S, B s t * ((chainMatrix B fun i : Fin (m + 1) ↦ d i.succ) *ᵥ w) t) =
            ∑ q : Fin (m + 1) → S, B s (q 0) * ((∏ i : Fin m, B (q i.castSucc) (q i.succ)) *
              w (q (Fin.last m)) * ∏ i : Fin (m + 1), d i.succ (q i)) from by
          simp_rw [hih, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte],
        Finset.mul_sum]
      symm; rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 2) ↦ S)).symm _
        (fun x : S × (Fin (m + 1) → S) ↦ if x.1 = s then
          (B x.1 (x.2 0) * ∏ i : Fin m, B (x.2 i.castSucc) (x.2 i.succ)) *
            w (x.2 (Fin.last m)) * (d 0 x.1 * ∏ i : Fin (m + 1), d i.succ (x.2 i)) else 0)
        (fun p ↦ by
          simp only [Fin.consEquiv_symm_apply, Fin.prod_univ_succ, Fin.castSucc_zero,
            Fin.succ_zero_eq_one, Fin.castSucc_succ, Fin.tail, Fin.succ_last]),
        Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma dotProduct_factoredChain_le {B_sqrt U_sign : Matrix S S ℝ}
    (hU : U_signᵀ * U_sign = 1) :
    ∀ {m : ℕ} (d : Fin (m + 1) → S → ℝ) (C : Fin (m + 1) → ℝ)
      (_hM : ∀ i (x : S → ℝ),
        dotProduct ((B_sqrt * Matrix.diagonal (d i) * B_sqrt) *ᵥ x)
          ((B_sqrt * Matrix.diagonal (d i) * B_sqrt) *ᵥ x) ≤ (C i) ^ 2 * dotProduct x x)
      (x : S → ℝ),
      dotProduct (factoredChain B_sqrt U_sign d *ᵥ x) (factoredChain B_sqrt U_sign d *ᵥ x) ≤
        (∏ i : Fin (m + 1), C i) ^ 2 * dotProduct x x
  | 0, d, C, hM, x => by dsimp only [factoredChain]; simpa using hM 0 x
  | m + 1, d, C, hM, x => by
      let tail := factoredChain B_sqrt U_sign (fun i : Fin (m + 1) ↦ d i.succ)
      rw [show factoredChain B_sqrt U_sign d *ᵥ x =
          (B_sqrt * Matrix.diagonal (d 0) * B_sqrt) *ᵥ (U_sign *ᵥ (tail *ᵥ x)) from by
        dsimp only [factoredChain, tail]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc],
        Fin.prod_univ_succ, mul_pow]
      have h1 := hM 0 (U_sign *ᵥ (tail *ᵥ x)); rw [dotProduct_orth_mulVec hU] at h1
      exact (le_trans h1 (mul_le_mul_of_nonneg_left
        (dotProduct_factoredChain_le hU (fun i : Fin (m + 1) ↦ d i.succ)
          (fun i : Fin (m + 1) ↦ C i.succ) (fun i ↦ hM i.succ) x) (sq_nonneg _))).trans_eq
        (by ring)
private lemma schur_one_step_quad_le {B_abs : Matrix S S ℝ} {w g : S → ℝ}
    {lam r M : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hw_norm : ∑ s : S, (w s) ^ 2 = 1)
    (hB_quad : ∀ z : S → ℝ,
      dotProduct z (B_abs *ᵥ z) ≤ (1 - lam) * (dotProduct w z) ^ 2 + lam * dotProduct z z)
    (hmean : ∑ s : S, (w s) ^ 2 * g s = 0) (hbound : ∀ s : S, |g s| ≤ M)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (ht : 5 * (r * M) < 1 - lam ^ 2) (y : S → ℝ) :
    let σ_sq : ℝ := ∑ s : S, (w s) ^ 2 * (g s) ^ 2
    let δ : ℝ := 2 * σ_sq * r ^ 2 / (1 - lam ^ 2 - 5 * (r * M))
    dotProduct y ((Matrix.diagonal (fun s ↦ Real.exp (r * g s / 2)) * B_abs *
        Matrix.diagonal (fun s ↦ Real.exp (r * g s / 2))) *ᵥ y) ≤
      Real.exp δ * dotProduct y y := by
  intro σ_sq δ
  obtain ⟨hDs_pos, hschur⟩ := schur_sum_le_one hlam0 hlam1 hw_norm hmean hbound hr hM ht
  set K : ℝ := 1 + δ; set D_half : Matrix S S ℝ := Matrix.diagonal (fun s ↦ Real.exp (r * g s / 2))
  set z : S → ℝ := D_half *ᵥ y
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec_symm (Matrix.diagonal_transpose _)]
  have hexp_sq : ∀ s : S, Real.exp (r * g s / 2) ^ 2 = Real.exp (r * g s) := fun s ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hz_norm : dotProduct z z = ∑ s : S, Real.exp (r * g s) * (y s) ^ 2 := by
    simp only [dotProduct, z, D_half, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← hexp_sq s]; ring
  have hcs_z : (dotProduct w z) ^ 2 ≤
      (∑ s : S, (w s) ^ 2 * Real.exp (r * g s) / (K - lam * Real.exp (r * g s))) *
      (∑ s : S, (K - lam * Real.exp (r * g s)) * (y s) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s : S ↦ w s * Real.exp (r * g s / 2) / Real.sqrt (K - lam * Real.exp (r * g s)))
      (fun s : S ↦ Real.sqrt (K - lam * Real.exp (r * g s)) * y s)
    rwa [show (∑ s : S, (w s * Real.exp (r * g s / 2) / Real.sqrt (K - lam * Real.exp (r * g s))) *
            (Real.sqrt (K - lam * Real.exp (r * g s)) * y s)) = dotProduct w z from by
          simp only [dotProduct, z, D_half, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun s _ ↦ by field_simp [(Real.sqrt_pos.mpr (hDs_pos s)).ne'],
        show (∑ s : S, (w s * Real.exp (r * g s / 2) /
            Real.sqrt (K - lam * Real.exp (r * g s))) ^ 2) =
            ∑ s : S, (w s) ^ 2 * Real.exp (r * g s) / (K - lam * Real.exp (r * g s)) from
          Finset.sum_congr rfl fun s _ ↦ by
            rw [div_pow, mul_pow, Real.sq_sqrt (hDs_pos s).le, hexp_sq s],
        show (∑ s : S, (Real.sqrt (K - lam * Real.exp (r * g s)) * y s) ^ 2) =
            ∑ s : S, (K - lam * Real.exp (r * g s)) * (y s) ^ 2 from
          Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (hDs_pos s).le]] at hcs
  have hmul : (1 - lam) * (dotProduct w z) ^ 2 ≤
      ∑ s : S, (K - lam * Real.exp (r * g s)) * (y s) ^ 2 :=
    le_trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs_z (sub_pos.mpr hlam1).le)
      ((mul_le_mul_of_nonneg_right hschur
        (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hDs_pos s).le (sq_nonneg _))).trans_eq (one_mul _))
  have hrew : (∑ s : S, (K - lam * Real.exp (r * g s)) * (y s) ^ 2) +
      lam * dotProduct z z = K * dotProduct y y := by
    rw [hz_norm, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact le_trans (hB_quad z) (le_trans
    (by linarith : (1 - lam) * (dotProduct w z) ^ 2 + lam * dotProduct z z ≤ K * dotProduct y y)
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp δ]) (dotProduct_self_nonneg y)))
private lemma polar_decomp_of_isHermitian {B : Matrix S S ℝ} {w : S → ℝ} {lam : ℝ}
    (hB_herm : B.IsHermitian) (hB_w : B *ᵥ w = w) (hw_norm : ∑ s : S, (w s) ^ 2 = 1)
    (hlam0 : 0 ≤ lam) (hB_gap : ∀ x : S → ℝ, dotProduct w x = 0 →
      dotProduct (B *ᵥ x) (B *ᵥ x) ≤ lam ^ 2 * dotProduct x x) :
    ∃ B_abs B_sqrt U_sign : Matrix S S ℝ,
      B_sqrtᵀ = B_sqrt ∧ B_sqrt * B_sqrt = B_abs ∧ B_sqrt * U_sign * B_sqrt = B ∧
      U_signᵀ * U_sign = 1 ∧ B_sqrt *ᵥ w = w ∧ ∀ x : S → ℝ,
        dotProduct x (B_abs *ᵥ x) ≤ (1 - lam) * (dotProduct w x) ^ 2 + lam * dotProduct x x := by
  let U : Matrix S S ℝ := (hB_herm.eigenvectorUnitary : Matrix S S ℝ)
  let γ : S → ℝ := hB_herm.eigenvalues
  have hU_left : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hB_herm.eigenvectorUnitary
  have hU_right : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hB_herm.eigenvectorUnitary
  have hB_spec : B = U * Matrix.diagonal γ * Uᵀ := by
    simpa [U, γ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hB_herm.spectral_theorem
  let conjD : (S → ℝ) → Matrix S S ℝ := fun d ↦ U * Matrix.diagonal d * Uᵀ
  have hconj_symm : ∀ d, (conjD d)ᵀ = conjD d := fun d ↦ by
    simp only [conjD, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hconj_mul : ∀ d₁ d₂, conjD d₁ * conjD d₂ = conjD (fun k ↦ d₁ k * d₂ k) := fun d₁ d₂ ↦ by
    simp only [conjD, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU_left, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal d₁), Matrix.diagonal_mul_diagonal]
  let B_abs := conjD (fun k ↦ |γ k|); let B_sqrt := conjD (fun k ↦ Real.sqrt |γ k|)
  let U_sign := conjD (fun k ↦ if 0 ≤ γ k then (1 : ℝ) else -1)
  have hdiag_w : ∀ k, (Uᵀ *ᵥ w) k ≠ 0 → γ k = 1 := fun k hk ↦ by
    have hmul : Uᵀ *ᵥ (B *ᵥ w) = Uᵀ *ᵥ w := congrArg (Uᵀ *ᵥ ·) hB_w
    rw [hB_spec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_left,
      Matrix.one_mul, ← Matrix.mulVec_mulVec] at hmul
    exact mul_right_cancel₀ hk (by simpa [Matrix.mulVec_diagonal] using congrFun hmul k)
  have hconj_fix_w : ∀ d : S → ℝ, (∀ k, γ k = 1 → d k = 1) → conjD d *ᵥ w = w := fun d hd ↦ by
    have h1 : Matrix.diagonal d *ᵥ (Uᵀ *ᵥ w) = Uᵀ *ᵥ w := by
      ext k; simp only [Matrix.mulVec_diagonal]
      by_cases hk : (Uᵀ *ᵥ w) k = 0 <;> [simp [hk]; simp [hd k (hdiag_w k hk)]]
    simp only [conjD, ← Matrix.mulVec_mulVec]; rw [h1, Matrix.mulVec_mulVec, hU_right,
      Matrix.one_mulVec]
  have hB_abs_w : B_abs *ᵥ w = w := hconj_fix_w _ fun _ h ↦ by simp [h]
  have hww : dotProduct w w = 1 := by simpa [dotProduct, sq] using hw_norm
  refine ⟨B_abs, B_sqrt, U_sign, hconj_symm _, ?_, ?_, ?_, hconj_fix_w _ fun _ h ↦ by simp [h], ?_⟩
  · rw [hconj_mul]; congr 1; ext k; exact Real.mul_self_sqrt (abs_nonneg _)
  · rw [hB_spec, hconj_mul, hconj_mul]; congr 2; ext k
    by_cases hk : 0 ≤ γ k
    · simp only [hk, ↓reduceIte, mul_one, abs_of_nonneg hk]; exact Real.mul_self_sqrt hk
    · push Not at hk; simp only [not_le.mpr hk, ↓reduceIte, mul_neg_one, neg_mul, abs_of_neg hk]
      rw [Real.mul_self_sqrt (neg_nonneg.mpr hk.le), neg_neg]
  · rw [hconj_symm, hconj_mul,
      show (fun k : S ↦ (if 0 ≤ γ k then (1 : ℝ) else -1) * (if 0 ≤ γ k then 1 else -1)) =
        fun _ ↦ 1 from by ext k; split_ifs <;> norm_num]
    simp only [conjD, Matrix.diagonal_one, Matrix.mul_one, hU_right]
  · intro x; let a := dotProduct w x; let y := x - a • w
    have hwy : dotProduct w y = 0 := by
      simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, hww, mul_one, a, sub_self]
    have hx_norm : dotProduct x x = a ^ 2 + dotProduct y y := by
      conv_lhs => rw [show x = a • w + y by simp [y]]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_dotProduct, hww, hwy, dotProduct_comm y w, hwy]
      simp only [smul_eq_mul]; ring
    have hx_quad : dotProduct x (B_abs *ᵥ x) = a ^ 2 + dotProduct y (B_abs *ᵥ y) := by
      conv_lhs => rw [show x = a • w + y by simp [y]]
      have hwy' : dotProduct w (B_abs *ᵥ y) = 0 := by
        rw [dotProduct_mulVec_symm (hconj_symm _), hB_abs_w, hwy]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hB_abs_w, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
        hww, hwy', dotProduct_comm y w, hwy]; simp only [smul_eq_mul]; ring
    let z := Uᵀ *ᵥ y
    have hzz : dotProduct z z = dotProduct y y :=
      dotProduct_orth_mulVec (by rw [Matrix.transpose_transpose]; exact hU_right) y y
    have hy_abs : dotProduct y (B_abs *ᵥ y) = ∑ k : S, |γ k| * (z k) ^ 2 := by
      rw [show dotProduct y (B_abs *ᵥ y) = dotProduct z (Matrix.diagonal (fun k ↦ |γ k|) *ᵥ z)
        from by simp only [B_abs, conjD, z, ← Matrix.mulVec_mulVec]
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]]
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hBy_norm : dotProduct (B *ᵥ y) (B *ᵥ y) = ∑ k : S, (γ k) ^ 2 * (z k) ^ 2 := by
      rw [show B *ᵥ y = U *ᵥ (Matrix.diagonal γ *ᵥ z) from by
        simp only [hB_spec, z, ← Matrix.mulVec_mulVec], dotProduct_orth_mulVec hU_left]
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hy_le : dotProduct y (B_abs *ᵥ y) ≤ lam * dotProduct y y := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k : S ↦ |γ k| * z k) (fun k : S ↦ z k)
      rw [show (∑ k : S, |γ k| * z k * z k) = dotProduct y (B_abs *ᵥ y) from by
            rw [hy_abs]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          show (∑ k : S, (|γ k| * z k) ^ 2) = dotProduct (B *ᵥ y) (B *ᵥ y) from by
            rw [hBy_norm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, sq_abs],
          show (∑ k : S, (z k) ^ 2) = dotProduct y y from by rw [← hzz]; simp [dotProduct, sq]]
        at hcs
      exact le_of_sq_le_sq ((le_trans hcs (mul_le_mul_of_nonneg_right (hB_gap y hwy)
        (dotProduct_self_nonneg y))).trans_eq (by ring))
        (mul_nonneg hlam0 (dotProduct_self_nonneg y))
    rw [hx_quad]; nlinarith
private lemma abstract_mgf_bound {B : Matrix S S ℝ} {w : S → ℝ} {lam : ℝ}
    (hB_herm : B.IsHermitian) (hB_w : B *ᵥ w = w) (hw_norm : ∑ s : S, (w s) ^ 2 = 1)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hB_gap : ∀ x : S → ℝ, dotProduct w x = 0 →
      dotProduct (B *ᵥ x) (B *ᵥ x) ≤ lam ^ 2 * dotProduct x x)
    {m : ℕ} (g : Fin (m + 1) → S → ℝ) {r M : ℝ}
    (hmean : ∀ i, ∑ s : S, (w s) ^ 2 * g i s = 0) (hbound : ∀ i s, |g i s| ≤ M)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (ht : 5 * (r * M) < 1 - lam ^ 2) :
    dotProduct w (chainMatrix B (fun i s ↦ Real.exp (r * g i s)) *ᵥ w) ≤
      Real.exp (2 * (∑ i : Fin (m + 1), ∑ s : S, (w s) ^ 2 * (g i s) ^ 2) * r ^ 2 /
        (1 - lam ^ 2 - 5 * (r * M))) := by
  obtain ⟨B_abs, B_sqrt, U_sign, hBs, hB_sqrt_sq, hfac, hU_sign_orth, hB_sqrt_w, hB_abs_quad⟩ :=
    polar_decomp_of_isHermitian hB_herm hB_w hw_norm hlam0 hB_gap
  have hww : dotProduct w w = 1 := by simpa [dotProduct, sq] using hw_norm
  let C : Fin (m + 1) → ℝ := fun i ↦
    Real.exp (2 * (∑ s : S, (w s) ^ 2 * (g i s) ^ 2) * r ^ 2 / (1 - lam ^ 2 - 5 * (r * M)))
  have hM : ∀ i (x : S → ℝ),
      dotProduct ((B_sqrt * Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) * B_sqrt) *ᵥ x)
        ((B_sqrt * Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) * B_sqrt) *ᵥ x) ≤
        (C i) ^ 2 * dotProduct x x := fun i x ↦ by
    let D_half : Matrix S S ℝ := Matrix.diagonal (fun s ↦ Real.exp (r * g i s / 2))
    rw [show Matrix.diagonal (fun s ↦ Real.exp (r * g i s)) = D_half * D_half from by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext s; rw [← Real.exp_add]; congr 1; ring]
    refine symm_psd_norm_le_of_dual_quad hBs (Matrix.diagonal_transpose _) (Real.exp_pos _).le
      (fun y ↦ ?_) x
    rw [hB_sqrt_sq]
    exact schur_one_step_quad_le hlam0 hlam1 hw_norm hB_abs_quad (hmean i) (hbound i) hr hM ht y
  rw [show dotProduct w (chainMatrix B (fun i s ↦ Real.exp (r * g i s)) *ᵥ w) =
      dotProduct w (factoredChain B_sqrt U_sign (fun i s ↦ Real.exp (r * g i s)) *ᵥ w) from by
    rw [← mul_chainMatrix_mul hfac]
    calc dotProduct w (chainMatrix B (fun i s ↦ Real.exp (r * g i s)) *ᵥ w)
        = dotProduct (B_sqrt *ᵥ w)
            (chainMatrix B (fun i s ↦ Real.exp (r * g i s)) *ᵥ (B_sqrt *ᵥ w)) := by rw [hB_sqrt_w]
      _ = _ := by rw [← dotProduct_mulVec_symm hBs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]]
  have hnorm_le := dotProduct_factoredChain_le hU_sign_orth (fun i s ↦ Real.exp (r * g i s)) C hM w
  rw [hww, mul_one] at hnorm_le
  have hle_prod : dotProduct w
      (factoredChain B_sqrt U_sign (fun i s ↦ Real.exp (r * g i s)) *ᵥ w) ≤
      ∏ i : Fin (m + 1), C i :=
    calc _ ≤ |dotProduct w _| := le_abs_self _
      _ ≤ Real.sqrt (dotProduct w w) * Real.sqrt _ := abs_dotProduct_le_sqrt _ _
      _ ≤ 1 * Real.sqrt ((∏ i : Fin (m + 1), C i) ^ 2) := by
            rw [hww, Real.sqrt_one]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm_le) zero_le_one
      _ = ∏ i : Fin (m + 1), C i := by
            rw [one_mul, Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)]
  exact hle_prod.trans_eq (by
    simp only [C, ← Real.exp_sum]; congr 1; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div])

end SpectralMGF

/-! ### 5. Paulin's Reversible Markov Chain Bernstein Inequality and $L^2$ Variance Bound -/

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

omit [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma A_eq_zero_of_rev_null {μ : V → ℝ} {A : Matrix V V ℝ}
    (hA_rev : ∀ u v, μ u * A u v = μ v * A v u) {u v : V} (hu : 0 < μ u) (hv : μ v = 0) :
    A u v = 0 := by
  have h := hA_rev u v; rw [hv, zero_mul] at h; exact (mul_eq_zero.mp h).resolve_left hu.ne'
omit [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma sub_stationaryProj_preserves_null {μ : V → ℝ} {A : Matrix V V ℝ}
    (hA_rev : ∀ u v, μ u * A u v = μ v * A v u) :
    ∀ u v, 0 < μ u → μ v = 0 → (A - stationaryProj μ) u v = 0 := fun u v hu hv ↦ by
  simp [A_eq_zero_of_rev_null hA_rev hu hv, stationaryProj_apply, hv]
omit [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma path_weight_zero_of_null_step {μ : V → ℝ} {A : Matrix V V ℝ}
    (hA_rev : ∀ u v, μ u * A u v = μ v * A v u) {m : ℕ} (p : Fin (m + 1) → V)
    (hnull : ∃ i : Fin (m + 1), μ (p i) = 0) :
    μ (p 0) * ∏ i : Fin m, A (p i.castSucc) (p i.succ) = 0 := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < m + 1, μ (p ⟨k, hk⟩) = 0 := by
    obtain ⟨i, hi⟩ := hnull; exact ⟨i.val, i.isLt, hi⟩
  obtain ⟨hk_lt, hk_zero⟩ := Nat.find_spec hex
  generalize hk_eq : Nat.find hex = k at hk_lt hk_zero
  cases k with
  | zero => simp only [Fin.mk_zero'] at hk_zero; rw [hk_zero, zero_mul]
  | succ j =>
      have hj_lt : j < m := Nat.lt_of_succ_lt_succ hk_lt
      have hj_ne : μ (p ⟨j, Nat.lt_succ_of_lt hj_lt⟩) ≠ 0 := fun h0 ↦
        Nat.find_min hex (by rw [hk_eq]; exact Nat.lt_succ_self j) ⟨Nat.lt_succ_of_lt hj_lt, h0⟩
      have hA0 : A (p (⟨j, hj_lt⟩ : Fin m).castSucc) (p (⟨j, hj_lt⟩ : Fin m).succ) = 0 := by
        have h := hA_rev (p ⟨j, Nat.lt_succ_of_lt hj_lt⟩) (p ⟨j + 1, hk_lt⟩)
        rw [hk_zero, zero_mul] at h; exact (mul_eq_zero.mp h).resolve_left hj_ne
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj_lt⟩ : Fin m)) hA0, mul_zero]

private lemma reversible_markov_mgf_bound
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hA_rev : ∀ u v, μ u * A u v = μ v * A v u)
    {lam : ℝ} (hlam : weightedL2OpNorm μ (A - stationaryProj μ) ≤ lam) (hlam1 : lam < 1)
    {m : ℕ} (f : Fin (m + 1) → V → ℝ) {r M : ℝ}
    (hmean : ∀ i, ∑ v : V, μ v * f i v = 0) (hbound : ∀ i v, |f i v| ≤ M)
    (hr : 0 ≤ r) (hM : 0 ≤ M) (ht : 5 * (r * M) < 1 - lam ^ 2) :
    ∫ ω, Real.exp (r * ∑ i : Fin (m + 1), f i (ω i))
      ∂(TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ_nonneg hμ_sum)
        (stochasticMatrixKernel A hA_nonneg hA_row)) ≤
      Real.exp (2 * (∑ i : Fin (m + 1), ∑ v : V, μ v * (f i v) ^ 2) * r ^ 2 /
        (1 - lam ^ 2 - 5 * (r * M))) := by
  classical
  have hlam0 : 0 ≤ lam :=
    le_trans (weightedL2OpNorm_nonneg hμ_nonneg (sub_stationaryProj_preserves_null hA_rev)) hlam
  let S := {v : V // 0 < μ v}; let w : S → ℝ := fun s ↦ Real.sqrt (μ s.val)
  have hw_pos : ∀ s : S, 0 < w s := fun s ↦ Real.sqrt_pos.mpr s.property
  have hw_sq : ∀ s : S, (w s) ^ 2 = μ s.val := fun s ↦ Real.sq_sqrt s.property.le
  have hsum_S : ∀ h : V → ℝ, (∀ v, μ v = 0 → h v = 0) → (∑ v : V, h v) = ∑ s : S, h s.val :=
    fun h hh ↦ by
      rw [← Finset.sum_subtype (Finset.univ.filter fun v : V ↦ 0 < μ v) (by simp) h]; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
      exact hh v (le_antisymm hv (hμ_nonneg v))
  have hw_norm : ∑ s : S, (w s) ^ 2 = 1 := by
    simp_rw [hw_sq]; rw [← hsum_S μ (fun _ h ↦ h)]; exact hμ_sum
  let B : Matrix S S ℝ := Matrix.of fun s t ↦ w s * A s.val t.val * (w t)⁻¹
  have hB_herm : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext s t; simp only [B, Matrix.transpose_apply, Matrix.of_apply]
    have hrev := hA_rev t.val s.val; rw [← hw_sq t, ← hw_sq s] at hrev
    field_simp [(hw_pos s).ne', (hw_pos t).ne']; linarith
  have hB_w : B *ᵥ w = w := by
    ext s; simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun t _ ↦ by rw [mul_assoc, inv_mul_cancel₀ (hw_pos t).ne', mul_one],
      ← Finset.mul_sum,
      ← hsum_S (fun v ↦ A s.val v)
          (fun v hv ↦ A_eq_zero_of_rev_null hA_rev s.property hv), hA_row, mul_one]
  have hB_gap : ∀ x : S → ℝ, dotProduct w x = 0 →
      dotProduct (B *ᵥ x) (B *ᵥ x) ≤ lam ^ 2 * dotProduct x x := fun x hwx ↦ by
    let φ : V → ℝ := fun v ↦ if h : 0 < μ v then x ⟨v, h⟩ / w ⟨v, h⟩ else 0
    have hφ_norm : (weightedL2Norm μ φ) ^ 2 = dotProduct x x := by
      rw [weightedL2Norm_sq hμ_nonneg, hsum_S _ (fun v hv ↦ by simp [hv])]
      exact Finset.sum_congr rfl fun ⟨sv, hs⟩ _ ↦ by
        simp only [φ, hs, ↓reduceDIte, div_pow, hw_sq]; field_simp [hs.ne']
    have hφ_mean : ∑ v : V, μ v * φ v = 0 := by
      have hpt : ∀ s : S, μ s.val * φ s.val = w s * x s := fun ⟨sv, hs⟩ ↦ by
        simp only [φ, hs, ↓reduceDIte]
        exact (congrArg (· * (x ⟨sv, hs⟩ / w ⟨sv, hs⟩)) (hw_sq ⟨sv, hs⟩).symm).trans
          (by field_simp [(hw_pos ⟨sv, hs⟩).ne'])
      rw [hsum_S _ (fun v hv ↦ by simp [hv])]; simpa [dotProduct, hpt] using hwx
    have hAφ : ∀ s : S, ((A - stationaryProj μ) *ᵥ φ) s.val = (B *ᵥ x) s / w s := fun s ↦ by
      rw [Matrix.sub_mulVec, Pi.sub_apply, stationaryProj_mulVec, hφ_mean, sub_zero]
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply]
      rw [hsum_S _ (fun v hv ↦ by rw [A_eq_zero_of_rev_null hA_rev s.property hv, zero_mul]),
        Finset.sum_div]
      exact Finset.sum_congr rfl fun ⟨tv, ht⟩ _ ↦ by
        simp only [φ, ht, ↓reduceDIte]; field_simp [(hw_pos s).ne', (hw_pos ⟨tv, ht⟩).ne']
    have hAφ_norm : (weightedL2Norm μ ((A - stationaryProj μ) *ᵥ φ)) ^ 2 =
        dotProduct (B *ᵥ x) (B *ᵥ x) := by
      rw [weightedL2Norm_sq hμ_nonneg, hsum_S _ (fun v hv ↦ by simp [hv])]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hAφ s, div_pow, hw_sq]; field_simp
          [s.property.ne']
    have hsq := pow_le_pow_left₀ (weightedL2Norm_nonneg _ _) (le_trans
      (weightedL2Norm_mulVec_le hμ_nonneg (sub_stationaryProj_preserves_null hA_rev) φ)
      (mul_le_mul_of_nonneg_right hlam (weightedL2Norm_nonneg μ φ))) 2
    rwa [mul_pow, hAφ_norm, hφ_norm] at hsq
  let g : Fin (m + 1) → S → ℝ := fun i s ↦ f i s.val
  have hg_mean : ∀ i, ∑ s : S, (w s) ^ 2 * g i s = 0 := fun i ↦ by
    simp_rw [hw_sq, g]
    rw [← hsum_S (fun v ↦ μ v * f i v) (fun v hv ↦ by simp [hv])]; exact hmean i
  have hσ_eq : (∑ i : Fin (m + 1), ∑ s : S, (w s) ^ 2 * (g i s) ^ 2) =
      ∑ i : Fin (m + 1), ∑ v : V, μ v * (f i v) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    simp_rw [hw_sq, g]; rw [← hsum_S (fun v ↦ μ v * (f i v) ^ 2) (fun v hv ↦ by simp [hv])]
  have hint :
      ∫ ω, Real.exp (r * ∑ i : Fin (m + 1), f i (ω i))
        ∂(TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ_nonneg hμ_sum)
          (stochasticMatrixKernel A hA_nonneg hA_row)) =
      dotProduct w (chainMatrix B (fun i s ↦ Real.exp (r * g i s)) *ᵥ w) := by
    rw [integral_markovChainLaw_prefix hμ_nonneg hμ_sum hA_nonneg hA_row m
      (fun p ↦ Real.exp (r * ∑ i : Fin (m + 1), f i (p i)))]
    have hdot : dotProduct w (chainMatrix B (fun i s ↦ Real.exp (r * g i s)) *ᵥ w) =
        ∑ p : Fin (m + 1) → S, w (p 0) * (∏ i : Fin m, B (p i.castSucc) (p i.succ)) *
          w (p (Fin.last m)) * ∏ i : Fin (m + 1), Real.exp (r * g i (p i)) := by
      simp only [dotProduct, chainMatrix_mulVec_eq_sum B w, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    rw [hdot]
    let F : (Fin (m + 1) → V) → ℝ := fun p ↦
      (μ (p 0) * ∏ i : Fin m, A (p i.castSucc) (p i.succ)) *
        Real.exp (r * ∑ i : Fin (m + 1), f i (p i))
    let emb : (Fin (m + 1) → S) ↪ (Fin (m + 1) → V) :=
      ⟨fun p i ↦ (p i).val, fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)⟩
    have hsub : ∑ p : Fin (m + 1) → V, F p = ∑ p : Fin (m + 1) → S, F (emb p) := by
      symm; rw [← Finset.sum_map Finset.univ emb]
      refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
      have hnot : ¬ ∀ i : Fin (m + 1), 0 < μ (p i) := fun hall ↦
        hp (Finset.mem_map.mpr ⟨fun i ↦ ⟨p i, hall i⟩, Finset.mem_univ _, rfl⟩)
      push Not at hnot; obtain ⟨i, hi⟩ := hnot
      simp only [F, path_weight_zero_of_null_step hA_rev p ⟨i, le_antisymm hi (hμ_nonneg _)⟩,
        zero_mul]
    have hprod_B : ∀ (k : ℕ) (q : Fin (k + 1) → S),
        (∏ i : Fin k, B (q i.castSucc) (q i.succ)) =
        (∏ i : Fin k, A (q i.castSucc).val (q i.succ).val) *
          (w (q 0) * (w (q (Fin.last k)))⁻¹) := fun k ↦ by
      induction k with
      | zero => intro q; simp [mul_inv_cancel₀ (hw_pos (q 0)).ne']
      | succ k ih =>
          intro q; rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          have hih := ih (fun i ↦ q i.castSucc); simp only [Fin.succ_castSucc] at hih ⊢; rw [hih]
          simp only [B, Matrix.of_apply, Fin.castSucc_zero, Fin.succ_last]
          field_simp [(hw_pos (q (Fin.last k).castSucc)).ne']
    change ∑ p : Fin (m + 1) → V, F p = _; rw [hsub]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change (μ (p 0).val * ∏ i : Fin m, A (p i.castSucc).val (p i.succ).val) *
      Real.exp (r * ∑ i : Fin (m + 1), g i (p i)) = _
    rw [hprod_B m p, Finset.mul_sum, Real.exp_sum, ← hw_sq (p 0)]
    field_simp [(hw_pos (p (Fin.last m))).ne']
  rw [hint, ← hσ_eq]
  exact abstract_mgf_bound hB_herm hB_w hw_norm hlam0 hlam1 hB_gap g hg_mean
    (fun i s ↦ hbound i s.val) hr hM ht

private lemma reversible_markov_bernstein_sharp
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hA_rev : ∀ u v, μ u * A u v = μ v * A v u)
    {lam : ℝ} (hlam : weightedL2OpNorm μ (A - stationaryProj μ) ≤ lam) (hlam1 : lam ≤ 1)
    {n : ℕ} (f : Fin n → V → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hmean : ∀ i, ∑ v : V, μ v * f i v = 0) (hbound : ∀ i v, |f i v| ≤ M)
    {u : ℝ} (hu : 0 ≤ u) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ_nonneg hμ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let σ_sq := ∑ i : Fin n, ∑ v : V, μ v * (f i v) ^ 2
    P.real {ω | u ≤ |∑ i : Fin n, f i (ω i)|} ≤
      2 * Real.exp (- u ^ 2 * (2 * (1 - lam) - (1 - lam) ^ 2) / (8 * σ_sq + 10 * u * M)) := by
  intro P σ_sq
  have hlam0 : 0 ≤ lam :=
    le_trans (weightedL2OpNorm_nonneg hμ_nonneg (sub_stationaryProj_preserves_null hA_rev)) hlam
  have hP_le1 : ∀ s : Set (ℕ → V), P.real s ≤ 1 := fun s ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P) (s := s))
  by_cases hu0 : u = 0
  · subst hu0; have := hP_le1 {ω | 0 ≤ |∑ i : Fin n, f i (ω i)|}
    simp only [zero_pow two_ne_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one]; linarith
  have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  by_cases hlam_eq : lam = 1
  · subst hlam_eq; have := hP_le1 {ω | u ≤ |∑ i : Fin n, f i (ω i)|}
    simp only [sub_self, mul_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one]; linarith
  have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 hlam_eq
  have hα_pos : 0 < 1 - lam ^ 2 := by nlinarith
  cases n with
  | zero =>
      rw [show {ω : ℕ → V | u ≤ |∑ i : Fin 0, f i (ω i)|} = ∅ from by
        ext ω; simp [not_le.mpr hu_pos], measureReal_empty]; positivity
  | succ m =>
      by_cases hσ0 : σ_sq = 0
      · have hf_zero : ∀ (i : Fin (m + 1)) (v : V), 0 < μ v → f i v = 0 := fun i v hv ↦ by
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun w _ ↦
            mul_nonneg (hμ_nonneg w) (sq_nonneg _)).mp hσ0 i (Finset.mem_univ i)
          have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
            mul_nonneg (hμ_nonneg w) (sq_nonneg _)).mp h1 v (Finset.mem_univ v)
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hv.ne')
        let E : Set (Fin (m + 1) → V) := {p | u ≤ |∑ i : Fin (m + 1), f i (p i)|}
        have hprob0 : P.real {ω | (fun i : Fin (m + 1) ↦ ω i) ∈ E} = 0 := by
          rw [measureReal_markovChainLaw_prefix hμ_nonneg hμ_sum hA_nonneg hA_row m E]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          by_cases hp : p ∈ E
          · rw [Set.indicator_of_mem hp]
            by_cases hall : ∀ i : Fin (m + 1), 0 < μ (p i)
            · exfalso; have hp' : u ≤ |∑ i : Fin (m + 1), f i (p i)| := hp
              rw [Finset.sum_eq_zero fun i _ ↦ hf_zero i (p i) (hall i), abs_zero] at hp'; linarith
            · push Not at hall; obtain ⟨i, hi⟩ := hall
              exact path_weight_zero_of_null_step hA_rev p ⟨i, le_antisymm hi (hμ_nonneg _)⟩
          · exact Set.indicator_of_notMem hp _
        change P.real {ω | (fun i : Fin (m + 1) ↦ ω i) ∈ E} ≤ _; rw [hprob0]; positivity
      have hσ_pos : 0 < σ_sq := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (hμ_nonneg v) (sq_nonneg _)) (Ne.symm hσ0)
      have hden_pos : 0 < 4 * σ_sq + 5 * u * M := by positivity
      let r : ℝ := u * (1 - lam ^ 2) / (4 * σ_sq + 5 * u * M)
      have hr_pos : 0 < r := div_pos (mul_pos hu_pos hα_pos) hden_pos
      have ht : 5 * (r * M) < 1 - lam ^ 2 := by
        rw [show 5 * (r * M) = (1 - lam ^ 2) * (5 * u * M / (4 * σ_sq + 5 * u * M)) by
          simp only [r]; ring]
        nlinarith [(div_lt_one hden_pos).mpr (show 5 * u * M < 4 * σ_sq + 5 * u * M by linarith)]
      have hexp_alg : 2 * σ_sq * r ^ 2 / (1 - lam ^ 2 - 5 * (r * M)) - r * u =
          - u ^ 2 * (1 - lam ^ 2) / (8 * σ_sq + 10 * u * M) := by
        rw [show 1 - lam ^ 2 - 5 * (r * M) =
          (1 - lam ^ 2) * (4 * σ_sq) / (4 * σ_sq + 5 * u * M) by
            simp only [r]; field_simp [hden_pos.ne']; ring]
        simp only [r]; field_simp [hden_pos.ne', hα_pos.ne', hσ_pos.ne']; ring
      have hone_side : ∀ g : Fin (m + 1) → V → ℝ,
          (∀ i, ∑ v : V, μ v * g i v = 0) → (∀ i v, |g i v| ≤ M) →
          (∑ i : Fin (m + 1), ∑ v : V, μ v * (g i v) ^ 2) = σ_sq →
          P.real {ω | u ≤ ∑ i : Fin (m + 1), g i (ω i)} ≤
            Real.exp (- u ^ 2 * (1 - lam ^ 2) / (8 * σ_sq + 10 * u * M)) := by
        intro g hg_mean hg_bound hg_sq
        let S_g : (ℕ → V) → ℝ := fun ω ↦ ∑ i : Fin (m + 1), g i (ω i)
        have hS_meas : Measurable S_g := Finset.measurable_sum Finset.univ fun i _ ↦
          (Measurable.of_discrete (f := g i)).comp (measurable_pi_apply i.val)
        have hint_exp : Integrable (fun ω ↦ Real.exp (r * S_g ω)) P := Integrable.of_bound
          (Real.measurable_exp.comp (measurable_const.mul hS_meas)).aestronglyMeasurable
          (Real.exp (r * ((m + 1 : ℝ) * M))) (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
            exact mul_le_mul_of_nonneg_left (le_trans
              (Finset.sum_le_sum fun i _ ↦ le_trans (le_abs_self _) (hg_bound i (ω i)))
              (by simp)) hr_pos.le)
        have hsub : {ω | u ≤ S_g ω} = {ω | Real.exp (r * u) ≤ Real.exp (r * S_g ω)} := by
          ext ω; simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
          exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hr_pos.le,
            fun h ↦ le_of_mul_le_mul_left h hr_pos⟩
        have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint_exp (Real.exp (r * u))
        have hmgf := reversible_markov_mgf_bound hμ_nonneg hμ_sum hA_nonneg hA_row hA_rev
          hlam hlam_lt g hg_mean hg_bound hr_pos.le hM ht; rw [hg_sq] at hmgf
        calc P.real {ω | u ≤ S_g ω}
            = Real.exp (-r * u) * (Real.exp (r * u) *
                P.real {ω | Real.exp (r * u) ≤ Real.exp (r * S_g ω)}) := by
                rw [hsub, ← mul_assoc, ← Real.exp_add,
                  show -r * u + r * u = 0 by ring, Real.exp_zero, one_mul]
          _ ≤ Real.exp (-r * u) * Real.exp (2 * σ_sq * r ^ 2 / (1 - lam ^ 2 - 5 * (r * M))) :=
                mul_le_mul_of_nonneg_left (le_trans hm hmgf) (Real.exp_pos _).le
          _ = Real.exp (- u ^ 2 * (1 - lam ^ 2) / (8 * σ_sq + 10 * u * M)) := by
                rw [← Real.exp_add, ← hexp_alg]; congr 1; ring
      have hneg_side := hone_side (fun i v ↦ -f i v)
        (fun i ↦ by simp_rw [mul_neg, Finset.sum_neg_distrib]; rw [hmean i, neg_zero])
        (fun i v ↦ by simpa [abs_neg] using hbound i v)
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      rw [show 2 * (1 - lam) - (1 - lam) ^ 2 = 1 - lam ^ 2 by ring]
      exact (le_trans (measureReal_mono fun ω hω ↦ by
        simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib]; exact le_abs.mp hω)
        (le_trans (measureReal_union_le _ _)
          (add_le_add (hone_side f hmean hbound rfl) hneg_side))).trans_eq (by ring)

/-- **Paulin's Reversible Markov Chain Bernstein Inequality**: for a finite-state stationary
reversible Markov chain with transition matrix `A`, stationary weight `μ`, $L^2(\mu)$ spectral
contraction bound `lam` on `A - E_μ` (`lam ≤ 1`), and zero-mean observables `f i` bounded in
absolute value by `M` with total stationary variance `σ_sq`, for every `u ≥ 0`,
$$\mathbb{P}\!\left(\left|\sum_{i} f_i(\omega_i)\right| \ge u\right)
  \le 2 \exp\!\left(-\frac{u^2 (2(1-\lambda) - (1-\lambda)^2)}{8\sigma^2 + 20 u M}\right).$$ -/
theorem reversible_markov_bernstein
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hA_rev : ∀ u v, μ u * A u v = μ v * A v u)
    {lam : ℝ} (hlam : weightedL2OpNorm μ (A - stationaryProj μ) ≤ lam) (hlam1 : lam ≤ 1)
    {n : ℕ} (f : Fin n → V → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hmean : ∀ i, ∑ v : V, μ v * f i v = 0) (hbound : ∀ i v, |f i v| ≤ M)
    {u : ℝ} (hu : 0 ≤ u) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ_nonneg hμ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    let σ_sq := ∑ i : Fin n, ∑ v : V, μ v * (f i v) ^ 2
    P.real {ω | u ≤ |∑ i : Fin n, f i (ω i)|} ≤
      2 * Real.exp (- u ^ 2 * (2 * (1 - lam) - (1 - lam) ^ 2) / (8 * σ_sq + 20 * u * M)) := by
  intro P σ_sq
  refine le_trans (reversible_markov_bernstein_sharp hμ_nonneg hμ_sum hA_nonneg hA_row hA_rev
    hlam hlam1 f hM hmean hbound hu)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hlam0 : 0 ≤ lam :=
    le_trans (weightedL2OpNorm_nonneg hμ_nonneg (sub_stationaryProj_preserves_null hA_rev)) hlam
  have hσ_nonneg : 0 ≤ σ_sq :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (hμ_nonneg v) (sq_nonneg _)
  change _ / (8 * σ_sq + 10 * u * M) ≤ _ / (8 * σ_sq + 20 * u * M)
  by_cases hd : 8 * σ_sq + 10 * u * M = 0
  · rw [hd, show 8 * σ_sq + 20 * u * M = 0 by nlinarith [mul_nonneg hu hM]]
  · have hdiv := div_le_div_of_nonneg_left
      (mul_nonneg (sq_nonneg u) (show 0 ≤ 2 * (1 - lam) - (1 - lam) ^ 2 by nlinarith))
      (lt_of_le_of_ne (by positivity) (Ne.symm hd))
      (show 8 * σ_sq + 10 * u * M ≤ 8 * σ_sq + 20 * u * M by nlinarith [mul_nonneg hu hM])
    simp_rw [neg_mul, neg_div]; exact neg_le_neg hdiv

/-- **Two-distance Bernstein increment corollary**: under the hypotheses of
`ProbabilityTheory.reversible_markov_bernstein` with `0 ≤ lam < 1`, if `r` satisfies both
`r * (20 * M / (1 - lam)) ≤ u` and `r * (16 * σ_sq / (1 - lam)) ≤ u ^ 2`, then the tail
probability at threshold `u > 0` is at most `2 * exp (-r)`. -/
theorem reversible_markov_bernstein_two_distance
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hA_rev : ∀ u v, μ u * A u v = μ v * A v u)
    {lam : ℝ} (hlam : weightedL2OpNorm μ (A - stationaryProj μ) ≤ lam)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {n : ℕ} (f : Fin n → V → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hmean : ∀ i, ∑ v : V, μ v * f i v = 0) (hbound : ∀ i v, |f i v| ≤ M)
    {u r : ℝ} (hu : 0 < u) (h1 : r * (20 * M / (1 - lam)) ≤ u)
    (h2 : r * (16 * (∑ i : Fin n, ∑ v : V, μ v * (f i v) ^ 2) / (1 - lam)) ≤ u ^ 2) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ_nonneg hμ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    P.real {ω | u ≤ |∑ i : Fin n, f i (ω i)|} ≤ 2 * Real.exp (-r) := by
  intro P; set σ_sq := ∑ i : Fin n, ∑ v : V, μ v * (f i v) ^ 2
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hσ_nonneg : 0 ≤ σ_sq :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (hμ_nonneg v) (sq_nonneg _)
  by_cases hden0 : 8 * σ_sq + 10 * u * M = 0
  · have hf0 : ∀ i v, f i v = 0 := fun i v ↦
      abs_nonpos_iff.mp ((show M = 0 by nlinarith [mul_nonneg hu.le hM]) ▸ hbound i v)
    rw [show {ω : ℕ → V | u ≤ |∑ i : Fin n, f i (ω i)|} = ∅ from by
      ext ω; simp [hf0, not_le.mpr hu], measureReal_empty]; positivity
  · have hden_pos : 0 < 8 * σ_sq + 10 * u * M := lt_of_le_of_ne (by positivity) (Ne.symm hden0)
    refine le_trans (reversible_markov_bernstein_sharp hμ_nonneg hμ_sum hA_nonneg hA_row hA_rev
      hlam hlam1.le f hM hmean hbound hu.le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have h1u : 20 * r * u * M ≤ u ^ 2 * (1 - lam) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h1lam.le) hu.le
      rw [show r * (20 * M / (1 - lam)) * (1 - lam) * u = 20 * r * u * M by
        field_simp [h1lam.ne']] at hm; nlinarith
    have h2' : 16 * r * σ_sq ≤ u ^ 2 * (1 - lam) := by
      have hm := mul_le_mul_of_nonneg_right h2 h1lam.le
      rwa [show r * (16 * σ_sq / (1 - lam)) * (1 - lam) = 16 * r * σ_sq by
        field_simp [h1lam.ne']] at hm
    have hsum : r * (8 * σ_sq + 10 * u * M) ≤ u ^ 2 * (2 * (1 - lam) - (1 - lam) ^ 2) := by
      have := mul_le_mul_of_nonneg_left (show 1 - lam ≤ 2 * (1 - lam) - (1 - lam) ^ 2 by
        nlinarith) (sq_nonneg u); linarith
    change -u ^ 2 * (2 * (1 - lam) - (1 - lam) ^ 2) / (8 * σ_sq + 10 * u * M) ≤ -r
    rw [neg_mul, neg_div]; exact neg_le_neg ((le_div_iff₀ hden_pos).mpr hsum)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
private lemma path_pair_sum_eq_weightedL2Inner {μ : V → ℝ} {A : Matrix V V ℝ}
    (hA_row : ∀ u, ∑ v : V, A u v = 1) (hinv : ∀ v, ∑ u : V, μ u * A u v = μ v) :
    ∀ (m : ℕ) (i j : Fin (m + 1)), i ≤ j → ∀ (g h : V → ℝ),
      (∑ p : Fin (m + 1) → V,
        (μ (p 0) * ∏ k : Fin m, A (p k.castSucc) (p k.succ)) * (g (p i) * h (p j))) =
      weightedL2Inner μ g ((A ^ (j.val - i.val)) *ᵥ h)
  | 0, i, j, _, g, h => by
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i; obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      simp only [Fin.val_zero, tsub_self, pow_zero, Matrix.one_mulVec, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one, weightedL2Inner_def]
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) V)
        (fun p : Fin 1 → V ↦ μ (p 0) * (g (p 0) * h (p 0)))
        (fun v : V ↦ μ v * (g v * h v)) (fun _ ↦ rfl)]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | m + 1, i, j, hij, g, h => by
      refine Fin.cases (fun hij ↦ ?_) (fun i' hij ↦ ?_) i hij
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.val_zero, Fin.val_last, tsub_zero, weightedL2Inner_def]
          have hpow : ∀ v, ((A ^ (m + 1)) *ᵥ h) v = ∑ q : Fin (m + 2) → V,
              if q 0 = v then (∏ k : Fin (m + 1), A (q k.castSucc) (q k.succ)) *
                h (q (Fin.last (m + 1))) else 0 := fun v ↦ by
            rw [← chainMatrix_const_one A (m + 1), chainMatrix_mulVec_eq_sum]; simp
          simp_rw [hpow, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ by
            simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
        · rw [Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (m + 2) ↦ V)).symm _
            (fun x : V × (Fin (m + 1) → V) ↦
              ((μ (x.2 0) * ∏ k : Fin m, A (x.2 k.castSucc) (x.2 k.succ)) *
                (g (x.2 0) * h (x.2 j'))) * A (x.2 (Fin.last m)) x.1)
            (fun p ↦ by
              simp only [Fin.snocEquiv_symm_apply, Fin.prod_univ_castSucc, Fin.succ_last,
                Fin.init, Fin.castSucc_zero, Fin.succ_castSucc]; ring),
            Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hA_row, mul_one]
          simpa using path_pair_sum_eq_weightedL2Inner hA_row hinv m 0 j' (Fin.zero_le j') g h
      · obtain ⟨j', rfl⟩ : ∃ j' : Fin (m + 1), j = j'.succ :=
          Fin.cases (fun h0 ↦ absurd h0 (by rw [Fin.le_def]; simp)) (fun j' _ ↦ ⟨j', rfl⟩) j hij
        rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 2) ↦ V)).symm _
          (fun x : V × (Fin (m + 1) → V) ↦
            (μ x.1 * A x.1 (x.2 0)) *
              ((∏ k : Fin m, A (x.2 k.castSucc) (x.2 k.succ)) * (g (x.2 i') * h (x.2 j'))))
          (fun p ↦ by
            simp only [Fin.consEquiv_symm_apply, Fin.prod_univ_succ, Fin.castSucc_zero,
              Fin.succ_zero_eq_one, Fin.castSucc_succ, Fin.tail]; ring),
          Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [show ∀ q : Fin (m + 1) → V,
            (∑ v : V, (μ v * A v (q 0)) *
              ((∏ k : Fin m, A (q k.castSucc) (q k.succ)) * (g (q i') * h (q j')))) =
            (μ (q 0) * ∏ k : Fin m, A (q k.castSucc) (q k.succ)) * (g (q i') * h (q j')) from
          fun q ↦ by rw [← Finset.sum_mul, hinv (q 0)]; ring]
        simpa [Nat.succ_sub_succ] using path_pair_sum_eq_weightedL2Inner hA_row hinv m
          i' j' (Fin.succ_le_succ_iff.mp hij) g h

/-- **$L^2$ Variance Bound for Stationary Reversible Markov Chains**: for a finite-state stationary
reversible Markov chain with spectral contraction bound `lam < 1` on `A - E_μ` and zero-mean
observables `f i`,
$$\mathbb{E}\!\left[\left(\sum_{i} f_i(\omega_i)\right)^2\right]
  \le \frac{2}{1 - \lambda} \sum_{i} \sum_{v} \mu(v) f_i(v)^2.$$ -/
theorem reversible_markov_sum_sq_integral_le
    {μ : V → ℝ} (hμ_nonneg : ∀ v, 0 ≤ μ v) (hμ_sum : ∑ v : V, μ v = 1)
    {A : Matrix V V ℝ} (hA_nonneg : ∀ u v, 0 ≤ A u v) (hA_row : ∀ u, ∑ v : V, A u v = 1)
    (hA_rev : ∀ u v, μ u * A u v = μ v * A v u)
    {lam : ℝ} (hlam : weightedL2OpNorm μ (A - stationaryProj μ) ≤ lam) (hlam1 : lam < 1)
    {n : ℕ} (f : Fin n → V → ℝ) (hmean : ∀ i, ∑ v : V, μ v * f i v = 0) :
    let P := TauCeti.Probability.markovChainLaw (probVecMeasure μ hμ_nonneg hμ_sum)
      (stochasticMatrixKernel A hA_nonneg hA_row)
    ∫ ω, (∑ i : Fin n, f i (ω i)) ^ 2 ∂P ≤
      (2 / (1 - lam)) * ∑ i : Fin n, ∑ v : V, μ v * (f i v) ^ 2 := by
  intro P
  have hlam0 : 0 ≤ lam :=
    le_trans (weightedL2OpNorm_nonneg hμ_nonneg (sub_stationaryProj_preserves_null hA_rev)) hlam
  have hinv := invariant_of_reversible hA_row hA_rev
  have hpow : ∀ (k : ℕ) {g : V → ℝ}, (∑ v : V, μ v * g v = 0) →
      weightedL2Norm μ ((A ^ k) *ᵥ g) ≤ lam ^ k * weightedL2Norm μ g := fun k g hg ↦ by
    have hE : (stationaryProj μ) *ᵥ g = 0 := by ext u; rw [stationaryProj_mulVec, Pi.zero_apply, hg]
    induction k with
    | zero => simp
    | succ k ih =>
        rw [show (A ^ (k + 1)) *ᵥ g = (A - stationaryProj μ) *ᵥ ((A ^ k) *ᵥ g) from by
          rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
            Matrix.mulVec_mulVec (M := stationaryProj μ), stationaryProj_mul_pow hinv k,
            hE, sub_zero]]
        exact (le_trans (le_trans (weightedL2Norm_mulVec_le hμ_nonneg
            (sub_stationaryProj_preserves_null hA_rev) _)
          (mul_le_mul_of_nonneg_right hlam (weightedL2Norm_nonneg _ _)))
          (mul_le_mul_of_nonneg_left ih hlam0)).trans_eq (by rw [pow_succ']; ring)
  cases n with
  | zero => simp
  | succ m =>
      have hgeom : ∀ k : ℕ, ∑ d ∈ Finset.range k, lam ^ d ≤ 1 / (1 - lam) := fun k ↦ by
        have h1 : 0 < 1 - lam := sub_pos.mpr hlam1
        rw [geom_sum_eq hlam1.ne, show (lam ^ k - 1) / (lam - 1) = (1 - lam ^ k) / (1 - lam) by
          field_simp [h1.ne', (sub_ne_zero.mpr hlam1.ne)]; ring]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hlam0 k]) h1.le
      have hdist : ∀ i : Fin (m + 1),
          ∑ j : Fin (m + 1), lam ^ (max i.val j.val - min i.val j.val) ≤ 2 / (1 - lam) := fun i ↦ by
        have hside : ∀ (S : Finset (Fin (m + 1))) (φ : Fin (m + 1) → ℕ) (k : ℕ), Set.InjOn φ S →
            (∀ j ∈ S, φ j < k ∧ max i.val j.val - min i.val j.val = φ j) →
            ∑ j ∈ S, lam ^ (max i.val j.val - min i.val j.val) ≤ 1 / (1 - lam) :=
                fun S φ k hinj hφ ↦ by
          rw [show ∑ j ∈ S, lam ^ (max i.val j.val - min i.val j.val) =
              ∑ d ∈ S.image φ, lam ^ d from by
            rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun j hj ↦ by rw [(hφ j hj).2]]
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_)
            fun _ _ _ ↦ pow_nonneg hlam0 _) (hgeom k)
          rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩; exact Finset.mem_range.mpr (hφ j hj).1
        let S_le := Finset.univ.filter fun j : Fin (m + 1) ↦ j.val ≤ i.val
        let S_ge := Finset.univ.filter fun j : Fin (m + 1) ↦ i.val ≤ j.val
        have hcov : ∑ j : Fin (m + 1), lam ^ (max i.val j.val - min i.val j.val) ≤
            (∑ j ∈ S_le, lam ^ (max i.val j.val - min i.val j.val)) +
              ∑ j ∈ S_ge, lam ^ (max i.val j.val - min i.val j.val) := by
          rw [show Finset.univ = S_le ∪ S_ge from by ext j; simp [S_le, S_ge, le_total]]
          have := Finset.sum_nonneg (s := S_le ∩ S_ge) fun j _ ↦
            pow_nonneg hlam0 (max i.val j.val - min i.val j.val)
          linarith [Finset.sum_union_inter (s₁ := S_le) (s₂ := S_ge)
            (f := fun j : Fin (m + 1) ↦ lam ^ (max i.val j.val - min i.val j.val))]
        have h1 := hside S_le (fun j ↦ i.val - j.val) (i.val + 1)
          (fun a ha b hb hab ↦ by
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            dsimp only at hab; exact Fin.ext (by omega))
          (fun j hj ↦ by
            have hj' : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
            exact ⟨by omega, by rw [max_eq_left hj', min_eq_right hj']⟩)
        have h2 := hside S_ge (fun j ↦ j.val - i.val) (m + 1 - i.val)
          (fun a ha b hb hab ↦ by
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            dsimp only at hab; exact Fin.ext (by omega))
          (fun j hj ↦ by
            have hj' : i.val ≤ j.val := (Finset.mem_filter.mp hj).2
            exact ⟨by omega, by rw [max_eq_right hj', min_eq_left hj']⟩)
        exact (le_trans hcov (add_le_add h1 h2)).trans_eq (by ring)
      rw [integral_markovChainLaw_prefix hμ_nonneg hμ_sum hA_nonneg hA_row m
        (fun p ↦ (∑ i : Fin (m + 1), f i (p i)) ^ 2),
        show (∑ p : Fin (m + 1) → V,
            (μ (p 0) * ∏ k : Fin m, A (p k.castSucc) (p k.succ)) *
              (∑ i : Fin (m + 1), f i (p i)) ^ 2) =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ p : Fin (m + 1) → V,
            (μ (p 0) * ∏ k : Fin m, A (p k.castSucc) (p k.succ)) * (f i (p i) * f j (p j)) from by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      have hord : ∀ (a b : Fin (m + 1)), a ≤ b →
          (∑ p : Fin (m + 1) → V,
            (μ (p 0) * ∏ k : Fin m, A (p k.castSucc) (p k.succ)) * (f a (p a) * f b (p b))) ≤
          lam ^ (b.val - a.val) *
            ((weightedL2Norm μ (f a) ^ 2 + weightedL2Norm μ (f b) ^ 2) / 2) := fun a b hab ↦ by
        rw [path_pair_sum_eq_weightedL2Inner hA_row hinv m a b hab]
        exact le_trans ((le_trans (le_trans (le_abs_self _) (abs_weightedL2Inner_le hμ_nonneg _ _))
          (mul_le_mul_of_nonneg_left (hpow _ (hmean b)) (weightedL2Norm_nonneg _ _))).trans_eq
            (by ring : _ =
                lam ^ (b.val - a.val) * (weightedL2Norm μ (f a) * weightedL2Norm μ (f b))))
          (mul_le_mul_of_nonneg_left
            (by nlinarith [sq_nonneg (weightedL2Norm μ (f a) - weightedL2Norm μ (f b))])
            (pow_nonneg hlam0 _))
      have hpair_le : ∀ i j : Fin (m + 1),
          (∑ p : Fin (m + 1) → V,
            (μ (p 0) * ∏ k : Fin m, A (p k.castSucc) (p k.succ)) * (f i (p i) * f j (p j))) ≤
          lam ^ (max i.val j.val - min i.val j.val) *
            ((weightedL2Norm μ (f i) ^ 2 + weightedL2Norm μ (f j) ^ 2) / 2) := fun i j ↦ by
        by_cases hij : i ≤ j
        · rw [max_eq_right (Fin.le_def.mp hij), min_eq_left (Fin.le_def.mp hij)]; exact hord i j hij
        · have hji : j ≤ i := le_of_not_ge hij
          rw [max_eq_left (Fin.le_def.mp hji), min_eq_right (Fin.le_def.mp hji),
            add_comm (weightedL2Norm μ (f i) ^ 2)]
          simpa [mul_comm (f i _)] using hord j i hji
      have hsym_sum :
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), lam ^ (max i.val j.val - min i.val j.val) *
            ((weightedL2Norm μ (f i) ^ 2 + weightedL2Norm μ (f j) ^ 2) / 2)) =
          ∑ i : Fin (m + 1), weightedL2Norm μ (f i) ^ 2 *
            ∑ j : Fin (m + 1), lam ^ (max i.val j.val - min i.val j.val) := by
        simp_rw [← mul_div_assoc, mul_add, add_div, Finset.sum_add_distrib]
        rw [show (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              lam ^ (max i.val j.val - min i.val j.val) * weightedL2Norm μ (f j) ^ 2 / 2) =
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              lam ^ (max i.val j.val - min i.val j.val) * weightedL2Norm μ (f i) ^ 2 / 2 from by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [max_comm, min_comm], ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      calc _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), lam ^ (max i.val j.val - min i.val j.val) *
                ((weightedL2Norm μ (f i) ^ 2 + weightedL2Norm μ (f j) ^ 2) / 2) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_le i j
        _ = _ := hsym_sum
        _ ≤ ∑ i : Fin (m + 1), weightedL2Norm μ (f i) ^ 2 * (2 / (1 - lam)) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hdist i) (sq_nonneg _)
        _ = (2 / (1 - lam)) * ∑ i : Fin (m + 1), ∑ v : V, μ v * (f i v) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [weightedL2Norm_sq hμ_nonneg, mul_comm]

end MainTheorems

/-! ### 6. Non-Vacuity Witness on `Fin 2` -/
section Witness
/-- Two-state reversible transition matrix
$\begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$. -/
def twoStateReversibleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (3 / 4 : ℝ) else 1 / 4
/-- Uniform probability weight $(1/2, 1/2)$ on `Fin 2`. -/
def twoStateUniformWeight : Fin 2 → ℝ := fun _ ↦ 1 / 2
lemma twoStateUniformWeight_nonneg (v : Fin 2) : 0 ≤ twoStateUniformWeight v := by
  simp [twoStateUniformWeight]
lemma twoStateUniformWeight_sum : ∑ v : Fin 2, twoStateUniformWeight v = 1 := by
  norm_num [Fin.sum_univ_two, twoStateUniformWeight]
lemma twoStateReversibleMatrix_nonneg (u v : Fin 2) : 0 ≤ twoStateReversibleMatrix u v := by
  fin_cases u <;> fin_cases v <;> norm_num [twoStateReversibleMatrix]
lemma twoStateReversibleMatrix_row_sum (u : Fin 2) :
    ∑ v : Fin 2, twoStateReversibleMatrix u v = 1 := by
  fin_cases u <;> norm_num [Fin.sum_univ_two, twoStateReversibleMatrix]
lemma twoStateReversibleMatrix_rev (u v : Fin 2) :
    twoStateUniformWeight u * twoStateReversibleMatrix u v =
      twoStateUniformWeight v * twoStateReversibleMatrix v u := by
  fin_cases u <;> fin_cases v <;> norm_num [twoStateUniformWeight, twoStateReversibleMatrix]
lemma twoStateReversible_opNorm_le_half :
    weightedL2OpNorm twoStateUniformWeight
      (twoStateReversibleMatrix - stationaryProj twoStateUniformWeight) ≤ 1 / 2 := by
  refine weightedL2OpNorm_le_of_mulVec_le (by norm_num) fun f ↦ ?_
  rw [weightedL2Norm_def, weightedL2Norm_def,
    show ∑ v : Fin 2, twoStateUniformWeight v *
        (((twoStateReversibleMatrix - stationaryProj twoStateUniformWeight) *ᵥ f) v) ^ 2 =
      (1 / 16 : ℝ) * (f 0 - f 1) ^ 2 from by
      simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct,
        twoStateReversibleMatrix, twoStateUniformWeight, stationaryProj_apply]; ring]
  exact (Real.sqrt_le_sqrt (by
    simp only [Fin.sum_univ_two, twoStateUniformWeight]; nlinarith [sq_nonneg (f 0 + f 1)] :
    (1 / 16 : ℝ) * (f 0 - f 1) ^ 2 ≤
      (1 / 2 : ℝ) ^ 2 * ∑ v : Fin 2, twoStateUniformWeight v * (f v) ^ 2)).trans_eq
    (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)])
/-- Non-vacuity witness instantiating `ProbabilityTheory.reversible_markov_bernstein` on the
nontrivial two-state reversible Markov chain with $\lambda = 1/2$. -/
theorem twoStateReversible_bernstein_witness (n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    let P := TauCeti.Probability.markovChainLaw
      (probVecMeasure twoStateUniformWeight twoStateUniformWeight_nonneg twoStateUniformWeight_sum)
      (stochasticMatrixKernel twoStateReversibleMatrix
        twoStateReversibleMatrix_nonneg twoStateReversibleMatrix_row_sum)
    let f : Fin n → Fin 2 → ℝ := fun _ v ↦ if v = 0 then 1 else -1
    P.real {ω | u ≤ |∑ i : Fin n, f i (ω i)|} ≤
      2 * Real.exp (- u ^ 2 * (3 / 4) / (8 * (n : ℝ) + 20 * u)) := by
  intro P f
  have hbern := reversible_markov_bernstein
    twoStateUniformWeight_nonneg twoStateUniformWeight_sum
    twoStateReversibleMatrix_nonneg twoStateReversibleMatrix_row_sum twoStateReversibleMatrix_rev
    twoStateReversible_opNorm_le_half (by norm_num) f zero_le_one
    (fun _ ↦ by norm_num [Fin.sum_univ_two, twoStateUniformWeight, f])
    (fun _ v ↦ by fin_cases v <;> norm_num [f]) hu
  dsimp only at hbern
  have hvar : (∑ i : Fin n, ∑ v : Fin 2, twoStateUniformWeight v * (f i v) ^ 2) = (n : ℝ) := by
    simp [twoStateUniformWeight, f]
  rwa [hvar, show (2 : ℝ) * (1 - 1 / 2) - (1 - 1 / 2) ^ 2 = 3 / 4 by norm_num, mul_one] at hbern
end Witness
end ProbabilityTheory
end
end
