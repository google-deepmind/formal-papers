module

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Agent Belief Consensus, Spectral Contraction, and Dispersion Bounds

Reusable optimization infrastructure for multi-agent belief consensus, spectral dispersion
contraction under symmetric positive semidefinite doubly stochastic mixing, and perturbed projected
consensus recursions on `PiLp 2 (ι → E)` over any real inner product space `E`:

1. **Network average, consensus replication, and dispersion measures**: the network arithmetic
   average `Optimization.agentAvg`, consensus embedding `Optimization.consensusReplicate`, squared
   consensus dispersion `Optimization.consensusDispersionSq` (with coordinate sum, pairwise sum,
   Kronecker centering projection, and parallel-axis identities), and Euclidean dispersion
   `Optimization.consensusDispersion`.
2. **Projection non-expansiveness**: coordinatewise metric projection onto any nonempty closed
   convex set `X ⊆ E` does not increase consensus dispersion
   (`Optimization.consensusDispersionSq_metricProj_le`,
   `Optimization.consensusDispersion_metricProj_le`).
3. **Doubly stochastic mixing and spectral contraction**: average preservation
   (`Optimization.agentAvg_kronIdMap`), consensus-point distance contraction
   (`Optimization.sum_norm_kronIdMap_sub_sq_le`), second-largest eigenvalue bound
   `Optimization.secondLargestEigenvalueMax`, and sharp spectral dispersion contraction
   (`Optimization.consensusDispersionSq_kronIdMap_le`,
   `Optimization.consensusDispersion_kronIdMap_le`).
4. **Perturbed projected consensus recursions**: Young-type quadratic dispersion recursion
   (`Optimization.consensusDispersionSq_proj_kronIdMap_sub_le`), triangle-inequality recursion
   (`Optimization.consensusDispersion_proj_kronIdMap_sub_le`), and finite-horizon linear contraction
   summation (`Optimization.sum_le_of_linear_contraction`).
5. **Non-vacuity and sharpness witnesses**: concrete lazy-cycle doubly stochastic PSD witness on
   `Fin 3` together with counterexamples demonstrating necessity of positive semidefiniteness and
   double stochasticity.

## Main declarations

- `Optimization.agentAvg`, `Optimization.agentAvg_def`, `Optimization.agentAvg_consensusReplicate`.
- `Optimization.consensusReplicate`, `Optimization.consensusReplicate_def`,
  `Optimization.consensusReplicate_apply`.
- `Optimization.consensusDispersionSq`, `Optimization.consensusDispersionSq_def`,
  `Optimization.consensusDispersionSq_eq_sum`, `Optimization.consensusDispersionSq_nonneg`,
  `Optimization.consensusDispersionSq_eq_sum_pair`,
  `Optimization.consensusDispersionSq_le_sum_norm_sq`,
  `Optimization.norm_sub_sq_le_two_mul_consensusDispersionSq`.
- `Optimization.consensusDispersion`, `Optimization.consensusDispersion_def`,
  `Optimization.consensusDispersion_nonneg`, `Optimization.consensusDispersion_sq`,
  `Optimization.consensusDispersion_eq_zero_iff`.
- `Optimization.consensusDispersionSq_metricProj_le`,
  `Optimization.consensusDispersion_metricProj_le`.
- `Optimization.inner_kronIdMap_left`,
  `Optimization.kronIdMap_consensusReplicate_of_mem_doublyStochastic`,
  `Optimization.agentAvg_kronIdMap`, `Optimization.sum_norm_kronIdMap_sub_sq_le`,
  `Optimization.consensusDispersionSq_kronIdMap_le_of_doublyStochastic`.
- `Optimization.secondLargestEigenvalueMax`, `Optimization.secondLargestEigenvalueMax_def`,
  `Optimization.secondLargestEigenvalueMax_nonneg`,
  `Optimization.secondLargestEigenvalueMax_le_one`,
  `Optimization.consensusDispersionSq_kronIdMap_le`,
  `Optimization.consensusDispersion_kronIdMap_le`,
  `Optimization.consensusDispersionSq_kronIdMap_pow_le`,
  `Optimization.consensusDispersion_kronIdMap_pow_le`.
- `Optimization.consensusDispersionSq_proj_kronIdMap_sub_le`,
  `Optimization.consensusDispersionSq_proj_kronIdMap_sub_le_one_sub`,
  `Optimization.consensusDispersion_proj_kronIdMap_sub_le`,
  `Optimization.le_of_linear_contraction`, `Optimization.sum_le_of_linear_contraction_seq`,
  `Optimization.sum_le_of_linear_contraction`.
- `Optimization.lazyCycleMatrixThree`, `Optimization.lazyCycleMatrixThree_consensus_witness`,
  `Optimization.exists_not_posSemidef_doublyStochastic_fin_three`,
  `Optimization.exists_not_doublyStochastic_posSemidef_fin_three`.

## References

* Zhaoye Pan, Haozhe Lei, Fan Zuo, Zilin Bian, Tao Li, *Distributed Online Convex Optimization
  with Nonseparable Costs and Constraints*, arXiv:2602.10452 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Optimization

/-! ### 1. Network Average, Consensus Replication, and Dispersion Measures -/

section DispersionDefs

/-- Network-wide arithmetic average `(card ι)⁻¹ • ∑ i, x i` of agent states
`x : PiLp 2 fun _ : ι ↦ E`. -/
noncomputable def agentAvg {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (x : PiLp 2 fun _ : ι ↦ E) : E :=
  (1 / (Fintype.card ι : ℝ)) • ∑ i, x i

/-- Definitional unfolding of `Optimization.agentAvg`. -/
theorem agentAvg_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (x : PiLp 2 fun _ : ι ↦ E) :
    agentAvg x = (1 / (Fintype.card ι : ℝ)) • ∑ i, x i := rfl

/-- Consensus replication embedding `z ↦ (i ↦ z)` into `PiLp 2 fun _ : ι ↦ E`. -/
def consensusReplicate {ι E : Type*} (z : E) : PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun _ ↦ z

/-- Definitional unfolding of `Optimization.consensusReplicate`. -/
theorem consensusReplicate_def {ι E : Type*} (z : E) :
    consensusReplicate (ι := ι) z = WithLp.toLp 2 fun _ ↦ z := rfl

/-- Coordinate evaluation of `Optimization.consensusReplicate`. -/
@[simp, grind =]
theorem consensusReplicate_apply {ι E : Type*} (z : E) (i : ι) :
    consensusReplicate (ι := ι) z i = z := rfl

@[simp]
theorem consensusReplicate_zero {ι E : Type*} [NormedAddCommGroup E] :
    consensusReplicate (ι := ι) (0 : E) = 0 := by
  ext; simp

@[simp]
theorem consensusReplicate_add {ι E : Type*} [NormedAddCommGroup E] (y z : E) :
    consensusReplicate (ι := ι) (y + z) = consensusReplicate y + consensusReplicate z := by
  ext; simp

@[simp]
theorem consensusReplicate_sub {ι E : Type*} [NormedAddCommGroup E] (y z : E) :
    consensusReplicate (ι := ι) (y - z) = consensusReplicate y - consensusReplicate z := by
  ext; simp

@[simp]
theorem consensusReplicate_neg {ι E : Type*} [NormedAddCommGroup E] (z : E) :
    consensusReplicate (ι := ι) (-z) = -consensusReplicate z := by
  ext; simp

@[simp]
theorem consensusReplicate_smul {ι E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (c : ℝ) (z : E) :
    consensusReplicate (ι := ι) (c • z) = c • consensusReplicate z := by
  ext; simp

theorem consensusReplicate_inj {ι E : Type*} [Nonempty ι] {y z : E} :
    consensusReplicate (ι := ι) y = consensusReplicate (ι := ι) z ↔ y = z := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨fun h ↦ by simpa using congrArg (fun f : PiLp 2 fun _ : ι ↦ E ↦ f i₀) h,
    fun h ↦ h ▸ rfl⟩

@[simp]
theorem agentAvg_zero {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E] :
    agentAvg (0 : PiLp 2 fun _ : ι ↦ E) = 0 := by
  simp [agentAvg_def]

theorem agentAvg_add {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (x y : PiLp 2 fun _ : ι ↦ E) :
    agentAvg (x + y) = agentAvg x + agentAvg y := by
  simp [agentAvg_def, Finset.sum_add_distrib, smul_add]

theorem agentAvg_sub {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (x y : PiLp 2 fun _ : ι ↦ E) :
    agentAvg (x - y) = agentAvg x - agentAvg y := by
  simp [agentAvg_def, Finset.sum_sub_distrib, smul_sub]

theorem agentAvg_neg {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (x : PiLp 2 fun _ : ι ↦ E) :
    agentAvg (-x) = -agentAvg x := by
  simp [agentAvg_def]

theorem agentAvg_smul {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (c : ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    agentAvg (c • x) = c • agentAvg x := by
  rw [agentAvg_def, agentAvg_def]
  simp only [PiLp.smul_apply]
  rw [← Finset.smul_sum, smul_comm]

/-- On a nonempty index set, the average of a replicated vector equals the vector itself. -/
@[simp]
theorem agentAvg_consensusReplicate {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [Module ℝ E] (z : E) :
    agentAvg (consensusReplicate (ι := ι) z) = z := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [agentAvg_def]
  simp only [consensusReplicate_apply, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hne, one_smul]

private lemma card_smul_agentAvg {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [Module ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    (Fintype.card ι : ℝ) • agentAvg x = ∑ i, x i := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [agentAvg_def, smul_smul, mul_one_div_cancel hne, one_smul]

private lemma sum_sub_agentAvg {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [Module ℝ E]
    (x : PiLp 2 fun _ : ι ↦ E) :
    ∑ i, (x i - agentAvg x) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ =>
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, card_smul_agentAvg, sub_self]

/-- Squared consensus dispersion `‖x - consensusReplicate (agentAvg x)‖ ^ 2`. -/
noncomputable def consensusDispersionSq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) : ℝ :=
  ‖x - consensusReplicate (agentAvg x)‖ ^ 2

/-- Definitional unfolding of `Optimization.consensusDispersionSq`. -/
theorem consensusDispersionSq_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersionSq x = ‖x - consensusReplicate (agentAvg x)‖ ^ 2 := rfl

/-- Coordinate sum representation `consensusDispersionSq x = ∑ i, ‖x i - agentAvg x‖ ^ 2`. -/
theorem consensusDispersionSq_eq_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersionSq x = ∑ i, ‖x i - agentAvg x‖ ^ 2 := by
  rw [consensusDispersionSq_def, PiLp.norm_sq_eq_of_L2]
  simp [PiLp.sub_apply, consensusReplicate_apply]

/-- Nonnegativity of `Optimization.consensusDispersionSq`. -/
theorem consensusDispersionSq_nonneg {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    0 ≤ consensusDispersionSq x := by
  rw [consensusDispersionSq_def]
  exact sq_nonneg _

/-- Pairwise identity `2 * card ι * consensusDispersionSq x = ∑ i, ∑ j, ‖x i - x j‖ ^ 2`. -/
theorem consensusDispersionSq_eq_sum_pair {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    2 * (Fintype.card ι : ℝ) * consensusDispersionSq x = ∑ i, ∑ j, ‖x i - x j‖ ^ 2 := by
  rw [consensusDispersionSq_eq_sum]
  set μ : E := agentAvg x
  have hsum0 : ∑ j, (x j - μ) = 0 := sum_sub_agentAvg x
  have hinner : ∀ i : ι, ∑ j : ι, ‖x i - x j‖ ^ 2 =
      (Fintype.card ι : ℝ) * ‖x i - μ‖ ^ 2 + ∑ j : ι, ‖x j - μ‖ ^ 2 := by
    intro i
    have hpair : ∀ j : ι,
        ‖x i - x j‖ ^ 2 = ‖x i - μ‖ ^ 2 - 2 * ⟪x i - μ, x j - μ⟫_ℝ + ‖x j - μ‖ ^ 2 := by
      intro j
      rw [show x i - x j = (x i - μ) - (x j - μ) by abel, norm_sub_sq_real]
    simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, hsum0, inner_zero_right,
      mul_zero, sub_zero]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

/-- Kronecker centering identity
`Matrix.kronIdMap (Matrix.consensusProjMatrix ι) x = x - consensusReplicate (agentAvg x)`. -/
theorem kronIdMap_consensusProjMatrix_eq_sub {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    Matrix.kronIdMap (Matrix.consensusProjMatrix ι) x = x - consensusReplicate (agentAvg x) := by
  ext i
  rw [Matrix.kronIdMap_apply, PiLp.sub_apply, consensusReplicate_apply, agentAvg_def]
  simp only [Matrix.consensusProjMatrix_apply, sub_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.smul_sum,
    one_div]

/-- Norm-squared representation of `consensusDispersionSq` via `Matrix.consensusProjMatrix`. -/
theorem consensusDispersionSq_eq_norm_kronIdMap {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersionSq x = ‖Matrix.kronIdMap (Matrix.consensusProjMatrix ι) x‖ ^ 2 := by
  rw [consensusDispersionSq_def, kronIdMap_consensusProjMatrix_eq_sub]

/-- Parallel-axis identity:
`∑ i, ‖x i - z‖ ^ 2 = consensusDispersionSq x + card ι * ‖agentAvg x - z‖ ^ 2`. -/
theorem sum_norm_sub_eq_consensusDispersionSq_add {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) (z : E) :
    ∑ i, ‖x i - z‖ ^ 2 =
      consensusDispersionSq x + (Fintype.card ι : ℝ) * ‖agentAvg x - z‖ ^ 2 := by
  rw [consensusDispersionSq_eq_sum]
  set μ : E := agentAvg x
  have hsum0 : ∑ i, (x i - μ) = 0 := sum_sub_agentAvg x
  have hexp : ∀ i : ι,
      ‖x i - z‖ ^ 2 = ‖x i - μ‖ ^ 2 + 2 * ⟪x i - μ, μ - z⟫_ℝ + ‖μ - z‖ ^ 2 := by
    intro i
    rw [show x i - z = (x i - μ) + (μ - z) by abel, norm_add_sq_real]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum0, inner_zero_left,
    mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Optimality of the network mean: `consensusDispersionSq x ≤ ∑ i, ‖x i - z‖ ^ 2` for any `z`. -/
theorem consensusDispersionSq_le_sum_norm_sq_sub {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) (z : E) :
    consensusDispersionSq x ≤ ∑ i, ‖x i - z‖ ^ 2 := by
  rw [sum_norm_sub_eq_consensusDispersionSq_add x z]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- Upper bound `consensusDispersionSq p ≤ ∑ i, ‖p i‖ ^ 2` by total squared norm. -/
theorem consensusDispersionSq_le_sum_norm_sq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersionSq p ≤ ∑ i, ‖p i‖ ^ 2 := by
  simpa using consensusDispersionSq_le_sum_norm_sq_sub p 0

/-- Pairwise squared distance bound: `‖x i - x j‖ ^ 2 ≤ 2 * consensusDispersionSq x`. -/
theorem norm_sub_sq_le_two_mul_consensusDispersionSq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) (i j : ι) :
    ‖x i - x j‖ ^ 2 ≤ 2 * consensusDispersionSq x := by
  classical
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (by norm_num) (consensusDispersionSq_nonneg x)
  · set μ : E := agentAvg x
    have h2 : ‖x i - x j‖ ^ 2 ≤ 2 * ‖x i - μ‖ ^ 2 + 2 * ‖x j - μ‖ ^ 2 := by
      have hadd : 0 ≤ ‖(x i - μ) + (x j - μ)‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real] at hadd
      rw [show x i - x j = (x i - μ) - (x j - μ) by abel, norm_sub_sq_real]
      linarith
    have hsum : ‖x i - μ‖ ^ 2 + ‖x j - μ‖ ^ 2 ≤ consensusDispersionSq x := by
      rw [consensusDispersionSq_eq_sum]
      have hi : ‖x i - μ‖ ^ 2 ≤ ∑ k ∈ Finset.univ.erase j, ‖x k - μ‖ ^ 2 :=
        Finset.single_le_sum (f := fun k ↦ ‖x k - μ‖ ^ 2) (fun k _ ↦ sq_nonneg _)
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      have hadd := Finset.add_sum_erase Finset.univ (fun k ↦ ‖x k - μ‖ ^ 2) (Finset.mem_univ j)
      linarith
    linarith

/-- Shift invariance of squared consensus dispersion under adding a consensus vector. -/
theorem consensusDispersionSq_add_consensusReplicate {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) (z : E) :
    consensusDispersionSq (x + consensusReplicate z) = consensusDispersionSq x := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [consensusDispersionSq_eq_sum]
  | inr _ =>
    rw [consensusDispersionSq_def, consensusDispersionSq_def, agentAvg_add,
      agentAvg_consensusReplicate, consensusReplicate_add]
    have hvec :
        x + consensusReplicate z - (consensusReplicate (agentAvg x) + consensusReplicate z) =
          x - consensusReplicate (agentAvg x) := by
      ext k
      simp only [PiLp.add_apply, PiLp.sub_apply, consensusReplicate_apply]
      abel
    rw [hvec]

/-- Euclidean consensus dispersion `Real.sqrt (consensusDispersionSq x)`. -/
noncomputable def consensusDispersion {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) : ℝ :=
  Real.sqrt (consensusDispersionSq x)

/-- Definitional unfolding of `Optimization.consensusDispersion`. -/
theorem consensusDispersion_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion x = Real.sqrt (consensusDispersionSq x) := rfl

/-- Nonnegativity of `Optimization.consensusDispersion`. -/
theorem consensusDispersion_nonneg {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    0 ≤ consensusDispersion x :=
  Real.sqrt_nonneg _

/-- Squaring `Optimization.consensusDispersion` recovers `Optimization.consensusDispersionSq`. -/
@[simp]
theorem consensusDispersion_sq {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion x ^ 2 = consensusDispersionSq x :=
  Real.sq_sqrt (consensusDispersionSq_nonneg x)

/-- Kronecker norm representation of `consensusDispersion`:
`consensusDispersion x = ‖Matrix.kronIdMap (Matrix.consensusProjMatrix ι) x‖`. -/
theorem consensusDispersion_eq_norm_kronIdMap {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion x = ‖Matrix.kronIdMap (Matrix.consensusProjMatrix ι) x‖ := by
  rw [consensusDispersion_def, consensusDispersionSq_eq_norm_kronIdMap,
    Real.sqrt_sq (norm_nonneg _)]

/-- Pairwise distance bound: `‖x i - x j‖ ≤ Real.sqrt 2 * consensusDispersion x`. -/
theorem norm_sub_le_sqrt_two_mul_consensusDispersion {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) (i j : ι) :
    ‖x i - x j‖ ≤ Real.sqrt 2 * consensusDispersion x := by
  rw [← Real.sqrt_sq (norm_nonneg (x i - x j)), consensusDispersion_def,
    ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (norm_sub_sq_le_two_mul_consensusDispersionSq x i j)

/-- Vanishing of `consensusDispersionSq` characterizes consensus vectors. -/
theorem consensusDispersionSq_eq_zero_iff {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersionSq x = 0 ↔ x = consensusReplicate (agentAvg x) := by
  rw [consensusDispersionSq_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Vanishing of `consensusDispersion` characterizes consensus vectors. -/
theorem consensusDispersion_eq_zero_iff {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion x = 0 ↔ x = consensusReplicate (agentAvg x) := by
  rw [consensusDispersion_def, Real.sqrt_eq_zero (consensusDispersionSq_nonneg x),
    consensusDispersionSq_eq_zero_iff]

/-- Pairwise equality characterization of zero consensus dispersion. -/
theorem consensusDispersion_eq_zero_iff_pairwise {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion x = 0 ↔ ∀ i j, x i = x j := by
  rw [consensusDispersion_eq_zero_iff]
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · have hi := congrArg (fun f : PiLp 2 fun _ : ι ↦ E ↦ f i) h
    have hj := congrArg (fun f : PiLp 2 fun _ : ι ↦ E ↦ f j) h
    simp only [consensusReplicate_apply] at hi hj
    exact hi.trans hj.symm
  · cases isEmpty_or_nonempty ι with
    | inl _ => ext i; exact isEmptyElim i
    | inr _ =>
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hx : x = consensusReplicate (x i₀) := by ext i; simp [h i i₀]
      rw [hx, agentAvg_consensusReplicate]

@[simp]
theorem consensusDispersionSq_zero {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    consensusDispersionSq (0 : PiLp 2 fun _ : ι ↦ E) = 0 := by
  simp [consensusDispersionSq_def]

@[simp]
theorem consensusDispersionSq_consensusReplicate {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : E) :
    consensusDispersionSq (consensusReplicate (ι := ι) z) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [consensusDispersionSq_eq_zero_iff]
    ext i; exact isEmptyElim i
  | inr _ =>
    rw [consensusDispersionSq_eq_zero_iff, agentAvg_consensusReplicate]

@[simp]
theorem consensusDispersion_zero {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    consensusDispersion (0 : PiLp 2 fun _ : ι ↦ E) = 0 := by
  simp [consensusDispersion_def]

@[simp]
theorem consensusDispersion_consensusReplicate {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : E) :
    consensusDispersion (consensusReplicate (ι := ι) z) = 0 := by
  simp [consensusDispersion_def]

theorem consensusDispersion_smul {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion (c • x) = |c| * consensusDispersion x := by
  classical
  rw [consensusDispersion_eq_norm_kronIdMap, consensusDispersion_eq_norm_kronIdMap,
    map_smul, norm_smul, Real.norm_eq_abs]

theorem consensusDispersionSq_smul {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersionSq (c • x) = c ^ 2 * consensusDispersionSq x := by
  rw [← consensusDispersion_sq, consensusDispersion_smul, mul_pow, sq_abs, consensusDispersion_sq]

theorem consensusDispersion_neg {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion (-x) = consensusDispersion x := by
  simpa using consensusDispersion_smul (-1 : ℝ) x

theorem consensusDispersion_add_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion (x + y) ≤ consensusDispersion x + consensusDispersion y := by
  classical
  rw [consensusDispersion_eq_norm_kronIdMap, consensusDispersion_eq_norm_kronIdMap,
    consensusDispersion_eq_norm_kronIdMap, map_add]
  exact norm_add_le _ _

theorem consensusDispersion_sub_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion (x - y) ≤ consensusDispersion x + consensusDispersion y := by
  classical
  rw [consensusDispersion_eq_norm_kronIdMap, consensusDispersion_eq_norm_kronIdMap,
    consensusDispersion_eq_norm_kronIdMap, map_sub]
  exact norm_sub_le _ _

end DispersionDefs

/-! ### 2. Projection Non-Expansiveness of Consensus Dispersion -/

section ProjectionNonExpansive

/-- Coordinatewise metric projection onto a nonempty closed convex set `X ⊆ E` does not increase
squared consensus dispersion. -/
theorem consensusDispersionSq_metricProj_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E}
    (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (u : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersionSq (WithLp.toLp 2 fun i ↦ metricProj X (u i)) ≤ consensusDispersionSq u := by
  let y : PiLp 2 fun _ : ι ↦ E := WithLp.toLp 2 fun i ↦ metricProj X (u i)
  let z : E := metricProj X (agentAvg u)
  have hlip : LipschitzWith 1 (GameTheory.hilbertProjection X hne hclosed.isComplete hconv) :=
    GameTheory.lipschitzWith_one_hilbertProjection X hne hclosed.isComplete hconv
  calc consensusDispersionSq y
      ≤ ∑ i, ‖y i - z‖ ^ 2 := consensusDispersionSq_le_sum_norm_sq_sub y z
    _ ≤ ∑ i, ‖u i - agentAvg u‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : ‖metricProj X (u i) - metricProj X (agentAvg u)‖ ≤ ‖u i - agentAvg u‖ := by
          rw [metricProj_eq_hilbertProjection hne hclosed hconv (u i),
            metricProj_eq_hilbertProjection hne hclosed hconv (agentAvg u)]
          simpa [dist_eq_norm] using hlip.dist_le_mul (u i) (agentAvg u)
        exact pow_le_pow_left₀ (norm_nonneg _) hi 2
    _ = consensusDispersionSq u := (consensusDispersionSq_eq_sum u).symm

/-- Coordinatewise metric projection onto a nonempty closed convex set `X ⊆ E` does not increase
consensus dispersion. -/
theorem consensusDispersion_metricProj_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E}
    (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (u : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion (WithLp.toLp 2 fun i ↦ metricProj X (u i)) ≤ consensusDispersion u :=
  Real.sqrt_le_sqrt (consensusDispersionSq_metricProj_le hne hclosed hconv u)

end ProjectionNonExpansive

/-! ### 3. Doubly Stochastic Mixing and Spectral Dispersion Contraction -/

section DoublyStochasticSpectral

/-- Applying `Matrix.kronIdMap W` for a doubly stochastic matrix `W` preserves the vector sum. -/
theorem sum_kronIdMap_of_mem_doublyStochastic {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) :
    ∑ i, Matrix.kronIdMap W x i = ∑ j, x j := by
  simp_rw [Matrix.kronIdMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hW j, one_smul]

/-- Doubly stochastic mixing preserves the network-wide arithmetic average `agentAvg`. -/
theorem agentAvg_kronIdMap {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) :
    agentAvg (Matrix.kronIdMap W x) = agentAvg x := by
  rw [agentAvg_def, agentAvg_def, sum_kronIdMap_of_mem_doublyStochastic hW x]

/-- Doubly stochastic mixing commutes with subtracting a consensus-replicated vector. -/
theorem kronIdMap_sub_consensusReplicate {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) (z : E) :
    Matrix.kronIdMap W x - consensusReplicate z =
      Matrix.kronIdMap W (x - consensusReplicate z) := by
  ext i
  rw [PiLp.sub_apply, consensusReplicate_apply, Matrix.kronIdMap_apply, Matrix.kronIdMap_apply]
  simp only [PiLp.sub_apply, consensusReplicate_apply, smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sum_row_of_mem_doublyStochastic hW i, one_smul]

/-- Doubly stochastic mixing does not increase total squared distance to any reference point `z`. -/
theorem sum_norm_kronIdMap_sub_sq_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) (z : E) :
    ∑ i, ‖Matrix.kronIdMap W x i - z‖ ^ 2 ≤ ∑ i, ‖x i - z‖ ^ 2 := by
  have hrow_le : ∀ i : ι, ‖Matrix.kronIdMap W x i - z‖ ^ 2 ≤ ∑ j, W i j * ‖x j - z‖ ^ 2 := by
    intro i
    have hdiff : Matrix.kronIdMap W x i - z = ∑ j, W i j • (x j - z) := by
      rw [Matrix.kronIdMap_apply]
      simp only [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sum_row_of_mem_doublyStochastic hW i, one_smul]
    have hnorm : ‖Matrix.kronIdMap W x i - z‖ ≤
        ∑ j, Real.sqrt (W i j) * (Real.sqrt (W i j) * ‖x j - z‖) := by
      rw [hdiff]
      refine (norm_sum_le Finset.univ fun j ↦ W i j • (x j - z)).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)
      have hnn := nonneg_of_mem_doublyStochastic hW (i := i) (j := j)
      rw [norm_smul, Real.norm_of_nonneg hnn, ← mul_assoc, Real.mul_self_sqrt hnn]
    have hcs : (∑ j, Real.sqrt (W i j) * (Real.sqrt (W i j) * ‖x j - z‖)) ^ 2 ≤
        (∑ j, Real.sqrt (W i j) ^ 2) * ∑ j, (Real.sqrt (W i j) * ‖x j - z‖) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hsum1 : ∑ j, Real.sqrt (W i j) ^ 2 = 1 := by
      have hsq : ∀ j, Real.sqrt (W i j) ^ 2 = W i j := fun j ↦
        Real.sq_sqrt (nonneg_of_mem_doublyStochastic hW)
      simp_rw [hsq]
      exact sum_row_of_mem_doublyStochastic hW i
    have hsum2 : ∑ j, (Real.sqrt (W i j) * ‖x j - z‖) ^ 2 = ∑ j, W i j * ‖x j - z‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (nonneg_of_mem_doublyStochastic hW)]
    calc ‖Matrix.kronIdMap W x i - z‖ ^ 2
        ≤ (∑ j, Real.sqrt (W i j) * (Real.sqrt (W i j) * ‖x j - z‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ (∑ j, Real.sqrt (W i j) ^ 2) * ∑ j, (Real.sqrt (W i j) * ‖x j - z‖) ^ 2 := hcs
      _ = ∑ j, W i j * ‖x j - z‖ ^ 2 := by rw [hsum1, one_mul, hsum2]
  calc ∑ i, ‖Matrix.kronIdMap W x i - z‖ ^ 2
      ≤ ∑ i, ∑ j, W i j * ‖x j - z‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow_le i
    _ = ∑ j, ∑ i, W i j * ‖x j - z‖ ^ 2 := Finset.sum_comm
    _ = ∑ j, (∑ i, W i j) * ‖x j - z‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j, ‖x j - z‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_col_of_mem_doublyStochastic hW j, one_mul]

/-- Adjointness of `Matrix.kronIdMap` under the `PiLp 2` inner product. -/
theorem inner_kronIdMap_left {ι ι' E : Type*} [Fintype ι] [Fintype ι']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Matrix ι' ι ℝ)
    (x : PiLp 2 fun _ : ι ↦ E) (y : PiLp 2 fun _ : ι' ↦ E) :
    ⟪Matrix.kronIdMap M x, y⟫_ℝ = ⟪x, Matrix.kronIdMap Mᵀ y⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.kronIdMap_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Doubly stochastic mixing fixes every consensus-replicated vector. -/
theorem kronIdMap_consensusReplicate_of_mem_doublyStochastic {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (z : E) :
    Matrix.kronIdMap W (consensusReplicate z) = consensusReplicate z := by
  ext i
  rw [Matrix.kronIdMap_apply, consensusReplicate_apply]
  simp only [consensusReplicate_apply]
  rw [← Finset.sum_smul, sum_row_of_mem_doublyStochastic hW i, one_smul]

/-- Jensen non-expansiveness of squared consensus dispersion for any doubly stochastic `W`. -/
theorem consensusDispersionSq_kronIdMap_le_of_doublyStochastic {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersionSq (Matrix.kronIdMap W x) ≤ consensusDispersionSq x := by
  rw [consensusDispersionSq_eq_sum, consensusDispersionSq_eq_sum, agentAvg_kronIdMap hW]
  exact sum_norm_kronIdMap_sub_sq_le hW x (agentAvg x)

/-- Jensen non-expansiveness of consensus dispersion for any doubly stochastic `W`. -/
theorem consensusDispersion_kronIdMap_le_of_doublyStochastic {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion (Matrix.kronIdMap W x) ≤ consensusDispersion x :=
  Real.sqrt_le_sqrt (consensusDispersionSq_kronIdMap_le_of_doublyStochastic hW x)

/-- Second-largest eigenvalue `λ₂(W) = eigenvalues₀ 1` of a Hermitian real matrix `W` when
`2 ≤ card ι`, and `0` otherwise. -/
noncomputable def secondLargestEigenvalueMax {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (hW : W.IsHermitian) : ℝ :=
  if h : 2 ≤ Fintype.card ι then hW.eigenvalues₀ ⟨1, by omega⟩ else 0

/-- Definitional unfolding of `Optimization.secondLargestEigenvalueMax`. -/
theorem secondLargestEigenvalueMax_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (hW : W.IsHermitian) :
    secondLargestEigenvalueMax W hW =
      if h : 2 ≤ Fintype.card ι then hW.eigenvalues₀ ⟨1, by omega⟩ else 0 := rfl

private lemma eigenvalues_eq_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : ι) :
    hM.eigenvalues i =
      hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm i) :=
  rfl

private lemma eigenvalues₀_eq_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (k : Fin (Fintype.card ι)) :
    hM.eigenvalues₀ k =
      hM.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k) := by
  rw [eigenvalues_eq_eigenvalues₀, Equiv.symm_apply_apply]

/-- For a positive semidefinite matrix `W`, `0 ≤ secondLargestEigenvalueMax W`. -/
theorem secondLargestEigenvalueMax_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hPSD : W.PosSemidef) :
    0 ≤ secondLargestEigenvalueMax W hPSD.isHermitian := by
  rw [secondLargestEigenvalueMax_def]
  split_ifs with hcard
  · rw [eigenvalues₀_eq_eigenvalues]
    exact hPSD.eigenvalues_nonneg _
  · exact le_rfl

private lemma consensusProjMatrix_mul_of_mem_doublyStochastic {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) :
    Matrix.consensusProjMatrix ι * W = W * Matrix.consensusProjMatrix ι := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.consensusProjMatrix_apply, sub_mul, mul_sub, ite_mul,
    mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_col_of_mem_doublyStochastic hW k, sum_row_of_mem_doublyStochastic hW i, mul_one, one_mul]

private lemma eigenvalue_le_one_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {v : ι → ℝ} {t : ℝ} (hv : v ≠ 0) (heig : W *ᵥ v = t • v) :
    t ≤ 1 := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ |v i|) Finset.univ_nonempty
  have hv0 : 0 < |v i₀| := by
    by_contra hle; push Not at hle
    apply hv; ext i
    exact abs_nonpos_iff.mp ((hi₀ i (Finset.mem_univ i)).trans hle)
  have hmul : |t| * |v i₀| ≤ 1 * |v i₀| := by
    calc |t| * |v i₀|
        = |(t • v) i₀| := by rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      _ = |(W *ᵥ v) i₀| := by rw [heig]
      _ = |∑ j, W i₀ j * v j| := rfl
      _ ≤ ∑ j, |W i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, W i₀ j * |v j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hW)]
      _ ≤ ∑ j, W i₀ j * |v i₀| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j))
            (nonneg_of_mem_doublyStochastic hW)
      _ = (∑ j, W i₀ j) * |v i₀| := (Finset.sum_mul _ _ _).symm
      _ = 1 * |v i₀| := by rw [sum_row_of_mem_doublyStochastic hW i₀]
  exact (le_abs_self t).trans ((mul_le_mul_iff_left₀ hv0).mp hmul)

/-- For a positive semidefinite doubly stochastic matrix `W`,
`secondLargestEigenvalueMax W ≤ 1`. -/
theorem secondLargestEigenvalueMax_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hPSD : W.PosSemidef) (hW : W ∈ doublyStochastic ℝ ι) :
    secondLargestEigenvalueMax W hPSD.isHermitian ≤ 1 := by
  rw [secondLargestEigenvalueMax_def]
  split_ifs with hcard
  · have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let i₁ : ι := e ⟨1, by omega⟩
    have hne_v : (⇑(hPSD.isHermitian.eigenvectorBasis i₁) : ι → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hPSD.isHermitian.eigenvectorBasis.orthonormal.ne_zero i₁)
    have heig : W *ᵥ (⇑(hPSD.isHermitian.eigenvectorBasis i₁) : ι → ℝ) =
        hPSD.isHermitian.eigenvalues i₁ •
          (⇑(hPSD.isHermitian.eigenvectorBasis i₁) : ι → ℝ) :=
      hPSD.isHermitian.mulVec_eigenvectorBasis i₁
    have hle := eigenvalue_le_one_of_mem_doublyStochastic hW hne_v heig
    rwa [eigenvalues_eq_eigenvalues₀, Equiv.symm_apply_apply] at hle
  · exact zero_le_one

private lemma mulVec_consensusUnitVec_of_mem_doublyStochastic {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) :
    W *ᵥ Matrix.consensusUnitVec ι = Matrix.consensusUnitVec ι := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.consensusUnitVec_apply]
  rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hW i, one_mul]

private lemma dotProduct_mulVec_unitary_diag_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) (d y : ι → ℝ) :
    y ⬝ᵥ (((U : Matrix ι ι ℝ) * Matrix.diagonal d * star (U : Matrix ι ι ℝ)) *ᵥ y) =
      ∑ k, d k * ((star (U : Matrix ι ι ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (U : Matrix ι ι ℝ)ᵀ = star (U : Matrix ι ι ℝ) := by
    simp [Matrix.star_eq_conjTranspose]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hUs]
  simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]

private lemma dotProduct_self_eq_sum_star_eigenvectorUnitary_local {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (y : ι → ℝ) :
    y ⬝ᵥ y = ∑ k, ((star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (star (hM.eigenvectorUnitary : Matrix ι ι ℝ))ᵀ = hM.eigenvectorUnitary := by
    simp [Matrix.star_eq_conjTranspose]
  have h1 : (star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
      (star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) = y ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUs, Matrix.mulVec_mulVec,
      ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mulVec]
  simpa [dotProduct, sq] using h1.symm

private lemma dotProduct_mulVec_spectral_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (y : ι → ℝ) :
    y ⬝ᵥ (M *ᵥ y) =
      ∑ k, hM.eigenvalues k * ((star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) k) ^ 2 := by
  have hspec : M = (hM.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hM.eigenvalues *
      star (hM.eigenvectorUnitary : Matrix ι ι ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hM.spectral_theorem
  conv_lhs => rw [hspec]
  exact dotProduct_mulVec_unitary_diag_local hM.eigenvectorUnitary hM.eigenvalues y

private lemma dotProduct_mulVec_sq_spectral_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (y : ι → ℝ) :
    (M *ᵥ y) ⬝ᵥ (M *ᵥ y) =
      ∑ k, hM.eigenvalues k ^ 2 * ((star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) k) ^ 2 := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hM.spectral_theorem
  have hMM : Mᵀ * M = U * Matrix.diagonal (fun i ↦ hM.eigenvalues i ^ 2) * star U := by
    rw [hM.isSymm]; conv_lhs => rw [hspec]
    calc (U * Matrix.diagonal hM.eigenvalues * star U) *
          (U * Matrix.diagonal hM.eigenvalues * star U)
        = U * Matrix.diagonal hM.eigenvalues * (star U * U) *
            Matrix.diagonal hM.eigenvalues * star U := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hM.eigenvalues * Matrix.diagonal hM.eigenvalues) * star U := by
          simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ hM.eigenvalues i ^ 2) * star U := by
          rw [Matrix.diagonal_mul_diagonal]; simp [sq]
  have hdot : (M *ᵥ y) ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ ((Mᵀ * M) *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  rw [hdot, hMM]
  exact dotProduct_mulVec_unitary_diag_local hM.eigenvectorUnitary (fun i ↦ hM.eigenvalues i ^ 2) y

private lemma dotProduct_mulVec_self_le_of_dotProduct_consensusUnitVec_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    (hPSD : W.PosSemidef) (hcard : 2 ≤ Fintype.card ι) {u : ι → ℝ}
    (hu : Matrix.consensusUnitVec ι ⬝ᵥ u = 0) :
    (W *ᵥ u) ⬝ᵥ (W *ᵥ u) ≤ (secondLargestEigenvalueMax W hPSD.isHermitian) ^ 2 * (u ⬝ᵥ u) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let hSh := hPSD.isHermitian
  let σ : ℝ := secondLargestEigenvalueMax W hSh
  have hσ_eq : σ = hSh.eigenvalues₀ ⟨1, by omega⟩ := by
    dsimp [σ]
    rw [secondLargestEigenvalueMax_def, dite_eq_left hcard]
  have hσ_nonneg : 0 ≤ σ := secondLargestEigenvalueMax_nonneg hPSD
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let k₀ : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let i₀ : ι := e k₀
  let U : Matrix ι ι ℝ := hSh.eigenvectorUnitary
  change (W *ᵥ u) ⬝ᵥ (W *ᵥ u) ≤ σ ^ 2 * (u ⬝ᵥ u)
  rw [dotProduct_mulVec_sq_spectral_local hSh u,
    dotProduct_self_eq_sum_star_eigenvectorUnitary_local hSh u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    have hlam0_le_one : hSh.eigenvalues i₀ ≤ 1 := by
      have hne_v : (⇑(hSh.eigenvectorBasis i₀) : ι → ℝ) ≠ 0 :=
        (WithLp.ofLp_eq_zero 2).ne.2 (hSh.eigenvectorBasis.orthonormal.ne_zero i₀)
      exact eigenvalue_le_one_of_mem_doublyStochastic hW hne_v (hSh.mulVec_eigenvectorBasis i₀)
    have hσ_le_lam0 : σ ≤ hSh.eigenvalues i₀ := by
      rw [hσ_eq, eigenvalues_eq_eigenvalues₀, Equiv.symm_apply_apply]
      exact hSh.eigenvalues₀_antitone (Fin.zero_le _)
    rcases eq_or_lt_of_le hσ_le_lam0 with hEq | hLt
    · rw [← hEq]
    · set r : ι → ℝ := Matrix.consensusUnitVec ι
      obtain ⟨c₀, hc₀_def⟩ : ∃ c₀ : ℝ, c₀ = (star U *ᵥ r) i₀ := ⟨_, rfl⟩
      have hW_r : r ⬝ᵥ (W *ᵥ r) = 1 := by
        rw [mulVec_consensusUnitVec_of_mem_doublyStochastic hW,
          Matrix.consensusUnitVec_dotProduct_self]
      have hsum_r : ∑ j, ((star U *ᵥ r) j) ^ 2 = 1 := by
        rw [← dotProduct_self_eq_sum_star_eigenvectorUnitary_local hSh r,
          Matrix.consensusUnitVec_dotProduct_self]
      have hbound_other : ∀ j, j ≠ i₀ → hSh.eigenvalues j ≤ σ := fun j hj ↦ by
        rw [hσ_eq, eigenvalues_eq_eigenvalues₀]
        have hne_k : e.symm j ≠ k₀ := fun h ↦ hj (e.symm.injective (by simpa [i₀] using h))
        have hk_ge : (1 : ℕ) ≤ (e.symm j).val := by
          have hpos : (e.symm j).val ≠ 0 := fun h ↦ hne_k (Fin.ext h)
          omega
        exact hSh.eigenvalues₀_antitone (Fin.le_def.mpr hk_ge)
      have hquad_le : 1 ≤ c₀ ^ 2 + σ * (1 - c₀ ^ 2) := by
        have hspec_r : r ⬝ᵥ (W *ᵥ r) = hSh.eigenvalues i₀ * c₀ ^ 2 +
            ∑ j ∈ Finset.univ.erase i₀, hSh.eigenvalues j * ((star U *ᵥ r) j) ^ 2 := by
          rw [dotProduct_mulVec_spectral_local hSh r,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), ← hc₀_def]
        have hterm1 : hSh.eigenvalues i₀ * c₀ ^ 2 ≤ 1 * c₀ ^ 2 :=
          mul_le_mul_of_nonneg_right hlam0_le_one (sq_nonneg _)
        have hterm2 : ∑ j ∈ Finset.univ.erase i₀, hSh.eigenvalues j * ((star U *ᵥ r) j) ^ 2 ≤
            σ * ∑ j ∈ Finset.univ.erase i₀, ((star U *ᵥ r) j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
            (hbound_other j (Finset.ne_of_mem_erase hj)) (sq_nonneg _)
        have herase : ∑ j ∈ Finset.univ.erase i₀, ((star U *ᵥ r) j) ^ 2 = 1 - c₀ ^ 2 := by
          have hadd := Finset.add_sum_erase Finset.univ
            (fun j ↦ ((star U *ᵥ r) j) ^ 2) (Finset.mem_univ i₀)
          rw [← hc₀_def] at hadd
          linarith [hsum_r]
        calc (1 : ℝ) = r ⬝ᵥ (W *ᵥ r) := hW_r.symm
          _ = hSh.eigenvalues i₀ * c₀ ^ 2 +
                ∑ j ∈ Finset.univ.erase i₀, hSh.eigenvalues j * ((star U *ᵥ r) j) ^ 2 := hspec_r
          _ ≤ 1 * c₀ ^ 2 + σ * ∑ j ∈ Finset.univ.erase i₀, ((star U *ᵥ r) j) ^ 2 :=
              add_le_add hterm1 hterm2
          _ = c₀ ^ 2 + σ * (1 - c₀ ^ 2) := by rw [one_mul, herase]
      have hc₀_ge : 1 ≤ c₀ ^ 2 := by
        by_contra hlt; push Not at hlt
        have hpos : 0 < (1 - σ) * (1 - c₀ ^ 2) := mul_pos (by linarith) (by linarith)
        linarith
      have hc₀_le : c₀ ^ 2 ≤ 1 := by
        rw [hc₀_def]
        exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i₀)).trans_eq hsum_r
      have hc₀_sq : c₀ ^ 2 = 1 := le_antisymm hc₀_le hc₀_ge
      obtain ⟨w, hw_def⟩ : ∃ w : ι → ℝ, w = ⇑(hSh.eigenvectorBasis i₀) := ⟨_, rfl⟩
      have hw0_dot : w ⬝ᵥ w = 1 := by
        have h : ‖hSh.eigenvectorBasis i₀‖ ^ 2 = 1 := by
          rw [hSh.eigenvectorBasis.orthonormal.1 i₀, one_pow]
        rw [PiLp.norm_sq_eq_of_L2] at h
        rw [hw_def]
        simpa [dotProduct, sq] using h
      have hc₀_dot : w ⬝ᵥ r = c₀ := by
        rw [hc₀_def]
        dsimp [U]
        simp only [Matrix.mulVec, dotProduct, Matrix.star_apply,
          Matrix.IsHermitian.eigenvectorUnitary_apply, star_trivial, mul_comm]
        rw [hw_def]
        simp only [mul_comm]
      have hsum_diff : ∑ j : ι, (w j - c₀ * r j) ^ 2 = 0 := by
        calc ∑ j : ι, (w j - c₀ * r j) ^ 2
            = ∑ j : ι, (w j * w j - 2 * c₀ * (w j * r j) + c₀ ^ 2 * (r j * r j)) :=
                Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ j : ι, w j * w j) - 2 * c₀ * (∑ j : ι, w j * r j) +
                c₀ ^ 2 * (∑ j : ι, r j * r j) := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = 1 - 2 * c₀ * c₀ + c₀ ^ 2 * 1 := by
                rw [show (∑ j : ι, w j * w j) = 1 from hw0_dot,
                  show (∑ j : ι, w j * r j) = c₀ from hc₀_dot,
                  show (∑ j : ι, r j * r j) = 1 from Matrix.consensusUnitVec_dotProduct_self]
          _ = 0 := by nlinarith [hc₀_sq]
      have hw0_eq : ∀ j : ι, w j = c₀ * r j := fun j ↦ by
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (w k - c₀ * r k)).mp
          hsum_diff j (Finset.mem_univ j)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj0)
      have hu_coord : (star (hSh.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ u) i₀ = 0 := by
        have hdot : (star U *ᵥ u) i₀ = w ⬝ᵥ u := by
          dsimp [U]
          simp only [Matrix.mulVec, dotProduct, Matrix.star_apply,
            Matrix.IsHermitian.eigenvectorUnitary_apply, star_trivial]
          rw [hw_def]
        change (star U *ᵥ u) i₀ = 0
        rw [hdot]
        calc w ⬝ᵥ u = ∑ j, w j * u j := rfl
          _ = ∑ j, (c₀ * r j) * u j := Finset.sum_congr rfl fun j _ ↦ by rw [hw0_eq j]
          _ = c₀ * (r ⬝ᵥ u) := by simp [dotProduct, Finset.mul_sum, mul_assoc]
          _ = 0 := by rw [hu, mul_zero]
      simp [hu_coord]
  · have hlam_nonneg : 0 ≤ hSh.eigenvalues i := hPSD.eigenvalues_nonneg i
    have hlam_le : hSh.eigenvalues i ≤ σ := by
      rw [hσ_eq, eigenvalues_eq_eigenvalues₀]
      have hne_k : e.symm i ≠ k₀ := fun h ↦ hi (e.symm.injective (by simpa [i₀] using h))
      have hk_ge : (1 : ℕ) ≤ (e.symm i).val := by
        have hpos : (e.symm i).val ≠ 0 := fun h ↦ hne_k (Fin.ext h)
        omega
      exact hSh.eigenvalues₀_antitone (Fin.le_def.mpr hk_ge)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam_nonneg hlam_le 2) (sq_nonneg _)

private lemma posSemidef_secondLargestEigenvalueMax_sq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (hPSD : W.PosSemidef)
    (hcard : 2 ≤ Fintype.card ι) :
    ((secondLargestEigenvalueMax W hPSD.isHermitian) ^ 2 • (1 : Matrix ι ι ℝ) -
      (Matrix.consensusProjMatrix ι * W)ᵀ * (Matrix.consensusProjMatrix ι * W)).PosSemidef := by
  let P : Matrix ι ι ℝ := Matrix.consensusProjMatrix ι
  let A : Matrix ι ι ℝ := P * W
  let σ : ℝ := secondLargestEigenvalueMax W hPSD.isHermitian
  have hHerm : (σ ^ 2 • (1 : Matrix ι ι ℝ) - Aᵀ * A).IsHermitian :=
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (σ ^ 2))).sub
      (Matrix.isHermitian_conjTranspose_mul_self A)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  have hAv : A *ᵥ v = W *ᵥ (P *ᵥ v) := by
    rw [show A = W * P from consensusProjMatrix_mul_of_mem_doublyStochastic hW,
      Matrix.mulVec_mulVec]
  have hdot_Av : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = (W *ᵥ (P *ᵥ v)) ⬝ᵥ (W *ᵥ (P *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, hAv]
  have horth : Matrix.consensusUnitVec ι ⬝ᵥ (P *ᵥ v) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_consensusProjMatrix,
      Matrix.consensusProjMatrix_mulVec_consensusUnitVec, zero_dotProduct]
  have hPv_le : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ v := by
    have h1 : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_consensusProjMatrix,
        Matrix.mulVec_mulVec, Matrix.consensusProjMatrix_mul_self, dotProduct_comm]
    rw [h1, Matrix.dotProduct_consensusProjMatrix_mulVec_eq_sub]
    linarith [sq_nonneg (Matrix.consensusUnitVec ι ⬝ᵥ v)]
  calc v ⬝ᵥ ((Aᵀ * A) *ᵥ v)
      = (W *ᵥ (P *ᵥ v)) ⬝ᵥ (W *ᵥ (P *ᵥ v)) := hdot_Av
    _ ≤ σ ^ 2 * ((P *ᵥ v) ⬝ᵥ (P *ᵥ v)) :=
        dotProduct_mulVec_self_le_of_dotProduct_consensusUnitVec_zero hW hPSD hcard horth
    _ ≤ σ ^ 2 * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_left hPv_le (sq_nonneg σ)

/-- Spectral contraction of Euclidean consensus dispersion under symmetric positive semidefinite
doubly stochastic mixing. -/
theorem consensusDispersion_kronIdMap_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (hPSD : W.PosSemidef)
    (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion (Matrix.kronIdMap W x) ≤
      secondLargestEigenvalueMax W hPSD.isHermitian * consensusDispersion x := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · rw [consensusDispersion_eq_norm_kronIdMap, consensusDispersion_eq_norm_kronIdMap]
    have hmul_eq : Matrix.consensusProjMatrix ι * W =
        (Matrix.consensusProjMatrix ι * W) * Matrix.consensusProjMatrix ι := by
      rw [consensusProjMatrix_mul_of_mem_doublyStochastic hW, Matrix.mul_assoc,
        Matrix.consensusProjMatrix_mul_self]
    have hkron : Matrix.kronIdMap (Matrix.consensusProjMatrix ι) (Matrix.kronIdMap W x) =
        Matrix.kronIdMap (Matrix.consensusProjMatrix ι * W)
          (Matrix.kronIdMap (Matrix.consensusProjMatrix ι) x) := by
      calc Matrix.kronIdMap (Matrix.consensusProjMatrix ι) (Matrix.kronIdMap W x)
          = Matrix.kronIdMap (Matrix.consensusProjMatrix ι * W) x := by
            rw [← LinearMap.comp_apply, ← Matrix.kronIdMap_mul]
        _ = Matrix.kronIdMap
              ((Matrix.consensusProjMatrix ι * W) * Matrix.consensusProjMatrix ι) x := by
            rw [← hmul_eq]
        _ = Matrix.kronIdMap (Matrix.consensusProjMatrix ι * W)
              (Matrix.kronIdMap (Matrix.consensusProjMatrix ι) x) := by
            rw [Matrix.kronIdMap_mul, LinearMap.comp_apply]
    rw [hkron]
    exact Matrix.norm_kronIdMap_le_of_mul_transpose (secondLargestEigenvalueMax_nonneg hPSD)
      (posSemidef_secondLargestEigenvalueMax_sq_sub hW hPSD hcard)
      (Matrix.kronIdMap (Matrix.consensusProjMatrix ι) x)
  · have hle1 : Fintype.card ι ≤ 1 := by omega
    have h0 : consensusDispersion (Matrix.kronIdMap W x) = 0 := by
      rw [consensusDispersion_eq_zero_iff_pairwise]
      intro i j
      cases isEmpty_or_nonempty ι with
      | inl _ => exact isEmptyElim i
      | inr _ =>
        have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hle1
        rw [Subsingleton.elim i j]
    rw [h0]
    exact mul_nonneg (secondLargestEigenvalueMax_nonneg hPSD) (consensusDispersion_nonneg x)

/-- Spectral contraction of squared consensus dispersion under symmetric positive semidefinite
doubly stochastic mixing. -/
theorem consensusDispersionSq_kronIdMap_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (hPSD : W.PosSemidef)
    (x : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersionSq (Matrix.kronIdMap W x) ≤
      (secondLargestEigenvalueMax W hPSD.isHermitian) ^ 2 * consensusDispersionSq x := by
  rw [← consensusDispersion_sq, ← consensusDispersion_sq, ← mul_pow]
  exact pow_le_pow_left₀ (consensusDispersion_nonneg _)
    (consensusDispersion_kronIdMap_le hW hPSD x) 2

/-- Multi-step spectral contraction of Euclidean consensus dispersion under `W ^ m`. -/
theorem consensusDispersion_kronIdMap_pow_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (hPSD : W.PosSemidef)
    (x : PiLp 2 fun _ : ι ↦ E) (m : ℕ) :
    consensusDispersion (Matrix.kronIdMap (W ^ m) x) ≤
      (secondLargestEigenvalueMax W hPSD.isHermitian) ^ m * consensusDispersion x := by
  induction m with
  | zero => simp [pow_zero]
  | succ m ih =>
    rw [pow_succ', Matrix.kronIdMap_mul, LinearMap.comp_apply]
    calc consensusDispersion (Matrix.kronIdMap W (Matrix.kronIdMap (W ^ m) x))
        ≤ secondLargestEigenvalueMax W hPSD.isHermitian *
            consensusDispersion (Matrix.kronIdMap (W ^ m) x) :=
            consensusDispersion_kronIdMap_le hW hPSD _
      _ ≤ secondLargestEigenvalueMax W hPSD.isHermitian *
            ((secondLargestEigenvalueMax W hPSD.isHermitian) ^ m * consensusDispersion x) :=
            mul_le_mul_of_nonneg_left ih (secondLargestEigenvalueMax_nonneg hPSD)
      _ = (secondLargestEigenvalueMax W hPSD.isHermitian) ^ (m + 1) * consensusDispersion x := by
            rw [pow_succ', mul_assoc]

/-- Multi-step spectral contraction of squared consensus dispersion under `W ^ m`. -/
theorem consensusDispersionSq_kronIdMap_pow_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (hPSD : W.PosSemidef)
    (x : PiLp 2 fun _ : ι ↦ E) (m : ℕ) :
    consensusDispersionSq (Matrix.kronIdMap (W ^ m) x) ≤
      (secondLargestEigenvalueMax W hPSD.isHermitian) ^ (2 * m) * consensusDispersionSq x := by
  rw [← consensusDispersion_sq, ← consensusDispersion_sq, mul_comm 2 m, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (consensusDispersion_nonneg _)
    (consensusDispersion_kronIdMap_pow_le hW hPSD x m) 2

end DoublyStochasticSpectral

/-! ### 4. Perturbed Projected Consensus Recursions and Contraction Sums -/

section PerturbedConsensus

/-- Triangle-inequality consensus dispersion recursion under doubly stochastic mixing,
perturbation `-α • p`, and coordinatewise metric projection onto `X`. -/
theorem consensusDispersion_proj_kronIdMap_sub_le {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (hPSD : W.PosSemidef)
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (α : ℝ) (x p : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersion
        (WithLp.toLp 2 fun i ↦ metricProj X (Matrix.kronIdMap W x i - α • p i)) ≤
      secondLargestEigenvalueMax W hPSD.isHermitian * consensusDispersion x +
        |α| * consensusDispersion p := by
  let u : PiLp 2 fun _ : ι ↦ E := Matrix.kronIdMap W x - α • p
  have hu_eq : (WithLp.toLp 2 fun i ↦ metricProj X (Matrix.kronIdMap W x i - α • p i)) =
      WithLp.toLp 2 fun i ↦ metricProj X (u i) := rfl
  rw [hu_eq]
  calc consensusDispersion (WithLp.toLp 2 fun i ↦ metricProj X (u i))
      ≤ consensusDispersion u := consensusDispersion_metricProj_le hne hclosed hconv u
    _ ≤ consensusDispersion (Matrix.kronIdMap W x) + consensusDispersion (α • p) :=
        consensusDispersion_sub_le _ _
    _ = consensusDispersion (Matrix.kronIdMap W x) + |α| * consensusDispersion p := by
        rw [consensusDispersion_smul]
    _ ≤ secondLargestEigenvalueMax W hPSD.isHermitian * consensusDispersion x +
          |α| * consensusDispersion p := by
        linarith [consensusDispersion_kronIdMap_le hW hPSD x]

private lemma add_sq_le_one_add_mul_sq {a b β : ℝ} (hβ : 0 < β) :
    (a + b) ^ 2 ≤ (1 + β) * a ^ 2 + (1 + 1 / β) * b ^ 2 := by
  have hdiff : (1 + β) * a ^ 2 + (1 + 1 / β) * b ^ 2 - (a + b) ^ 2 = (β * a - b) ^ 2 / β := by
    field_simp [hβ.ne']
    ring
  have hnn : 0 ≤ (β * a - b) ^ 2 / β := by positivity
  linarith

/-- Young-type squared consensus dispersion recursion under doubly stochastic mixing,
perturbation `-α • p`, and coordinatewise metric projection onto `X`. -/
theorem consensusDispersionSq_proj_kronIdMap_sub_le {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (hPSD : W.PosSemidef)
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {β : ℝ} (hβ : 0 < β) (α : ℝ) (x p : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersionSq
        (WithLp.toLp 2 fun i ↦ metricProj X (Matrix.kronIdMap W x i - α • p i)) ≤
      (1 + β) * (secondLargestEigenvalueMax W hPSD.isHermitian) ^ 2 * consensusDispersionSq x +
        (1 + 1 / β) * α ^ 2 * consensusDispersionSq p := by
  let y : PiLp 2 fun _ : ι ↦ E :=
    WithLp.toLp 2 fun i ↦ metricProj X (Matrix.kronIdMap W x i - α • p i)
  let σ : ℝ := secondLargestEigenvalueMax W hPSD.isHermitian
  have hy_le : consensusDispersion y ≤ σ * consensusDispersion x + |α| * consensusDispersion p :=
    consensusDispersion_proj_kronIdMap_sub_le hW hPSD hne hclosed hconv α x p
  calc consensusDispersionSq y
      = consensusDispersion y ^ 2 := (consensusDispersion_sq y).symm
    _ ≤ (σ * consensusDispersion x + |α| * consensusDispersion p) ^ 2 :=
        pow_le_pow_left₀ (consensusDispersion_nonneg y) hy_le 2
    _ ≤ (1 + β) * (σ * consensusDispersion x) ^ 2 +
          (1 + 1 / β) * (|α| * consensusDispersion p) ^ 2 :=
        add_sq_le_one_add_mul_sq hβ
    _ = (1 + β) * σ ^ 2 * consensusDispersionSq x +
          (1 + 1 / β) * α ^ 2 * consensusDispersionSq p := by
        rw [mul_pow, mul_pow, consensusDispersion_sq, consensusDispersion_sq, sq_abs]
        ring

/-- Canonical contracting squared consensus dispersion recursion with contraction rate `σ < 1`
and perturbation denominator `1 - σ`. -/
theorem consensusDispersionSq_proj_kronIdMap_sub_le_one_sub {ι E : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι) (hPSD : W.PosSemidef)
    (hσ_lt : secondLargestEigenvalueMax W hPSD.isHermitian < 1)
    {X : Set E} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (α : ℝ) (x p : PiLp 2 fun _ : ι ↦ E) :
    consensusDispersionSq
        (WithLp.toLp 2 fun i ↦ metricProj X (Matrix.kronIdMap W x i - α • p i)) ≤
      secondLargestEigenvalueMax W hPSD.isHermitian * consensusDispersionSq x +
        (1 / (1 - secondLargestEigenvalueMax W hPSD.isHermitian)) * α ^ 2 *
          consensusDispersionSq p := by
  let y : PiLp 2 fun _ : ι ↦ E :=
    WithLp.toLp 2 fun i ↦ metricProj X (Matrix.kronIdMap W x i - α • p i)
  let σ : ℝ := secondLargestEigenvalueMax W hPSD.isHermitian
  have hσ_nonneg : 0 ≤ σ := secondLargestEigenvalueMax_nonneg hPSD
  rcases eq_or_lt_of_le hσ_nonneg with hσ0 | hσ_pos
  · have hy_le : consensusDispersion y ≤ |α| * consensusDispersion p := by
      have h := consensusDispersion_proj_kronIdMap_sub_le hW hPSD hne hclosed hconv α x p
      change consensusDispersion y ≤ σ * consensusDispersion x + |α| * consensusDispersion p at h
      rw [← hσ0, zero_mul, zero_add] at h
      exact h
    calc consensusDispersionSq y
        = consensusDispersion y ^ 2 := (consensusDispersion_sq y).symm
      _ ≤ (|α| * consensusDispersion p) ^ 2 :=
          pow_le_pow_left₀ (consensusDispersion_nonneg y) hy_le 2
      _ = σ * consensusDispersionSq x + (1 / (1 - σ)) * α ^ 2 * consensusDispersionSq p := by
          rw [← hσ0, mul_pow, sq_abs, consensusDispersion_sq]
          ring
  · have hβ : 0 < (1 - σ) / σ := div_pos (sub_pos.mpr hσ_lt) hσ_pos
    have h1mσ : 1 - σ ≠ 0 := (sub_pos.mpr hσ_lt).ne'
    have hmain := consensusDispersionSq_proj_kronIdMap_sub_le hW hPSD hne hclosed hconv hβ α x p
    change consensusDispersionSq y ≤
      (1 + (1 - σ) / σ) * σ ^ 2 * consensusDispersionSq x +
        (1 + 1 / ((1 - σ) / σ)) * α ^ 2 * consensusDispersionSq p at hmain
    have hc1 : (1 + (1 - σ) / σ) * σ ^ 2 = σ := by
      field_simp [hσ_pos.ne']
      ring
    have hc2 : 1 + 1 / ((1 - σ) / σ) = 1 / (1 - σ) := by
      field_simp [hσ_pos.ne', h1mσ]
      ring
    rwa [hc1, hc2] at hmain

/-- Pointwise geometric contraction bound for a sequence satisfying `δ (t + 1) ≤ ρ * δ t + η`
with `0 ≤ ρ < 1`. -/
theorem le_of_linear_contraction {δ : ℕ → ℝ} {ρ η : ℝ}
    (hstep : ∀ t, δ (t + 1) ≤ ρ * δ t + η) (hρ_nonneg : 0 ≤ ρ) (hρ_lt : ρ < 1) (t : ℕ) :
    δ t ≤ ρ ^ t * δ 0 + η * (1 - ρ ^ t) / (1 - ρ) := by
  have h1mρ : (1 - ρ) ≠ 0 := (sub_pos.mpr hρ_lt).ne'
  induction t with
  | zero => simp
  | succ t ih =>
    calc δ (t + 1) ≤ ρ * δ t + η := hstep t
      _ ≤ ρ * (ρ ^ t * δ 0 + η * (1 - ρ ^ t) / (1 - ρ)) + η := by
          linarith [mul_le_mul_of_nonneg_left ih hρ_nonneg]
      _ = ρ ^ (t + 1) * δ 0 + η * (1 - ρ ^ (t + 1)) / (1 - ρ) := by
          field_simp [h1mρ]
          ring

/-- Finite-horizon sum bound for a nonnegative sequence with time-varying perturbations
`δ (t + 1) ≤ ρ * δ t + b t` (`ρ < 1`). -/
theorem sum_le_of_linear_contraction_seq {δ b : ℕ → ℝ} {ρ : ℝ}
    (hnonneg : ∀ t, 0 ≤ δ t) (hstep : ∀ t, δ (t + 1) ≤ ρ * δ t + b t)
    (hρ_lt : ρ < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, δ t ≤ δ 0 / (1 - ρ) + (∑ t ∈ Finset.range T, b t) / (1 - ρ) := by
  have h1 : ∑ t ∈ Finset.range (T + 1), δ t = (∑ t ∈ Finset.range T, δ (t + 1)) + δ 0 :=
    Finset.sum_range_succ' δ T
  have h2 : ∑ t ∈ Finset.range (T + 1), δ t = (∑ t ∈ Finset.range T, δ t) + δ T :=
    Finset.sum_range_succ δ T
  have hsum : ∑ t ∈ Finset.range T, δ (t + 1) ≤
      ρ * (∑ t ∈ Finset.range T, δ t) + ∑ t ∈ Finset.range T, b t := by
    calc ∑ t ∈ Finset.range T, δ (t + 1)
        ≤ ∑ t ∈ Finset.range T, (ρ * δ t + b t) := Finset.sum_le_sum fun t _ ↦ hstep t
      _ = ρ * (∑ t ∈ Finset.range T, δ t) + ∑ t ∈ Finset.range T, b t := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hmul : (1 - ρ) * (∑ t ∈ Finset.range T, δ t) ≤ δ 0 + ∑ t ∈ Finset.range T, b t := by
    linarith [hnonneg T]
  calc ∑ t ∈ Finset.range T, δ t
      = ((1 - ρ) * (∑ t ∈ Finset.range T, δ t)) / (1 - ρ) := by
        rw [mul_div_cancel_left₀ _ h1mρ.ne']
    _ ≤ (δ 0 + ∑ t ∈ Finset.range T, b t) / (1 - ρ) :=
        div_le_div_of_nonneg_right hmul h1mρ.le
    _ = δ 0 / (1 - ρ) + (∑ t ∈ Finset.range T, b t) / (1 - ρ) := add_div _ _ _

/-- Finite-horizon sum bound for a nonnegative sequence satisfying `δ (t + 1) ≤ ρ * δ t + η`
with `ρ < 1`. -/
theorem sum_le_of_linear_contraction {δ : ℕ → ℝ} {ρ η : ℝ}
    (hnonneg : ∀ t, 0 ≤ δ t) (hstep : ∀ t, δ (t + 1) ≤ ρ * δ t + η)
    (hρ_lt : ρ < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, δ t ≤ δ 0 / (1 - ρ) + (T : ℝ) * η / (1 - ρ) := by
  have h := sum_le_of_linear_contraction_seq hnonneg hstep hρ_lt T
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

end PerturbedConsensus

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 3` -/

section Witnesses

/-- Lazy complete/cycle doubly stochastic matrix on `Fin 3` with entries `1/2` on the diagonal
and `1/4` off the diagonal. -/
noncomputable def lazyCycleMatrixThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4], ![1 / 4, 1 / 4, 1 / 2]]

/-- Definitional unfolding of `Optimization.lazyCycleMatrixThree`. -/
theorem lazyCycleMatrixThree_def :
    lazyCycleMatrixThree =
      Matrix.of ![![1 / 2, 1 / 4, 1 / 4], ![1 / 4, 1 / 2, 1 / 4], ![1 / 4, 1 / 4, 1 / 2]] := rfl

private noncomputable def orthBasisThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match j with
    | ⟨0, _⟩ => (Real.sqrt 3)⁻¹
    | ⟨1, _⟩ => match i with
      | ⟨0, _⟩ => (Real.sqrt 6)⁻¹
      | ⟨1, _⟩ => (Real.sqrt 6)⁻¹
      | ⟨2, _⟩ => (-2 : ℝ) * (Real.sqrt 6)⁻¹
    | ⟨2, _⟩ => match i with
      | ⟨0, _⟩ => (Real.sqrt 2)⁻¹
      | ⟨1, _⟩ => -(Real.sqrt 2)⁻¹
      | ⟨2, _⟩ => 0

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

private lemma inv_sqrt_three_mul_self : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

private lemma inv_sqrt_six_mul_self : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = (6 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

private lemma star_orthBasisThree_mul_self :
    star orthBasisThree * orthBasisThree = 1 := by
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, orthBasisThree, Matrix.of_apply, Matrix.one_apply]
  all_goals ring_nf
  all_goals norm_num [inv_sqrt_two_mul_self, inv_sqrt_three_mul_self, inv_sqrt_six_mul_self]

private lemma fin_three_eigenvalues₀_one_eq {W : Matrix (Fin 3) (Fin 3) ℝ}
    (hW : W.IsHermitian) (d : Fin 3 → ℝ) (hd01 : d 1 ≤ d 0) (hd12 : d 2 ≤ d 1)
    (hdiag : W = orthBasisThree * Matrix.diagonal d * star orthBasisThree) :
    hW.eigenvalues₀ ⟨1, by decide⟩ = d 1 := by
  have hchar : W.charpoly = (Matrix.diagonal d).charpoly := by
    rw [hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, star_orthBasisThree_mul_self,
      Matrix.one_mul]
  have hroots : W.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort := hW.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hsort
  have hlist : List.ofFn hW.eigenvalues₀ = [d 0, d 1, d 2] := by
    rw [← hsort]
    have huniv : (Finset.univ : Finset (Fin 3)).val = ↑[(0 : Fin 3), 1, 2] := rfl
    rw [huniv]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, RCLike.re_to_real,
      Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp [hd01, hd12, hd12.trans hd01]
  have hofn : List.ofFn hW.eigenvalues₀ =
      [hW.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm 0),
       hW.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm 1),
       hW.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm 2)] := by
    rw [List.ofFn_congr (Fintype.card_fin 3) hW.eigenvalues₀,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  rw [hofn] at hlist
  simp only [List.cons.injEq] at hlist
  exact hlist.2.1

private lemma fin_three_secondLargestEigenvalueMax_eq {W : Matrix (Fin 3) (Fin 3) ℝ}
    (hW : W.IsHermitian) (d₀ d₁ d₂ : ℝ) (hd01 : d₁ ≤ d₀) (hd12 : d₂ ≤ d₁)
    (hspec : ∀ i j : Fin 3,
      W i j = d₀ * (orthBasisThree i 0 * orthBasisThree j 0) +
        d₁ * (orthBasisThree i 1 * orthBasisThree j 1) +
        d₂ * (orthBasisThree i 2 * orthBasisThree j 2)) :
    secondLargestEigenvalueMax W hW = d₁ := by
  rw [secondLargestEigenvalueMax_def, dite_eq_left (by simp)]
  refine fin_three_eigenvalues₀_one_eq hW ![d₀, d₁, d₂] hd01 hd12 ?_
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [hspec] <;> ring

/-- `lazyCycleMatrixThree` is doubly stochastic. -/
theorem lazyCycleMatrixThree_mem_doublyStochastic :
    lazyCycleMatrixThree ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum, lazyCycleMatrixThree_def]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
  · fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num

/-- `lazyCycleMatrixThree` is positive semidefinite. -/
theorem posSemidef_lazyCycleMatrixThree : lazyCycleMatrixThree.PosSemidef := by
  have hHerm : lazyCycleMatrixThree.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lazyCycleMatrixThree_def]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hquad : v ⬝ᵥ (lazyCycleMatrixThree *ᵥ v) =
      (1 / 4 : ℝ) * (v 0 + v 1 + v 2) ^ 2 + (1 / 4 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
    simp [lazyCycleMatrixThree_def, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  rw [star_trivial, hquad]
  positivity

/-- The second-largest eigenvalue of `lazyCycleMatrixThree` is `1 / 4`. -/
theorem secondLargestEigenvalueMax_lazyCycleMatrixThree :
    secondLargestEigenvalueMax lazyCycleMatrixThree posSemidef_lazyCycleMatrixThree.isHermitian =
      1 / 4 := by
  refine fin_three_secondLargestEigenvalueMax_eq posSemidef_lazyCycleMatrixThree.isHermitian
    1 (1 / 4) (1 / 4) (by norm_num) (by norm_num) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [lazyCycleMatrixThree_def, orthBasisThree] <;> ring_nf <;>
    norm_num [inv_sqrt_two_mul_self, inv_sqrt_three_mul_self, inv_sqrt_six_mul_self]

/-- Concrete non-vacuity witness on `Fin 3`: `lazyCycleMatrixThree` is doubly stochastic and PSD
with `0 < σ < 1` (`σ = 1 / 4`), and achieves exact dispersion contraction `(1 / 4) ^ 2` on
`![1, -1, 0]`. -/
theorem lazyCycleMatrixThree_consensus_witness :
    let W := lazyCycleMatrixThree
    let hPSD := posSemidef_lazyCycleMatrixThree
    let σ := secondLargestEigenvalueMax W hPSD.isHermitian
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
    W ∈ doublyStochastic ℝ (Fin 3) ∧ W.PosSemidef ∧ 0 < σ ∧ σ < 1 ∧
      consensusDispersionSq x = 2 ∧
      consensusDispersionSq (Matrix.kronIdMap W x) = σ ^ 2 * consensusDispersionSq x := by
  intro W hPSD σ x
  have hσ : σ = 1 / 4 := secondLargestEigenvalueMax_lazyCycleMatrixThree
  have havg : agentAvg x = 0 := by
    rw [agentAvg_def]
    simp [x, Fin.sum_univ_three]
  have hx_sq : consensusDispersionSq x = 2 := by
    rw [consensusDispersionSq_eq_sum, havg]
    simp [x, Fin.sum_univ_three]
    norm_num
  have hWx_sq : consensusDispersionSq (Matrix.kronIdMap W x) = 1 / 8 := by
    rw [consensusDispersionSq_eq_sum, agentAvg_kronIdMap lazyCycleMatrixThree_mem_doublyStochastic,
      havg]
    simp [W, lazyCycleMatrixThree_def, x, Fin.sum_univ_three]
    norm_num
  refine ⟨lazyCycleMatrixThree_mem_doublyStochastic, hPSD, by linarith, by linarith, hx_sq, ?_⟩
  rw [hσ, hx_sq, hWx_sq]
  norm_num

/-- Sharpness witness for positive semidefiniteness: on `Fin 3`, there exists a symmetric doubly
stochastic matrix with nonnegative second-largest eigenvalue (`σ = 0`) that is not positive
semidefinite and violates
`consensusDispersionSq (kronIdMap W x) ≤ σ ^ 2 * consensusDispersionSq x`. -/
theorem exists_not_posSemidef_doublyStochastic_fin_three :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (hHerm : W.IsHermitian),
      W ∈ doublyStochastic ℝ (Fin 3) ∧
      0 ≤ secondLargestEigenvalueMax W hHerm ∧
      ¬ W.PosSemidef ∧
      ∃ x : EuclideanSpace ℝ (Fin 3),
        (secondLargestEigenvalueMax W hHerm) ^ 2 * consensusDispersionSq x <
          consensusDispersionSq (Matrix.kronIdMap W x) := by
  let W : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1 / 12, 7 / 12, 1 / 3], ![7 / 12, 1 / 12, 1 / 3], ![1 / 3, 1 / 3, 1 / 3]]
  have hW_ds : W ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [W]
    · fin_cases i <;> simp [W, Fin.sum_univ_three] <;> norm_num
    · fin_cases j <;> simp [W, Fin.sum_univ_three] <;> norm_num
  have hHerm : W.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hσ : secondLargestEigenvalueMax W hHerm = 0 := by
    refine fin_three_secondLargestEigenvalueMax_eq hHerm 1 0 (-1 / 2)
      (by norm_num) (by norm_num) fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [W, orthBasisThree] <;> ring_nf <;>
      norm_num [inv_sqrt_two_mul_self, inv_sqrt_three_mul_self, inv_sqrt_six_mul_self]
  have hnotPSD : ¬ W.PosSemidef := by
    intro hPSD
    have hdot := hPSD.dotProduct_mulVec_nonneg ![1, -1, 0]
    simp [W, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hdot
    norm_num at hdot
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
  have havg : agentAvg x = 0 := by
    rw [agentAvg_def]
    simp [x, Fin.sum_univ_three]
  have hWx_sq : consensusDispersionSq (Matrix.kronIdMap W x) = 1 / 2 := by
    rw [consensusDispersionSq_eq_sum, agentAvg_kronIdMap hW_ds, havg]
    simp [W, x, Fin.sum_univ_three]
    norm_num
  refine ⟨W, hHerm, hW_ds, by rw [hσ], hnotPSD, x, ?_⟩
  rw [hσ, hWx_sq]
  norm_num

/-- Sharpness witness for double stochasticity: on `Fin 3`, `(2 : ℝ) • 1` is positive
semidefinite and symmetric, yet fails double stochasticity and violates average preservation. -/
theorem exists_not_doublyStochastic_posSemidef_fin_three :
    ∃ W : Matrix (Fin 3) (Fin 3) ℝ,
      W.PosSemidef ∧
      W ∉ doublyStochastic ℝ (Fin 3) ∧
      ∃ x : EuclideanSpace ℝ (Fin 3), agentAvg (Matrix.kronIdMap W x) ≠ agentAvg x := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
  have hHerm : W.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hPSD : W.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    simp [W, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hnotDS : W ∉ doublyStochastic ℝ (Fin 3) := by
    intro hDS
    have h0 := sum_row_of_mem_doublyStochastic hDS 0
    simp [W, Fin.sum_univ_three] at h0
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hne : agentAvg (Matrix.kronIdMap W x) ≠ agentAvg x := by
    rw [agentAvg_def, agentAvg_def]
    simp [W, x, Fin.sum_univ_three]
    norm_num
  exact ⟨W, hPSD, hnotDS, x, hne⟩

end Witnesses

end Optimization
