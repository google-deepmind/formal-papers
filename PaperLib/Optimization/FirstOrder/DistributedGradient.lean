module

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.DoublyStochasticMatrix
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Distributed Consensus Gradient and Uncoordinated Step Sizes

Consensus operators, spectral mixing contraction, unrolled consensus deviation bounds, safeguarded
local Barzilai–Borwein step sizes, and Q-linear neighborhood convergence for distributed consensus
gradient descent over networks with doubly stochastic mixing matrices on arbitrary real inner
product spaces (without completeness or finite-dimensionality assumptions).

1. **Consensus operators and mixing**: `Optimization.agentMean`, `Optimization.agentDev`,
   `Optimization.consensusEnergy`, `Optimization.mixAgents`, and `Optimization.centeringMatrix` with
   `_def`/`@[simp, grind =]` evaluation identities, mean invariance, $\ell_2$ nonexpansiveness via
   doubly stochastic Jensen majorization, zero-mean subspace spectral contraction via Gram
   diagonalization (`Optimization.sum_norm_mixAgents_sq_le_of_opNorm`,
   `Optimization.opNorm_sub_centering_le_of_eigenvalues`,
   `Optimization.consensusEnergy_mixAgents_le_of_opNorm`), and the two-agent symmetric mixing
   family `Optimization.twoAgentMixMatrix`.
2. **Distributed gradient iteration and consensus deviation**: `Optimization.distGradStep`,
   `Optimization.distGradSeq`, and safeguarded local Barzilai–Borwein step sizes
   `Optimization.distBBStep`, mean evolution (`Optimization.agentMean_distGradSeq_succ`),
   unrolled consensus deviation (`Optimization.norm_agentDev_distGradSeq_le`), uniform-stepsize
   Cauchy–Schwarz specialization (`Optimization.norm_agentDev_distGradSeq_uniform_le`), geometric
   series tail (`Optimization.sum_geom_sq_le_one_div_one_sub_sq`), and cumulative step bound
   (`Optimization.sqrt_sum_range_sq_le_div`).
3. **Neighborhood Q-linear convergence and witnesses**: one-step average-iterate contraction
   (`Optimization.norm_agentMean_distGradSeq_sub_le`), inhomogeneous geometric recurrence
   (`Optimization.geom_inhomog_recurrence_le`), local and average Q-linear neighborhood convergence
   with exact convergence at zero residual (`Optimization.distGradSeq_neighborhood_convergence`,
   `Optimization.distGradSeq_neighborhood_convergence_of_nontrivial`), two-agent exact consensus
   witness (`Optimization.distGrad_twoAgent_exact_witness`), and non-diminishing step-size
   neighborhood offset witness (`Optimization.distGrad_nonvanishing_offset_witness`).

## Main declarations

- `Optimization.agentMean` (`_def`, `_add`, `_sub`, `_neg`, `_smul`, `_const`),
  `Optimization.agentDev` (`_def`, `_apply`, `_const`, `Optimization.sum_agentDev_eq_zero`,
  `Optimization.agentMean_agentDev`),
  `Optimization.consensusEnergy` (`_def`, `_nonneg`, `_const`,
  `Optimization.norm_agentDev_le_sqrt_consensusEnergy`),
  `Optimization.mixAgents` (`_def`, `_apply`, `_sub`, `_const`),
  `Optimization.centeringMatrix` (`_def`, `_apply`, `_isSymm`, `_isHermitian`,
  `Optimization.mixAgents_centeringMatrix`).
- `Optimization.agentMean_mixAgents`, `Optimization.agentDev_mixAgents`,
  `Optimization.agentDev_mixAgents_eq_sub_centering`,
  `Optimization.sum_norm_mixAgents_sq_le`, `Optimization.consensusEnergy_mixAgents_le`,
  `Optimization.sum_norm_mixAgents_sq_le_of_opNorm`,
  `Optimization.opNorm_sub_centering_le_of_eigenvalues`,
  `Optimization.consensusEnergy_mixAgents_le_of_opNorm`,
  `Optimization.consensusEnergy_mixAgents_le_of_eigenvalues`,
  `Optimization.twoAgentMixMatrix` (`_def`, `_apply`, `_mem_doublyStochastic`, `_isSymm`,
  `Optimization.consensusEnergy_mixAgents_twoAgent`,
  `Optimization.opNorm_twoAgentMixMatrix_sub_centering`).
- `Optimization.distGradStep` (`_def`, `_apply`),
  `Optimization.distGradSeq` (`_def`, `_zero`, `_succ`),
  `Optimization.distBBStep` (`_def`, `_mem_Icc`,
  `Optimization.rawBB1_mem_Icc_of_strongConvexOn_of_hasLipschitzGrad`),
  `Optimization.agentMean_distGradSeq_succ`,
  `Optimization.sqrt_consensusEnergy_distGradSeq_succ_le`,
  `Optimization.norm_agentDev_distGradSeq_le`,
  `Optimization.norm_agentDev_distGradSeq_uniform_le`,
  `Optimization.sum_geom_sq_le_one_div_one_sub_sq`,
  `Optimization.sqrt_sum_geom_sq_le_one_div_sqrt_one_sub_sq`,
  `Optimization.sqrt_sum_range_sq_le_div`.
- `Optimization.norm_agentMean_distGradSeq_sub_le`,
  `Optimization.geom_inhomog_recurrence_le`,
  `Optimization.distGradSeq_neighborhood_convergence`,
  `Optimization.distGradSeq_neighborhood_convergence_of_nontrivial`,
  `Optimization.distGrad_twoAgent_exact_witness`,
  `Optimization.distGrad_nonvanishing_offset_witness`.

## References

* Iyanuoluwa Emiola, *Q-linear Convergence of Distributed Optimization with Barzilai-Borwein
  Step Sizes*, arXiv:2206.09285 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Optimization

open Finset Matrix Set TauCeti
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Consensus Operators, Centering Matrix, and Mixing Definitions -/

section ConsensusDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Network mean `(1 / n) • ∑ i, x i` of an `n`-agent state profile `x : Fin n → E` (with
`0⁻¹ = 0` when `n = 0`). -/
def agentMean {n : ℕ} (x : Fin n → E) : E :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, x i

/-- Definitional unfolding of `Optimization.agentMean`. -/
theorem agentMean_def {n : ℕ} (x : Fin n → E) :
    agentMean x = ((n : ℝ)⁻¹) • ∑ i : Fin n, x i := rfl

/-- Additivity of `Optimization.agentMean`. -/
theorem agentMean_add {n : ℕ} (x y : Fin n → E) :
    agentMean (fun i ↦ x i + y i) = agentMean x + agentMean y := by
  simp only [agentMean_def, Finset.sum_add_distrib, smul_add]

/-- Subtraction law for `Optimization.agentMean`. -/
theorem agentMean_sub {n : ℕ} (x y : Fin n → E) :
    agentMean (fun i ↦ x i - y i) = agentMean x - agentMean y := by
  simp only [agentMean_def, Finset.sum_sub_distrib, smul_sub]

/-- Negation law for `Optimization.agentMean`. -/
theorem agentMean_neg {n : ℕ} (x : Fin n → E) :
    agentMean (fun i ↦ -x i) = -agentMean x := by
  simp only [agentMean_def, Finset.sum_neg_distrib, smul_neg]

/-- Scalar multiplication law for `Optimization.agentMean`. -/
theorem agentMean_smul {n : ℕ} (c : ℝ) (x : Fin n → E) :
    agentMean (fun i ↦ c • x i) = c • agentMean x := by
  simp only [agentMean_def, ← Finset.smul_sum, smul_comm ((n : ℝ)⁻¹) c]

/-- Network mean of a constant profile across `n ≥ 1` agents. -/
theorem agentMean_const {n : ℕ} (hn : n ≠ 0) (c : E) :
    agentMean (fun _ : Fin n ↦ c) = c := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [agentMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hnR, one_smul]

/-- Consensus deviation `x i - agentMean x` of agent `i` from the network mean. -/
def agentDev {n : ℕ} (x : Fin n → E) (i : Fin n) : E :=
  x i - agentMean x

/-- Definitional unfolding of `Optimization.agentDev`. -/
theorem agentDev_def {n : ℕ} (x : Fin n → E) (i : Fin n) :
    agentDev x i = x i - agentMean x := rfl

/-- Evaluation of `Optimization.agentDev`. -/
@[simp, grind =]
theorem agentDev_apply {n : ℕ} (x : Fin n → E) (i : Fin n) :
    agentDev x i = x i - agentMean x := rfl

/-- Consensus deviation of a constant profile across `n ≥ 1` agents vanishes identically. -/
theorem agentDev_const {n : ℕ} (hn : n ≠ 0) (c : E) (i : Fin n) :
    agentDev (fun _ : Fin n ↦ c) i = 0 := by
  rw [agentDev_apply, agentMean_const hn c, sub_self]

/-- The consensus deviations across all `n` agents sum to zero. -/
theorem sum_agentDev_eq_zero {n : ℕ} (x : Fin n → E) :
    ∑ i : Fin n, agentDev x i = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [agentDev_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, agentMean_def, smul_smul, mul_inv_cancel₀ hnR,
      one_smul, sub_self]

/-- The network mean of the consensus deviation vector is zero. -/
@[simp, grind =]
theorem agentMean_agentDev {n : ℕ} (x : Fin n → E) :
    agentMean (agentDev x) = 0 := by
  rw [agentMean_def, sum_agentDev_eq_zero, smul_zero]

/-- Linear matrix mixing operator `(W x)_i = ∑ j, W i j • x j` on `Fin n → E`. -/
def mixAgents {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → E) (i : Fin n) : E :=
  ∑ j : Fin n, W i j • x j

/-- Definitional unfolding of `Optimization.mixAgents`. -/
theorem mixAgents_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → E) (i : Fin n) :
    mixAgents W x i = ∑ j : Fin n, W i j • x j := rfl

/-- Evaluation of `Optimization.mixAgents`. -/
@[simp, grind =]
theorem mixAgents_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → E) (i : Fin n) :
    mixAgents W x i = ∑ j : Fin n, W i j • x j := rfl

/-- Subtraction linearity for `Optimization.mixAgents`. -/
theorem mixAgents_sub {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → E) (i : Fin n) :
    mixAgents W (fun j ↦ x j - y j) i = mixAgents W x i - mixAgents W y i := by
  simp only [mixAgents_apply, smul_sub, Finset.sum_sub_distrib]

/-- Mixing a constant profile by a doubly stochastic matrix leaves every coordinate unchanged. -/
theorem mixAgents_const {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (c : E) (i : Fin n) :
    mixAgents W (fun _ ↦ c) i = c := by
  simp only [mixAgents_apply, ← Finset.sum_smul, sum_row_of_mem_doublyStochastic hW i, one_smul]

end ConsensusDefs

/-- Uniform `n × n` centering matrix `J_n` with every entry equal to `(n : ℝ)⁻¹`. -/
def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun _ _ ↦ (n : ℝ)⁻¹)

/-- Definitional unfolding of `Optimization.centeringMatrix`. -/
theorem centeringMatrix_def (n : ℕ) :
    centeringMatrix n = Matrix.of (fun _ _ ↦ (n : ℝ)⁻¹) := rfl

/-- Entrywise evaluation of `Optimization.centeringMatrix`. -/
@[simp, grind =]
theorem centeringMatrix_apply (n : ℕ) (i j : Fin n) :
    centeringMatrix n i j = (n : ℝ)⁻¹ := rfl

/-- Symmetry of `Optimization.centeringMatrix`. -/
theorem centeringMatrix_isSymm (n : ℕ) : (centeringMatrix n).IsSymm := by
  ext i j
  rfl

/-- Hermitian property of `Optimization.centeringMatrix`. -/
theorem centeringMatrix_isHermitian (n : ℕ) : (centeringMatrix n).IsHermitian :=
  centeringMatrix_isSymm n

/-- Applying `Optimization.centeringMatrix` via `Optimization.mixAgents` yields `agentMean`. -/
theorem mixAgents_centeringMatrix {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (x : Fin n → E) (i : Fin n) :
    mixAgents (centeringMatrix n) x i = agentMean x := by
  simp only [mixAgents_apply, centeringMatrix_apply, ← Finset.smul_sum, agentMean_def]

/-! ### Consensus Energy, Mixing Nonexpansiveness, and Spectral Contraction -/

section ConsensusNormed

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- Total squared consensus disagreement `∑ i, ‖agentDev x i‖ ^ 2`. -/
def consensusEnergy {n : ℕ} (x : Fin n → E) : ℝ :=
  ∑ i : Fin n, ‖agentDev x i‖ ^ 2

/-- Definitional unfolding of `Optimization.consensusEnergy`. -/
theorem consensusEnergy_def {n : ℕ} (x : Fin n → E) :
    consensusEnergy x = ∑ i : Fin n, ‖agentDev x i‖ ^ 2 := rfl

/-- Nonnegativity of `Optimization.consensusEnergy`. -/
theorem consensusEnergy_nonneg {n : ℕ} (x : Fin n → E) : 0 ≤ consensusEnergy x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Consensus energy of a constant profile across `n` agents is zero. -/
theorem consensusEnergy_const {n : ℕ} (c : E) :
    consensusEnergy (fun _ : Fin n ↦ c) = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [consensusEnergy_def]
  · rw [consensusEnergy_def]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [agentDev_const hn c i]; simp

/-- Each agent's consensus deviation norm is bounded by `√(consensusEnergy x)`. -/
theorem norm_agentDev_le_sqrt_consensusEnergy {n : ℕ} (x : Fin n → E) (i : Fin n) :
    ‖agentDev x i‖ ≤ √(consensusEnergy x) := by
  have hsq : ‖agentDev x i‖ ^ 2 ≤ consensusEnergy x :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖agentDev x j‖)) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

end ConsensusNormed

section MixingProperties

/-- Doubly stochastic mixing preserves the network mean. -/
theorem agentMean_mixAgents {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → E) :
    agentMean (mixAgents W x) = agentMean x := by
  simp only [agentMean_def, mixAgents_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hW j, one_smul]

/-- Consensus deviation commutes with doubly stochastic mixing. -/
theorem agentDev_mixAgents {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → E)
    (i : Fin n) :
    agentDev (mixAgents W x) i = mixAgents W (agentDev x) i := by
  rw [agentDev_apply, agentMean_mixAgents hW]
  simp only [mixAgents_apply, agentDev_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    sum_row_of_mem_doublyStochastic hW i, one_smul]

/-- Consensus deviation after doubly stochastic mixing equals `(W - centeringMatrix n)` applied
to the consensus deviation vector. -/
theorem agentDev_mixAgents_eq_sub_centering {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → E)
    (i : Fin n) :
    agentDev (mixAgents W x) i = mixAgents (W - centeringMatrix n) (agentDev x) i := by
  rw [agentDev_mixAgents hW x i]
  simp only [mixAgents_apply, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hzero : ∑ j : Fin n, centeringMatrix n i j • agentDev x j = 0 := by
    simpa only [mixAgents_apply] using
      (mixAgents_centeringMatrix (agentDev x) i).trans (agentMean_agentDev x)
  rw [hzero, sub_zero]

/-- Doubly stochastic mixing is `ℓ₂`-nonexpansive across agents in any real normed space. -/
theorem sum_norm_mixAgents_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → E) :
    ∑ i : Fin n, ‖mixAgents W x i‖ ^ 2 ≤ ∑ j : Fin n, ‖x j‖ ^ 2 := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      dsimp only [smul_eq_mul]
      have hsq : (a * x + b * y) ^ 2 = a * x ^ 2 + b * y ^ 2 - a * b * (x - y) ^ 2 := by
        calc (a * x + b * y) ^ 2
            = (a + b) * (a * x ^ 2 + b * y ^ 2) - a * b * (x - y) ^ 2 := by ring
          _ = a * x ^ 2 + b * y ^ 2 - a * b * (x - y) ^ 2 := by rw [hab, one_mul]
      nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]⟩
  have hjensen := hconv.sum_map_mulVec_le_of_mem_doublyStochastic hW (fun j ↦ Set.mem_univ ‖x j‖)
  refine le_trans ?_ hjensen
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : ‖mixAgents W x i‖ ≤ (W *ᵥ fun j ↦ ‖x j‖) i := by
    simp only [mixAgents_apply, Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hW)]
  exact pow_le_pow_left₀ (norm_nonneg _) htri 2

/-- Doubly stochastic mixing never increases consensus energy. -/
theorem consensusEnergy_mixAgents_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : Fin n → E) :
    consensusEnergy (mixAgents W x) ≤ consensusEnergy x := by
  simp only [consensusEnergy_def, agentDev_mixAgents hW]
  exact sum_norm_mixAgents_sq_le hW (agentDev x)

private lemma inner_sum_smul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (c d : Fin n → ℝ) (z : Fin n → E) :
    ⟪∑ j : Fin n, c j • z j, ∑ k : Fin n, d k • z k⟫_ℝ =
      ∑ j : Fin n, ∑ k : Fin n, c j * d k * ⟪z j, z k⟫_ℝ := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (d k) (c j)]

private lemma sum_triple_rotate {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [AddCommMonoid M] (f : α → β → γ → M) :
    ∑ a : α, ∑ b : β, ∑ c : γ, f a b c = ∑ b : β, ∑ c : γ, ∑ a : α, f a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm

/-- Operator-norm energy contraction for general matrix mixing in any real inner product space,
proved by spectral diagonalization of `Mᵀ * M` without finite-dimensionality or completeness
assumptions on `E`. -/
theorem sum_norm_mixAgents_sq_le_of_opNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hM : ∀ u : EuclideanSpace ℝ (Fin n), ‖M.toEuclideanLin u‖ ≤ lam * ‖u‖)
    (z : Fin n → E) :
    ∑ i : Fin n, ‖mixAgents M z i‖ ^ 2 ≤ lam ^ 2 * ∑ j : Fin n, ‖z j‖ ^ 2 := by
  let A : Matrix (Fin n) (Fin n) ℝ := Mᵀ * M
  have hA : A.IsHermitian := by
    ext i j
    simp [A, Matrix.mul_apply, mul_comm]
  let b := hA.eigenvectorBasis
  let μ := hA.eigenvalues
  have hμ_le : ∀ r : Fin n, μ r ≤ lam ^ 2 := by
    intro r
    have hbr : ‖b r‖ = 1 := b.norm_eq_one r
    have hinner_eig : ⟪b r, A.toEuclideanLin (b r)⟫_ℝ = μ r := by
      have hbr_eig : A.toEuclideanLin (b r) = μ r • b r := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.toEuclideanLin_eigenvectorBasis r
      rw [hbr_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hbr, one_pow, mul_one]
    have hinner_gram : ⟪b r, A.toEuclideanLin (b r)⟫_ℝ = ‖M.toEuclideanLin (b r)‖ ^ 2 := by
      have hL : ⟪b r, A.toEuclideanLin (b r)⟫_ℝ =
          ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, (b r).ofLp j * M i j * M i k * (b r).ofLp k := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, A, Matrix.mul_apply,
          Matrix.transpose_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have hR : ‖M.toEuclideanLin (b r)‖ ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (b r).ofLp j * M i j * M i k * (b r).ofLp k := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hL, hR, Finset.sum_comm]
    have hnorm_le : ‖M.toEuclideanLin (b r)‖ ≤ lam := by
      simpa only [hbr, mul_one] using hM (b r)
    rw [← hinner_eig, hinner_gram]
    nlinarith [norm_nonneg (M.toEuclideanLin (b r))]
  have hA_entry : ∀ j k : Fin n, A j k = ∑ r : Fin n, μ r * b r j * b r k := by
    intro j k
    have hspec := hA.apply_eq_sum_eigenvalues j k
    refine hspec.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    simp [μ, b, Matrix.IsHermitian.eigenvectorUnitary_apply]
  have horth_row : ∀ j k : Fin n,
      ∑ r : Fin n, b r j * b r k = if j = k then (1 : ℝ) else 0 := by
    intro j k
    have hU : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hent := congr_arg (fun T : Matrix (Fin n) (Fin n) ℝ ↦ T j k) hU
    simpa [Matrix.mul_apply, b, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.one_apply] using hent
  have hquad_spec : ∀ w : Fin n → ℝ,
      (∑ r : Fin n, w r * ‖∑ j : Fin n, b r j • z j‖ ^ 2) =
        ∑ j : Fin n, ∑ k : Fin n, (∑ r : Fin n, w r * b r j * b r k) * ⟪z j, z k⟫_ℝ := by
    intro w
    calc (∑ r : Fin n, w r * ‖∑ j : Fin n, b r j • z j‖ ^ 2)
        = ∑ r : Fin n, ∑ j : Fin n, ∑ k : Fin n, w r * (b r j * b r k * ⟪z j, z k⟫_ℝ) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← real_inner_self_eq_norm_sq, inner_sum_smul_eq]
          simp_rw [Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ r : Fin n, w r * (b r j * b r k * ⟪z j, z k⟫_ℝ) :=
          sum_triple_rotate _
      _ = ∑ j : Fin n, ∑ k : Fin n, (∑ r : Fin n, w r * b r j * b r k) * ⟪z j, z k⟫_ℝ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
  have hLHS : ∑ i : Fin n, ‖mixAgents M z i‖ ^ 2 =
      ∑ r : Fin n, μ r * ‖∑ j : Fin n, b r j • z j‖ ^ 2 := by
    rw [hquad_spec μ]
    calc ∑ i : Fin n, ‖mixAgents M z i‖ ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, M i j * M i k * ⟪z j, z k⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← real_inner_self_eq_norm_sq, mixAgents_apply, inner_sum_smul_eq]
      _ = ∑ j : Fin n, ∑ k : Fin n, ∑ i : Fin n, M i j * M i k * ⟪z j, z k⟫_ℝ :=
          sum_triple_rotate _
      _ = ∑ j : Fin n, ∑ k : Fin n, (∑ r : Fin n, μ r * b r j * b r k) * ⟪z j, z k⟫_ℝ := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_mul, ← hA_entry j k]
          simp only [A, Matrix.mul_apply, Matrix.transpose_apply]
  have hRHS : lam ^ 2 * ∑ j : Fin n, ‖z j‖ ^ 2 =
      ∑ r : Fin n, lam ^ 2 * ‖∑ j : Fin n, b r j • z j‖ ^ 2 := by
    rw [hquad_spec (fun _ ↦ lam ^ 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiag : ‖z j‖ ^ 2 = ∑ k : Fin n, (∑ r : Fin n, b r j * b r k) * ⟪z j, z k⟫_ℝ := by
      simp only [horth_row, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, real_inner_self_eq_norm_sq]
    rw [hdiag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [hLHS, hRHS]
  exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hμ_le r) (sq_nonneg _)

/-- Operator norm bound on `(W - centeringMatrix n).toEuclideanLin` from eigenvalue magnitude
bounds on `W - centeringMatrix n`. -/
theorem opNorm_sub_centering_le_of_eigenvalues {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hM : (W - centeringMatrix n).IsHermitian) (heig : ∀ j, |hM.eigenvalues j| ≤ lam)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖(W - centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖ := by
  by_cases hn : n = 0
  · subst hn
    have hu : u = 0 := Subsingleton.elim u 0
    subst hu
    simp
  · have hlam0 : 0 ≤ lam :=
      (abs_nonneg (hM.eigenvalues ⟨0, Nat.pos_of_ne_zero hn⟩)).trans
        (heig ⟨0, Nat.pos_of_ne_zero hn⟩)
    let b := hM.eigenvectorBasis
    let c : Fin n → ℝ := fun j ↦ ⟪b j, u⟫_ℝ
    have hu_eq : u = ∑ j : Fin n, c j • b j := (b.sum_repr' u).symm
    have hMu_eq : (W - centeringMatrix n).toEuclideanLin u =
        ∑ j : Fin n, (hM.eigenvalues j * c j) • b j := by
      conv_lhs => rw [hu_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      have hbj : (W - centeringMatrix n).toEuclideanLin (b j) = hM.eigenvalues j • b j := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.toEuclideanLin_eigenvectorBasis j
      rw [hbj, smul_smul, mul_comm]
    have hnorm_sum_sq : ∀ d : Fin n → ℝ,
        ‖∑ j : Fin n, d j • b j‖ ^ 2 = ∑ j : Fin n, (d j) ^ 2 := by
      intro d
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [conj_trivial, ← sq]
    have hnorm_u_sq : ‖u‖ ^ 2 = ∑ j : Fin n, (c j) ^ 2 := by
      conv_lhs => rw [hu_eq]
      exact hnorm_sum_sq c
    have hnorm_Mu_sq : ‖(W - centeringMatrix n).toEuclideanLin u‖ ^ 2 ≤ (lam * ‖u‖) ^ 2 := by
      rw [hMu_eq, hnorm_sum_sq, mul_pow, hnorm_u_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_pow]
      have hsq_j : (hM.eigenvalues j) ^ 2 ≤ lam ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hlam0).2 (heig j)
      exact mul_le_mul_of_nonneg_right hsq_j (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam0 (norm_nonneg u))).1 hnorm_Mu_sq

/-- Consensus energy contracts by `lam ^ 2` under doubly stochastic mixing when
`(W - centeringMatrix n).toEuclideanLin` has Euclidean operator norm at most `lam`. -/
theorem consensusEnergy_mixAgents_le_of_opNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (x : Fin n → E) :
    consensusEnergy (mixAgents W x) ≤ lam ^ 2 * consensusEnergy x := by
  simp only [consensusEnergy_def]
  simp_rw [agentDev_mixAgents_eq_sub_centering hW]
  exact sum_norm_mixAgents_sq_le_of_opNorm hop (agentDev x)

/-- Consensus energy contracts by `lam ^ 2` under doubly stochastic symmetric mixing when all
eigenvalues of `W - centeringMatrix n` have absolute value at most `lam`. -/
theorem consensusEnergy_mixAgents_le_of_eigenvalues {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (hM : (W - centeringMatrix n).IsHermitian)
    (heig : ∀ j, |hM.eigenvalues j| ≤ lam) (x : Fin n → E) :
    consensusEnergy (mixAgents W x) ≤ lam ^ 2 * consensusEnergy x :=
  consensusEnergy_mixAgents_le_of_opNorm hW (opNorm_sub_centering_le_of_eigenvalues hM heig) x

/-- Symmetric two-agent mixing matrix `[[1 - p, p], [p, 1 - p]]`. -/
def twoAgentMixMatrix (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - p, p], ![p, 1 - p]]

/-- Definitional unfolding of `Optimization.twoAgentMixMatrix`. -/
theorem twoAgentMixMatrix_def (p : ℝ) :
    twoAgentMixMatrix p = Matrix.of ![![1 - p, p], ![p, 1 - p]] := rfl

/-- Entrywise evaluation of `Optimization.twoAgentMixMatrix`. -/
@[simp, grind =]
theorem twoAgentMixMatrix_apply (p : ℝ) (i j : Fin 2) :
    twoAgentMixMatrix p i j = if i = j then 1 - p else p := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `Optimization.twoAgentMixMatrix p` is doubly stochastic whenever `0 ≤ p ≤ 1`. -/
theorem twoAgentMixMatrix_mem_doublyStochastic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoAgentMixMatrix p ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp <;> linarith
  · fin_cases i <;> simp [Fin.sum_univ_two]
  · fin_cases j <;> simp [Fin.sum_univ_two]

/-- `Optimization.twoAgentMixMatrix p` is symmetric for every `p : ℝ`. -/
theorem twoAgentMixMatrix_isSymm (p : ℝ) : (twoAgentMixMatrix p).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Exact consensus energy contraction identity for `Optimization.twoAgentMixMatrix p`:
`consensusEnergy (mixAgents (twoAgentMixMatrix p) x) = (1 - 2 * p) ^ 2 * consensusEnergy x`. -/
theorem consensusEnergy_mixAgents_twoAgent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ) (x : Fin 2 → E) :
    consensusEnergy (mixAgents (twoAgentMixMatrix p) x) =
      (1 - 2 * p) ^ 2 * consensusEnergy x := by
  have hmean : agentMean (mixAgents (twoAgentMixMatrix p) x) = agentMean x := by
    simp only [agentMean_def, Fin.sum_univ_two, mixAgents_apply, twoAgentMixMatrix_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    module
  have hdev0 : agentDev (mixAgents (twoAgentMixMatrix p) x) 0 =
      (1 - 2 * p) • agentDev x 0 := by
    rw [agentDev_apply, hmean, agentDev_apply, agentMean_def]
    simp only [Fin.sum_univ_two, mixAgents_apply, twoAgentMixMatrix_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]
    module
  have hdev1 : agentDev (mixAgents (twoAgentMixMatrix p) x) 1 =
      (1 - 2 * p) • agentDev x 1 := by
    rw [agentDev_apply, hmean, agentDev_apply, agentMean_def]
    simp only [Fin.sum_univ_two, mixAgents_apply, twoAgentMixMatrix_apply, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]
    module
  simp only [consensusEnergy_def, Fin.sum_univ_two]
  rw [hdev0, hdev1]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Euclidean operator norm bound `‖(twoAgentMixMatrix p - centeringMatrix 2).toEuclideanLin u‖ ≤
|1 - 2 * p| * ‖u‖`. -/
theorem opNorm_twoAgentMixMatrix_sub_centering (p : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖(twoAgentMixMatrix p - centeringMatrix 2).toEuclideanLin u‖ ≤ |1 - 2 * p| * ‖u‖ := by
  have hsq : ‖(twoAgentMixMatrix p - centeringMatrix 2).toEuclideanLin u‖ ^ 2 ≤
      (|1 - 2 * p| * ‖u‖) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs,
      sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      twoAgentMixMatrix_apply, centeringMatrix_apply, Nat.cast_ofNat, ↓reduceIte, Fin.reduceEq,
      mul_pow]
    nlinarith [sq_nonneg (1 - 2 * p), sq_nonneg (u 0 + u 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg u))).1 hsq

end MixingProperties

/-! ### Distributed Gradient Iteration, Local BB Step Sizes, and Consensus Deviation Bounds -/

section DistributedIteration

/-- One step of distributed consensus gradient descent:
`distGradStep W g α x i = mixAgents W x i - α i • g i (x i)`. -/
def distGradStep {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α : Fin n → ℝ)
    (x : Fin n → E) (i : Fin n) : E :=
  mixAgents W x i - α i • g i (x i)

/-- Definitional unfolding of `Optimization.distGradStep`. -/
theorem distGradStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α : Fin n → ℝ)
    (x : Fin n → E) (i : Fin n) :
    distGradStep W g α x i = mixAgents W x i - α i • g i (x i) := rfl

/-- Evaluation of `Optimization.distGradStep`. -/
@[simp, grind =]
theorem distGradStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α : Fin n → ℝ)
    (x : Fin n → E) (i : Fin n) :
    distGradStep W g α x i = mixAgents W x i - α i • g i (x i) := rfl

/-- Distributed consensus gradient iterate sequence with uncoordinated step sizes `α k i`. -/
def distGradSeq {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α : ℕ → Fin n → ℝ)
    (x₀ : Fin n → E) : ℕ → Fin n → E
  | 0 => x₀
  | k + 1 => distGradStep W g (α k) (distGradSeq W g α x₀ k)

/-- Definitional unfolding of `Optimization.distGradSeq`. -/
theorem distGradSeq_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α : ℕ → Fin n → ℝ)
    (x₀ : Fin n → E) (k : ℕ) :
    distGradSeq W g α x₀ k = match k with
      | 0 => x₀
      | m + 1 => distGradStep W g (α m) (distGradSeq W g α x₀ m) := by
  cases k <;> rfl

/-- Base case `k = 0` of `Optimization.distGradSeq`. -/
@[simp, grind =]
theorem distGradSeq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α : ℕ → Fin n → ℝ)
    (x₀ : Fin n → E) :
    distGradSeq W g α x₀ 0 = x₀ := rfl

/-- Inductive step `k + 1` of `Optimization.distGradSeq`. -/
@[simp, grind =]
theorem distGradSeq_succ {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α : ℕ → Fin n → ℝ)
    (x₀ : Fin n → E) (k : ℕ) :
    distGradSeq W g α x₀ (k + 1) = distGradStep W g (α k) (distGradSeq W g α x₀ k) := rfl

/-- Safeguarded local Barzilai–Borwein (BB1) step size clamped to `[αMin, αMax]`, defaulting to
`αMax` when `⟪s, y⟫_ℝ ≤ 0`. -/
def distBBStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (αMin αMax : ℝ) (s y : E) : ℝ :=
  if 0 < ⟪s, y⟫_ℝ then min αMax (max αMin (‖s‖ ^ 2 / ⟪s, y⟫_ℝ)) else αMax

/-- Definitional unfolding of `Optimization.distBBStep`. -/
theorem distBBStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (αMin αMax : ℝ) (s y : E) :
    distBBStep αMin αMax s y =
      if 0 < ⟪s, y⟫_ℝ then min αMax (max αMin (‖s‖ ^ 2 / ⟪s, y⟫_ℝ)) else αMax := rfl

/-- Whenever `αMin ≤ αMax`, `Optimization.distBBStep` lies in `Set.Icc αMin αMax`. -/
theorem distBBStep_mem_Icc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {αMin αMax : ℝ} (hα : αMin ≤ αMax) (s y : E) :
    distBBStep αMin αMax s y ∈ Set.Icc αMin αMax := by
  rw [distBBStep_def]
  split_ifs
  · exact ⟨le_min hα (le_max_left _ _), min_le_left _ _⟩
  · exact ⟨hα, le_rfl⟩

/-- For a `μ`-strongly convex and `L`-smooth potential (`0 < μ`, `0 < L`), the raw BB1 step
size `‖x - y‖ ^ 2 / ⟪x - y, g x - g y⟫_ℝ` at distinct points `x ≠ y` lies in `[1 / L, 1 / μ]`. -/
theorem rawBB1_mem_Icc_of_strongConvexOn_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ L : ℝ} {f : E → ℝ} {g : E → E} (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f) (hgrad : HasLipschitzGrad L f g) {x y : E} (hxy : x ≠ y) :
    ‖x - y‖ ^ 2 / ⟪x - y, g x - g y⟫_ℝ ∈ Set.Icc (1 / L) (1 / μ) := by
  have hs_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy))
  have hlow : μ * ‖x - y‖ ^ 2 ≤ ⟪x - y, g x - g y⟫_ℝ := by
    rw [real_inner_comm]
    exact mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf hgrad.hasFDerivAt x y
  have hupp : ⟪x - y, g x - g y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := by
    calc ⟪x - y, g x - g y⟫_ℝ
        ≤ ‖x - y‖ * ‖g x - g y‖ := real_inner_le_norm _ _
      _ ≤ ‖x - y‖ * (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hgrad.lipschitz x y) (norm_nonneg _)
      _ = L * ‖x - y‖ ^ 2 := by ring
  have hin_pos : 0 < ⟪x - y, g x - g y⟫_ℝ := lt_of_lt_of_le (mul_pos hμ hs_pos) hlow
  refine ⟨(le_div_iff₀ hin_pos).2 ?_, (div_le_iff₀ hin_pos).2 ?_⟩
  · calc (1 / L) * ⟪x - y, g x - g y⟫_ℝ
        ≤ (1 / L) * (L * ‖x - y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hupp (one_div_nonneg.2 hL.le)
      _ = ‖x - y‖ ^ 2 := by field_simp [hL.ne']
  · calc ‖x - y‖ ^ 2
        = (1 / μ) * (μ * ‖x - y‖ ^ 2) := by field_simp [hμ.ne']
      _ ≤ (1 / μ) * ⟪x - y, g x - g y⟫_ℝ :=
          mul_le_mul_of_nonneg_left hlow (one_div_nonneg.2 hμ.le)

/-- Network mean evolution across one step of `Optimization.distGradSeq`. -/
theorem agentMean_distGradSeq_succ {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    (g : Fin n → E → E) (α : ℕ → Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) :
    agentMean (distGradSeq W g α x₀ (k + 1)) =
      agentMean (distGradSeq W g α x₀ k) -
        ((n : ℝ)⁻¹) • ∑ i : Fin n, α k i • g i (distGradSeq W g α x₀ k i) := by
  rw [distGradSeq_succ]
  simp only [agentMean_def, distGradStep_apply, Finset.sum_sub_distrib, smul_sub]
  congr 1
  simpa only [agentMean_def] using agentMean_mixAgents hW (distGradSeq W g α x₀ k)

private lemma sqrt_sum_norm_sub_le {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (p q : Fin n → E) :
    √(∑ i : Fin n, ‖p i - q i‖ ^ 2) ≤
      √(∑ i : Fin n, ‖p i‖ ^ 2) + √(∑ i : Fin n, ‖q i‖ ^ 2) := by
  set A : ℝ := √(∑ i : Fin n, ‖p i‖ ^ 2)
  set B : ℝ := √(∑ i : Fin n, ‖q i‖ ^ 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = ∑ i : Fin n, ‖p i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB2 : B ^ 2 = ∑ i : Fin n, ‖q i‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcs : ∑ i : Fin n, ‖p i‖ * ‖q i‖ ≤ A * B := by
    have hsq : (∑ i : Fin n, ‖p i‖ * ‖q i‖) ^ 2 ≤ (A * B) ^ 2 := by
      rw [mul_pow, hA2, hB2]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖p i‖) (fun i ↦ ‖q i‖)
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg hA0 hB0)).1 hsq
  have hsum_sq : ∑ i : Fin n, ‖p i - q i‖ ^ 2 ≤ (A + B) ^ 2 := by
    calc ∑ i : Fin n, ‖p i - q i‖ ^ 2
        ≤ ∑ i : Fin n, (‖p i‖ + ‖q i‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ = ∑ i : Fin n, (‖p i‖ ^ 2 + 2 * (‖p i‖ * ‖q i‖) + ‖q i‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = A ^ 2 + 2 * (∑ i : Fin n, ‖p i‖ * ‖q i‖) + B ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hA2, hB2]
      _ ≤ A ^ 2 + 2 * (A * B) + B ^ 2 := by linarith
      _ = (A + B) ^ 2 := by ring
  simpa only [Real.sqrt_sq (add_nonneg hA0 hB0)] using Real.sqrt_le_sqrt hsum_sq

private lemma consensusEnergy_le_sum_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (v : Fin n → E) :
    consensusEnergy v ≤ ∑ j : Fin n, ‖v j‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    simp [consensusEnergy_def]
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hsum_v : ∑ i : Fin n, v i = (n : ℝ) • agentMean v := by
      rw [agentMean_def, smul_smul, mul_inv_cancel₀ hnR, one_smul]
    have hcross : ∑ i : Fin n, ⟪v i, agentMean v⟫_ℝ = (n : ℝ) * ‖agentMean v‖ ^ 2 := by
      rw [← sum_inner, hsum_v, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hconst_sum : ∑ _i : Fin n, ‖agentMean v‖ ^ 2 = (n : ℝ) * ‖agentMean v‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hexp : consensusEnergy v =
        (∑ j : Fin n, ‖v j‖ ^ 2) - (n : ℝ) * ‖agentMean v‖ ^ 2 := by
      rw [consensusEnergy_def]
      simp_rw [agentDev_apply, norm_sub_sq_real]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross, hconst_sum]
      ring
    rw [hexp]
    linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖agentMean v‖)]

private lemma nonneg_of_opNorm_sub_centering {n : ℕ} (hn : n ≠ 0)
    {W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖) :
    0 ≤ lam := by
  let u₀ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 ⟨0, Nat.pos_of_ne_zero hn⟩ 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
  have h := hop u₀
  rw [hu₀, mul_one] at h
  exact (norm_nonneg _).trans h

private lemma sum_geom_le_one_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ m ∈ Finset.range k, r ^ m ≤ 1 / (1 - r) := by
  refine (le_div_iff₀ (sub_pos.2 hr1)).2 ?_
  have hmul : (∑ m ∈ Finset.range k, r ^ m) * (1 - r) =
      -((∑ m ∈ Finset.range k, r ^ m) * (r - 1)) := by ring
  rw [hmul, geom_sum_mul]
  linarith [pow_nonneg hr0 k]

/-- One-step square-root consensus energy recurrence along `Optimization.distGradSeq`. -/
theorem sqrt_consensusEnergy_distGradSeq_succ_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (g : Fin n → E → E) (α : ℕ → Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) :
    √(consensusEnergy (distGradSeq W g α x₀ (k + 1))) ≤
      lam * √(consensusEnergy (distGradSeq W g α x₀ k)) +
        √(∑ j : Fin n, (α k j) ^ 2 * ‖g j (distGradSeq W g α x₀ k j)‖ ^ 2) := by
  let xk := distGradSeq W g α x₀ k
  let y : Fin n → E := mixAgents W xk
  let v : Fin n → E := fun j ↦ α k j • g j (xk j)
  have hstep_eq : distGradSeq W g α x₀ (k + 1) = fun j ↦ y j - v j := rfl
  have hdev_eq : ∀ i : Fin n,
      agentDev (distGradSeq W g α x₀ (k + 1)) i = agentDev y i - agentDev v i := by
    intro i
    rw [hstep_eq, agentDev_apply, agentMean_sub, agentDev_apply, agentDev_apply]
    abel
  have htri : √(consensusEnergy (distGradSeq W g α x₀ (k + 1))) ≤
      √(consensusEnergy y) + √(consensusEnergy v) := by
    simp only [consensusEnergy_def]
    simp_rw [hdev_eq]
    exact sqrt_sum_norm_sub_le (agentDev y) (agentDev v)
  have hmix : √(consensusEnergy y) ≤ lam * √(consensusEnergy xk) := by
    by_cases hn : n = 0
    · subst hn
      simp [consensusEnergy_def]
    · have hlam0 : 0 ≤ lam := nonneg_of_opNorm_sub_centering hn hop
      have hce := consensusEnergy_mixAgents_le_of_opNorm hW hop xk
      calc √(consensusEnergy y)
          ≤ √(lam ^ 2 * consensusEnergy xk) := Real.sqrt_le_sqrt hce
        _ = √(lam ^ 2) * √(consensusEnergy xk) := Real.sqrt_mul (sq_nonneg lam) _
        _ = lam * √(consensusEnergy xk) := by rw [Real.sqrt_sq hlam0]
  have hstep : √(consensusEnergy v) ≤
      √(∑ j : Fin n, (α k j) ^ 2 * ‖g j (xk j)‖ ^ 2) := by
    refine Real.sqrt_le_sqrt ((consensusEnergy_le_sum_norm_sq v).trans_eq ?_)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact htri.trans (add_le_add hmix hstep)

/-- Unrolled consensus deviation bound along `Optimization.distGradSeq`: for every `k` and `i`,
`‖agentDev (distGradSeq W g α x₀ k) i‖` is bounded by the initial disagreement decay
`lam ^ k * √(consensusEnergy x₀)` plus the discounted step-gradient norms. -/
theorem norm_agentDev_distGradSeq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (g : Fin n → E → E) (α : ℕ → Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) (i : Fin n) :
    ‖agentDev (distGradSeq W g α x₀ k) i‖ ≤
      lam ^ k * √(consensusEnergy x₀) +
        ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) *
          √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (distGradSeq W g α x₀ m j)‖ ^ 2) := by
  have hsqrt : √(consensusEnergy (distGradSeq W g α x₀ k)) ≤
      lam ^ k * √(consensusEnergy x₀) +
        ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) *
          √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (distGradSeq W g α x₀ m j)‖ ^ 2) := by
    by_cases hn : n = 0
    · subst hn
      simp [consensusEnergy_def]
    · have hlam0 : 0 ≤ lam := nonneg_of_opNorm_sub_centering hn hop
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := sqrt_consensusEnergy_distGradSeq_succ_le hW hop g α x₀ k
        have hmul := mul_le_mul_of_nonneg_left ih hlam0
        have hsum_eq : lam * ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) *
            √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (distGradSeq W g α x₀ m j)‖ ^ 2) =
            ∑ m ∈ Finset.range k, lam ^ (k - m) *
              √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (distGradSeq W g α x₀ m j)‖ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmk : m < k := Finset.mem_range.1 hm
          have hexp : k - m = (k - 1 - m) + 1 := by omega
          rw [← mul_assoc, ← pow_succ', ← hexp]
        rw [mul_add, ← mul_assoc, ← pow_succ', hsum_eq] at hmul
        rw [Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        linarith
  exact (norm_agentDev_le_sqrt_consensusEnergy (distGradSeq W g α x₀ k) i).trans hsqrt

/-- Uniform-stepsize and consensus-initialization Cauchy–Schwarz specialization of
`Optimization.norm_agentDev_distGradSeq_le`. -/
theorem norm_agentDev_distGradSeq_uniform_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (g : Fin n → E → E) (α₀ : ℝ) (xInit : E) (k : ℕ) (i : Fin n) :
    ‖agentDev (distGradSeq W g (fun _ _ ↦ α₀) (fun _ ↦ xInit) k) i‖ ≤
      |α₀| * √(∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m))) *
        √(∑ m ∈ Finset.range k, ∑ j : Fin n,
          ‖g j (distGradSeq W g (fun _ _ ↦ α₀) (fun _ ↦ xInit) m j)‖ ^ 2) := by
  let x := distGradSeq W g (fun _ _ ↦ α₀) (fun _ ↦ xInit)
  have hbase := norm_agentDev_distGradSeq_le hW hop g (fun _ _ ↦ α₀) (fun _ ↦ xInit) k i
  rw [consensusEnergy_const, Real.sqrt_zero, mul_zero, zero_add] at hbase
  have hpull : ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) *
      √(∑ j : Fin n, α₀ ^ 2 * ‖g j (x m j)‖ ^ 2) =
      |α₀| * ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) *
        √(∑ j : Fin n, ‖g j (x m j)‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg α₀), Real.sqrt_sq_eq_abs]
    ring
  rw [hpull] at hbase
  set u : ℕ → ℝ := fun m ↦ lam ^ (k - 1 - m)
  set w : ℕ → ℝ := fun m ↦ √(∑ j : Fin n, ‖g j (x m j)‖ ^ 2)
  have hcs : ∑ m ∈ Finset.range k, u m * w m ≤
      √(∑ m ∈ Finset.range k, (u m) ^ 2) * √(∑ m ∈ Finset.range k, (w m) ^ 2) := by
    by_cases hn : n = 0
    · subst hn
      simp [w]
    · have hlam0 : 0 ≤ lam := nonneg_of_opNorm_sub_centering hn hop
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range k, u m * w m :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (pow_nonneg hlam0 _) (Real.sqrt_nonneg _)
      have hrhs_nn : 0 ≤ √(∑ m ∈ Finset.range k, (u m) ^ 2) *
          √(∑ m ∈ Finset.range k, (w m) ^ 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hsq : (∑ m ∈ Finset.range k, u m * w m) ^ 2 ≤
          (√(∑ m ∈ Finset.range k, (u m) ^ 2) * √(∑ m ∈ Finset.range k, (w m) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) u w
      exact (sq_le_sq₀ hsum_nn hrhs_nn).1 hsq
  have hu2 : ∑ m ∈ Finset.range k, (u m) ^ 2 =
      ∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [u]
    rw [← pow_mul, mul_comm]
  have hw2 : ∑ m ∈ Finset.range k, (w m) ^ 2 =
      ∑ m ∈ Finset.range k, ∑ j : Fin n, ‖g j (x m j)‖ ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hu2, hw2] at hcs
  calc ‖agentDev (x k) i‖
      ≤ |α₀| * ∑ m ∈ Finset.range k, u m * w m := hbase
    _ ≤ |α₀| * (√(∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m))) *
          √(∑ m ∈ Finset.range k, ∑ j : Fin n, ‖g j (x m j)‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (abs_nonneg α₀)
    _ = |α₀| * √(∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m))) *
          √(∑ m ∈ Finset.range k, ∑ j : Fin n, ‖g j (x m j)‖ ^ 2) := by ring

/-- Geometric series tail bound `∑ m ∈ range k, lam ^ (2 * (k - 1 - m)) ≤ 1 / (1 - lam ^ 2)`
for `0 ≤ lam < 1`. -/
theorem sum_geom_sq_le_one_div_one_sub_sq {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (k : ℕ) :
    (∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m))) ≤ 1 / (1 - lam ^ 2) := by
  have hsq_lt : lam ^ 2 < 1 := by nlinarith
  have hpow : (fun m ↦ lam ^ (2 * (k - 1 - m))) = fun m ↦ (lam ^ 2) ^ (k - 1 - m) := by
    ext m
    rw [pow_mul]
  rw [hpow, Finset.sum_range_reflect (fun r ↦ (lam ^ 2) ^ r) k]
  exact sum_geom_le_one_div (sq_nonneg lam) hsq_lt k

/-- Square-root geometric tail bound
`√(∑ m ∈ range k, lam ^ (2 * (k - 1 - m))) ≤ 1 / √(1 - lam ^ 2)` for `0 ≤ lam < 1`. -/
theorem sqrt_sum_geom_sq_le_one_div_sqrt_one_sub_sq {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (k : ℕ) :
    √(∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m))) ≤ 1 / √(1 - lam ^ 2) := by
  have h := Real.sqrt_le_sqrt (sum_geom_sq_le_one_div_one_sub_sq hlam0 hlam1 k)
  simpa only [Real.sqrt_div zero_le_one, Real.sqrt_one] using h

/-- Cumulative `(k + 1)`-term Euclidean step bound: if `|a m| ≤ 1 / μ` for all `m`, then
`√(∑ m ∈ Finset.range (k + 1), (a m) ^ 2) ≤ √(k + 1) / μ`. -/
theorem sqrt_sum_range_sq_le_div {a : ℕ → ℝ} {μ : ℝ} (k : ℕ)
    (ha : ∀ m, |a m| ≤ 1 / μ) :
    √(∑ m ∈ Finset.range (k + 1), (a m) ^ 2) ≤ √(k + 1) / μ := by
  have hinv_nn : 0 ≤ 1 / μ := (abs_nonneg (a 0)).trans (ha 0)
  have hμ_inv : 0 ≤ μ⁻¹ := by simpa only [one_div] using hinv_nn
  have hrhs_nn : 0 ≤ √(k + 1) / μ := by
    rw [div_eq_mul_inv]
    exact mul_nonneg (Real.sqrt_nonneg _) hμ_inv
  have hsum : ∑ m ∈ Finset.range (k + 1), (a m) ^ 2 ≤ (√(k + 1) / μ) ^ 2 := by
    calc ∑ m ∈ Finset.range (k + 1), (a m) ^ 2
        ≤ ∑ _m ∈ Finset.range (k + 1), (1 / μ) ^ 2 := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hinv_nn).2 (ha m)
      _ = ((k + 1 : ℕ) : ℝ) * (1 / μ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (√(k + 1) / μ) ^ 2 := by
          rw [div_pow, div_pow, one_pow, mul_one_div, Nat.cast_add, Nat.cast_one]
          exact congrArg (· / μ ^ 2) (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)).symm
  simpa only [Real.sqrt_sq hrhs_nn] using Real.sqrt_le_sqrt hsum

end DistributedIteration

/-! ### Average-Iterate Descent and Neighborhood Q-Linear Convergence -/

section NeighborhoodConvergence

private lemma hasLipschitzGrad_avg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : n ≠ 0) {L : ℝ} (hL : 0 < L) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hgrad : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i)) :
    HasLipschitzGrad L (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z)
      (fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g i z) := by
  refine ⟨hL.le, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have hsum0 : HasFDerivAt (∑ i ∈ (Finset.univ : Finset (Fin n)), f i)
        (∑ i ∈ (Finset.univ : Finset (Fin n)), innerSL ℝ (g i z)) z :=
      HasFDerivAt.sum fun i _ ↦ (hgrad i).hasFDerivAt z
    have hsum : HasFDerivAt (fun w ↦ ∑ i : Fin n, f i w)
        (∑ i : Fin n, innerSL ℝ (g i z)) z := by
      simpa only [Finset.sum_fn] using hsum0
    have hmul := hsum.const_mul ((n : ℝ)⁻¹)
    refine hmul.congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply, Finset.mul_sum]
  · have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnR.le)]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (g i x - g i y)‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hnR.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, L * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ (hgrad i).lipschitz x y) (inv_nonneg.2 hnR.le)
      _ = L * ‖x - y‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnR.ne']

/-- One-step average-iterate contraction inequality for `Optimization.distGradSeq` under
strong convexity of the global average objective and `L`-smoothness of local objectives, up to
consensus deviation and step-size heterogeneity residuals. -/
theorem norm_agentMean_distGradSeq_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : StrongConvexOn Set.univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hgrad : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i))
    {xStar : E} (hmin : IsMinOn (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) Set.univ xStar)
    {α : ℕ → Fin n → ℝ} {k : ℕ}
    (hα0 : 0 ≤ agentMean (α k)) (hαU : agentMean (α k) ≤ 2 / (μ + L))
    (x₀ : Fin n → E) :
    ‖agentMean (distGradSeq W g α x₀ (k + 1)) - xStar‖ ≤
      (1 - μ * agentMean (α k) +
        L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - agentMean (α k)|)) *
        ‖agentMean (distGradSeq W g α x₀ k) - xStar‖ +
      L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i| * ‖agentDev (distGradSeq W g α x₀ k) i‖) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - agentMean (α k)| * ‖g i xStar‖ := by
  let x := distGradSeq W g α x₀
  let xBar := agentMean (x k)
  let αBar := agentMean (α k)
  let nInv : ℝ := (n : ℝ)⁻¹
  have hnInv : 0 ≤ nInv := inv_nonneg.2 (Nat.cast_nonneg n)
  let fAvg : E → ℝ := fun z ↦ nInv * ∑ i : Fin n, f i z
  let gAvg : E → E := fun z ↦ nInv • ∑ i : Fin n, g i z
  have hgradAvg : HasLipschitzGrad L fAvg gAvg := hasLipschitzGrad_avg hn hL hgrad
  have hgStar : gAvg xStar = 0 := hgradAvg.grad_eq_zero_of_isMin hmin
  have hgradStep : ‖xBar - αBar • gAvg xBar - xStar‖ ≤ (1 - μ * αBar) * ‖xBar - xStar‖ := by
    by_cases hsub : Subsingleton E
    · rw [Subsingleton.elim (xBar - αBar • gAvg xBar - xStar) 0,
        Subsingleton.elim (xBar - xStar) 0, norm_zero, mul_zero]
    · have : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
      have hcon := norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
        hμ hL hf hgradAvg hα0 hαU xBar xStar
      simpa only [hgStar, smul_zero, sub_zero] using hcon
  have hsplit : agentMean (x (k + 1)) - xStar =
      (xBar - αBar • gAvg xBar - xStar) +
      nInv • ∑ i : Fin n, α k i • (g i xBar - g i (x k i)) +
      nInv • ∑ i : Fin n, (αBar - α k i) • (g i xBar - g i xStar) +
      nInv • ∑ i : Fin n, (αBar - α k i) • g i xStar := by
    dsimp only [x, xBar, αBar, nInv, gAvg]
    rw [agentMean_distGradSeq_succ hW]
    have hsum_id : (∑ i : Fin n, α k i • g i (distGradSeq W g α x₀ k i)) =
        (∑ i : Fin n, agentMean (α k) • g i (agentMean (distGradSeq W g α x₀ k))) -
        (∑ i : Fin n, α k i • (g i (agentMean (distGradSeq W g α x₀ k)) -
          g i (distGradSeq W g α x₀ k i))) -
        (∑ i : Fin n, (agentMean (α k) - α k i) •
          (g i (agentMean (distGradSeq W g α x₀ k)) - g i xStar)) -
        (∑ i : Fin n, (agentMean (α k) - α k i) • g i xStar) := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [smul_sub, sub_smul]
      abel
    rw [hsum_id]
    simp only [smul_sub, ← Finset.smul_sum, smul_comm (agentMean (α k)) ((n : ℝ)⁻¹)]
    abel
  have hterm2 : ‖nInv • ∑ i : Fin n, α k i • (g i xBar - g i (x k i))‖ ≤
      L * (nInv * ∑ i : Fin n, |α k i| * ‖agentDev (x k) i‖) := by
    rw [norm_smul, Real.norm_of_nonneg hnInv]
    calc nInv * ‖∑ i : Fin n, α k i • (g i xBar - g i (x k i))‖
        ≤ nInv * ∑ i : Fin n, ‖α k i • (g i xBar - g i (x k i))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hnInv
      _ ≤ nInv * ∑ i : Fin n, |α k i| * (L * ‖agentDev (x k) i‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hnInv
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa only [agentDev_apply, norm_sub_rev] using (hgrad i).lipschitz xBar (x k i)
      _ = L * (nInv * ∑ i : Fin n, |α k i| * ‖agentDev (x k) i‖) := by
          simp_rw [← mul_assoc, mul_comm _ L, mul_assoc, ← Finset.mul_sum]
          ring
  have hterm3 : ‖nInv • ∑ i : Fin n, (αBar - α k i) • (g i xBar - g i xStar)‖ ≤
      (L * (nInv * ∑ i : Fin n, |α k i - αBar|)) * ‖xBar - xStar‖ := by
    rw [norm_smul, Real.norm_of_nonneg hnInv]
    calc nInv * ‖∑ i : Fin n, (αBar - α k i) • (g i xBar - g i xStar)‖
        ≤ nInv * ∑ i : Fin n, ‖(αBar - α k i) • (g i xBar - g i xStar)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hnInv
      _ ≤ nInv * ∑ i : Fin n, |α k i - αBar| * (L * ‖xBar - xStar‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hnInv
          rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left ((hgrad i).lipschitz xBar xStar) (abs_nonneg _)
      _ = (L * (nInv * ∑ i : Fin n, |α k i - αBar|)) * ‖xBar - xStar‖ := by
          rw [← Finset.sum_mul]
          ring
  have hterm4 : ‖nInv • ∑ i : Fin n, (αBar - α k i) • g i xStar‖ ≤
      nInv * ∑ i : Fin n, |α k i - αBar| * ‖g i xStar‖ := by
    rw [norm_smul, Real.norm_of_nonneg hnInv]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) hnInv
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
  have htri : ‖agentMean (x (k + 1)) - xStar‖ ≤
      ‖xBar - αBar • gAvg xBar - xStar‖ +
      ‖nInv • ∑ i : Fin n, α k i • (g i xBar - g i (x k i))‖ +
      ‖nInv • ∑ i : Fin n, (αBar - α k i) • (g i xBar - g i xStar)‖ +
      ‖nInv • ∑ i : Fin n, (αBar - α k i) • g i xStar‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  linarith

/-- Inhomogeneous geometric recurrence bound: if `u (k + 1) ≤ ρ * u k + ε` for all `k` with
`0 ≤ ρ < 1` and `0 ≤ ε`, then `u k ≤ ρ ^ k * u 0 + ε / (1 - ρ)` for all `k`. -/
theorem geom_inhomog_recurrence_le {u : ℕ → ℝ} {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 ≤ ε)
    (hu : ∀ k, u (k + 1) ≤ ρ * u k + ε) (k : ℕ) :
    u k ≤ ρ ^ k * u 0 + ε / (1 - ρ) := by
  have hsum : u k ≤ ρ ^ k * u 0 + ε * ∑ m ∈ Finset.range k, ρ ^ m := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul_sum : ρ * (ε * ∑ m ∈ Finset.range k, ρ ^ m) =
          ε * ∑ m ∈ Finset.range k, ρ * ρ ^ m := by
        simp_rw [Finset.mul_sum, mul_left_comm ρ ε]
      have hshift : (∑ m ∈ Finset.range k, ρ * ρ ^ m) + 1 = ∑ m ∈ Finset.range (k + 1), ρ ^ m := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, pow_succ', add_comm]
      calc u (k + 1)
          ≤ ρ * u k + ε := hu k
        _ ≤ ρ * (ρ ^ k * u 0 + ε * ∑ m ∈ Finset.range k, ρ ^ m) + ε := by gcongr
        _ = ρ ^ (k + 1) * u 0 + ε * ((∑ m ∈ Finset.range k, ρ * ρ ^ m) + 1) := by
            rw [mul_add, ← mul_assoc, ← pow_succ', hmul_sum]
            ring
        _ = ρ ^ (k + 1) * u 0 + ε * ∑ m ∈ Finset.range (k + 1), ρ ^ m := by rw [hshift]
  have hgeom : ∑ m ∈ Finset.range k, ρ ^ m ≤ 1 / (1 - ρ) := sum_geom_le_one_div hρ0 hρ1 k
  calc u k
      ≤ ρ ^ k * u 0 + ε * ∑ m ∈ Finset.range k, ρ ^ m := hsum
    _ ≤ ρ ^ k * u 0 + ε * (1 / (1 - ρ)) := by gcongr
    _ = ρ ^ k * u 0 + ε / (1 - ρ) := by rw [mul_one_div]

private lemma agentMean_mem_Icc {n : ℕ} (hn : n ≠ 0) {α : Fin n → ℝ} {a b : ℝ}
    (hα : ∀ i, a ≤ α i ∧ α i ≤ b) :
    a ≤ agentMean α ∧ agentMean α ≤ b := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  simp only [agentMean_def, smul_eq_mul]
  constructor
  · calc a = (n : ℝ)⁻¹ * ∑ _i : Fin n, a := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnR.ne']
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, α i :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hα i).1) (inv_nonneg.2 hnR.le)
  · calc (n : ℝ)⁻¹ * ∑ i : Fin n, α i
        ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, b :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hα i).2) (inv_nonneg.2 hnR.le)
      _ = b := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hnR.ne']

/-- Local and average Q-linear convergence of `Optimization.distGradSeq` to an explicit
neighborhood of the global minimizer `xStar`, combining the triangle inequality
`‖x k i - xStar‖ ≤ ‖agentDev (x k) i‖ + ‖agentMean (x k) - xStar‖`, unrolled consensus
decay, and inhomogeneous geometric contraction of the average iterate, with exact Q-linear
convergence `‖x k i - xStar‖ ≤ ρ ^ k * ‖agentMean x₀ - xStar‖` when the consensus and
step-heterogeneity errors vanish. -/
theorem distGradSeq_neighborhood_convergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (hlam : lam < 1) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : StrongConvexOn Set.univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hgrad : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i))
    {xStar : E} (hmin : IsMinOn (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) Set.univ xStar)
    {α : ℕ → Fin n → ℝ} {αMin αMax : ℝ}
    (hαMin : 0 ≤ αMin) (hαMinMax : αMin ≤ αMax) (hαMax : αMax ≤ 2 / (μ + L))
    (hα : ∀ k i, αMin ≤ α k i ∧ α k i ≤ αMax)
    (hρ : 1 - μ * αMin + L * (αMax - αMin) < 1)
    {G : ℝ} (hG : 0 ≤ G)
    (x₀ : Fin n → E) (hg : ∀ k j, ‖g j (distGradSeq W g α x₀ k j)‖ ≤ G) :
    let ρ := max (1 - μ * αMin + L * (αMax - αMin)) 0
    let δCons := √(consensusEnergy x₀) + √n * αMax * G / (1 - lam)
    let ε := L * αMax * δCons + (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖)
    (0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ ε) ∧
    (∀ k i, ‖distGradSeq W g α x₀ k i - xStar‖ ≤
      ‖agentDev (distGradSeq W g α x₀ k) i‖ + ‖agentMean (distGradSeq W g α x₀ k) - xStar‖) ∧
    (∀ k i, ‖distGradSeq W g α x₀ k i - xStar‖ ≤
      lam ^ k * √(consensusEnergy x₀) + √n * αMax * G / (1 - lam) +
        ρ ^ k * ‖agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (consensusEnergy x₀ = 0 → G = 0 →
      (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖) = 0 →
      ε = 0 ∧ ∀ k i, ‖distGradSeq W g α x₀ k i - xStar‖ ≤ ρ ^ k * ‖agentMean x₀ - xStar‖) := by
  intro ρ δCons ε
  have hlam0 : 0 ≤ lam := nonneg_of_opNorm_sub_centering hn hop
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam
  have hαMax0 : 0 ≤ αMax := hαMin.trans hαMinMax
  have hδCons0 : 0 ≤ δCons := by positivity
  have hε0 : 0 ≤ ε := by
    have hhet : 0 ≤ (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖) :=
      mul_nonneg (sub_nonneg.2 hαMinMax)
        (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    exact add_nonneg (mul_nonneg (mul_nonneg hL.le hαMax0) hδCons0) hhet
  have hρ0 : 0 ≤ ρ := le_max_right _ 0
  have hρ1 : ρ < 1 := max_lt hρ zero_lt_one
  have hcons_k : ∀ k i, ‖agentDev (distGradSeq W g α x₀ k) i‖ ≤
      lam ^ k * √(consensusEnergy x₀) + √n * αMax * G / (1 - lam) := by
    intro k i
    have hdev := norm_agentDev_distGradSeq_le hW hop g α x₀ k i
    have hterm_le : ∀ m : ℕ,
        √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (distGradSeq W g α x₀ m j)‖ ^ 2) ≤
          √n * αMax * G := by
      intro m
      have hsq_le : ∑ j : Fin n, (α m j) ^ 2 * ‖g j (distGradSeq W g α x₀ m j)‖ ^ 2 ≤
          (√n * αMax * G) ^ 2 := by
        calc ∑ j : Fin n, (α m j) ^ 2 * ‖g j (distGradSeq W g α x₀ m j)‖ ^ 2
            ≤ ∑ _j : Fin n, αMax ^ 2 * G ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact mul_le_mul (pow_le_pow_left₀ (hαMin.trans (hα m j).1) (hα m j).2 2)
                (pow_le_pow_left₀ (norm_nonneg _) (hg m j) 2) (sq_nonneg _) (sq_nonneg _)
          _ = (n : ℝ) * (αMax ^ 2 * G ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = (√n * αMax * G) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
              ring
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ √n * αMax * G)] using
        Real.sqrt_le_sqrt hsq_le
    have hsum_term : ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) *
        √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (distGradSeq W g α x₀ m j)‖ ^ 2) ≤
        √n * αMax * G / (1 - lam) := by
      calc ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) *
            √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (distGradSeq W g α x₀ m j)‖ ^ 2)
          ≤ ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) * (√n * αMax * G) :=
            Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonneg_left (hterm_le m) (pow_nonneg hlam0 _)
        _ = (∑ m ∈ Finset.range k, lam ^ (k - 1 - m)) * (√n * αMax * G) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / (1 - lam)) * (√n * αMax * G) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Finset.sum_range_reflect (fun r ↦ lam ^ r) k]
            exact sum_geom_le_one_div hlam0 hlam k
        _ = √n * αMax * G / (1 - lam) := by rw [one_div_mul_eq_div]
    linarith
  have hcons_le_δ : ∀ k i, ‖agentDev (distGradSeq W g α x₀ k) i‖ ≤ δCons := by
    intro k i
    have h1 := hcons_k k i
    have hinit : lam ^ k * √(consensusEnergy x₀) ≤ √(consensusEnergy x₀) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (pow_le_one₀ hlam0 hlam.le) (Real.sqrt_nonneg _)
    linarith
  have htri : ∀ k i, ‖distGradSeq W g α x₀ k i - xStar‖ ≤
      ‖agentDev (distGradSeq W g α x₀ k) i‖ + ‖agentMean (distGradSeq W g α x₀ k) - xStar‖ := by
    intro k i
    rw [show distGradSeq W g α x₀ k i - xStar =
      agentDev (distGradSeq W g α x₀ k) i + (agentMean (distGradSeq W g α x₀ k) - xStar) by
      rw [agentDev_apply]; abel]
    exact norm_add_le _ _
  have hmean_step : ∀ k, ‖agentMean (distGradSeq W g α x₀ (k + 1)) - xStar‖ ≤
      ρ * ‖agentMean (distGradSeq W g α x₀ k) - xStar‖ + ε := by
    intro k
    have hmean_α := agentMean_mem_Icc hn (hα k)
    have hstep := norm_agentMean_distGradSeq_sub_le hn hW hμ hL hf hgrad hmin
      (hαMin.trans hmean_α.1) (hmean_α.2.trans hαMax) x₀
    have hspread : ∀ i : Fin n, |α k i - agentMean (α k)| ≤ αMax - αMin := fun i ↦
      abs_sub_le_iff.2 ⟨by linarith [(hα k i).2, hmean_α.1], by linarith [(hα k i).1, hmean_α.2]⟩
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hcoeff : 1 - μ * agentMean (α k) +
        L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - agentMean (α k)|) ≤ ρ := by
      have hsum_sp : (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - agentMean (α k)| ≤ αMax - αMin := by
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - agentMean (α k)|
            ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (αMax - αMin) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ ↦ hspread i) (inv_nonneg.2 hnR.le)
          _ = αMax - αMin := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hnR.ne']
      exact (by nlinarith [hμ.le, hL.le] : 1 - μ * agentMean (α k) +
        L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - agentMean (α k)|) ≤
        1 - μ * αMin + L * (αMax - αMin)).trans (le_max_left _ 0)
    have hres1 : L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i| * ‖agentDev (distGradSeq W g α x₀ k) i‖) ≤
        L * αMax * δCons := by
      have hsum_dev : (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i| * ‖agentDev (distGradSeq W g α x₀ k) i‖ ≤
          αMax * δCons := by
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i| * ‖agentDev (distGradSeq W g α x₀ k) i‖
            ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, αMax * δCons := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
                (inv_nonneg.2 hnR.le)
              exact mul_le_mul (abs_le.2 ⟨by linarith [hαMin, (hα k i).1], (hα k i).2⟩)
                (hcons_le_δ k i) (norm_nonneg _) hαMax0
          _ = αMax * δCons := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hnR.ne']
      linarith [mul_le_mul_of_nonneg_left hsum_dev hL.le]
    have hres2 : (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - agentMean (α k)| * ‖g i xStar‖ ≤
        (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖) := by
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - agentMean (α k)| * ‖g i xStar‖
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (αMax - αMin) * ‖g i xStar‖ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hspread i) (norm_nonneg _))
              (inv_nonneg.2 hnR.le)
        _ = (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖) := by
            rw [← Finset.mul_sum]; ring
    have hmul_c := mul_le_mul_of_nonneg_right hcoeff
      (norm_nonneg (agentMean (distGradSeq W g α x₀ k) - xStar))
    linarith
  have hmean_bound : ∀ k, ‖agentMean (distGradSeq W g α x₀ k) - xStar‖ ≤
      ρ ^ k * ‖agentMean x₀ - xStar‖ + ε / (1 - ρ) :=
    geom_inhomog_recurrence_le hρ0 hρ1 hε0 hmean_step
  refine ⟨⟨hρ0, hρ1, hε0⟩, htri, fun k i ↦ ?_, fun hce0 hG0 hhet0 ↦ ?_⟩
  · have h1 := htri k i; have h2 := hcons_k k i; have h3 := hmean_bound k; linarith
  · have hδ0 : δCons = 0 := by simp [δCons, hce0, hG0]
    have hε_eq : ε = 0 := by simp [ε, hδ0, hhet0]
    refine ⟨hε_eq, fun k i ↦ ?_⟩
    have h1 := htri k i; have h2 := hcons_k k i; have h3 := hmean_bound k
    simp only [hce0, Real.sqrt_zero, mul_zero, hG0, zero_div, add_zero] at h2
    simp only [hε_eq, zero_div, add_zero] at h3
    linarith

/-- On any nontrivial real inner product space, `μ ≤ L` holds automatically, so the contraction
rate `ρ = 1 - μ * αMin + L * (αMax - αMin)` is automatically nonnegative without `max`. -/
theorem distGradSeq_neighborhood_convergence_of_nontrivial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {n : ℕ} (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n), ‖(W - centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (hlam : lam < 1) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : StrongConvexOn Set.univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hgrad : ∀ i : Fin n, HasLipschitzGrad L (f i) (g i))
    {xStar : E} (hmin : IsMinOn (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) Set.univ xStar)
    {α : ℕ → Fin n → ℝ} {αMin αMax : ℝ} (hαMin : 0 ≤ αMin) (hαMinMax : αMin ≤ αMax)
    (hαMax : αMax ≤ 2 / (μ + L)) (hα : ∀ k i, αMin ≤ α k i ∧ α k i ≤ αMax)
    (hρ : 1 - μ * αMin + L * (αMax - αMin) < 1) {G : ℝ} (hG : 0 ≤ G)
    (x₀ : Fin n → E) (hg : ∀ k j, ‖g j (distGradSeq W g α x₀ k j)‖ ≤ G) :
    let ρ := 1 - μ * αMin + L * (αMax - αMin)
    let δCons := √(consensusEnergy x₀) + √n * αMax * G / (1 - lam)
    let ε := L * αMax * δCons + (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖)
    (0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ ε) ∧
    (∀ k i, ‖distGradSeq W g α x₀ k i - xStar‖ ≤
      ‖agentDev (distGradSeq W g α x₀ k) i‖ + ‖agentMean (distGradSeq W g α x₀ k) - xStar‖) ∧
    (∀ k i, ‖distGradSeq W g α x₀ k i - xStar‖ ≤
      lam ^ k * √(consensusEnergy x₀) + √n * αMax * G / (1 - lam) +
        ρ ^ k * ‖agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (consensusEnergy x₀ = 0 → G = 0 →
      (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖) = 0 →
      ε = 0 ∧ ∀ k i, ‖distGradSeq W g α x₀ k i - xStar‖ ≤ ρ ^ k * ‖agentMean x₀ - xStar‖) := by
  have hmM : μ ≤ L := hf.le_of_hasLipschitzGrad (hasLipschitzGrad_avg hn hL hgrad)
  have hsum_pos : 0 < μ + L := add_pos hμ hL
  have hα_mul : αMin * (μ + L) ≤ 2 := (le_div_iff₀ hsum_pos).1 (hαMinMax.trans hαMax)
  have hμα : μ * αMin ≤ 1 := by nlinarith
  have hρ_nonneg : 0 ≤ 1 - μ * αMin + L * (αMax - αMin) := by
    nlinarith [sub_nonneg.2 hαMinMax, hL.le]
  simpa only [max_eq_left hρ_nonneg] using
    distGradSeq_neighborhood_convergence hn hW hop hlam hμ hL hf hgrad hmin
      hαMin hαMinMax hαMax hα hρ hG x₀ hg

/-! ### Non-Vacuity and Step-Size Offset Witnesses -/

private lemma hasLipschitzGrad_half_sub_sq (c : ℝ) :
    HasLipschitzGrad (1 : ℝ) (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - c) ^ 2)
      (fun x : ℝ ↦ x - c) := by
  refine ⟨zero_le_one, fun z ↦ ?_, fun x y ↦ ?_⟩
  · have hz : HasFDerivAt (fun x : ℝ ↦ x - c) (ContinuousLinearMap.id ℝ ℝ) z :=
      (hasFDerivAt_id z).sub_const c
    have hmul := (hz.mul hz).const_mul (1 / 2 : ℝ)
    rw [show (fun y : ℝ ↦ (1 / 2 : ℝ) * ((fun x ↦ x - c) * (fun x ↦ x - c)) y) =
        fun x : ℝ ↦ (1 / 2 : ℝ) * (x - c) ^ 2 by ext x; simp [Pi.mul_apply]; ring] at hmul
    refine hmul.congr_fderiv ?_
    ext
    simp
    ring
  · simp

/-- Two-agent exact consensus and exact Q-linear convergence witness on `ℝ`: with
`W = twoAgentMixMatrix (1 / 2)`, `f_i(x) = (1 / 2) * x ^ 2` (`xStar = 0`), uniform step size
`α = 1 / 2`, and `x₀ = (1, 1)`, consensus energy vanishes identically and every agent converges
Q-linearly to `0` at rate `(1 / 2) ^ k`. -/
theorem distGrad_twoAgent_exact_witness :
    let W := twoAgentMixMatrix (1 / 2 : ℝ)
    let f : Fin 2 → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) * x ^ 2
    let g : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    let α : ℕ → Fin 2 → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
    let x₀ : Fin 2 → ℝ := fun _ ↦ (1 : ℝ)
    W ∈ doublyStochastic ℝ (Fin 2) ∧
    StrongConvexOn Set.univ (1 : ℝ) (fun z : ℝ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) ∧
    (∀ i : Fin 2, HasLipschitzGrad (1 : ℝ) (f i) (g i)) ∧
    IsMinOn (fun z : ℝ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) Set.univ (0 : ℝ) ∧
    (∀ k : ℕ, consensusEnergy (distGradSeq W g α x₀ k) = 0) ∧
    (∀ (k : ℕ) (i : Fin 2), distGradSeq W g α x₀ k i = (1 / 2 : ℝ) ^ k) ∧
    (∀ i : Fin 2, Filter.Tendsto (fun k ↦ distGradSeq W g α x₀ k i) Filter.atTop (nhds 0)) := by
  intro W f g α x₀
  have hW : W ∈ doublyStochastic ℝ (Fin 2) :=
    twoAgentMixMatrix_mem_doublyStochastic (by norm_num) (by norm_num)
  have hf_eq : (fun z : ℝ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) =
      fun z : ℝ ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 := by
    ext z
    simp only [f, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring
  have hf : StrongConvexOn Set.univ (1 : ℝ) (fun z : ℝ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) := by
    rw [hf_eq]
    exact strongConvexOn_half_mul_norm_sq 1
  have hgrad : ∀ i : Fin 2, HasLipschitzGrad (1 : ℝ) (f i) (g i) :=
    fun _ ↦ by simpa [f, g] using hasLipschitzGrad_half_sub_sq 0
  have hmin : IsMinOn (fun z : ℝ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) Set.univ (0 : ℝ) :=
    fun z _ ↦ by
      simp only [Set.mem_ofPred_eq, congr_fun hf_eq 0, congr_fun hf_eq z]
      norm_num
      positivity
  have hseq2 : ∀ k : ℕ,
      distGradSeq W g α x₀ k 0 = (1 / 2 : ℝ) ^ k ∧ distGradSeq W g α x₀ k 1 = (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [x₀]
    | succ k ih =>
      simp only [distGradSeq_succ, distGradStep_apply, mixAgents_apply, twoAgentMixMatrix_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, ih.1, ih.2, W, α, g]
      constructor <;> ring
  have hseq : ∀ (k : ℕ) (i : Fin 2), distGradSeq W g α x₀ k i = (1 / 2 : ℝ) ^ k := fun k i ↦ by
    fin_cases i
    · exact (hseq2 k).1
    · exact (hseq2 k).2
  have hce : ∀ k : ℕ, consensusEnergy (distGradSeq W g α x₀ k) = 0 := fun k ↦ by
    rw [show distGradSeq W g α x₀ k = fun _ ↦ (1 / 2 : ℝ) ^ k from funext (hseq k),
      consensusEnergy_const]
  have htend : ∀ i : Fin 2,
      Filter.Tendsto (fun k ↦ distGradSeq W g α x₀ k i) Filter.atTop (nhds 0) := fun i ↦ by
    simp_rw [fun k ↦ hseq k i]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact ⟨hW, hf, hgrad, hmin, hce, hseq, htend⟩

/-- Non-diminishing step-size neighborhood offset witness on `ℝ`: with heterogeneous local
quadratics `f₀(x) = (1 / 2) * (x - 1) ^ 2` and `f₁(x) = (1 / 2) * (x + 1) ^ 2`, global average
`(1 / 2) * x ^ 2 + 1 / 2` minimized at `xStar = 0`, mixing matrix `twoAgentMixMatrix (1 / 2)`,
and uncoordinated constant step sizes `α₀ = 1 / 2`, `α₁ = 1 / 4` initialized at `(1 / 2, 0)`,
the trajectory stays fixed at `(1 / 2, 0)` with persistent offset `1 / 4` in the network mean
and `1 / 2` in agent `0`. -/
theorem distGrad_nonvanishing_offset_witness :
    let W := twoAgentMixMatrix (1 / 2 : ℝ)
    let f : Fin 2 → ℝ → ℝ := fun i x ↦
      if i = 0 then (1 / 2 : ℝ) * (x - 1) ^ 2 else (1 / 2 : ℝ) * (x + 1) ^ 2
    let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x - 1 else x + 1
    let α : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then (1 / 2 : ℝ) else (1 / 4 : ℝ)
    let x₀ : Fin 2 → ℝ := ![1 / 2, 0]
    W ∈ doublyStochastic ℝ (Fin 2) ∧
    StrongConvexOn Set.univ (1 : ℝ) (fun z : ℝ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) ∧
    (∀ i : Fin 2, HasLipschitzGrad (1 : ℝ) (f i) (g i)) ∧
    IsMinOn (fun z : ℝ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) Set.univ (0 : ℝ) ∧
    (∀ k : ℕ, distGradSeq W g α x₀ k 0 = 1 / 2 ∧ distGradSeq W g α x₀ k 1 = 0) ∧
    (∀ k : ℕ, ‖agentMean (distGradSeq W g α x₀ k) - 0‖ = 1 / 4 ∧
      ‖distGradSeq W g α x₀ k 0 - 0‖ = 1 / 2) ∧
    ¬ Filter.Tendsto (fun k ↦ distGradSeq W g α x₀ k 0) Filter.atTop (nhds 0) ∧
    ¬ Filter.Tendsto (fun k ↦ agentMean (distGradSeq W g α x₀ k)) Filter.atTop (nhds 0) := by
  intro W f g α x₀
  have hW : W ∈ doublyStochastic ℝ (Fin 2) :=
    twoAgentMixMatrix_mem_doublyStochastic (by norm_num) (by norm_num)
  have hf_eq : (fun z : ℝ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) =
      fun z : ℝ ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 1 / 2 := by
    ext z
    simp only [f, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, Real.norm_eq_abs,
      sq_abs]
    ring
  have hf : StrongConvexOn Set.univ (1 : ℝ) (fun z : ℝ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) := by
    rw [hf_eq, strongConvexOn_iff_convex]
    have hconst : (fun z : ℝ ↦ ((1 : ℝ) / 2 * ‖z‖ ^ 2 + 1 / 2) - 1 / 2 * ‖z‖ ^ 2) =
        fun _ : ℝ ↦ (1 / 2 : ℝ) := by ext z; ring
    rw [hconst]
    exact convexOn_const (1 / 2 : ℝ) convex_univ
  have hgrad : ∀ i : Fin 2, HasLipschitzGrad (1 : ℝ) (f i) (g i) := fun i ↦ by
    fin_cases i
    · simpa [f, g] using hasLipschitzGrad_half_sub_sq 1
    · simpa [f, g] using hasLipschitzGrad_half_sub_sq (-1)
  have hmin : IsMinOn (fun z : ℝ ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i z) Set.univ (0 : ℝ) :=
    fun z _ ↦ by
      simp only [Set.mem_ofPred_eq, congr_fun hf_eq 0, congr_fun hf_eq z]; norm_num; positivity
  have hseq : ∀ k : ℕ, distGradSeq W g α x₀ k 0 = 1 / 2 ∧ distGradSeq W g α x₀ k 1 = 0 := by
    intro k
    induction k with
    | zero => norm_num [x₀]
    | succ k ih =>
      simp only [distGradSeq_succ, distGradStep_apply, mixAgents_apply, twoAgentMixMatrix_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, ih.1, ih.2, W, α, g]
      norm_num
  have hnorm : ∀ k : ℕ, ‖agentMean (distGradSeq W g α x₀ k) - 0‖ = 1 / 4 ∧
      ‖distGradSeq W g α x₀ k 0 - 0‖ = 1 / 2 := fun k ↦ by
    refine ⟨?_, ?_⟩
    · simp only [agentMean_def, Fin.sum_univ_two, (hseq k).1, (hseq k).2, smul_eq_mul]; norm_num
    · rw [(hseq k).1]; norm_num
  have hnot0 : ¬ Filter.Tendsto (fun k ↦ distGradSeq W g α x₀ k 0) Filter.atTop (nhds 0) := by
    rw [show (fun k ↦ distGradSeq W g α x₀ k 0) = fun _ ↦ (1 / 2 : ℝ) from
      funext fun k ↦ (hseq k).1, tendsto_const_nhds_iff]; norm_num
  have hnot_mean :
      ¬ Filter.Tendsto (fun k ↦ agentMean (distGradSeq W g α x₀ k)) Filter.atTop (nhds 0) := by
    have hfun : (fun k ↦ agentMean (distGradSeq W g α x₀ k)) = fun _ ↦ (1 / 4 : ℝ) := by
      ext k
      simp only [agentMean_def, Fin.sum_univ_two, (hseq k).1, (hseq k).2, smul_eq_mul]; norm_num
    rw [hfun, tendsto_const_nhds_iff]; norm_num
  exact ⟨hW, hf, hgrad, hmin, hseq, hnorm, hnot0, hnot_mean⟩

end NeighborhoodConvergence

end Optimization
