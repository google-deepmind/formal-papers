module

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

/-!
# Symmetric Doubly Stochastic Consensus Contraction and Metropolis Weights

This module develops disagreement-subspace contraction and step-difference bounds for symmetric
doubly stochastic matrices lifted via Kronecker identity maps `Matrix.kronIdMap` to
`PiLp 2 fun _ : ι ↦ E` over any real inner product space `E`, together with the canonical
Metropolis–Hastings consensus weight matrix on any finite `SimpleGraph` (Xiao & Boyd, *Systems &
Control Letters* 53 (2004), 65–78; Horn & Johnson, *Matrix Analysis*).

## Main declarations

* `Matrix.consensusMean`, `Matrix.consensusMean_def`, `Matrix.consensusMean_apply`,
  `Matrix.consensusMean_kronIdMap`, `Matrix.consensusBroadcast`, `Matrix.consensusBroadcast_def`,
  `Matrix.consensusBroadcast_apply`, `Matrix.norm_consensusBroadcast_sq`,
  `Matrix.consensusEmbed_consensusCoord_eq_consensusBroadcast`,
  `Matrix.consensusMean_consensusBroadcast`, `Matrix.consensusMean_sub_consensusBroadcast`,
  `Matrix.norm_sq_eq_consensusBroadcast_add`, `Matrix.norm_sub_consensusBroadcast_le`,
  `Matrix.kronIdMap_consensusBroadcast`: empirical consensus mean, constant broadcast embedding,
  Pythagorean decomposition, and doubly stochastic invariance on `PiLp 2`.
* `Matrix.secondEigenvalueNorm`, `Matrix.secondEigenvalueNorm_def`,
  `Matrix.secondEigenvalueNorm_nonneg`, `Matrix.abs_eigenvalues₀_le_one_of_doublyStochastic`,
  `Matrix.eigenvalues₀_zero_of_doublyStochastic`, `Matrix.secondEigenvalueNorm_le_one`,
  `Matrix.norm_kronIdMap_sub_consensusBroadcast_sq_le`,
  `Matrix.norm_kronIdMap_sub_consensusBroadcast_le`,
  `Matrix.norm_kronIdMap_sub_consensusBroadcast_sq_le_of_bound`,
  `Matrix.norm_kronIdMap_sub_consensusBroadcast_le_of_bound`,
  `Matrix.norm_kronIdMap_sub_self_sq_le_four`, `Matrix.norm_kronIdMap_sub_self_le_two`:
  disagreement spectral norm, disagreement contraction, and step-difference bounds for
  symmetric doubly stochastic matrices.
* `SimpleGraph.metropolisConsensusMatrix`, `SimpleGraph.metropolisConsensusMatrix_def`,
  `SimpleGraph.metropolisConsensusMatrix_apply_of_adj`,
  `SimpleGraph.metropolisConsensusMatrix_apply_of_not_adj`,
  `SimpleGraph.metropolisConsensusMatrix_apply_self`,
  `SimpleGraph.metropolisConsensusMatrix_apply_of_adj_degree`,
  `SimpleGraph.metropolisConsensusMatrix_apply_self_filter`,
  `SimpleGraph.metropolisConsensusMatrix_apply_self_degree`,
  `SimpleGraph.isSymm_metropolisConsensusMatrix`,
  `SimpleGraph.isHermitian_metropolisConsensusMatrix`,
  `SimpleGraph.metropolisConsensusMatrix_diag_ge`,
  `SimpleGraph.metropolisConsensusMatrix_diag_pos`,
  `SimpleGraph.metropolisConsensusMatrix_nonneg`,
  `SimpleGraph.metropolisConsensusMatrix_pos_iff`,
  `SimpleGraph.metropolisConsensusMatrix_mem_doublyStochastic`:
  Metropolis consensus weight matrix on finite graphs and doubly stochastic structure.
* `SimpleGraph.posDef_one_add_metropolisConsensusMatrix`,
  `SimpleGraph.neg_one_lt_eigenvalues₀_metropolisConsensusMatrix`,
  `SimpleGraph.posSemidef_one_sub_metropolisConsensusMatrix`,
  `SimpleGraph.secondSmallestEigenvalue_one_sub_metropolisConsensusMatrix_pos`,
  `SimpleGraph.secondEigenvalueNorm_metropolisConsensusMatrix_lt_one`,
  `SimpleGraph.metropolisConsensusMatrix_bot`, `SimpleGraph.pathGraphFin3`,
  `SimpleGraph.connected_pathGraphFin3`, `SimpleGraph.secondEigenvalueNorm_pathGraphFin3_pos`,
  `SimpleGraph.secondEigenvalueNorm_pathGraphFin3_lt_one`,
  `SimpleGraph.secondEigenvalueNorm_bot_fin2`: strict positive definiteness of `1 + M`, strict
  disagreement contraction `λ < 1` on connected graphs, and concrete connected/disconnected
  sharpness examples on `Fin 3` and `Fin 2`.

## References

* Peiwen Qiu, Yining Li, Zhuqing Liu, Prashant Khanduri, Jia Liu, et al., *DIAMOND: Taming
  Sample and Communication Complexities in Decentralized Bilevel Optimization*, arXiv:2212.02376
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped InnerProductSpace

/-! ### 1. Consensus Mean, Constant Broadcast, and Pythagorean Decomposition -/

section ConsensusMean

variable {ι E : Type*}

/-- Constant broadcast embedding `z ↦ (z, …, z)` from `E` into `PiLp 2 fun _ : ι ↦ E`. -/
noncomputable def consensusBroadcast (z : E) : PiLp 2 fun _ : ι ↦ E :=
  WithLp.toLp 2 fun _ : ι ↦ z

theorem consensusBroadcast_def :
    consensusBroadcast (ι := ι) (E := E) = fun z ↦ WithLp.toLp 2 fun _ : ι ↦ z := by rfl

@[simp, grind =] theorem consensusBroadcast_apply (z : E) (i : ι) :
    consensusBroadcast (ι := ι) z i = z := by rfl

variable [Fintype ι] [NormedAddCommGroup E]

/-- Squared `L²` norm of a broadcast vector `consensusBroadcast z` equals `card ι * ‖z‖ ^ 2`. -/
theorem norm_consensusBroadcast_sq (z : E) :
    ‖consensusBroadcast (ι := ι) z‖ ^ 2 = Fintype.card ι * ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Finset.sum_const, nsmul_eq_mul]

variable [InnerProductSpace ℝ E]

/-- Empirical consensus mean `(card ι)⁻¹ • ∑ i, x i` of a stacked vector in `PiLp 2 (ι → E)`
(`0` when `ι` is empty). -/
noncomputable def consensusMean (x : PiLp 2 fun _ : ι ↦ E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i

theorem consensusMean_def :
    consensusMean (ι := ι) (E := E) = fun x ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i := by rfl

@[simp, grind =] theorem consensusMean_apply (x : PiLp 2 fun _ : ι ↦ E) :
    consensusMean x = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, x i := by rfl

/-- The normalized consensus projection `consensusEmbed (consensusCoord x)` coincides with the
mean broadcast `consensusBroadcast (consensusMean x)` on every finite index type `ι`. -/
theorem consensusEmbed_consensusCoord_eq_consensusBroadcast (x : PiLp 2 fun _ : ι ↦ E) :
    consensusEmbed (ι := ι) (consensusCoord x) = consensusBroadcast (consensusMean x) := by
  ext i
  have hpos : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  simp only [consensusEmbed_apply, consensusCoord_apply, consensusUnitVec_apply,
    consensusBroadcast_apply, consensusMean_apply, Finset.smul_sum, smul_smul,
    ← mul_inv, Real.mul_self_sqrt hpos]

/-- On a nonempty finite index type, the consensus mean of a broadcast vector recovers `z`. -/
theorem consensusMean_consensusBroadcast [Nonempty ι] (z : E) :
    consensusMean (consensusBroadcast (ι := ι) z) = z := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [consensusMean_apply]
  simp only [consensusBroadcast_apply, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]

private lemma sum_sub_consensusMean [Nonempty ι] (x : PiLp 2 fun _ : ι ↦ E) :
    ∑ i : ι, (x i - consensusMean x) = 0 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [consensusMean_apply, smul_smul, mul_inv_cancel₀ hne, one_smul, sub_self]

/-- Centering a stacked vector by its broadcast consensus mean yields zero consensus mean. -/
theorem consensusMean_sub_consensusBroadcast (x : PiLp 2 fun _ : ι ↦ E) :
    consensusMean (x - consensusBroadcast (consensusMean x)) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp
  | inr _ =>
    rw [consensusMean_apply]
    simp only [PiLp.sub_apply, consensusBroadcast_apply, sum_sub_consensusMean, smul_zero]

/-- Orthogonal Pythagorean decomposition of `‖x‖ ^ 2` into squared disagreement norm plus
`card ι * ‖consensusMean x‖ ^ 2`. -/
theorem norm_sq_eq_consensusBroadcast_add (x : PiLp 2 fun _ : ι ↦ E) :
    ‖x‖ ^ 2 = ‖x - consensusBroadcast (consensusMean x)‖ ^ 2 +
      Fintype.card ι * ‖consensusMean x‖ ^ 2 := by
  set μ : E := consensusMean x
  have horth : ⟪x - consensusBroadcast μ, consensusBroadcast μ⟫_ℝ = 0 := by
    cases isEmpty_or_nonempty ι with
    | inl _ => simp [PiLp.inner_apply]
    | inr _ =>
      rw [PiLp.inner_apply]
      have h0 : ⟪∑ i : ι, (x i - μ), μ⟫_ℝ = 0 := by
        rw [sum_sub_consensusMean x, inner_zero_left]
      rw [sum_inner] at h0
      simpa [μ, PiLp.sub_apply] using h0
  calc ‖x‖ ^ 2
      = ‖(x - consensusBroadcast μ) + consensusBroadcast μ‖ ^ 2 := by rw [sub_add_cancel]
    _ = ‖x - consensusBroadcast μ‖ ^ 2 + 2 * ⟪x - consensusBroadcast μ, consensusBroadcast μ⟫_ℝ +
          ‖consensusBroadcast μ‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖x - consensusBroadcast μ‖ ^ 2 + Fintype.card ι * ‖μ‖ ^ 2 := by
          rw [horth, mul_zero, add_zero, norm_consensusBroadcast_sq]

/-- Subtracting the broadcast consensus mean is non-expansive in `PiLp 2`. -/
theorem norm_sub_consensusBroadcast_le (x : PiLp 2 fun _ : ι ↦ E) :
    ‖x - consensusBroadcast (consensusMean x)‖ ≤ ‖x‖ := by
  have hnn : 0 ≤ (Fintype.card ι : ℝ) * ‖consensusMean x‖ ^ 2 := by positivity
  have hsq : ‖x - consensusBroadcast (consensusMean x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [norm_sq_eq_consensusBroadcast_add x]
  exact le_of_sq_le_sq hsq (norm_nonneg x)

/-- Every doubly stochastic Kronecker-lifted step preserves the consensus mean. -/
theorem consensusMean_kronIdMap {M : Matrix ι ι ℝ} [DecidableEq ι]
    (hM : M ∈ doublyStochastic ℝ ι) (x : PiLp 2 fun _ : ι ↦ E) :
    consensusMean (kronIdMap M x) = consensusMean x := by
  simp only [consensusMean_apply, kronIdMap_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hM j, one_smul]

/-- Every doubly stochastic Kronecker-lifted operator fixes constant broadcast vectors. -/
theorem kronIdMap_consensusBroadcast [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M ∈ doublyStochastic ℝ ι) (z : E) :
    kronIdMap M (consensusBroadcast z) = consensusBroadcast z := by
  ext i
  simp [kronIdMap_apply, ← Finset.sum_smul, sum_row_of_mem_doublyStochastic hM i]

end ConsensusMean

/-! ### 2. Disagreement Spectral Norm and Contraction for Symmetric Doubly Stochastic Matrices -/

section DoublyStochasticSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral norm `max |λ₂(M)| |λ_n(M)|` of a Hermitian real matrix `M` restricted to the
orthogonal complement of its top eigenvalue `λ₁(M) = eigenvalues₀ 0` when `2 ≤ card ι`. -/
noncomputable def secondEigenvalueNorm {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) : ℝ :=
  max |hM.eigenvalues₀ ⟨1, by omega⟩| |hM.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩|

theorem secondEigenvalueNorm_def {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) :
    secondEigenvalueNorm hM hcard =
      max |hM.eigenvalues₀ ⟨1, by omega⟩|
        |hM.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩| := by rfl

/-- `Matrix.secondEigenvalueNorm` is always nonnegative. -/
theorem secondEigenvalueNorm_nonneg {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) : 0 ≤ secondEigenvalueNorm hM hcard :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- Every eigenvalue of a symmetric doubly stochastic matrix lies in `[-1, 1]`. -/
theorem abs_eigenvalues₀_le_one_of_doublyStochastic {M : Matrix ι ι ℝ}
    (hds : M ∈ doublyStochastic ℝ ι) (hM : M.IsHermitian) (k : Fin (Fintype.card ι)) :
    |hM.eigenvalues₀ k| ≤ 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt k.isLt)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have heig : hM.eigenvalues (e k) = hM.eigenvalues₀ k := by simp [e, IsHermitian.eigenvalues]
  rw [← heig]
  let v : ι → ℝ := ⇑(hM.eigenvectorBasis (e k))
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|) Finset.univ_nonempty
  have hv_norm : ‖hM.eigenvectorBasis (e k)‖ = 1 := hM.eigenvectorBasis.orthonormal.1 (e k)
  have hv_pos : 0 < |v i₀| := by
    by_contra hle; push Not at hle
    have hv0 : hM.eigenvectorBasis (e k) = 0 := by
      ext i; exact abs_nonpos_iff.mp ((hi₀ i (Finset.mem_univ i)).trans hle)
    simp [hv0] at hv_norm
  have hmv : (M *ᵥ v) i₀ = hM.eigenvalues (e k) * v i₀ := by
    simpa [v] using congrFun (hM.mulVec_eigenvectorBasis (e k)) i₀
  have hbound : |hM.eigenvalues (e k)| * |v i₀| ≤ 1 * |v i₀| :=
    calc |hM.eigenvalues (e k)| * |v i₀|
        = |hM.eigenvalues (e k) * v i₀| := (abs_mul _ _).symm
      _ = |∑ j, M i₀ j * v j| := by rw [← hmv]; rfl
      _ ≤ ∑ j, |M i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, M i₀ j * |v j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (nonneg_of_mem_doublyStochastic hds)]
      _ ≤ ∑ j, M i₀ j * |v i₀| := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j))
            (nonneg_of_mem_doublyStochastic hds)
      _ = (∑ j, M i₀ j) * |v i₀| := (Finset.sum_mul _ _ _).symm
      _ = 1 * |v i₀| := by rw [sum_row_of_mem_doublyStochastic hds i₀]
  exact le_of_mul_le_mul_right hbound hv_pos

private lemma dotProduct_self_eq_sum_star_unitary {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (y : ι → ℝ) :
    y ⬝ᵥ y = ∑ i, ((star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) i) ^ 2 := by
  have hUs : (star (hM.eigenvectorUnitary : Matrix ι ι ℝ))ᵀ = hM.eigenvectorUnitary := by
    simp [Matrix.star_eq_conjTranspose]
  have h1 : (star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
      (star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hUs, mulVec_mulVec, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, one_mulVec]
  simpa [dotProduct, sq] using h1.symm

private lemma dotProduct_mulVec_eq_sum_star_unitary {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (y : ι → ℝ) :
    y ⬝ᵥ (M *ᵥ y) =
      ∑ i, hM.eigenvalues i * ((star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) i) ^ 2 := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hspec : M = U * diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hUs : Uᵀ = star U := by simp [Matrix.star_eq_conjTranspose]
  conv_lhs => rw [hspec]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    hUs]
  simp [U, dotProduct, mulVec_diagonal, sq, mul_left_comm]

private lemma mulVec_consensusUnitVec {M : Matrix ι ι ℝ} (hds : M ∈ doublyStochastic ℝ ι) :
    M *ᵥ consensusUnitVec ι = consensusUnitVec ι := by
  ext i
  simp only [mulVec, dotProduct, consensusUnitVec_apply, ← Finset.sum_mul,
    sum_row_of_mem_doublyStochastic hds i, one_mul]

/-- On a nonempty finite index type, the largest eigenvalue `eigenvalues₀ 0` of a symmetric
doubly stochastic matrix equals `1`. -/
theorem eigenvalues₀_zero_of_doublyStochastic [Nonempty ι] {M : Matrix ι ι ℝ}
    (hds : M ∈ doublyStochastic ℝ ι) (hM : M.IsHermitian) :
    hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
  refine le_antisymm
    ((le_abs_self _).trans (abs_eigenvalues₀_le_one_of_doublyStochastic hds hM _)) ?_
  let r := consensusUnitVec ι
  have hMr : M *ᵥ r = r := mulVec_consensusUnitVec hds
  have hrr : r ⬝ᵥ r = 1 := consensusUnitVec_dotProduct_self
  have h1 : (1 : ℝ) =
      ∑ i, hM.eigenvalues i * ((star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ r) i) ^ 2 := by
    rw [← dotProduct_mulVec_eq_sum_star_unitary hM r, hMr, hrr]
  have h2 : ∑ i, hM.eigenvalues i * ((star (hM.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ r) i) ^ 2 ≤
      hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (r ⬝ᵥ r) := by
    rw [dotProduct_self_eq_sum_star_unitary hM r, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone (Fin.zero_le _)) (sq_nonneg _)
  rw [hrr, mul_one] at h2
  linarith

/-- The disagreement spectral norm of a symmetric doubly stochastic matrix is at most `1`. -/
theorem secondEigenvalueNorm_le_one {M : Matrix ι ι ℝ} (hds : M ∈ doublyStochastic ℝ ι)
    (hM : M.IsHermitian) (hcard : 2 ≤ Fintype.card ι) :
    secondEigenvalueNorm hM hcard ≤ 1 :=
  max_le (abs_eigenvalues₀_le_one_of_doublyStochastic hds hM _)
    (abs_eigenvalues₀_le_one_of_doublyStochastic hds hM _)

private lemma abs_eigenvalues₀_le_secondEigenvalueNorm {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι) {k : Fin (Fintype.card ι)} (hk : k ≠ ⟨0, by omega⟩) :
    |hM.eigenvalues₀ k| ≤ secondEigenvalueNorm hM hcard := by
  have hk1 : (⟨1, by omega⟩ : Fin (Fintype.card ι)) ≤ k :=
    Fin.le_def.mpr (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hk))
  have hkn : k ≤ (⟨Fintype.card ι - 1, by omega⟩ : Fin (Fintype.card ι)) :=
    Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt)
  have hhi := hM.eigenvalues₀_antitone hk1
  have hlo := hM.eigenvalues₀_antitone hkn
  rw [secondEigenvalueNorm_def, abs_le]
  refine ⟨?_, ?_⟩
  · linarith [neg_abs_le (hM.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩),
      le_max_right |hM.eigenvalues₀ ⟨1, by omega⟩|
        |hM.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩|]
  · linarith [le_abs_self (hM.eigenvalues₀ ⟨1, by omega⟩),
      le_max_left |hM.eigenvalues₀ ⟨1, by omega⟩|
        |hM.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩|]

private lemma mulVec_dotProduct_le_secondEigenvalueNorm_sq {M : Matrix ι ι ℝ}
    (hds : M ∈ doublyStochastic ℝ ι) (hM : M.IsHermitian) (hcard : 2 ≤ Fintype.card ι)
    {u : ι → ℝ} (hu : ∑ i, u i = 0) :
    (M *ᵥ u) ⬝ᵥ (M *ᵥ u) ≤ secondEigenvalueNorm hM hcard ^ 2 * (u ⬝ᵥ u) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : M = U * diagonal hM.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hMM : Mᵀ * M = U * diagonal (fun i ↦ (hM.eigenvalues i) ^ 2) * star U := by
    rw [hM.isSymm]; conv_lhs => rw [hspec]
    calc (U * diagonal hM.eigenvalues * star U) * (U * diagonal hM.eigenvalues * star U)
        = U * diagonal hM.eigenvalues * (star U * U) * diagonal hM.eigenvalues * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (diagonal hM.eigenvalues * diagonal hM.eigenvalues) * star U := by
            simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ (hM.eigenvalues i) ^ 2) * star U := by
            rw [diagonal_mul_diagonal]; simp [sq]
  have hUs : Uᵀ = star U := by simp [Matrix.star_eq_conjTranspose]
  have hlhs : (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = ∑ i, (hM.eigenvalues i) ^ 2 * ((star U *ᵥ u) i) ^ 2 := by
    have h1 : (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ ((Mᵀ * M) *ᵥ u) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, dotProduct_comm]
    rw [h1, hMM, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hUs]
    simp [U, dotProduct, mulVec_diagonal, sq, mul_left_comm]
  rw [hlhs, dotProduct_self_eq_sum_star_unitary hM u, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : e.symm i = ⟨0, by omega⟩
  · by_cases h1 : hM.eigenvalues₀ ⟨1, by omega⟩ = 1
    · have hle1 : |hM.eigenvalues i| ≤ secondEigenvalueNorm hM hcard := by
        have ha : |hM.eigenvalues i| ≤ 1 := by
          simpa [IsHermitian.eigenvalues] using
            abs_eigenvalues₀_le_one_of_doublyStochastic hds hM (e.symm i)
        have hb : (1 : ℝ) ≤ secondEigenvalueNorm hM hcard := by
          simp [secondEigenvalueNorm_def, h1]
        exact ha.trans hb
      exact mul_le_mul_of_nonneg_right
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle1 2) (sq_nonneg _)
    · let r := consensusUnitVec ι
      have hMr : M *ᵥ r = r := mulVec_consensusUnitVec hds
      have hstar_apply : ∀ (y : ι → ℝ) (j : ι),
          (star U *ᵥ y) j = ⇑(hM.eigenvectorBasis j) ⬝ᵥ y := fun y j ↦ by
        simp [U, mulVec, dotProduct]
      have hr_orth : ∀ j : ι, j ≠ i → (star U *ᵥ r) j = 0 := fun j hji ↦ by
        have hj0 : e.symm j ≠ ⟨0, by omega⟩ := fun h0 ↦ hji (e.symm.injective (h0.trans hi.symm))
        have hj_lt : hM.eigenvalues j < 1 := by
          have hj_le1 : hM.eigenvalues j ≤ hM.eigenvalues₀ ⟨1, by omega⟩ :=
            hM.eigenvalues₀_antitone (Fin.le_def.mpr
              (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hj0)))
          have h1_lt : hM.eigenvalues₀ ⟨1, by omega⟩ < 1 :=
            lt_of_le_of_ne ((le_abs_self _).trans
              (abs_eigenvalues₀_le_one_of_doublyStochastic hds hM _)) h1
          exact hj_le1.trans_lt h1_lt
        have heq : (star U *ᵥ r) j = hM.eigenvalues j * (star U *ᵥ r) j := by
          rw [hstar_apply]
          calc ⇑(hM.eigenvectorBasis j) ⬝ᵥ r
              = ⇑(hM.eigenvectorBasis j) ⬝ᵥ (M *ᵥ r) := by rw [hMr]
            _ = (M *ᵥ ⇑(hM.eigenvectorBasis j)) ⬝ᵥ r := by
                  rw [dotProduct_mulVec, ← mulVec_transpose, hM.isSymm]
            _ = hM.eigenvalues j * (⇑(hM.eigenvectorBasis j) ⬝ᵥ r) := by
                  rw [hM.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul]
            _ = hM.eigenvalues j * (star U *ᵥ r) j := by rw [hstar_apply]
        have hsub : (1 - hM.eigenvalues j) * (star U *ᵥ r) j = 0 := by linarith
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hj_lt.ne')
      have hri_sq : ((star U *ᵥ r) i) ^ 2 = 1 := by
        have hrr := (dotProduct_self_eq_sum_star_unitary hM r).symm.trans
          consensusUnitVec_dotProduct_self
        rwa [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hr_orth j hji]; norm_num)
          (fun hi_mem ↦ (hi_mem (Finset.mem_univ i)).elim)] at hrr
      have hri_ne : (star U *ᵥ r) i ≠ 0 := fun h0 ↦ by simp [h0] at hri_sq
      have hr_rep : r = U *ᵥ (star U *ᵥ r) := by
        rw [mulVec_mulVec, show U * star U = 1 from Unitary.coe_mul_star_self _, one_mulVec]
      have hr_col : ∀ m : ι, r m = (star U *ᵥ r) i * hM.eigenvectorBasis i m := fun m ↦ by
        have hm := congrFun hr_rep m
        rw [mulVec, dotProduct, Finset.sum_eq_single i
          (fun j _ hji ↦ by rw [hr_orth j hji, mul_zero])
          (fun hi_mem ↦ (hi_mem (Finset.mem_univ i)).elim)] at hm
        simpa [U, mul_comm] using hm
      have hu_i : (star U *ᵥ u) i = 0 := by
        have hru : r ⬝ᵥ u = 0 := by
          simp [r, dotProduct_consensusUnitVec_eq_div, hu]
        have hru2 : r ⬝ᵥ u = (star U *ᵥ r) i * (star U *ᵥ u) i := by
          rw [hstar_apply u i]
          simp only [dotProduct, hr_col, mul_assoc, ← Finset.mul_sum]
        exact (mul_eq_zero.mp (hru2.symm.trans hru)).resolve_left hri_ne
      rw [hu_i, zero_pow two_ne_zero, mul_zero]
      positivity
  · have hle : |hM.eigenvalues i| ≤ secondEigenvalueNorm hM hcard :=
      abs_eigenvalues₀_le_secondEigenvalueNorm hM hcard hi
    exact mul_le_mul_of_nonneg_right
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2) (sq_nonneg _)

private lemma posSemidef_secondEigenvalueNorm_sq_sub {M : Matrix ι ι ℝ}
    (hds : M ∈ doublyStochastic ℝ ι) (hM : M.IsHermitian) (hcard : 2 ≤ Fintype.card ι) :
    (secondEigenvalueNorm hM hcard ^ 2 • (1 : Matrix ι ι ℝ) -
      (M * consensusProjMatrix ι)ᵀ * (M * consensusProjMatrix ι)).PosSemidef := by
  let A : Matrix ι ι ℝ := M * consensusProjMatrix ι
  have hH : (secondEigenvalueNorm hM hcard ^ 2 • (1 : Matrix ι ι ℝ) - Aᵀ * A).IsHermitian :=
    (isHermitian_one.smul (IsSelfAdjoint.all _)).sub
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using
        isHermitian_conjTranspose_mul_self A)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
    sub_nonneg]
  let u : ι → ℝ := consensusProjMatrix ι *ᵥ v
  have hAu : A *ᵥ v = M *ᵥ u := (mulVec_mulVec v M (consensusProjMatrix ι)).symm
  have hu_sum : ∑ i, u i = 0 := by
    simpa [dotProduct, u] using const_dotProduct_consensusProjMatrix 1 v
  have hu_norm : u ⬝ᵥ u ≤ v ⬝ᵥ v := by
    have h1 : u ⬝ᵥ u = v ⬝ᵥ (consensusProjMatrix ι *ᵥ v) := by
      simp only [u, dotProduct_mulVec, ← mulVec_transpose, transpose_consensusProjMatrix,
        mulVec_mulVec, consensusProjMatrix_mul_self]
    linarith [h1, dotProduct_consensusProjMatrix_mulVec_eq_sub v,
      sq_nonneg (consensusUnitVec ι ⬝ᵥ v)]
  rw [hAu]
  exact (mulVec_dotProduct_le_secondEigenvalueNorm_sq hds hM hcard hu_sum).trans
    (mul_le_mul_of_nonneg_left hu_norm (sq_nonneg _))

section Contraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma kronIdMap_consensusProjMatrix_eq_sub (x : PiLp 2 fun _ : ι ↦ E) :
    kronIdMap (consensusProjMatrix ι) x = x - consensusBroadcast (consensusMean x) := by
  rw [consensusProjMatrix_eq_one_sub_vecMulVec, kronIdMap_sub, kronIdMap_id, LinearMap.sub_apply,
    LinearMap.id_apply, ← consensusEmbed_consensusCoord_eq_consensusBroadcast]
  ext i
  simp [kronIdMap_apply, vecMulVec_apply, consensusEmbed_apply, consensusCoord_apply, smul_smul]

/-- **Disagreement Contraction**: for any symmetric doubly stochastic matrix `M` on a domain of
size `2 ≤ card ι`, applying `kronIdMap M` contracts the disagreement norm in `PiLp 2` by
`secondEigenvalueNorm hM hcard`. -/
theorem norm_kronIdMap_sub_consensusBroadcast_le {M : Matrix ι ι ℝ}
    (hds : M ∈ doublyStochastic ℝ ι) (hM : M.IsHermitian) (hcard : 2 ≤ Fintype.card ι)
    (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap M x - consensusBroadcast (consensusMean x)‖ ≤
      secondEigenvalueNorm hM hcard * ‖x - consensusBroadcast (consensusMean x)‖ := by
  set y : PiLp 2 fun _ : ι ↦ E := x - consensusBroadcast (consensusMean x)
  have hy_proj : kronIdMap (consensusProjMatrix ι) y = y := by
    rw [kronIdMap_consensusProjMatrix_eq_sub, consensusMean_sub_consensusBroadcast]
    ext i; simp
  have hMy : kronIdMap (M * consensusProjMatrix ι) y =
      kronIdMap M x - consensusBroadcast (consensusMean x) := by
    rw [kronIdMap_mul, LinearMap.comp_apply, hy_proj, map_sub, kronIdMap_consensusBroadcast hds]
  rw [← hMy]
  exact norm_kronIdMap_le_of_mul_transpose (secondEigenvalueNorm_nonneg hM hcard)
    (posSemidef_secondEigenvalueNorm_sq_sub hds hM hcard) y

/-- **Squared Disagreement Contraction**: for any symmetric doubly stochastic matrix `M` on a
domain of size `2 ≤ card ι`, `‖kronIdMap M x - consensusBroadcast (consensusMean x)‖ ^ 2 ≤
secondEigenvalueNorm hM hcard ^ 2 * ‖x - consensusBroadcast (consensusMean x)‖ ^ 2`. -/
theorem norm_kronIdMap_sub_consensusBroadcast_sq_le {M : Matrix ι ι ℝ}
    (hds : M ∈ doublyStochastic ℝ ι) (hM : M.IsHermitian) (hcard : 2 ≤ Fintype.card ι)
    (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap M x - consensusBroadcast (consensusMean x)‖ ^ 2 ≤
      secondEigenvalueNorm hM hcard ^ 2 * ‖x - consensusBroadcast (consensusMean x)‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_kronIdMap_sub_consensusBroadcast_le hds hM hcard x) 2
  rwa [mul_pow] at h

/-- Dimension-free disagreement contraction bound valid for all finite index types `ι` (including
`card ι ≤ 1`, where the disagreement vector vanishes identically). -/
theorem norm_kronIdMap_sub_consensusBroadcast_le_of_bound {M : Matrix ι ι ℝ}
    (hds : M ∈ doublyStochastic ℝ ι) (hM : M.IsHermitian) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : ∀ hcard : 2 ≤ Fintype.card ι, secondEigenvalueNorm hM hcard ≤ lam)
    (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap M x - consensusBroadcast (consensusMean x)‖ ≤
      lam * ‖x - consensusBroadcast (consensusMean x)‖ := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · exact (norm_kronIdMap_sub_consensusBroadcast_le hds hM hcard x).trans
      (mul_le_mul_of_nonneg_right (hlam hcard) (norm_nonneg _))
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hy0 : x - consensusBroadcast (consensusMean x) = 0 := by
      ext i
      have hcard1 : Fintype.card ι = 1 := Fintype.card_eq_one_iff.mpr ⟨i, fun j ↦ hsub.elim j i⟩
      have hsum : ∑ j : ι, x j = x i :=
        Finset.sum_eq_single i (fun j _ hji ↦ (hji (hsub.elim j i)).elim)
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)
      simp [hcard1, hsum]
    have hMy0 : kronIdMap M x - consensusBroadcast (consensusMean x) = 0 := by
      rw [← kronIdMap_consensusBroadcast hds (consensusMean x), ← map_sub, hy0, map_zero]
    rw [hMy0, norm_zero]
    exact mul_nonneg hlam0 (norm_nonneg _)

/-- Dimension-free squared disagreement contraction bound valid for all finite index types `ι`
(including `card ι ≤ 1`). -/
theorem norm_kronIdMap_sub_consensusBroadcast_sq_le_of_bound {M : Matrix ι ι ℝ}
    (hds : M ∈ doublyStochastic ℝ ι) (hM : M.IsHermitian) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : ∀ hcard : 2 ≤ Fintype.card ι, secondEigenvalueNorm hM hcard ≤ lam)
    (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap M x - consensusBroadcast (consensusMean x)‖ ^ 2 ≤
      lam ^ 2 * ‖x - consensusBroadcast (consensusMean x)‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_kronIdMap_sub_consensusBroadcast_le_of_bound hds hM hlam0 hlam x) 2
  rwa [mul_pow] at h

/-- **Step-Difference Bound**: for any symmetric doubly stochastic matrix `M`, the one-step
increment `kronIdMap M x - x` has `L²` norm at most twice the disagreement norm. -/
theorem norm_kronIdMap_sub_self_le_two {M : Matrix ι ι ℝ}
    (hds : M ∈ doublyStochastic ℝ ι) (hM : M.IsHermitian) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap M x - x‖ ≤ 2 * ‖x - consensusBroadcast (consensusMean x)‖ := by
  set y : PiLp 2 fun _ : ι ↦ E := x - consensusBroadcast (consensusMean x)
  have hstep : kronIdMap M x - x = kronIdMap (M - 1) y := by
    rw [kronIdMap_sub, kronIdMap_id, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      kronIdMap_consensusBroadcast hds, sub_sub_sub_cancel_right]
  have hpsd : ((2 : ℝ) ^ 2 • (1 : Matrix ι ι ℝ) - (M - 1)ᵀ * (M - 1)).PosSemidef := by
    let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have hsu : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have hus : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
    have hspec : M - 1 = U * diagonal (fun i ↦ hM.eigenvalues i - 1) * star U := by
      have hMspec : M = U * diagonal hM.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
      have h1spec : (1 : Matrix ι ι ℝ) = U * diagonal (fun _ ↦ (1 : ℝ)) * star U := by
        rw [diagonal_one, Matrix.mul_one, hus]
      conv_lhs => rw [hMspec, h1spec]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    have hSsymm : (M - 1)ᵀ = M - 1 := (hM.sub isHermitian_one).isSymm
    have hSS : (M - 1)ᵀ * (M - 1) =
        U * diagonal (fun i ↦ (hM.eigenvalues i - 1) ^ 2) * star U := by
      rw [hSsymm]; conv_lhs => rw [hspec]
      calc (U * diagonal (fun i ↦ hM.eigenvalues i - 1) * star U) *
            (U * diagonal (fun i ↦ hM.eigenvalues i - 1) * star U)
          = U * diagonal (fun i ↦ hM.eigenvalues i - 1) * (star U * U) *
              diagonal (fun i ↦ hM.eigenvalues i - 1) * star U := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i ↦ hM.eigenvalues i - 1) *
              diagonal (fun i ↦ hM.eigenvalues i - 1)) * star U := by
              simp only [hsu, Matrix.mul_one, Matrix.mul_assoc]
        _ = U * diagonal (fun i ↦ (hM.eigenvalues i - 1) ^ 2) * star U := by
              rw [diagonal_mul_diagonal]; simp [sq]
    have hdiag : (2 : ℝ) ^ 2 • (1 : Matrix ι ι ℝ) =
        U * diagonal (fun _ ↦ (2 : ℝ) ^ 2) * star U := by
      calc (2 : ℝ) ^ 2 • (1 : Matrix ι ι ℝ)
          = U * ((2 : ℝ) ^ 2 • (1 : Matrix ι ι ℝ)) * star U := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hus]
        _ = U * diagonal (fun _ ↦ (2 : ℝ) ^ 2) * star U := by
              simp [← diagonal_one, ← diagonal_smul, Pi.smul_def]
    rw [hSS, hdiag, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    refine (IsUnit.posSemidef_star_right_conjugate_iff (U := U) Unitary.isUnit_coe).mpr
      (posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr ?_)
    have habs : |hM.eigenvalues i| ≤ 1 := by
      simpa [IsHermitian.eigenvalues] using
        abs_eigenvalues₀_le_one_of_doublyStochastic hds hM (e.symm i)
    rcases abs_le.mp habs with ⟨hlo, hhi⟩
    nlinarith
  rw [hstep]
  exact norm_kronIdMap_le_of_mul_transpose (by norm_num : (0 : ℝ) ≤ 2) hpsd y

/-- **Squared Step-Difference Bound**: for any symmetric doubly stochastic matrix `M`,
`‖kronIdMap M x - x‖ ^ 2 ≤ 4 * ‖x - consensusBroadcast (consensusMean x)‖ ^ 2`. -/
theorem norm_kronIdMap_sub_self_sq_le_four {M : Matrix ι ι ℝ}
    (hds : M ∈ doublyStochastic ℝ ι) (hM : M.IsHermitian) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap M x - x‖ ^ 2 ≤ 4 * ‖x - consensusBroadcast (consensusMean x)‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_kronIdMap_sub_self_le_two hds hM x) 2
  linarith [show (2 * ‖x - consensusBroadcast (consensusMean x)‖) ^ 2 =
    4 * ‖x - consensusBroadcast (consensusMean x)‖ ^ 2 by ring]

end Contraction

end DoublyStochasticSpectrum

end Matrix

/-! ### 3. Metropolis Consensus Weight Matrix on Finite Simple Graphs -/

namespace SimpleGraph

open scoped Matrix

section MetropolisWeights

variable {ι : Type*} [Fintype ι]

/-- Metropolis–Hastings consensus weight matrix on a finite simple graph `G` (Xiao & Boyd 2004):
off-diagonal weight `(1 + max (deg i) (deg j))⁻¹` on edges, `0` on non-edges, and diagonal
self-weight chosen so every row sums to `1`. -/
noncomputable def metropolisConsensusMatrix (G : SimpleGraph ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if (Classical.propDecidable (i = j)).decide then
      1 - ∑ k ∈ (G.neighborSet i).toFinite.toFinset,
        (1 + max (G.neighborSet i).ncard (G.neighborSet k).ncard : ℝ)⁻¹
    else if (Classical.propDecidable (G.Adj i j)).decide then
      (1 + max (G.neighborSet i).ncard (G.neighborSet j).ncard : ℝ)⁻¹
    else 0

theorem metropolisConsensusMatrix_def (G : SimpleGraph ι) :
    G.metropolisConsensusMatrix =
      Matrix.of fun i j ↦
        if (Classical.propDecidable (i = j)).decide then
          1 - ∑ k ∈ (G.neighborSet i).toFinite.toFinset,
            (1 + max (G.neighborSet i).ncard (G.neighborSet k).ncard : ℝ)⁻¹
        else if (Classical.propDecidable (G.Adj i j)).decide then
          (1 + max (G.neighborSet i).ncard (G.neighborSet j).ncard : ℝ)⁻¹
        else 0 := by rfl

/-- Diagonal self-weight of `G.metropolisConsensusMatrix`. -/
theorem metropolisConsensusMatrix_apply_self (G : SimpleGraph ι) (i : ι) :
    G.metropolisConsensusMatrix i i =
      1 - ∑ k ∈ (G.neighborSet i).toFinite.toFinset,
        (1 + max (G.neighborSet i).ncard (G.neighborSet k).ncard : ℝ)⁻¹ := by
  simp [metropolisConsensusMatrix_def]

/-- Off-diagonal Metropolis weight on an edge `G.Adj i j`. -/
theorem metropolisConsensusMatrix_apply_of_adj (G : SimpleGraph ι) {i j : ι} (h : G.Adj i j) :
    G.metropolisConsensusMatrix i j =
      (1 + max (G.neighborSet i).ncard (G.neighborSet j).ncard : ℝ)⁻¹ := by
  simp [metropolisConsensusMatrix_def, h, h.ne]

/-- Off-diagonal Metropolis weight vanishes on distinct non-adjacent vertices. -/
theorem metropolisConsensusMatrix_apply_of_not_adj (G : SimpleGraph ι) {i j : ι}
    (hne : i ≠ j) (h : ¬ G.Adj i j) : G.metropolisConsensusMatrix i j = 0 := by
  simp [metropolisConsensusMatrix_def, hne, h]

/-- Off-diagonal Metropolis weight expressed in terms of `G.degree` when
`[DecidableRel G.Adj]`. -/
theorem metropolisConsensusMatrix_apply_of_adj_degree (G : SimpleGraph ι) [DecidableRel G.Adj]
    {i j : ι} (h : G.Adj i j) :
    G.metropolisConsensusMatrix i j = (1 + max (G.degree i) (G.degree j) : ℝ)⁻¹ := by
  rw [G.metropolisConsensusMatrix_apply_of_adj h, G.ncard_neighborSet, G.ncard_neighborSet]

/-- Diagonal Metropolis weight expressed over `Finset.univ.filter (G.Adj i)` when
`[DecidableRel G.Adj]`. -/
theorem metropolisConsensusMatrix_apply_self_filter (G : SimpleGraph ι)
    [DecidableRel G.Adj] (i : ι) :
    G.metropolisConsensusMatrix i i =
      1 - ∑ k ∈ Finset.univ.filter (G.Adj i),
        (1 + max (G.neighborSet i).ncard (G.neighborSet k).ncard : ℝ)⁻¹ := by
  rw [G.metropolisConsensusMatrix_apply_self i]
  congr 1
  exact Finset.sum_congr (by ext k; simp [G.mem_neighborSet]) fun _ _ ↦ rfl

/-- Diagonal Metropolis weight expressed over `G.neighborFinset i` and `G.degree` when
`[DecidableRel G.Adj]`. -/
theorem metropolisConsensusMatrix_apply_self_degree (G : SimpleGraph ι)
    [DecidableRel G.Adj] (i : ι) :
    G.metropolisConsensusMatrix i i =
      1 - ∑ k ∈ G.neighborFinset i, (1 + max (G.degree i) (G.degree k) : ℝ)⁻¹ := by
  rw [G.metropolisConsensusMatrix_apply_self i]
  congr 1
  refine Finset.sum_congr (by ext k; simp [G.mem_neighborFinset, G.mem_neighborSet]) fun k _ ↦ ?_
  rw [G.ncard_neighborSet, G.ncard_neighborSet]

/-- On the edgeless graph `⊥`, the Metropolis matrix is the identity matrix `1`. -/
@[simp] theorem metropolisConsensusMatrix_bot [DecidableEq ι] :
    (⊥ : SimpleGraph ι).metropolisConsensusMatrix = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [metropolisConsensusMatrix_apply_self]
    simp
  · rw [metropolisConsensusMatrix_apply_of_not_adj _ hij (by simp), Matrix.one_apply_ne hij]

/-- `G.metropolisConsensusMatrix` is symmetric for every finite simple graph `G`. -/
theorem isSymm_metropolisConsensusMatrix (G : SimpleGraph ι) :
    G.metropolisConsensusMatrix.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : G.Adj i j
    · rw [G.metropolisConsensusMatrix_apply_of_adj hadj,
        G.metropolisConsensusMatrix_apply_of_adj hadj.symm, max_comm]
    · rw [G.metropolisConsensusMatrix_apply_of_not_adj hij hadj,
        G.metropolisConsensusMatrix_apply_of_not_adj (Ne.symm hij) (mt Adj.symm hadj)]

/-- `G.metropolisConsensusMatrix` is Hermitian for every finite simple graph `G`. -/
theorem isHermitian_metropolisConsensusMatrix (G : SimpleGraph ι) :
    G.metropolisConsensusMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_metropolisConsensusMatrix

/-- Every diagonal entry of `G.metropolisConsensusMatrix` is bounded below by `(1 + deg i)⁻¹`. -/
theorem metropolisConsensusMatrix_diag_ge (G : SimpleGraph ι) (i : ι) :
    (1 + (G.neighborSet i).ncard : ℝ)⁻¹ ≤ G.metropolisConsensusMatrix i i := by
  classical
  rw [G.metropolisConsensusMatrix_apply_self_filter i]
  set S : Finset ι := Finset.univ.filter (G.Adj i)
  have hncard : (G.neighborSet i).ncard = S.card := by
    rw [G.ncard_neighborSet, ← G.card_neighborFinset_eq_degree]
    congr 1; ext k; simp [S, G.mem_neighborFinset]
  set d : ℕ := (G.neighborSet i).ncard
  have hd_pos : (0 : ℝ) < 1 + (d : ℝ) := by positivity
  have hsum : ∑ k ∈ S, (1 + max d (G.neighborSet k).ncard : ℝ)⁻¹ ≤
      (d : ℝ) * (1 + (d : ℝ))⁻¹ := by
    calc ∑ k ∈ S, (1 + max d (G.neighborSet k).ncard : ℝ)⁻¹
        ≤ ∑ _k ∈ S, (1 + (d : ℝ))⁻¹ := Finset.sum_le_sum fun k _ ↦ by
          refine (inv_le_inv₀ ?_ hd_pos).mpr ?_
          · exact lt_of_lt_of_le hd_pos (by gcongr; exact le_max_left _ _)
          · gcongr; exact le_max_left _ _
      _ = (d : ℝ) * (1 + (d : ℝ))⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul, hncard, d]
  have hid : (1 + (d : ℝ))⁻¹ = 1 - (d : ℝ) * (1 + (d : ℝ))⁻¹ := by
    have hd_ne : (1 + (d : ℝ)) ≠ 0 := hd_pos.ne'
    field_simp; ring
  linarith

/-- Every diagonal entry of `G.metropolisConsensusMatrix` is strictly positive. -/
theorem metropolisConsensusMatrix_diag_pos (G : SimpleGraph ι) (i : ι) :
    0 < G.metropolisConsensusMatrix i i :=
  (inv_pos.mpr (by positivity)).trans_le (G.metropolisConsensusMatrix_diag_ge i)

/-- Every entry of `G.metropolisConsensusMatrix` is nonnegative. -/
theorem metropolisConsensusMatrix_nonneg (G : SimpleGraph ι) (i j : ι) :
    0 ≤ G.metropolisConsensusMatrix i j := by
  by_cases hij : i = j
  · subst hij; exact (G.metropolisConsensusMatrix_diag_pos i).le
  · by_cases hadj : G.Adj i j
    · rw [G.metropolisConsensusMatrix_apply_of_adj hadj]; positivity
    · rw [G.metropolisConsensusMatrix_apply_of_not_adj hij hadj]

/-- Entry `(i, j)` of `G.metropolisConsensusMatrix` is strictly positive if and only if
`i = j` or `G.Adj i j`. -/
theorem metropolisConsensusMatrix_pos_iff (G : SimpleGraph ι) (i j : ι) :
    0 < G.metropolisConsensusMatrix i j ↔ i = j ∨ G.Adj i j := by
  refine ⟨fun hpos ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    rw [G.metropolisConsensusMatrix_apply_of_not_adj hnot.1 hnot.2] at hpos
    exact lt_irrefl 0 hpos
  · rcases h with rfl | hadj
    · exact G.metropolisConsensusMatrix_diag_pos i
    · rw [G.metropolisConsensusMatrix_apply_of_adj hadj]; positivity

private lemma sum_row_metropolisConsensusMatrix (G : SimpleGraph ι) (i : ι) :
    ∑ j, G.metropolisConsensusMatrix i j = 1 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    G.metropolisConsensusMatrix_apply_self_filter i]
  have herase : ∑ j ∈ Finset.univ.erase i, G.metropolisConsensusMatrix i j =
      ∑ k ∈ Finset.univ.filter (G.Adj i),
        (1 + max (G.neighborSet i).ncard (G.neighborSet k).ncard : ℝ)⁻¹ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (G.Adj i)]
    have h0 : ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ ¬ G.Adj i j),
        G.metropolisConsensusMatrix i j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_erase] at hj
        exact G.metropolisConsensusMatrix_apply_of_not_adj (Ne.symm hj.1.1) hj.2
    rw [h0, add_zero]
    refine Finset.sum_congr ?_ fun k hk ↦ ?_
    · ext k
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
    · simp only [Finset.mem_filter] at hk
      exact G.metropolisConsensusMatrix_apply_of_adj hk.2
  linarith

/-- `G.metropolisConsensusMatrix` is doubly stochastic for every finite simple graph `G`. -/
theorem metropolisConsensusMatrix_mem_doublyStochastic [DecidableEq ι] (G : SimpleGraph ι) :
    G.metropolisConsensusMatrix ∈ doublyStochastic ℝ ι := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨G.metropolisConsensusMatrix_nonneg, G.sum_row_metropolisConsensusMatrix, fun j ↦ ?_⟩
  have hsym : ∀ i, G.metropolisConsensusMatrix i j = G.metropolisConsensusMatrix j i := fun i ↦
    congrFun (congrFun G.isSymm_metropolisConsensusMatrix j) i
  simp_rw [hsym]
  exact G.sum_row_metropolisConsensusMatrix j

end MetropolisWeights

/-! ### 4. Spectral Gap of Metropolis Consensus on Connected Graphs -/

section SpectralGap

variable {ι : Type*} [Fintype ι]

private lemma sum_metropolisConsensusMatrix_sq_parts (G : SimpleGraph ι) (v : ι → ℝ) :
    (∑ i, ∑ j, G.metropolisConsensusMatrix i j * v i ^ 2 = v ⬝ᵥ v) ∧
      (∑ i, ∑ j, G.metropolisConsensusMatrix i j * v j ^ 2 = v ⬝ᵥ v) ∧
      (∑ i, ∑ j, G.metropolisConsensusMatrix i j * (2 * v i * v j) =
        2 * (v ⬝ᵥ (G.metropolisConsensusMatrix *ᵥ v))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [← Finset.sum_mul, G.sum_row_metropolisConsensusMatrix, one_mul, dotProduct, sq]
  · rw [Finset.sum_comm]
    have hsym : ∀ i j, G.metropolisConsensusMatrix i j = G.metropolisConsensusMatrix j i :=
      fun i j ↦ congrFun (congrFun G.isSymm_metropolisConsensusMatrix j) i
    simp_rw [hsym]
    simp only [← Finset.sum_mul, G.sum_row_metropolisConsensusMatrix, one_mul, dotProduct, sq]
  · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

variable [DecidableEq ι]

private lemma sum_metropolisConsensusMatrix_add_sq (G : SimpleGraph ι) (v : ι → ℝ) :
    ∑ i, ∑ j, G.metropolisConsensusMatrix i j * (v i + v j) ^ 2 =
      2 * (v ⬝ᵥ ((1 + G.metropolisConsensusMatrix) *ᵥ v)) := by
  obtain ⟨h1, h2, h3⟩ := G.sum_metropolisConsensusMatrix_sq_parts v
  have hexp : ∑ i, ∑ j, G.metropolisConsensusMatrix i j * (v i + v j) ^ 2 =
      (∑ i, ∑ j, G.metropolisConsensusMatrix i j * v i ^ 2) +
        (∑ i, ∑ j, G.metropolisConsensusMatrix i j * v j ^ 2) +
        ∑ i, ∑ j, G.metropolisConsensusMatrix i j * (2 * v i * v j) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, h1, h2, h3, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]; ring

/-- `1 + G.metropolisConsensusMatrix` is strictly positive definite for every finite simple graph
`G` (since every diagonal self-weight of `G.metropolisConsensusMatrix` is strictly positive). -/
theorem posDef_one_add_metropolisConsensusMatrix (G : SimpleGraph ι) :
    (1 + G.metropolisConsensusMatrix).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_one.add G.isHermitian_metropolisConsensusMatrix) fun v hv ↦ ?_
  rw [star_trivial]
  have hex : ∃ i₀ : ι, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hdiag_pos : 0 < G.metropolisConsensusMatrix i₀ i₀ * (v i₀ + v i₀) ^ 2 := by
    have h2v : (v i₀ + v i₀) ^ 2 = 4 * v i₀ ^ 2 := by ring
    rw [h2v]
    exact mul_pos (G.metropolisConsensusMatrix_diag_pos i₀)
      (mul_pos (by norm_num) (sq_pos_of_ne_zero hi₀))
  have hle_inner : G.metropolisConsensusMatrix i₀ i₀ * (v i₀ + v i₀) ^ 2 ≤
      ∑ j, G.metropolisConsensusMatrix i₀ j * (v i₀ + v j) ^ 2 :=
    Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (G.metropolisConsensusMatrix_nonneg i₀ j) (sq_nonneg (v i₀ + v j)))
      (Finset.mem_univ i₀)
  have hle_outer : ∑ j, G.metropolisConsensusMatrix i₀ j * (v i₀ + v j) ^ 2 ≤
      ∑ i, ∑ j, G.metropolisConsensusMatrix i j * (v i + v j) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (G.metropolisConsensusMatrix_nonneg i j) (sq_nonneg (v i + v j)))
      (Finset.mem_univ i₀)
  linarith [G.sum_metropolisConsensusMatrix_add_sq v,
    hdiag_pos.trans_le (hle_inner.trans hle_outer)]

/-- Every eigenvalue of `G.metropolisConsensusMatrix` is strictly greater than `-1`. -/
theorem neg_one_lt_eigenvalues₀_metropolisConsensusMatrix (G : SimpleGraph ι)
    (k : Fin (Fintype.card ι)) :
    -1 < G.isHermitian_metropolisConsensusMatrix.eigenvalues₀ k := by
  let hM := G.isHermitian_metropolisConsensusMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have heig : hM.eigenvalues (e k) = hM.eigenvalues₀ k := by
    simp [e, Matrix.IsHermitian.eigenvalues]
  rw [← heig]
  let u : ι → ℝ := ⇑(hM.eigenvectorBasis (e k))
  have hu_norm : u ⬝ᵥ u = 1 := by
    have h : ‖hM.eigenvectorBasis (e k)‖ ^ 2 = 1 := by
      rw [hM.eigenvectorBasis.orthonormal.1 (e k), one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at h; simpa [u, dotProduct, sq] using h
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  have hpos := (G.posDef_one_add_metropolisConsensusMatrix).dotProduct_mulVec_pos hu_ne
  rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, hM.mulVec_eigenvectorBasis,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hu_norm, mul_one] at hpos
  linarith

private lemma sum_metropolisConsensusMatrix_sub_sq (G : SimpleGraph ι) (v : ι → ℝ) :
    ∑ i, ∑ j, G.metropolisConsensusMatrix i j * (v i - v j) ^ 2 =
      2 * (v ⬝ᵥ ((1 - G.metropolisConsensusMatrix) *ᵥ v)) := by
  obtain ⟨h1, h2, h3⟩ := G.sum_metropolisConsensusMatrix_sq_parts v
  have hexp : ∑ i, ∑ j, G.metropolisConsensusMatrix i j * (v i - v j) ^ 2 =
      (∑ i, ∑ j, G.metropolisConsensusMatrix i j * v i ^ 2) +
        (∑ i, ∑ j, G.metropolisConsensusMatrix i j * v j ^ 2) -
        ∑ i, ∑ j, G.metropolisConsensusMatrix i j * (2 * v i * v j) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, h1, h2, h3, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; ring

/-- The Metropolis Laplacian `1 - G.metropolisConsensusMatrix` is positive semidefinite. -/
theorem posSemidef_one_sub_metropolisConsensusMatrix (G : SimpleGraph ι) :
    (1 - G.metropolisConsensusMatrix).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub G.isHermitian_metropolisConsensusMatrix) fun v ↦ ?_
  rw [star_trivial]
  have hnn : 0 ≤ ∑ i, ∑ j, G.metropolisConsensusMatrix i j * (v i - v j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (G.metropolisConsensusMatrix_nonneg i j) (sq_nonneg _)
  linarith [G.sum_metropolisConsensusMatrix_sub_sq v]

private lemma const_of_one_sub_metropolisConsensusMatrix_mulVec_eq_zero {G : SimpleGraph ι}
    (hconn : G.Connected) {x : ι → ℝ} (hx : (1 - G.metropolisConsensusMatrix) *ᵥ x = 0)
    (i j : ι) : x i = x j := by
  have hsum0 : ∑ a, ∑ b, G.metropolisConsensusMatrix a b * (x a - x b) ^ 2 = 0 := by
    rw [G.sum_metropolisConsensusMatrix_sub_sq x, hx, dotProduct_zero, mul_zero]
  have hadj_eq : ∀ {a b : ι}, G.Adj a b → x a = x b := fun {a b} hab ↦ by
    have hrow0 : ∑ c, G.metropolisConsensusMatrix a c * (x a - x c) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ Finset.sum_nonneg fun c _ ↦
        mul_nonneg (G.metropolisConsensusMatrix_nonneg u c) (sq_nonneg _)).mp
        hsum0 a (Finset.mem_univ a)
    have hterm0 : G.metropolisConsensusMatrix a b * (x a - x b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
        mul_nonneg (G.metropolisConsensusMatrix_nonneg a c) (sq_nonneg _)).mp
        hrow0 b (Finset.mem_univ b)
    have hm_pos : 0 < G.metropolisConsensusMatrix a b :=
      (G.metropolisConsensusMatrix_pos_iff a b).mpr (Or.inr hab)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_left hm_pos.ne'))
  have hreach : Relation.ReflTransGen G.Adj i j :=
    (G.reachable_iff_reflTransGen i j).mp (hconn i j)
  induction hreach with
  | refl => rfl
  | tail _ hab ih => exact ih.trans (hadj_eq hab)

/-- On a connected graph with `2 ≤ card ι`, the Metropolis Laplacian
`1 - G.metropolisConsensusMatrix` has strictly positive algebraic connectivity
`secondSmallestEigenvalue`. -/
theorem secondSmallestEigenvalue_one_sub_metropolisConsensusMatrix_pos {G : SimpleGraph ι}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card ι) :
    0 < Matrix.secondSmallestEigenvalue
      (G.posSemidef_one_sub_metropolisConsensusMatrix).isHermitian hcard := by
  have : Nonempty ι := hconn.nonempty
  refine Matrix.secondSmallestEigenvalue_pos G.posSemidef_one_sub_metropolisConsensusMatrix ?_
    (fun x hx ↦ const_of_one_sub_metropolisConsensusMatrix_mulVec_eq_zero hconn hx) hcard
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp [Matrix.mulVec, dotProduct, G.sum_row_metropolisConsensusMatrix i]

/-- **Metropolis Disagreement Spectral Gap**: on any connected finite graph `G` with `2 ≤ card ι`,
`Matrix.secondEigenvalueNorm G.isHermitian_metropolisConsensusMatrix hcard < 1`. -/
theorem secondEigenvalueNorm_metropolisConsensusMatrix_lt_one {G : SimpleGraph ι}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card ι) :
    Matrix.secondEigenvalueNorm G.isHermitian_metropolisConsensusMatrix hcard < 1 := by
  let hM := G.isHermitian_metropolisConsensusMatrix
  have h1_lt : hM.eigenvalues₀ ⟨1, by omega⟩ < 1 := by
    by_contra hge; push Not at hge
    have : Nonempty ι := hconn.nonempty
    have h1_eq : hM.eigenvalues₀ ⟨1, by omega⟩ = 1 :=
      le_antisymm ((le_abs_self _).trans
        (Matrix.abs_eigenvalues₀_le_one_of_doublyStochastic
          G.metropolisConsensusMatrix_mem_doublyStochastic hM _)) hge
    have h0_eq : hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 :=
      Matrix.eigenvalues₀_zero_of_doublyStochastic
        G.metropolisConsensusMatrix_mem_doublyStochastic hM
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have heig (k : Fin (Fintype.card ι)) : hM.eigenvalues (e k) = hM.eigenvalues₀ k := by
      simp [e, Matrix.IsHermitian.eigenvalues]
    let v₀ : ι → ℝ := ⇑(hM.eigenvectorBasis (e ⟨0, Fintype.card_pos⟩))
    let v₁ : ι → ℝ := ⇑(hM.eigenvectorBasis (e ⟨1, by omega⟩))
    obtain ⟨i₀⟩ := hconn.nonempty
    have hc₀ : ∀ i, v₀ i = v₀ i₀ := fun i ↦
      const_of_one_sub_metropolisConsensusMatrix_mulVec_eq_zero hconn
        (by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hM.mulVec_eigenvectorBasis, heig, h0_eq,
          one_smul, sub_self]) i i₀
    have hc₁ : ∀ i, v₁ i = v₁ i₀ := fun i ↦
      const_of_one_sub_metropolisConsensusMatrix_mulVec_eq_zero hconn
        (by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hM.mulVec_eigenvectorBasis, heig, h1_eq,
          one_smul, sub_self]) i i₀
    have horth : v₀ ⬝ᵥ v₁ = 0 := by
      have h0 : inner ℝ (hM.eigenvectorBasis (e ⟨0, Fintype.card_pos⟩))
          (hM.eigenvectorBasis (e ⟨1, by omega⟩)) = 0 :=
        hM.eigenvectorBasis.orthonormal.2
          (e.injective.ne (Fin.ne_of_lt (show (0 : ℕ) < 1 by omega)))
      rw [PiLp.inner_apply] at h0
      simpa [v₀, v₁, dotProduct, mul_comm] using h0
    have hn₀ : v₀ ⬝ᵥ v₀ = 1 := by
      have h : ‖hM.eigenvectorBasis (e ⟨0, Fintype.card_pos⟩)‖ ^ 2 = 1 := by
        rw [hM.eigenvectorBasis.orthonormal.1 _, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h; simpa [v₀, dotProduct, sq] using h
    have hn₁ : v₁ ⬝ᵥ v₁ = 1 := by
      have h : ‖hM.eigenvectorBasis (e ⟨1, by omega⟩)‖ ^ 2 = 1 := by
        rw [hM.eigenvectorBasis.orthonormal.1 _, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h; simpa [v₁, dotProduct, sq] using h
    have hmul : (Fintype.card ι : ℝ) * v₀ i₀ * v₁ i₀ = 0 := by
      simpa [dotProduct, hc₀, hc₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        using horth
    have hsq₀ : (Fintype.card ι : ℝ) * (v₀ i₀ * v₀ i₀) = 1 := by
      simpa [dotProduct, hc₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        using hn₀
    have hsq₁ : (Fintype.card ι : ℝ) * (v₁ i₀ * v₁ i₀) = 1 := by
      simpa [dotProduct, hc₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
        using hn₁
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact (mul_eq_zero.mp h0).elim (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (fun hv0 ↦ by simp [hv0] at hsq₀)
    · simp [h1] at hsq₁
  have hn_le_1 : hM.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩ ≤ hM.eigenvalues₀ ⟨1, by omega⟩ :=
    hM.eigenvalues₀_antitone (Fin.le_def.mpr (show 1 ≤ Fintype.card ι - 1 by omega))
  rw [Matrix.secondEigenvalueNorm_def, max_lt_iff, abs_lt, abs_lt]
  exact ⟨⟨G.neg_one_lt_eigenvalues₀_metropolisConsensusMatrix _, h1_lt⟩,
    ⟨G.neg_one_lt_eigenvalues₀_metropolisConsensusMatrix _, hn_le_1.trans_lt h1_lt⟩⟩

end SpectralGap

/-! ### 5. Sharpness Examples on `Fin 3` and `Fin 2` -/

section Witnesses

/-- The 3-vertex path graph `0 — 1 — 2` on `Fin 3`. -/
def pathGraphFin3 : SimpleGraph (Fin 3) where
  Adj i j := (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by omega⟩

/-- The 3-vertex path graph `SimpleGraph.pathGraphFin3` is connected. -/
theorem connected_pathGraphFin3 : pathGraphFin3.Connected := by
  have h01 : pathGraphFin3.Reachable 0 1 := Adj.reachable (Or.inl rfl)
  have h12 : pathGraphFin3.Reachable 1 2 := Adj.reachable (Or.inl rfl)
  refine Connected.mk fun u v ↦ ?_
  fin_cases u <;> fin_cases v
  · exact Reachable.refl 0
  · exact h01
  · exact h01.trans h12
  · exact h01.symm
  · exact Reachable.refl 1
  · exact h12
  · exact (h01.trans h12).symm
  · exact h12.symm
  · exact Reachable.refl 2

/-- On `SimpleGraph.pathGraphFin3`, `Matrix.secondEigenvalueNorm` is strictly positive
(witnessing a nontrivial contraction rate `0 < λ < 1`). -/
theorem secondEigenvalueNorm_pathGraphFin3_pos :
    0 < Matrix.secondEigenvalueNorm
      pathGraphFin3.isHermitian_metropolisConsensusMatrix (by decide) := by
  let x : PiLp 2 fun _ : Fin 3 ↦ ℝ := WithLp.toLp 2 ![1, 0, -1]
  have hmean : Matrix.consensusMean x = 0 := by
    simp [Matrix.consensusMean_apply, x, Fin.sum_univ_three]
  have hbc : Matrix.consensusBroadcast (ι := Fin 3) (Matrix.consensusMean x) = 0 := by
    rw [hmean]; ext i; simp
  have hMx0 : Matrix.kronIdMap pathGraphFin3.metropolisConsensusMatrix x 0 =
      pathGraphFin3.metropolisConsensusMatrix 0 0 := by
    have h02 : pathGraphFin3.metropolisConsensusMatrix 0 2 = 0 :=
      pathGraphFin3.metropolisConsensusMatrix_apply_of_not_adj (by decide)
        (by simp [pathGraphFin3])
    simp [Matrix.kronIdMap_apply, x, Fin.sum_univ_three, h02]
  have hpos_lhs : 0 < ‖Matrix.kronIdMap pathGraphFin3.metropolisConsensusMatrix x -
      Matrix.consensusBroadcast (Matrix.consensusMean x)‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
    have h00 := congrArg (fun v : PiLp 2 fun _ : Fin 3 ↦ ℝ ↦ v 0) h0
    simp only [hbc, sub_zero, PiLp.zero_apply, hMx0] at h00
    exact (pathGraphFin3.metropolisConsensusMatrix_diag_pos 0).ne' h00
  have hcontr := Matrix.norm_kronIdMap_sub_consensusBroadcast_sq_le
    pathGraphFin3.metropolisConsensusMatrix_mem_doublyStochastic
    pathGraphFin3.isHermitian_metropolisConsensusMatrix (by decide) x
  have hne : Matrix.secondEigenvalueNorm
      pathGraphFin3.isHermitian_metropolisConsensusMatrix (by decide) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_mul] at hcontr
    linarith
  exact lt_of_le_of_ne'
    (Matrix.secondEigenvalueNorm_nonneg
      pathGraphFin3.isHermitian_metropolisConsensusMatrix (by decide))
    hne

/-- On `SimpleGraph.pathGraphFin3`, `Matrix.secondEigenvalueNorm` is strictly less than `1`. -/
theorem secondEigenvalueNorm_pathGraphFin3_lt_one :
    Matrix.secondEigenvalueNorm
      pathGraphFin3.isHermitian_metropolisConsensusMatrix (by decide) < 1 :=
  secondEigenvalueNorm_metropolisConsensusMatrix_lt_one connected_pathGraphFin3 (by decide)

/-- Connectivity hypothesis sharpness: on the disconnected 2-vertex graph
`⊥ : SimpleGraph (Fin 2)`, `Matrix.secondEigenvalueNorm` equals `1`. -/
theorem secondEigenvalueNorm_bot_fin2 :
    Matrix.secondEigenvalueNorm (⊥ : SimpleGraph (Fin 2)).isHermitian_metropolisConsensusMatrix
      (by decide) = 1 := by
  let x : PiLp 2 fun _ : Fin 2 ↦ ℝ := WithLp.toLp 2 ![1, -1]
  have hmean : Matrix.consensusMean x = 0 := by
    simp [Matrix.consensusMean_apply, x, Fin.sum_univ_two]
  have hbc : Matrix.consensusBroadcast (ι := Fin 2) (Matrix.consensusMean x) = 0 := by
    rw [hmean]; ext i; simp
  have hx_pos : 0 < ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [x]
  have hbotx : Matrix.kronIdMap (⊥ : SimpleGraph (Fin 2)).metropolisConsensusMatrix x = x := by
    rw [metropolisConsensusMatrix_bot, Matrix.kronIdMap_id, LinearMap.id_apply]
  have hcontr := Matrix.norm_kronIdMap_sub_consensusBroadcast_sq_le
    (⊥ : SimpleGraph (Fin 2)).metropolisConsensusMatrix_mem_doublyStochastic
    (⊥ : SimpleGraph (Fin 2)).isHermitian_metropolisConsensusMatrix (by decide) x
  rw [hbotx, hbc, sub_zero] at hcontr
  set lam := Matrix.secondEigenvalueNorm
    (⊥ : SimpleGraph (Fin 2)).isHermitian_metropolisConsensusMatrix (by decide)
  have hle1 : lam ≤ 1 := Matrix.secondEigenvalueNorm_le_one
    (⊥ : SimpleGraph (Fin 2)).metropolisConsensusMatrix_mem_doublyStochastic _ (by decide)
  have hnn : 0 ≤ lam := Matrix.secondEigenvalueNorm_nonneg _ (by decide)
  have h1_le_sq : 1 ≤ lam ^ 2 :=
    le_of_mul_le_mul_right (by linarith : 1 * ‖x‖ ^ 2 ≤ lam ^ 2 * ‖x‖ ^ 2) hx_pos
  nlinarith

end Witnesses

end SimpleGraph
