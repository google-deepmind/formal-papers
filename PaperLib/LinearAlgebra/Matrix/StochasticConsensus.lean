module

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Symmetric Weight Matrices, Disagreement Spectral Radius, and Perturbed Consensus

Spectral contraction theory and perturbed consensus convergence on `PiLp 2` over any real inner
product space `E` for symmetric row-sum-one matrices `W` (`W.IsHermitian` and `W *ᵥ 1 = 1`),
without requiring entrywise nonnegativity or positive semidefiniteness of `W`.

## Main declarations

* `Matrix.disagreementSpectralRadius`, `Matrix.disagreementSpectralRadius_def`,
  `Matrix.disagreementSpectralRadius_nonneg`,
  `Matrix.disagreementSpectralRadius_eq_zero_of_isEmpty`,
  `Matrix.abs_eigenvalues_reducedMatrix_le`, `Matrix.disagreementSpectralRadius_le_iff`,
  `Matrix.disagreementSpectralRadius_le_of_forall`, `Matrix.norm_kronIdMap_reducedMatrix_le`,
  `Matrix.abs_dotProduct_reducedMatrix_le`,
  `Matrix.IsDisagreementBasis.abs_dotProduct_mulVec_le_of_disagreement`,
  `Matrix.IsDisagreementBasis.abs_dotProduct_mulVec_le_of_sum_zero`,
  `Matrix.disagreementSpectralRadius_le_of_spectral`,
  `Matrix.disagreementSpectralRadius_le_of_norm_mulVec`,
  `Matrix.disagreementSpectralRadius_eq`,
  `Matrix.IsDisagreementBasis.mulVec_eigenvectorBasis_reducedMatrix`,
  `Matrix.disagreementSpectralRadius_le_of_forall_eigenvalue_const_orth`,
  `Matrix.abs_eigenvalues_le_one_of_nonneg_rowSum`,
  `Matrix.disagreementSpectralRadius_eq_max_abs_eigenvalues₀`.
* `Matrix.mul_consensusProjMatrix_eq`, `Matrix.agentMean`, `Matrix.agentMean_def`,
  `Matrix.agentMean_apply`, `Matrix.agentMean_replicate`,
  `Matrix.consensusCoord_eq_sqrt_card_smul_agentMean`,
  `Matrix.consensusEmbed_consensusCoord_eq_agentMean`, `Matrix.kronIdMap_consensusProjMatrix_eq`,
  `Matrix.agentMean_kronIdMap_of_rowSum`, `Matrix.consensusCoord_kronIdMap_of_rowSum`,
  `Matrix.IsDisagreementBasis.disagreementCoord_kronIdMap_eq`,
  `Matrix.IsDisagreementBasis.norm_disagreementCoord_kronIdMap_le`,
  `Matrix.IsDisagreementBasis.norm_sub_agentMean_eq_norm_disagreementCoord`,
  `Matrix.IsDisagreementBasis.norm_sub_agentMean_kronIdMap_le`,
  `Matrix.IsDisagreementBasis.norm_apply_sub_agentMean_le`.
* `Matrix.IsDisagreementBasis.tendsto_sub_agentMean_of_tendsto_disagreementCoord`,
  `Matrix.tendsto_disagreement_zero_of_vanishing_perturbation`,
  `Matrix.tendsto_disagreement_zero_of_perturbed_averaging`,
  `Matrix.ae_tendsto_disagreement_zero_of_perturbed_averaging`,
  `Matrix.ae_tendsto_consensus_of_perturbed_averaging`,
  `Matrix.ae_tendsto_consensus_of_uniform_perturbed_averaging`,
  `Matrix.tendstoInMeasure_consensus_of_perturbed_averaging`.
* `Matrix.finThreeCycleAvgMatrix`, `Matrix.finThreeCycleAvgMatrix_def`,
  `Matrix.finThreeCycleAvgMatrix_apply`, `Matrix.isHermitian_finThreeCycleAvgMatrix`,
  `Matrix.finThreeCycleAvgMatrix_mulVec_one`,
  `Matrix.finThreeCycleAvgMatrix_disagreementSpectralRadius`,
  `Matrix.finThreeCycleAvgMatrix_perturbed_consensus`, `Matrix.finThreeSignedWeightMatrix`,
  `Matrix.isHermitian_finThreeSignedWeightMatrix`, `Matrix.finThreeSignedWeightMatrix_mulVec_one`,
  `Matrix.finThreeSignedWeightMatrix_not_posSemidef`,
  `Matrix.finThreeSignedWeightMatrix_disagreementSpectralRadius`,
  `Matrix.finThreeSignedWeightMatrix_perturbed_consensus`,
  `Matrix.finThreeIdentity_sharpness_witness`, `Matrix.finThreeSwapMatrix`,
  `Matrix.isHermitian_finThreeSwapMatrix`, `Matrix.finThreeSwapMatrix_sharpness_witness`.

## References

* Vyacheslav Kungurtsev, *Distributed Stochastic Nonsmooth Nonconvex Optimization*,
  arXiv:1911.00844 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Matrix

open Filter MeasureTheory
open scoped InnerProductSpace Topology

/-! ### 1. Disagreement Spectral Radius and Subspace Spectral Bounds -/

section DisagreementSpectralRadius

private lemma posSemidef_sq_sub_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) {b : ℝ} (hb : ∀ i, (hM.eigenvalues i) ^ 2 ≤ b ^ 2) :
    (b ^ 2 • 1 - Mᵀ * M).PosSemidef := by
  let U : Matrix α α ℝ := hM.eigenvectorUnitary
  have hsu : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hus : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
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
  have hdiag : b ^ 2 • (1 : Matrix α α ℝ) = U * diagonal (fun _ ↦ b ^ 2) * star U := by
    calc b ^ 2 • (1 : Matrix α α ℝ) = U * (b ^ 2 • (1 : Matrix α α ℝ)) * star U := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hus]
      _ = U * diagonal (fun _ ↦ b ^ 2) * star U := by
          simp [← diagonal_one, ← diagonal_smul, Pi.smul_def]
  rw [hMM, hdiag, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  exact (IsUnit.posSemidef_star_right_conjugate_iff (U := U) Unitary.isUnit_coe).mpr
    (posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (hb i))

private lemma eigenvectorBasis_dotProduct_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (k : α) :
    (hM.eigenvectorBasis k : α → ℝ) ⬝ᵥ ⇑(hM.eigenvectorBasis k) = 1 := by
  have h : ‖hM.eigenvectorBasis k‖ ^ 2 = 1 := by
    rw [hM.eigenvectorBasis.orthonormal.1 k, one_pow]
  rw [PiLp.norm_sq_eq_of_L2] at h
  simpa [dotProduct, sq] using h

private lemma dotProduct_mulVec_unitary_diag {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℝ) (d y : α → ℝ) :
    y ⬝ᵥ (((U : Matrix α α ℝ) * diagonal d * star (U : Matrix α α ℝ)) *ᵥ y) =
      ∑ k, d k * ((star (U : Matrix α α ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (U : Matrix α α ℝ)ᵀ = star (U : Matrix α α ℝ) := by
    simp [Matrix.star_eq_conjTranspose]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    hUs]
  simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]

private lemma dotProduct_self_eq_sum_star_eigenvectorUnitary {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (y : α → ℝ) :
    y ⬝ᵥ y = ∑ k, ((star (hM.eigenvectorUnitary : Matrix α α ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (star (hM.eigenvectorUnitary : Matrix α α ℝ))ᵀ = hM.eigenvectorUnitary := by
    simp [Matrix.star_eq_conjTranspose]
  have h1 : (star (hM.eigenvectorUnitary : Matrix α α ℝ) *ᵥ y) ⬝ᵥ
      (star (hM.eigenvectorUnitary : Matrix α α ℝ) *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hUs, mulVec_mulVec, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, one_mulVec]
  simpa [dotProduct, sq] using h1.symm

private lemma dotProduct_mulVec_spectral {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (y : α → ℝ) :
    y ⬝ᵥ (M *ᵥ y) =
      ∑ k, hM.eigenvalues k * ((star (hM.eigenvectorUnitary : Matrix α α ℝ) *ᵥ y) k) ^ 2 := by
  have hspec : M = (hM.eigenvectorUnitary : Matrix α α ℝ) * diagonal hM.eigenvalues *
      star (hM.eigenvectorUnitary : Matrix α α ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hM.spectral_theorem
  conv_lhs => rw [hspec]
  exact dotProduct_mulVec_unitary_diag hM.eigenvectorUnitary hM.eigenvalues y

private lemma dotProduct_reducedMatrix_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (R : Matrix ι κ ℝ) (w : κ → ℝ) :
    w ⬝ᵥ ((Rᵀ * A * R) *ᵥ w) = (R *ᵥ w) ⬝ᵥ (A *ᵥ (R *ᵥ w)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Disagreement spectral radius of a Hermitian matrix `W` relative to an orthonormal disagreement
basis `R`, defined as `sup_{j ∈ κ} |λ_j(Rᵀ * W * R)|` (`0` when `κ` is empty). -/
noncomputable def disagreementSpectralRadius (W : Matrix ι ι ℝ) (R : Matrix ι κ ℝ)
    (hW : W.IsHermitian) : ℝ :=
  sSup (Set.range fun j : κ ↦ |(isHermitian_reducedMatrix hW R).eigenvalues j|)

/-- Definitional expansion of `Matrix.disagreementSpectralRadius`. -/
theorem disagreementSpectralRadius_def (W : Matrix ι ι ℝ) (R : Matrix ι κ ℝ)
    (hW : W.IsHermitian) :
    disagreementSpectralRadius W R hW =
      sSup (Set.range fun j : κ ↦ |(isHermitian_reducedMatrix hW R).eigenvalues j|) := rfl

/-- `Matrix.disagreementSpectralRadius` is always nonnegative. -/
theorem disagreementSpectralRadius_nonneg (W : Matrix ι ι ℝ) (R : Matrix ι κ ℝ)
    (hW : W.IsHermitian) : 0 ≤ disagreementSpectralRadius W R hW := by
  rw [disagreementSpectralRadius_def]
  cases isEmpty_or_nonempty κ with
  | inl _ => simp [Set.range_eq_empty]
  | inr hne =>
    obtain ⟨j₀⟩ := hne
    exact (abs_nonneg _).trans
      (le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨j₀, rfl⟩)

/-- On an empty disagreement index type `κ`, `Matrix.disagreementSpectralRadius` vanishes. -/
theorem disagreementSpectralRadius_eq_zero_of_isEmpty [IsEmpty κ] (W : Matrix ι ι ℝ)
    (R : Matrix ι κ ℝ) (hW : W.IsHermitian) : disagreementSpectralRadius W R hW = 0 := by
  simp [disagreementSpectralRadius_def, Set.range_eq_empty]

/-- Every reduced eigenvalue magnitude `|(Rᵀ * W * R).eigenvalues j|` is bounded by
`Matrix.disagreementSpectralRadius W R hW`. -/
theorem abs_eigenvalues_reducedMatrix_le (W : Matrix ι ι ℝ) (R : Matrix ι κ ℝ)
    (hW : W.IsHermitian) (j : κ) :
    |(isHermitian_reducedMatrix hW R).eigenvalues j| ≤ disagreementSpectralRadius W R hW :=
  le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨j, rfl⟩

/-- Characterization of `Matrix.disagreementSpectralRadius W R hW ≤ c` for `c ≥ 0`. -/
theorem disagreementSpectralRadius_le_iff {W : Matrix ι ι ℝ} {R : Matrix ι κ ℝ}
    {hW : W.IsHermitian} {c : ℝ} (hc : 0 ≤ c) :
    disagreementSpectralRadius W R hW ≤ c ↔
      ∀ j : κ, |(isHermitian_reducedMatrix hW R).eigenvalues j| ≤ c := by
  refine ⟨fun h j ↦ (abs_eigenvalues_reducedMatrix_le W R hW j).trans h, fun h ↦ ?_⟩
  rw [disagreementSpectralRadius_def]
  cases isEmpty_or_nonempty κ with
  | inl _ => simp [Set.range_eq_empty, hc]
  | inr hne =>
    obtain ⟨j₀⟩ := hne
    exact csSup_le ⟨_, ⟨j₀, rfl⟩⟩ fun _ ⟨j, hj⟩ ↦ hj ▸ h j

/-- Upper bound `Matrix.disagreementSpectralRadius W R hW ≤ c` from pointwise bounds on all reduced
eigenvalue magnitudes. -/
theorem disagreementSpectralRadius_le_of_forall {W : Matrix ι ι ℝ} {R : Matrix ι κ ℝ}
    {hW : W.IsHermitian} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j : κ, |(isHermitian_reducedMatrix hW R).eigenvalues j| ≤ c) :
    disagreementSpectralRadius W R hW ≤ c :=
  (disagreementSpectralRadius_le_iff hc).mpr h

/-- Lifted Kronecker operator-norm bound on `PiLp 2 fun _ : κ ↦ E` for the reduced matrix
`Rᵀ * W * R`, without requiring positive semidefiniteness or entrywise nonnegativity of `W`. -/
theorem norm_kronIdMap_reducedMatrix_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Matrix ι ι ℝ) (R : Matrix ι κ ℝ) (hW : W.IsHermitian) (w : PiLp 2 fun _ : κ ↦ E) :
    ‖kronIdMap (Rᵀ * W * R) w‖ ≤ disagreementSpectralRadius W R hW * ‖w‖ := by
  let M := Rᵀ * W * R
  let hM := isHermitian_reducedMatrix hW R
  let β := disagreementSpectralRadius W R hW
  have hβ : 0 ≤ β := disagreementSpectralRadius_nonneg W R hW
  have hsq : ∀ j : κ, (hM.eigenvalues j) ^ 2 ≤ β ^ 2 := fun j ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalues_reducedMatrix_le W R hW j) 2
  exact norm_kronIdMap_le_of_mul_transpose hβ (posSemidef_sq_sub_mul_self hM hsq) w

/-- Quadratic-form magnitude bound for `Rᵀ * W * R` controlled by `disagreementSpectralRadius`. -/
theorem abs_dotProduct_reducedMatrix_le (W : Matrix ι ι ℝ) (R : Matrix ι κ ℝ)
    (hW : W.IsHermitian) (w : κ → ℝ) :
    |w ⬝ᵥ ((Rᵀ * W * R) *ᵥ w)| ≤ disagreementSpectralRadius W R hW * (w ⬝ᵥ w) := by
  let hM := isHermitian_reducedMatrix hW R
  rw [dotProduct_mulVec_spectral hM w, dotProduct_self_eq_sum_star_eigenvectorUnitary hM w,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_sq]
  exact mul_le_mul_of_nonneg_right (abs_eigenvalues_reducedMatrix_le W R hW j) (sq_nonneg _)

/-- Rayleigh magnitude bound on disagreement vectors `R *ᵥ w` for an orthonormal disagreement basis
`R`. -/
theorem IsDisagreementBasis.abs_dotProduct_mulVec_le_of_disagreement [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
    (w : κ → ℝ) :
    |(R *ᵥ w) ⬝ᵥ (W *ᵥ (R *ᵥ w))| ≤ disagreementSpectralRadius W R hW * ((R *ᵥ w) ⬝ᵥ (R *ᵥ w)) := by
  rw [← dotProduct_reducedMatrix_eq, hR.dotProduct_mulVec_self]
  exact abs_dotProduct_reducedMatrix_le W R hW w

/-- Rayleigh magnitude bound `|y ⬝ᵥ (W *ᵥ y)| ≤ disagreementSpectralRadius W R hW * (y ⬝ᵥ y)` on
all zero-sum vectors `∑ i, y i = 0`. -/
theorem IsDisagreementBasis.abs_dotProduct_mulVec_le_of_sum_zero [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
    {y : ι → ℝ} (hy : ∑ i, y i = 0) :
    |y ⬝ᵥ (W *ᵥ y)| ≤ disagreementSpectralRadius W R hW * (y ⬝ᵥ y) := by
  have hy_eq : y = R *ᵥ (Rᵀ *ᵥ y) := by
    have hdec := hR.eq_consensus_add_mulVec y
    have hdot : consensusUnitVec ι ⬝ᵥ y = 0 := by
      rw [dotProduct_consensusUnitVec_eq_div, hy, zero_div]
    simpa [hdot] using hdec
  conv_lhs => rw [hy_eq]
  conv_rhs => rw [hy_eq]
  exact hR.abs_dotProduct_mulVec_le_of_disagreement hW (Rᵀ *ᵥ y)

/-- Subspace Rayleigh criterion: if `0 ≤ c` bounds `|y ⬝ᵥ (W *ᵥ y)| ≤ c * (y ⬝ᵥ y)` for all
zero-sum vectors `y`, then `disagreementSpectralRadius W R hW ≤ c`. -/
theorem disagreementSpectralRadius_le_of_spectral [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.IsHermitian) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R) {c : ℝ} (hc : 0 ≤ c)
    (hray : ∀ y : ι → ℝ, (∑ i, y i = 0) → |y ⬝ᵥ (W *ᵥ y)| ≤ c * (y ⬝ᵥ y)) :
    disagreementSpectralRadius W R hW ≤ c := by
  refine disagreementSpectralRadius_le_of_forall hc fun j ↦ ?_
  let hM := isHermitian_reducedMatrix hW R
  let v : κ → ℝ := ⇑(hM.eigenvectorBasis j)
  let y : ι → ℝ := R *ᵥ v
  have hv1 : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_eq_one hM j
  have hsum : ∑ i, y i = 0 := by
    calc ∑ i, (R *ᵥ v) i = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (R *ᵥ v) := by simp [dotProduct]
      _ = (Rᵀ *ᵥ fun _ ↦ 1) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = 0 := by rw [hR.transpose_mulVec_const, zero_dotProduct]
  have hyy : y ⬝ᵥ y = 1 := by rw [hR.dotProduct_mulVec_self, hv1]
  have hyWy : y ⬝ᵥ (W *ᵥ y) = hM.eigenvalues j := by
    rw [← dotProduct_reducedMatrix_eq, hM.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul,
      hv1, mul_one]
  simpa [hyWy, hyy] using hray y hsum

/-- Subspace operator-norm criterion: if `0 ≤ c` satisfies `‖W *ᵥ y‖ ≤ c * ‖y‖` in `L²` for all
zero-sum vectors `y`, then `disagreementSpectralRadius W R hW ≤ c`. -/
theorem disagreementSpectralRadius_le_of_norm_mulVec [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.IsHermitian) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R) {c : ℝ} (hc : 0 ≤ c)
    (hnorm : ∀ y : ι → ℝ, (∑ i, y i = 0) →
      ‖WithLp.toLp 2 (W *ᵥ y)‖ ≤ c * ‖WithLp.toLp 2 y‖) :
    disagreementSpectralRadius W R hW ≤ c := by
  refine disagreementSpectralRadius_le_of_spectral hW hR hc fun y hy ↦ ?_
  have hcs : |y ⬝ᵥ (W *ᵥ y)| ≤ ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 (W *ᵥ y)‖ := by
    have hinner : ⟪WithLp.toLp 2 y, WithLp.toLp 2 (W *ᵥ y)⟫_ℝ = y ⬝ᵥ (W *ᵥ y) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [← hinner]
    exact abs_real_inner_le_norm _ _
  have hsq : ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 y‖ = y ⬝ᵥ y := by
    rw [← sq, PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, sq]
  calc |y ⬝ᵥ (W *ᵥ y)| ≤ ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 (W *ᵥ y)‖ := hcs
    _ ≤ ‖WithLp.toLp 2 y‖ * (c * ‖WithLp.toLp 2 y‖) :=
        mul_le_mul_of_nonneg_left (hnorm y hy) (norm_nonneg _)
    _ = c * (y ⬝ᵥ y) := by rw [← hsq]; ring

/-- Basis invariance of `Matrix.disagreementSpectralRadius` across any two orthonormal
disagreement bases `R₁` and `R₂` (even with distinct column index types `κ₁`, `κ₂`). -/
theorem disagreementSpectralRadius_eq [DecidableEq ι] {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂] (W : Matrix ι ι ℝ) (hW : W.IsHermitian)
    {R₁ : Matrix ι κ₁ ℝ} (hR₁ : IsDisagreementBasis R₁)
    {R₂ : Matrix ι κ₂ ℝ} (hR₂ : IsDisagreementBasis R₂) :
    disagreementSpectralRadius W R₁ hW = disagreementSpectralRadius W R₂ hW :=
  le_antisymm
    (disagreementSpectralRadius_le_of_spectral hW hR₁
      (disagreementSpectralRadius_nonneg W R₂ hW)
      fun _ hy ↦ hR₂.abs_dotProduct_mulVec_le_of_sum_zero hW hy)
    (disagreementSpectralRadius_le_of_spectral hW hR₂
      (disagreementSpectralRadius_nonneg W R₁ hW)
      fun _ hy ↦ hR₁.abs_dotProduct_mulVec_le_of_sum_zero hW hy)

/-- Every eigenpair of `Rᵀ * W * R` lifts via `R` to a unit zero-sum eigenpair of `W` when
`W *ᵥ 1 = 1` and `W` is Hermitian. -/
theorem IsDisagreementBasis.mulVec_eigenvectorBasis_reducedMatrix [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R) (j : κ) :
    let u : ι → ℝ := R *ᵥ ⇑((isHermitian_reducedMatrix hW R).eigenvectorBasis j)
    u ⬝ᵥ u = 1 ∧ u ≠ 0 ∧ (∑ i, u i = 0) ∧
      W *ᵥ u = (isHermitian_reducedMatrix hW R).eigenvalues j • u := by
  let hM := isHermitian_reducedMatrix hW R
  let v : κ → ℝ := ⇑(hM.eigenvectorBasis j)
  let u : ι → ℝ := R *ᵥ v
  have huu : u ⬝ᵥ u = 1 := by
    rw [hR.dotProduct_mulVec_self]
    exact eigenvectorBasis_dotProduct_eq_one hM j
  have hune : u ≠ 0 := fun h0 ↦ by simp [h0] at huu
  have husum : ∑ i, u i = 0 := by
    calc ∑ i, (R *ᵥ v) i = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (R *ᵥ v) := by simp [dotProduct]
      _ = (Rᵀ *ᵥ fun _ ↦ 1) ⬝ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = 0 := by rw [hR.transpose_mulVec_const, zero_dotProduct]
  have hWusum : ∑ i, (W *ᵥ u) i = 0 := by
    calc ∑ i, (W *ᵥ u) i = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (W *ᵥ u) := by simp [dotProduct]
      _ = (Wᵀ *ᵥ fun _ ↦ 1) ⬝ᵥ u := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = (fun _ ↦ (1 : ℝ)) ⬝ᵥ u := by rw [hW.isSymm, hW1]
      _ = 0 := by simpa [dotProduct] using husum
  have hproj : consensusProjMatrix ι *ᵥ (W *ᵥ u) = W *ᵥ u := by
    ext i; rw [consensusProjMatrix_mulVec_apply, hWusum, zero_div, sub_zero]
  have hWu : W *ᵥ u = hM.eigenvalues j • u := by
    calc W *ᵥ u = consensusProjMatrix ι *ᵥ (W *ᵥ u) := hproj.symm
      _ = (R * Rᵀ) *ᵥ (W *ᵥ (R *ᵥ v)) := by rw [hR.mul_transpose]
      _ = R *ᵥ ((Rᵀ * W * R) *ᵥ v) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = R *ᵥ (hM.eigenvalues j • v) := by rw [hM.mulVec_eigenvectorBasis]
      _ = hM.eigenvalues j • u := by rw [mulVec_smul]
  exact ⟨huu, hune, husum, hWu⟩

/-- If `0 ≤ c` bounds `|μ|` for every nonzero zero-sum eigenvector of a Hermitian matrix `W` with
`W *ᵥ 1 = 1`, then `disagreementSpectralRadius W R hW ≤ c`. -/
theorem disagreementSpectralRadius_le_of_forall_eigenvalue_const_orth [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R) {c : ℝ} (hc : 0 ≤ c)
    (heig : ∀ (u : ι → ℝ) (μ : ℝ), u ≠ 0 → (∑ i, u i = 0) → W *ᵥ u = μ • u → |μ| ≤ c) :
    disagreementSpectralRadius W R hW ≤ c := by
  refine disagreementSpectralRadius_le_of_forall hc fun j ↦ ?_
  obtain ⟨_, hune, husum, hWu⟩ := hR.mulVec_eigenvectorBasis_reducedMatrix hW hW1 j
  exact heig _ _ hune husum hWu

/-- Every eigenvalue of a nonnegative Hermitian row-sum-one matrix has absolute value at most
`1`. -/
theorem abs_eigenvalues_le_one_of_nonneg_rowSum [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W.IsHermitian) (hW_nn : ∀ i j, 0 ≤ W i j) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (i : ι) : |hW.eigenvalues i| ≤ 1 := by
  let v : ι → ℝ := ⇑(hW.eigenvectorBasis i)
  have hvv : v ⬝ᵥ v = 1 := eigenvectorBasis_dotProduct_eq_one hW i
  have hne : ∃ j : ι, v j ≠ 0 := by
    by_contra hz; push Not at hz
    have h0 : v ⬝ᵥ v = 0 := by simp [dotProduct, hz]
    linarith
  obtain ⟨j₁, _⟩ := hne
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ |v j|) ⟨j₁, Finset.mem_univ j₁⟩
  have hvpos : 0 < |v j₀| := by
    by_contra hle; push Not at hle
    have hj0 : |v j₀| = 0 := le_antisymm hle (abs_nonneg _)
    have hall : ∀ j, v j = 0 := fun j ↦ abs_eq_zero.mp (le_antisymm
      (hj₀ j (Finset.mem_univ j) |>.trans hj0.le) (abs_nonneg _))
    have h0 : v ⬝ᵥ v = 0 := by simp [dotProduct, hall]
    linarith
  have hmul : |hW.eigenvalues i| * |v j₀| ≤ 1 * |v j₀| := by
    have hrow : ∑ k, W j₀ k = 1 := by simpa [mulVec, dotProduct] using congrFun hW1 j₀
    calc |hW.eigenvalues i| * |v j₀| = |(hW.eigenvalues i • v) j₀| := by simp [abs_mul]
      _ = |(W *ᵥ v) j₀| := by rw [hW.mulVec_eigenvectorBasis]
      _ = |∑ k, W j₀ k * v k| := rfl
      _ ≤ ∑ k, |W j₀ k * v k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, W j₀ k * |v k| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hW_nn j₀ k)]
      _ ≤ ∑ k, W j₀ k * |v j₀| := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hj₀ k (Finset.mem_univ k)) (hW_nn j₀ k)
      _ = (∑ k, W j₀ k) * |v j₀| := by rw [Finset.sum_mul]
      _ = 1 * |v j₀| := by rw [hrow]
  exact le_of_mul_le_mul_right hmul hvpos

/-- Exact spectral formula: when `1 < card ι`, `W` is Hermitian with `W *ᵥ 1 = 1`, and all
eigenvalues of `W` satisfy `hW.eigenvalues i ≤ 1`, `disagreementSpectralRadius W R hW` equals
`max |λ₁(W)| |λ_min(W)|`. -/
theorem disagreementSpectralRadius_eq_max_abs_eigenvalues₀ [DecidableEq ι]
    (hcard : 1 < Fintype.card ι) {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
    (hle : ∀ i : ι, hW.eigenvalues i ≤ 1) :
    disagreementSpectralRadius W R hW =
      max |hW.eigenvalues₀ ⟨1, hcard⟩|
        |hW.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt (by omega) zero_lt_one⟩| := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let r := consensusUnitVec ι
  let U : Matrix ι ι ℝ := hW.eigenvectorUnitary
  let k0 : Fin (Fintype.card ι) := ⟨0, by omega⟩
  let k1 : Fin (Fintype.card ι) := ⟨1, hcard⟩
  let klast : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  let M_max := max |hW.eigenvalues₀ k1| |hW.eigenvalues₀ klast|
  have hMnn : 0 ≤ M_max := le_max_of_le_left (abs_nonneg _)
  have heig (k : Fin (Fintype.card ι)) : hW.eigenvalues (e k) = hW.eigenvalues₀ k := by
    simp [e, IsHermitian.eigenvalues]
  have hWr : W *ᵥ r = r := by
    dsimp [r, consensusUnitVec_def]
    rw [mulVec_smul, hW1]
  have hr_sum_sq : ∑ i, ((star U *ᵥ r) i) ^ 2 = 1 := by
    rw [← dotProduct_self_eq_sum_star_eigenvectorUnitary hW r]
    exact consensusUnitVec_dotProduct_self
  have hr_quad : ∑ i, hW.eigenvalues i * ((star U *ᵥ r) i) ^ 2 = 1 := by
    rw [← dotProduct_mulVec_spectral hW r, hWr]
    exact consensusUnitVec_dotProduct_self
  have hcomp_zero : ∀ i, hW.eigenvalues i < 1 → (star U *ᵥ r) i = 0 := fun i hi ↦ by
    have hdiff : ∑ j, (1 - hW.eigenvalues j) * ((star U *ᵥ r) j) ^ 2 = 0 := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hr_sum_sq, hr_quad, sub_self]
    have hge := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hle j)) (sq_nonneg _)).mp hdiff i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hge).resolve_left (sub_pos.mpr hi).ne')
  have hupper : disagreementSpectralRadius W R hW ≤ M_max := by
    refine disagreementSpectralRadius_le_of_spectral hW hR hMnn fun y hy ↦ ?_
    rw [dotProduct_mulVec_spectral hW y, dotProduct_self_eq_sum_star_eigenvectorUnitary hW y,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_sq]
    by_cases h1 : hW.eigenvalues₀ k1 = 1
    · have hi_le : |hW.eigenvalues i| ≤ M_max := by
        rw [abs_le]
        constructor
        · have hmin : hW.eigenvalues₀ klast ≤ hW.eigenvalues i := by
            change hW.eigenvalues₀ klast ≤ hW.eigenvalues₀ (e.symm i)
            exact hW.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm i).isLt)
          have hneg : -M_max ≤ hW.eigenvalues₀ klast := by
            linarith [neg_le_abs (hW.eigenvalues₀ klast),
              le_max_right |hW.eigenvalues₀ k1| |hW.eigenvalues₀ klast|]
          linarith
        · have h1M : 1 ≤ M_max := by
            dsimp [M_max]
            rw [h1, abs_one]
            exact le_max_left _ _
          linarith [hle i]
      exact mul_le_mul_of_nonneg_right hi_le (sq_nonneg _)
    · have hlt1 : hW.eigenvalues₀ k1 < 1 := lt_of_le_of_ne (heig k1 ▸ hle _) h1
      by_cases hi0 : e.symm i = k0
      · have hother : ∀ j, j ≠ e k0 → (star U *ᵥ r) j = 0 := fun j hj ↦ by
          refine hcomp_zero j ?_
          have h1j : 1 ≤ (e.symm j).val := by
            have hne0 : e.symm j ≠ k0 := fun h0 ↦ hj (by rw [← h0]; simp)
            exact Nat.pos_of_ne_zero fun hz ↦ hne0 (Fin.ext hz)
          change hW.eigenvalues₀ (e.symm j) < 1
          exact (hW.eigenvalues₀_antitone (Fin.le_def.mpr h1j)).trans_lt hlt1
        have hsq0 : ((star U *ᵥ r) (e k0)) ^ 2 = 1 := by
          rw [← hr_sum_sq]
          symm
          exact Finset.sum_eq_single (e k0) (fun j _ hj ↦ by simp [hother j hj])
            (fun h ↦ (h (Finset.mem_univ _)).elim)
        have hry0 : r ⬝ᵥ y = 0 := by
          rw [dotProduct_consensusUnitVec_eq_div, hy, zero_div]
        have hdot_eq : (star U *ᵥ r) ⬝ᵥ (star U *ᵥ y) = r ⬝ᵥ y := by
          have hUs : (star U)ᵀ = U := by simp [U, Matrix.star_eq_conjTranspose]
          rw [dotProduct_mulVec, ← mulVec_transpose, hUs, mulVec_mulVec, ← Unitary.coe_star,
            Unitary.coe_mul_star_self, one_mulVec]
        have hmul0 : (star U *ᵥ r) (e k0) * (star U *ᵥ y) (e k0) = 0 := by
          calc (star U *ᵥ r) (e k0) * (star U *ᵥ y) (e k0)
              = ∑ j, (star U *ᵥ r) j * (star U *ᵥ y) j := by
                  symm
                  exact Finset.sum_eq_single (e k0) (fun j _ hj ↦ by simp [hother j hj])
                    (fun h ↦ (h (Finset.mem_univ _)).elim)
            _ = (star U *ᵥ r) ⬝ᵥ (star U *ᵥ y) := rfl
            _ = r ⬝ᵥ y := hdot_eq
            _ = 0 := hry0
        have hr0ne : (star U *ᵥ r) (e k0) ≠ 0 := fun h0 ↦ by
          rw [h0] at hsq0; norm_num at hsq0
        have hy0 : (star U *ᵥ y) (e k0) = 0 := (mul_eq_zero.mp hmul0).resolve_left hr0ne
        have hi_eq : i = e k0 := by rw [← hi0]; simp
        rw [hi_eq]
        change |hW.eigenvalues (e k0)| * (star U *ᵥ y) (e k0) ^ 2 ≤
          M_max * (star U *ᵥ y) (e k0) ^ 2
        rw [hy0]
        simp
      · have h1i : 1 ≤ (e.symm i).val :=
          Nat.pos_of_ne_zero fun hz ↦ hi0 (Fin.ext hz)
        have hi_bnd : |hW.eigenvalues i| ≤ M_max := by
          change |hW.eigenvalues₀ (e.symm i)| ≤ M_max
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · have hmin : hW.eigenvalues₀ klast ≤ hW.eigenvalues₀ (e.symm i) :=
              hW.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm i).isLt)
            linarith [neg_le_abs (hW.eigenvalues₀ klast),
              le_max_right |hW.eigenvalues₀ k1| |hW.eigenvalues₀ klast|]
          · have hmax : hW.eigenvalues₀ (e.symm i) ≤ hW.eigenvalues₀ k1 :=
              hW.eigenvalues₀_antitone (Fin.le_def.mpr h1i)
            linarith [le_abs_self (hW.eigenvalues₀ k1),
              le_max_left |hW.eigenvalues₀ k1| |hW.eigenvalues₀ klast|]
        exact mul_le_mul_of_nonneg_right hi_bnd (sq_nonneg _)
  have hlower_k : ∀ k : Fin (Fintype.card ι), 0 < k.val →
      |hW.eigenvalues₀ k| ≤ disagreementSpectralRadius W R hW := fun k hkpos ↦ by
    have h01 : hW.eigenvalues₀ k0 = 1 := by
      refine le_antisymm (heig k0 ▸ hle _) ?_
      calc 1 = ∑ i, hW.eigenvalues i * ((star U *ᵥ r) i) ^ 2 := hr_quad.symm
        _ ≤ ∑ i, hW.eigenvalues₀ k0 * ((star U *ᵥ r) i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            change hW.eigenvalues₀ (e.symm i) ≤ hW.eigenvalues₀ k0
            exact hW.eigenvalues₀_antitone (Fin.zero_le _)
        _ = hW.eigenvalues₀ k0 := by rw [← Finset.mul_sum, hr_sum_sq, mul_one]
    have hsum_zero_of_dot : ∀ u : ι → ℝ, r ⬝ᵥ u = 0 → ∑ i, u i = 0 := fun u hu ↦ by
      rw [dotProduct_consensusUnitVec_eq_div, div_eq_zero_iff] at hu
      exact hu.resolve_right (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    by_cases hlt : hW.eigenvalues₀ k < 1
    · let b : ι → ℝ := ⇑(hW.eigenvectorBasis (e k))
      have hrb : r ⬝ᵥ b = 0 := by
        have hc0 : (star U *ᵥ r) (e k) = 0 := hcomp_zero (e k) (by rwa [heig k])
        have hUs : (star U *ᵥ r) (e k) = r ⬝ᵥ b := by
          simp [U, b, mulVec, dotProduct, mul_comm]
        rwa [← hUs]
      have hbb : b ⬝ᵥ b = 1 := eigenvectorBasis_dotProduct_eq_one hW (e k)
      have hbWb : b ⬝ᵥ (W *ᵥ b) = hW.eigenvalues₀ k := by
        rw [hW.mulVec_eigenvectorBasis, heig k, dotProduct_smul, smul_eq_mul, hbb, mul_one]
      have hle' := hR.abs_dotProduct_mulVec_le_of_sum_zero hW (hsum_zero_of_dot b hrb)
      simpa [hbWb, hbb] using hle'
    · have hk1 : hW.eigenvalues₀ k = 1 :=
        le_antisymm (heig k ▸ hle (e k)) (not_lt.mp hlt)
      let b0 : ι → ℝ := ⇑(hW.eigenvectorBasis (e k0))
      let bk : ι → ℝ := ⇑(hW.eigenvectorBasis (e k))
      have hb00 : b0 ⬝ᵥ b0 = 1 := eigenvectorBasis_dotProduct_eq_one hW (e k0)
      have hbkk : bk ⬝ᵥ bk = 1 := eigenvectorBasis_dotProduct_eq_one hW (e k)
      have hb0k : b0 ⬝ᵥ bk = 0 := by
        have hne_ek : e k0 ≠ e k := e.injective.ne (Fin.ne_of_lt hkpos)
        simpa [b0, bk, PiLp.inner_apply, dotProduct, mul_comm] using
          hW.eigenvectorBasis.orthonormal.2 hne_ek
      have hbk0 : bk ⬝ᵥ b0 = 0 := by rw [dotProduct_comm, hb0k]
      let α0 : ℝ := r ⬝ᵥ b0
      let αk : ℝ := r ⬝ᵥ bk
      by_cases hαk : αk = 0
      · have hle' := hR.abs_dotProduct_mulVec_le_of_sum_zero hW (hsum_zero_of_dot bk hαk)
        have hbWb : bk ⬝ᵥ (W *ᵥ bk) = 1 := by
          rw [hW.mulVec_eigenvectorBasis, heig k, hk1, one_smul, hbkk]
        simpa [hk1, hbWb, hbkk] using hle'
      · let u : ι → ℝ := αk • b0 - α0 • bk
        have hru : r ⬝ᵥ u = 0 := by
          simp [u, α0, αk, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
        have huu : u ⬝ᵥ u = αk ^ 2 + α0 ^ 2 := by
          simp [u, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, hb00, hbkk, hb0k, hbk0]; ring
        have hu_pos : 0 < u ⬝ᵥ u := by rw [huu]; positivity
        have hWu : W *ᵥ u = u := by
          dsimp [u, b0, bk]
          rw [mulVec_sub, mulVec_smul, mulVec_smul, hW.mulVec_eigenvectorBasis,
            hW.mulVec_eigenvectorBasis, heig k0, heig k, h01, hk1, one_smul, one_smul]
        have hle' := hR.abs_dotProduct_mulVec_le_of_sum_zero hW (hsum_zero_of_dot u hru)
        rw [hWu, abs_of_pos hu_pos] at hle'
        have h1le : 1 * (u ⬝ᵥ u) ≤ disagreementSpectralRadius W R hW * (u ⬝ᵥ u) := by
          simpa [one_mul] using hle'
        have h1le' := le_of_mul_le_mul_right h1le hu_pos
        simpa [hk1] using h1le'
  exact le_antisymm hupper
    (max_le (hlower_k k1 (by simp [k1]))
      (hlower_k klast (by simp [klast]; omega)))

end DisagreementSpectralRadius

/-! ### 2. Centering Commutation, Agent Mean Invariance, and Disagreement Contraction -/

section ConsensusContraction

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Fintype κ]

/-- A Hermitian matrix `W` with `W *ᵥ 1 = 1` commutes with `Matrix.consensusProjMatrix ι`, and both
products equal `W - (Fintype.card ι : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ 1)`. -/
theorem mul_consensusProjMatrix_eq [DecidableEq ι] {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) :
    W * consensusProjMatrix ι = consensusProjMatrix ι * W := by
  let J : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ 1
  have hWJ : W * J = J := by
    ext i j
    simpa [Matrix.mul_apply, J, mulVec, dotProduct] using congrFun hW1 i
  have hJW : J * W = J := by
    ext i j
    have hsym : ∀ a b, W a b = W b a := fun a b ↦ congrFun (congrFun hW.isSymm b) a
    have hrow : ∑ k, W k j = 1 := by
      simp_rw [hsym _ j]
      simpa [mulVec, dotProduct] using congrFun hW1 j
    simpa [Matrix.mul_apply, J] using hrow
  rw [consensusProjMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, hWJ, hJW]

/-- Agent mean `(Fintype.card ι : ℝ)⁻¹ • ∑ i, x i` on `PiLp 2 fun _ : ι ↦ E` (`0` if `ι` is
empty). -/
noncomputable def agentMean (x : PiLp 2 fun _ : ι ↦ E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, x i

/-- Definitional expansion of `Matrix.agentMean`. -/
theorem agentMean_def (x : PiLp 2 fun _ : ι ↦ E) :
    agentMean x = (Fintype.card ι : ℝ)⁻¹ • ∑ i, x i := rfl

@[simp, grind =] theorem agentMean_apply (x : PiLp 2 fun _ : ι ↦ E) :
    agentMean x = (Fintype.card ι : ℝ)⁻¹ • ∑ i, x i := rfl

/-- `Matrix.agentMean` of a constant vector `fun _ ↦ z` on a nonempty finite index type equals `z`.
-/
theorem agentMean_replicate [Nonempty ι] (z : E) :
    agentMean (WithLp.toLp 2 fun _ : ι ↦ z) = z := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [agentMean_apply]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- Exact scaling relation `consensusCoord x = √(card ι) • agentMean x`. -/
theorem consensusCoord_eq_sqrt_card_smul_agentMean (x : PiLp 2 fun _ : ι ↦ E) :
    consensusCoord x = Real.sqrt (Fintype.card ι) • agentMean x := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [consensusCoord_apply, agentMean_apply]
  | inr _ =>
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hsq : Real.sqrt (Fintype.card ι) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hcoeff : Real.sqrt (Fintype.card ι) * (Fintype.card ι : ℝ)⁻¹ =
        (Real.sqrt (Fintype.card ι))⁻¹ := by
      calc Real.sqrt (Fintype.card ι) * (Fintype.card ι : ℝ)⁻¹
          = Real.sqrt (Fintype.card ι) *
              (Real.sqrt (Fintype.card ι) * Real.sqrt (Fintype.card ι))⁻¹ := by
              rw [Real.mul_self_sqrt hpos.le]
        _ = (Real.sqrt (Fintype.card ι) * (Real.sqrt (Fintype.card ι))⁻¹) *
              (Real.sqrt (Fintype.card ι))⁻¹ := by rw [mul_inv]; ring
        _ = (Real.sqrt (Fintype.card ι))⁻¹ := by rw [mul_inv_cancel₀ hsq, one_mul]
    simp only [consensusCoord_apply, consensusUnitVec_apply, agentMean_apply, ← Finset.smul_sum,
      smul_smul, hcoeff]

/-- On `PiLp 2 fun _ : ι ↦ E`, `consensusEmbed (consensusCoord x)` equals the constant vector at
`agentMean x`. -/
theorem consensusEmbed_consensusCoord_eq_agentMean (x : PiLp 2 fun _ : ι ↦ E) :
    consensusEmbed (consensusCoord x) = WithLp.toLp 2 fun _ : ι ↦ agentMean x := by
  ext i
  cases isEmpty_or_nonempty ι with
  | inl _ => exact isEmptyElim i
  | inr _ =>
    have hsq : Real.sqrt (Fintype.card ι) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    rw [consensusEmbed_apply, consensusCoord_eq_sqrt_card_smul_agentMean, consensusUnitVec_apply,
      smul_smul, inv_mul_cancel₀ hsq, one_smul]

/-- `kronIdMap (consensusProjMatrix ι) x` centers `x` by subtracting `agentMean x` at every
coordinate. -/
theorem kronIdMap_consensusProjMatrix_eq [DecidableEq ι] (x : PiLp 2 fun _ : ι ↦ E) :
    kronIdMap (consensusProjMatrix ι) x = x - WithLp.toLp 2 fun _ : ι ↦ agentMean x := by
  ext i
  simp [kronIdMap_apply, consensusProjMatrix_apply, sub_smul, ite_smul, Finset.sum_sub_distrib,
    ← Finset.smul_sum, agentMean_apply]

/-- Agent-mean invariance under `kronIdMap W` for Hermitian row-sum-one matrices `W`. -/
theorem agentMean_kronIdMap_of_rowSum {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (x : PiLp 2 fun _ : ι ↦ E) :
    agentMean (kronIdMap W x) = agentMean x := by
  have hsym : ∀ a b, W a b = W b a := fun a b ↦ congrFun (congrFun hW.isSymm b) a
  have hcol : ∀ j, ∑ i, W i j = 1 := fun j ↦ by
    simp_rw [hsym _ j]
    simpa [mulVec, dotProduct] using congrFun hW1 j
  have hsum : ∑ i, kronIdMap W x i = ∑ j, x j := by
    simp only [kronIdMap_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul, hcol j, one_smul]
  simp only [agentMean_apply, hsum]

/-- Consensus-coordinate invariance under `kronIdMap W` for Hermitian row-sum-one matrices `W`. -/
theorem consensusCoord_kronIdMap_of_rowSum {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (x : PiLp 2 fun _ : ι ↦ E) :
    consensusCoord (kronIdMap W x) = consensusCoord x := by
  rw [consensusCoord_eq_sqrt_card_smul_agentMean, consensusCoord_eq_sqrt_card_smul_agentMean,
    agentMean_kronIdMap_of_rowSum hW hW1]

namespace IsDisagreementBasis

variable [DecidableEq ι] [DecidableEq κ] {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
include hR

/-- Intertwining identity `disagreementCoord R (kronIdMap W x) =
kronIdMap (Rᵀ * W * R) (disagreementCoord R x)` for Hermitian row-sum-one `W`. -/
theorem disagreementCoord_kronIdMap_eq {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (x : PiLp 2 fun _ : ι ↦ E) :
    disagreementCoord R (kronIdMap W x) = kronIdMap (Rᵀ * W * R) (disagreementCoord R x) := by
  rw [disagreementCoord_def, kronIdCLM_apply, kronIdCLM_apply, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← kronIdMap_mul, ← kronIdMap_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    hR.mul_transpose, mul_consensusProjMatrix_eq hW hW1, ← hR.mul_transpose,
    ← Matrix.mul_assoc Rᵀ, ← Matrix.mul_assoc Rᵀ, hR.transpose_mul_self, Matrix.one_mul]

/-- Disagreement-coordinate contraction `‖disagreementCoord R (kronIdMap W x)‖ ≤
disagreementSpectralRadius W R hW * ‖disagreementCoord R x‖`. -/
theorem norm_disagreementCoord_kronIdMap_le {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖disagreementCoord R (kronIdMap W x)‖ ≤
      disagreementSpectralRadius W R hW * ‖disagreementCoord R x‖ := by
  rw [hR.disagreementCoord_kronIdMap_eq hW hW1]
  exact norm_kronIdMap_reducedMatrix_le W R hW _

/-- Isometric identification `‖x - WithLp.toLp 2 (fun _ ↦ agentMean x)‖ =
‖disagreementCoord R x‖`. -/
theorem norm_sub_agentMean_eq_norm_disagreementCoord (x : PiLp 2 fun _ : ι ↦ E) :
    ‖x - WithLp.toLp 2 (fun _ ↦ agentMean x)‖ = ‖disagreementCoord R x‖ := by
  have hdiff : x - WithLp.toLp 2 (fun _ ↦ agentMean x) = kronIdMap R (disagreementCoord R x) := by
    rw [← consensusEmbed_consensusCoord_eq_agentMean]
    exact sub_eq_of_eq_add' (hR.eq_consensusEmbed_add x)
  rw [hdiff, norm_kronIdMap_eq_of_isDisagreementBasis hR]

/-- Centered `L²` disagreement contraction `‖kronIdMap W x - WithLp.toLp 2 (fun _ ↦ agentMean x)‖
≤ disagreementSpectralRadius W R hW * ‖x - WithLp.toLp 2 (fun _ ↦ agentMean x)‖`. -/
theorem norm_sub_agentMean_kronIdMap_le {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖kronIdMap W x - WithLp.toLp 2 (fun _ ↦ agentMean x)‖ ≤
      disagreementSpectralRadius W R hW * ‖x - WithLp.toLp 2 (fun _ ↦ agentMean x)‖ := by
  conv_lhs => rw [← agentMean_kronIdMap_of_rowSum hW hW1 x]
  rw [hR.norm_sub_agentMean_eq_norm_disagreementCoord,
    hR.norm_sub_agentMean_eq_norm_disagreementCoord]
  exact hR.norm_disagreementCoord_kronIdMap_le hW hW1 x

/-- Every individual agent's deviation from `agentMean x` is bounded by `‖disagreementCoord R x‖`.
-/
theorem norm_apply_sub_agentMean_le (x : PiLp 2 fun _ : ι ↦ E) (i : ι) :
    ‖x i - agentMean x‖ ≤ ‖disagreementCoord R x‖ := by
  rw [← hR.norm_sub_agentMean_eq_norm_disagreementCoord]
  exact PiLp.norm_apply_le (x - WithLp.toLp 2 fun _ ↦ agentMean x) i

end IsDisagreementBasis

end ConsensusContraction

/-! ### 3. Deterministic and Almost-Sure Perturbed Consensus Tracking -/

section PerturbedConvergence

private lemma tendsto_zero_of_linear_contraction_add {u c : ℕ → ℝ} {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hu : ∀ k, 0 ≤ u k) (hc : Tendsto c atTop (𝓝 0))
    (hrec : ∀ k, u (k + 1) ≤ β * u k + c k) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hδ : 0 < (1 - β) * ε / 2 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc ((1 - β) * ε / 2) hδ
  have hshift : ∀ m : ℕ, u (N + m) ≤ β ^ m * u N + ε / 2 := fun m ↦ by
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      have hcNm : c (N + m) ≤ (1 - β) * ε / 2 := by
        have habs := hN (N + m) (Nat.le_add_right N m)
        rw [Real.dist_eq, sub_zero] at habs
        exact (le_abs_self _).trans habs.le
      calc u (N + (m + 1)) = u ((N + m) + 1) := by ring_nf
        _ ≤ β * u (N + m) + c (N + m) := hrec (N + m)
        _ ≤ β * (β ^ m * u N + ε / 2) + (1 - β) * ε / 2 :=
            add_le_add (mul_le_mul_of_nonneg_left ih hβ₀) hcNm
        _ = β ^ (m + 1) * u N + ε / 2 := by rw [pow_succ']; ring
  have hpow : Tendsto (fun m : ℕ ↦ β ^ m * u N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const (u N)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (half_pos hε)
  refine ⟨N + M, fun k hk ↦ ?_⟩
  have hmk : M ≤ k - N := Nat.le_sub_of_add_le' hk
  have hpow_lt : β ^ (k - N) * u N < ε / 2 := by
    have hdist := hM (k - N) hmk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hβ₀ _) (hu N))] at hdist
    exact hdist
  have huk := hshift (k - N)
  rw [Nat.add_sub_of_le (Nat.le_of_add_right_le hk)] at huk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu k)]
  linarith

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Convergence of `‖disagreementCoord R (x k)‖ → 0` implies agentwise convergence
`x k i - agentMean (x k) → 0` for every agent `i`. -/
theorem IsDisagreementBasis.tendsto_sub_agentMean_of_tendsto_disagreementCoord
    {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R) {x : ℕ → PiLp 2 fun _ : ι ↦ E}
    (hx : Tendsto (fun k ↦ ‖disagreementCoord R (x k)‖) atTop (𝓝 0)) (i : ι) :
    Tendsto (fun k ↦ x k i - agentMean (x k)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hx (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
  exact hR.norm_apply_sub_agentMean_le (x k) i

/-- Deterministic perturbed consensus under vanishing perturbations `‖p k‖ → 0`:
if `x (k + 1) = kronIdMap W (x k - p k)` with `disagreementSpectralRadius W R hW ≤ β < 1`, then
both `‖disagreementCoord R (x k)‖ → 0` and `x k i - agentMean (x k) → 0` for all `i`. -/
theorem tendsto_disagreement_zero_of_vanishing_perturbation {W : Matrix ι ι ℝ}
    (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix ι κ ℝ}
    (hR : IsDisagreementBasis R) {β : ℝ} (hβ₁ : β < 1)
    (hspec : disagreementSpectralRadius W R hW ≤ β) {x p : ℕ → PiLp 2 fun _ : ι ↦ E}
    (hx : ∀ k, x (k + 1) = kronIdMap W (x k - p k))
    (hp : Tendsto (fun k ↦ ‖p k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖disagreementCoord R (x k)‖) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ x k i - agentMean (x k)) atTop (𝓝 0) := by
  have hβ₀ : 0 ≤ β := (disagreementSpectralRadius_nonneg W R hW).trans hspec
  have hnorm : Tendsto (fun k ↦ ‖disagreementCoord R (x k)‖) atTop (𝓝 0) := by
    refine tendsto_zero_of_linear_contraction_add hβ₀ hβ₁ (fun _ ↦ norm_nonneg _)
      (by simpa using hp.const_mul β) fun k ↦ ?_
    rw [hx k]
    calc ‖disagreementCoord R (kronIdMap W (x k - p k))‖
        ≤ disagreementSpectralRadius W R hW * ‖disagreementCoord R (x k - p k)‖ :=
          hR.norm_disagreementCoord_kronIdMap_le hW hW1 (x k - p k)
      _ ≤ β * ‖disagreementCoord R (x k) - disagreementCoord R (p k)‖ := by
          rw [map_sub]
          exact mul_le_mul_of_nonneg_right hspec (norm_nonneg _)
      _ ≤ β * (‖disagreementCoord R (x k)‖ + ‖disagreementCoord R (p k)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hβ₀
      _ ≤ β * (‖disagreementCoord R (x k)‖ + ‖p k‖) := by
          gcongr
          rw [disagreementCoord_def, kronIdCLM_apply]
          exact norm_kronIdMap_transpose_le hR (p k)
      _ = β * ‖disagreementCoord R (x k)‖ + β * ‖p k‖ := by ring
  exact ⟨hnorm, fun i ↦ hR.tendsto_sub_agentMean_of_tendsto_disagreementCoord hnorm i⟩

/-- Deterministic perturbed consensus tracking: if `x (k + 1) = kronIdMap W (x k - γ k • y k)`
with symmetric row-sum-one `W` having `disagreementSpectralRadius W R hW ≤ β < 1`, nonnegative
vanishing step sizes `γ k → 0`, and bounded perturbations `‖y k‖ ≤ B`, then the disagreement norm
and every agent's deviation from `agentMean` converge to `0`. -/
theorem tendsto_disagreement_zero_of_perturbed_averaging {W : Matrix ι ι ℝ}
    (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix ι κ ℝ}
    (hR : IsDisagreementBasis R) {β B : ℝ} (hβ₁ : β < 1)
    (hspec : disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ} (hγ₀ : ∀ k, 0 ≤ γ k)
    (hγ_lim : Tendsto γ atTop (𝓝 0)) {x y : ℕ → PiLp 2 fun _ : ι ↦ E}
    (hx : ∀ k, x (k + 1) = kronIdMap W (x k - γ k • y k)) (hy : ∀ k, ‖y k‖ ≤ B) :
    Tendsto (fun k ↦ ‖disagreementCoord R (x k)‖) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ x k i - agentMean (x k)) atTop (𝓝 0) := by
  have hB : 0 ≤ B := (norm_nonneg (y 0)).trans (hy 0)
  have hp : Tendsto (fun k ↦ ‖γ k • y k‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hγ_lim.mul_const B) (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hγ₀ k)]
    exact mul_le_mul_of_nonneg_left (hy k) (hγ₀ k)
  exact tendsto_disagreement_zero_of_vanishing_perturbation hW hW1 hR hβ₁ hspec hx hp

/-- Almost-sure disagreement and agentwise consensus convergence for stochastic perturbed averaging
under almost-everywhere trajectory boundedness of the perturbations `y k ω`. -/
theorem ae_tendsto_disagreement_zero_of_perturbed_averaging {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
    {β : ℝ} (hβ₁ : β < 1) (hspec : disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ}
    (hγ₀ : ∀ k, 0 ≤ γ k) (hγ_lim : Tendsto γ atTop (𝓝 0))
    {x y : ℕ → Ω → PiLp 2 fun _ : ι ↦ E}
    (hx : ∀ k ω, x (k + 1) ω = kronIdMap W (x k ω - γ k • y k ω))
    (hae : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k, ‖y k ω‖ ≤ B) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖disagreementCoord R (x k ω)‖) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ x k ω i - agentMean (x k ω)) atTop (𝓝 0) :=
  hae.mono fun ω ⟨_, hB⟩ ↦
    tendsto_disagreement_zero_of_perturbed_averaging hW hW1 hR hβ₁ hspec hγ₀ hγ_lim
      (fun k ↦ hx k ω) hB

/-- Almost-sure agentwise consensus convergence for stochastic perturbed averaging under
almost-everywhere trajectory boundedness of `y k ω`. -/
theorem ae_tendsto_consensus_of_perturbed_averaging {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
    {β : ℝ} (hβ₁ : β < 1) (hspec : disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ}
    (hγ₀ : ∀ k, 0 ≤ γ k) (hγ_lim : Tendsto γ atTop (𝓝 0))
    {x y : ℕ → Ω → PiLp 2 fun _ : ι ↦ E}
    (hx : ∀ k ω, x (k + 1) ω = kronIdMap W (x k ω - γ k • y k ω))
    (hae : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k, ‖y k ω‖ ≤ B) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k ↦ x k ω i - agentMean (x k ω)) atTop (𝓝 0) :=
  (ae_tendsto_disagreement_zero_of_perturbed_averaging hW hW1 hR hβ₁ hspec hγ₀ hγ_lim hx hae).mono
    fun _ hω ↦ hω.2

/-- Almost-sure agentwise consensus convergence under a deterministic uniform perturbation bound
`∀ ω k, ‖y k ω‖ ≤ B`. -/
theorem ae_tendsto_consensus_of_uniform_perturbed_averaging {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
    {β B : ℝ} (hβ₁ : β < 1) (hspec : disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ}
    (hγ₀ : ∀ k, 0 ≤ γ k) (hγ_lim : Tendsto γ atTop (𝓝 0))
    {x y : ℕ → Ω → PiLp 2 fun _ : ι ↦ E}
    (hx : ∀ k ω, x (k + 1) ω = kronIdMap W (x k ω - γ k • y k ω)) (hy : ∀ ω k, ‖y k ω‖ ≤ B) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k ↦ x k ω i - agentMean (x k ω)) atTop (𝓝 0) :=
  ae_tendsto_consensus_of_perturbed_averaging hW hW1 hR hβ₁ hspec hγ₀ hγ_lim hx
    (Eventually.of_forall fun ω ↦ ⟨B, hy ω⟩)

/-- Convergence in measure of agent deviations on any finite-measure space `(Ω, mΩ, μ)` under
almost-everywhere trajectory boundedness and strong measurability of the iterates. -/
theorem tendstoInMeasure_consensus_of_perturbed_averaging {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {W : Matrix ι ι ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) {R : Matrix ι κ ℝ} (hR : IsDisagreementBasis R)
    {β : ℝ} (hβ₁ : β < 1) (hspec : disagreementSpectralRadius W R hW ≤ β) {γ : ℕ → ℝ}
    (hγ₀ : ∀ k, 0 ≤ γ k) (hγ_lim : Tendsto γ atTop (𝓝 0))
    {x y : ℕ → Ω → PiLp 2 fun _ : ι ↦ E}
    (hx : ∀ k ω, x (k + 1) ω = kronIdMap W (x k ω - γ k • y k ω))
    (hx_meas : ∀ k i, AEStronglyMeasurable (fun ω ↦ x k ω i) μ)
    (hae : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k, ‖y k ω‖ ≤ B) :
    ∀ i, TendstoInMeasure μ (fun k ω ↦ x k ω i - agentMean (x k ω)) atTop 0 := by
  have hcons := ae_tendsto_consensus_of_perturbed_averaging hW hW1 hR hβ₁ hspec hγ₀ hγ_lim hx hae
  intro i
  refine tendstoInMeasure_of_tendsto_ae (fun k ↦ ?_) (hcons.mono fun ω hω ↦ hω i)
  have hsum : AEStronglyMeasurable (fun ω ↦ ∑ j, x k ω j) μ := by
    convert Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦ hx_meas k j using 1
    ext ω; simp
  have hmean : AEStronglyMeasurable (fun ω ↦ agentMean (x k ω)) μ := by
    simp only [agentMean_apply]
    convert hsum.const_smul ((Fintype.card ι : ℝ)⁻¹) using 1
  exact (hx_meas k i).sub hmean

end PerturbedConvergence

/-! ### 4. Three-Agent Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Symmetric connected doubly stochastic `3 × 3` weight matrix `W₃` with diagonal `1 / 2` and
off-diagonal entries `1 / 4` (eigenvalues `1`, `1 / 4`, `1 / 4`). -/
noncomputable def finThreeCycleAvgMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 1 / 4

/-- Definitional expansion of `Matrix.finThreeCycleAvgMatrix`. -/
theorem finThreeCycleAvgMatrix_def :
    finThreeCycleAvgMatrix = Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 1 / 4 := rfl

/-- Entrywise evaluation formula for `Matrix.finThreeCycleAvgMatrix`. -/
@[simp, grind =]
theorem finThreeCycleAvgMatrix_apply (i j : Fin 3) :
    finThreeCycleAvgMatrix i j = if i = j then (1 / 2 : ℝ) else 1 / 4 := rfl

/-- `Matrix.finThreeCycleAvgMatrix` is Hermitian. -/
theorem isHermitian_finThreeCycleAvgMatrix : finThreeCycleAvgMatrix.IsHermitian := by
  ext i j; simp [eq_comm]

/-- `Matrix.finThreeCycleAvgMatrix` preserves constant vectors. -/
theorem finThreeCycleAvgMatrix_mulVec_one :
    finThreeCycleAvgMatrix *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext i; fin_cases i <;> simp [finThreeCycleAvgMatrix, mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

/-- `Matrix.finThreeCycleAvgMatrix` has disagreement spectral radius `1 / 4 < 1`. -/
theorem finThreeCycleAvgMatrix_disagreementSpectralRadius :
    disagreementSpectralRadius finThreeCycleAvgMatrix (householderDisagreementBasis 2)
        isHermitian_finThreeCycleAvgMatrix = 1 / 4 ∧
      disagreementSpectralRadius finThreeCycleAvgMatrix (householderDisagreementBasis 2)
        isHermitian_finThreeCycleAvgMatrix < 1 := by
  let hR := isDisagreementBasis_householderDisagreementBasis 2
  have hact : ∀ y : Fin 3 → ℝ, (∑ i, y i = 0) →
      finThreeCycleAvgMatrix *ᵥ y = (1 / 4 : ℝ) • y := fun y hy ↦ by
    simp only [Fin.sum_univ_three] at hy
    ext i
    fin_cases i <;>
      simp [finThreeCycleAvgMatrix, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  have hle : disagreementSpectralRadius finThreeCycleAvgMatrix (householderDisagreementBasis 2)
      isHermitian_finThreeCycleAvgMatrix ≤ 1 / 4 := by
    refine disagreementSpectralRadius_le_of_spectral isHermitian_finThreeCycleAvgMatrix hR
      (by norm_num) fun y hy ↦ ?_
    rw [hact y hy, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)]
  have hge : 1 / 4 ≤ disagreementSpectralRadius finThreeCycleAvgMatrix
      (householderDisagreementBasis 2) isHermitian_finThreeCycleAvgMatrix := by
    let u : Fin 3 → ℝ := ![1, -1, 0]
    have husum : ∑ i, u i = 0 := by simp [u, Fin.sum_univ_three]
    have huu : u ⬝ᵥ u = 2 := by simp [u, dotProduct, Fin.sum_univ_three]; norm_num
    have hbound := hR.abs_dotProduct_mulVec_le_of_sum_zero isHermitian_finThreeCycleAvgMatrix husum
    rw [hact u husum, dotProduct_smul, smul_eq_mul, huu] at hbound
    norm_num at hbound
    linarith
  have heq : disagreementSpectralRadius finThreeCycleAvgMatrix (householderDisagreementBasis 2)
      isHermitian_finThreeCycleAvgMatrix = 1 / 4 := le_antisymm hle hge
  exact ⟨heq, by linarith⟩

/-- Any perturbed averaging trajectory driven by `Matrix.finThreeCycleAvgMatrix` with vanishing step
sizes and bounded perturbations converges to consensus. -/
theorem finThreeCycleAvgMatrix_perturbed_consensus {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : ℝ} {γ : ℕ → ℝ} (hγ₀ : ∀ k, 0 ≤ γ k)
    (hγ_lim : Tendsto γ atTop (𝓝 0)) {x y : ℕ → PiLp 2 fun _ : Fin 3 ↦ E}
    (hx : ∀ k, x (k + 1) = kronIdMap finThreeCycleAvgMatrix (x k - γ k • y k))
    (hy : ∀ k, ‖y k‖ ≤ B) :
    Tendsto (fun k ↦ ‖disagreementCoord (householderDisagreementBasis 2) (x k)‖) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ x k i - agentMean (x k)) atTop (𝓝 0) :=
  tendsto_disagreement_zero_of_perturbed_averaging isHermitian_finThreeCycleAvgMatrix
    finThreeCycleAvgMatrix_mulVec_one (isDisagreementBasis_householderDisagreementBasis 2)
    (by norm_num : (1 / 4 : ℝ) < 1) finThreeCycleAvgMatrix_disagreementSpectralRadius.1.le
    hγ₀ hγ_lim hx hy

/-- Signed symmetric `3 × 3` weight matrix `W₃_sgn` with diagonal `-1 / 9 < 0` and off-diagonal
entries `5 / 9` (row sums `1`, eigenvalues `1`, `-2 / 3`, `-2 / 3`). -/
noncomputable def finThreeSignedWeightMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then (-1 / 9 : ℝ) else 5 / 9

/-- `Matrix.finThreeSignedWeightMatrix` is Hermitian. -/
theorem isHermitian_finThreeSignedWeightMatrix :
    finThreeSignedWeightMatrix.IsHermitian := by
  ext i j; simp [finThreeSignedWeightMatrix, eq_comm]

/-- `Matrix.finThreeSignedWeightMatrix` preserves constant vectors. -/
theorem finThreeSignedWeightMatrix_mulVec_one :
    finThreeSignedWeightMatrix *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext i; fin_cases i <;>
    simp [finThreeSignedWeightMatrix, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- `Matrix.finThreeSignedWeightMatrix` has a negative diagonal entry and is not positive
semidefinite. -/
theorem finThreeSignedWeightMatrix_not_posSemidef :
    finThreeSignedWeightMatrix 0 0 < 0 ∧ ¬ finThreeSignedWeightMatrix.PosSemidef := by
  refine ⟨by simp [finThreeSignedWeightMatrix]; norm_num, fun hpsd ↦ ?_⟩
  let u : Fin 3 → ℝ := ![1, -1, 0]
  have hneg := hpsd.dotProduct_mulVec_nonneg u
  have hval : star u ⬝ᵥ (finThreeSignedWeightMatrix *ᵥ u) = -4 / 3 := by
    simp [u, finThreeSignedWeightMatrix, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  linarith

/-- `Matrix.finThreeSignedWeightMatrix` has disagreement spectral radius `2 / 3 < 1`. -/
theorem finThreeSignedWeightMatrix_disagreementSpectralRadius :
    disagreementSpectralRadius finThreeSignedWeightMatrix (householderDisagreementBasis 2)
        isHermitian_finThreeSignedWeightMatrix = 2 / 3 ∧
      disagreementSpectralRadius finThreeSignedWeightMatrix (householderDisagreementBasis 2)
        isHermitian_finThreeSignedWeightMatrix < 1 := by
  let hR := isDisagreementBasis_householderDisagreementBasis 2
  have hact : ∀ y : Fin 3 → ℝ, (∑ i, y i = 0) →
      finThreeSignedWeightMatrix *ᵥ y = (-2 / 3 : ℝ) • y := fun y hy ↦ by
    simp only [Fin.sum_univ_three] at hy
    ext i
    fin_cases i <;>
      simp [finThreeSignedWeightMatrix, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  have hle : disagreementSpectralRadius finThreeSignedWeightMatrix (householderDisagreementBasis 2)
      isHermitian_finThreeSignedWeightMatrix ≤ 2 / 3 := by
    refine disagreementSpectralRadius_le_of_spectral isHermitian_finThreeSignedWeightMatrix hR
      (by norm_num) fun y hy ↦ ?_
    rw [hact y hy, dotProduct_smul, smul_eq_mul, abs_mul,
      show |(-2 / 3 : ℝ)| = 2 / 3 by norm_num,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)]
  have hge : 2 / 3 ≤ disagreementSpectralRadius finThreeSignedWeightMatrix
      (householderDisagreementBasis 2) isHermitian_finThreeSignedWeightMatrix := by
    let u : Fin 3 → ℝ := ![1, -1, 0]
    have husum : ∑ i, u i = 0 := by simp [u, Fin.sum_univ_three]
    have huu : u ⬝ᵥ u = 2 := by simp [u, dotProduct, Fin.sum_univ_three]; norm_num
    have hbound := hR.abs_dotProduct_mulVec_le_of_sum_zero
      isHermitian_finThreeSignedWeightMatrix husum
    rw [hact u husum, dotProduct_smul, smul_eq_mul, huu] at hbound
    norm_num at hbound
    linarith
  have heq : disagreementSpectralRadius finThreeSignedWeightMatrix (householderDisagreementBasis 2)
      isHermitian_finThreeSignedWeightMatrix = 2 / 3 := le_antisymm hle hge
  exact ⟨heq, by linarith⟩

/-- Perturbed averaging driven by the signed non-PSD matrix `Matrix.finThreeSignedWeightMatrix`
still converges to consensus whenever `γ k → 0` and perturbations are bounded. -/
theorem finThreeSignedWeightMatrix_perturbed_consensus {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : ℝ} {γ : ℕ → ℝ} (hγ₀ : ∀ k, 0 ≤ γ k)
    (hγ_lim : Tendsto γ atTop (𝓝 0)) {x y : ℕ → PiLp 2 fun _ : Fin 3 ↦ E}
    (hx : ∀ k, x (k + 1) = kronIdMap finThreeSignedWeightMatrix (x k - γ k • y k))
    (hy : ∀ k, ‖y k‖ ≤ B) :
    Tendsto (fun k ↦ ‖disagreementCoord (householderDisagreementBasis 2) (x k)‖) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun k ↦ x k i - agentMean (x k)) atTop (𝓝 0) :=
  tendsto_disagreement_zero_of_perturbed_averaging isHermitian_finThreeSignedWeightMatrix
    finThreeSignedWeightMatrix_mulVec_one (isDisagreementBasis_householderDisagreementBasis 2)
    (by norm_num : (2 / 3 : ℝ) < 1) finThreeSignedWeightMatrix_disagreementSpectralRadius.1.le
    hγ₀ hγ_lim hx hy

/-- Sharpness witness (disconnected identity matrix): `1 : Matrix (Fin 3) (Fin 3) ℝ` has
disagreement spectral radius `1`, and unperturbed iterates from `![1, -1, 0]` maintain constant
disagreement `√2` without decaying to consensus. -/
theorem finThreeIdentity_sharpness_witness :
    let W : Matrix (Fin 3) (Fin 3) ℝ := 1
    let R := householderDisagreementBasis 2
    let x : ℕ → PiLp 2 fun _ : Fin 3 ↦ ℝ := fun _ ↦ WithLp.toLp 2 ![1, -1, 0]
    disagreementSpectralRadius W R isHermitian_one = 1 ∧
      (∀ k, x (k + 1) = kronIdMap W (x k - (0 : ℝ) • 0)) ∧
      (∀ k, ‖disagreementCoord R (x k)‖ = Real.sqrt 2) ∧
      ¬ Tendsto (fun k ↦ x k 0 - agentMean (x k)) atTop (𝓝 0) := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := 1
  let R := householderDisagreementBasis 2
  let hR := isDisagreementBasis_householderDisagreementBasis 2
  let u : Fin 3 → ℝ := ![1, -1, 0]
  let x₀ : PiLp 2 fun _ : Fin 3 ↦ ℝ := WithLp.toLp 2 u
  have hle : disagreementSpectralRadius W R isHermitian_one ≤ 1 :=
    disagreementSpectralRadius_le_of_spectral isHermitian_one hR zero_le_one fun y _ ↦ by
      rw [one_mulVec, one_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)]
  have hge : 1 ≤ disagreementSpectralRadius W R isHermitian_one := by
    have husum : ∑ i, u i = 0 := by simp [u, Fin.sum_univ_three]
    have huu : u ⬝ᵥ u = 2 := by simp [u, dotProduct, Fin.sum_univ_three]; norm_num
    have hbound := hR.abs_dotProduct_mulVec_le_of_sum_zero isHermitian_one husum
    rw [one_mulVec, huu] at hbound
    linarith [show |(2 : ℝ)| = 2 by norm_num]
  have hmean : agentMean x₀ = 0 := by
    simp [agentMean_apply, x₀, u, Fin.sum_univ_three]
  have hnorm : ‖disagreementCoord R x₀‖ = Real.sqrt 2 := by
    rw [← hR.norm_sub_agentMean_eq_norm_disagreementCoord, hmean]
    have hsq : ‖x₀ - WithLp.toLp 2 (fun _ : Fin 3 ↦ (0 : ℝ))‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [x₀, u, Fin.sum_univ_three]
      norm_num
    exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hsq.symm).symm
  refine ⟨le_antisymm hle hge, fun _ ↦ by simp, fun _ ↦ hnorm, fun ht ↦ ?_⟩
  have h1 : (fun _ : ℕ ↦ (1 : ℝ)) = fun k ↦ x₀ 0 - agentMean x₀ := by
    ext k; simp [x₀, u, Fin.sum_univ_three, agentMean_apply]
  rw [← h1] at ht
  have h01 := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at h01

/-- Symmetric swap permutation matrix on `Fin 3` exchanging `0 ↔ 1` and fixing `2`. -/
def finThreeSwapMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0

/-- `Matrix.finThreeSwapMatrix` is Hermitian. -/
theorem isHermitian_finThreeSwapMatrix : finThreeSwapMatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finThreeSwapMatrix]

/-- Sharpness witness (periodic doubly stochastic permutation): `Matrix.finThreeSwapMatrix` is
symmetric, doubly stochastic, has `disagreementSpectralRadius = 1`, and produces non-decaying
alternating disagreement `((-1) ^ k) • ![1, -1, 0]` of constant norm `√2`. -/
theorem finThreeSwapMatrix_sharpness_witness :
    let R := householderDisagreementBasis 2
    let x : ℕ → PiLp 2 fun _ : Fin 3 ↦ ℝ :=
      fun k ↦ ((-1 : ℝ) ^ k) • WithLp.toLp 2 ![1, -1, 0]
    (∀ i j, 0 ≤ finThreeSwapMatrix i j) ∧
      (finThreeSwapMatrix *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) ∧
      disagreementSpectralRadius finThreeSwapMatrix R isHermitian_finThreeSwapMatrix = 1 ∧
      (∀ k, x (k + 1) = kronIdMap finThreeSwapMatrix (x k)) ∧
      (∀ k, ‖disagreementCoord R (x k)‖ = Real.sqrt 2) ∧
      ¬ Tendsto (fun k ↦ x k 0 - agentMean (x k)) atTop (𝓝 0) := by
  let R := householderDisagreementBasis 2
  let hR := isDisagreementBasis_householderDisagreementBasis 2
  let u : Fin 3 → ℝ := ![1, -1, 0]
  let x₀ : PiLp 2 fun _ : Fin 3 ↦ ℝ := WithLp.toLp 2 u
  let x : ℕ → PiLp 2 fun _ : Fin 3 ↦ ℝ := fun k ↦ ((-1 : ℝ) ^ k) • x₀
  have hnn : ∀ i j, 0 ≤ finThreeSwapMatrix i j := fun i j ↦ by
    dsimp [finThreeSwapMatrix]; split_ifs <;> norm_num
  have h1 : finThreeSwapMatrix *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> simp [finThreeSwapMatrix, mulVec, dotProduct]
  have hle : disagreementSpectralRadius finThreeSwapMatrix R
      isHermitian_finThreeSwapMatrix ≤ 1 := by
    refine disagreementSpectralRadius_le_of_norm_mulVec isHermitian_finThreeSwapMatrix hR
      zero_le_one fun y _ ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simp [finThreeSwapMatrix, mulVec, dotProduct, Fin.sum_univ_three]
    ring_nf
    rfl
  have hge : 1 ≤ disagreementSpectralRadius finThreeSwapMatrix R
      isHermitian_finThreeSwapMatrix := by
    have husum : ∑ i, u i = 0 := by simp [u, Fin.sum_univ_three]
    have huu : u ⬝ᵥ u = 2 := by simp [u, dotProduct, Fin.sum_univ_three]; norm_num
    have hswap_u : finThreeSwapMatrix *ᵥ u = -u := by
      ext i; fin_cases i <;> simp [finThreeSwapMatrix, u, mulVec, dotProduct]
    have hbound := hR.abs_dotProduct_mulVec_le_of_sum_zero isHermitian_finThreeSwapMatrix husum
    rw [hswap_u, dotProduct_neg, huu] at hbound
    norm_num at hbound
    exact hbound
  have hkron_x0 : kronIdMap finThreeSwapMatrix x₀ = -x₀ := by
    ext i; fin_cases i <;> simp [kronIdMap_apply, finThreeSwapMatrix, x₀, u]
  have hstep : ∀ k, x (k + 1) = kronIdMap finThreeSwapMatrix (x k) := fun k ↦ by
    dsimp [x]
    rw [map_smul, hkron_x0, pow_succ, mul_neg_one, smul_neg, neg_smul]
  have hmean : ∀ k, agentMean (x k) = 0 := fun k ↦ by
    simp [agentMean_apply, x, x₀, u, Fin.sum_univ_three]
  have hnorm0 : ‖disagreementCoord R x₀‖ = Real.sqrt 2 := by
    rw [← hR.norm_sub_agentMean_eq_norm_disagreementCoord]
    have hm0 : agentMean x₀ = 0 := by simp [agentMean_apply, x₀, u, Fin.sum_univ_three]
    rw [hm0]
    have hsq : ‖x₀ - WithLp.toLp 2 (fun _ : Fin 3 ↦ (0 : ℝ))‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [x₀, u, Fin.sum_univ_three]
      norm_num
    exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr hsq.symm).symm
  have hnormk : ∀ k, ‖disagreementCoord R (x k)‖ = Real.sqrt 2 := fun k ↦ by
    dsimp [x]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul, hnorm0]
  refine ⟨hnn, h1, le_antisymm hle hge, hstep, hnormk, fun ht ↦ ?_⟩
  change Tendsto (fun k ↦ x k 0 - agentMean (x k)) atTop (𝓝 0) at ht
  have hdist : ∀ k, ‖x k 0 - agentMean (x k)‖ = 1 := fun k ↦ by
    rw [hmean k, sub_zero]
    simp [x, x₀, u]
  have hnorm_lim := tendsto_zero_iff_norm_tendsto_zero.mp ht
  have hnorm_const : (fun k ↦ ‖x k 0 - agentMean (x k)‖) = fun _ ↦ 1 := funext hdist
  rw [hnorm_const] at hnorm_lim
  have h10 := tendsto_nhds_unique hnorm_lim tendsto_const_nhds
  norm_num at h10

end Witnesses

end Matrix
