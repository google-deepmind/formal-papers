module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.Complex.Norm

/-!
# Rank-One Operators, Generalized Rayleigh Quotients, and Sherman–Morrison Beamforming

This module develops finite-dimensional complex Hermitian covariance operators, generalized
Rayleigh quotient maximization, and Sherman–Morrison proportionality on `EuclideanSpace ℂ (Fin M)`:

1. **Rank-one outer-product operators** (`PaperLib.Optimization.FractionalProgramming.rankOneOp`):
   `v ↦ ⟪u, v⟫_ℂ • u` constructed via `ContinuousLinearMap.smulRight (innerSL ℂ u) u`, proved to
   be self-adjoint and positive with quadratic form
   `Complex.re ⟪g, rankOneOp u g⟫_ℂ = ‖⟪g, u⟫_ℂ‖ ^ 2`.
2. **Interference-plus-noise and total covariance operators**
   (`PaperLib.Optimization.FractionalProgramming.interferencePlusNoiseOp`,
   `PaperLib.Optimization.FractionalProgramming.totalCovOp`):
   `σSq • ContinuousLinearMap.id ℂ _ + ∑ k ∈ Finset.univ.erase n, rankOneOp (ζ k)` and
   `σSq • ContinuousLinearMap.id ℂ _ + ∑ k, rankOneOp (ζ k)`, together with self-adjointness,
   positive definiteness, `IsUnit`, and `ContinuousLinearEquiv` equivalences for `0 < σSq`.
3. **Generalized Rayleigh quotient maximization**
   (`PaperLib.Optimization.FractionalProgramming.genRayleighQuotient`,
   `PaperLib.Optimization.FractionalProgramming.genRayleighQuotient_le_of_eq`):
   for `0 < σSq` and `(interferencePlusNoiseOp σSq ζ n) w = ζ n`, every `g` satisfies
   `genRayleighQuotient (interferencePlusNoiseOp σSq ζ n) (ζ n) g ≤ Complex.re ⟪w, ζ n⟫_ℂ`, with
   exact attainment at `g = (‖w‖⁻¹ : ℂ) • w` when `w ≠ 0`.
4. **Sherman–Morrison proportionality and unit-sphere maximization**
   (`interferencePlusNoiseOp_apply_of_totalCovOp_eq`,
   `unitBeamformer`,
   `isMaxOn_genRayleighQuotient_unitBeamformer_of_totalCovOp_eq`,
   `exists_isMaxOn_genRayleighQuotient_sphere`):
   if `(totalCovOp σSq ζ) u = ζ n`, then
   `(interferencePlusNoiseOp σSq ζ n) u = (1 - ⟪ζ n, u⟫_ℂ) • ζ n` where `1 - ⟪ζ n, u⟫_ℂ` is real
   and strictly positive, so normalizing `u` (with fallback `EuclideanSpace.single ⟨0, hM⟩ 1`
   when `ζ n = 0`) yields the exact same unit beamformer as normalizing `w` and maximizes the
   generalized Rayleigh quotient over the Euclidean unit sphere `{g | ‖g‖ = 1}`.

## Main declarations

- `PaperLib.Optimization.FractionalProgramming.rankOneOp`,
  `PaperLib.Optimization.FractionalProgramming.rankOneOp_def`,
  `PaperLib.Optimization.FractionalProgramming.rankOneOp_apply`,
  `PaperLib.Optimization.FractionalProgramming.rankOneOp_zero`,
  `PaperLib.Optimization.FractionalProgramming.rankOneOp_isSymmetric`,
  `PaperLib.Optimization.FractionalProgramming.rankOneOp_isSelfAdjoint`,
  `PaperLib.Optimization.FractionalProgramming.inner_rankOneOp_self`,
  `PaperLib.Optimization.FractionalProgramming.re_inner_rankOneOp_self`,
  `PaperLib.Optimization.FractionalProgramming.rankOneOp_isPositive`.
- `PaperLib.Optimization.FractionalProgramming.interferencePlusNoiseOp`,
  `PaperLib.Optimization.FractionalProgramming.interferencePlusNoiseOp_def`,
  `PaperLib.Optimization.FractionalProgramming.interferencePlusNoiseOp_apply`,
  `PaperLib.Optimization.FractionalProgramming.totalCovOp`,
  `PaperLib.Optimization.FractionalProgramming.totalCovOp_def`,
  `PaperLib.Optimization.FractionalProgramming.totalCovOp_apply`,
  `PaperLib.Optimization.FractionalProgramming.totalCovOp_eq_interferencePlusNoiseOp_add`,
  `PaperLib.Optimization.FractionalProgramming.totalCovOp_apply_eq_add`.
- `PaperLib.Optimization.FractionalProgramming.interferencePlusNoiseOp_isSelfAdjoint`,
  `PaperLib.Optimization.FractionalProgramming.totalCovOp_isSelfAdjoint`,
  `PaperLib.Optimization.FractionalProgramming.interferencePlusNoiseOp_inner_self`,
  `PaperLib.Optimization.FractionalProgramming.totalCovOp_inner_self`,
  `PaperLib.Optimization.FractionalProgramming.interferencePlusNoiseOp_re_inner_self`,
  `PaperLib.Optimization.FractionalProgramming.totalCovOp_re_inner_self`,
  `PaperLib.Optimization.FractionalProgramming.interferencePlusNoiseOp_isPositive`,
  `PaperLib.Optimization.FractionalProgramming.totalCovOp_isPositive`,
  `PaperLib.Optimization.FractionalProgramming.re_inner_interferencePlusNoiseOp_pos`,
  `PaperLib.Optimization.FractionalProgramming.re_inner_totalCovOp_pos`,
  `PaperLib.Optimization.FractionalProgramming.isUnit_interferencePlusNoiseOp`,
  `PaperLib.Optimization.FractionalProgramming.isUnit_totalCovOp`,
  `PaperLib.Optimization.FractionalProgramming.interferencePlusNoiseEquiv`,
  `PaperLib.Optimization.FractionalProgramming.interferencePlusNoiseEquiv_apply`,
  `PaperLib.Optimization.FractionalProgramming.apply_interferencePlusNoiseEquiv_symm`,
  `PaperLib.Optimization.FractionalProgramming.totalCovEquiv`,
  `PaperLib.Optimization.FractionalProgramming.totalCovEquiv_apply`,
  `PaperLib.Optimization.FractionalProgramming.apply_totalCovEquiv_symm`.
- `PaperLib.Optimization.FractionalProgramming.genRayleighQuotient`,
  `PaperLib.Optimization.FractionalProgramming.genRayleighQuotient_def`,
  `PaperLib.Optimization.FractionalProgramming.genRayleighQuotient_smul`,
  `PaperLib.Optimization.FractionalProgramming.genRayleighQuotient_le_of_eq`,
  `PaperLib.Optimization.FractionalProgramming.genRayleighQuotient_eq_of_eq`.
- `PaperLib.Optimization.FractionalProgramming.interferencePlusNoiseOp_apply_of_totalCovOp_eq`,
  `PaperLib.Optimization.FractionalProgramming.im_one_sub_inner_eq_zero_of_totalCovOp_eq`,
  `PaperLib.Optimization.FractionalProgramming.re_one_sub_inner_pos_of_totalCovOp_eq`,
  `PaperLib.Optimization.FractionalProgramming.one_sub_inner_eq_ofReal_of_totalCovOp_eq`,
  `eq_smul_of_totalCovOp_eq_of_interferencePlusNoiseOp_eq`,
  `PaperLib.Optimization.FractionalProgramming.norm_inv_smul_eq_of_totalCovOp_eq`,
  `PaperLib.Optimization.FractionalProgramming.unitBeamformer`,
  `PaperLib.Optimization.FractionalProgramming.unitBeamformer_def`,
  `PaperLib.Optimization.FractionalProgramming.norm_unitBeamformer`,
  `PaperLib.Optimization.FractionalProgramming.unitBeamformer_eq_of_totalCovOp_eq`,
  `isMaxOn_genRayleighQuotient_unitBeamformer_of_interferencePlusNoiseOp_eq`,
  `isMaxOn_genRayleighQuotient_unitBeamformer_of_totalCovOp_eq`,
  `PaperLib.Optimization.FractionalProgramming.exists_isMaxOn_genRayleighQuotient_sphere`.

## References

* Mohammad Movahednasab, Mohammad Reza Pakravan, Behrooz Makki, Tommy Svensson, *On Energy
  Allocation and Data Scheduling in Backscatter Networks with Multi-antenna Readers*,
  arXiv:2103.01502 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace PaperLib.Optimization.FractionalProgramming

/-! ### Rank-One Operators and Covariance Operators -/

section RankOneAndCovariance

/-- Rank-one Hermitian outer-product operator `v ↦ ⟪u, v⟫_ℂ • u` on `EuclideanSpace ℂ (Fin M)`. -/
@[expose] noncomputable def rankOneOp {M : ℕ} (u : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  ContinuousLinearMap.smulRight (innerSL ℂ u) u

/-- Definitional equality for `rankOneOp`. -/
theorem rankOneOp_def {M : ℕ} (u : EuclideanSpace ℂ (Fin M)) :
    rankOneOp u = ContinuousLinearMap.smulRight (innerSL ℂ u) u := rfl

/-- Evaluation formula for `rankOneOp`. -/
@[simp, grind =]
theorem rankOneOp_apply {M : ℕ} (u v : EuclideanSpace ℂ (Fin M)) :
    rankOneOp u v = ⟪u, v⟫_ℂ • u := rfl

/-- The rank-one operator at `0` vanishes. -/
@[simp]
theorem rankOneOp_zero (M : ℕ) :
    rankOneOp (0 : EuclideanSpace ℂ (Fin M)) = 0 := by
  ext v
  simp

/-- Symmetry of `rankOneOp u` as a `ℂ`-linear endomorphism. -/
theorem rankOneOp_isSymmetric {M : ℕ} (u : EuclideanSpace ℂ (Fin M)) :
    ((rankOneOp u : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) :
      EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, rankOneOp_apply, inner_smul_left, inner_smul_right,
    starRingEnd_apply]
  rw [← inner_conj_symm x u, starRingEnd_apply, mul_comm]

/-- Self-adjointness of `rankOneOp u`. -/
theorem rankOneOp_isSelfAdjoint {M : ℕ} (u : EuclideanSpace ℂ (Fin M)) :
    IsSelfAdjoint (rankOneOp u) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (rankOneOp_isSymmetric u)

/-- Exact complex quadratic form `⟪g, rankOneOp u g⟫_ℂ = (‖⟪g, u⟫_ℂ‖ ^ 2 : ℂ)`. -/
theorem inner_rankOneOp_self {M : ℕ} (u g : EuclideanSpace ℂ (Fin M)) :
    ⟪g, rankOneOp u g⟫_ℂ = ((‖⟪g, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankOneOp_apply, inner_smul_right, ← inner_conj_symm u g, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Real part of the quadratic form `Complex.re ⟪g, rankOneOp u g⟫_ℂ = ‖⟪g, u⟫_ℂ‖ ^ 2`. -/
theorem re_inner_rankOneOp_self {M : ℕ} (u g : EuclideanSpace ℂ (Fin M)) :
    Complex.re ⟪g, rankOneOp u g⟫_ℂ = ‖⟪g, u⟫_ℂ‖ ^ 2 := by
  rw [inner_rankOneOp_self]
  exact Complex.ofReal_re _

/-- Positivity of `rankOneOp u` in the Hilbert-space operator sense. -/
theorem rankOneOp_isPositive {M : ℕ} (u : EuclideanSpace ℂ (Fin M)) :
    (rankOneOp u).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨rankOneOp_isSelfAdjoint u, fun x ↦ ?_⟩
  change 0 ≤ Complex.re ⟪rankOneOp u x, x⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, (rankOneOp_isSelfAdjoint u).adjoint_eq,
    re_inner_rankOneOp_self]
  exact sq_nonneg _

/-- Interference-plus-noise covariance operator for index `n`:
`σSq • ContinuousLinearMap.id ℂ _ + ∑ k ∈ Finset.univ.erase n, rankOneOp (ζ k)`. -/
@[expose] noncomputable def interferencePlusNoiseOp {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  σSq • ContinuousLinearMap.id ℂ _ + ∑ k ∈ Finset.univ.erase n, rankOneOp (ζ k)

/-- Definitional equality for `interferencePlusNoiseOp`. -/
theorem interferencePlusNoiseOp_def {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    interferencePlusNoiseOp σSq ζ n =
      σSq • ContinuousLinearMap.id ℂ _ + ∑ k ∈ Finset.univ.erase n, rankOneOp (ζ k) := rfl

/-- Total signal-plus-interference-plus-noise covariance operator:
`σSq • ContinuousLinearMap.id ℂ _ + ∑ k, rankOneOp (ζ k)`. -/
@[expose] noncomputable def totalCovOp {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  σSq • ContinuousLinearMap.id ℂ _ + ∑ k, rankOneOp (ζ k)

/-- Definitional equality for `totalCovOp`. -/
theorem totalCovOp_def {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) :
    totalCovOp σSq ζ = σSq • ContinuousLinearMap.id ℂ _ + ∑ k, rankOneOp (ζ k) := rfl

private noncomputable def covSumOp {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (s : Finset (Fin N)) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  σSq • ContinuousLinearMap.id ℂ _ + ∑ k ∈ s, rankOneOp (ζ k)

private lemma covSumOp_apply {M N : ℕ} (σSq : ℝ) (ζ : Fin N → EuclideanSpace ℂ (Fin M))
    (s : Finset (Fin N)) (v : EuclideanSpace ℂ (Fin M)) :
    covSumOp σSq ζ s v = (σSq : ℂ) • v + ∑ k ∈ s, ⟪ζ k, v⟫_ℂ • ζ k := by
  rw [covSumOp, add_apply, smul_apply, ContinuousLinearMap.id_apply, sum_apply,
    ← algebraMap_smul ℂ σSq v]
  rfl

/-- Evaluation formula for `interferencePlusNoiseOp`. -/
theorem interferencePlusNoiseOp_apply {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) (v : EuclideanSpace ℂ (Fin M)) :
    interferencePlusNoiseOp σSq ζ n v =
      (σSq : ℂ) • v + ∑ k ∈ Finset.univ.erase n, ⟪ζ k, v⟫_ℂ • ζ k :=
  covSumOp_apply σSq ζ (Finset.univ.erase n) v

/-- Evaluation formula for `totalCovOp`. -/
theorem totalCovOp_apply {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (v : EuclideanSpace ℂ (Fin M)) :
    totalCovOp σSq ζ v = (σSq : ℂ) • v + ∑ k, ⟪ζ k, v⟫_ℂ • ζ k :=
  covSumOp_apply σSq ζ Finset.univ v

/-- Decomposition `totalCovOp σSq ζ = interferencePlusNoiseOp σSq ζ n + rankOneOp (ζ n)`. -/
theorem totalCovOp_eq_interferencePlusNoiseOp_add {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    totalCovOp σSq ζ = interferencePlusNoiseOp σSq ζ n + rankOneOp (ζ n) := by
  rw [totalCovOp_def, interferencePlusNoiseOp_def]
  have hsum : (∑ k : Fin N, rankOneOp (ζ k)) =
      (∑ k ∈ Finset.univ.erase n, rankOneOp (ζ k)) + rankOneOp (ζ n) :=
    (Finset.sum_erase_add Finset.univ (fun k ↦ rankOneOp (ζ k)) (Finset.mem_univ n)).symm
  rw [hsum, add_assoc]

/-- Pointwise decomposition
`totalCovOp σSq ζ v = interferencePlusNoiseOp σSq ζ n v + ⟪ζ n, v⟫_ℂ • ζ n`. -/
theorem totalCovOp_apply_eq_add {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) (v : EuclideanSpace ℂ (Fin M)) :
    totalCovOp σSq ζ v = interferencePlusNoiseOp σSq ζ n v + ⟪ζ n, v⟫_ℂ • ζ n := by
  rw [totalCovOp_eq_interferencePlusNoiseOp_add σSq ζ n, add_apply, rankOneOp_apply]

private lemma covSumOp_isSymmetric {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (s : Finset (Fin N)) :
    ((covSumOp σSq ζ s : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) :
      EuclideanSpace ℂ (Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin M)).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, covSumOp_apply, inner_add_left, inner_add_right,
    inner_sum, sum_inner, inner_smul_left, inner_smul_right, starRingEnd_apply]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← inner_conj_symm x (ζ k), starRingEnd_apply, mul_comm]

private lemma covSumOp_isSelfAdjoint {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (s : Finset (Fin N)) :
    IsSelfAdjoint (covSumOp σSq ζ s) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (covSumOp_isSymmetric σSq ζ s)

private lemma covSumOp_inner_self {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (s : Finset (Fin N))
    (g : EuclideanSpace ℂ (Fin M)) :
    ⟪g, covSumOp σSq ζ s g⟫_ℂ =
      ((σSq * ‖g‖ ^ 2 + ∑ k ∈ s, ‖⟪g, ζ k⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [covSumOp_apply, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_sum]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, ← inner_conj_symm (ζ k) g, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma covSumOp_re_inner_self {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (s : Finset (Fin N))
    (g : EuclideanSpace ℂ (Fin M)) :
    Complex.re ⟪g, covSumOp σSq ζ s g⟫_ℂ = σSq * ‖g‖ ^ 2 + ∑ k ∈ s, ‖⟪g, ζ k⟫_ℂ‖ ^ 2 := by
  rw [covSumOp_inner_self]
  exact Complex.ofReal_re _

private lemma covSumOp_isPositive {M N : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (s : Finset (Fin N)) :
    (covSumOp σSq ζ s).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨covSumOp_isSelfAdjoint σSq ζ s, fun g ↦ ?_⟩
  change 0 ≤ Complex.re ⟪covSumOp σSq ζ s g, g⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, (covSumOp_isSelfAdjoint σSq ζ s).adjoint_eq,
    covSumOp_re_inner_self]
  exact add_nonneg (mul_nonneg hσ (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma mul_norm_sq_le_re_inner_covSumOp {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (s : Finset (Fin N))
    (g : EuclideanSpace ℂ (Fin M)) :
    σSq * ‖g‖ ^ 2 ≤ Complex.re ⟪g, covSumOp σSq ζ s g⟫_ℂ := by
  rw [covSumOp_re_inner_self]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma re_inner_covSumOp_pos {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (s : Finset (Fin N))
    {g : EuclideanSpace ℂ (Fin M)} (hg : g ≠ 0) :
    0 < Complex.re ⟪g, covSumOp σSq ζ s g⟫_ℂ := by
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  exact lt_of_lt_of_le (mul_pos hσ hg_pos) (mul_norm_sq_le_re_inner_covSumOp σSq ζ s g)

private lemma isUnit_covSumOp {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (s : Finset (Fin N)) :
    IsUnit (covSumOp σSq ζ s) := by
  let c : NNReal := ⟨σSq, hσ.le⟩
  have hc : 0 < c := NNReal.coe_lt_coe.mp hσ
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ hc fun g ↦ ?_
  have hle : ‖g‖ ^ 2 * (c : ℝ) ≤ Complex.re ⟪covSumOp σSq ζ s g, g⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, (covSumOp_isSelfAdjoint σSq ζ s).adjoint_eq,
      mul_comm]
    exact mul_norm_sq_le_re_inner_covSumOp σSq ζ s g
  exact hle.trans (Complex.re_le_norm _)

/-- Self-adjointness of `interferencePlusNoiseOp`. -/
theorem interferencePlusNoiseOp_isSelfAdjoint {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    IsSelfAdjoint (interferencePlusNoiseOp σSq ζ n) :=
  covSumOp_isSelfAdjoint σSq ζ (Finset.univ.erase n)

/-- Self-adjointness of `totalCovOp`. -/
theorem totalCovOp_isSelfAdjoint {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) :
    IsSelfAdjoint (totalCovOp σSq ζ) :=
  covSumOp_isSelfAdjoint σSq ζ Finset.univ

/-- Complex quadratic form formula for `interferencePlusNoiseOp`. -/
theorem interferencePlusNoiseOp_inner_self {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) (g : EuclideanSpace ℂ (Fin M)) :
    ⟪g, interferencePlusNoiseOp σSq ζ n g⟫_ℂ =
      ((σSq * ‖g‖ ^ 2 + ∑ k ∈ Finset.univ.erase n, ‖⟪g, ζ k⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
  covSumOp_inner_self σSq ζ (Finset.univ.erase n) g

/-- Complex quadratic form formula for `totalCovOp`. -/
theorem totalCovOp_inner_self {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (g : EuclideanSpace ℂ (Fin M)) :
    ⟪g, totalCovOp σSq ζ g⟫_ℂ =
      ((σSq * ‖g‖ ^ 2 + ∑ k, ‖⟪g, ζ k⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
  covSumOp_inner_self σSq ζ Finset.univ g

/-- Quadratic form formula for `interferencePlusNoiseOp`. -/
theorem interferencePlusNoiseOp_re_inner_self {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) (g : EuclideanSpace ℂ (Fin M)) :
    Complex.re ⟪g, interferencePlusNoiseOp σSq ζ n g⟫_ℂ =
      σSq * ‖g‖ ^ 2 + ∑ k ∈ Finset.univ.erase n, ‖⟪g, ζ k⟫_ℂ‖ ^ 2 :=
  covSumOp_re_inner_self σSq ζ (Finset.univ.erase n) g

/-- Quadratic form formula for `totalCovOp`. -/
theorem totalCovOp_re_inner_self {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (g : EuclideanSpace ℂ (Fin M)) :
    Complex.re ⟪g, totalCovOp σSq ζ g⟫_ℂ =
      σSq * ‖g‖ ^ 2 + ∑ k, ‖⟪g, ζ k⟫_ℂ‖ ^ 2 :=
  covSumOp_re_inner_self σSq ζ Finset.univ g

/-- Positivity of `interferencePlusNoiseOp` when `0 ≤ σSq`. -/
theorem interferencePlusNoiseOp_isPositive {M N : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    (interferencePlusNoiseOp σSq ζ n).IsPositive :=
  covSumOp_isPositive hσ ζ (Finset.univ.erase n)

/-- Positivity of `totalCovOp` when `0 ≤ σSq`. -/
theorem totalCovOp_isPositive {M N : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) :
    (totalCovOp σSq ζ).IsPositive :=
  covSumOp_isPositive hσ ζ Finset.univ

/-- Strict positivity of the quadratic form of `interferencePlusNoiseOp` on nonzero vectors when
`0 < σSq`. -/
theorem re_inner_interferencePlusNoiseOp_pos {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N)
    {g : EuclideanSpace ℂ (Fin M)} (hg : g ≠ 0) :
    0 < Complex.re ⟪g, interferencePlusNoiseOp σSq ζ n g⟫_ℂ :=
  re_inner_covSumOp_pos hσ ζ (Finset.univ.erase n) hg

/-- Strict positivity of the quadratic form of `totalCovOp` on nonzero vectors when `0 < σSq`. -/
theorem re_inner_totalCovOp_pos {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M))
    {g : EuclideanSpace ℂ (Fin M)} (hg : g ≠ 0) :
    0 < Complex.re ⟪g, totalCovOp σSq ζ g⟫_ℂ :=
  re_inner_covSumOp_pos hσ ζ Finset.univ hg

/-- Invertibility (`IsUnit`) of `interferencePlusNoiseOp` when `0 < σSq`. -/
theorem isUnit_interferencePlusNoiseOp {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    IsUnit (interferencePlusNoiseOp σSq ζ n) :=
  isUnit_covSumOp hσ ζ (Finset.univ.erase n)

/-- Invertibility (`IsUnit`) of `totalCovOp` when `0 < σSq`. -/
theorem isUnit_totalCovOp {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) :
    IsUnit (totalCovOp σSq ζ) :=
  isUnit_covSumOp hσ ζ Finset.univ

/-- Continuous linear equivalence induced by `interferencePlusNoiseOp σSq ζ n` for `0 < σSq`. -/
noncomputable def interferencePlusNoiseEquiv {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    EuclideanSpace ℂ (Fin M) ≃L[ℂ] EuclideanSpace ℂ (Fin M) where
  toLinearMap := (interferencePlusNoiseOp σSq ζ n).toLinearMap
  invFun := (↑(isUnit_interferencePlusNoiseOp hσ ζ n).unit⁻¹ :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M))
  left_inv x := by
    let u := (isUnit_interferencePlusNoiseOp hσ ζ n).unit
    have hu : (u : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) =
        interferencePlusNoiseOp σSq ζ n :=
      (isUnit_interferencePlusNoiseOp hσ ζ n).unit_spec
    change ((↑u⁻¹ : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) *
      interferencePlusNoiseOp σSq ζ n) x = x
    rw [← hu, u.inv_mul, one_apply_eq_self]
  right_inv x := by
    let u := (isUnit_interferencePlusNoiseOp hσ ζ n).unit
    have hu : (u : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) =
        interferencePlusNoiseOp σSq ζ n :=
      (isUnit_interferencePlusNoiseOp hσ ζ n).unit_spec
    change (interferencePlusNoiseOp σSq ζ n *
      (↑u⁻¹ : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M))) x = x
    rw [← hu, u.mul_inv, one_apply_eq_self]
  continuous_toFun := (interferencePlusNoiseOp σSq ζ n).continuous
  continuous_invFun := (↑(isUnit_interferencePlusNoiseOp hσ ζ n).unit⁻¹ :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)).continuous

/-- Forward evaluation of `interferencePlusNoiseEquiv`. -/
@[simp]
theorem interferencePlusNoiseEquiv_apply {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) (v : EuclideanSpace ℂ (Fin M)) :
    interferencePlusNoiseEquiv hσ ζ n v = interferencePlusNoiseOp σSq ζ n v := by rfl

/-- Applying `interferencePlusNoiseOp` to the inverse image under `interferencePlusNoiseEquiv`. -/
@[simp]
theorem apply_interferencePlusNoiseEquiv_symm {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) (v : EuclideanSpace ℂ (Fin M)) :
    interferencePlusNoiseOp σSq ζ n ((interferencePlusNoiseEquiv hσ ζ n).symm v) = v :=
  (interferencePlusNoiseEquiv hσ ζ n).apply_symm_apply v

/-- Continuous linear equivalence induced by `totalCovOp σSq ζ` for `0 < σSq`. -/
noncomputable def totalCovEquiv {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) ≃L[ℂ] EuclideanSpace ℂ (Fin M) where
  toLinearMap := (totalCovOp σSq ζ).toLinearMap
  invFun := (↑(isUnit_totalCovOp hσ ζ).unit⁻¹ :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M))
  left_inv x := by
    let u := (isUnit_totalCovOp hσ ζ).unit
    have hu : (u : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) =
        totalCovOp σSq ζ :=
      (isUnit_totalCovOp hσ ζ).unit_spec
    change ((↑u⁻¹ : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) *
      totalCovOp σSq ζ) x = x
    rw [← hu, u.inv_mul, one_apply_eq_self]
  right_inv x := by
    let u := (isUnit_totalCovOp hσ ζ).unit
    have hu : (u : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)) =
        totalCovOp σSq ζ :=
      (isUnit_totalCovOp hσ ζ).unit_spec
    change (totalCovOp σSq ζ *
      (↑u⁻¹ : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M))) x = x
    rw [← hu, u.mul_inv, one_apply_eq_self]
  continuous_toFun := (totalCovOp σSq ζ).continuous
  continuous_invFun := (↑(isUnit_totalCovOp hσ ζ).unit⁻¹ :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)).continuous

/-- Forward evaluation of `totalCovEquiv`. -/
@[simp]
theorem totalCovEquiv_apply {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (v : EuclideanSpace ℂ (Fin M)) :
    totalCovEquiv hσ ζ v = totalCovOp σSq ζ v := by rfl

/-- Applying `totalCovOp` to the inverse image under `totalCovEquiv`. -/
@[simp]
theorem apply_totalCovEquiv_symm {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (v : EuclideanSpace ℂ (Fin M)) :
    totalCovOp σSq ζ ((totalCovEquiv hσ ζ).symm v) = v :=
  (totalCovEquiv hσ ζ).apply_symm_apply v

end RankOneAndCovariance

/-! ### Generalized Rayleigh Quotient Maximization -/

section GeneralizedRayleigh

/-- Generalized Rayleigh quotient `‖⟪g, ζ⟫_ℂ‖ ^ 2 / Complex.re ⟪g, A g⟫_ℂ` on
`EuclideanSpace ℂ (Fin M)`. -/
@[expose] noncomputable def genRayleighQuotient {M : ℕ}
    (A : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M))
    (ζ g : EuclideanSpace ℂ (Fin M)) : ℝ :=
  ‖⟪g, ζ⟫_ℂ‖ ^ 2 / Complex.re ⟪g, A g⟫_ℂ

/-- Definitional equality for `genRayleighQuotient`. -/
theorem genRayleighQuotient_def {M : ℕ}
    (A : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M))
    (ζ g : EuclideanSpace ℂ (Fin M)) :
    genRayleighQuotient A ζ g = ‖⟪g, ζ⟫_ℂ‖ ^ 2 / Complex.re ⟪g, A g⟫_ℂ := rfl

/-- Nonzero complex scaling invariance of `genRayleighQuotient`. -/
theorem genRayleighQuotient_smul {M : ℕ}
    (A : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M))
    (ζ g : EuclideanSpace ℂ (Fin M)) {c : ℂ} (hc : c ≠ 0) :
    genRayleighQuotient A ζ (c • g) = genRayleighQuotient A ζ g := by
  rw [genRayleighQuotient_def, genRayleighQuotient_def, inner_smul_left, map_smul,
    inner_smul_left, inner_smul_right, norm_mul, starRingEnd_apply, norm_star, mul_pow]
  have hmul : star c * (c * ⟪g, A g⟫_ℂ) = ((‖c‖ ^ 2 : ℝ) : ℂ) * ⟪g, A g⟫_ℂ := by
    rw [← mul_assoc, mul_comm (star c) c, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hmul, Complex.re_ofReal_mul]
  have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  exact mul_div_mul_left _ _ hc2

private lemma genRayleighQuotient_le_of_isPositive_of_eq {M : ℕ}
    {A : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M)}
    (hA : A.IsPositive)
    (hApos : ∀ x : EuclideanSpace ℂ (Fin M), x ≠ 0 → 0 < Complex.re ⟪x, A x⟫_ℂ)
    {ζ w : EuclideanSpace ℂ (Fin M)} (hw : A w = ζ) (g : EuclideanSpace ℂ (Fin M)) :
    genRayleighQuotient A ζ g ≤ Complex.re ⟪w, ζ⟫_ℂ := by
  have hq_nonneg : 0 ≤ Complex.re ⟪w, ζ⟫_ℂ := by
    rw [← hw]
    exact hA.re_inner_nonneg_right w
  rw [genRayleighQuotient_def]
  by_cases hgz : ⟪g, ζ⟫_ℂ = 0
  · simp [hgz, hq_nonneg]
  · have hg0 : g ≠ 0 := fun h ↦ hgz (by simp [h])
    have hw0 : w ≠ 0 := fun h ↦ hgz (by rw [← hw, h, map_zero, inner_zero_right])
    have hp : 0 < Complex.re ⟪g, A g⟫_ℂ := hApos g hg0
    have hq : 0 < Complex.re ⟪w, ζ⟫_ℂ := by
      rw [← hw]
      exact hApos w hw0
    set r : ℝ := ‖⟪g, ζ⟫_ℂ‖
    have hr : 0 < r := norm_pos_iff.mpr hgz
    set α : ℂ := star ⟪g, ζ⟫_ℂ / (r : ℂ)
    have hα_mul : α * ⟪g, ζ⟫_ℂ = (r : ℂ) := by
      simp only [α, Complex.star_def]
      rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ ⟪g, ζ⟫_ℂ) ⟪g, ζ⟫_ℂ, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    have hα_norm : star α * α = 1 := by
      have hnorm1 : ‖α‖ = 1 := by
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
      simp only [Complex.star_def]
      rw [mul_comm (starRingEnd ℂ α) α, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1,
        one_pow, Complex.ofReal_one]
    set t : ℝ := r / Complex.re ⟪w, ζ⟫_ℂ
    set v : EuclideanSpace ℂ (Fin M) := g - ((t : ℂ) * α) • w
    have hv_nonneg : 0 ≤ Complex.re ⟪v, A v⟫_ℂ := hA.re_inner_nonneg_right v
    have hAv : A v = A g - ((t : ℂ) * α) • ζ := by
      rw [map_sub, map_smul, hw]
    have hsymm : ⟪w, A g⟫_ℂ = star ⟪g, ζ⟫_ℂ := by
      have h1 : ⟪A w, g⟫_ℂ = ⟪w, A g⟫_ℂ := hA.isSymmetric w g
      rw [← h1, hw, Complex.star_def, inner_conj_symm]
    have hre_cross1 : Complex.re (((t : ℂ) * α) * ⟪g, ζ⟫_ℂ) = t * r := by
      rw [mul_assoc, hα_mul, ← Complex.ofReal_mul]
      exact Complex.ofReal_re _
    have hre_cross2 : Complex.re (star ((t : ℂ) * α) * ⟪w, A g⟫_ℂ) = t * r := by
      rw [hsymm]
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
      calc
        Complex.re ((t : ℂ) * starRingEnd ℂ α * starRingEnd ℂ ⟪g, ζ⟫_ℂ)
            = Complex.re ((t : ℂ) * starRingEnd ℂ (α * ⟪g, ζ⟫_ℂ)) := by
                rw [map_mul, mul_assoc]
        _ = Complex.re ((t : ℂ) * starRingEnd ℂ (r : ℂ)) := by rw [hα_mul]
        _ = Complex.re (((t * r : ℝ) : ℂ)) := by
                rw [Complex.conj_ofReal, Complex.ofReal_mul]
        _ = t * r := Complex.ofReal_re _
    have hre_quad : Complex.re (star ((t : ℂ) * α) * ((t : ℂ) * α) * ⟪w, ζ⟫_ℂ) =
        t ^ 2 * Complex.re ⟪w, ζ⟫_ℂ := by
      have hcoef : star ((t : ℂ) * α) * ((t : ℂ) * α) = ((t ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
        have hα' : starRingEnd ℂ α * α = 1 := by simpa [Complex.star_def] using hα_norm
        calc
          (t : ℂ) * starRingEnd ℂ α * ((t : ℂ) * α)
              = ((t : ℂ) * (t : ℂ)) * (starRingEnd ℂ α * α) := by ring
          _ = ((t ^ 2 : ℝ) : ℂ) * 1 := by rw [hα', ← sq, Complex.ofReal_pow]
          _ = ((t ^ 2 : ℝ) : ℂ) := mul_one _
      rw [hcoef, Complex.re_ofReal_mul]
    have hexp : Complex.re ⟪v, A v⟫_ℂ =
        Complex.re ⟪g, A g⟫_ℂ - 2 * (t * r) + t ^ 2 * Complex.re ⟪w, ζ⟫_ℂ := by
      rw [hAv, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_left, inner_smul_right, inner_smul_right]
      simp only [Complex.sub_re]
      have hcross1' : Complex.re ((t : ℂ) * α * ⟪g, ζ⟫_ℂ) = t * r := hre_cross1
      have hcross2' : Complex.re (starRingEnd ℂ ((t : ℂ) * α) * ⟪w, A g⟫_ℂ) = t * r := by
        simpa [Complex.star_def] using hre_cross2
      have hquad' : Complex.re (starRingEnd ℂ ((t : ℂ) * α) * ((t : ℂ) * α * ⟪w, ζ⟫_ℂ)) =
          t ^ 2 * Complex.re ⟪w, ζ⟫_ℂ := by
        rw [← mul_assoc]
        simpa [Complex.star_def] using hre_quad
      rw [hcross1', hcross2', hquad']
      ring
    rw [hexp] at hv_nonneg
    have hmul_q : 0 ≤ Complex.re ⟪w, ζ⟫_ℂ *
        (Complex.re ⟪g, A g⟫_ℂ - 2 * (t * r) + t ^ 2 * Complex.re ⟪w, ζ⟫_ℂ) :=
      mul_nonneg hq.le hv_nonneg
    have hqt : Complex.re ⟪w, ζ⟫_ℂ * t = r := mul_div_cancel₀ r hq.ne'
    have hr_sq : r ^ 2 ≤ Complex.re ⟪w, ζ⟫_ℂ * Complex.re ⟪g, A g⟫_ℂ := by
      nlinarith [sq_nonneg (Complex.re ⟪w, ζ⟫_ℂ * t - r)]
    rw [div_le_iff₀ hp]
    linarith

/-- Generalized Rayleigh quotient upper bound: for `0 < σSq` and
`(interferencePlusNoiseOp σSq ζ n) w = ζ n`, every `g` satisfies
`genRayleighQuotient (interferencePlusNoiseOp σSq ζ n) (ζ n) g ≤ Complex.re ⟪w, ζ n⟫_ℂ`. -/
theorem genRayleighQuotient_le_of_eq {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N)
    {w : EuclideanSpace ℂ (Fin M)} (hw : interferencePlusNoiseOp σSq ζ n w = ζ n)
    (g : EuclideanSpace ℂ (Fin M)) :
    genRayleighQuotient (interferencePlusNoiseOp σSq ζ n) (ζ n) g ≤ Complex.re ⟪w, ζ n⟫_ℂ :=
  genRayleighQuotient_le_of_isPositive_of_eq
    (interferencePlusNoiseOp_isPositive hσ.le ζ n)
    (fun _ hx ↦ re_inner_interferencePlusNoiseOp_pos hσ ζ n hx) hw g

/-- Exact attainment of the generalized Rayleigh quotient upper bound at `g = (‖w‖⁻¹ : ℂ) • w`
when `w ≠ 0` and `(interferencePlusNoiseOp σSq ζ n) w = ζ n`. -/
theorem genRayleighQuotient_eq_of_eq {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N)
    {w : EuclideanSpace ℂ (Fin M)} (hw : interferencePlusNoiseOp σSq ζ n w = ζ n)
    (hw0 : w ≠ 0) :
    genRayleighQuotient (interferencePlusNoiseOp σSq ζ n) (ζ n) ((‖w‖⁻¹ : ℂ) • w) =
      Complex.re ⟪w, ζ n⟫_ℂ := by
  have hnorm_inv : (‖w‖⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))
  rw [genRayleighQuotient_smul _ _ _ hnorm_inv, genRayleighQuotient_def, ← hw]
  have him : Complex.im ⟪w, interferencePlusNoiseOp σSq ζ n w⟫_ℂ = 0 := by
    rw [interferencePlusNoiseOp_inner_self]
    exact Complex.ofReal_im _
  have hre_pos : 0 < Complex.re ⟪w, interferencePlusNoiseOp σSq ζ n w⟫_ℂ :=
    re_inner_interferencePlusNoiseOp_pos hσ ζ n hw0
  have hnorm_sq : ‖⟪w, interferencePlusNoiseOp σSq ζ n w⟫_ℂ‖ ^ 2 =
      Complex.re ⟪w, interferencePlusNoiseOp σSq ζ n w⟫_ℂ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, him, mul_zero, add_zero, sq]
  rw [hnorm_sq, sq, mul_div_cancel_right₀ _ hre_pos.ne']

end GeneralizedRayleigh

/-! ### Sherman–Morrison Proportionality and Unit Beamformer Maximization -/

section ShermanMorrison

/-- Sherman–Morrison identity: if `(totalCovOp σSq ζ) u = ζ n`, then
`(interferencePlusNoiseOp σSq ζ n) u = (1 - ⟪ζ n, u⟫_ℂ) • ζ n`. -/
theorem interferencePlusNoiseOp_apply_of_totalCovOp_eq {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N)
    {u : EuclideanSpace ℂ (Fin M)} (hu : totalCovOp σSq ζ u = ζ n) :
    interferencePlusNoiseOp σSq ζ n u = (1 - ⟪ζ n, u⟫_ℂ) • ζ n := by
  have hadd := totalCovOp_apply_eq_add σSq ζ n u
  rw [hu] at hadd
  rw [sub_smul, one_smul]
  exact eq_sub_of_add_eq hadd.symm

/-- When `(totalCovOp σSq ζ) u = ζ n`, the scalar `1 - ⟪ζ n, u⟫_ℂ` has zero imaginary part. -/
theorem im_one_sub_inner_eq_zero_of_totalCovOp_eq {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N)
    {u : EuclideanSpace ℂ (Fin M)} (hu : totalCovOp σSq ζ u = ζ n) :
    Complex.im (1 - ⟪ζ n, u⟫_ℂ) = 0 := by
  have hinner : ⟪ζ n, u⟫_ℂ = ⟪u, totalCovOp σSq ζ u⟫_ℂ := by
    have h1 : ⟪totalCovOp σSq ζ u, u⟫_ℂ = ⟪u, totalCovOp σSq ζ u⟫_ℂ :=
      (totalCovOp_isSelfAdjoint σSq ζ).isSymmetric u u
    rw [← h1, hu]
  rw [Complex.sub_im, Complex.one_im, hinner, totalCovOp_inner_self, Complex.ofReal_im, sub_zero]

/-- When `0 < σSq` and `(totalCovOp σSq ζ) u = ζ n`, the scalar `1 - ⟪ζ n, u⟫_ℂ` has strictly
positive real part. -/
theorem re_one_sub_inner_pos_of_totalCovOp_eq {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N)
    {u : EuclideanSpace ℂ (Fin M)} (hu : totalCovOp σSq ζ u = ζ n) :
    0 < Complex.re (1 - ⟪ζ n, u⟫_ℂ) := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hsm := interferencePlusNoiseOp_apply_of_totalCovOp_eq σSq ζ n hu
    have hinner_u : ⟪u, interferencePlusNoiseOp σSq ζ n u⟫_ℂ =
        (1 - ⟪ζ n, u⟫_ℂ) * ⟪u, ζ n⟫_ℂ := by
      rw [hsm, inner_smul_right]
    have hB_self : ⟪u, totalCovOp σSq ζ u⟫_ℂ = ⟪ζ n, u⟫_ℂ := by
      have h1 : ⟪totalCovOp σSq ζ u, u⟫_ℂ = ⟪u, totalCovOp σSq ζ u⟫_ℂ :=
        (totalCovOp_isSelfAdjoint σSq ζ).isSymmetric u u
      rw [← h1, hu]
    have huζ : ⟪u, ζ n⟫_ℂ = ((Complex.re ⟪ζ n, u⟫_ℂ : ℝ) : ℂ) := by
      calc
        ⟪u, ζ n⟫_ℂ = ⟪u, totalCovOp σSq ζ u⟫_ℂ := by rw [hu]
        _ = ((σSq * ‖u‖ ^ 2 + ∑ k, ‖⟪u, ζ k⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := totalCovOp_inner_self σSq ζ u
        _ = ((Complex.re ⟪u, totalCovOp σSq ζ u⟫_ℂ : ℝ) : ℂ) := by
            rw [totalCovOp_re_inner_self]
        _ = ((Complex.re ⟪ζ n, u⟫_ℂ : ℝ) : ℂ) := by rw [hB_self]
    have h1sub : 1 - ⟪ζ n, u⟫_ℂ = ((Complex.re (1 - ⟪ζ n, u⟫_ℂ) : ℝ) : ℂ) := by
      apply Complex.ext
      · rfl
      · exact im_one_sub_inner_eq_zero_of_totalCovOp_eq σSq ζ n hu
    have hprod : Complex.re ⟪u, interferencePlusNoiseOp σSq ζ n u⟫_ℂ =
        Complex.re (1 - ⟪ζ n, u⟫_ℂ) * Complex.re ⟪ζ n, u⟫_ℂ := by
      rw [hinner_u, h1sub, huζ, ← Complex.ofReal_mul]
      exact Complex.ofReal_re _
    have hA_pos : 0 < Complex.re ⟪u, interferencePlusNoiseOp σSq ζ n u⟫_ℂ :=
      re_inner_interferencePlusNoiseOp_pos hσ ζ n hu0
    have hB_pos : 0 < Complex.re ⟪ζ n, u⟫_ℂ := by
      rw [← hB_self]
      exact re_inner_totalCovOp_pos hσ ζ hu0
    rw [hprod] at hA_pos
    exact pos_of_mul_pos_left hA_pos hB_pos.le

/-- Real scalar representation of `1 - ⟪ζ n, u⟫_ℂ` when `(totalCovOp σSq ζ) u = ζ n`. -/
theorem one_sub_inner_eq_ofReal_of_totalCovOp_eq {M N : ℕ} (σSq : ℝ)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N)
    {u : EuclideanSpace ℂ (Fin M)} (hu : totalCovOp σSq ζ u = ζ n) :
    1 - ⟪ζ n, u⟫_ℂ = ((Complex.re (1 - ⟪ζ n, u⟫_ℂ) : ℝ) : ℂ) := by
  apply Complex.ext
  · rfl
  · exact im_one_sub_inner_eq_zero_of_totalCovOp_eq σSq ζ n hu

/-- Proportionality between the total-covariance solution `u` and the interference-plus-noise
solution `w`: if `(totalCovOp σSq ζ) u = ζ n` and `(interferencePlusNoiseOp σSq ζ n) w = ζ n`
with `0 < σSq`, then `u = (Complex.re (1 - ⟪ζ n, u⟫_ℂ) : ℂ) • w`. -/
theorem eq_smul_of_totalCovOp_eq_of_interferencePlusNoiseOp_eq {M N : ℕ} {σSq : ℝ}
    (hσ : 0 < σSq) (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N)
    {u w : EuclideanSpace ℂ (Fin M)}
    (hu : totalCovOp σSq ζ u = ζ n)
    (hw : interferencePlusNoiseOp σSq ζ n w = ζ n) :
    u = ((Complex.re (1 - ⟪ζ n, u⟫_ℂ) : ℝ) : ℂ) • w := by
  have hsm : interferencePlusNoiseEquiv hσ ζ n u =
      interferencePlusNoiseEquiv hσ ζ n
        (((Complex.re (1 - ⟪ζ n, u⟫_ℂ) : ℝ) : ℂ) • w) := by
    simp only [interferencePlusNoiseEquiv_apply]
    rw [interferencePlusNoiseOp_apply_of_totalCovOp_eq σSq ζ n hu,
      ← one_sub_inner_eq_ofReal_of_totalCovOp_eq σSq ζ n hu, map_smul, hw]
  exact (interferencePlusNoiseEquiv hσ ζ n).injective hsm

/-- Normalization invariance under Sherman–Morrison proportionality:
`(‖u‖⁻¹ : ℂ) • u = (‖w‖⁻¹ : ℂ) • w`. -/
theorem norm_inv_smul_eq_of_totalCovOp_eq {M N : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N)
    {u w : EuclideanSpace ℂ (Fin M)}
    (hu : totalCovOp σSq ζ u = ζ n)
    (hw : interferencePlusNoiseOp σSq ζ n w = ζ n) :
    (‖u‖⁻¹ : ℂ) • u = (‖w‖⁻¹ : ℂ) • w := by
  set α : ℝ := Complex.re (1 - ⟪ζ n, u⟫_ℂ)
  have hα : 0 < α := re_one_sub_inner_pos_of_totalCovOp_eq hσ ζ n hu
  have huw : u = (α : ℂ) • w :=
    eq_smul_of_totalCovOp_eq_of_interferencePlusNoiseOp_eq hσ ζ n hu hw
  rw [huw, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα.le, smul_smul]
  congr 1
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  calc
    ((α * ‖w‖ : ℝ) : ℂ)⁻¹ * (α : ℂ)
        = ((α : ℂ) * (‖w‖ : ℂ))⁻¹ * (α : ℂ) := by rw [Complex.ofReal_mul]
    _ = ((α : ℂ)⁻¹ * (‖w‖ : ℂ)⁻¹) * (α : ℂ) := by rw [mul_inv]
    _ = (‖w‖ : ℂ)⁻¹ * ((α : ℂ)⁻¹ * (α : ℂ)) := by ring
    _ = (‖w‖ : ℂ)⁻¹ := by rw [inv_mul_cancel₀ hα_ne, mul_one]

/-- Canonical unit-norm beamformer associated with `v : EuclideanSpace ℂ (Fin M)` for `0 < M`,
normalizing `v` when `v ≠ 0` and returning `EuclideanSpace.single ⟨0, hM⟩ 1` when `v = 0`. -/
noncomputable def unitBeamformer {M : ℕ} (hM : 0 < M)
    (v : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M) := by
  classical
  exact if v = 0 then EuclideanSpace.single ⟨0, hM⟩ 1 else (‖v‖⁻¹ : ℂ) • v

/-- Definitional equality for `unitBeamformer`. -/
theorem unitBeamformer_def {M : ℕ} (hM : 0 < M) (v : EuclideanSpace ℂ (Fin M)) :
    unitBeamformer hM v =
      @ite _ (v = 0) (Classical.propDecidable _)
        (EuclideanSpace.single ⟨0, hM⟩ 1) ((‖v‖⁻¹ : ℂ) • v) := by
  classical
  dsimp only [unitBeamformer]
  congr 1

/-- Every `unitBeamformer hM v` has unit Euclidean norm `‖unitBeamformer hM v‖ = 1`. -/
@[simp]
theorem norm_unitBeamformer {M : ℕ} (hM : 0 < M) (v : EuclideanSpace ℂ (Fin M)) :
    ‖unitBeamformer hM v‖ = 1 := by
  classical
  rw [unitBeamformer]
  split_ifs with hv
  · simp
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Equality of unit beamformers induced by the total-covariance solution `u` and the
interference-plus-noise solution `w`. -/
theorem unitBeamformer_eq_of_totalCovOp_eq {M N : ℕ} (hM : 0 < M) {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N)
    {u w : EuclideanSpace ℂ (Fin M)}
    (hu : totalCovOp σSq ζ u = ζ n)
    (hw : interferencePlusNoiseOp σSq ζ n w = ζ n) :
    unitBeamformer hM u = unitBeamformer hM w := by
  classical
  have hα : 0 < Complex.re (1 - ⟪ζ n, u⟫_ℂ) :=
    re_one_sub_inner_pos_of_totalCovOp_eq hσ ζ n hu
  have huw : u = ((Complex.re (1 - ⟪ζ n, u⟫_ℂ) : ℝ) : ℂ) • w :=
    eq_smul_of_totalCovOp_eq_of_interferencePlusNoiseOp_eq hσ ζ n hu hw
  have hzero : u = 0 ↔ w = 0 := by
    rw [huw, smul_eq_zero, Complex.ofReal_eq_zero, or_iff_right hα.ne']
  rw [unitBeamformer, unitBeamformer]
  split_ifs with hu0 hw0 hw0
  · rfl
  · exact False.elim (hw0 (hzero.mp hu0))
  · exact False.elim (hu0 (hzero.mpr hw0))
  · exact norm_inv_smul_eq_of_totalCovOp_eq hσ ζ n hu hw

/-- Global optimality of `unitBeamformer hM w` on `{g | ‖g‖ = 1}` when
`(interferencePlusNoiseOp σSq ζ n) w = ζ n` and `0 < σSq`. -/
theorem isMaxOn_genRayleighQuotient_unitBeamformer_of_interferencePlusNoiseOp_eq
    {M N : ℕ} (hM : 0 < M) {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N)
    {w : EuclideanSpace ℂ (Fin M)} (hw : interferencePlusNoiseOp σSq ζ n w = ζ n) :
    IsMaxOn (genRayleighQuotient (interferencePlusNoiseOp σSq ζ n) (ζ n))
      {g | ‖g‖ = 1} (unitBeamformer hM w) := by
  intro g _
  classical
  by_cases hw0 : w = 0
  · have hζ0 : ζ n = 0 := by rw [← hw, hw0, map_zero]
    simp [genRayleighQuotient_def, hζ0]
  · have hunit : unitBeamformer hM w = (‖w‖⁻¹ : ℂ) • w := by
      rw [unitBeamformer, ite_eq_right]
      exact fun h ↦ False.elim (hw0 h)
    rw [hunit, genRayleighQuotient_eq_of_eq hσ ζ n hw hw0]
    exact genRayleighQuotient_le_of_eq hσ ζ n hw g

/-- Global optimality of the Sherman–Morrison unit beamformer `unitBeamformer hM u` on
`{g | ‖g‖ = 1}` when `(totalCovOp σSq ζ) u = ζ n` and `0 < σSq`. -/
theorem isMaxOn_genRayleighQuotient_unitBeamformer_of_totalCovOp_eq
    {M N : ℕ} (hM : 0 < M) {σSq : ℝ} (hσ : 0 < σSq)
    (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N)
    {u : EuclideanSpace ℂ (Fin M)} (hu : totalCovOp σSq ζ u = ζ n) :
    IsMaxOn (genRayleighQuotient (interferencePlusNoiseOp σSq ζ n) (ζ n))
      {g | ‖g‖ = 1} (unitBeamformer hM u) := by
  set w : EuclideanSpace ℂ (Fin M) := (interferencePlusNoiseEquiv hσ ζ n).symm (ζ n)
  have hw : interferencePlusNoiseOp σSq ζ n w = ζ n :=
    apply_interferencePlusNoiseEquiv_symm hσ ζ n (ζ n)
  rw [unitBeamformer_eq_of_totalCovOp_eq hM hσ ζ n hu hw]
  exact isMaxOn_genRayleighQuotient_unitBeamformer_of_interferencePlusNoiseOp_eq hM hσ ζ n hw

/-- Existence of a unit-norm global maximizer of `genRayleighQuotient` on `{g | ‖g‖ = 1}` for
`0 < M` and `0 < σSq`. -/
theorem exists_isMaxOn_genRayleighQuotient_sphere {M N : ℕ} (hM : 0 < M) {σSq : ℝ}
    (hσ : 0 < σSq) (ζ : Fin N → EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    ∃ gStar : EuclideanSpace ℂ (Fin M), ‖gStar‖ = 1 ∧
      IsMaxOn (genRayleighQuotient (interferencePlusNoiseOp σSq ζ n) (ζ n))
        {g | ‖g‖ = 1} gStar := by
  set u : EuclideanSpace ℂ (Fin M) := (totalCovEquiv hσ ζ).symm (ζ n)
  have hu : totalCovOp σSq ζ u = ζ n := apply_totalCovEquiv_symm hσ ζ (ζ n)
  exact ⟨unitBeamformer hM u, norm_unitBeamformer hM u,
    isMaxOn_genRayleighQuotient_unitBeamformer_of_totalCovOp_eq hM hσ ζ n hu⟩

end ShermanMorrison

/-! ### Concrete `Fin 2` Witness -/

section Witness

-- Concrete `Fin 2` witness verifying Sherman–Morrison proportionality, real positivity of
-- `1 - ⟪ζ 0, u⟫_ℂ`, equality of normalized unit beamformers, and strict generalized Rayleigh
-- quotient suboptimality of an orthogonal vector.
example :
    ∃ (σSq : ℝ) (ζ : Fin 2 → EuclideanSpace ℂ (Fin 2))
      (u w gOrth : EuclideanSpace ℂ (Fin 2)),
      0 < σSq ∧
      totalCovOp σSq ζ u = ζ 0 ∧
      interferencePlusNoiseOp σSq ζ 0 w = ζ 0 ∧
      0 < Complex.re (1 - ⟪ζ 0, u⟫_ℂ) ∧
      Complex.im (1 - ⟪ζ 0, u⟫_ℂ) = 0 ∧
      unitBeamformer (by decide : 0 < 2) u = unitBeamformer (by decide : 0 < 2) w ∧
      ‖gOrth‖ = 1 ∧
      genRayleighQuotient (interferencePlusNoiseOp σSq ζ 0) (ζ 0) gOrth <
        genRayleighQuotient (interferencePlusNoiseOp σSq ζ 0) (ζ 0)
          (unitBeamformer (by decide : 0 < 2) u) := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let ζ : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![e0, e1]
  let u : EuclideanSpace ℂ (Fin 2) := ((1 / 2 : ℝ) : ℂ) • e0
  let w : EuclideanSpace ℂ (Fin 2) := e0
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he00 : ⟪e0, e0⟫_ℂ = 1 := by simp [e0]
  have he10 : ⟪e1, e0⟫_ℂ = 0 := by
    simp [e0, e1, EuclideanSpace.inner_single_left]
  have hu_eq : totalCovOp 1 ζ u = ζ 0 := by
    rw [totalCovOp_apply, Fin.sum_univ_two]
    simp only [ζ, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, one_smul]
    rw [inner_smul_right, inner_smul_right, he00, he10]
    simp only [u, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_one, mul_zero,
      zero_smul, add_zero]
    module
  have hw_eq : interferencePlusNoiseOp 1 ζ 0 w = ζ 0 := by
    rw [interferencePlusNoiseOp_apply]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton]
    simp only [ζ, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, one_smul, w]
    rw [he10, zero_smul, add_zero]
  refine ⟨1, ζ, u, w, e1, one_pos, hu_eq, hw_eq,
    re_one_sub_inner_pos_of_totalCovOp_eq one_pos ζ 0 hu_eq,
    im_one_sub_inner_eq_zero_of_totalCovOp_eq 1 ζ 0 hu_eq,
    unitBeamformer_eq_of_totalCovOp_eq (by decide) one_pos ζ 0 hu_eq hw_eq,
    he1_norm, ?_⟩
  rw [unitBeamformer_eq_of_totalCovOp_eq (by decide) one_pos ζ 0 hu_eq hw_eq]
  have hw_ne : w ≠ 0 := by
    intro h
    have h0 := he0_norm
    rw [show e0 = w from rfl, h, norm_zero] at h0
    norm_num at h0
  have hunit_w : unitBeamformer (by decide : 0 < 2) w = (‖w‖⁻¹ : ℂ) • w := by
    classical
    rw [unitBeamformer, ite_eq_right]
    exact fun h ↦ False.elim (hw_ne h)
  rw [hunit_w, genRayleighQuotient_eq_of_eq one_pos ζ 0 hw_eq hw_ne]
  have hgOrth_val : genRayleighQuotient (interferencePlusNoiseOp 1 ζ 0) (ζ 0) e1 = 0 := by
    rw [genRayleighQuotient_def]
    simp only [ζ, Matrix.cons_val_zero]
    rw [he10]
    simp
  rw [hgOrth_val]
  have hw_val : Complex.re ⟪w, ζ 0⟫_ℂ = 1 := by
    simp only [ζ, Matrix.cons_val_zero, w, he00, Complex.one_re]
  linarith

end Witness

end PaperLib.Optimization.FractionalProgramming
