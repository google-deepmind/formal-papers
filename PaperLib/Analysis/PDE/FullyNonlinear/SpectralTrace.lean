module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# Spectral Trace Decomposition, Nuclear Bounds, and Subspace Traces

Spectral positive-part and negative-part traces `matrixPosPartTrace` and `matrixNegPartTrace`
on `Matrix ι ι ℝ`, their decomposition of the Pucci extremal operators `pucciMax` and
`pucciMin`, trace comparability inequalities, nuclear/Frobenius norm bounds, continuity in the
product topology, orthogonal subspace projection matrices `subspaceProjMatrix`, subspace traces
`subspaceTrace`, and the attained Rayleigh/Ky Fan variational characterization over all linear
subspaces of `EuclideanSpace ℝ ι`.

## Main declarations

* `PaperLib.FullyNonlinearElliptic.matrixPosPartTrace`,
  `PaperLib.FullyNonlinearElliptic.matrixNegPartTrace`: positive- and negative-part eigenvalue
  trace sums of `coefficientSymmetricPart M`, with `_def`, nonnegativity, homogeneity,
  subadditivity, `trace_eq_matrixPosPartTrace_sub_matrixNegPartTrace`, positive-semidefinite
  reductions, and diagonal evaluations.
* `PaperLib.FullyNonlinearElliptic.pucciMax_eq_mul_matrixPosPartTrace_sub`,
  `PaperLib.FullyNonlinearElliptic.pucciMin_eq_mul_matrixPosPartTrace_sub`: spectral
  decomposition of `pucciMax` and `pucciMin`, plus trace comparability bounds under sign
  assumptions.
* `PaperLib.FullyNonlinearElliptic.matrixPosPartTrace_add_matrixNegPartTrace`,
  `PaperLib.FullyNonlinearElliptic.abs_dotProduct_mulVec_le_nuclear`,
  `PaperLib.FullyNonlinearElliptic.sum_sq_le_sq_nuclear`,
  `PaperLib.FullyNonlinearElliptic.abs_apply_le_nuclear`,
  `PaperLib.FullyNonlinearElliptic.nuclear_le_sqrt_card_mul_sqrt_sum_sq`,
  `PaperLib.FullyNonlinearElliptic.continuous_matrixPosPartTrace`,
  `PaperLib.FullyNonlinearElliptic.continuous_matrixNegPartTrace`,
  `PaperLib.FullyNonlinearElliptic.continuous_pucciMax`,
  `PaperLib.FullyNonlinearElliptic.continuous_pucciMin`: nuclear/Frobenius bounds and
  product-topology continuity.
* `PaperLib.FullyNonlinearElliptic.subspaceProjMatrix`,
  `PaperLib.FullyNonlinearElliptic.subspaceTrace`: orthogonal projection matrix and subspace
  trace `(subspaceProjMatrix V * M).trace`, with symmetry, idempotence, Loewner bounds
  `0 ≤ P ≤ 1`, `trace_subspaceProjMatrix`, linearity, and orthonormal-basis evaluation.
* `PaperLib.FullyNonlinearElliptic.neg_matrixNegPartTrace_le_subspaceTrace`,
  `PaperLib.FullyNonlinearElliptic.subspaceTrace_le_matrixPosPartTrace`,
  `PaperLib.FullyNonlinearElliptic.isGreatest_range_subspaceTrace`,
  `PaperLib.FullyNonlinearElliptic.isLeast_range_subspaceTrace`,
  `PaperLib.FullyNonlinearElliptic.sSup_range_subspaceTrace`,
  `PaperLib.FullyNonlinearElliptic.sInf_range_subspaceTrace`: attained Rayleigh/Ky Fan
  extremal identities.
-/

public section

noncomputable section

namespace PaperLib.FullyNonlinearElliptic

open Matrix Set TauCeti.PDE Unitary
open scoped MatrixOrder RealInnerProductSpace

/-! ### Private algebraic, topological, and rank-one helpers -/

private lemma min_zero_eq_neg_max_neg (x : ℝ) : min x 0 = -max (-x) 0 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [min_eq_right hx, max_eq_right (neg_nonpos.mpr hx), neg_zero]
  · rw [min_eq_left hx.le, max_eq_left (neg_nonneg.mpr hx.le), neg_neg]

private lemma max_add_max_neg (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · rw [max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le), zero_add, abs_of_neg hx]

private lemma sum_sq_le_sq_sum_of_nonneg {κ : Type*} [Fintype κ] (f : κ → ℝ)
    (hf : ∀ k, 0 ≤ f k) : ∑ k, f k ^ 2 ≤ (∑ k, f k) ^ 2 := by
  rw [sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ k)) (hf k)

private lemma continuous_sum_of_continuous {X κ : Type*} [TopologicalSpace X] (s : Finset κ)
    {f : κ → X → ℝ} (hf : ∀ k ∈ s, Continuous (f k)) : Continuous fun x ↦ ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ k ∈ insert a s, f k x) = fun x ↦ f a x + ∑ k ∈ s, f k x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma single_one_ofLp_apply {ι : Type*} [DecidableEq ι] (i j : ι) :
    (EuclideanSpace.single j (1 : ℝ)).ofLp i = if i = j then 1 else 0 := by
  change Pi.single (M := fun _ : ι ↦ ℝ) j (1 : ℝ) i = if i = j then 1 else 0
  by_cases hij : i = j <;> simp [hij]

section RankOneHelpers

variable {ι : Type*} [Fintype ι]

private lemma dotProduct_coefficientSymmetricPart_mulVec (M : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ (coefficientSymmetricPart M *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  have h := matrixBilinearForm_coefficientSymmetricPart_apply M v v
  simp only [matrixBilinearForm_apply] at h; linarith

private lemma starProjection_span_orthonormal {κ : Type*} [Fintype κ]
    {v : κ → EuclideanSpace ℝ ι} (hv : Orthonormal ℝ v) (y : EuclideanSpace ℝ ι) :
    (Submodule.span ℝ (Set.range v)).starProjection y = ∑ k : κ, inner ℝ (v k) y • v k := by
  classical
  set V := Submodule.span ℝ (Set.range v)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun k _ ↦ V.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)) fun w hw ↦ ?_
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hw
  rintro _ ⟨l, rfl⟩
  have horth : ∀ k : κ, inner ℝ (v k) (v l) = if k = l then 1 else 0 := fun k ↦ by
    by_cases hkl : k = l
    · subst hkl; simp [hv.1 k]
    · simp [hkl, hv.2 hkl]
  rw [inner_sub_left, sum_inner]
  have hsum : ∑ k : κ, inner ℝ (inner ℝ (v k) y • v k) (v l) = inner ℝ (v l) y := by
    simp only [inner_smul_left, RCLike.conj_to_real, horth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, real_inner_comm y, sub_self]

private lemma trace_mul_of_rank_one {κ : Type*} [Fintype κ]
    {P M : Matrix ι ι ℝ} {v : κ → EuclideanSpace ℝ ι}
    (hP : ∀ i j, P i j = ∑ k : κ, (v k).ofLp i * (v k).ofLp j) :
    (P * M).trace = ∑ k : κ, (v k).ofLp ⬝ᵥ (M *ᵥ (v k).ofLp) := by
  rw [trace]; simp only [diag_apply, Matrix.mul_apply, hP, Finset.sum_mul]
  calc ∑ i, ∑ j, ∑ k : κ, (v k).ofLp i * (v k).ofLp j * M j i
      = ∑ i, ∑ k : κ, ∑ j, (v k).ofLp i * (v k).ofLp j * M j i :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : κ, ∑ i, ∑ j, (v k).ofLp i * (v k).ofLp j * M j i := Finset.sum_comm
    _ = ∑ k : κ, ∑ j, ∑ i, (v k).ofLp i * (v k).ofLp j * M j i :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : κ, (v k).ofLp ⬝ᵥ (M *ᵥ (v k).ofLp) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          simp only [dotProduct, mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end RankOneHelpers

/-! ### Spectral positive-part and negative-part traces -/

section SpectralTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of the positive parts of the real eigenvalues of `coefficientSymmetricPart M`. -/
def matrixPosPartTrace (M : Matrix ι ι ℝ) : ℝ :=
  ∑ k, max ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0

/-- Definitional unfolding of `PaperLib.FullyNonlinearElliptic.matrixPosPartTrace`. -/
theorem matrixPosPartTrace_def (M : Matrix ι ι ℝ) :
    matrixPosPartTrace M =
      ∑ k, max ((isHermitian_coefficientSymmetricPart M).eigenvalues k) 0 := by
  rw [matrixPosPartTrace]

/-- Sum of the negative parts of the real eigenvalues of `coefficientSymmetricPart M`, returned
as a nonnegative real number `∑ k, max (-μ k) 0`. -/
def matrixNegPartTrace (M : Matrix ι ι ℝ) : ℝ :=
  ∑ k, max (-(isHermitian_coefficientSymmetricPart M).eigenvalues k) 0

/-- Definitional unfolding of `PaperLib.FullyNonlinearElliptic.matrixNegPartTrace`. -/
theorem matrixNegPartTrace_def (M : Matrix ι ι ℝ) :
    matrixNegPartTrace M =
      ∑ k, max (-(isHermitian_coefficientSymmetricPart M).eigenvalues k) 0 := by
  rw [matrixNegPartTrace]

/-- Nonnegativity of `matrixPosPartTrace`. -/
theorem matrixPosPartTrace_nonneg (M : Matrix ι ι ℝ) : 0 ≤ matrixPosPartTrace M := by
  rw [matrixPosPartTrace_def]; exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Nonnegativity of `matrixNegPartTrace`. -/
theorem matrixNegPartTrace_nonneg (M : Matrix ι ι ℝ) : 0 ≤ matrixNegPartTrace M := by
  rw [matrixNegPartTrace_def]; exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

/-- Spectral identification `matrixPosPartTrace M = pucciMax 0 1 M`. -/
theorem matrixPosPartTrace_eq_pucciMax (M : Matrix ι ι ℝ) :
    matrixPosPartTrace M = pucciMax 0 1 M := by
  rw [matrixPosPartTrace_def, pucciMax_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Spectral identification `matrixNegPartTrace M = -pucciMin 0 1 M`. -/
theorem matrixNegPartTrace_eq_neg_pucciMin (M : Matrix ι ι ℝ) :
    matrixNegPartTrace M = -pucciMin 0 1 M := by
  rw [matrixNegPartTrace_def, pucciMin_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [min_zero_eq_neg_max_neg]; ring

/-- The positive-part spectral trace of `0` is `0`. -/
@[simp, grind =] theorem matrixPosPartTrace_zero :
    matrixPosPartTrace (0 : Matrix ι ι ℝ) = 0 := by
  rw [matrixPosPartTrace_eq_pucciMax, pucciMax_zero]

/-- The negative-part spectral trace of `0` is `0`. -/
@[simp, grind =] theorem matrixNegPartTrace_zero :
    matrixNegPartTrace (0 : Matrix ι ι ℝ) = 0 := by
  rw [matrixNegPartTrace_eq_neg_pucciMin, pucciMin_zero, neg_zero]

/-- Replacing `M` by its symmetric part leaves `matrixPosPartTrace` unchanged. -/
@[simp, grind =] theorem matrixPosPartTrace_coefficientSymmetricPart (M : Matrix ι ι ℝ) :
    matrixPosPartTrace (coefficientSymmetricPart M) = matrixPosPartTrace M := by
  simp only [matrixPosPartTrace_eq_pucciMax, pucciMax_coefficientSymmetricPart]

/-- Replacing `M` by its symmetric part leaves `matrixNegPartTrace` unchanged. -/
@[simp, grind =] theorem matrixNegPartTrace_coefficientSymmetricPart (M : Matrix ι ι ℝ) :
    matrixNegPartTrace (coefficientSymmetricPart M) = matrixNegPartTrace M := by
  simp only [matrixNegPartTrace_eq_neg_pucciMin, pucciMin_coefficientSymmetricPart]

/-- Negating `M` swaps `matrixPosPartTrace` into `matrixNegPartTrace`. -/
@[simp, grind =] theorem matrixPosPartTrace_neg (M : Matrix ι ι ℝ) :
    matrixPosPartTrace (-M) = matrixNegPartTrace M := by
  rw [matrixPosPartTrace_eq_pucciMax, matrixNegPartTrace_eq_neg_pucciMin, pucciMax_neg zero_le_one]

/-- Negating `M` swaps `matrixNegPartTrace` into `matrixPosPartTrace`. -/
@[simp, grind =] theorem matrixNegPartTrace_neg (M : Matrix ι ι ℝ) :
    matrixNegPartTrace (-M) = matrixPosPartTrace M := by
  rw [matrixNegPartTrace_eq_neg_pucciMin, matrixPosPartTrace_eq_pucciMax,
    pucciMin_neg zero_le_one, neg_neg]

/-- Positive homogeneity of `matrixPosPartTrace` for `0 ≤ c`. -/
theorem matrixPosPartTrace_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (M : Matrix ι ι ℝ) :
    matrixPosPartTrace (c • M) = c * matrixPosPartTrace M := by
  simp only [matrixPosPartTrace_eq_pucciMax]; exact pucciMax_smul_of_nonneg zero_le_one hc M

/-- Positive homogeneity of `matrixNegPartTrace` for `0 ≤ c`. -/
theorem matrixNegPartTrace_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (M : Matrix ι ι ℝ) :
    matrixNegPartTrace (c • M) = c * matrixNegPartTrace M := by
  simp only [matrixNegPartTrace_eq_neg_pucciMin]; rw [pucciMin_smul_of_nonneg zero_le_one hc]; ring

/-- Nonpositive scalar sign-flip: for `c ≤ 0`, `matrixPosPartTrace (c • M) = (-c) * tr⁻(M)`. -/
theorem matrixPosPartTrace_smul_of_nonpos {c : ℝ} (hc : c ≤ 0) (M : Matrix ι ι ℝ) :
    matrixPosPartTrace (c • M) = (-c) * matrixNegPartTrace M := by
  rw [matrixPosPartTrace_eq_pucciMax, matrixNegPartTrace_eq_neg_pucciMin,
    pucciMax_smul_of_nonpos zero_le_one hc]; ring

/-- Nonpositive scalar sign-flip: for `c ≤ 0`, `matrixNegPartTrace (c • M) = (-c) * tr⁺(M)`. -/
theorem matrixNegPartTrace_smul_of_nonpos {c : ℝ} (hc : c ≤ 0) (M : Matrix ι ι ℝ) :
    matrixNegPartTrace (c • M) = (-c) * matrixPosPartTrace M := by
  rw [matrixNegPartTrace_eq_neg_pucciMin, matrixPosPartTrace_eq_pucciMax,
    pucciMin_smul_of_nonpos zero_le_one hc]; ring

/-- Subadditivity of `matrixPosPartTrace`. -/
theorem matrixPosPartTrace_add_le (M N : Matrix ι ι ℝ) :
    matrixPosPartTrace (M + N) ≤ matrixPosPartTrace M + matrixPosPartTrace N := by
  simp only [matrixPosPartTrace_eq_pucciMax]; exact pucciMax_add_le zero_le_one M N

/-- Subadditivity of `matrixNegPartTrace`. -/
theorem matrixNegPartTrace_add_le (M N : Matrix ι ι ℝ) :
    matrixNegPartTrace (M + N) ≤ matrixNegPartTrace M + matrixNegPartTrace N := by
  simp only [matrixNegPartTrace_eq_neg_pucciMin]
  linarith [pucciMin_add_le (lam := 0) (Lam := 1) zero_le_one M N]

/-- Spectral decomposition of `pucciMax` for all `lam, Lam : ℝ`. -/
theorem pucciMax_eq_mul_matrixPosPartTrace_sub (lam Lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMax lam Lam M = Lam * matrixPosPartTrace M - lam * matrixNegPartTrace M := by
  rw [pucciMax_def, matrixPosPartTrace_def, matrixNegPartTrace_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [min_zero_eq_neg_max_neg]; ring

/-- Spectral decomposition of `pucciMin` for all `lam, Lam : ℝ`. -/
theorem pucciMin_eq_mul_matrixPosPartTrace_sub (lam Lam : ℝ) (M : Matrix ι ι ℝ) :
    pucciMin lam Lam M = lam * matrixPosPartTrace M - Lam * matrixNegPartTrace M := by
  rw [pucciMin_def, matrixPosPartTrace_def, matrixNegPartTrace_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [min_zero_eq_neg_max_neg]; ring

/-- Trace decomposition `M.trace = matrixPosPartTrace M - matrixNegPartTrace M`. -/
theorem trace_eq_matrixPosPartTrace_sub_matrixNegPartTrace (M : Matrix ι ι ℝ) :
    M.trace = matrixPosPartTrace M - matrixNegPartTrace M := by
  have h := pucciMax_eq_mul_matrixPosPartTrace_sub (1 : ℝ) 1 M
  rwa [pucciMax_same_eq_mul_trace, one_mul, one_mul, one_mul] at h

/-- A positive-semidefinite matrix has vanishing negative-part spectral trace. -/
theorem matrixNegPartTrace_eq_zero_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    matrixNegPartTrace M = 0 := by
  have hpsd : (coefficientSymmetricPart M).PosSemidef := by
    rwa [coefficientSymmetricPart_eq_self_of_isSymm (isHermitian_iff_isSymm.mp hM.isHermitian)]
  rw [matrixNegPartTrace_def]
  exact Finset.sum_eq_zero fun k _ ↦ max_eq_right (neg_nonpos.mpr (hpsd.eigenvalues_nonneg k))

/-- For a positive-semidefinite matrix, `matrixPosPartTrace M = M.trace`. -/
theorem matrixPosPartTrace_eq_trace_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    matrixPosPartTrace M = M.trace := by
  rw [trace_eq_matrixPosPartTrace_sub_matrixNegPartTrace,
    matrixNegPartTrace_eq_zero_of_posSemidef hM, sub_zero]

/-- Trace comparability from `pucciMin lam Lam M ≤ 0` when `0 < lam`. -/
theorem matrixPosPartTrace_le_of_pucciMin_nonpos {lam Lam : ℝ} (hlam : 0 < lam)
    {M : Matrix ι ι ℝ} (h : pucciMin lam Lam M ≤ 0) :
    matrixPosPartTrace M ≤ (Lam / lam) * matrixNegPartTrace M := by
  rw [pucciMin_eq_mul_matrixPosPartTrace_sub] at h
  rw [div_mul_eq_mul_div, le_div_iff₀' hlam]; linarith

/-- Trace comparability from `pucciMin lam Lam M ≤ 0` when `0 < Lam`. -/
theorem mul_matrixPosPartTrace_le_of_pucciMin_nonpos {lam Lam : ℝ} (hLam : 0 < Lam)
    {M : Matrix ι ι ℝ} (h : pucciMin lam Lam M ≤ 0) :
    (lam / Lam) * matrixPosPartTrace M ≤ matrixNegPartTrace M := by
  rw [pucciMin_eq_mul_matrixPosPartTrace_sub] at h
  rw [div_mul_eq_mul_div, div_le_iff₀' hLam]; linarith

/-- Trace comparability from `0 ≤ pucciMax lam Lam M` when `0 < lam`. -/
theorem matrixNegPartTrace_le_of_pucciMax_nonneg {lam Lam : ℝ} (hlam : 0 < lam)
    {M : Matrix ι ι ℝ} (h : 0 ≤ pucciMax lam Lam M) :
    matrixNegPartTrace M ≤ (Lam / lam) * matrixPosPartTrace M := by
  rw [pucciMax_eq_mul_matrixPosPartTrace_sub] at h
  rw [div_mul_eq_mul_div, le_div_iff₀' hlam]; linarith

/-- Trace comparability from `0 ≤ pucciMax lam Lam M` when `0 < Lam`. -/
theorem mul_matrixNegPartTrace_le_of_pucciMax_nonneg {lam Lam : ℝ} (hLam : 0 < Lam)
    {M : Matrix ι ι ℝ} (h : 0 ≤ pucciMax lam Lam M) :
    (lam / Lam) * matrixNegPartTrace M ≤ matrixPosPartTrace M := by
  rw [pucciMax_eq_mul_matrixPosPartTrace_sub] at h
  rw [div_mul_eq_mul_div, div_le_iff₀' hLam]; linarith

end SpectralTrace

/-! ### Nuclear norm bounds, Frobenius comparisons, and continuity -/

section NormBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum `matrixPosPartTrace M + matrixNegPartTrace M` equals the nuclear norm `∑ k, |μ k|`. -/
theorem matrixPosPartTrace_add_matrixNegPartTrace (M : Matrix ι ι ℝ) :
    matrixPosPartTrace M + matrixNegPartTrace M =
      ∑ k, |(isHermitian_coefficientSymmetricPart M).eigenvalues k| := by
  rw [matrixPosPartTrace_def, matrixNegPartTrace_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ max_add_max_neg _

/-- `|M.trace|` is bounded by `matrixPosPartTrace M + matrixNegPartTrace M`. -/
theorem abs_trace_le_matrixPosPartTrace_add_matrixNegPartTrace (M : Matrix ι ι ℝ) :
    |M.trace| ≤ matrixPosPartTrace M + matrixNegPartTrace M := by
  rw [trace_eq_matrixPosPartTrace_sub_matrixNegPartTrace]
  exact abs_le.mpr ⟨by linarith [matrixPosPartTrace_nonneg M],
    by linarith [matrixNegPartTrace_nonneg M]⟩

/-- Parseval/Frobenius identity for eigenvalues of `coefficientSymmetricPart M`. -/
theorem sum_sq_eigenvalues_eq_sum_sq_coefficientSymmetricPart (M : Matrix ι ι ℝ) :
    ∑ k, (isHermitian_coefficientSymmetricPart M).eigenvalues k ^ 2 =
      ∑ i, ∑ j, (coefficientSymmetricPart M i j) ^ 2 := by
  set hM := isHermitian_coefficientSymmetricPart M
  set U : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUstar : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hspec : coefficientSymmetricPart M = U * diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, conjStarAlgAut_apply, star_eq_conjTranspose] using hM.spectral_theorem
  have htrace : (coefficientSymmetricPart M * coefficientSymmetricPart M).trace =
      ∑ i, ∑ j, (coefficientSymmetricPart M i j) ^ 2 := by
    rw [trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(coefficientSymmetricPart_isSymm M).apply j i, sq]
  have hmul : coefficientSymmetricPart M * coefficientSymmetricPart M =
      U * diagonal (fun k ↦ hM.eigenvalues k ^ 2) * Uᵀ := by
    conv_lhs => rw [hspec]
    calc (U * diagonal hM.eigenvalues * Uᵀ) * (U * diagonal hM.eigenvalues * Uᵀ)
        = U * (diagonal hM.eigenvalues * (Uᵀ * U) * diagonal hM.eigenvalues) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun k ↦ hM.eigenvalues k ^ 2) * Uᵀ := by
          rw [hUstar, mul_one, diagonal_mul_diagonal]; simp only [sq]
  have hdiag : (coefficientSymmetricPart M * coefficientSymmetricPart M).trace =
      ∑ k, hM.eigenvalues k ^ 2 := by
    rw [hmul, trace_mul_cycle, hUstar, one_mul, trace_diagonal]
  exact hdiag.symm.trans htrace

/-- Quadratic-form bound by the spectral nuclear norm, valid for all `M : Matrix ι ι ℝ`. -/
theorem abs_dotProduct_mulVec_le_nuclear (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    |v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)| ≤ (matrixPosPartTrace M + matrixNegPartTrace M) * ‖v‖ ^ 2 := by
  set hM := isHermitian_coefficientSymmetricPart M
  set U : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
  have hUU : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hsym_quad : v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (coefficientSymmetricPart M *ᵥ v.ofLp) :=
    (dotProduct_coefficientSymmetricPart_mulVec M v).symm
  have hspec : coefficientSymmetricPart M = U * diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, conjStarAlgAut_apply, star_eq_conjTranspose] using hM.spectral_theorem
  set w : ι → ℝ := Uᵀ *ᵥ v.ofLp
  have hquad_w : v.ofLp ⬝ᵥ (coefficientSymmetricPart M *ᵥ v.ofLp) =
      ∑ k, hM.eigenvalues k * w k ^ 2 := by
    conv_lhs => rw [hspec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal, w]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hw_norm : ∑ k, w k ^ 2 = ‖v‖ ^ 2 := by
    calc ∑ k, w k ^ 2 = w ⬝ᵥ w := by simp [dotProduct, sq]
      _ = v.ofLp ⬝ᵥ v.ofLp := by
          simp only [w]; rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hUU, one_mulVec]
      _ = ‖v‖ ^ 2 := by simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq v).symm
  rw [hsym_quad, hquad_w, matrixPosPartTrace_add_matrixNegPartTrace, ← hw_norm, Finset.mul_sum]
  calc |∑ k, hM.eigenvalues k * w k ^ 2|
      ≤ ∑ k, |hM.eigenvalues k * w k ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |hM.eigenvalues k| * w k ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (sq_nonneg (w k))]
    _ ≤ ∑ k, (∑ j, |hM.eigenvalues j|) * w k ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun j ↦ |hM.eigenvalues j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)) (sq_nonneg _)

/-- Squared Frobenius norm bound by the squared spectral nuclear norm for symmetric matrices. -/
theorem sum_sq_le_sq_nuclear {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    ∑ i, ∑ j, (M i j) ^ 2 ≤ (matrixPosPartTrace M + matrixNegPartTrace M) ^ 2 := by
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [← coefficientSymmetricPart_eq_self_of_isSymm hM]
  rw [← sum_sq_eigenvalues_eq_sum_sq_coefficientSymmetricPart M,
    matrixPosPartTrace_add_matrixNegPartTrace]
  have h1 : ∑ k, (isHermitian_coefficientSymmetricPart M).eigenvalues k ^ 2 =
      ∑ k, |(isHermitian_coefficientSymmetricPart M).eigenvalues k| ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm
  rw [h1]
  exact sum_sq_le_sq_sum_of_nonneg
    (fun k ↦ |(isHermitian_coefficientSymmetricPart M).eigenvalues k|) fun _ ↦ abs_nonneg _

/-- Entrywise bound by the spectral nuclear norm for symmetric matrices. -/
theorem abs_apply_le_nuclear {M : Matrix ι ι ℝ} (hM : M.IsSymm) (i j : ι) :
    |M i j| ≤ matrixPosPartTrace M + matrixNegPartTrace M := by
  have h1 : (M i j) ^ 2 ≤ ∑ b, (M i b) ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ b, (M i b) ^ 2 ≤ ∑ a, ∑ b, (M a b) ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsq : |M i j| ^ 2 ≤ (matrixPosPartTrace M + matrixNegPartTrace M) ^ 2 := by
    rw [sq_abs]; exact (h1.trans h2).trans (sum_sq_le_sq_nuclear hM)
  nlinarith [abs_nonneg (M i j), matrixPosPartTrace_nonneg M, matrixNegPartTrace_nonneg M]

/-- Upper bound on the nuclear norm by `√(card ι)` times the Frobenius norm, valid for all `M`. -/
theorem nuclear_le_sqrt_card_mul_sqrt_sum_sq (M : Matrix ι ι ℝ) :
    matrixPosPartTrace M + matrixNegPartTrace M ≤
      Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ∑ j, (M i j) ^ 2) := by
  set hM := isHermitian_coefficientSymmetricPart M
  have hcs : (∑ k, |hM.eigenvalues k|) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ k, |hM.eigenvalues k| ^ 2 := by
    simpa [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun k ↦ |hM.eigenvalues k|)
  have hsym_frob : ∑ i, ∑ j, (coefficientSymmetricPart M i j) ^ 2 ≤ ∑ i, ∑ j, (M i j) ^ 2 :=
    calc ∑ i, ∑ j, (coefficientSymmetricPart M i j) ^ 2
        ≤ ∑ i, ∑ j, ((M i j) ^ 2 + (M j i) ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [coefficientSymmetricPart_apply]; nlinarith [sq_nonneg (M i j - M j i)]
      _ = (∑ i, ∑ j, (M i j) ^ 2 + ∑ i, ∑ j, (M j i) ^ 2) / 2 := by
          simp only [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ i, ∑ j, (M i j) ^ 2 := by rw [Finset.sum_comm (f := fun i j ↦ (M j i) ^ 2)]; ring
  have hsum_nn : 0 ≤ ∑ i, ∑ j, (M i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : (matrixPosPartTrace M + matrixNegPartTrace M) ^ 2 ≤
      (Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ∑ j, (M i j) ^ 2)) ^ 2 := by
    rw [matrixPosPartTrace_add_matrixNegPartTrace, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hsum_nn]
    have heig : ∑ k, |hM.eigenvalues k| ^ 2 = ∑ k, hM.eigenvalues k ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ sq_abs _
    calc (∑ k, |hM.eigenvalues k|) ^ 2
        ≤ (Fintype.card ι : ℝ) * ∑ k, |hM.eigenvalues k| ^ 2 := hcs
      _ = (Fintype.card ι : ℝ) * ∑ i, ∑ j, (coefficientSymmetricPart M i j) ^ 2 := by
          rw [heig, sum_sq_eigenvalues_eq_sum_sq_coefficientSymmetricPart]
      _ ≤ (Fintype.card ι : ℝ) * ∑ i, ∑ j, (M i j) ^ 2 :=
          mul_le_mul_of_nonneg_left hsym_frob (Nat.cast_nonneg _)
  nlinarith [matrixPosPartTrace_nonneg M, matrixNegPartTrace_nonneg M,
    mul_nonneg (Real.sqrt_nonneg (Fintype.card ι : ℝ)) (Real.sqrt_nonneg (∑ i, ∑ j, (M i j) ^ 2))]

/-- Continuity of `matrixPosPartTrace` in the product topology on `Matrix ι ι ℝ`. -/
theorem continuous_matrixPosPartTrace : Continuous (matrixPosPartTrace (ι := ι)) := by
  rw [continuous_iff_continuousAt]; intro A
  have hg_cont : Continuous fun B : Matrix ι ι ℝ ↦
      Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ∑ j, ((B - A) i j) ^ 2) := by
    refine continuous_const.mul (Continuous.sqrt ?_)
    refine continuous_sum_of_continuous Finset.univ fun i _ ↦
      continuous_sum_of_continuous Finset.univ fun j _ ↦ ?_
    have hrow : Continuous (fun B : Matrix ι ι ℝ ↦ B i) := continuous_apply i
    exact (((continuous_apply j).comp hrow).comp (continuous_id.sub continuous_const)).pow 2
  have hg_zero : Filter.Tendsto
      (fun B : Matrix ι ι ℝ ↦ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ∑ j, ((B - A) i j) ^ 2))
      (nhds A) (nhds 0) := by simpa [sub_self] using hg_cont.continuousAt (x := A).tendsto
  have hbound : ∀ B : Matrix ι ι ℝ, |matrixPosPartTrace B - matrixPosPartTrace A| ≤
      Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, ∑ j, ((B - A) i j) ^ 2) := fun B ↦ by
    have h1 : matrixPosPartTrace B - matrixPosPartTrace A ≤ matrixPosPartTrace (B - A) := by
      have h := matrixPosPartTrace_add_le A (B - A); rw [add_sub_cancel] at h; linarith
    have h2 : matrixPosPartTrace A - matrixPosPartTrace B ≤ matrixNegPartTrace (B - A) := by
      have h := matrixPosPartTrace_add_le B (A - B)
      rw [add_sub_cancel, ← neg_sub B A, matrixPosPartTrace_neg] at h; linarith
    exact (abs_le.mpr ⟨by linarith [matrixPosPartTrace_nonneg (B - A)],
      by linarith [matrixNegPartTrace_nonneg (B - A)]⟩).trans
      (nuclear_le_sqrt_card_mul_sqrt_sum_sq (B - A))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa [Real.norm_eq_abs] using squeeze_zero (fun _ ↦ abs_nonneg _) hbound hg_zero)

/-- Continuity of `matrixNegPartTrace` in the product topology on `Matrix ι ι ℝ`. -/
theorem continuous_matrixNegPartTrace : Continuous (matrixNegPartTrace (ι := ι)) := by
  have heq : (matrixNegPartTrace (ι := ι)) = fun M ↦ matrixPosPartTrace (-M) :=
    funext fun M ↦ (matrixPosPartTrace_neg M).symm
  rw [heq]; exact continuous_matrixPosPartTrace.comp continuous_neg

/-- Continuity of `pucciMax lam Lam` in the product topology on `Matrix ι ι ℝ`. -/
theorem continuous_pucciMax (lam Lam : ℝ) : Continuous (pucciMax (ι := ι) lam Lam) := by
  have heq : pucciMax (ι := ι) lam Lam =
      fun M ↦ Lam * matrixPosPartTrace M - lam * matrixNegPartTrace M :=
    funext fun M ↦ pucciMax_eq_mul_matrixPosPartTrace_sub lam Lam M
  rw [heq]
  exact (continuous_const.mul continuous_matrixPosPartTrace).sub
    (continuous_const.mul continuous_matrixNegPartTrace)

/-- Continuity of `pucciMin lam Lam` in the product topology on `Matrix ι ι ℝ`. -/
theorem continuous_pucciMin (lam Lam : ℝ) : Continuous (pucciMin (ι := ι) lam Lam) := by
  have heq : pucciMin (ι := ι) lam Lam =
      fun M ↦ lam * matrixPosPartTrace M - Lam * matrixNegPartTrace M :=
    funext fun M ↦ pucciMin_eq_mul_matrixPosPartTrace_sub lam Lam M
  rw [heq]
  exact (continuous_const.mul continuous_matrixPosPartTrace).sub
    (continuous_const.mul continuous_matrixNegPartTrace)

end NormBounds

/-! ### Orthogonal subspace projection matrices and subspace traces -/

section SubspaceProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix representation in the standard orthonormal basis of the orthogonal projection onto
a subspace `V : Submodule ℝ (EuclideanSpace ℝ ι)`. -/
def subspaceProjMatrix (V : Submodule ℝ (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (V.starProjection (EuclideanSpace.single j (1 : ℝ)))

/-- Definitional unfolding of `PaperLib.FullyNonlinearElliptic.subspaceProjMatrix`. -/
theorem subspaceProjMatrix_def (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceProjMatrix V = Matrix.of fun i j ↦
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (V.starProjection (EuclideanSpace.single j (1 : ℝ))) := by
  rw [subspaceProjMatrix]

/-- Entry evaluation of `subspaceProjMatrix`. -/
@[simp, grind =] theorem subspaceProjMatrix_apply
    (V : Submodule ℝ (EuclideanSpace ℝ ι)) (i j : ι) :
    subspaceProjMatrix V i j = inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (V.starProjection (EuclideanSpace.single j (1 : ℝ))) := by
  rw [subspaceProjMatrix_def, Matrix.of_apply]

private lemma inner_single_one_eq (i : ι) (x : EuclideanSpace ℝ ι) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) x = x.ofLp i := by
  simpa using (EuclideanSpace.inner_single_left i (1 : ℝ) x)

private lemma subspaceProjMatrix_span_orthonormal {κ : Type*} [Fintype κ]
    {v : κ → EuclideanSpace ℝ ι} (hv : Orthonormal ℝ v) (i j : ι) :
    subspaceProjMatrix (Submodule.span ℝ (Set.range v)) i j =
      ∑ k : κ, (v k).ofLp i * (v k).ofLp j := by
  rw [subspaceProjMatrix_apply, starProjection_span_orthonormal hv, inner_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [inner_smul_right, inner_single_one_eq, real_inner_comm, inner_single_one_eq]; ring

/-- Matrix-vector action of `subspaceProjMatrix V` coincides with `V.starProjection`. -/
theorem subspaceProjMatrix_mulVec (V : Submodule ℝ (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) : subspaceProjMatrix V *ᵥ x.ofLp = (V.starProjection x).ofLp := by
  have hx : x = ∑ j : ι, x.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, single_one_ofLp_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  ext i; rw [← inner_single_one_eq i (V.starProjection x)]
  conv_rhs => rw [hx, map_sum]
  simp only [map_smul, inner_sum, inner_smul_right, mulVec, dotProduct, subspaceProjMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The orthogonal projection matrix `subspaceProjMatrix V` is symmetric. -/
theorem subspaceProjMatrix_isSymm (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (subspaceProjMatrix V).IsSymm := by
  ext i j; simp only [transpose_apply, subspaceProjMatrix_apply]
  rw [real_inner_comm, V.inner_starProjection_left_eq_right]

/-- Idempotence of `subspaceProjMatrix`: `P * P = P`. -/
@[simp, grind =] theorem subspaceProjMatrix_mul_self (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceProjMatrix V * subspaceProjMatrix V = subspaceProjMatrix V := by
  ext i j
  have hcol : (subspaceProjMatrix V * subspaceProjMatrix V) *ᵥ
      (EuclideanSpace.single j (1 : ℝ)).ofLp =
      subspaceProjMatrix V *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp := by
    rw [← mulVec_mulVec, subspaceProjMatrix_mulVec, subspaceProjMatrix_mulVec]
    congr 1; exact V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem _)
  simpa [mulVec_single_one] using congrFun hcol i

/-- The projection matrix of `⊥` is `0`. -/
@[simp, grind =] theorem subspaceProjMatrix_bot :
    subspaceProjMatrix (⊥ : Submodule ℝ (EuclideanSpace ℝ ι)) = 0 := by
  ext i j; simp [subspaceProjMatrix_apply]

/-- The projection matrix of `⊤` is `1`. -/
@[simp, grind =] theorem subspaceProjMatrix_top :
    subspaceProjMatrix (⊤ : Submodule ℝ (EuclideanSpace ℝ ι)) = 1 := by
  ext i j; simp only [subspaceProjMatrix_apply, Submodule.starProjection_top,
    ContinuousLinearMap.id_apply, inner_single_one_eq, single_one_ofLp_apply, Matrix.one_apply]

/-- Projection matrix of the orthogonal complement `Vᗮ`: `1 - subspaceProjMatrix V`. -/
theorem subspaceProjMatrix_orthogonal (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceProjMatrix Vᗮ = 1 - subspaceProjMatrix V := by
  ext i j; rw [subspaceProjMatrix_apply, Submodule.starProjection_orthogonal_val, inner_sub_right,
    inner_single_one_eq, single_one_ofLp_apply, Matrix.sub_apply, Matrix.one_apply,
    subspaceProjMatrix_apply]

/-- Sum of projection matrices onto `V` and `Vᗮ` is `1`. -/
theorem subspaceProjMatrix_add_orthogonal (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceProjMatrix V + subspaceProjMatrix Vᗮ = 1 := by
  rw [subspaceProjMatrix_orthogonal, add_sub_cancel]

/-- The orthogonal projection matrix `subspaceProjMatrix V` is positive semidefinite. -/
theorem subspaceProjMatrix_posSemidef (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (subspaceProjMatrix V).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (subspaceProjMatrix_isSymm V)) fun v ↦ ?_
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have h : x.ofLp ⬝ᵥ (subspaceProjMatrix V *ᵥ x.ofLp) = ‖V.starProjection x‖ ^ 2 := by
    rw [subspaceProjMatrix_mulVec]
    have hdot : x.ofLp ⬝ᵥ (V.starProjection x).ofLp = inner ℝ x (V.starProjection x) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hdot]
    calc inner ℝ x (V.starProjection x)
        = inner ℝ x (V.starProjection (V.starProjection x)) := by
          rw [V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem x)]
      _ = inner ℝ (V.starProjection x) (V.starProjection x) :=
          (V.inner_starProjection_left_eq_right x (V.starProjection x)).symm
      _ = ‖V.starProjection x‖ ^ 2 := real_inner_self_eq_norm_sq _
  simpa [x] using h ▸ sq_nonneg ‖V.starProjection x‖

/-- Loewner upper bound `subspaceProjMatrix V ≤ 1`. -/
theorem subspaceProjMatrix_le_one (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceProjMatrix V ≤ 1 := by
  rw [Matrix.le_iff, ← subspaceProjMatrix_orthogonal]; exact subspaceProjMatrix_posSemidef Vᗮ

/-- Every orthogonal projection matrix lies in the Pucci admissible set `𝒜_{0, 1}`. -/
theorem subspaceProjMatrix_mem_pucciAdmissibleSet (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceProjMatrix V ∈ pucciAdmissibleSet ι 0 1 := by
  rw [mem_pucciAdmissibleSet_iff, zero_smul, one_smul]
  exact ⟨subspaceProjMatrix_isSymm V,
    Matrix.nonneg_iff_posSemidef.mpr (subspaceProjMatrix_posSemidef V),
    subspaceProjMatrix_le_one V⟩

/-- Entrywise rank-one expansion of `subspaceProjMatrix V` in any orthonormal basis `b` of `V`. -/
theorem subspaceProjMatrix_apply_eq_sum_orthonormalBasis {κ : Type*} [Fintype κ]
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} (b : OrthonormalBasis κ ℝ V) (i j : ι) :
    subspaceProjMatrix V i j =
      ∑ k : κ, (b k : EuclideanSpace ℝ ι).ofLp i * (b k : EuclideanSpace ℝ ι).ofLp j := by
  have hv : Orthonormal ℝ (fun k : κ ↦ (b k : EuclideanSpace ℝ ι)) :=
    ⟨fun k ↦ b.orthonormal.1 k, fun k l hkl ↦ b.orthonormal.2 hkl⟩
  have hspan : Submodule.span ℝ (Set.range fun k : κ ↦ (b k : EuclideanSpace ℝ ι)) = V :=
    le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact (b k).property)) fun x hx ↦ by
      have hrep : ∑ k : κ, (b.repr ⟨x, hx⟩).ofLp k • (b k : EuclideanSpace ℝ ι) = x := by
        simpa using congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [← hrep]; exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  simpa [hspan] using subspaceProjMatrix_span_orthonormal hv i j

/-- The trace of `subspaceProjMatrix V` equals `Module.finrank ℝ V`. -/
theorem trace_subspaceProjMatrix (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (subspaceProjMatrix V).trace = (Module.finrank ℝ V : ℝ) := by
  let b := stdOrthonormalBasis ℝ V
  have h1 : (subspaceProjMatrix V).trace = (subspaceProjMatrix V * 1).trace := by rw [mul_one]
  rw [h1, trace_mul_of_rank_one (subspaceProjMatrix_apply_eq_sum_orthonormalBasis b)]
  have hnorm : ∀ k : Fin (Module.finrank ℝ V),
      (b k : EuclideanSpace ℝ ι).ofLp ⬝ᵥ (b k : EuclideanSpace ℝ ι).ofLp = 1 := fun k ↦ by
    have he := EuclideanSpace.real_norm_sq_eq (b k : EuclideanSpace ℝ ι)
    rw [show ‖(b k : EuclideanSpace ℝ ι)‖ = 1 from b.orthonormal.1 k, one_pow] at he
    simpa [dotProduct, sq] using he.symm
  simp [one_mulVec, hnorm]

/-- Subspace trace `(subspaceProjMatrix V * M).trace` relative to `V`. -/
def subspaceTrace (V : Submodule ℝ (EuclideanSpace ℝ ι)) (M : Matrix ι ι ℝ) : ℝ :=
  (subspaceProjMatrix V * M).trace

/-- Definitional unfolding of `PaperLib.FullyNonlinearElliptic.subspaceTrace`. -/
theorem subspaceTrace_def (V : Submodule ℝ (EuclideanSpace ℝ ι)) (M : Matrix ι ι ℝ) :
    subspaceTrace V M = (subspaceProjMatrix V * M).trace := by rw [subspaceTrace]

/-- Subspace trace over `⊥` vanishes. -/
@[simp, grind =] theorem subspaceTrace_bot (M : Matrix ι ι ℝ) :
    subspaceTrace (⊥ : Submodule ℝ (EuclideanSpace ℝ ι)) M = 0 := by
  rw [subspaceTrace_def, subspaceProjMatrix_bot, zero_mul, trace_zero]

/-- Subspace trace over `⊤` equals `M.trace`. -/
@[simp, grind =] theorem subspaceTrace_top (M : Matrix ι ι ℝ) :
    subspaceTrace (⊤ : Submodule ℝ (EuclideanSpace ℝ ι)) M = M.trace := by
  rw [subspaceTrace_def, subspaceProjMatrix_top, one_mul]

/-- Subspace trace of `0` vanishes. -/
@[simp, grind =] theorem subspaceTrace_zero (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceTrace V (0 : Matrix ι ι ℝ) = 0 := by
  rw [subspaceTrace_def, mul_zero, trace_zero]

/-- Subspace trace of `1` equals `Module.finrank ℝ V`. -/
@[simp, grind =] theorem subspaceTrace_one (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceTrace V (1 : Matrix ι ι ℝ) = (Module.finrank ℝ V : ℝ) := by
  rw [subspaceTrace_def, mul_one, trace_subspaceProjMatrix]

/-- Complementary subspace traces sum to `M.trace`. -/
theorem subspaceTrace_add_orthogonal (V : Submodule ℝ (EuclideanSpace ℝ ι)) (M : Matrix ι ι ℝ) :
    subspaceTrace V M + subspaceTrace Vᗮ M = M.trace := by
  rw [subspaceTrace_def, subspaceTrace_def, ← trace_add, ← Matrix.add_mul,
    subspaceProjMatrix_add_orthogonal, one_mul]

/-- Additivity of `subspaceTrace` in the matrix argument. -/
theorem subspaceTrace_add (V : Submodule ℝ (EuclideanSpace ℝ ι)) (M N : Matrix ι ι ℝ) :
    subspaceTrace V (M + N) = subspaceTrace V M + subspaceTrace V N := by
  rw [subspaceTrace_def, subspaceTrace_def, subspaceTrace_def, Matrix.mul_add, trace_add]

/-- Subtractivity of `subspaceTrace` in the matrix argument. -/
theorem subspaceTrace_sub (V : Submodule ℝ (EuclideanSpace ℝ ι)) (M N : Matrix ι ι ℝ) :
    subspaceTrace V (M - N) = subspaceTrace V M - subspaceTrace V N := by
  rw [subspaceTrace_def, subspaceTrace_def, subspaceTrace_def, Matrix.mul_sub, trace_sub]

/-- Negation of `subspaceTrace` in the matrix argument. -/
theorem subspaceTrace_neg (V : Submodule ℝ (EuclideanSpace ℝ ι)) (M : Matrix ι ι ℝ) :
    subspaceTrace V (-M) = -subspaceTrace V M := by
  rw [subspaceTrace_def, subspaceTrace_def, Matrix.mul_neg, trace_neg]

/-- Scalar homogeneity of `subspaceTrace` in the matrix argument. -/
theorem subspaceTrace_smul (V : Submodule ℝ (EuclideanSpace ℝ ι)) (c : ℝ) (M : Matrix ι ι ℝ) :
    subspaceTrace V (c • M) = c * subspaceTrace V M := by
  rw [subspaceTrace_def, subspaceTrace_def, Matrix.mul_smul, trace_smul, smul_eq_mul]

/-- Orthonormal-basis evaluation of `subspaceTrace`, valid for all `M : Matrix ι ι ℝ`. -/
theorem subspaceTrace_eq_sum_orthonormalBasis {κ : Type*} [Fintype κ]
    {V : Submodule ℝ (EuclideanSpace ℝ ι)} (b : OrthonormalBasis κ ℝ V) (M : Matrix ι ι ℝ) :
    subspaceTrace V M =
      ∑ k : κ, (b k : EuclideanSpace ℝ ι).ofLp ⬝ᵥ (M *ᵥ (b k : EuclideanSpace ℝ ι).ofLp) := by
  rw [subspaceTrace_def]
  exact trace_mul_of_rank_one (subspaceProjMatrix_apply_eq_sum_orthonormalBasis b)

/-- Replacing `M` by its symmetric part leaves `subspaceTrace V M` unchanged. -/
@[simp, grind =] theorem subspaceTrace_coefficientSymmetricPart
    (V : Submodule ℝ (EuclideanSpace ℝ ι)) (M : Matrix ι ι ℝ) :
    subspaceTrace V (coefficientSymmetricPart M) = subspaceTrace V M := by
  let b := stdOrthonormalBasis ℝ V
  rw [subspaceTrace_eq_sum_orthonormalBasis b, subspaceTrace_eq_sum_orthonormalBasis b]
  exact Finset.sum_congr rfl fun k _ ↦ dotProduct_coefficientSymmetricPart_mulVec M (b k)

end SubspaceProjection

/-! ### Rayleigh / Ky Fan extremal characterization and diagonal evaluation -/

section RayleighKyFan

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lower Rayleigh/Ky Fan bound: `-matrixNegPartTrace M ≤ subspaceTrace V M`. -/
theorem neg_matrixNegPartTrace_le_subspaceTrace (V : Submodule ℝ (EuclideanSpace ℝ ι))
    (M : Matrix ι ι ℝ) : -matrixNegPartTrace M ≤ subspaceTrace V M := by
  rw [subspaceTrace_def, matrixNegPartTrace_eq_neg_pucciMin, neg_neg]
  exact pucciMin_le_trace_mul (subspaceProjMatrix_mem_pucciAdmissibleSet V) M

/-- Upper Rayleigh/Ky Fan bound: `subspaceTrace V M ≤ matrixPosPartTrace M`. -/
theorem subspaceTrace_le_matrixPosPartTrace (V : Submodule ℝ (EuclideanSpace ℝ ι))
    (M : Matrix ι ι ℝ) : subspaceTrace V M ≤ matrixPosPartTrace M := by
  rw [subspaceTrace_def, matrixPosPartTrace_eq_pucciMax]
  exact trace_mul_le_pucciMax (subspaceProjMatrix_mem_pucciAdmissibleSet V) M

private lemma subspaceTrace_span_eigenvectorBasis (M : Matrix ι ι ℝ) (S : Finset ι) :
    let hM := isHermitian_coefficientSymmetricPart M
    subspaceTrace (Submodule.span ℝ (Set.range fun k : S ↦ hM.eigenvectorBasis k.val)) M =
      ∑ k ∈ S, hM.eigenvalues k := by
  intro hM
  have hv : Orthonormal ℝ (fun k : S ↦ hM.eigenvectorBasis k.val) :=
    hM.eigenvectorBasis.orthonormal.comp _ Subtype.val_injective
  rw [← subspaceTrace_coefficientSymmetricPart, subspaceTrace_def,
    trace_mul_of_rank_one (subspaceProjMatrix_span_orthonormal hv),
    ← Finset.sum_coe_sort S (fun k ↦ hM.eigenvalues k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hM.mulVec_eigenvectorBasis k.val, dotProduct_smul, smul_eq_mul]
  have h1 := EuclideanSpace.real_norm_sq_eq (hM.eigenvectorBasis k.val)
  rw [hM.eigenvectorBasis.orthonormal.1 k.val, one_pow] at h1
  have hdot : (hM.eigenvectorBasis k.val).ofLp ⬝ᵥ (hM.eigenvectorBasis k.val).ofLp = 1 := by
    simpa [dotProduct, sq] using h1.symm
  rw [hdot, mul_one]

/-- Attainment of the maximum subspace trace `matrixPosPartTrace M`. -/
theorem exists_subspaceTrace_eq_matrixPosPartTrace (M : Matrix ι ι ℝ) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ ι), subspaceTrace V M = matrixPosPartTrace M := by
  classical
  set hM := isHermitian_coefficientSymmetricPart M
  set S : Finset ι := Finset.univ.filter fun k ↦ 0 ≤ hM.eigenvalues k
  refine ⟨Submodule.span ℝ (Set.range fun k : S ↦ hM.eigenvectorBasis k.val), ?_⟩
  rw [subspaceTrace_span_eigenvectorBasis M S, matrixPosPartTrace_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ ↦ by
    by_cases hk : 0 ≤ hM.eigenvalues k
    · simp [hk]
    · simp [hk, max_eq_right (le_of_not_ge hk)]

/-- Attainment of the minimum subspace trace `-matrixNegPartTrace M`. -/
theorem exists_subspaceTrace_eq_neg_matrixNegPartTrace (M : Matrix ι ι ℝ) :
    ∃ V : Submodule ℝ (EuclideanSpace ℝ ι), subspaceTrace V M = -matrixNegPartTrace M := by
  classical
  set hM := isHermitian_coefficientSymmetricPart M
  set S : Finset ι := Finset.univ.filter fun k ↦ hM.eigenvalues k ≤ 0
  refine ⟨Submodule.span ℝ (Set.range fun k : S ↦ hM.eigenvectorBasis k.val), ?_⟩
  rw [subspaceTrace_span_eigenvectorBasis M S, matrixNegPartTrace_def, Finset.sum_filter,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    by_cases hk : hM.eigenvalues k ≤ 0
    · simp [hk]
    · simp [hk, max_eq_right (neg_nonpos.mpr (le_of_not_ge hk))]

/-- `matrixPosPartTrace M` is the greatest value of `subspaceTrace V M` over all subspaces `V`. -/
theorem isGreatest_range_subspaceTrace (M : Matrix ι ι ℝ) :
    IsGreatest (Set.range fun V : Submodule ℝ (EuclideanSpace ℝ ι) ↦ subspaceTrace V M)
      (matrixPosPartTrace M) :=
  ⟨exists_subspaceTrace_eq_matrixPosPartTrace M,
    by rintro _ ⟨V, rfl⟩; exact subspaceTrace_le_matrixPosPartTrace V M⟩

/-- `-matrixNegPartTrace M` is the least value of `subspaceTrace V M` over all subspaces `V`. -/
theorem isLeast_range_subspaceTrace (M : Matrix ι ι ℝ) :
    IsLeast (Set.range fun V : Submodule ℝ (EuclideanSpace ℝ ι) ↦ subspaceTrace V M)
      (-matrixNegPartTrace M) :=
  ⟨exists_subspaceTrace_eq_neg_matrixNegPartTrace M,
    by rintro _ ⟨V, rfl⟩; exact neg_matrixNegPartTrace_le_subspaceTrace V M⟩

/-- Supremum characterization `sSup (range (subspaceTrace · M)) = matrixPosPartTrace M`. -/
theorem sSup_range_subspaceTrace (M : Matrix ι ι ℝ) :
    sSup (Set.range fun V : Submodule ℝ (EuclideanSpace ℝ ι) ↦ subspaceTrace V M) =
      matrixPosPartTrace M := (isGreatest_range_subspaceTrace M).csSup_eq

/-- Infimum characterization `sInf (range (subspaceTrace · M)) = -matrixNegPartTrace M`. -/
theorem sInf_range_subspaceTrace (M : Matrix ι ι ℝ) :
    sInf (Set.range fun V : Submodule ℝ (EuclideanSpace ℝ ι) ↦ subspaceTrace V M) =
      -matrixNegPartTrace M := (isLeast_range_subspaceTrace M).csInf_eq

private lemma dotProduct_diagonal_single (d : ι → ℝ) (i : ι) :
    (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
      (Matrix.diagonal d *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) = d i := by
  change Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ) ⬝ᵥ
    (Matrix.diagonal d *ᵥ Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ)) = d i; simp

/-- Closed-form evaluation of `matrixPosPartTrace` on any diagonal matrix. -/
theorem matrixPosPartTrace_diagonal (d : ι → ℝ) :
    matrixPosPartTrace (Matrix.diagonal d) = ∑ i, max (d i) 0 := by
  classical
  apply le_antisymm
  · rw [matrixPosPartTrace_eq_pucciMax]
    obtain ⟨A, hA, htr⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax
      (zero_le_one : (0 : ℝ) ≤ 1) (Matrix.diagonal d)
    rw [← htr, trace]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [diag_apply, mul_diagonal]
    have hunit := (mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp hA).2
      (EuclideanSpace.single i (1 : ℝ))
    rw [(EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i, one_pow, mul_one, mul_one,
      Matrix.toQuadraticForm'_apply] at hunit
    have hdiag : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
        (A *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) = A i i := by
      change Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ) ⬝ᵥ
        (A *ᵥ Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ)) = A i i; simp
    rw [hdiag] at hunit
    rcases le_or_gt 0 (d i) with hd | hd
    · rw [max_eq_left hd]; nlinarith [hunit.2]
    · rw [max_eq_right hd.le]; nlinarith [hunit.1]
  · set S : Finset ι := Finset.univ.filter fun i ↦ 0 ≤ d i
    set v : S → EuclideanSpace ℝ ι := fun k ↦ EuclideanSpace.single k.val (1 : ℝ)
    have hv : Orthonormal ℝ v :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).comp _ Subtype.val_injective
    have htr : subspaceTrace (Submodule.span ℝ (Set.range v)) (Matrix.diagonal d) =
        ∑ i, max (d i) 0 := by
      rw [subspaceTrace_def, trace_mul_of_rank_one (subspaceProjMatrix_span_orthonormal hv)]
      have h1 : ∑ k : S, (v k).ofLp ⬝ᵥ (Matrix.diagonal d *ᵥ (v k).ofLp) = ∑ k ∈ S, d k := by
        rw [← Finset.sum_coe_sort S d]
        exact Finset.sum_congr rfl fun k _ ↦ dotProduct_diagonal_single d k.val
      rw [h1, Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : 0 ≤ d i
        · simp [hi]
        · simp [hi, max_eq_right (le_of_not_ge hi)]
    rw [← htr]; exact subspaceTrace_le_matrixPosPartTrace _ (Matrix.diagonal d)

/-- Closed-form evaluation of `matrixNegPartTrace` on any diagonal matrix. -/
theorem matrixNegPartTrace_diagonal (d : ι → ℝ) :
    matrixNegPartTrace (Matrix.diagonal d) = ∑ i, max (-d i) 0 := by
  have hneg : -Matrix.diagonal d = Matrix.diagonal (fun i ↦ -d i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [← matrixPosPartTrace_neg, hneg, matrixPosPartTrace_diagonal]

end RayleighKyFan

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

private lemma subspaceTrace_span_single_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (i₀ : ι) :
    subspaceTrace (Submodule.span ℝ ({EuclideanSpace.single i₀ (1 : ℝ)} : Set (EuclideanSpace ℝ ι)))
      (Matrix.diagonal d) = d i₀ := by
  let v : Unit → EuclideanSpace ℝ ι := fun _ ↦ EuclideanSpace.single i₀ (1 : ℝ)
  have hv : Orthonormal ℝ v :=
    ⟨fun _ ↦ (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i₀,
      fun u w h ↦ (h (Subsingleton.elim u w)).elim⟩
  have hrange : Set.range v = {EuclideanSpace.single i₀ (1 : ℝ)} := by ext x; simp [v]
  rw [← hrange, subspaceTrace_def,
    trace_mul_of_rank_one (subspaceProjMatrix_span_orthonormal hv), Fintype.sum_unique]
  exact dotProduct_diagonal_single d i₀

/-- Concrete nontrivial `Fin 2` witness on `diag(3, -2)`: verifies exact spectral traces (`3`,
`2`), Pucci values (`pucciMax 1 2 = 4`, `pucciMin 1 2 = -1`), and explicit subspaces attaining
the extremal Rayleigh/Ky Fan traces `3` and `-2`. -/
private theorem fin2_diag_three_neg_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then 3 else -2)
    let Vpos : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    let Vneg : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}
    matrixPosPartTrace M = 3 ∧ matrixNegPartTrace M = 2 ∧ pucciMax 1 2 M = 4 ∧
      pucciMin 1 2 M = -1 ∧ subspaceTrace Vpos M = 3 ∧ subspaceTrace Vneg M = -2 := by
  intro M Vpos Vneg
  have hpos : matrixPosPartTrace M = 3 := by
    rw [matrixPosPartTrace_diagonal, Fin.sum_univ_two]; norm_num
  have hneg : matrixNegPartTrace M = 2 := by
    rw [matrixNegPartTrace_diagonal, Fin.sum_univ_two]; norm_num
  refine ⟨hpos, hneg, by rw [pucciMax_eq_mul_matrixPosPartTrace_sub, hpos, hneg]; norm_num,
    by rw [pucciMin_eq_mul_matrixPosPartTrace_sub, hpos, hneg]; norm_num, ?_, ?_⟩
  · simpa [M, Vpos] using
      subspaceTrace_span_single_diagonal (fun i : Fin 2 ↦ if i = 0 then (3 : ℝ) else -2) 0
  · simpa [M, Vneg] using
      subspaceTrace_span_single_diagonal (fun i : Fin 2 ↦ if i = 0 then (3 : ℝ) else -2) 1

/-- Concrete nontrivial `Fin 2` negative-definite witness on `diag(-1, -1)`: verifies
`matrixPosPartTrace = 0` and `matrixNegPartTrace = 2`. -/
private theorem fin2_neg_one_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ : Fin 2 ↦ (-1 : ℝ))
    matrixPosPartTrace M = 0 ∧ matrixNegPartTrace M = 2 := by
  intro M
  exact ⟨by rw [matrixPosPartTrace_diagonal, Fin.sum_univ_two]; norm_num,
    by rw [matrixNegPartTrace_diagonal, Fin.sum_univ_two]; norm_num⟩

/-- Sharpness witness for `M.IsSymm` in `abs_apply_le_nuclear`: a nonzero skew-symmetric
`2 × 2` matrix has zero spectral nuclear norm while `|M 0 1| = 1 > 0`. -/
private theorem fin2_skew_symmetric_sharpness_witness :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, ¬ M.IsSymm ∧
      matrixPosPartTrace M + matrixNegPartTrace M = 0 ∧
      matrixPosPartTrace M + matrixNegPartTrace M < |M 0 1| := by
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hsym0 : coefficientSymmetricPart M = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, coefficientSymmetricPart_apply]
  have hnuc : matrixPosPartTrace M + matrixNegPartTrace M = 0 := by
    rw [← matrixPosPartTrace_coefficientSymmetricPart,
      ← matrixNegPartTrace_coefficientSymmetricPart, hsym0,
      matrixPosPartTrace_zero, matrixNegPartTrace_zero, add_zero]
  refine ⟨M, fun hsym ↦ by have h01 := hsym.apply 0 1; norm_num [M] at h01,
    hnuc, by rw [hnuc]; norm_num [M]⟩

end Witnesses

end PaperLib.FullyNonlinearElliptic
