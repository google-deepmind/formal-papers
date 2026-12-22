module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Elementary Symmetric Polynomials of Eigenvalues and Hessians

This module develops the `k`-th elementary symmetric polynomial `σ_k(A)` of the eigenvalues of a
real symmetric `N × N` matrix `A`, together with its characteristic-polynomial and principal-minor
identities, entrywise continuity, vanishing for low-rank symmetric matrices, and specialization to
the Hessian matrix `D² u(x)` of a `C²` function `u : EuclideanSpace ℝ (Fin N) → ℝ`.

## Main declarations

- `Matrix.eigenEsymm`: the `k`-th elementary symmetric polynomial of the eigenvalues of a real
  Hermitian (symmetric) `N × N` matrix `A`.
- `Matrix.eigenEsymm_def`, `Matrix.eigenEsymm_eq_sum_powersetCard`, `Matrix.eigenEsymm_zero`,
  `Matrix.eigenEsymm_of_lt`, `Matrix.eigenEsymm_one_eq_trace`, `Matrix.eigenEsymm_self_eq_det`:
  definitional and low/high-degree identities for `Matrix.eigenEsymm`.
- `Matrix.coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm`,
  `Matrix.eigenEsymm_eq_neg_one_pow_mul_coeff_charpoly`,
  `Matrix.eigenEsymm_eq_sum_principal_minors`: identification of `Matrix.eigenEsymm` with the
  signed `(N - k)`-th coefficient of the characteristic polynomial and with the sum of all
  `k × k` principal minors.
- `Matrix.tendsto_eigenEsymm_of_tendsto_entry`: continuity of `Matrix.eigenEsymm` under entrywise
  convergence of real symmetric matrices.
- `Matrix.eigenEsymm_eq_zero_of_rank_lt`, `Matrix.eigenEsymm_rank_le_one_eq_zero`: vanishing of
  `Matrix.eigenEsymm A hA k` whenever `A.rank < k`, and in particular for rank-at-most-1 outer
  products `c * (v i * v j)` when `2 ≤ k`.
- `Matrix.hessianMatrix`, `Matrix.hessianMatrix_apply`,
  `Matrix.hessianMatrix_apply_eq_iteratedFDeriv`, `Matrix.isHermitian_hessianMatrix`: the Hessian
  matrix of a real-valued function on `EuclideanSpace ℝ (Fin N)`, its identification with the
  second iterated Fréchet derivative, and its symmetry at `C²` points.
- `Matrix.tendsto_hessianMatrix_entry`, `Matrix.tendsto_eigenEsymm_hessianMatrix`: continuity of
  Hessian entries and of `σ_k(D² u)` under convergence of second Fréchet derivatives.
- `Matrix.hessianMatrix_of_oneDim`, `Matrix.eigenEsymm_hessianMatrix_eq_zero_of_oneDim`: rank-1
  outer-product formula for the Hessian of a planar profile `y ↦ Ψ ⟪y, e⟫_ℝ` and vanishing of
  `σ_k(D² u)` for all `k ≥ 2`.
- `Matrix.eigenEsymm_hessianMatrix_sq_add_coord_fin_two`,
  `Matrix.eigenEsymm_hessianMatrix_sum_sq_fin_two`: concrete `N = 2` benchmark witnesses showing
  that `x₁² + x₂` has `σ₁(D² u) = 2` and `σ₂(D² u) = 0`, whereas `x₁² + x₂²` has
  `σ₁(D² u) = 4` and `σ₂(D² u) = 4`.

## References

* François Hamel, Luca Rossi, *Asymptotic one-dimensional symmetry for the Fisher-KPP equation*,
  arXiv:2207.05147 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Matrix

open Filter Topology
open scoped InnerProductSpace

section EigenEsymm

/-- The `k`-th elementary symmetric polynomial of the eigenvalues of a real symmetric
`N × N` matrix `A`. -/
def eigenEsymm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (k : ℕ) : ℝ :=
  (Finset.univ.val.map hA.eigenvalues).esymm k

/-- Unfolding identity for `Matrix.eigenEsymm`. -/
theorem eigenEsymm_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) (k : ℕ) :
    eigenEsymm A hA k = (Finset.univ.val.map hA.eigenvalues).esymm k := by
  rfl

/-- Expansion of `Matrix.eigenEsymm A hA k` as the sum of products of `k`-element subsets of
eigenvalues. -/
theorem eigenEsymm_eq_sum_powersetCard {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) (k : ℕ) :
    eigenEsymm A hA k =
      ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ∏ i ∈ t, hA.eigenvalues i := by
  exact Finset.esymm_map_val hA.eigenvalues Finset.univ k

/-- The zeroth elementary symmetric polynomial of the eigenvalues equals `1`. -/
@[simp, grind =]
theorem eigenEsymm_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    eigenEsymm A hA 0 = 1 := by
  exact Multiset.esymm_zero _

/-- The `k`-th elementary symmetric polynomial of the eigenvalues vanishes when `k` exceeds the
matrix dimension `N`. -/
theorem eigenEsymm_of_lt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    {k : ℕ} (hk : N < k) :
    eigenEsymm A hA k = 0 := by
  apply Multiset.esymm_of_card_lt
  simpa using hk

/-- The first elementary symmetric polynomial of the eigenvalues equals the trace of `A`. -/
@[simp]
theorem eigenEsymm_one_eq_trace {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    eigenEsymm A hA 1 = A.trace := by
  rw [eigenEsymm_eq_sum_powersetCard, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
  exact hA.trace_eq_sum_eigenvalues.symm

/-- The `N`-th elementary symmetric polynomial of the eigenvalues of an `N × N` symmetric matrix
equals its determinant. -/
theorem eigenEsymm_self_eq_det {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) :
    eigenEsymm A hA N = A.det := by
  rw [eigenEsymm_eq_sum_powersetCard]
  have hcard : (Finset.univ : Finset (Fin N)).powersetCard N = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin N))
  rw [hcard, Finset.sum_singleton]
  exact hA.det_eq_prod_eigenvalues.symm

/-- For `k ≤ N`, the `(N - k)`-th coefficient of the characteristic polynomial of a real symmetric
`N × N` matrix `A` equals `(-1) ^ k * eigenEsymm A hA k`. -/
theorem coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) {k : ℕ} (hk : k ≤ N) :
    A.charpoly.coeff (N - k) = (-1 : ℝ) ^ k * eigenEsymm A hA k := by
  have hchar : A.charpoly =
      ((Finset.univ.val.map hA.eigenvalues).map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [hA.charpoly_eq, Finset.prod, Multiset.map_map]
    rfl
  have hcard : (Finset.univ.val.map hA.eigenvalues).card = N := by
    simp
  have hle : N - k ≤ (Finset.univ.val.map hA.eigenvalues).card := by
    rw [hcard]
    exact Nat.sub_le N k
  rw [hchar, Multiset.prod_X_sub_C_coeff _ hle, hcard, Nat.sub_sub_self hk, eigenEsymm_def]

/-- For `k ≤ N`, `eigenEsymm A hA k` equals `(-1) ^ k` times the `(N - k)`-th coefficient of the
characteristic polynomial of `A`. -/
theorem eigenEsymm_eq_neg_one_pow_mul_coeff_charpoly {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) {k : ℕ} (hk : k ≤ N) :
    eigenEsymm A hA k = (-1 : ℝ) ^ k * A.charpoly.coeff (N - k) := by
  rw [coeff_charpoly_eq_neg_one_pow_mul_eigenEsymm A hA hk, ← mul_assoc, ← mul_pow]
  simp

/-- For `k ≤ N`, `eigenEsymm A hA k` equals the sum of all `k × k` principal minors of `A`. -/
theorem eigenEsymm_eq_sum_principal_minors {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) {k : ℕ} (hk : k ≤ N) :
    eigenEsymm A hA k =
      ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        (A.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det := by
  have hhk : k ≤ Fintype.card (Fin N) := by simpa using hk
  have hmin := Matrix.charpoly_coeff_eq_sum_minors A k hhk
  simp only [Fintype.card_fin] at hmin
  rw [eigenEsymm_eq_neg_one_pow_mul_coeff_charpoly A hA hk, hmin, ← mul_assoc, ← mul_pow]
  simp

/-- Continuity of `Matrix.eigenEsymm` under entrywise convergence of real symmetric matrices. -/
theorem tendsto_eigenEsymm_of_tendsto_entry {N : ℕ} {ι : Type*} {l : Filter ι}
    {A : ι → Matrix (Fin N) (Fin N) ℝ} {A₀ : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ n, (A n).IsHermitian) (hA₀ : A₀.IsHermitian) (k : ℕ)
    (hconv : ∀ i j, Tendsto (fun n ↦ A n i j) l (𝓝 (A₀ i j))) :
    Tendsto (fun n ↦ eigenEsymm (A n) (hA n) k) l (𝓝 (eigenEsymm A₀ hA₀ k)) := by
  by_cases hk : k ≤ N
  · simp_rw [eigenEsymm_eq_sum_principal_minors _ _ hk]
    refine tendsto_finsetSum _ fun s _ ↦ ?_
    simp_rw [Matrix.det_apply']
    refine tendsto_finsetSum _ fun σ _ ↦ ?_
    refine Tendsto.const_mul _ ?_
    exact tendsto_finsetProd _ fun i _ ↦ hconv (σ i).val i.val
  · have hlt : N < k := Nat.lt_of_not_ge hk
    simp_rw [eigenEsymm_of_lt _ _ hlt]
    exact tendsto_const_nhds

/-- If a real symmetric matrix `A` has rank strictly less than `k`, then
`Matrix.eigenEsymm A hA k = 0`. -/
theorem eigenEsymm_eq_zero_of_rank_lt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) {k : ℕ} (hr : A.rank < k) :
    eigenEsymm A hA k = 0 := by
  rw [eigenEsymm_eq_sum_powersetCard]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
  have hrank : (Finset.univ.filter fun i : Fin N ↦ hA.eigenvalues i ≠ 0).card = A.rank := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hnot : ¬ t ⊆ Finset.univ.filter fun i : Fin N ↦ hA.eigenvalues i ≠ 0 := by
    intro hsub
    have hle : t.card ≤ (Finset.univ.filter fun i : Fin N ↦ hA.eigenvalues i ≠ 0).card :=
      Finset.card_le_card hsub
    omega
  obtain ⟨i, hit, hi⟩ := Finset.not_subset.mp hnot
  have hzero : hA.eigenvalues i = 0 := by
    simpa using hi
  exact Finset.prod_eq_zero hit hzero

private lemma rank_le_one_of_eq_outer {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hrank : ∃ c : ℝ, ∃ v : Fin N → ℝ, A = Matrix.of fun i j ↦ c * (v i * v j)) :
    A.rank ≤ 1 := by
  obtain ⟨c, v, rfl⟩ := hrank
  let u : Fin N → ℝ := fun i ↦ c * v i
  have hrange :
      LinearMap.range (Matrix.of fun i j : Fin N ↦ c * (v i * v j)).mulVecLin ≤
        Submodule.span ℝ {u} := by
    rintro _ ⟨w, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨∑ j : Fin N, v j * w j, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, u]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hspan : Module.finrank ℝ (Submodule.span ℝ {u}) ≤ 1 := by
    by_cases hu : u = 0
    · rw [hu, Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton hu]
  calc
    (Matrix.of fun i j : Fin N ↦ c * (v i * v j)).rank
        = Module.finrank ℝ (LinearMap.range
            (Matrix.of fun i j : Fin N ↦ c * (v i * v j)).mulVecLin) :=
      (Matrix.finrank_range_mulVecLin _).symm
    _ ≤ Module.finrank ℝ (Submodule.span ℝ {u}) := Submodule.finrank_mono hrange
    _ ≤ 1 := hspan

/-- For any rank-at-most-1 real symmetric outer-product matrix `c * (v i * v j)`, every elementary
symmetric polynomial of degree `k ≥ 2` vanishes. -/
theorem eigenEsymm_rank_le_one_eq_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian)
    (hrank : ∃ c : ℝ, ∃ v : Fin N → ℝ, A = Matrix.of fun i j ↦ c * (v i * v j))
    {k : ℕ} (hk : 2 ≤ k) :
    eigenEsymm A hA k = 0 :=
  eigenEsymm_eq_zero_of_rank_lt A hA (lt_of_le_of_lt (rank_le_one_of_eq_outer hrank) hk)

end EigenEsymm

section HessianMatrix

/-- The Hessian matrix of a real-valued function `u` on `EuclideanSpace ℝ (Fin N)` at `x`, whose
`(i, j)` entry is the second Fréchet derivative of `u` at `x` evaluated on the standard basis
vectors `eᵢ` and `eⱼ`. -/
def hessianMatrix {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Entrywise evaluation of `Matrix.hessianMatrix`. -/
@[simp, grind =]
theorem hessianMatrix_apply {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    hessianMatrix u x i j =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rfl

/-- Identification of the `(i, j)` entry of `Matrix.hessianMatrix u x` with the second iterated
Fréchet derivative evaluated on `![eᵢ, eⱼ]`. -/
theorem hessianMatrix_apply_eq_iteratedFDeriv {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i j : Fin N) :
    hessianMatrix u x i j =
      iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  rw [hessianMatrix_apply, iteratedFDeriv_two_apply]
  rfl

/-- The Hessian matrix of a `C²` function at `x` is symmetric (Hermitian). -/
theorem isHermitian_hessianMatrix {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ 2 u x) :
    (hessianMatrix u x).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, hessianMatrix_apply]
  exact hu.isSymmSndFDerivAt (by simp) _ _

/-- Entrywise convergence of Hessian matrices follows from convergence of second iterated Fréchet
derivatives. -/
theorem tendsto_hessianMatrix_entry {N : ℕ} {ι : Type*} {l : Filter ι}
    {u : ι → EuclideanSpace ℝ (Fin N) → ℝ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : ι → EuclideanSpace ℝ (Fin N)} {z : EuclideanSpace ℝ (Fin N)}
    (hconv : Tendsto (fun n ↦ iteratedFDeriv ℝ 2 (u n) (x n)) l
      (𝓝 (iteratedFDeriv ℝ 2 ψ z))) (i j : Fin N) :
    Tendsto (fun n ↦ hessianMatrix (u n) (x n) i j) l (𝓝 (hessianMatrix ψ z i j)) := by
  simp_rw [hessianMatrix_apply_eq_iteratedFDeriv]
  exact ((continuous_eval_const
    ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)]).tendsto _).comp hconv

/-- Continuity of `σ_k(D² u)` under convergence of second iterated Fréchet derivatives at `C²`
points. -/
theorem tendsto_eigenEsymm_hessianMatrix {N : ℕ} {ι : Type*} {l : Filter ι}
    {u : ι → EuclideanSpace ℝ (Fin N) → ℝ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : ι → EuclideanSpace ℝ (Fin N)} {z : EuclideanSpace ℝ (Fin N)}
    (hu : ∀ n, ContDiffAt ℝ 2 (u n) (x n)) (hψ : ContDiffAt ℝ 2 ψ z) (k : ℕ)
    (hconv : Tendsto (fun n ↦ iteratedFDeriv ℝ 2 (u n) (x n)) l
      (𝓝 (iteratedFDeriv ℝ 2 ψ z))) :
    Tendsto
      (fun n ↦ eigenEsymm (hessianMatrix (u n) (x n)) (isHermitian_hessianMatrix (hu n)) k)
      l (𝓝 (eigenEsymm (hessianMatrix ψ z) (isHermitian_hessianMatrix hψ) k)) :=
  tendsto_eigenEsymm_of_tendsto_entry (fun n ↦ isHermitian_hessianMatrix (hu n))
    (isHermitian_hessianMatrix hψ) k (tendsto_hessianMatrix_entry hconv)

/-- Explicit rank-at-most-1 outer-product formula for the Hessian matrix of a planar profile
`y ↦ Ψ ⟪y, e⟫_ℝ` with `Ψ ∈ C²(ℝ)`. -/
theorem hessianMatrix_of_oneDim {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ} {Ψ : ℝ → ℝ}
    {e : EuclideanSpace ℝ (Fin N)} (hΨ : ContDiff ℝ 2 Ψ) (hu : ∀ y, u y = Ψ ⟪y, e⟫_ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    hessianMatrix u x = Matrix.of fun i j ↦ deriv (deriv Ψ) ⟪x, e⟫_ℝ * (e.ofLp i * e.ofLp j) := by
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := innerSL ℝ e
  have hL : ∀ y : EuclideanSpace ℝ (Fin N), L y = ⟪y, e⟫_ℝ := fun y ↦ by
    simpa [L] using real_inner_comm y e
  have hu_eq : u = fun y ↦ Ψ (L y) := by
    ext y
    rw [hu y, hL y]
  have hΨ_diff : Differentiable ℝ Ψ := hΨ.differentiable (by simp)
  have hΨ'_cd : ContDiff ℝ 1 (deriv Ψ) := by
    have h2 : ContDiff ℝ (1 + 1) Ψ := hΨ
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have hΨ'_diff : Differentiable ℝ (deriv Ψ) := hΨ'_cd.differentiable (by simp)
  have hfderiv : fderiv ℝ u = fun y ↦ deriv Ψ (L y) • L := by
    ext y v
    have h1 : HasFDerivAt u (deriv Ψ (L y) • L) y := by
      rw [hu_eq]
      exact (hΨ_diff (L y)).hasDerivAt.comp_hasFDerivAt y L.hasFDerivAt
    rw [h1.fderiv]
  have h2 : HasFDerivAt (fun y ↦ deriv Ψ (L y)) (deriv (deriv Ψ) (L x) • L) x :=
    (hΨ'_diff (L x)).hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt
  have hsnd : HasFDerivAt (fderiv ℝ u) ((deriv (deriv Ψ) (L x) • L).smulRight L) x := by
    rw [hfderiv]
    exact h2.smul_const L
  ext i j
  rw [hessianMatrix_apply, hsnd.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, Matrix.of_apply, hL,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
  ring

/-- For any `C²` planar profile `u y = Ψ ⟪y, e⟫_ℝ`, every elementary symmetric polynomial of its
Hessian eigenvalues of degree `k ≥ 2` vanishes. -/
theorem eigenEsymm_hessianMatrix_eq_zero_of_oneDim {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ψ : ℝ → ℝ} {e x : EuclideanSpace ℝ (Fin N)} (hΨ : ContDiff ℝ 2 Ψ)
    (hu : ∀ y, u y = Ψ ⟪y, e⟫_ℝ) (hH : (hessianMatrix u x).IsHermitian) {k : ℕ} (hk : 2 ≤ k) :
    eigenEsymm (hessianMatrix u x) hH k = 0 :=
  eigenEsymm_rank_le_one_eq_zero (hessianMatrix u x) hH
    ⟨deriv (deriv Ψ) ⟪x, e⟫_ℝ, fun i ↦ e.ofLp i, hessianMatrix_of_oneDim hΨ hu x⟩ hk

end HessianMatrix

section Witnesses

private lemma contDiff_coord_fin_two (k : Fin 2) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y k) :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma fderiv_coord_sq (k : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k ^ 2)
      ((2 * y k) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y k) (y k) := by
    simpa using hasDerivAt_pow 2 (y k)
  exact h1.comp_hasFDerivAt y
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma fderiv_sq_add_coord (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 + z 1) y =
      (2 * y 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  ((fderiv_coord_sq 0 y).add
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).fderiv

private lemma hessianMatrix_sq_add_coord_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1) x =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (2 : ℝ) else 0 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1) =
      fun y ↦ (2 * y 0) • p0 + p1 := by
    ext y v
    exact congrArg (fun L ↦ L v) (fderiv_sq_add_coord y)
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0) ((2 : ℝ) • p0) x := by
    simpa [p0] using (p0.hasFDerivAt (x := x)).const_mul (2 : ℝ)
  have hsnd : HasFDerivAt (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1))
      (((2 : ℝ) • p0).smulRight p0) x := by
    rw [hf]
    exact (hlin.smul_const p0).add_const p1
  ext i j
  rw [hessianMatrix_apply, hsnd.fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [p0, EuclideanSpace.proj]

private lemma fderiv_sum_sq (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 + z 1 ^ 2) y =
      (2 * y 0) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (2 * y 1) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  ((fderiv_coord_sq 0 y).add (fderiv_coord_sq 1 y)).fderiv

private lemma hessianMatrix_sum_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) x =
      Matrix.of fun i j ↦ if i = j then (2 : ℝ) else 0 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) =
      fun y ↦ (2 * y 0) • p0 + (2 * y 1) • p1 := by
    ext y v
    exact congrArg (fun L ↦ L v) (fderiv_sum_sq y)
  have hlin0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0) ((2 : ℝ) • p0) x := by
    simpa [p0] using (p0.hasFDerivAt (x := x)).const_mul (2 : ℝ)
  have hlin1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 1) ((2 : ℝ) • p1) x := by
    simpa [p1] using (p1.hasFDerivAt (x := x)).const_mul (2 : ℝ)
  have hsnd : HasFDerivAt (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2))
      (((2 : ℝ) • p0).smulRight p0 + ((2 : ℝ) • p1).smulRight p1) x := by
    rw [hf]
    exact (hlin0.smul_const p0).add (hlin1.smul_const p1)
  ext i j
  rw [hessianMatrix_apply, hsnd.fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [p0, p1, EuclideanSpace.proj]

/-- Concrete `N = 2` benchmark witness: the function `u(x₁, x₂) = x₁² + x₂` has a symmetric
nonzero Hessian with `σ₁(D² u) = 2` and `σ₂(D² u) = 0`. -/
theorem eigenEsymm_hessianMatrix_sq_add_coord_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ hH : (hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1) x).IsHermitian,
      eigenEsymm (hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1) x) hH 1 = 2 ∧
      eigenEsymm (hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1) x) hH 2 = 0 := by
  have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1) x :=
    (((contDiff_coord_fin_two 0).pow 2).add (contDiff_coord_fin_two 1)).contDiffAt
  refine ⟨isHermitian_hessianMatrix hcd, ?_, ?_⟩
  · rw [eigenEsymm_one_eq_trace, hessianMatrix_sq_add_coord_fin_two]
    simp [Matrix.trace, Matrix.diag]
  · rw [eigenEsymm_self_eq_det, hessianMatrix_sq_add_coord_fin_two, Matrix.det_fin_two]
    simp

/-- Concrete `N = 2` benchmark witness: the function `u(x₁, x₂) = x₁² + x₂²` has a symmetric
Hessian with `σ₁(D² u) = 4` and `σ₂(D² u) = 4 ≠ 0`. -/
theorem eigenEsymm_hessianMatrix_sum_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ hH : (hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) x).IsHermitian,
      eigenEsymm (hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) x) hH 1 = 4 ∧
      eigenEsymm (hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) x) hH 2 = 4 ∧
      eigenEsymm (hessianMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) x) hH 2
        ≠ 0 := by
  have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2) x :=
    (((contDiff_coord_fin_two 0).pow 2).add ((contDiff_coord_fin_two 1).pow 2)).contDiffAt
  refine ⟨isHermitian_hessianMatrix hcd, ?_, ?_, ?_⟩
  · rw [eigenEsymm_one_eq_trace, hessianMatrix_sum_sq_fin_two]
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fin.sum_univ_two, ↓reduceIte]
    norm_num
  · rw [eigenEsymm_self_eq_det, hessianMatrix_sum_sq_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, sub_zero]
    norm_num
  · rw [eigenEsymm_self_eq_det, hessianMatrix_sum_sq_fin_two, Matrix.det_fin_two]
    simp only [Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, sub_zero]
    norm_num

end Witnesses

end Matrix

end
