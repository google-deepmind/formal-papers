/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Combinatorics.SpectralGraph.WeightedRayleigh
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Spectral Gap and Quadratic-Form Contraction for Doubly Stochastic Matrices

This module establishes vector-valued Dirichlet-energy and quadratic-form identities, leading
singular-value characterizations, and strict spectral-gap contraction bounds for finite real
symmetric doubly stochastic matrices whose undirected positive-weight support graph is connected
and whose diagonal entries are strictly positive, all proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

The results build on `Mathlib`'s `doublyStochastic` submonoid, `Matrix.singularValue` from
`PaperLib.Analysis.Matrix.SingularSubspacePerturbation`, and `Matrix.supportSimpleGraph` from
`PaperLib.Combinatorics.SpectralGraph.WeightedRayleigh`.

## Main results

* `PaperLib.Matrix.sum_mul_norm_sub_sq_eq_of_doublyStochastic`: vector-valued Dirichlet energy
  identity `∑ i, ∑ j, W i j * ‖u i - u j‖ ^ 2 = 2 * ∑ i, ‖u i‖ ^ 2 - 2 * ∑ i, ∑ j, W i j *
  ⟪u i, u j⟫` for any doubly stochastic matrix `W` and any real inner product space `F`.
* `PaperLib.Matrix.neg_sum_norm_sq_le_sum_mul_inner_of_doublyStochastic`: lower quadratic-form
  bound `-(∑ i, ‖u i‖ ^ 2) ≤ ∑ i, ∑ j, W i j * ⟪u i, u j⟫` for any doubly stochastic matrix `W`.
* `PaperLib.Matrix.singularValue_zero_eq_one_of_symm_doublyStochastic`: the leading singular value
  of any nonempty symmetric doubly stochastic matrix equals `1`.
* `PaperLib.Matrix.singularValue_one_lt_one_of_connected_doublyStochastic`: strict spectral gap
  `W.singularValue 1 < 1` for a symmetric doubly stochastic matrix with strictly positive diagonal
  and connected positive-weight support graph.
* `PaperLib.Matrix.sum_mul_inner_le_singularValue_one_of_sum_eq_zero`: vector-valued quadratic-form
  contraction `∑ i, ∑ j, W i j * ⟪u i, u j⟫ ≤ W.singularValue 1 * ∑ i, ‖u i‖ ^ 2` for every
  mean-zero family `u : ι → F` in an arbitrary real inner product space `F`.
* `PaperLib.Matrix.singularValue_one_one_finTwo_eq_one` and
  `PaperLib.Matrix.singularValue_one_swap_finTwo_eq_one`: `Fin 2` hypothesis-sharpness examples
  showing that both connectivity and positive diagonal entries are necessary for
  `W.singularValue 1 < 1`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  `doi:10.1007/978-1-4614-1939-6`, `ISBN 978-1-4614-1938-9`.
* S. Boyd, P. Diaconis, and L. Xiao, *Fastest Mixing Markov Chain on a Graph*,
  SIAM Review **46** (2004), no. 4, 667–689, `doi:10.1137/s0036144503423264`.
* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics,
  No. 92, American Mathematical Society, Providence, RI, 1997,
  `doi:10.1090/cbms/092`, `ISBN 978-0-8218-0315-8`.
* L. Xiao and S. Boyd, *Fast linear iterations for distributed averaging*,
  Systems & Control Letters **53** (2004), no. 1, 65–78, `doi:10.1016/j.sysconle.2004.02.022`.
* Duc Toan Nguyen, César A. Uribe, *Intrinsic Decentralized Stochastic Riemannian Optimization
  on Manifolds with Bounded Sectional Curvature*, arXiv:2603.17096 (2026) (source licensed under
  CC BY 4.0).

## Tags

doubly stochastic matrix, spectral gap, Dirichlet energy, singular values, mixing rate
-/

public section

open _root_.Matrix
open scoped InnerProductSpace Matrix

namespace PaperLib.Matrix

/-! ### 1. Dirichlet Energy and Quadratic-Form Identities -/

section QuadraticForms

variable {ι F : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
private theorem sum_mul_norm_sq_left {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (u : ι → F) :
    ∑ i : ι, ∑ j : ι, W i j * ‖u i‖ ^ 2 = ∑ i : ι, ‖u i‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hW i, one_mul]

omit [InnerProductSpace ℝ F] in
private theorem sum_mul_norm_sq_right {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (u : ι → F) :
    ∑ i : ι, ∑ j : ι, W i j * ‖u j‖ ^ 2 = ∑ j : ι, ‖u j‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hW j, one_mul]

/-- Vector-valued Dirichlet energy identity for a doubly stochastic matrix `W`:
`∑ i, ∑ j, W i j * ‖u i - u j‖ ^ 2 = 2 * ∑ i, ‖u i‖ ^ 2 - 2 * ∑ i, ∑ j, W i j * ⟪u i, u j⟫`. -/
theorem sum_mul_norm_sub_sq_eq_of_doublyStochastic {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (u : ι → F) :
    ∑ i : ι, ∑ j : ι, W i j * ‖u i - u j‖ ^ 2 =
      2 * ∑ i : ι, ‖u i‖ ^ 2 - 2 * ∑ i : ι, ∑ j : ι, W i j * inner ℝ (u i) (u j) := by
  have hexpand : ∀ i j : ι, W i j * ‖u i - u j‖ ^ 2 =
      W i j * ‖u i‖ ^ 2 - 2 * (W i j * inner ℝ (u i) (u j)) + W i j * ‖u j‖ ^ 2 :=
    fun i j ↦ by rw [norm_sub_sq_real]; ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_mul_norm_sq_left hW u, sum_mul_norm_sq_right hW u]
  ring

private theorem sum_mul_norm_add_sq_eq_of_doublyStochastic {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (u : ι → F) :
    ∑ i : ι, ∑ j : ι, W i j * ‖u i + u j‖ ^ 2 =
      2 * ∑ i : ι, ‖u i‖ ^ 2 + 2 * ∑ i : ι, ∑ j : ι, W i j * inner ℝ (u i) (u j) := by
  have hexpand : ∀ i j : ι, W i j * ‖u i + u j‖ ^ 2 =
      W i j * ‖u i‖ ^ 2 + 2 * (W i j * inner ℝ (u i) (u j)) + W i j * ‖u j‖ ^ 2 :=
    fun i j ↦ by rw [norm_add_sq_real]; ring
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_mul_norm_sq_left hW u, sum_mul_norm_sq_right hW u]
  ring

/-- Lower quadratic-form bound for a doubly stochastic matrix `W` on any real inner product
space `F`: `-(∑ i, ‖u i‖ ^ 2) ≤ ∑ i, ∑ j, W i j * ⟪u i, u j⟫`. -/
theorem neg_sum_norm_sq_le_sum_mul_inner_of_doublyStochastic {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (u : ι → F) :
    -(∑ i : ι, ‖u i‖ ^ 2) ≤ ∑ i : ι, ∑ j : ι, W i j * inner ℝ (u i) (u j) := by
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, W i j * ‖u i + u j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hW) (sq_nonneg _)
  rw [sum_mul_norm_add_sq_eq_of_doublyStochastic hW u] at hnn
  linarith

private theorem sum_mul_inner_le_sum_norm_sq_of_doublyStochastic {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (u : ι → F) :
    ∑ i : ι, ∑ j : ι, W i j * inner ℝ (u i) (u j) ≤ ∑ i : ι, ‖u i‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, W i j * ‖u i - u j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hW) (sq_nonneg _)
  rw [sum_mul_norm_sub_sq_eq_of_doublyStochastic hW u] at hnn
  linarith

end QuadraticForms

/-! ### 2. Private Spectral Helpers for Real Symmetric Matrices -/

section PrivateSpectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem inner_toEuclideanLin_eq_sum_mul (W : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, W.toEuclideanLin y⟫_ℝ = ∑ i : ι, ∑ j : ι, W i j * (x.ofLp i * y.ofLp j) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem inner_toEuclideanLin_self_eq (W : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, ∑ j : ι, W i j * inner ℝ (x.ofLp i) (x.ofLp j) = ⟪x, W.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

private theorem adjoint_toEuclideanLin_of_isSymm {W : Matrix ι ι ℝ} (hSymm : W.IsSymm) :
    LinearMap.adjoint W.toEuclideanLin = W.toEuclideanLin :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hSymm).adjoint_eq

private theorem singularValue_finTwo_one_of_sq_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : A.IsSymm) (hAA : A * A = 1) : A.singularValue 1 = 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hadj : ∀ k : Fin 2,
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (e k) = (1 : ℝ) • e k := by
    intro k
    rw [LinearMap.comp_apply, adjoint_toEuclideanLin_of_isSymm hSymm]
    change (A.toEuclideanLin ∘ₗ A.toEuclideanLin) (e k) = (1 : ℝ) • e k
    have hcomp : A.toEuclideanLin ∘ₗ A.toEuclideanLin = (A * A).toEuclideanLin :=
      (Matrix.toLpLin_mul 2 2 2 A A).symm
    rw [hcomp, hAA, show (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = LinearMap.id from
      Matrix.toLpLin_one 2]
    simp
  have hsq : A.singularValue 1 ^ 2 = (1 : ℝ) ^ 2 := by
    rw [Matrix.singularValue_def, one_pow]
    exact LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      A.toEuclideanLin e (fun _ _ _ ↦ le_rfl) hadj 1
  exact (sq_eq_sq₀ (Matrix.singularValue_nonneg A 1) zero_le_one).mp hsq

private theorem exists_sorted_eigenbasis_of_isSymm {W : Matrix ι ι ℝ} (hSymm : W.IsSymm) :
    ∃ (f : OrthonormalBasis (Fin (Fintype.card ι)) ℝ (EuclideanSpace ℝ ι))
      (ν : Fin (Fintype.card ι) → ℝ),
      (∀ k, W.toEuclideanLin (f k) = ν k • f k) ∧
      (∀ k : Fin (Fintype.card ι), W.singularValue k = |ν k|) := by
  have hH : W.IsHermitian := hSymm
  let e : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := hH.eigenvectorBasis
  let μ : ι → ℝ := hH.eigenvalues
  let e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let σ : Equiv.Perm (Fin (Fintype.card ι)) :=
    Tuple.sort (fun k : Fin (Fintype.card ι) ↦ OrderDual.toDual (μ (e₀ k) ^ 2))
  let π : Fin (Fintype.card ι) ≃ ι := σ.trans e₀
  let f : OrthonormalBasis (Fin (Fintype.card ι)) ℝ (EuclideanSpace ℝ ι) := e.reindex π.symm
  let ν : Fin (Fintype.card ι) → ℝ := fun k ↦ μ (π k)
  have hf_eig : ∀ k, W.toEuclideanLin (f k) = ν k • f k := fun k ↦ by
    have hmul : W *ᵥ ⇑(e (π k)) = (μ (π k)) • ⇑(e (π k)) := hH.mulVec_eigenvectorBasis (π k)
    ext i
    simpa [f, ν, Matrix.toLpLin_apply] using congrFun hmul i
  have hanti : Antitone (fun k : Fin (Fintype.card ι) ↦ ν k ^ 2) := by
    intro a b hab
    exact Tuple.monotone_sort
      (fun k : Fin (Fintype.card ι) ↦ OrderDual.toDual (μ (e₀ k) ^ 2)) hab
  have hadj_comp : ∀ k,
      (LinearMap.adjoint W.toEuclideanLin ∘ₗ W.toEuclideanLin) (f k) = (ν k ^ 2) • f k :=
    fun k ↦ by
      rw [LinearMap.comp_apply, adjoint_toEuclideanLin_of_isSymm hSymm, hf_eig k, map_smul,
        hf_eig k, smul_smul, sq]
  refine ⟨f, ν, hf_eig, fun k ↦ ?_⟩
  have hsq : W.singularValue k ^ 2 = |ν k| ^ 2 := by
    rw [Matrix.singularValue_def, sq_abs]
    exact LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      W.toEuclideanLin f hanti hadj_comp k
  exact (sq_eq_sq₀ (Matrix.singularValue_nonneg W k) (abs_nonneg _)).mp hsq

private theorem abs_eigenvalue_le_one_of_doublyStochastic {W : Matrix ι ι ℝ}
    (hDS : W ∈ doublyStochastic ℝ ι) {x : EuclideanSpace ℝ ι} (hx : ‖x‖ = 1) {lam : ℝ}
    (heig : W.toEuclideanLin x = lam • x) : |lam| ≤ 1 := by
  have hnorm_sq : ∑ i : ι, ‖x.ofLp i‖ ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow] at h1
    exact h1.symm
  have hinner : ∑ i : ι, ∑ j : ι, W i j * inner ℝ (x.ofLp i) (x.ofLp j) = lam := by
    rw [inner_toEuclideanLin_self_eq, heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hx,
      one_pow, mul_one]
  have hle : lam ≤ 1 := by
    rw [← hinner, ← hnorm_sq]
    exact sum_mul_inner_le_sum_norm_sq_of_doublyStochastic hDS (fun i ↦ x.ofLp i)
  have hge : -1 ≤ lam := by
    rw [← hinner, ← hnorm_sq]
    exact neg_sum_norm_sq_le_sum_mul_inner_of_doublyStochastic hDS (fun i ↦ x.ofLp i)
  exact abs_le.mpr ⟨hge, hle⟩

private theorem sum_mul_nonneg_eq_zero_iff {W : Matrix ι ι ℝ}
    (hDS : W ∈ doublyStochastic ℝ ι) (g : ι → ι → ℝ) (hg : ∀ i j : ι, 0 ≤ g i j)
    (hsum : ∑ i : ι, ∑ j : ι, W i j * g i j = 0) :
    ∀ i j : ι, W i j * g i j = 0 := by
  have hterm : ∀ i j : ι, 0 ≤ W i j * g i j :=
    fun i j ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hDS) (hg i j)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm i j).mp hsum
  intro i j
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm i j').mp
    (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)

private theorem eig_neg_one_eq_zero_of_pos_diag {W : Matrix ι ι ℝ}
    (hDS : W ∈ doublyStochastic ℝ ι) (hDiag : ∀ i : ι, 0 < W i i)
    {x : EuclideanSpace ℝ ι} (heig : W.toEuclideanLin x = (-1 : ℝ) • x) : x = 0 := by
  have hinner : ∑ i : ι, ∑ j : ι, W i j * inner ℝ (x.ofLp i) (x.ofLp j) =
      -(∑ i : ι, ‖x.ofLp i‖ ^ 2) := by
    rw [inner_toEuclideanLin_self_eq, heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq]
    ring
  have hsum_zero : ∑ i : ι, ∑ j : ι, W i j * ‖x.ofLp i + x.ofLp j‖ ^ 2 = 0 := by
    rw [sum_mul_norm_add_sq_eq_of_doublyStochastic hDS (fun i ↦ x.ofLp i), hinner]
    ring
  have hterm_zero :=
    sum_mul_nonneg_eq_zero_iff hDS (fun i j ↦ ‖x.ofLp i + x.ofLp j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hsum_zero
  ext i
  rcases mul_eq_zero.mp (hterm_zero i i) with hW0 | hnorm0
  · exact absurd hW0 (ne_of_gt (hDiag i))
  · have h2x : x.ofLp i + x.ofLp i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    change x.ofLp i = 0
    linarith

private theorem eig_one_const_of_connected {W : Matrix ι ι ℝ}
    (hDS : W ∈ doublyStochastic ℝ ι) (hConn : W.supportSimpleGraph.Connected)
    {x : EuclideanSpace ℝ ι} (heig : W.toEuclideanLin x = (1 : ℝ) • x) :
    ∀ i j : ι, x.ofLp i = x.ofLp j := by
  have hinner : ∑ i : ι, ∑ j : ι, W i j * inner ℝ (x.ofLp i) (x.ofLp j) =
      ∑ i : ι, ‖x.ofLp i‖ ^ 2 := by
    rw [inner_toEuclideanLin_self_eq, heig, one_smul, real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq]
  have hsum_zero : ∑ i : ι, ∑ j : ι, W i j * ‖x.ofLp i - x.ofLp j‖ ^ 2 = 0 := by
    rw [sum_mul_norm_sub_sq_eq_of_doublyStochastic hDS (fun i ↦ x.ofLp i), hinner]
    ring
  have hterm_zero :=
    sum_mul_nonneg_eq_zero_iff hDS (fun i j ↦ ‖x.ofLp i - x.ofLp j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hsum_zero
  have hadj_eq : ∀ {a b : ι}, W.supportSimpleGraph.Adj a b → x.ofLp a = x.ofLp b := by
    intro a b hab
    have hpos : 0 < W a b := (Matrix.supportSimpleGraph_adj W a b).mp hab |>.2.1
    rcases mul_eq_zero.mp (hterm_zero a b) with hW0 | hnorm0
    · exact absurd hW0 (ne_of_gt hpos)
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  intro i j
  obtain ⟨w⟩ := hConn i j
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hadj_eq hadj).trans ih

private theorem eig_unit_const_of_abs_eq_one {W : Matrix ι ι ℝ}
    (hDS : W ∈ doublyStochastic ℝ ι) (hDiag : ∀ i : ι, 0 < W i i)
    (hConn : W.supportSimpleGraph.Connected) {f : EuclideanSpace ℝ ι} (hf : ‖f‖ = 1)
    {ν : ℝ} (heig : W.toEuclideanLin f = ν • f) (habs : |ν| = 1) :
    ν = 1 ∧ ∀ i j : ι, f.ofLp i = f.ofLp j := by
  have hν1 : ν = 1 := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h | h
    · exact h
    · exfalso
      have h0 := eig_neg_one_eq_zero_of_pos_diag hDS hDiag (by rw [heig, h])
      rw [h0, norm_zero] at hf
      norm_num at hf
  exact ⟨hν1, eig_one_const_of_connected hDS hConn (by rw [heig, hν1])⟩

private theorem orthonormalBasis_sum_mul_coord {n : ℕ}
    (f : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ ι)) (i j : ι) :
    ∑ k : Fin n, (f k).ofLp i * (f k).ofLp j = if i = j then 1 else 0 := by
  have h := f.sum_inner_mul_inner (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single j (1 : ℝ))
  have hlhs : ∑ k : Fin n, ⟪EuclideanSpace.single i (1 : ℝ), f k⟫_ℝ *
      ⟪f k, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      ∑ k : Fin n, (f k).ofLp i * (f k).ofLp j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    simp
  have hrhs : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [← hlhs, ← hrhs]
  exact h

private theorem entry_eq_sum_eigenvalue_mul_coord {W : Matrix ι ι ℝ} {n : ℕ}
    (f : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ ι)) (ν : Fin n → ℝ)
    (heig : ∀ k, W.toEuclideanLin (f k) = ν k • f k) (i j : ι) :
    W i j = ∑ k : Fin n, ν k * (f k).ofLp i * (f k).ofLp j := by
  have hexp : EuclideanSpace.single j (1 : ℝ) = ∑ k : Fin n, (f k).ofLp j • f k := by
    have hrepr := (f.sum_repr' (EuclideanSpace.single j (1 : ℝ))).symm
    refine hrepr.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [EuclideanSpace.inner_single_right]
    simp
  have hWij : W i j = ⟪EuclideanSpace.single i (1 : ℝ),
      W.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]
    simp [Matrix.toLpLin_apply]
  rw [hWij, hexp, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, heig k, real_inner_smul_right, real_inner_smul_right,
    EuclideanSpace.inner_single_left]
  simp [mul_comm]

end PrivateSpectral

/-! ### 3. Leading Singular Value and Strict Spectral Gap -/

section SpectralGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The largest singular value of a nonempty symmetric doubly stochastic matrix equals `1`. -/
theorem singularValue_zero_eq_one_of_symm_doublyStochastic [Nonempty ι] {W : Matrix ι ι ℝ}
    (hSymm : W.IsSymm) (hDS : W ∈ doublyStochastic ℝ ι) : W.singularValue 0 = 1 := by
  -- Step 1: Diagonalize `W` and bound every eigenvalue modulus by `1`.
  obtain ⟨f, ν, hf_eig, hf_sv⟩ := exists_sorted_eigenbasis_of_isSymm hSymm
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hle : W.singularValue 0 ≤ 1 := by
    rw [hf_sv ⟨0, hpos⟩]
    exact abs_eigenvalue_le_one_of_doublyStochastic hDS (f.orthonormal.1 ⟨0, hpos⟩)
      (hf_eig ⟨0, hpos⟩)
  -- Step 2: Evaluate `W.toEuclideanLin` on the all-ones vector to obtain `1 ≤ W.singularValue 0`.
  have hge : 1 ≤ W.singularValue 0 := by
    let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
    have hfix : W.toEuclideanLin ones = ones := by
      ext i
      simpa [ones, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
        sum_row_of_mem_doublyStochastic hDS i
    have hnorm_pos : 0 < ‖ones‖ := by
      have hsq : 0 < ‖ones‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [ones, Real.norm_eq_abs, abs_one, one_pow, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one]
        exact Nat.cast_pos.mpr hpos
      nlinarith [norm_nonneg ones]
    have hbound := Matrix.norm_toEuclideanLin_le_spectralNorm W ones
    rw [hfix, ← Matrix.singularValue_zero_eq_spectralNorm] at hbound
    nlinarith
  exact le_antisymm hle hge

/-- **Strict spectral gap for connected positive-diagonal symmetric doubly stochastic matrices**:
if `W` is symmetric, doubly stochastic, has strictly positive diagonal entries, and has a
connected undirected positive-weight support graph, then `W.singularValue 1 < 1`. -/
theorem singularValue_one_lt_one_of_connected_doublyStochastic [Nonempty ι] {W : Matrix ι ι ℝ}
    (hSymm : W.IsSymm) (hDS : W ∈ doublyStochastic ℝ ι) (hDiag : ∀ i : ι, 0 < W i i)
    (hConn : W.supportSimpleGraph.Connected) : W.singularValue 1 < 1 := by
  by_cases hcard : Fintype.card ι ≤ 1
  · have hrank : W.rank ≤ 1 := (Matrix.rank_le_card_height W).trans hcard
    rw [Matrix.singularValue_eq_zero_of_rank_le hrank]
    norm_num
  · -- Step 1: Assume `W.singularValue 1 = 1` for contradiction in the sorted eigenbasis.
    have _h2 : 2 ≤ Fintype.card ι := by omega
    obtain ⟨f, ν, hf_eig, hf_sv⟩ := exists_sorted_eigenbasis_of_isSymm hSymm
    let j₀ : Fin (Fintype.card ι) := ⟨0, by omega⟩
    let j₁ : Fin (Fintype.card ι) := ⟨1, by omega⟩
    have hle1 : W.singularValue 1 ≤ 1 :=
      (Matrix.singularValue_antitone W (by omega)).trans_eq
        (singularValue_zero_eq_one_of_symm_doublyStochastic hSymm hDS)
    refine lt_of_le_of_ne hle1 ?_
    intro hEq1
    have hEq0 : W.singularValue 0 = 1 :=
      singularValue_zero_eq_one_of_symm_doublyStochastic hSymm hDS
    have habs0 : |ν j₀| = 1 := by simpa [j₀, hEq0] using (hf_sv j₀).symm
    have habs1 : |ν j₁| = 1 := by simpa [j₁, hEq1] using (hf_sv j₁).symm
    -- Step 2: Positive diagonal rules out `-1`, and connectivity forces `f j₀`, `f j₁` constant.
    have hconst0 := (eig_unit_const_of_abs_eq_one hDS hDiag hConn (f.orthonormal.1 j₀)
      (hf_eig j₀) habs0).2
    have hconst1 := (eig_unit_const_of_abs_eq_one hDS hDiag hConn (f.orthonormal.1 j₁)
      (hf_eig j₁) habs1).2
    -- Step 3: Two nonzero constant vectors cannot be orthogonal in `EuclideanSpace ℝ ι`.
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    set c₀ : ℝ := (f j₀).ofLp i₀
    set c₁ : ℝ := (f j₁).ofLp i₀
    have hc₀_ne : c₀ ≠ 0 := by
      intro hc
      have h0 : f j₀ = 0 := by ext i; rw [hconst0 i i₀]; exact hc
      have hnorm := f.orthonormal.1 j₀
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have hc₁_ne : c₁ ≠ 0 := by
      intro hc
      have h0 : f j₁ = 0 := by ext i; rw [hconst1 i i₀]; exact hc
      have hnorm := f.orthonormal.1 j₁
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have horth : ⟪f j₀, f j₁⟫_ℝ = 0 :=
      f.orthonormal.2 (by simp [j₀, j₁] : j₀ ≠ j₁)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simp only [star_trivial, dotProduct] at horth
    have hsum_eq : ∑ i : ι, (f j₁).ofLp i * (f j₀).ofLp i =
        (Fintype.card ι : ℝ) * (c₁ * c₀) := by
      calc ∑ i : ι, (f j₁).ofLp i * (f j₀).ofLp i
          = ∑ _i : ι, (c₁ * c₀) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hconst1 i i₀, hconst0 i i₀]
        _ = (Fintype.card ι : ℝ) * (c₁ * c₀) := by simp
    rw [hsum_eq] at horth
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
    rcases mul_eq_zero.mp horth with hcard0 | hmul0
    · exact (ne_of_gt hcard_pos) hcard0
    · rcases mul_eq_zero.mp hmul0 with h1 | h0
      · exact hc₁_ne h1
      · exact hc₀_ne h0

end SpectralGap

section MeanZeroContraction

/-- **Mean-zero vector-valued quadratic-form contraction**: for a connected, positive-diagonal,
symmetric doubly stochastic matrix `W` and any mean-zero family `u : ι → F` in a real inner
product space `F`, `∑ i, ∑ j, W i j * ⟪u i, u j⟫ ≤ W.singularValue 1 * ∑ i, ‖u i‖ ^ 2`. -/
theorem sum_mul_inner_le_singularValue_one_of_sum_eq_zero {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {W : Matrix ι ι ℝ} (hSymm : W.IsSymm) (hDS : W ∈ doublyStochastic ℝ ι)
    (hDiag : ∀ i : ι, 0 < W i i) (hConn : W.supportSimpleGraph.Connected)
    (u : ι → F) (hsum : ∑ i : ι, u i = 0) :
    ∑ i : ι, ∑ j : ι, W i j * inner ℝ (u i) (u j) ≤ W.singularValue 1 * ∑ i : ι, ‖u i‖ ^ 2 := by
  have : Nonempty ι := hConn.nonempty
  by_cases hcard : Fintype.card ι ≤ 1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hu0 : ∀ i : ι, u i = 0 := fun i ↦ by
      have huniv : (Finset.univ : Finset ι) = {i₀} := by
        ext x; simp [Subsingleton.elim x i₀]
      rw [huniv, Finset.sum_singleton] at hsum
      rwa [Subsingleton.elim i i₀]
    simp [hu0]
  · -- Step 1: Project `u` onto the sorted eigenbasis `f` and establish Parseval's identity.
    have _h2 : 2 ≤ Fintype.card ι := by omega
    obtain ⟨f, ν, hf_eig, hf_sv⟩ := exists_sorted_eigenbasis_of_isSymm hSymm
    let c : Fin (Fintype.card ι) → F := fun k ↦ ∑ i : ι, (f k).ofLp i • u i
    have hnorm_c : ∀ k : Fin (Fintype.card ι),
        ‖c k‖ ^ 2 = ∑ i : ι, ∑ j : ι, (f k).ofLp i * (f k).ofLp j * inner ℝ (u i) (u j) := by
      intro k
      rw [← real_inner_self_eq_norm_sq]
      simp only [c, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (u j) (u i)]
      ring
    have hparseval : ∑ k : Fin (Fintype.card ι), ‖c k‖ ^ 2 = ∑ i : ι, ‖u i‖ ^ 2 := by
      simp_rw [hnorm_c]
      rw [Finset.sum_comm]
      trans ∑ i : ι, ∑ j : ι,
          (∑ k : Fin (Fintype.card ι), (f k).ofLp i * (f k).ofLp j) * inner ℝ (u i) (u j)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [orthonormalBasis_sum_mul_coord f]
        simp
    -- Step 2: Expand the bilinear form in eigenmodes `∑ k, ν k * ‖c k‖ ^ 2`.
    have hquad : ∑ i : ι, ∑ j : ι, W i j * inner ℝ (u i) (u j) =
        ∑ k : Fin (Fintype.card ι), ν k * ‖c k‖ ^ 2 := by
      symm
      simp_rw [hnorm_c, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [entry_eq_sum_eigenvalue_mul_coord f ν hf_eig i j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    -- Step 3: Vanishing of the constant `k = 0` mode from `∑ u i = 0` and contraction for `k ≥ 1`.
    have hterm_le : ∀ k : Fin (Fintype.card ι),
        ν k * ‖c k‖ ^ 2 ≤ W.singularValue 1 * ‖c k‖ ^ 2 := by
      intro k
      by_cases hk0 : (k : ℕ) = 0
      · have hEq0 : W.singularValue 0 = 1 :=
          singularValue_zero_eq_one_of_symm_doublyStochastic hSymm hDS
        have habs : |ν k| = 1 := by
          have hksv := hf_sv k
          rw [hk0, hEq0] at hksv
          exact hksv.symm
        have hconst := (eig_unit_const_of_abs_eq_one hDS hDiag hConn (f.orthonormal.1 k)
          (hf_eig k) habs).2
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        have hck : c k = 0 := by
          calc c k = ∑ i : ι, (f k).ofLp i₀ • u i :=
                Finset.sum_congr rfl fun i _ ↦ by rw [hconst i i₀]
            _ = (f k).ofLp i₀ • ∑ i : ι, u i := (Finset.smul_sum).symm
            _ = 0 := by rw [hsum, smul_zero]
        simp [hck]
      · have h1le : 1 ≤ (k : ℕ) := by omega
        have hle : ν k ≤ W.singularValue 1 := by
          calc ν k ≤ |ν k| := le_abs_self (ν k)
            _ = W.singularValue k := (hf_sv k).symm
            _ ≤ W.singularValue 1 := Matrix.singularValue_antitone W h1le
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    rw [hquad, ← hparseval, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hterm_le k

end MeanZeroContraction

/-! ### 4. Concrete Realizability and Hypothesis-Sharpness Examples -/

section Examples

/- Positive realizability example on `Fin 3`: the symmetric doubly stochastic lazy complete-graph
matrix `W₃` with diagonal `1/2` and off-diagonal `1/4` has strictly positive diagonal, connected
support graph, and strict spectral gap `W₃.singularValue 1 < 1`. -/
example :
    let W₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 1 / 4
    W₃.IsSymm ∧ W₃ ∈ doublyStochastic ℝ (Fin 3) ∧ (∀ i, 0 < W₃ i i) ∧
      W₃.supportSimpleGraph.Connected ∧ W₃.singularValue 1 < 1 := by
  intro W₃
  have hSymm : W₃.IsSymm := by
    ext i j
    simp [W₃, eq_comm]
  have hDS : W₃ ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [W₃]
    · fin_cases i <;> norm_num [W₃, Fin.sum_univ_three]
    · fin_cases j <;> norm_num [W₃, Fin.sum_univ_three]
  have hDiag : ∀ i : Fin 3, 0 < W₃ i i := fun i ↦ by norm_num [W₃]
  have hConn : W₃.supportSimpleGraph.Connected := by
    refine SimpleGraph.Connected.mk fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl i
    · refine SimpleGraph.Adj.reachable ?_
      rw [Matrix.supportSimpleGraph_adj]
      refine ⟨hij, ?_, ?_⟩
      · simp [W₃, hij]
      · simp [W₃, Ne.symm hij]
  exact ⟨hSymm, hDS, hDiag, hConn,
    singularValue_one_lt_one_of_connected_doublyStochastic hSymm hDS hDiag hConn⟩

/-- Sharpness counterexample (connectivity is necessary): the `2 × 2` identity matrix is symmetric,
doubly stochastic, and has strictly positive diagonal, yet its support graph is disconnected and
`(1 : Matrix (Fin 2) (Fin 2) ℝ).singularValue 1 = 1`. -/
theorem singularValue_one_one_finTwo_eq_one :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSymm ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ doublyStochastic ℝ (Fin 2) ∧
      (∀ i : Fin 2, 0 < (1 : Matrix (Fin 2) (Fin 2) ℝ) i i) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).singularValue 1 = 1 :=
  ⟨isSymm_one, one_mem _, fun _ ↦ by simp,
    singularValue_finTwo_one_of_sq_eq_one isSymm_one (mul_one 1)⟩

/-- Sharpness counterexample (positive diagonal is necessary): the `2 × 2` swap matrix is
symmetric, doubly stochastic, and has a connected support graph, yet its diagonal entries vanish and
its second singular value equals `1`. -/
theorem singularValue_one_swap_finTwo_eq_one :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1
    S.IsSymm ∧ S ∈ doublyStochastic ℝ (Fin 2) ∧ S.supportSimpleGraph.Connected ∧
      S.singularValue 1 = 1 := by
  intro S
  have hSymm : S.IsSymm := by
    ext i j
    simp [S, eq_comm]
  have hDS : S ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [S]
    · fin_cases i <;> norm_num [S, Fin.sum_univ_two]
    · fin_cases j <;> norm_num [S, Fin.sum_univ_two]
  have hConn : S.supportSimpleGraph.Connected := by
    refine SimpleGraph.Connected.mk fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl i
    · refine SimpleGraph.Adj.reachable ?_
      rw [Matrix.supportSimpleGraph_adj]
      refine ⟨hij, ?_, ?_⟩
      · simp [S, hij]
      · simp [S, Ne.symm hij]
  have hSS : S * S = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hSymm, hDS, hConn, singularValue_finTwo_one_of_sq_eq_one hSymm hSS⟩

end Examples

end PaperLib.Matrix
