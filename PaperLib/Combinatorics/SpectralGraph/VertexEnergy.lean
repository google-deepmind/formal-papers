/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.ProductMatrix
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Vertex Energy, Kronecker Functional Calculus, and Splitting/Shadow Graphs

This module develops the real vertex energy `SimpleGraph.vertexEnergy` of finite simple graphs
(Arizmendi–Hidalgo–Juárez-Romero, 2018), multiplicative functional calculus for Kronecker products
of real Hermitian matrices, and the general $m$-splitting graph `SimpleGraph.multiSplittingGraph`,
$m$-shadow graph `SimpleGraph.shadowGraph`, and $2$-shadow graph `SimpleGraph.doubleShadowGraph`.

## Main declarations

- **Kronecker and idempotent functional calculus**: `Matrix.IsHermitian.cfc_kronecker`,
  `Matrix.IsHermitian.cfc_abs_kronecker`, `Matrix.cfc_abs_allOnes`,
  `Matrix.aeval_sum_three_idempotents`.
- **Vertex energy of finite simple graphs**: `SimpleGraph.vertexEnergy`,
  `SimpleGraph.vertexEnergy_def`, `SimpleGraph.vertexEnergy_eq_cfc_adjMatrix`,
  `SimpleGraph.vertexEnergy_eq_sum_spectralProj`,
  `SimpleGraph.vertexEnergy_eq_sum_orthonormalBasis`,
  `SimpleGraph.vertexEnergy_eq_sum_eigenvectorBasis`, `SimpleGraph.vertexEnergy_nonneg`,
  `SimpleGraph.sum_vertexEnergy_eq_energy`, `SimpleGraph.Iso.vertexEnergy_eq`,
  `SimpleGraph.vertexEnergy_bot`, `SimpleGraph.vertexEnergy_eq_zero_iff_degree_eq_zero`,
  `SimpleGraph.vertexEnergy_pos_iff_degree_pos`, `SimpleGraph.vertexEnergy_le_energy`,
  `SimpleGraph.vertexEnergy_eq_of_exists_aut`.
- **General $m$-splitting and $m$-shadow graphs**: `SimpleGraph.multiSplittingGraph`,
  `SimpleGraph.multiSplittingGraph_def`, `SimpleGraph.instDecidableRelMultiSplittingGraphAdj`,
  `SimpleGraph.multiSplittingGraph_adj_inl_inl`, `SimpleGraph.multiSplittingGraph_adj_inl_inr`,
  `SimpleGraph.multiSplittingGraph_adj_inr_inl`, `SimpleGraph.multiSplittingGraph_adj_inr_inr`,
  `SimpleGraph.degree_multiSplittingGraph_inl`, `SimpleGraph.degree_multiSplittingGraph_inr`,
  `SimpleGraph.multiSplittingGraphZeroIso`, `SimpleGraph.multiSplittingGraphOneIso`,
  `SimpleGraph.shadowGraph`, `SimpleGraph.shadowGraph_def`,
  `SimpleGraph.instDecidableRelShadowGraphAdj`, `SimpleGraph.shadowGraph_adj`,
  `SimpleGraph.degree_shadowGraph`, `SimpleGraph.adjMatrix_shadowGraph`,
  `SimpleGraph.shadowGraphOneIso`, `SimpleGraph.doubleShadowGraph`,
  `SimpleGraph.doubleShadowGraph_def`, `SimpleGraph.instDecidableRelDoubleShadowGraphAdj`,
  `SimpleGraph.doubleShadowGraph_adj_inl_inl`, `SimpleGraph.doubleShadowGraph_adj_inl_inr`,
  `SimpleGraph.doubleShadowGraph_adj_inr_inl`, `SimpleGraph.doubleShadowGraph_adj_inr_inr`,
  `SimpleGraph.shadowGraphTwoIso`.
- **Concrete witnesses**: `SimpleGraph.vertexEnergy_top_fin_two`,
  `SimpleGraph.vertexEnergy_pathGraph_three`.

## References

* Harshitha A, Madhumitha K V, Sabitha D'Souza, *Vertex energies of splitting and shadow
  graphs*, arXiv:2603.19590 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Kronecker Polynomial

namespace Matrix

private def kroneckerVec {V₁ V₂ : Type*} (u : V₁ → ℝ) (v : V₂ → ℝ) : V₁ × V₂ → ℝ :=
  fun p ↦ u p.1 * v p.2

private lemma kroneckerVec_mulVec {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (A : Matrix V₁ V₁ ℝ) (B : Matrix V₂ V₂ ℝ) (u : V₁ → ℝ) (v : V₂ → ℝ) :
    (A ⊗ₖ B) *ᵥ kroneckerVec u v = kroneckerVec (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, kroneckerVec]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring

private lemma kroneckerVec_smul_left {V₁ V₂ : Type*} (a : ℝ) (u : V₁ → ℝ) (v : V₂ → ℝ) :
    kroneckerVec (a • u) v = a • kroneckerVec u v := by
  ext ⟨i, j⟩
  simp [kroneckerVec, mul_assoc]

private lemma kroneckerVec_smul_right {V₁ V₂ : Type*} (b : ℝ) (u : V₁ → ℝ) (v : V₂ → ℝ) :
    kroneckerVec u (b • v) = b • kroneckerVec u v := by
  ext ⟨i, j⟩
  simp [kroneckerVec]
  ring

private lemma kroneckerVec_sum_left {ι V₁ V₂ : Type*} (s : Finset ι) (u : ι → V₁ → ℝ)
    (v : V₂ → ℝ) :
    kroneckerVec (∑ i ∈ s, u i) v = ∑ i ∈ s, kroneckerVec (u i) v := by
  ext ⟨i, j⟩
  simp [kroneckerVec, Finset.sum_apply, Finset.sum_mul]

private lemma kroneckerVec_sum_right {ι V₁ V₂ : Type*} (s : Finset ι) (u : V₁ → ℝ)
    (v : ι → V₂ → ℝ) :
    kroneckerVec u (∑ j ∈ s, v j) = ∑ j ∈ s, kroneckerVec u (v j) := by
  ext ⟨i, j⟩
  simp [kroneckerVec, Finset.sum_apply, Finset.mul_sum]

private lemma kroneckerVec_single_one {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (p : V₁ × V₂) :
    kroneckerVec (Pi.single p.1 (1 : ℝ)) (Pi.single p.2 (1 : ℝ)) = Pi.single p (1 : ℝ) := by
  ext ⟨i, j⟩
  rcases p with ⟨p₁, p₂⟩
  by_cases hi : i = p₁ <;> by_cases hj : j = p₂ <;> simp [kroneckerVec, hi, hj]

private lemma isHermitian_mulVec_cfc {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) {μ : ℝ} {u : V → ℝ}
    (hu : A *ᵥ u = μ • u) :
    cfc f A *ᵥ u = f μ • u := by
  have heucl : Matrix.toEuclideanLin A (WithLp.toLp 2 u) = μ • WithLp.toLp 2 u := by
    ext v
    simpa [Matrix.toLpLin_apply] using congrFun hu v
  have hcfc := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f heucl
  ext v
  simpa [Matrix.toLpLin_apply] using congrArg (fun x : EuclideanSpace ℝ V ↦ x v) hcfc

/-- For real Hermitian matrices `A` and `B` and any multiplicative scalar function `f : ℝ → ℝ`
(`∀ x y, f (x * y) = f x * f y`), the continuous functional calculus satisfies
`cfc f (A ⊗ₖ B) = cfc f A ⊗ₖ cfc f B`. -/
theorem IsHermitian.cfc_kronecker {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {A : Matrix V₁ V₁ ℝ} {B : Matrix V₂ V₂ ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ x y : ℝ, f (x * y) = f x * f y) :
    cfc f (A ⊗ₖ B) = cfc f A ⊗ₖ cfc f B := by
  have hAB : (A ⊗ₖ B).IsHermitian := hA.kronecker hB
  let b₁ := hA.eigenvectorBasis
  let a := hA.eigenvalues
  let b₂ := hB.eigenvectorBasis
  let b := hB.eigenvalues
  have hw : ∀ (i : V₁) (j : V₂),
      cfc f (A ⊗ₖ B) *ᵥ kroneckerVec (b₁ i).ofLp (b₂ j).ofLp =
        (cfc f A ⊗ₖ cfc f B) *ᵥ kroneckerVec (b₁ i).ofLp (b₂ j).ofLp := by
    intro i j
    have h1 : (A ⊗ₖ B) *ᵥ kroneckerVec (b₁ i).ofLp (b₂ j).ofLp =
        (a i * b j) • kroneckerVec (b₁ i).ofLp (b₂ j).ofLp := by
      rw [kroneckerVec_mulVec, hA.mulVec_eigenvectorBasis i, hB.mulVec_eigenvectorBasis j,
        kroneckerVec_smul_left, kroneckerVec_smul_right, smul_smul]
    have hL : cfc f (A ⊗ₖ B) *ᵥ kroneckerVec (b₁ i).ofLp (b₂ j).ofLp =
        f (a i * b j) • kroneckerVec (b₁ i).ofLp (b₂ j).ofLp :=
      isHermitian_mulVec_cfc hAB f h1
    have hA' : cfc f A *ᵥ (b₁ i).ofLp = f (a i) • (b₁ i).ofLp :=
      isHermitian_mulVec_cfc hA f (hA.mulVec_eigenvectorBasis i)
    have hB' : cfc f B *ᵥ (b₂ j).ofLp = f (b j) • (b₂ j).ofLp :=
      isHermitian_mulVec_cfc hB f (hB.mulVec_eigenvectorBasis j)
    have hR : (cfc f A ⊗ₖ cfc f B) *ᵥ kroneckerVec (b₁ i).ofLp (b₂ j).ofLp =
        f (a i * b j) • kroneckerVec (b₁ i).ofLp (b₂ j).ofLp := by
      rw [kroneckerVec_mulVec, hA', hB', kroneckerVec_smul_left, kroneckerVec_smul_right,
        smul_smul, hf]
    exact hL.trans hR.symm
  ext q p
  have hsingle₁ : (Pi.single p.1 (1 : ℝ) : V₁ → ℝ) =
      ∑ i : V₁, ((b₁ i).ofLp p.1) • (b₁ i).ofLp := by
    have h := congrArg WithLp.ofLp (b₁.sum_repr' (WithLp.toLp 2 (Pi.single p.1 (1 : ℝ))))
    rw [WithLp.ofLp_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [WithLp.ofLp_smul]
    simp [PiLp.inner_apply]
  have hsingle₂ : (Pi.single p.2 (1 : ℝ) : V₂ → ℝ) =
      ∑ j : V₂, ((b₂ j).ofLp p.2) • (b₂ j).ofLp := by
    have h := congrArg WithLp.ofLp (b₂.sum_repr' (WithLp.toLp 2 (Pi.single p.2 (1 : ℝ))))
    rw [WithLp.ofLp_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [WithLp.ofLp_smul]
    simp [PiLp.inner_apply]
  have hcol : cfc f (A ⊗ₖ B) *ᵥ Pi.single p (1 : ℝ) =
      (cfc f A ⊗ₖ cfc f B) *ᵥ Pi.single p (1 : ℝ) := by
    rw [← kroneckerVec_single_one p, hsingle₁, hsingle₂, kroneckerVec_sum_left]
    simp_rw [kroneckerVec_sum_right, kroneckerVec_smul_left, kroneckerVec_smul_right, smul_smul,
      Matrix.mulVec_sum, Matrix.mulVec_smul, hw]
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using
    congrArg (fun v : V₁ × V₂ → ℝ ↦ v q) hcol

/-- For real Hermitian matrices `A` and `B`, `cfc abs (A ⊗ₖ B) = cfc abs A ⊗ₖ cfc abs B`. -/
theorem IsHermitian.cfc_abs_kronecker {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {A : Matrix V₁ V₁ ℝ} {B : Matrix V₂ V₂ ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cfc (abs : ℝ → ℝ) (A ⊗ₖ B) = cfc (abs : ℝ → ℝ) A ⊗ₖ cfc (abs : ℝ → ℝ) B :=
  hA.cfc_kronecker hB abs abs_mul

/-- The entrywise absolute-value functional calculus `cfc abs` of the `m × m` real all-ones
matrix `J_m` equals `J_m`, since `J_m` is symmetric and positive semidefinite with spectrum
contained in `{0, m}`. -/
theorem cfc_abs_allOnes (m : ℕ) :
    let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    cfc (abs : ℝ → ℝ) J = J := by
  intro J
  have hJ : J.IsHermitian := by
    ext i j
    simp [J]
  have hJsq : J * J = (m : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  have hspec : ∀ μ ∈ spectrum ℝ J, |μ| = id μ := by
    intro μ hμ
    rw [hJ.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨i, rfl⟩ := hμ
    let v : Fin m → ℝ := (hJ.eigenvectorBasis i).ofLp
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hnorm := hJ.eigenvectorBasis.orthonormal.1 i
      rw [show hJ.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
      exact one_ne_zero hnorm.symm
    have hv_eig : J *ᵥ v = hJ.eigenvalues i • v := hJ.mulVec_eigenvectorBasis i
    have hsmul_mulVec : ((m : ℝ) • J) *ᵥ v = (m : ℝ) • (J *ᵥ v) := by
      ext r
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have hsq_eig : (hJ.eigenvalues i) ^ 2 • v = ((m : ℝ) * hJ.eigenvalues i) • v := by
      calc
        (hJ.eigenvalues i) ^ 2 • v
            = hJ.eigenvalues i • (hJ.eigenvalues i • v) := by rw [sq, smul_smul]
        _ = hJ.eigenvalues i • (J *ᵥ v) := by rw [hv_eig]
        _ = J *ᵥ (hJ.eigenvalues i • v) := by rw [Matrix.mulVec_smul]
        _ = J *ᵥ (J *ᵥ v) := by rw [hv_eig]
        _ = (J * J) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = ((m : ℝ) • J) *ᵥ v := by rw [hJsq]
        _ = (m : ℝ) • (J *ᵥ v) := hsmul_mulVec
        _ = ((m : ℝ) * hJ.eigenvalues i) • v := by rw [hv_eig, smul_smul]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv_ne
    have hscalar : (hJ.eigenvalues i) ^ 2 = (m : ℝ) * hJ.eigenvalues i := by
      have hentry := congrFun hsq_eig k
      simp only [Pi.smul_apply, smul_eq_mul] at hentry
      exact mul_right_cancel₀ hk hentry
    have hnonneg : 0 ≤ hJ.eigenvalues i := by
      rcases eq_or_ne (hJ.eigenvalues i) 0 with h0 | hne
      · simp [h0]
      · have hsub : hJ.eigenvalues i * (hJ.eigenvalues i - (m : ℝ)) = 0 := by
          linear_combination hscalar
        have hm : hJ.eigenvalues i = (m : ℝ) := by
          rcases mul_eq_zero.mp hsub with h0' | hm'
          · exact absurd h0' hne
          · exact sub_eq_zero.mp hm'
        rw [hm]
        exact Nat.cast_nonneg m
    exact abs_of_nonneg hnonneg
  have hid : cfc (abs : ℝ → ℝ) J = cfc (fun x : ℝ ↦ x) J := cfc_congr hspec
  rw [hid, cfc_id' ℝ J hJ.isSelfAdjoint]

private lemma pow_sum_three_idempotents {V : Type*} [Fintype V] [DecidableEq V]
    {P₁ P₂ P₃ : Matrix V V ℝ} (h11 : P₁ * P₁ = P₁) (h22 : P₂ * P₂ = P₂)
    (h33 : P₃ * P₃ = P₃) (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0) (h13 : P₁ * P₃ = 0)
    (h31 : P₃ * P₁ = 0) (h23 : P₂ * P₃ = 0) (h32 : P₃ * P₂ = 0) (hsum : P₁ + P₂ + P₃ = 1)
    (c₁ c₂ c₃ : ℝ) (n : ℕ) :
    (c₁ • P₁ + c₂ • P₂ + c₃ • P₃) ^ n = c₁ ^ n • P₁ + c₂ ^ n • P₂ + c₃ ^ n • P₃ := by
  induction n with
  | zero => simp [hsum]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      h11, h22, h33, h12, h21, h13, h31, h23, h32, smul_zero, add_zero, zero_add]
    simp only [pow_succ', add_assoc]

/-- Polynomial evaluation on a linear combination of three pairwise orthogonal idempotents
summing to the identity matrix evaluates the polynomial scalarwise on each idempotent. -/
theorem aeval_sum_three_idempotents {V : Type*} [Fintype V] [DecidableEq V]
    {P₁ P₂ P₃ : Matrix V V ℝ} (h11 : P₁ * P₁ = P₁) (h22 : P₂ * P₂ = P₂)
    (h33 : P₃ * P₃ = P₃) (h12 : P₁ * P₂ = 0) (h21 : P₂ * P₁ = 0) (h13 : P₁ * P₃ = 0)
    (h31 : P₃ * P₁ = 0) (h23 : P₂ * P₃ = 0) (h32 : P₃ * P₂ = 0) (hsum : P₁ + P₂ + P₃ = 1)
    (c₁ c₂ c₃ : ℝ) (q : ℝ[X]) :
    Polynomial.aeval (c₁ • P₁ + c₂ • P₂ + c₃ • P₃) q =
      q.eval c₁ • P₁ + q.eval c₂ • P₂ + q.eval c₃ • P₃ := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add, Polynomial.eval_add, add_smul, hp₁, hp₂]
    abel
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      pow_sum_three_idempotents h11 h22 h33 h12 h21 h13 h31 h23 h32 hsum,
      smul_add, smul_smul, mul_comm a]

end Matrix

namespace SimpleGraph

private lemma adjMatrix_real_isHermitian' {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_adjMatrix]

/-! ### 1. Vertex Energy of Finite Simple Graphs -/

section VertexEnergy

/-- The **vertex energy** `ε_G(v)` of a vertex `v` in a finite simple graph `G`
(Arizmendi–Hidalgo–Juárez-Romero, 2018), defined canonically as the `(v, v)` diagonal entry of
`cfc abs (G.adjMatrix ℝ)` and equal to `∑ i, |λᵢ| * (uᵢ v) ^ 2` for any orthonormal adjacency
eigenbasis `(uᵢ, λᵢ)`. -/
noncomputable def vertexEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℝ := by
  classical
  exact cfc (abs : ℝ → ℝ) (G.adjMatrix ℝ) v v

variable {V : Type*} [Fintype V]

/-- Definitional expansion of `SimpleGraph.vertexEnergy`. -/
theorem vertexEnergy_def (G : SimpleGraph V) (v : V) :
    G.vertexEnergy v = (by classical exact cfc (abs : ℝ → ℝ) (G.adjMatrix ℝ) v v) :=
  rfl

/-- Evaluation of `G.vertexEnergy v` via the matrix continuous functional calculus
`cfc abs (G.adjMatrix ℝ) v v` for any decidable instances. -/
theorem vertexEnergy_eq_cfc_adjMatrix (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (v : V) :
    G.vertexEnergy v = cfc (abs : ℝ → ℝ) (G.adjMatrix ℝ) v v := by
  rw [vertexEnergy_def]
  congr!

/-- **Spectral projection expansion of vertex energy**:
`G.vertexEnergy v = ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, |θ| * G.spectralProj θ v v`. -/
theorem vertexEnergy_eq_sum_spectralProj (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (v : V) :
    G.vertexEnergy v =
      ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, |θ| * G.spectralProj θ v v := by
  classical
  let s : Finset ℝ :=
    ((G.adjMatrix ℝ).charpoly).roots.toFinset ∪ (G.adjMatrix ℝ).finite_real_spectrum.toFinset
  let q : ℝ[X] := Lagrange.interpolate s id abs
  have hq : ∀ θ ∈ s, q.eval θ = |θ| := fun θ hθ ↦
    Lagrange.eval_interpolate_at_node abs (Set.injOn_id _) hθ
  have hcfc : cfc (abs : ℝ → ℝ) (G.adjMatrix ℝ) = Polynomial.aeval (G.adjMatrix ℝ) q := by
    rw [← cfc_polynomial q (G.adjMatrix ℝ) (adjMatrix_real_isHermitian' G).isSelfAdjoint]
    exact cfc_congr fun θ hθ ↦ (hq θ (by simp [s, hθ])).symm
  rw [G.vertexEnergy_eq_cfc_adjMatrix, hcfc, G.aeval_eq_sum_eval_smul_spectralProj q]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun θ hθ ↦ ?_
  rw [hq θ (by simp [s, hθ])]

/-- **Orthonormal eigenbasis formula for vertex energy**: for any orthonormal basis `b` of
`EuclideanSpace ℝ V` consisting of real adjacency eigenvectors with eigenvalues `lam`,
`G.vertexEnergy v = ∑ i, |lam i| * ((b i).ofLp v) ^ 2`. -/
theorem vertexEnergy_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V))
    {lam : ι → ℝ} (hb : ∀ i : ι, (G.adjMatrix ℝ) *ᵥ (b i).ofLp = lam i • (b i).ofLp)
    (v : V) :
    G.vertexEnergy v = ∑ i : ι, |lam i| * ((b i).ofLp v) ^ 2 := by
  let _ : DecidableEq V := Classical.decEq V
  let ev : EuclideanSpace ℝ V := WithLp.toLp 2 (Pi.single v (1 : ℝ))
  have hev_repr : ∑ i : ι, ((b i).ofLp v) • b i = ev := by
    have h := b.sum_repr' ev
    refine h.symm ▸ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ev, PiLp.inner_apply]
  let T := Matrix.toEuclideanLin (cfc (abs : ℝ → ℝ) (G.adjMatrix ℝ))
  have hTb : ∀ i : ι, T (b i) = |lam i| • b i := fun i ↦ by
    have heig : Matrix.toEuclideanLin (G.adjMatrix ℝ) (b i) = lam i • b i := by
      ext u
      simpa [Matrix.toLpLin_apply] using congrFun (hb i) u
    exact (adjMatrix_real_isHermitian' G).toEuclideanLin_cfc_apply_of_apply_eq_smul abs heig
  have hTev : T ev = ∑ i : ι, ((b i).ofLp v * |lam i|) • b i := by
    rw [← hev_repr, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hTb i, smul_smul]
  have hLHS : (T ev).ofLp v = G.vertexEnergy v := by
    rw [G.vertexEnergy_eq_cfc_adjMatrix]
    exact congrFun (Matrix.mulVec_single_one (cfc (abs : ℝ → ℝ) (G.adjMatrix ℝ)) v) v
  have hRHS : (T ev).ofLp v = ∑ i : ι, |lam i| * ((b i).ofLp v) ^ 2 := by
    rw [hTev, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact hLHS.symm.trans hRHS

/-- Specialization of `SimpleGraph.vertexEnergy_eq_sum_orthonormalBasis` to
`G.isHermitian_adjMatrix_real.eigenvectorBasis`. -/
theorem vertexEnergy_eq_sum_eigenvectorBasis (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    G.vertexEnergy v =
      ∑ i : V, |G.isHermitian_adjMatrix_real.eigenvalues i| *
        ((G.isHermitian_adjMatrix_real.eigenvectorBasis i).ofLp v) ^ 2 :=
  G.vertexEnergy_eq_sum_orthonormalBasis G.isHermitian_adjMatrix_real.eigenvectorBasis
    G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis v

/-- Every vertex has nonnegative vertex energy. -/
theorem vertexEnergy_nonneg (G : SimpleGraph V) (v : V) : 0 ≤ G.vertexEnergy v := by
  classical
  rw [G.vertexEnergy_eq_sum_spectralProj]
  exact Finset.sum_nonneg fun θ _ ↦ mul_nonneg (abs_nonneg θ) (G.spectralProj_diag_nonneg θ v)

/-- **Partition of graph energy across vertices**: summing `G.vertexEnergy v` over all vertices
`v : V` yields the total graph energy `G.energy`. -/
theorem sum_vertexEnergy_eq_energy (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    ∑ v : V, G.vertexEnergy v = G.energy := by
  have htr : (cfc (abs : ℝ → ℝ) (G.adjMatrix ℝ)).trace = ∑ v : V, G.vertexEnergy v := by
    simp only [Matrix.trace, Matrix.diag_apply, G.vertexEnergy_eq_cfc_adjMatrix]
  have hsum :
      ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i| =
        ∑ v : V, |G.isHermitian_adjMatrix_real.eigenvalues v| := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
      fun i ↦ ?_
    simp only [adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  have heig :
      (cfc (abs : ℝ → ℝ) (G.adjMatrix ℝ)).trace =
        ∑ i : Fin (Fintype.card V), |G.adjEigenvalues i| := by
    rw [hsum]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      G.isHermitian_adjMatrix_real.trace_cfc abs
  rw [← htr, heig, energy_def]

/-- Every vertex energy is bounded above by the total graph energy `G.energy`. -/
theorem vertexEnergy_le_energy (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    G.vertexEnergy v ≤ G.energy := by
  rw [← G.sum_vertexEnergy_eq_energy]
  exact Finset.single_le_sum (fun u _ ↦ G.vertexEnergy_nonneg u) (Finset.mem_univ v)

/-- Graph isomorphisms preserve vertex energy. -/
@[simp, grind =]
theorem Iso.vertexEnergy_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    H.vertexEnergy (e v) = G.vertexEnergy v := by
  classical
  rw [H.vertexEnergy_eq_sum_spectralProj, G.vertexEnergy_eq_sum_spectralProj,
    e.charpoly_adjMatrix_eq ℝ]
  exact Finset.sum_congr rfl fun θ _ ↦ by rw [e.spectralProj_apply]

/-- Every vertex of the edgeless graph `⊥` has zero vertex energy. -/
@[simp]
theorem vertexEnergy_bot (v : V) : (⊥ : SimpleGraph V).vertexEnergy v = 0 := by
  classical
  have hle : (⊥ : SimpleGraph V).vertexEnergy v ≤ (⊥ : SimpleGraph V).energy :=
    (⊥ : SimpleGraph V).vertexEnergy_le_energy v
  rw [energy_bot] at hle
  exact le_antisymm hle ((⊥ : SimpleGraph V).vertexEnergy_nonneg v)

/-- A vertex `v` has zero vertex energy if and only if it is isolated (`G.degree v = 0`). -/
theorem vertexEnergy_eq_zero_iff_degree_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.vertexEnergy v = 0 ↔ G.degree v = 0 := by
  classical
  have hsq_sum :
      ∑ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, θ ^ 2 * G.spectralProj θ v v =
        (G.degree v : ℝ) := by
    have hpow := congrArg (fun M : Matrix V V ℝ ↦ M v v)
      (G.sum_pow_smul_spectralProj_eq_adjMatrix_pow 2)
    rw [Matrix.sum_apply] at hpow
    simp only [Matrix.smul_apply, smul_eq_mul] at hpow
    rw [hpow]
    simpa only [sq] using G.adjMatrix_mul_self_apply_self v
  rw [G.vertexEnergy_eq_sum_spectralProj, Finset.sum_eq_zero_iff_of_nonneg
    (fun θ _ ↦ mul_nonneg (abs_nonneg θ) (G.spectralProj_diag_nonneg θ v))]
  have hiff :
      (∀ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, |θ| * G.spectralProj θ v v = 0) ↔
        ∀ θ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, θ ^ 2 * G.spectralProj θ v v = 0 := by
    refine forall₂_congr fun θ _ ↦ ?_
    simp [mul_eq_zero, abs_eq_zero]
  rw [hiff, ← Finset.sum_eq_zero_iff_of_nonneg
    (fun θ _ ↦ mul_nonneg (sq_nonneg θ) (G.spectralProj_diag_nonneg θ v)), hsq_sum,
    Nat.cast_eq_zero]

/-- A vertex `v` has strictly positive vertex energy if and only if `0 < G.degree v`. -/
theorem vertexEnergy_pos_iff_degree_pos (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    0 < G.vertexEnergy v ↔ 0 < G.degree v := by
  rw [lt_iff_le_and_ne, and_iff_right (G.vertexEnergy_nonneg v), ne_comm, Nat.pos_iff_ne_zero,
    not_iff_not]
  exact G.vertexEnergy_eq_zero_iff_degree_eq_zero v

/-- Two vertices in the same automorphism orbit of a finite simple graph have equal vertex
energy. -/
theorem vertexEnergy_eq_of_exists_aut {G : SimpleGraph V} {u v : V}
    (huv : ∃ e : G ≃g G, e u = v) :
    G.vertexEnergy u = G.vertexEnergy v := by
  obtain ⟨e, rfl⟩ := huv
  exact (e.vertexEnergy_eq u).symm

end VertexEnergy

/-! ### 2. General $m$-Splitting Graph and $m$-Shadow Graph -/

section SplittingAndShadow

variable {V : Type*}

/-- The **$m$-splitting graph** $\mathrm{Spl}_m(G)$ of a simple graph `G : SimpleGraph V`,
constructed on `V ⊕ (Fin m × V)` by adjoining `m` duplicate vertices `(k, v)` (`k : Fin m`) for
each `v : V` and joining each `(k, v)` to every neighbor of `v` in `G` while keeping the duplicate
vertices mutually non-adjacent. -/
def multiSplittingGraph (G : SimpleGraph V) (m : ℕ) : SimpleGraph (V ⊕ (Fin m × V)) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (_, v) => G.Adj u v
    | .inr (_, u), .inl v => G.Adj u v
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with u | ⟨_, u⟩ <;> rcases y with v | ⟨_, v⟩
    · exact G.adj_symm h
    · exact G.adj_symm h
    · exact G.adj_symm h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | _
    · exact G.loopless.irrefl u h
    · exact h⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.multiSplittingGraph`. -/
theorem multiSplittingGraph_def (G : SimpleGraph V) (m : ℕ) :
    (G.multiSplittingGraph m).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr (_, v) => G.Adj u v
      | .inr (_, u), .inl v => G.Adj u v
      | .inr _, .inr _ => False :=
  rfl

/-- Adjacency in `G.multiSplittingGraph m` is decidable whenever adjacency in `G` is decidable. -/
instance instDecidableRelMultiSplittingGraphAdj (G : SimpleGraph V) (m : ℕ) [DecidableRel G.Adj] :
    DecidableRel (G.multiSplittingGraph m).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl u, .inr (_, v) => ‹DecidableRel G.Adj› u v
  | .inr (_, u), .inl v => ‹DecidableRel G.Adj› u v
  | .inr _, .inr _ => isFalse id

@[simp, grind =]
theorem multiSplittingGraph_adj_inl_inl {G : SimpleGraph V} {m : ℕ} {u v : V} :
    (G.multiSplittingGraph m).Adj (.inl u) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem multiSplittingGraph_adj_inl_inr {G : SimpleGraph V} {m : ℕ} {u v : V} {k : Fin m} :
    (G.multiSplittingGraph m).Adj (.inl u) (.inr (k, v)) ↔ G.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem multiSplittingGraph_adj_inr_inl {G : SimpleGraph V} {m : ℕ} {u v : V} {k : Fin m} :
    (G.multiSplittingGraph m).Adj (.inr (k, u)) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem multiSplittingGraph_adj_inr_inr {G : SimpleGraph V} {m : ℕ} {p q : Fin m × V} :
    (G.multiSplittingGraph m).Adj (.inr p) (.inr q) ↔ False :=
  Iff.rfl

/-- Every original vertex `Sum.inl u` in `G.multiSplittingGraph m` has degree
`(m + 1) * G.degree u`. -/
theorem degree_multiSplittingGraph_inl {G : SimpleGraph V} {m : ℕ} (u : V)
    [Fintype ((G.multiSplittingGraph m).neighborSet (.inl u))] [Fintype (G.neighborSet u)] :
    (G.multiSplittingGraph m).degree (.inl u) = (m + 1) * G.degree u := by
  classical
  have hnb : (G.multiSplittingGraph m).neighborFinset (.inl u) =
      (G.neighborFinset u).disjSum ((Finset.univ : Finset (Fin m)) ×ˢ G.neighborFinset u) := by
    ext (v | ⟨k, v⟩) <;> simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, Finset.card_product,
    Finset.card_univ, Fintype.card_fin, card_neighborFinset_eq_degree]
  ring

/-- Every split vertex `Sum.inr (k, u)` in `G.multiSplittingGraph m` has degree `G.degree u`. -/
theorem degree_multiSplittingGraph_inr {G : SimpleGraph V} {m : ℕ} (k : Fin m) (u : V)
    [Fintype ((G.multiSplittingGraph m).neighborSet (.inr (k, u)))] [Fintype (G.neighborSet u)] :
    (G.multiSplittingGraph m).degree (.inr (k, u)) = G.degree u := by
  classical
  have hnb : (G.multiSplittingGraph m).neighborFinset (.inr (k, u)) =
      (G.neighborFinset u).disjSum ∅ := by
    ext (v | ⟨j, v⟩) <;> simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, Finset.card_empty, add_zero,
    card_neighborFinset_eq_degree]

/-- For `m = 0`, `G.multiSplittingGraph 0` is canonically isomorphic to `G`. -/
def multiSplittingGraphZeroIso (G : SimpleGraph V) : G.multiSplittingGraph 0 ≃g G where
  toFun
    | .inl v => v
    | .inr (k, _) => Fin.elim0 k
  invFun v := .inl v
  left_inv
    | .inl _ => rfl
    | .inr (k, _) => Fin.elim0 k
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    rcases x with u | ⟨k, _⟩
    · rcases y with v | ⟨k, _⟩
      · rfl
      · exact Fin.elim0 k
    · exact Fin.elim0 k

/-- For `m = 1`, `G.multiSplittingGraph 1` is canonically isomorphic to `G.splittingGraph`. -/
def multiSplittingGraphOneIso (G : SimpleGraph V) :
    G.multiSplittingGraph 1 ≃g G.splittingGraph where
  toFun
    | .inl v => .inl v
    | .inr (_, v) => .inr v
  invFun
    | .inl v => .inl v
    | .inr v => .inr (0, v)
  left_inv x := by
    rcases x with _ | ⟨r, _⟩
    · rfl
    · fin_cases r
      rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl
  map_rel_iff' := by
    intro x y
    rcases x with u | ⟨_, u⟩ <;> rcases y with v | ⟨_, v⟩ <;> rfl

/-- The **$m$-shadow graph** $D_m(G)$ of a simple graph `G : SimpleGraph V`, constructed on
`Fin m × V` by taking `m` copies of `G` and joining `(r, u)` to `(s, v)` for all copy indices
`r, s : Fin m` (both within the same copy and across distinct copies) whenever `G.Adj u v`. -/
def shadowGraph (G : SimpleGraph V) (m : ℕ) : SimpleGraph (Fin m × V) :=
  G.comap Prod.snd

/-- Definitional unfolding of `SimpleGraph.shadowGraph`. -/
theorem shadowGraph_def (G : SimpleGraph V) (m : ℕ) :
    G.shadowGraph m = G.comap Prod.snd :=
  rfl

/-- Adjacency in `G.shadowGraph m` is decidable whenever adjacency in `G` is decidable. -/
instance instDecidableRelShadowGraphAdj (G : SimpleGraph V) (m : ℕ) [DecidableRel G.Adj] :
    DecidableRel (G.shadowGraph m).Adj :=
  fun p q ↦ ‹DecidableRel G.Adj› p.2 q.2

@[simp, grind =]
theorem shadowGraph_adj {G : SimpleGraph V} {m : ℕ} {p q : Fin m × V} :
    (G.shadowGraph m).Adj p q ↔ G.Adj p.2 q.2 :=
  Iff.rfl

/-- Every vertex `(r, v)` in `G.shadowGraph m` has degree `m * G.degree v`. -/
theorem degree_shadowGraph {G : SimpleGraph V} {m : ℕ} (r : Fin m) (v : V)
    [Fintype ((G.shadowGraph m).neighborSet (r, v))] [Fintype (G.neighborSet v)] :
    (G.shadowGraph m).degree (r, v) = m * G.degree v := by
  classical
  have hnb : (G.shadowGraph m).neighborFinset (r, v) =
      (Finset.univ : Finset (Fin m)) ×ˢ G.neighborFinset v := by
    ext ⟨s, w⟩
    simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, card_neighborFinset_eq_degree]

/-- Over any semiring `R`, the adjacency matrix of `G.shadowGraph m` equals the Kronecker product
`J_m ⊗ₖ G.adjMatrix R` of the `m × m` all-ones matrix `J_m` with `G.adjMatrix R`. -/
theorem adjMatrix_shadowGraph (G : SimpleGraph V) (m : ℕ) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] :
    (G.shadowGraph m).adjMatrix R =
      (Matrix.of fun (_ _ : Fin m) ↦ (1 : R)) ⊗ₖ G.adjMatrix R := by
  ext ⟨r, u⟩ ⟨s, v⟩
  simp [adjMatrix_apply]

/-- For `m = 1`, `G.shadowGraph 1` is canonically isomorphic to `G`. -/
def shadowGraphOneIso (G : SimpleGraph V) : G.shadowGraph 1 ≃g G where
  toFun p := p.2
  invFun v := (0, v)
  left_inv p := by
    rcases p with ⟨r, _⟩
    fin_cases r
    rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The **$2$-shadow graph** $D_2(G)$ of a simple graph `G : SimpleGraph V` represented on the
disjoint union `V ⊕ V` of two copies of `V`, joining two vertices across either copy if and only
if their underlying vertices are adjacent in `G`. -/
def doubleShadowGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr v => G.Adj u v
    | .inr u, .inl v => G.Adj u v
    | .inr u, .inr v => G.Adj u v
  symm := ⟨fun x y h ↦ by
    rcases x with u | u <;> rcases y with v | v <;> exact G.adj_symm h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | u
    · exact G.loopless.irrefl u h
    · exact G.loopless.irrefl u h⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.doubleShadowGraph`. -/
theorem doubleShadowGraph_def (G : SimpleGraph V) :
    G.doubleShadowGraph.Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr v => G.Adj u v
      | .inr u, .inl v => G.Adj u v
      | .inr u, .inr v => G.Adj u v :=
  rfl

/-- Adjacency in `G.doubleShadowGraph` is decidable whenever adjacency in `G` is decidable. -/
instance instDecidableRelDoubleShadowGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel G.doubleShadowGraph.Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl u, .inr v => ‹DecidableRel G.Adj› u v
  | .inr u, .inl v => ‹DecidableRel G.Adj› u v
  | .inr u, .inr v => ‹DecidableRel G.Adj› u v

@[simp, grind =]
theorem doubleShadowGraph_adj_inl_inl {G : SimpleGraph V} {u v : V} :
    G.doubleShadowGraph.Adj (.inl u) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem doubleShadowGraph_adj_inl_inr {G : SimpleGraph V} {u v : V} :
    G.doubleShadowGraph.Adj (.inl u) (.inr v) ↔ G.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem doubleShadowGraph_adj_inr_inl {G : SimpleGraph V} {u v : V} :
    G.doubleShadowGraph.Adj (.inr u) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem doubleShadowGraph_adj_inr_inr {G : SimpleGraph V} {u v : V} :
    G.doubleShadowGraph.Adj (.inr u) (.inr v) ↔ G.Adj u v :=
  Iff.rfl

/-- Canonical graph isomorphism `G.shadowGraph 2 ≃g G.doubleShadowGraph` identifying the two
copies of `G` in `Fin 2 × V` with the two summands of `V ⊕ V`. -/
def shadowGraphTwoIso (G : SimpleGraph V) : G.shadowGraph 2 ≃g G.doubleShadowGraph where
  toEquiv :=
    { toFun := fun ⟨r, v⟩ ↦ if r = 0 then .inl v else .inr v
      invFun := fun
        | .inl v => ⟨0, v⟩
        | .inr v => ⟨1, v⟩
      left_inv := by
        rintro ⟨r, v⟩
        fin_cases r <;> rfl
      right_inv := by
        rintro (v | v) <;> rfl }
  map_rel_iff' := by
    rintro ⟨r, u⟩ ⟨s, v⟩
    fin_cases r <;> fin_cases s <;> simp

end SplittingAndShadow

/-! ### 3. Concrete Witnesses -/

section ConcreteWitnesses

private def pathGraphThreeColoring' : (pathGraph 3).Coloring Bool :=
  Coloring.mk (fun i ↦ decide (i.val = 1)) fun {u v} h ↦ by
    fin_cases u <;> fin_cases v <;> simp [pathGraph_adj] at h ⊢

private lemma roots_charpoly_pathGraph_three' :
    ((pathGraph 3).adjMatrix ℝ).charpoly.roots.toFinset = {0, Real.sqrt 2, -Real.sqrt 2} := by
  have hchar2 : ((pathGraph 2).adjMatrix ℝ).charpoly = Polynomial.X ^ 2 - 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      adjMatrix_apply, pathGraph_adj, Fin.val_zero, Fin.val_one]
    norm_num
    ring
  have hchar1 : ((pathGraph 1).adjMatrix ℝ).charpoly = Polynomial.X := by
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [adjMatrix_apply]
  have hchar : ((pathGraph 3).adjMatrix ℝ).charpoly =
      Polynomial.X * ((Polynomial.X - Polynomial.C (Real.sqrt 2)) *
        (Polynomial.X - Polynomial.C (-Real.sqrt 2))) := by
    rw [charpoly_adjMatrix_pathGraph_add_two ℝ 1, hchar2, hchar1, map_neg, sub_neg_eq_add]
    have hsq : Polynomial.C (Real.sqrt 2) ^ 2 = (2 : ℝ[X]) := by
      rw [sq, ← Polynomial.C_mul, Real.mul_self_sqrt (by positivity), Polynomial.C_ofNat]
    linear_combination Polynomial.X * hsq
  have h1 : Polynomial.X - Polynomial.C (Real.sqrt 2) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have h2 : Polynomial.X - Polynomial.C (-Real.sqrt 2) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [hchar, Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero h1 h2)),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C]
  ext θ
  simp
  tauto

/-- Concrete regular witness on `K_2` (`⊤ : SimpleGraph (Fin 2)`): both vertices have vertex
energy `1` and total energy `2`. -/
theorem vertexEnergy_top_fin_two (v : Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).vertexEnergy v = 1 := by
  have heq : (⊤ : SimpleGraph (Fin 2)).vertexEnergy 0 =
      (⊤ : SimpleGraph (Fin 2)).vertexEnergy 1 :=
    vertexEnergy_eq_of_exists_aut ⟨⟨Equiv.swap 0 1, by simp⟩, Equiv.swap_apply_left 0 1⟩
  have hsum := (⊤ : SimpleGraph (Fin 2)).sum_vertexEnergy_eq_energy
  rw [Fin.sum_univ_two, ← heq, energy_top_fin_two] at hsum
  fin_cases v
  · change (⊤ : SimpleGraph (Fin 2)).vertexEnergy 0 = 1
    linarith
  · change (⊤ : SimpleGraph (Fin 2)).vertexEnergy 1 = 1
    linarith [heq, hsum]

/-- Concrete non-regular witness on `P_3` (`pathGraph 3`): the endpoints `0` and `2` have
vertex energy `Real.sqrt 2 / 2`, while the center vertex `1` has vertex energy `Real.sqrt 2`. -/
theorem vertexEnergy_pathGraph_three :
    (pathGraph 3).vertexEnergy 0 = Real.sqrt 2 / 2 ∧
    (pathGraph 3).vertexEnergy 1 = Real.sqrt 2 ∧
    (pathGraph 3).vertexEnergy 2 = Real.sqrt 2 / 2 := by
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hne01 : (0 : ℝ) ≠ Real.sqrt 2 := hs2_pos.ne
  have hne02 : (0 : ℝ) ≠ -Real.sqrt 2 := (neg_ne_zero.mpr hs2_pos.ne').symm
  have hne12 : Real.sqrt 2 ≠ -Real.sqrt 2 := by linarith
  have hsum_proj : ∀ u : Fin 3, (pathGraph 3).spectralProj 0 u u +
      (pathGraph 3).spectralProj (Real.sqrt 2) u u +
      (pathGraph 3).spectralProj (-Real.sqrt 2) u u = 1 := fun u ↦ by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M u u)
      (pathGraph 3).sum_spectralProj_eq_one
    rw [roots_charpoly_pathGraph_three', Matrix.sum_apply, Matrix.one_apply_eq,
      Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
      Finset.sum_singleton] at h
    linarith
  have hneg := pathGraphThreeColoring'.spectralProj_neg_diag (Real.sqrt 2)
  have h0_zero : (pathGraph 3).spectralProj 0 0 0 = 1 / 2 := by
    rw [spectralProj_pathGraph_three_zero]
    norm_num
  have h1_zero : (pathGraph 3).spectralProj 0 1 1 = 0 := by
    rw [spectralProj_pathGraph_three_zero]
    norm_num
  have h2_zero : (pathGraph 3).spectralProj 0 2 2 = 1 / 2 := by
    rw [spectralProj_pathGraph_three_zero]
    norm_num
  have h0_s2 : (pathGraph 3).spectralProj (Real.sqrt 2) 0 0 = 1 / 4 := by
    linarith [hsum_proj 0, hneg 0, h0_zero]
  have h1_s2 : (pathGraph 3).spectralProj (Real.sqrt 2) 1 1 = 1 / 2 := by
    linarith [hsum_proj 1, hneg 1, h1_zero]
  have h2_s2 : (pathGraph 3).spectralProj (Real.sqrt 2) 2 2 = 1 / 4 := by
    linarith [hsum_proj 2, hneg 2, h2_zero]
  have hve_expand : ∀ u : Fin 3, (pathGraph 3).vertexEnergy u =
      (pathGraph 3).spectralProj (Real.sqrt 2) u u * Real.sqrt 2 +
        (pathGraph 3).spectralProj (-Real.sqrt 2) u u * Real.sqrt 2 := fun u ↦ by
    rw [(pathGraph 3).vertexEnergy_eq_sum_spectralProj, roots_charpoly_pathGraph_three',
      Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
      Finset.sum_singleton, abs_zero, zero_mul, zero_add, abs_of_pos hs2_pos, abs_neg,
      abs_of_pos hs2_pos]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hve_expand 0, hneg 0, h0_s2]
    ring
  · rw [hve_expand 1, hneg 1, h1_s2]
    ring
  · rw [hve_expand 2, hneg 2, h2_s2]
    ring

end ConcreteWitnesses

end SimpleGraph
