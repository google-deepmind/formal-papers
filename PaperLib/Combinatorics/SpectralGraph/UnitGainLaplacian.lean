/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SimpleGraph.UnitGain
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Tactic.FinCases

/-!
# Complex Unit Gain Graph Laplacians, Subgraph Restrictions, and Extremal Eigenvalues

Building on `SimpleGraph.UnitGain` (`PaperLib.Combinatorics.SimpleGraph.UnitGain`), this module
develops subgraph restriction, edge deletion, and vertex-induced subgraph operations on complex unit
gain graphs together with the spectral theory of the unweighted gain Laplacian matrix
`SimpleGraph.UnitGain.lapMatrix` (`L(Φ) = D(G) - A(Φ)`), its Rayleigh quadratic form, extremal
eigenvalues `minLapEigenvalue` and `maxLapEigenvalue`, connected balance characterization, and
signless Laplacian spectral radius dominance.

## Main declarations

- **Implicit-edge evaluation and subgraph operations (`SimpleGraph.UnitGain`)**:
  `SimpleGraph.UnitGain.ofAdj`, `SimpleGraph.UnitGain.ofAdj_symm`,
  `SimpleGraph.UnitGain.coe_ofAdj_symm`, `SimpleGraph.UnitGain.switch_ofAdj`,
  `SimpleGraph.UnitGain.restrict`, `SimpleGraph.UnitGain.deleteEdges`,
  `SimpleGraph.UnitGain.induce`, `SimpleGraph.UnitGain.IsBalanced.restrict`,
  `SimpleGraph.UnitGain.IsBalanced.deleteEdges`, `SimpleGraph.UnitGain.IsBalanced.induce`,
  `SimpleGraph.UnitGain.IsBalanced.of_acyclic`.
- **Unweighted gain Laplacian, unitary switching, Rayleigh form, and extremal eigenvalues**:
  `SimpleGraph.UnitGain.adjMatrix_neg_one`, `SimpleGraph.UnitGain.lapMatrix`,
  `SimpleGraph.UnitGain.lapMatrix_eq_weightedLapMatrix_const_one`,
  `SimpleGraph.UnitGain.isHermitian_lapMatrix`, `SimpleGraph.UnitGain.lapMatrix_one`,
  `SimpleGraph.UnitGain.lapMatrix_neg_one`, `SimpleGraph.UnitGain.switchingUnitary`,
  `SimpleGraph.UnitGain.adjMatrix_switch_switchingUnitary`,
  `SimpleGraph.UnitGain.lapMatrix_switch`,
  `SimpleGraph.UnitGain.dotProduct_star_lapMatrix_mulVec_eq`,
  `SimpleGraph.UnitGain.re_dotProduct_star_lapMatrix_mulVec`,
  `SimpleGraph.UnitGain.posSemidef_lapMatrix`,
  `SimpleGraph.UnitGain.lapMatrix_mulVec_eq_zero_iff`,
  `SimpleGraph.UnitGain.minLapEigenvalue`, `SimpleGraph.UnitGain.maxLapEigenvalue`,
  `SimpleGraph.UnitGain.minLapEigenvalue_mul_le_rayleigh`,
  `SimpleGraph.UnitGain.rayleigh_le_maxLapEigenvalue_mul`,
  `SimpleGraph.UnitGain.IsSwitchingEquiv.minLapEigenvalue_eq`,
  `SimpleGraph.UnitGain.IsSwitchingEquiv.maxLapEigenvalue_eq`,
  `SimpleGraph.UnitGain.IsBalanced.minLapEigenvalue_eq_zero`,
  `SimpleGraph.UnitGain.Connected.minLapEigenvalue_eq_zero_iff`,
  `SimpleGraph.UnitGain.maxLapEigenvalue_le_signlessLapSpectralRadius`,
  `SimpleGraph.UnitGain.maxLapEigenvalue_neg_one`,
  `SimpleGraph.UnitGain.Connected.maxLapEigenvalue_eq_signlessLapSpectralRadius_iff`,
  `SimpleGraph.UnitGain.Connected.maxLapEigenvalue_eq_signlessLapSpectralRadius_iff_isAntiBalanced`.
- **Concrete $K_3$ witnesses**:
  `SimpleGraph.UnitGain.completeGraph_fin_three_one_minLapEigenvalue_eq_zero`,
  `SimpleGraph.UnitGain.completeGraph_fin_three_switched_one_minLapEigenvalue_eq_zero`,
  `SimpleGraph.UnitGain.completeGraph_fin_three_neg_one_minLapEigenvalue_pos`,
  `SimpleGraph.UnitGain.completeGraph_fin_three_maxLapEigenvalue_lt_four`,
  `SimpleGraph.UnitGain.completeGraph_fin_three_maxLapEigenvalue_neg_one`.

## References

* M. Rajesh Kannan, Navish Kumar, Shivaramakrishna Pragada, *Bounds for the extremal eigenvalues
  of gain Laplacian matrices*, arXiv:2102.07560 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder Matrix BigOperators

namespace SimpleGraph

namespace UnitGain

/-! ### 1. Subgraph Restrictions, Edge Deletions, and Induced Subgraphs -/

section Subgraphs

variable {V : Type*} {G : SimpleGraph V}

/-- Evaluate a unit gain `φ` on an adjacent ordered pair `h : G.Adj u v` with implicit endpoints. -/
abbrev ofAdj (φ : G.UnitGain) {u v : V} (h : G.Adj u v) : Circle := φ.toFun u v h

/-- Reversing an adjacency inverts `ofAdj`. -/
theorem ofAdj_symm (φ : G.UnitGain) {u v : V} (h : G.Adj u v) :
    φ.ofAdj h.symm = (φ.ofAdj h)⁻¹ := φ.apply_symm h

/-- Complex-conjugation identity for `ofAdj` on a reversed edge. -/
theorem coe_ofAdj_symm (φ : G.UnitGain) {u v : V} (h : G.Adj u v) :
    ((φ.ofAdj h.symm : Circle) : ℂ) = star ((φ.ofAdj h : Circle) : ℂ) := by
  rw [ofAdj, φ.coe_apply_symm h, Complex.star_def]

/-- Edge evaluation of a switched unit gain. -/
theorem switch_ofAdj (φ : G.UnitGain) (ζ : V → Circle) {u v : V} (h : G.Adj u v) :
    (φ.switch ζ).ofAdj h = (ζ u)⁻¹ * φ.ofAdj h * ζ v := φ.switch_apply ζ h

/-- Restrict a unit gain along a spanning subgraph inclusion `H ≤ G`. -/
noncomputable def restrict {H : SimpleGraph V} (hHG : H ≤ G) (φ : G.UnitGain) : H.UnitGain :=
  φ.pullback (Hom.ofLE hHG)

/-- Definitional unfolding of `SimpleGraph.UnitGain.restrict`. -/
theorem restrict_def {H : SimpleGraph V} (hHG : H ≤ G) (φ : G.UnitGain) :
    φ.restrict hHG = φ.pullback (Hom.ofLE hHG) := rfl

/-- Edge evaluation of a restricted unit gain. -/
@[simp, grind =] theorem restrict_apply {H : SimpleGraph V} (hHG : H ≤ G) (φ : G.UnitGain)
    {u v : V} (h : H.Adj u v) : (φ.restrict hHG).toFun u v h = φ.toFun u v (hHG h) := rfl

/-- Balance is inherited by spanning subgraphs. -/
theorem IsBalanced.restrict {H : SimpleGraph V} (hHG : H ≤ G) {φ : G.UnitGain}
    (h : φ.IsBalanced) : (φ.restrict hHG).IsBalanced :=
  h.pullback (Hom.ofLE hHG)

/-- Restrict a unit gain after deleting a set of edges `S`. -/
noncomputable def deleteEdges (S : Set (Sym2 V)) (φ : G.UnitGain) :
    (G.deleteEdges S).UnitGain :=
  φ.restrict (G.deleteEdges_le S)

/-- Definitional unfolding of `SimpleGraph.UnitGain.deleteEdges`. -/
theorem deleteEdges_def (S : Set (Sym2 V)) (φ : G.UnitGain) :
    φ.deleteEdges S = φ.restrict (G.deleteEdges_le S) := rfl

/-- Edge evaluation of an edge-deleted unit gain. -/
@[simp, grind =] theorem deleteEdges_apply (S : Set (Sym2 V)) (φ : G.UnitGain) {u v : V}
    (h : (G.deleteEdges S).Adj u v) :
    (φ.deleteEdges S).toFun u v h = φ.toFun u v (G.deleteEdges_le S h) := rfl

/-- Balance is preserved under edge deletion. -/
theorem IsBalanced.deleteEdges (S : Set (Sym2 V)) {φ : G.UnitGain} (h : φ.IsBalanced) :
    (φ.deleteEdges S).IsBalanced :=
  h.restrict (G.deleteEdges_le S)

/-- Restrict a unit gain to the induced subgraph `G.induce s` on a vertex subset `s : Set V`. -/
noncomputable def induce (s : Set V) (φ : G.UnitGain) : (G.induce s).UnitGain :=
  φ.pullback (Embedding.induce s).toHom

/-- Definitional unfolding of `SimpleGraph.UnitGain.induce`. -/
theorem induce_def (s : Set V) (φ : G.UnitGain) :
    φ.induce s = φ.pullback (Embedding.induce s).toHom := rfl

/-- Edge evaluation of a vertex-induced unit gain. -/
@[simp, grind =] theorem induce_apply (s : Set V) (φ : G.UnitGain) {u v : s}
    (h : (G.induce s).Adj u v) : (φ.induce s).toFun u v h = φ.toFun u v h := rfl

/-- Balance is inherited by vertex-induced subgraphs. -/
theorem IsBalanced.induce (s : Set V) {φ : G.UnitGain} (h : φ.IsBalanced) :
    (φ.induce s).IsBalanced :=
  h.pullback (Embedding.induce s).toHom

/-- Every unit gain on an acyclic graph is balanced. -/
theorem IsBalanced.of_acyclic (hG : ∀ ⦃v : V⦄ (c : G.Walk v v), ¬ c.IsCycle)
    (φ : G.UnitGain) : φ.IsBalanced := fun _ c hc ↦ absurd hc (hG c)

end Subgraphs

/-! ### 2. Gain Laplacian Matrix, Quadratic Form, and Extreme Eigenvalues -/

section AdjNegOne

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The gain adjacency matrix of the all-`(-1)` gain equals the negation of `G.adjMatrix ℂ`. -/
theorem adjMatrix_neg_one : (-1 : G.UnitGain).adjMatrix = -(G.adjMatrix ℂ) := by
  rw [adjMatrix_neg, adjMatrix_one]

end AdjNegOne

section MatricesAndSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem star_circle_coe (z : Circle) : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := by
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj]

/-- Complex gain Laplacian matrix `L(Φ) = D(G) - A(Φ)`. -/
noncomputable def lapMatrix (φ : G.UnitGain) : Matrix V V ℂ := G.degMatrix ℂ - φ.adjMatrix

/-- Definitional unfolding of `SimpleGraph.UnitGain.lapMatrix`. -/
theorem lapMatrix_def (φ : G.UnitGain) : φ.lapMatrix = G.degMatrix ℂ - φ.adjMatrix := rfl

/-- The unweighted gain Laplacian coincides with `weightedLapMatrix` at constant edge weight `1`.
-/
theorem lapMatrix_eq_weightedLapMatrix_const_one (φ : G.UnitGain) :
    φ.lapMatrix = φ.weightedLapMatrix (fun _ ↦ 1) := by
  rw [lapMatrix_def, weightedLapMatrix_def, weightedDegMatrix_const_one,
    weightedAdjMatrix_const_one]

@[simp, grind =] theorem lapMatrix_apply_eq (φ : G.UnitGain) (v : V) :
    φ.lapMatrix v v = (G.degree v : ℂ) := by simp [lapMatrix_def, SimpleGraph.degMatrix]

@[simp, grind =] theorem lapMatrix_apply_ne (φ : G.UnitGain) {u v : V} (hne : u ≠ v) :
    φ.lapMatrix u v = if h : G.Adj u v then -((φ.ofAdj h : Circle) : ℂ) else 0 := by
  by_cases h : G.Adj u v <;> simp [lapMatrix_def, SimpleGraph.degMatrix, hne, h]

/-- The gain Laplacian matrix `φ.lapMatrix` is Hermitian. -/
theorem isHermitian_lapMatrix (φ : G.UnitGain) : φ.lapMatrix.IsHermitian :=
  (G.isHermitian_degMatrix ℂ).sub φ.isHermitian_adjMatrix

/-- The gain Laplacian of the trivial gain `1` equals the combinatorial Laplacian
`G.lapMatrix ℂ`. -/
@[simp] theorem lapMatrix_one : (1 : G.UnitGain).lapMatrix = G.lapMatrix ℂ := by
  simp [lapMatrix_def, SimpleGraph.lapMatrix]

/-- The gain Laplacian of the all-`(-1)` gain equals the signless Laplacian
`G.signlessLapMatrix ℂ`. -/
@[simp] theorem lapMatrix_neg_one : (-1 : G.UnitGain).lapMatrix = G.signlessLapMatrix ℂ := by
  simp [lapMatrix_def, signlessLapMatrix_def, sub_neg_eq_add]

/-- Diagonal unitary matrix associated to a vertex potential `ζ : V → Circle`. -/
noncomputable def switchingUnitary (ζ : V → Circle) : Matrix.unitaryGroup V ℂ :=
  ⟨Matrix.diagonal fun v ↦ (ζ v : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext u v
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    by_cases h : u = v
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
      rw [star_circle_coe, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    · simp [h]⟩

/-- Switching by `ζ` conjugates `φ.adjMatrix` by `switchingUnitary ζ`. -/
theorem adjMatrix_switch_switchingUnitary (φ : G.UnitGain) (ζ : V → Circle) :
    (φ.switch ζ).adjMatrix =
      (star (switchingUnitary ζ : Matrix V V ℂ)) * φ.adjMatrix *
        (switchingUnitary ζ : Matrix V V ℂ) :=
  φ.adjMatrix_switch ζ

/-- Switching by `ζ` conjugates `φ.lapMatrix` by the diagonal unitary `switchingUnitary ζ`. -/
theorem lapMatrix_switch (φ : G.UnitGain) (ζ : V → Circle) :
    (φ.switch ζ).lapMatrix =
      (star (switchingUnitary ζ : Matrix V V ℂ)) * φ.lapMatrix *
        (switchingUnitary ζ : Matrix V V ℂ) := by
  rw [lapMatrix_eq_weightedLapMatrix_const_one, lapMatrix_eq_weightedLapMatrix_const_one]
  exact φ.weightedLapMatrix_switch (fun _ ↦ 1) ζ

/-- Row evaluation of `φ.lapMatrix *ᵥ x`. -/
theorem lapMatrix_mulVec_apply (φ : G.UnitGain) (x : V → ℂ) (u : V) :
    (φ.lapMatrix *ᵥ x) u =
      (G.degree u : ℂ) * x u -
        ∑ v : V, if h : G.Adj u v then (φ.ofAdj h : ℂ) * x v else 0 := by
  rw [lapMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, SimpleGraph.degMatrix_mulVec_apply]
  congr 1
  simp [Matrix.mulVec, dotProduct, ofAdj]

/-- Exact Rayleigh quadratic-form sum-of-squares identity for `φ.lapMatrix`. -/
theorem dotProduct_star_lapMatrix_mulVec_eq (φ : G.UnitGain) (x : V → ℂ) :
    star x ⬝ᵥ (φ.lapMatrix *ᵥ x) =
      (((∑ u : V, ∑ v : V,
          if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) / 2 : ℝ) : ℂ) := by
  have hdeg := G.degree_eq_sum_if_adj (R := ℂ)
  have hsq_exp : ∀ (u v : V) (h : G.Adj u v),
      (‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 : ℂ) =
        star (x u) * x u + star (x v) * x v -
          star (x u) * ((φ.ofAdj h : ℂ) * x v) -
          star ((φ.ofAdj h : ℂ) * x v) * x u := fun u v h ↦ by
    have hnsq : (‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 : ℂ) =
        star (x u - (φ.ofAdj h : ℂ) * x v) * (x u - (φ.ofAdj h : ℂ) * x v) := by
      rw [Complex.star_def, Complex.conj_mul']
    have hphi : star ((φ.ofAdj h : Circle) : ℂ) * (φ.ofAdj h : ℂ) = 1 := by
      rw [star_circle_coe, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    rw [hnsq]
    simp only [star_sub, star_mul]
    linear_combination (star (x v) * x v) * hphi
  have hsym1 : (∑ u : V, ∑ v : V, if G.Adj u v then star (x v) * x v else (0 : ℂ)) =
      ∑ u : V, (G.degree u : ℂ) * (star (x u) * x u) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hdeg v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [if_congr (G.adj_comm u v) rfl rfl]
    split_ifs <;> ring
  have hsym2 : (∑ u : V, ∑ v : V, if G.Adj u v then star (x u) * x u else (0 : ℂ)) =
      ∑ u : V, (G.degree u : ℂ) * (star (x u) * x u) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [hdeg u, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  have hsym3 : (∑ u : V, ∑ v : V,
      if h : G.Adj u v then star ((φ.ofAdj h : ℂ) * x v) * x u else (0 : ℂ)) =
      ∑ u : V, ∑ v : V,
        if h : G.Adj u v then star (x u) * ((φ.ofAdj h : ℂ) * x v) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : G.Adj u v
    · simp only [h, h.symm, ↓reduceDIte, star_mul, ← coe_ofAdj_symm φ h]; ring
    · have h' : ¬ G.Adj v u := fun hadj ↦ h hadj.symm
      simp only [h, h', ↓reduceDIte]
  have hdot : 2 * (star x ⬝ᵥ (φ.lapMatrix *ᵥ x)) =
      ∑ u : V, ∑ v : V,
        if h : G.Adj u v then (‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 : ℂ) else 0 := by
    have hsum_add : ∀ f g : V → V → ℂ,
        (∑ u : V, ∑ v : V, f u v) + (∑ u : V, ∑ v : V, g u v) =
          ∑ u : V, ∑ v : V, (f u v + g u v) := fun f g ↦ by
      simp only [Finset.sum_add_distrib]
    have hsum_sub : ∀ f g : V → V → ℂ,
        (∑ u : V, ∑ v : V, f u v) - (∑ u : V, ∑ v : V, g u v) =
          ∑ u : V, ∑ v : V, (f u v - g u v) := fun f g ↦ by
      simp only [Finset.sum_sub_distrib]
    have hsplit : (∑ u : V, ∑ v : V,
          if h : G.Adj u v then (‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 : ℂ) else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then star (x u) * x u else 0) +
        (∑ u : V, ∑ v : V, if G.Adj u v then star (x v) * x v else 0) -
        (∑ u : V, ∑ v : V,
          if h : G.Adj u v then star (x u) * ((φ.ofAdj h : ℂ) * x v) else 0) -
        (∑ u : V, ∑ v : V,
          if h : G.Adj u v then star ((φ.ofAdj h : ℂ) * x v) * x u else 0) := by
      rw [hsum_add, hsum_sub, hsum_sub]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h : G.Adj u v
      · simp only [h, ↓reduceDIte, ↓reduceIte, hsq_exp u v h]
      · simp [h]
    rw [hsplit, hsym1, hsym2, hsym3, dotProduct]
    simp_rw [Pi.star_apply, lapMatrix_mulVec_apply, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    have hm1 : (∑ u : V, star (x u) * ((G.degree u : ℂ) * x u)) =
        ∑ u : V, (G.degree u : ℂ) * (star (x u) * x u) :=
      Finset.sum_congr rfl fun u _ ↦ by ring
    have hm2 : (∑ u : V, ∑ v : V,
        star (x u) * if h : G.Adj u v then (φ.ofAdj h : ℂ) * x v else 0) =
        ∑ u : V, ∑ v : V,
          if h : G.Adj u v then star (x u) * ((φ.ofAdj h : ℂ) * x v) else 0 :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    rw [hm1, hm2]; ring
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, eq_div_iff (by norm_num), mul_comm, hdot,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : G.Adj u v
  · simp [h, Complex.ofReal_pow]
  · simp [h]

/-- Real part of the Laplacian Rayleigh quadratic form `star x ⬝ᵥ (φ.lapMatrix *ᵥ x)`. -/
theorem re_dotProduct_star_lapMatrix_mulVec (φ : G.UnitGain) (x : V → ℂ) :
    (star x ⬝ᵥ (φ.lapMatrix *ᵥ x)).re =
      (∑ u : V, ∑ v : V, if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) / 2 := by
  rw [dotProduct_star_lapMatrix_mulVec_eq, Complex.ofReal_re]

/-- The gain Laplacian `φ.lapMatrix` is positive semidefinite. -/
theorem posSemidef_lapMatrix (φ : G.UnitGain) : φ.lapMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg φ.isHermitian_lapMatrix fun x ↦ ?_
  rw [dotProduct_star_lapMatrix_mulVec_eq, Complex.nonneg_iff]
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity) (by norm_num), (Complex.ofReal_im _).symm⟩

/-- Kernel characterization: `φ.lapMatrix *ᵥ x = 0` iff `x u = φ(u, v) x v` across every
adjacent pair `u ~ v`. -/
theorem lapMatrix_mulVec_eq_zero_iff (φ : G.UnitGain) (x : V → ℂ) :
    φ.lapMatrix *ᵥ x = 0 ↔ ∀ {u v : V} (h : G.Adj u v), x u = (φ.ofAdj h : ℂ) * x v := by
  rw [lapMatrix_eq_weightedLapMatrix_const_one, ← Matrix.mulVecLin_apply, ← LinearMap.mem_ker,
    φ.mem_ker_weightedLapMatrix_iff (fun _ _ ↦ zero_lt_one)]

/-- The smallest eigenvalue `λ₁(Φ)` of `φ.lapMatrix`, guarded to `0` on empty vertex types. -/
noncomputable def minLapEigenvalue (φ : G.UnitGain) : ℝ :=
  if h : 0 < Fintype.card V then
    φ.isHermitian_lapMatrix.eigenvaluesInc ⟨0, h⟩
  else 0

/-- The largest eigenvalue `λₙ(Φ)` of `φ.lapMatrix`, guarded to `0` on empty vertex types. -/
noncomputable def maxLapEigenvalue (φ : G.UnitGain) : ℝ :=
  if h : 0 < Fintype.card V then
    φ.isHermitian_lapMatrix.eigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt h Nat.one_pos⟩
  else 0

/-- Evaluative formula for `minLapEigenvalue` on nonempty vertex types. -/
theorem minLapEigenvalue_def [Nonempty V] (φ : G.UnitGain) :
    φ.minLapEigenvalue = φ.isHermitian_lapMatrix.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
  simp [minLapEigenvalue, Fintype.card_pos]

/-- Evaluative formula for `maxLapEigenvalue` on nonempty vertex types. -/
theorem maxLapEigenvalue_def [Nonempty V] (φ : G.UnitGain) :
    φ.maxLapEigenvalue =
      φ.isHermitian_lapMatrix.eigenvaluesInc
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  simp [maxLapEigenvalue, Fintype.card_pos]

@[simp] theorem minLapEigenvalue_isEmpty [IsEmpty V] (φ : G.UnitGain) :
    φ.minLapEigenvalue = 0 := by
  simp [minLapEigenvalue]

@[simp] theorem maxLapEigenvalue_isEmpty [IsEmpty V] (φ : G.UnitGain) :
    φ.maxLapEigenvalue = 0 := by
  simp [maxLapEigenvalue]

private lemma minLapEigenvalue_le_eigenvalues (φ : G.UnitGain) [Nonempty V] (i : V) :
    φ.minLapEigenvalue ≤ φ.isHermitian_lapMatrix.eigenvalues i := by
  rw [minLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  change φ.isHermitian_lapMatrix.eigenvalues₀
      (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev ≤
    φ.isHermitian_lapMatrix.eigenvalues₀ (e.symm i)
  refine φ.isHermitian_lapMatrix.eigenvalues₀_antitone ?_
  rw [Fin.le_def]; simp only [Fin.val_rev]; omega

private lemma eigenvalues_le_maxLapEigenvalue (φ : G.UnitGain) [Nonempty V] (i : V) :
    φ.isHermitian_lapMatrix.eigenvalues i ≤ φ.maxLapEigenvalue := by
  rw [maxLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  change φ.isHermitian_lapMatrix.eigenvalues₀ (e.symm i) ≤
    φ.isHermitian_lapMatrix.eigenvalues₀
      (⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : Fin (Fintype.card V)).rev
  refine φ.isHermitian_lapMatrix.eigenvalues₀_antitone ?_
  rw [Fin.le_def]; simp only [Fin.val_rev]; omega

private lemma exists_eigenvector_minLapEigenvalue (φ : G.UnitGain) [Nonempty V] :
    ∃ x : V → ℂ, (∑ v : V, ‖x v‖ ^ 2 = 1) ∧ φ.lapMatrix *ᵥ x = φ.minLapEigenvalue • x := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let idx : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let k := e idx
  have heig : φ.isHermitian_lapMatrix.eigenvalues k = φ.minLapEigenvalue := by
    rw [minLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
    change φ.isHermitian_lapMatrix.eigenvalues₀ (e.symm k) =
      φ.isHermitian_lapMatrix.eigenvalues₀ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev
    congr 1; rw [Equiv.symm_apply_apply]; ext; simp [idx, Fin.rev]
  refine ⟨⇑(φ.isHermitian_lapMatrix.eigenvectorBasis k), ?_, ?_⟩
  · have h1 := congrArg (· ^ 2) (φ.isHermitian_lapMatrix.eigenvectorBasis.norm_eq_one k)
    rwa [EuclideanSpace.norm_sq_eq, one_pow] at h1
  · rw [← heig]; exact φ.isHermitian_lapMatrix.mulVec_eigenvectorBasis k

private lemma exists_eigenvector_maxLapEigenvalue (φ : G.UnitGain) [Nonempty V] :
    ∃ x : V → ℂ, (∑ v : V, ‖x v‖ ^ 2 = 1) ∧ φ.lapMatrix *ᵥ x = φ.maxLapEigenvalue • x := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let idx : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let k := e idx
  have heig : φ.isHermitian_lapMatrix.eigenvalues k = φ.maxLapEigenvalue := by
    rw [maxLapEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
    change φ.isHermitian_lapMatrix.eigenvalues₀ (e.symm k) =
      φ.isHermitian_lapMatrix.eigenvalues₀
        (⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ : Fin (Fintype.card V)).rev
    congr 1; rw [Equiv.symm_apply_apply]; ext; simp only [idx, Fin.rev, Fin.val_mk]; omega
  refine ⟨⇑(φ.isHermitian_lapMatrix.eigenvectorBasis k), ?_, ?_⟩
  · have h1 := congrArg (· ^ 2) (φ.isHermitian_lapMatrix.eigenvectorBasis.norm_eq_one k)
    rwa [EuclideanSpace.norm_sq_eq, one_pow] at h1
  · rw [← heig]; exact φ.isHermitian_lapMatrix.mulVec_eigenvectorBasis k

/-- Nonnegativity of `φ.minLapEigenvalue`. -/
theorem minLapEigenvalue_nonneg (φ : G.UnitGain) : 0 ≤ φ.minLapEigenvalue := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [minLapEigenvalue_def]; exact φ.posSemidef_lapMatrix.eigenvaluesInc_nonneg _

/-- Ordering between the least and largest gain Laplacian eigenvalues. -/
theorem minLapEigenvalue_le_maxLapEigenvalue (φ : G.UnitGain) :
    φ.minLapEigenvalue ≤ φ.maxLapEigenvalue := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [minLapEigenvalue_def, maxLapEigenvalue_def]
    exact φ.isHermitian_lapMatrix.eigenvaluesInc_mono (Fin.zero_le _)

/-- Nonnegativity of `φ.maxLapEigenvalue`. -/
theorem maxLapEigenvalue_nonneg (φ : G.UnitGain) : 0 ≤ φ.maxLapEigenvalue :=
  φ.minLapEigenvalue_nonneg.trans φ.minLapEigenvalue_le_maxLapEigenvalue

private lemma spectral_quad_expansion (φ : G.UnitGain) (x : V → ℂ) :
    let U : Matrix V V ℂ := φ.isHermitian_lapMatrix.eigenvectorUnitary
    let y : V → ℂ := (star U) *ᵥ x
    (∑ v : V, ‖x v‖ ^ 2 = ∑ i : V, ‖y i‖ ^ 2) ∧
      (star x ⬝ᵥ (φ.lapMatrix *ᵥ x)).re =
        ∑ i : V, φ.isHermitian_lapMatrix.eigenvalues i * ‖y i‖ ^ 2 := by
  intro U y
  have hU1 : U * star U = 1 :=
    Unitary.coe_mul_star_self φ.isHermitian_lapMatrix.eigenvectorUnitary
  have hUH : (star U)ᴴ = U := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hy_norm : star y ⬝ᵥ y = star x ⬝ᵥ x := by
    calc
      star y ⬝ᵥ y = (star x ᵥ* (star U)ᴴ) ⬝ᵥ ((star U) *ᵥ x) := by
        simp only [y, Matrix.star_mulVec]
      _ = (star x ᵥ* U) ⬝ᵥ ((star U) *ᵥ x) := by rw [hUH]
      _ = star x ⬝ᵥ (U *ᵥ ((star U) *ᵥ x)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star x ⬝ᵥ x := by rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
  have hnorm_sum : ∀ z : V → ℂ, (star z ⬝ᵥ z).re = ∑ v : V, ‖z v‖ ^ 2 := fun z ↦ by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  refine ⟨by rw [← hnorm_sum x, ← hnorm_sum y, hy_norm], ?_⟩
  have hspec := φ.isHermitian_lapMatrix.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstar : star y = star x ᵥ* U := by simp only [y, Matrix.star_mulVec, hUH]
  have hquad : star x ⬝ᵥ (φ.lapMatrix *ᵥ x) =
      star y ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ φ.isHermitian_lapMatrix.eigenvalues) *ᵥ y) := by
    conv_lhs => rw [hspec]
    change star x ⬝ᵥ ((U * Matrix.diagonal (RCLike.ofReal ∘ φ.isHermitian_lapMatrix.eigenvalues) *
      star U) *ᵥ x) = _
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← hstar]
  rw [hquad]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Function.comp_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (star (y i) * ((φ.isHermitian_lapMatrix.eigenvalues i : ℂ) * y i)).re = _
  rw [show star (y i) * ((φ.isHermitian_lapMatrix.eigenvalues i : ℂ) * y i) =
    (φ.isHermitian_lapMatrix.eigenvalues i : ℂ) * (star (y i) * y i) by ring,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- Rayleigh lower bound for `λ₁(Φ)` without division. -/
theorem minLapEigenvalue_mul_le_rayleigh (φ : G.UnitGain) (x : V → ℂ) :
    φ.minLapEigenvalue * ∑ v : V, ‖x v‖ ^ 2 ≤
      (∑ u : V, ∑ v : V, if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) / 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [← re_dotProduct_star_lapMatrix_mulVec]
    obtain ⟨hn, hq⟩ := φ.spectral_quad_expansion x
    rw [hn, hq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (φ.minLapEigenvalue_le_eigenvalues i) (sq_nonneg _)

/-- Rayleigh upper bound for `λₙ(Φ)` without division. -/
theorem rayleigh_le_maxLapEigenvalue_mul (φ : G.UnitGain) (x : V → ℂ) :
    (∑ u : V, ∑ v : V, if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) / 2 ≤
      φ.maxLapEigenvalue * ∑ v : V, ‖x v‖ ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [← re_dotProduct_star_lapMatrix_mulVec]
    obtain ⟨hn, hq⟩ := φ.spectral_quad_expansion x
    rw [hn, hq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (φ.eigenvalues_le_maxLapEigenvalue i) (sq_nonneg _)

/-- Switching equivalence preserves `minLapEigenvalue`. -/
theorem IsSwitchingEquiv.minLapEigenvalue_eq {φ₁ φ₂ : G.UnitGain} (h : φ₁.IsSwitchingEquiv φ₂) :
    φ₁.minLapEigenvalue = φ₂.minLapEigenvalue := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rcases h with ⟨ζ, rfl⟩
    rw [minLapEigenvalue_def, minLapEigenvalue_def]
    have heq := φ₁.isHermitian_lapMatrix.eigenvaluesInc_conjTranspose_mul_mul_of_unitary
      (Matrix.UnitaryGroup.star_mul_self (switchingUnitary ζ)) ⟨0, Fintype.card_pos⟩
    rw [Matrix.IsHermitian.eigenvaluesInc_congr (φ₁.lapMatrix_switch ζ).symm _
      (φ₁.switch ζ).isHermitian_lapMatrix] at heq
    exact heq.symm

/-- Switching equivalence preserves `maxLapEigenvalue`. -/
theorem IsSwitchingEquiv.maxLapEigenvalue_eq {φ₁ φ₂ : G.UnitGain} (h : φ₁.IsSwitchingEquiv φ₂) :
    φ₁.maxLapEigenvalue = φ₂.maxLapEigenvalue := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rcases h with ⟨ζ, rfl⟩
    rw [maxLapEigenvalue_def, maxLapEigenvalue_def]
    have heq := φ₁.isHermitian_lapMatrix.eigenvaluesInc_conjTranspose_mul_mul_of_unitary
      (Matrix.UnitaryGroup.star_mul_self (switchingUnitary ζ))
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    rw [Matrix.IsHermitian.eigenvaluesInc_congr (φ₁.lapMatrix_switch ζ).symm _
      (φ₁.switch ζ).isHermitian_lapMatrix] at heq
    exact heq.symm

/-- Every balanced unit gain graph has least Laplacian eigenvalue `0`. -/
theorem IsBalanced.minLapEigenvalue_eq_zero (φ : G.UnitGain) (hbal : φ.IsBalanced) :
    φ.minLapEigenvalue = 0 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · refine le_antisymm ?_ φ.minLapEigenvalue_nonneg
    obtain ⟨ζ, hζ⟩ := (φ.isBalanced_iff_exists_potential).mp hbal
    have hle := φ.minLapEigenvalue_mul_le_rayleigh (fun v ↦ (ζ v : ℂ))
    have hsum_zero : (∑ u : V, ∑ v : V,
        if h : G.Adj u v then ‖(ζ u : ℂ) - (φ.ofAdj h : ℂ) * (ζ v : ℂ)‖ ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with h
      · rw [ofAdj, hζ u v h, Circle.coe_mul, Circle.coe_inv]
        simp only [mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero (ζ v)), mul_one, sub_self,
          norm_zero]
        norm_num
      · rfl
    rw [hsum_zero, zero_div, show ∑ v : V, ‖(ζ v : ℂ)‖ ^ 2 = (Fintype.card V : ℝ) by simp] at hle
    exact nonpos_of_mul_nonpos_left hle (Nat.cast_pos.mpr Fintype.card_pos)

private noncomputable def circleOfNeZero (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, by
    change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr hz)]⟩

/-- On a connected graph, `λ₁(Φ) = 0` characterizes balancedness (and switching equivalence to `1`).
-/
theorem Connected.minLapEigenvalue_eq_zero_iff (hG : G.Connected) (φ : G.UnitGain) :
    φ.minLapEigenvalue = 0 ↔ φ.IsBalanced := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun h0 ↦ ?_, fun hbal ↦ hbal.minLapEigenvalue_eq_zero⟩
  obtain ⟨x, hx1, hx_eig⟩ := φ.exists_eigenvector_minLapEigenvalue
  rw [h0, zero_smul] at hx_eig
  have hx_ne : x ≠ 0 := fun h0' ↦ by simp [h0'] at hx1
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
  dsimp at hv₀
  have hrel : ∀ {u v : V} (h : G.Adj u v), x u = (φ.ofAdj h : ℂ) * x v :=
    (φ.lapMatrix_mulVec_eq_zero_iff x).mp hx_eig
  have hnorm_eq : ∀ {u v : V}, G.Adj u v → ‖x u‖ = ‖x v‖ := fun huv ↦ by
    rw [hrel huv, norm_mul, Circle.norm_coe, one_mul]
  have hwalk : ∀ {a b : V}, G.Walk a b → ‖x a‖ = ‖x b‖ := fun w ↦ by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hnorm_eq h).trans ih
  have hconst : ∀ v : V, ‖x v‖ = ‖x v₀‖ := fun v ↦ by
    obtain ⟨w⟩ := hG.preconnected v v₀
    exact hwalk w
  have hx_ne_all : ∀ v : V, x v ≠ 0 := fun v hv ↦ by
    have hc := hconst v
    rw [hv, norm_zero] at hc
    exact hv₀ (norm_eq_zero.mp hc.symm)
  rw [φ.isBalanced_iff_exists_potential]
  refine ⟨fun v ↦ circleOfNeZero (x v) (hx_ne_all v), fun u v huv ↦ ?_⟩
  apply Circle.ext
  change (φ.ofAdj huv : ℂ) = (x u / ‖x u‖) * (x v / ‖x v‖)⁻¹
  rw [hnorm_eq huv, hrel huv]
  have hnv : ((‖x v‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hx_ne_all v))
  have hxv : x v ≠ 0 := hx_ne_all v
  field_simp [hnv, hxv]

/-- Signless Laplacian upper bound: `λₙ(Φ) ≤ q(G)` for every unit gain graph `(G, φ)`. -/
theorem maxLapEigenvalue_le_signlessLapSpectralRadius (φ : G.UnitGain) :
    φ.maxLapEigenvalue ≤ G.signlessLapSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · obtain ⟨x, hx1, hx_eig⟩ := φ.exists_eigenvector_maxLapEigenvalue
    have hdot : (star x ⬝ᵥ (φ.lapMatrix *ᵥ x)).re = φ.maxLapEigenvalue := by
      rw [hx_eig, dotProduct_smul, Complex.real_smul]
      have h1 : star x ⬝ᵥ x = (1 : ℂ) := by
        have hsum : star x ⬝ᵥ x = ∑ v : V, ((‖x v‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_pow]
        rw [hsum, ← Complex.ofReal_sum, hx1, Complex.ofReal_one]
      rw [h1, mul_one, Complex.ofReal_re]
    rw [re_dotProduct_star_lapMatrix_mulVec] at hdot
    let y : V → ℝ := fun v ↦ ‖x v‖
    have hy1 : y ⬝ᵥ y = 1 := by simpa [dotProduct, y, sq] using hx1
    have htri : φ.maxLapEigenvalue ≤ y ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ y) := by
      rw [← hdot, G.dotProduct_signlessLapMatrix_mulVec]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ ↦
        Finset.sum_le_sum fun v _ ↦ ?_) (by positivity)
      split_ifs with h
      · exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans_eq (by rw [norm_mul, Circle.norm_coe, one_mul])) 2
      · exact le_rfl
    have hq := G.signlessLapSpectralRadius_dotProduct_mulVec_le y
    rw [hy1, mul_one] at hq
    exact htri.trans hq

/-- The all-`(-1)` unit gain attains the signless Laplacian spectral radius `q(G)`. -/
@[simp] theorem maxLapEigenvalue_neg_one :
    (-1 : G.UnitGain).maxLapEigenvalue = G.signlessLapSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · refine le_antisymm (-1 : G.UnitGain).maxLapEigenvalue_le_signlessLapSpectralRadius ?_
    obtain ⟨v, _, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
    have hray := (-1 : G.UnitGain).rayleigh_le_maxLapEigenvalue_mul (fun u ↦ (v u : ℂ))
    have hq : (∑ u : V, ∑ w : V,
        if h : G.Adj u w then
          ‖(v u : ℂ) - ((-1 : G.UnitGain).ofAdj h : ℂ) * (v w : ℂ)‖ ^ 2 else 0) / 2 =
        G.signlessLapSpectralRadius := by
      have heq : (∑ u : V, ∑ w : V,
          if h : G.Adj u w then
            ‖(v u : ℂ) - ((-1 : G.UnitGain).ofAdj h : ℂ) * (v w : ℂ)‖ ^ 2 else 0) / 2 =
          v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) := by
        rw [G.dotProduct_signlessLapMatrix_mulVec]
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs with h <;> simp [← Complex.ofReal_add, sq]
      rw [heq, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hx1 : ∑ u : V, ‖(v u : ℂ)‖ ^ 2 = 1 := by simpa [dotProduct, sq] using hv1
    rw [hq, hx1, mul_one] at hray
    exact hray

/-- Connected equality characterization for the signless Laplacian bound: for a connected graph,
`λₙ(Φ) = q(G)` if and only if `Φ` is switching equivalent to `(G, -1)`. -/
theorem Connected.maxLapEigenvalue_eq_signlessLapSpectralRadius_iff (hG : G.Connected)
    (φ : G.UnitGain) :
    φ.maxLapEigenvalue = G.signlessLapSpectralRadius ↔ φ.IsSwitchingEquiv (-1) := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun heq ↦ ?_, fun hsw ↦ by rw [hsw.maxLapEigenvalue_eq, maxLapEigenvalue_neg_one]⟩
  rcases subsingleton_or_nontrivial V with _ | _
  · refine ⟨1, ?_⟩
    ext u v h
    exact absurd h (fun hadj ↦ hadj.ne (Subsingleton.elim u v))
  · obtain ⟨x, hx1, hx_eig⟩ := φ.exists_eigenvector_maxLapEigenvalue
    have hdot_eq : (∑ u : V, ∑ v : V,
        if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) / 2 =
        G.signlessLapSpectralRadius := by
      have h1 : star x ⬝ᵥ x = (1 : ℂ) := by
        have hsum : star x ⬝ᵥ x = ∑ v : V, ((‖x v‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
            Complex.ofReal_pow]
        rw [hsum, ← Complex.ofReal_sum, hx1, Complex.ofReal_one]
      have hre := congrArg Complex.re
        (by rw [hx_eig, dotProduct_smul, Complex.real_smul, h1, mul_one] :
          star x ⬝ᵥ (φ.lapMatrix *ᵥ x) = (φ.maxLapEigenvalue : ℂ))
      rw [Complex.ofReal_re, re_dotProduct_star_lapMatrix_mulVec] at hre
      exact hre.trans heq
    let y : V → ℝ := fun v ↦ ‖x v‖
    have hy1 : y ⬝ᵥ y = 1 := by simpa [dotProduct, y, sq] using hx1
    have hle1 : (∑ u : V, ∑ v : V,
        if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) / 2 ≤
        y ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ y) := by
      rw [G.dotProduct_signlessLapMatrix_mulVec]
      refine div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_) (by positivity)
      split_ifs with h
      · exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans_eq (by rw [norm_mul, Circle.norm_coe, one_mul])) 2
      · exact le_rfl
    have hq_ray : y ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ y) =
        (G.isSymm_signlessLapMatrix ℝ).maxEigenvalue * (y ⬝ᵥ y) := by
      have hle2 := G.signlessLapSpectralRadius_dotProduct_mulVec_le y
      rw [hy1, mul_one] at hle2 ⊢
      rw [← G.signlessLapSpectralRadius_eq_maxEigenvalue]
      exact le_antisymm hle2 (hdot_eq ▸ hle1)
    have hQy_eig :=
      (G.isSymm_signlessLapMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct hq_ray
    rw [← G.signlessLapSpectralRadius_eq_maxEigenvalue] at hQy_eig
    have hterm_eq : ∀ u v : V,
        (if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) =
          if G.Adj u v then (y u + y v) ^ 2 else 0 := by
      have hsum2 : (∑ u : V, ∑ v : V,
            if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) =
          ∑ u : V, ∑ v : V, if G.Adj u v then (y u + y v) ^ 2 else 0 := by
        have hq' : y ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ y) = G.signlessLapSpectralRadius := by
          rw [hq_ray, hy1, mul_one, ← G.signlessLapSpectralRadius_eq_maxEigenvalue]
        rw [G.dotProduct_signlessLapMatrix_mulVec] at hq'
        exact (div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp (hdot_eq.trans hq'.symm)
      have hsub0 : ∑ u : V, ∑ v : V,
          ((if G.Adj u v then (y u + y v) ^ 2 else 0) -
           (if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0)) = 0 := by
        simp_rw [Finset.sum_sub_distrib, hsum2, sub_self]
      have hpt : ∀ u v : V,
          (if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) ≤
            if G.Adj u v then (y u + y v) ^ 2 else 0 := fun u v ↦ by
        split_ifs with h
        · exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans_eq (by rw [norm_mul, Circle.norm_coe, one_mul])) 2
        · exact le_rfl
      intro u v
      have hu := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        sub_nonneg.mpr (hpt a b)).mp hsub0 u (Finset.mem_univ u)
      have hv := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        sub_nonneg.mpr (hpt u b)).mp hu v (Finset.mem_univ v)
      exact (sub_eq_zero.mp hv).symm
    have hy_pos : ∀ v : V, 0 < y v := by
      have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy1
      obtain ⟨w₀, hw₀⟩ := Function.ne_iff.mp hy_ne
      dsimp at hw₀
      have hw₀_pos : 0 < y w₀ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw₀)
      have hadj_pos : ∀ {u v : V}, G.Adj u v → 0 < y v → 0 < y u := fun {u v} huv hvy ↦ by
        have hrow := congrFun hQy_eig u
        rw [G.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
        by_contra huy
        have huy0 : y u = 0 := le_antisymm (not_lt.mp huy) (norm_nonneg _)
        simp only [huy0, zero_add, mul_zero] at hrow
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (s := G.neighborFinset u) (f := y)
            fun z _ ↦ norm_nonneg (x z)).mp hrow v ((G.mem_neighborFinset u v).mpr huv)
        exact hvy.ne' h0
      have hwalk : ∀ {a b : V}, G.Walk a b → 0 < y b → 0 < y a := fun p ↦ by
        induction p with
        | nil => exact id
        | cons h _ ih => exact fun hb ↦ hadj_pos h (ih hb)
      intro v
      obtain ⟨p⟩ := hG.preconnected v w₀
      exact hwalk p hw₀_pos
    have hx_ne : ∀ v : V, x v ≠ 0 := fun v ↦ norm_ne_zero_iff.mp (hy_pos v).ne'
    refine ⟨fun v ↦ circleOfNeZero (x v) (hx_ne v), ?_⟩
    ext u v huv
    change (x u / ‖x u‖)⁻¹ * (φ.ofAdj huv : ℂ) * (x v / ‖x v‖) = (-1 : ℂ)
    have hnorm_sq := hterm_eq u v
    simp only [huv, ↓reduceDIte, ↓reduceIte] at hnorm_sq
    have hnorm_phi : ‖(φ.ofAdj huv : ℂ) * x v‖ ^ 2 = ‖x v‖ ^ 2 := by
      rw [norm_mul, Circle.norm_coe, one_mul]
    have hre_eq : -((star (x u) * ((φ.ofAdj huv : ℂ) * x v)).re) = y u * y v := by
      have hcs' : ‖x u - (φ.ofAdj huv : ℂ) * x v‖ ^ 2 =
          ‖x u‖ ^ 2 + ‖x v‖ ^ 2 -
            2 * (star (x u) * ((φ.ofAdj huv : ℂ) * x v)).re := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, hnorm_phi, Complex.star_def]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      have hyu : y u = ‖x u‖ := rfl
      have hyv : y v = ‖x v‖ := rfl
      rw [hcs', ← hyu, ← hyv] at hnorm_sq
      linarith [show (y u + y v) ^ 2 = y u ^ 2 + y v ^ 2 + 2 * (y u * y v) by ring]
    let w : ℂ := -((x u / ‖x u‖)⁻¹ * (φ.ofAdj huv : ℂ) * (x v / ‖x v‖))
    have hw_norm : ‖w‖ = 1 := by
      simp only [w, norm_neg, norm_mul, norm_inv, norm_div, Complex.norm_real, norm_norm,
        Circle.norm_coe]
      rw [div_self (hy_pos u).ne', div_self (hy_pos v).ne', inv_one, mul_one, mul_one]
    have hw_re : w.re = 1 := by
      have hdiv : (x u / (‖x u‖ : ℂ))⁻¹ = star (x u) / (‖x u‖ : ℂ) := by
        rw [inv_div]
        have hnsq : (‖x u‖ : ℂ) ^ 2 = x u * star (x u) := by
          rw [mul_comm, Complex.star_def, Complex.conj_mul']
        have hnu : (‖x u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy_pos u).ne'
        calc
          (‖x u‖ : ℂ) / x u = (‖x u‖ : ℂ) * star (x u) / (x u * star (x u)) := by
              rw [mul_div_mul_right _ _ (star_ne_zero.mpr (hx_ne u))]
          _ = (‖x u‖ : ℂ) * star (x u) / (‖x u‖ : ℂ) ^ 2 := by rw [← hnsq]
          _ = star (x u) / (‖x u‖ : ℂ) := by field_simp [hnu]
      have hw' : w = -(star (x u) * ((φ.ofAdj huv : ℂ) * x v)) / ((y u * y v : ℝ) : ℂ) := by
        simp only [w, hdiv, y]; push_cast; ring
      rw [hw', Complex.div_ofReal_re, Complex.neg_re, hre_eq,
        div_self (mul_pos (hy_pos u) (hy_pos v)).ne']
    have hw1 : w = 1 := Complex.ext hw_re <| by
      have hnsq : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw_norm, one_pow]
      rwa [Complex.normSq_apply, hw_re, one_mul, add_eq_left, mul_self_eq_zero] at hnsq
    exact neg_eq_iff_eq_neg.mp hw1

/-- Anti-balance characterization of signless Laplacian attainment on a connected graph. -/
theorem Connected.maxLapEigenvalue_eq_signlessLapSpectralRadius_iff_isAntiBalanced
    (hG : G.Connected) (φ : G.UnitGain) :
    φ.maxLapEigenvalue = G.signlessLapSpectralRadius ↔ φ.IsAntiBalanced :=
  (Connected.maxLapEigenvalue_eq_signlessLapSpectralRadius_iff hG φ).trans
    φ.isAntiBalanced_iff_isSwitchingEquiv_neg_one.symm

end MatricesAndSpectrum

/-! ### 3. Concrete Unit Gain Laplacian Witnesses on `K₃` -/

section Witnesses

/-- On `K₃ = ⊤` (`Fin 3`), the trivial unit gain `1` has least Laplacian eigenvalue `0`. -/
theorem completeGraph_fin_three_one_minLapEigenvalue_eq_zero :
    (1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).minLapEigenvalue = 0 :=
  IsBalanced.minLapEigenvalue_eq_zero _ isBalanced_one

/-- On `K₃ = ⊤` (`Fin 3`), switching the trivial unit gain `1` by `![1, 1, -1]` preserves
least Laplacian eigenvalue `0`. -/
theorem completeGraph_fin_three_switched_one_minLapEigenvalue_eq_zero :
    ((1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).switch ![1, 1, -1]).minLapEigenvalue = 0 := by
  rw [← IsSwitchingEquiv.minLapEigenvalue_eq ⟨![1, 1, -1], rfl⟩]
  exact completeGraph_fin_three_one_minLapEigenvalue_eq_zero

/-- On `K₃ = ⊤` (`Fin 3`), the all-`(-1)` unit gain has strictly positive least Laplacian
eigenvalue. -/
theorem completeGraph_fin_three_neg_one_minLapEigenvalue_pos :
    0 < (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).minLapEigenvalue := by
  refine lt_of_le_of_ne (minLapEigenvalue_nonneg _) fun h0 ↦ ?_
  have hbal := (Connected.minLapEigenvalue_eq_zero_iff SimpleGraph.connected_top
    (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain)).mp h0.symm
  exact SimpleGraph.not_isBalanced_neg_one_top_fin_three hbal

/-- On `K₃ = ⊤` (`Fin 3`), the trivial unit gain `1` has largest Laplacian eigenvalue strictly
less than `q(K₃) = 4`. -/
theorem completeGraph_fin_three_maxLapEigenvalue_lt_four :
    (1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).maxLapEigenvalue < 4 := by
  refine lt_of_le_of_ne
    ((maxLapEigenvalue_le_signlessLapSpectralRadius _).trans_eq
      signlessLapSpectralRadius_top_fin_three)
    fun heq ↦ ?_
  rw [← signlessLapSpectralRadius_top_fin_three,
    Connected.maxLapEigenvalue_eq_signlessLapSpectralRadius_iff SimpleGraph.connected_top] at heq
  exact SimpleGraph.not_isBalanced_neg_one_top_fin_three
    (heq.isBalanced_iff.mp isBalanced_one)

/-- On `K₃ = ⊤` (`Fin 3`), the all-`(-1)` unit gain attains `λₙ(K₃, -1) = q(K₃) = 4`. -/
theorem completeGraph_fin_three_maxLapEigenvalue_neg_one :
    (-1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).maxLapEigenvalue = 4 := by
  rw [maxLapEigenvalue_neg_one, signlessLapSpectralRadius_top_fin_three]

end Witnesses

end UnitGain

end SimpleGraph
