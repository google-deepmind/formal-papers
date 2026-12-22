module

public import PaperLib.InformationTheory.Coding.TannerGraph.BeliefPropagation
public import PaperLib.InformationTheory.Coding.TannerGraph.FourCycleFree
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Tactic.FinCases

/-!
# Neighborhoods, Biregularity, and Handshake Identities for Tanner Graphs

This module develops the neighborhood, degree, biregularity, and handshake theory of
`PaperLib.InformationTheory.tannerGraph H` for `H: Matrix C V R` over any type with zero,
proved under standard Lean axioms: variable and check neighborhoods
(`PaperLib.Matrix.tannerVarNeighbors`, `PaperLib.Matrix.tannerChkNeighbors`), identifications
with `PaperLib.InformationTheory.varTannerEdges`, `PaperLib.InformationTheory.chkTannerEdges`,
`SimpleGraph.neighborFinset`, and `SimpleGraph.degree`, biregularity
(`PaperLib.Matrix.IsTannerBiregular`), the bipartite handshake identity, and isomorphism with
`completeBipartiteGraph V C` on nowhere-zero matrices.

## Main definitions

* `PaperLib.Matrix.tannerVarNeighbors`, `PaperLib.Matrix.tannerChkNeighbors`,
  `PaperLib.Matrix.tannerVarNeighborsEquivVarTannerEdges`,
  `PaperLib.Matrix.tannerChkNeighborsEquivChkTannerEdges`, `PaperLib.Matrix.IsTannerBiregular`,
  `PaperLib.Matrix.tannerGraphIsoCompleteBipartiteGraph`.

## Main results

* `PaperLib.Matrix.tannerVarNeighbors_def`, `PaperLib.Matrix.mem_tannerVarNeighbors_iff`,
  `PaperLib.Matrix.tannerChkNeighbors_def`, `PaperLib.Matrix.mem_tannerChkNeighbors_iff`,
  `PaperLib.Matrix.tannerVarNeighbors_transpose`, `PaperLib.Matrix.tannerChkNeighbors_transpose`.
* `PaperLib.Matrix.neighborFinset_inl_tannerGraph`,
  `PaperLib.Matrix.neighborFinset_inr_tannerGraph`,
  `PaperLib.Matrix.card_tannerVarNeighbors_eq_degree`,
  `PaperLib.Matrix.card_tannerChkNeighbors_eq_degree`.
* `PaperLib.Matrix.sum_card_tannerVarNeighbors_eq_sum_card_tannerChkNeighbors`,
  `PaperLib.Matrix.sum_card_tannerVarNeighbors_eq_card_tannerEdges`,
  `PaperLib.Matrix.sum_card_tannerChkNeighbors_eq_card_tannerEdges`.
* `PaperLib.Matrix.isTannerBiregular_iff`, `PaperLib.Matrix.isTannerBiregular_transpose_iff`,
  `PaperLib.Matrix.IsTannerBiregular.handshake`,
  `PaperLib.Matrix.IsTannerBiregular.card_tannerEdges`,
  `PaperLib.Matrix.IsTannerBiregular.tannerGraph_isRegularOfDegree`,
  `PaperLib.Matrix.IsTannerBiregular.tannerVarNeighbors_nonempty`,
  `PaperLib.Matrix.IsTannerBiregular.tannerChkNeighbors_nonempty`.

* module scope and overview.
* `PaperLib.Matrix.tannerVarNeighbors`,
  `PaperLib.Matrix.tannerChkNeighbors`, `PaperLib.Matrix.IsTannerBiregular`.
*
  `PaperLib.Matrix.tannerVarNeighborsEquivVarTannerEdges`,
  `PaperLib.Matrix.tannerChkNeighborsEquivChkTannerEdges`,
  `PaperLib.Matrix.neighborFinset_inl_tannerGraph`,
  `PaperLib.Matrix.neighborFinset_inr_tannerGraph`,
  `PaperLib.Matrix.card_tannerVarNeighbors_eq_degree`,
  `PaperLib.Matrix.card_tannerChkNeighbors_eq_degree`.
*
  `PaperLib.Matrix.sum_card_tannerVarNeighbors_eq_sum_card_tannerChkNeighbors`,
  `PaperLib.Matrix.sum_card_tannerVarNeighbors_eq_card_tannerEdges`,
  `PaperLib.Matrix.sum_card_tannerChkNeighbors_eq_card_tannerEdges`,
  `PaperLib.Matrix.IsTannerBiregular.handshake`,
  `PaperLib.Matrix.IsTannerBiregular.card_tannerEdges`,
  `PaperLib.Matrix.IsTannerBiregular.tannerGraph_isRegularOfDegree`,
  `PaperLib.Matrix.tannerGraphIsoCompleteBipartiteGraph`.

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*,
  Cambridge University Press, 2003, ISBN 978-0-521-78280-7.
* Salman Habib, Remi Chou, Taejoon Kim, *Sequential Interval Passing for Compressed Sensing*,
  arXiv:2505.14936 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

open PaperLib.InformationTheory

section TannerNeighborhoods

variable {C V R : Type*} [Zero R]

/-- The finset of check nodes `c : C` incident to variable node `v : V` in
`tannerGraph H`, consisting of those `c` with `H c v ≠ 0`. -/
@[expose]
noncomputable def tannerVarNeighbors [Fintype C] (H : Matrix C V R) (v : V) : Finset C := by
  classical exact Finset.univ.filter fun c ↦ H c v ≠ 0

/-- Unfolding characterization of `PaperLib.Matrix.tannerVarNeighbors`. -/
theorem tannerVarNeighbors_def [Fintype C] (H : Matrix C V R) (v : V)
    [DecidablePred fun c : C ↦ H c v ≠ 0] :
    tannerVarNeighbors H v = Finset.univ.filter fun c ↦ H c v ≠ 0 := by
  classical ext c; simp [tannerVarNeighbors]

/-- Membership characterization for `PaperLib.Matrix.tannerVarNeighbors`. -/
@[simp, grind =]
theorem mem_tannerVarNeighbors_iff [Fintype C] (H : Matrix C V R) (v : V) (c : C) :
    c ∈ tannerVarNeighbors H v ↔ H c v ≠ 0 := by classical simp [tannerVarNeighbors]

/-- The finset of variable nodes `v : V` incident to check node `c : C` in
`tannerGraph H`, consisting of those `v` with `H c v ≠ 0`. -/
@[expose]
noncomputable def tannerChkNeighbors [Fintype V] (H : Matrix C V R) (c : C) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ H c v ≠ 0

/-- Unfolding characterization of `PaperLib.Matrix.tannerChkNeighbors`. -/
theorem tannerChkNeighbors_def [Fintype V] (H : Matrix C V R) (c : C)
    [DecidablePred fun v : V ↦ H c v ≠ 0] :
    tannerChkNeighbors H c = Finset.univ.filter fun v ↦ H c v ≠ 0 := by
  classical ext v; simp [tannerChkNeighbors]

/-- Membership characterization for `PaperLib.Matrix.tannerChkNeighbors`. -/
@[simp, grind =]
theorem mem_tannerChkNeighbors_iff [Fintype V] (H : Matrix C V R) (c : C) (v : V) :
    v ∈ tannerChkNeighbors H c ↔ H c v ≠ 0 := by classical simp [tannerChkNeighbors]

/-- Symmetry between variable-node and check-node neighborhood membership. -/
theorem mem_tannerVarNeighbors_iff_mem_tannerChkNeighbors [Fintype C] [Fintype V]
    (H : Matrix C V R) (c : C) (v : V) :
    c ∈ tannerVarNeighbors H v ↔ v ∈ tannerChkNeighbors H c := by simp

/-- Variable neighbors of `Hᵀ` at `c` coincide with check neighbors of `H` at `c`. -/
@[simp]
theorem tannerVarNeighbors_transpose [Fintype V] (H : Matrix C V R) (c : C) :
    tannerVarNeighbors Hᵀ c = tannerChkNeighbors H c := by ext v; simp

/-- Check neighbors of `Hᵀ` at `v` coincide with variable neighbors of `H` at `v`. -/
@[simp]
theorem tannerChkNeighbors_transpose [Fintype C] (H : Matrix C V R) (v : V) :
    tannerChkNeighbors Hᵀ v = tannerVarNeighbors H v := by ext c; simp

/-- Canonical equivalence between `tannerVarNeighbors H v` and `varTannerEdges H v`. -/
@[expose]
noncomputable def tannerVarNeighborsEquivVarTannerEdges
    [Fintype C] [Fintype V] [DecidableEq V] [DecidableEq R] (H : Matrix C V R) (v : V) :
    tannerVarNeighbors H v ≃ varTannerEdges H v where
  toFun c :=
    ⟨⟨v, c.val, (mem_tannerVarNeighbors_iff H v c.val).mp c.property⟩,
      (mem_varTannerEdges_iff H v _).mpr rfl⟩
  invFun e :=
    ⟨e.val.chk, (mem_tannerVarNeighbors_iff H v e.val.chk).mpr <| by
      have hne := e.val.ne_zero
      rw [(mem_varTannerEdges_iff H v e.val).mp e.property] at hne
      exact hne⟩
  left_inv c := Subtype.ext rfl
  right_inv e := Subtype.ext <|
    TannerEdge.ext ((mem_varTannerEdges_iff H v e.val).mp e.property).symm rfl

/-- Forward evaluation of `PaperLib.Matrix.tannerVarNeighborsEquivVarTannerEdges`. -/
@[simp]
theorem tannerVarNeighborsEquivVarTannerEdges_apply
    [Fintype C] [Fintype V] [DecidableEq V] [DecidableEq R]
    (H : Matrix C V R) (v : V) (c : tannerVarNeighbors H v) :
    ((tannerVarNeighborsEquivVarTannerEdges H v c : TannerEdge H)) =
      ⟨v, c.val, (mem_tannerVarNeighbors_iff H v c.val).mp c.property⟩ := by rfl

/-- Inverse evaluation of `PaperLib.Matrix.tannerVarNeighborsEquivVarTannerEdges`. -/
@[simp]
theorem tannerVarNeighborsEquivVarTannerEdges_symm_apply
    [Fintype C] [Fintype V] [DecidableEq V] [DecidableEq R]
    (H : Matrix C V R) (v : V) (e : varTannerEdges H v) :
    ((tannerVarNeighborsEquivVarTannerEdges H v).symm e : C) = e.val.chk := by rfl

/-- Cardinality of `tannerVarNeighbors H v` equals that of `varTannerEdges H v`. -/
theorem card_tannerVarNeighbors_eq_card_varTannerEdges
    [Fintype C] [Fintype V] [DecidableEq V] [DecidableEq R] (H : Matrix C V R) (v : V) :
    (tannerVarNeighbors H v).card = (varTannerEdges H v).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (tannerVarNeighborsEquivVarTannerEdges H v)

/-- Canonical equivalence between `tannerChkNeighbors H c` and `chkTannerEdges H c`. -/
@[expose]
noncomputable def tannerChkNeighborsEquivChkTannerEdges
    [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq R] (H : Matrix C V R) (c : C) :
    tannerChkNeighbors H c ≃ chkTannerEdges H c where
  toFun v :=
    ⟨⟨v.val, c, (mem_tannerChkNeighbors_iff H c v.val).mp v.property⟩,
      (mem_chkTannerEdges_iff H c _).mpr rfl⟩
  invFun e :=
    ⟨e.val.var, (mem_tannerChkNeighbors_iff H c e.val.var).mpr <| by
      have hne := e.val.ne_zero
      rw [(mem_chkTannerEdges_iff H c e.val).mp e.property] at hne
      exact hne⟩
  left_inv v := Subtype.ext rfl
  right_inv e := Subtype.ext <|
    TannerEdge.ext rfl ((mem_chkTannerEdges_iff H c e.val).mp e.property).symm

/-- Forward evaluation of `PaperLib.Matrix.tannerChkNeighborsEquivChkTannerEdges`. -/
@[simp]
theorem tannerChkNeighborsEquivChkTannerEdges_apply
    [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq R]
    (H : Matrix C V R) (c : C) (v : tannerChkNeighbors H c) :
    ((tannerChkNeighborsEquivChkTannerEdges H c v : TannerEdge H)) =
      ⟨v.val, c, (mem_tannerChkNeighbors_iff H c v.val).mp v.property⟩ := by rfl

/-- Inverse evaluation of `PaperLib.Matrix.tannerChkNeighborsEquivChkTannerEdges`. -/
@[simp]
theorem tannerChkNeighborsEquivChkTannerEdges_symm_apply
    [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq R]
    (H : Matrix C V R) (c : C) (e : chkTannerEdges H c) :
    ((tannerChkNeighborsEquivChkTannerEdges H c).symm e : V) = e.val.var := by rfl

/-- Cardinality of `tannerChkNeighbors H c` equals that of `chkTannerEdges H c`. -/
theorem card_tannerChkNeighbors_eq_card_chkTannerEdges
    [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq R] (H : Matrix C V R) (c : C) :
    (tannerChkNeighbors H c).card = (chkTannerEdges H c).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (tannerChkNeighborsEquivChkTannerEdges H c)

/-- The neighbor finset of variable node `.inl v` in `tannerGraph H` is the check-side
embedding of `tannerVarNeighbors H v`. -/
theorem neighborFinset_inl_tannerGraph [Fintype C] (H : Matrix C V R) (v : V)
    [Fintype ((tannerGraph H).neighborSet (.inl v))] :
    (tannerGraph H).neighborFinset (.inl v) =
      (tannerVarNeighbors H v).map Function.Embedding.inr := by ext (v' | c) <;> simp

/-- The neighbor finset of check node `.inr c` in `tannerGraph H` is the variable-side
embedding of `tannerChkNeighbors H c`. -/
theorem neighborFinset_inr_tannerGraph [Fintype V] (H : Matrix C V R) (c : C)
    [Fintype ((tannerGraph H).neighborSet (.inr c))] :
    (tannerGraph H).neighborFinset (.inr c) =
      (tannerChkNeighbors H c).map Function.Embedding.inl := by ext (v | c') <;> simp

/-- Cardinality of `tannerVarNeighbors H v` equals `(tannerGraph H).degree (.inl v)`. -/
theorem card_tannerVarNeighbors_eq_degree [Fintype C] (H : Matrix C V R) (v : V)
    [Fintype ((tannerGraph H).neighborSet (.inl v))] :
    (tannerVarNeighbors H v).card = (tannerGraph H).degree (.inl v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_inl_tannerGraph,
    Finset.card_map]

/-- Cardinality of `tannerChkNeighbors H c` equals `(tannerGraph H).degree (.inr c)`. -/
theorem card_tannerChkNeighbors_eq_degree [Fintype V] (H : Matrix C V R) (c : C)
    [Fintype ((tannerGraph H).neighborSet (.inr c))] :
    (tannerChkNeighbors H c).card = (tannerGraph H).degree (.inr c) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_inr_tannerGraph,
    Finset.card_map]

/-- Double counting of edges across variable and check neighborhoods. -/
theorem sum_card_tannerVarNeighbors_eq_sum_card_tannerChkNeighbors
    [Fintype C] [Fintype V] (H : Matrix C V R) :
    ∑ v : V, (tannerVarNeighbors H v).card = ∑ c : C, (tannerChkNeighbors H c).card := by
  classical
  simp_rw [tannerVarNeighbors_def, tannerChkNeighbors_def]
  exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun v c ↦ H c v ≠ 0

/-- Sum of variable-node neighborhood cardinalities equals total number of Tanner edges. -/
theorem sum_card_tannerVarNeighbors_eq_card_tannerEdges
    [Fintype C] [Fintype V] (H : Matrix C V R) [Fintype (TannerEdge H)] :
    ∑ v : V, (tannerVarNeighbors H v).card = Fintype.card (TannerEdge H) := by
  let e : (v : V) × tannerVarNeighbors H v ≃ TannerEdge H :=
    { toFun p := ⟨p.1, p.2.val, (mem_tannerVarNeighbors_iff H p.1 p.2.val).mp p.2.property⟩
      invFun t := ⟨t.var, ⟨t.chk, (mem_tannerVarNeighbors_iff H t.var t.chk).mpr t.ne_zero⟩⟩
      left_inv p := by rcases p with ⟨v, ⟨c, hc⟩⟩; rfl
      right_inv t := by cases t; rfl }
  simpa [Fintype.card_sigma] using Fintype.card_congr e

/-- The sum of check-node neighborhood cardinalities equals the total number of Tanner edges. -/
theorem sum_card_tannerChkNeighbors_eq_card_tannerEdges
    [Fintype C] [Fintype V] (H : Matrix C V R) [Fintype (TannerEdge H)] :
    ∑ c : C, (tannerChkNeighbors H c).card = Fintype.card (TannerEdge H) := by
  rw [← sum_card_tannerVarNeighbors_eq_sum_card_tannerChkNeighbors,
    sum_card_tannerVarNeighbors_eq_card_tannerEdges]

end TannerNeighborhoods

section TannerBiregular

variable {C V R : Type*} [Zero R]

/-- A parity-check matrix `H : Matrix C V R` is **`(γ, ρ)`-biregular** if every variable node
`v : V` has `γ` adjacent check nodes and every check node `c : C` has `ρ` adjacent variable
nodes. -/
@[expose]
def IsTannerBiregular [Fintype C] [Fintype V] (H : Matrix C V R) (γ ρ : ℕ) : Prop :=
  (∀ v : V, (tannerVarNeighbors H v).card = γ) ∧ (∀ c : C, (tannerChkNeighbors H c).card = ρ)

/-- Definitional unfolding of `PaperLib.Matrix.IsTannerBiregular`. -/
theorem isTannerBiregular_def [Fintype C] [Fintype V] (H : Matrix C V R) (γ ρ : ℕ) :
    IsTannerBiregular H γ ρ =
      ((∀ v : V, (tannerVarNeighbors H v).card = γ) ∧
        (∀ c : C, (tannerChkNeighbors H c).card = ρ)) := by rfl

/-- Logical equivalence unfolding `PaperLib.Matrix.IsTannerBiregular`. -/
@[grind =]
theorem isTannerBiregular_iff [Fintype C] [Fintype V] (H : Matrix C V R) (γ ρ : ℕ) :
    IsTannerBiregular H γ ρ ↔
      (∀ v : V, (tannerVarNeighbors H v).card = γ) ∧
        (∀ c : C, (tannerChkNeighbors H c).card = ρ) := Iff.rfl

/-- Constant variable-node degree of a `(γ, ρ)`-biregular matrix. -/
theorem IsTannerBiregular.card_varNeighbors [Fintype C] [Fintype V]
    {H : Matrix C V R} {γ ρ : ℕ} (h : IsTannerBiregular H γ ρ) (v : V) :
    (tannerVarNeighbors H v).card = γ := h.1 v

/-- Constant check-node degree of a `(γ, ρ)`-biregular matrix. -/
theorem IsTannerBiregular.card_chkNeighbors [Fintype C] [Fintype V]
    {H : Matrix C V R} {γ ρ : ℕ} (h : IsTannerBiregular H γ ρ) (c : C) :
    (tannerChkNeighbors H c).card = ρ := h.2 c

/-- Transposition swaps the variable and check degrees of a biregular matrix. -/
theorem isTannerBiregular_transpose_iff [Fintype C] [Fintype V] (H : Matrix C V R) (γ ρ : ℕ) :
    IsTannerBiregular Hᵀ ρ γ ↔ IsTannerBiregular H γ ρ := by
  simp [isTannerBiregular_iff, and_comm]

/-- **Bipartite handshake identity** for a `(γ, ρ)`-biregular matrix: `|V| · γ = |C| · ρ`. -/
theorem IsTannerBiregular.handshake [Fintype C] [Fintype V]
    {H : Matrix C V R} {γ ρ : ℕ} (h : IsTannerBiregular H γ ρ) :
    Fintype.card V * γ = Fintype.card C * ρ := by
  have hsum := sum_card_tannerVarNeighbors_eq_sum_card_tannerChkNeighbors H
  simp_rw [h.card_varNeighbors, h.card_chkNeighbors, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  exact hsum

/-- A `(γ, ρ)`-biregular matrix has `|V| · γ` Tanner edges. -/
theorem IsTannerBiregular.card_tannerEdges [Fintype C] [Fintype V]
    {H : Matrix C V R} [Fintype (TannerEdge H)] {γ ρ : ℕ}
    (h : IsTannerBiregular H γ ρ) :
    Fintype.card (TannerEdge H) = Fintype.card V * γ := by
  rw [← sum_card_tannerVarNeighbors_eq_card_tannerEdges]
  simp_rw [h.card_varNeighbors, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- When `γ = ρ = d`, the Tanner graph of a `(d, d)`-biregular matrix is `d`-regular. -/
theorem IsTannerBiregular.tannerGraph_isRegularOfDegree [Fintype C] [Fintype V]
    {H : Matrix C V R} {d : ℕ} (h : IsTannerBiregular H d d)
    [(tannerGraph H).LocallyFinite] :
    (tannerGraph H).IsRegularOfDegree d := by
  rintro (v | c)
  · rw [← card_tannerVarNeighbors_eq_degree, h.card_varNeighbors v]
  · rw [← card_tannerChkNeighbors_eq_degree, h.card_chkNeighbors c]

/-- Every variable node in a `(γ, ρ)`-biregular matrix with `0 < γ` has nonempty neighborhood. -/
theorem IsTannerBiregular.tannerVarNeighbors_nonempty [Fintype C] [Fintype V]
    {H : Matrix C V R} {γ ρ : ℕ} (h : IsTannerBiregular H γ ρ) (hγ : 0 < γ) (v : V) :
    (tannerVarNeighbors H v).Nonempty := by
  rw [← Finset.card_pos, h.card_varNeighbors v]; exact hγ

/-- Every check node in a `(γ, ρ)`-biregular matrix with `0 < ρ` has nonempty neighborhood. -/
theorem IsTannerBiregular.tannerChkNeighbors_nonempty [Fintype C] [Fintype V]
    {H : Matrix C V R} {γ ρ : ℕ} (h : IsTannerBiregular H γ ρ) (hρ : 0 < ρ) (c : C) :
    (tannerChkNeighbors H c).Nonempty := by
  rw [← Finset.card_pos, h.card_chkNeighbors c]; exact hρ

/-- If every entry of `H : Matrix C V R` is nonzero, then `tannerGraph H` is canonically
isomorphic to `completeBipartiteGraph V C`. -/
@[expose]
def tannerGraphIsoCompleteBipartiteGraph (H : Matrix C V R) (hH : ∀ c v, H c v ≠ 0) :
    tannerGraph H ≃g completeBipartiteGraph V C where
  toEquiv := Equiv.refl (V ⊕ C)
  map_rel_iff' := by rintro (v | c) (v' | c') <;> simp [hH]

/-- Forward evaluation of `PaperLib.Matrix.tannerGraphIsoCompleteBipartiteGraph`. -/
@[simp]
theorem tannerGraphIsoCompleteBipartiteGraph_apply (H : Matrix C V R)
    (hH : ∀ c v, H c v ≠ 0) (x : V ⊕ C) :
    tannerGraphIsoCompleteBipartiteGraph H hH x = x := by rfl

/-- Inverse evaluation of `PaperLib.Matrix.tannerGraphIsoCompleteBipartiteGraph`. -/
@[simp]
theorem tannerGraphIsoCompleteBipartiteGraph_symm_apply (H : Matrix C V R)
    (hH : ∀ c v, H c v ≠ 0) (x : V ⊕ C) :
    (tannerGraphIsoCompleteBipartiteGraph H hH).symm x = x := by rfl

end TannerBiregular

section Witnesses

private def witnessAllOnesTwoByThree : Matrix (Fin 2) (Fin 3) ℕ :=
  Matrix.of fun _ _ ↦ 1

private def k4Pair : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
  | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

private def witnessIncidenceK4 : Matrix (Fin 4) (Fin 6) ℕ :=
  Matrix.of fun r c ↦ if r = (k4Pair c).1 ∨ r = (k4Pair c).2 then 1 else 0

private def witnessNonBiregularTwoByTwo : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun r c ↦ if r = 0 ∨ c = 0 then 1 else 0

private lemma witnessIncidenceK4_biregular : IsTannerBiregular witnessIncidenceK4 2 3 := by
  rw [isTannerBiregular_iff]
  simp_rw [tannerVarNeighbors_def, tannerChkNeighbors_def]
  constructor <;> intro i <;> fin_cases i <;> decide

private lemma k4Pair_lt (c : Fin 6) : (k4Pair c).1 < (k4Pair c).2 := by fin_cases c <;> decide

private lemma k4Pair_injective : Function.Injective k4Pair := by
  intro c₁ c₂ h
  fin_cases c₁ <;> fin_cases c₂ <;> simp_all [k4Pair]

private lemma k4Pair_eq_of_mem {r₁ r₂ : Fin 4} {c : Fin 6} (hr : r₁ ≠ r₂)
    (h1 : witnessIncidenceK4 r₁ c ≠ 0) (h2 : witnessIncidenceK4 r₂ c ≠ 0) :
    k4Pair c = (min r₁ r₂, max r₁ r₂) := by
  simp only [witnessIncidenceK4, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
    imp_false, not_not] at h1 h2
  have hlt := k4Pair_lt c
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact absurd h2.symm hr
  · rw [h2, min_eq_left hlt.le, max_eq_right hlt.le]
  · rw [h2, min_eq_right hlt.le, max_eq_left hlt.le]
  · exact absurd h2.symm hr

/-- Concrete `(2, 3)`-biregular Tanner graph witnesses: the $2 \times 3$ all-ones matrix (whose
Tanner graph is isomorphic to $K_{3,2}$) and the $4 \times 6$ incidence matrix of $K_4$ (which is
$(2, 3)$-biregular and $4$-cycle free with $12$ Tanner edges). -/
private theorem exists_tannerBiregular_two_three_witness :
    ∃ (H₁ : Matrix (Fin 2) (Fin 3) ℕ) (H₂ : Matrix (Fin 4) (Fin 6) ℕ),
      IsTannerBiregular H₁ 2 3 ∧
      Nonempty (tannerGraph H₁ ≃g completeBipartiteGraph (Fin 3) (Fin 2)) ∧
      IsTannerBiregular H₂ 2 3 ∧
      IsTannerFourCycleFree H₂ ∧
      Fintype.card (TannerEdge H₂) = 12 := by
  refine ⟨witnessAllOnesTwoByThree, witnessIncidenceK4, ?_, ?_,
    witnessIncidenceK4_biregular, ?_, ?_⟩
  · rw [isTannerBiregular_iff]
    simp_rw [tannerVarNeighbors_def, tannerChkNeighbors_def]
    constructor <;> intro i <;> fin_cases i <;> decide
  · refine ⟨tannerGraphIsoCompleteBipartiteGraph witnessAllOnesTwoByThree fun _ _ ↦ ?_⟩
    simp [witnessAllOnesTwoByThree]
  · rw [isTannerFourCycleFree_iff]
    intro r₁ r₂ c₁ c₂ hr hc h11 h12 h21 h22
    exact hc (k4Pair_injective ((k4Pair_eq_of_mem hr h11 h21).trans
      (k4Pair_eq_of_mem hr h12 h22).symm))
  · rw [witnessIncidenceK4_biregular.card_tannerEdges]
    decide

/-- Negative biregularity witness on `Fin 2 × Fin 2`: an explicit matrix with variable and check
degrees `2` and `1`, which is not `(γ, ρ)`-biregular for any `γ` and `ρ`. -/
private theorem exists_not_tannerBiregular_witness :
    ∃ H : Matrix (Fin 2) (Fin 2) ℕ,
      (∀ γ ρ : ℕ, ¬ IsTannerBiregular H γ ρ) ∧
      (tannerVarNeighbors H 0).card = 2 ∧
      (tannerVarNeighbors H 1).card = 1 ∧
      (tannerChkNeighbors H 0).card = 2 ∧
      (tannerChkNeighbors H 1).card = 1 := by
  refine ⟨witnessNonBiregularTwoByTwo, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ ρ hreg
    have hv0 : (tannerVarNeighbors witnessNonBiregularTwoByTwo 0).card = γ :=
      hreg.card_varNeighbors 0
    have hv1 : (tannerVarNeighbors witnessNonBiregularTwoByTwo 1).card = γ :=
      hreg.card_varNeighbors 1
    rw [tannerVarNeighbors_def] at hv0 hv1
    have h0 : (Finset.univ.filter fun c : Fin 2 ↦
        witnessNonBiregularTwoByTwo c 0 ≠ 0).card = 2 := by decide
    have h1 : (Finset.univ.filter fun c : Fin 2 ↦
        witnessNonBiregularTwoByTwo c 1 ≠ 0).card = 1 := by decide
    omega
  · rw [tannerVarNeighbors_def]; decide
  · rw [tannerVarNeighbors_def]; decide
  · rw [tannerChkNeighbors_def]; decide
  · rw [tannerChkNeighbors_def]; decide

end Witnesses

end PaperLib.Matrix
