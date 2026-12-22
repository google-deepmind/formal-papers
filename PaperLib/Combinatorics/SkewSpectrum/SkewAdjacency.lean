/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Bipartite
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import TauCeti.Combinatorics.Graph.Orientation.OfSimpleGraph

/-!
# Orientations, Skew Adjacency Matrices, and Odd-Cycle Graphs

This module builds the combinatorial and linear-algebraic foundation for the skew spectrum of
simple graphs: edge orientations as sign functions bridged canonically to
`TauCeti.DoubledQuiver.Orientation` and `(Graph.ofSimpleGraph G).Orientation`, real skew adjacency
matrices `SimpleGraph.IsSkewAdjMatrix`, sign-diagonal similarity and graph-isomorphism invariance,
vanishing of odd-indexed skew characteristic polynomial coefficients via
`PaperLib.LinearAlgebra.Determinant.Pfaffian` and `Matrix.charpoly_coeff_eq_sum_minors`, and
odd-cycle graphs (`SimpleGraph.IsOddCycleGraph`) together with their interaction with König's
bipartiteness theorem.

## Main declarations

* `SimpleGraph.IsOrientation`, `SimpleGraph.isOrientation_def`, `SimpleGraph.isOrientation_iff`:
  edge orientations as antisymmetric `{-1, 0, 1}`-valued sign functions supported on adjacent pairs,
  bridged via `SimpleGraph.isOrientationEquivDoubledQuiver` and
  `SimpleGraph.isOrientationEquivGraphOrientation` to `TauCeti.DoubledQuiver.Orientation` and
  `(Graph.ofSimpleGraph G).Orientation`, with order-free existence
  `SimpleGraph.defaultSignOrientation` and finiteness `SimpleGraph.finite_setOf_isOrientation`.
* `Matrix.diagonal_mul_diagonal_eq_one`, `Matrix.inv_diagonal_eq_self`: involutive sign-diagonal
  matrix identities for diagonal matrices with entries in `{-1, 1}`.
* `SimpleGraph.skewAdjMatrix`, `SimpleGraph.IsSkewAdjMatrix`, `SimpleGraph.isSkewAdjMatrix_def`,
  `SimpleGraph.isSkewAdjMatrix_iff`: skew adjacency matrices of orientations and real skew adjacency
  matrices of a simple graph, with sign-diagonal conjugation invariance
  (`SimpleGraph.IsSkewAdjMatrix.sign_diagonal_conj`), isomorphism reindexing
  (`SimpleGraph.Iso.isSkewAdjMatrix_reindex`), characterizations via orientations, entrywise
  absolute value, and entrywise square (`isSkewAdjMatrix_iff_exists_isOrientation`,
  `isSkewAdjMatrix_iff_transpose_and_abs`, `isSkewAdjMatrix_iff_transpose_and_sq`), existence,
  finiteness, and `[Nontrivial]` / finite-graph positive and negative witnesses.
* `Matrix.skewCharpolyCoeff`, `Matrix.skewCharpolyCoeff_def`,
  `Matrix.skewCharpolyCoeff_eq_sum_minors`, `Matrix.IsAlternating.skewCharpolyCoeff_eq_zero_of_odd`,
  `Matrix.skewCharpolyCoeff_eq_zero_of_transpose_eq_neg_of_odd`,
  `SimpleGraph.IsSkewAdjMatrix.skewCharpolyCoeff_eq_zero_of_odd`,
  `SimpleGraph.IsSkewAdjMatrix.charpoly_eq_iff_skewCharpolyCoeff_eq_of_even`:
  guarded coefficients `c_k(S) = [x^{n - k}] charpoly(S)` of the characteristic polynomial,
  principal-minor expansion, odd-index vanishing for alternating matrices over every commutative
  ring, and even-coefficient determination of the skew characteristic polynomial.
* `SimpleGraph.IsOddCycleGraph`, `SimpleGraph.isOddCycleGraph_def`,
  `SimpleGraph.isOddCycleGraph_iff`: graphs in which every cycle has odd length, closed under
  injective homomorphisms, embeddings, induced subgraphs, subgraphs, and spanning subgraphs,
  together with `SimpleGraph.isAcyclic_iff_isBipartite_and_isOddCycleGraph`,
  `SimpleGraph.isTree_iff_connected_and_isBipartite_and_isOddCycleGraph`, and witnesses on `K₃`
  and `C₄`.
-/

@[expose] public section

open Matrix Polynomial

/-! ### Sign-Diagonal Matrix Helpers -/

namespace Matrix

/-- The square of a diagonal matrix whose entries lie in `{-1, 1}` is the identity matrix. -/
theorem diagonal_mul_diagonal_eq_one {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]
    {d : V → R} (hd : ∀ v, d v = 1 ∨ d v = -1) :
    diagonal d * diagonal d = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext v
  rcases hd v with hv | hv <;> simp [hv]

/-- A diagonal matrix over a commutative ring whose entries lie in `{-1, 1}` is its own matrix
inverse. -/
theorem inv_diagonal_eq_self {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {d : V → R} (hd : ∀ v, d v = 1 ∨ d v = -1) :
    (diagonal d)⁻¹ = diagonal d :=
  inv_eq_left_inv (diagonal_mul_diagonal_eq_one hd)

end Matrix

/-! ### Edge Orientations as Sign Functions -/

namespace SimpleGraph

variable {V W : Type*}

/-- An *orientation* of a simple graph `G` represented as an antisymmetric sign function
`σ : V → V → ℤ`: it satisfies `σ j i = -σ i j`, takes values in `{1, -1}` on adjacent pairs, and
vanishes on non-adjacent pairs. -/
def IsOrientation (G : SimpleGraph V) (σ : V → V → ℤ) : Prop :=
  (∀ i j, σ j i = -σ i j) ∧
    (∀ i j, G.Adj i j → σ i j = 1 ∨ σ i j = -1) ∧
    (∀ i j, ¬ G.Adj i j → σ i j = 0)

/-- Definitional unfolding of `SimpleGraph.IsOrientation`. -/
theorem isOrientation_def (G : SimpleGraph V) (σ : V → V → ℤ) :
    G.IsOrientation σ =
      ((∀ i j, σ j i = -σ i j) ∧
        (∀ i j, G.Adj i j → σ i j = 1 ∨ σ i j = -1) ∧
        (∀ i j, ¬ G.Adj i j → σ i j = 0)) :=
  rfl

/-- Characterization of `SimpleGraph.IsOrientation`. -/
@[simp, grind =]
theorem isOrientation_iff {G : SimpleGraph V} {σ : V → V → ℤ} :
    G.IsOrientation σ ↔
      (∀ i j, σ j i = -σ i j) ∧
        (∀ i j, G.Adj i j → σ i j = 1 ∨ σ i j = -1) ∧
        (∀ i j, ¬ G.Adj i j → σ i j = 0) :=
  Iff.rfl

namespace IsOrientation

variable {G : SimpleGraph V} {σ : V → V → ℤ}

/-- An orientation sign function is antisymmetric: `σ j i = -σ i j`. -/
theorem symm_neg (hσ : G.IsOrientation σ) (i j : V) : σ j i = -σ i j :=
  hσ.1 i j

/-- On an adjacent pair, an orientation sign function equals `1` or `-1`. -/
theorem eq_one_or_neg_one_of_adj (hσ : G.IsOrientation σ) {i j : V} (hij : G.Adj i j) :
    σ i j = 1 ∨ σ i j = -1 :=
  hσ.2.1 i j hij

/-- On a non-adjacent pair, an orientation sign function equals `0`. -/
theorem eq_zero_of_not_adj (hσ : G.IsOrientation σ) {i j : V} (hij : ¬ G.Adj i j) :
    σ i j = 0 :=
  hσ.2.2 i j hij

/-- An orientation sign function vanishes on the diagonal. -/
theorem diag_zero (hσ : G.IsOrientation σ) (i : V) : σ i i = 0 :=
  hσ.eq_zero_of_not_adj (G.loopless.irrefl i)

/-- The product of opposite-direction signs along an edge equals `-1`. -/
theorem mul_symm_of_adj (hσ : G.IsOrientation σ) {i j : V} (hij : G.Adj i j) :
    σ i j * σ j i = -1 := by
  rw [hσ.symm_neg i j]
  rcases hσ.eq_one_or_neg_one_of_adj hij with h | h <;> simp [h]

/-- Reversing all edge directions negates the orientation sign function. -/
theorem neg (hσ : G.IsOrientation σ) : G.IsOrientation (fun i j ↦ -σ i j) :=
  ⟨fun i j ↦ by simp [hσ.symm_neg i j],
   fun i j hij ↦ by
     rcases hσ.eq_one_or_neg_one_of_adj hij with h | h <;> simp [h],
   fun i j hij ↦ by simp [hσ.eq_zero_of_not_adj hij]⟩

/-- Convert a sign-function orientation of `G` to a `TauCeti.DoubledQuiver.Orientation G` by
selecting the darts `(i, j)` with `σ i j = 1`. -/
def toDoubledQuiverOrientation (hσ : G.IsOrientation σ) :
    TauCeti.DoubledQuiver.Orientation G where
  carrier := {d : G.Dart | σ d.fst d.snd = 1}
  symm_mem_iff_notMem d := by
    change σ d.snd d.fst = 1 ↔ σ d.fst d.snd ≠ 1
    rw [hσ.symm_neg d.fst d.snd]
    rcases hσ.eq_one_or_neg_one_of_adj d.adj with h | h <;> simp [h]

/-- Membership of a dart in `hσ.toDoubledQuiverOrientation` holds iff `σ d.fst d.snd = 1`. -/
@[simp, grind =]
theorem mem_toDoubledQuiverOrientation_iff (hσ : G.IsOrientation σ) (d : G.Dart) :
    d ∈ hσ.toDoubledQuiverOrientation ↔ σ d.fst d.snd = 1 :=
  Iff.rfl

end IsOrientation

/-- The antisymmetric sign function `V → V → ℤ` induced by a `TauCeti.DoubledQuiver.Orientation G`,
assigning `1` to selected darts, `-1` to reversed darts, and `0` to non-adjacent pairs. -/
noncomputable def toSignFn {G : SimpleGraph V} (o : TauCeti.DoubledQuiver.Orientation G)
    (i j : V) : ℤ := by
  classical
  exact if h : G.Adj i j then if (⟨(i, j), h⟩ : G.Dart) ∈ o then 1 else -1 else 0

/-- Definitional unfolding of `SimpleGraph.toSignFn`. -/
theorem toSignFn_def {G : SimpleGraph V} (o : TauCeti.DoubledQuiver.Orientation G) (i j : V) :
    toSignFn o i j =
      @dite _ (G.Adj i j) (Classical.propDecidable _)
        (fun h ↦ @ite _ ((⟨(i, j), h⟩ : G.Dart) ∈ o) (Classical.propDecidable _) 1 (-1))
        (fun _ ↦ 0) :=
  rfl

/-- Evaluation of `toSignFn o` on a selected dart. -/
@[simp]
theorem toSignFn_of_mem {G : SimpleGraph V} (o : TauCeti.DoubledQuiver.Orientation G)
    {i j : V} (h : G.Adj i j) (hm : (⟨(i, j), h⟩ : G.Dart) ∈ o) :
    toSignFn o i j = 1 := by
  classical
  simp [toSignFn, h, hm]

/-- Evaluation of `toSignFn o` on a non-selected dart. -/
@[simp]
theorem toSignFn_of_notMem {G : SimpleGraph V} (o : TauCeti.DoubledQuiver.Orientation G)
    {i j : V} (h : G.Adj i j) (hm : (⟨(i, j), h⟩ : G.Dart) ∉ o) :
    toSignFn o i j = -1 := by
  classical
  simp [toSignFn, h, hm]

/-- Evaluation of `toSignFn o` on a non-adjacent pair. -/
@[simp]
theorem toSignFn_of_not_adj {G : SimpleGraph V} (o : TauCeti.DoubledQuiver.Orientation G)
    {i j : V} (h : ¬ G.Adj i j) :
    toSignFn o i j = 0 := by
  classical
  simp [toSignFn, h]

/-- The sign function induced by a `TauCeti.DoubledQuiver.Orientation G` is a valid orientation of
`G`. -/
theorem isOrientation_toSignFn {G : SimpleGraph V} (o : TauCeti.DoubledQuiver.Orientation G) :
    G.IsOrientation (toSignFn o) := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ toSignFn_of_not_adj o hij⟩
  · by_cases hij : G.Adj i j
    · have hji : G.Adj j i := hij.symm
      let d : G.Dart := ⟨(i, j), hij⟩
      by_cases hm : d ∈ o
      · have hrev : (⟨(j, i), hji⟩ : G.Dart) ∉ o :=
          (TauCeti.DoubledQuiver.Orientation.symm_notMem_iff_mem o d).mpr hm
        rw [toSignFn_of_notMem o hji hrev, toSignFn_of_mem o hij hm]
      · have hrev : (⟨(j, i), hji⟩ : G.Dart) ∈ o :=
          (TauCeti.DoubledQuiver.Orientation.symm_mem_iff_notMem o d).mpr hm
        rw [toSignFn_of_mem o hji hrev, toSignFn_of_notMem o hij hm, neg_neg]
    · have hji : ¬ G.Adj j i := fun h ↦ hij h.symm
      rw [toSignFn_of_not_adj o hji, toSignFn_of_not_adj o hij, neg_zero]
  · by_cases hm : (⟨(i, j), hij⟩ : G.Dart) ∈ o
    · exact Or.inl (toSignFn_of_mem o hij hm)
    · exact Or.inr (toSignFn_of_notMem o hij hm)

/-- Canonical equivalence between sign-function orientations of `G` and dart orientations
`TauCeti.DoubledQuiver.Orientation G`. -/
noncomputable def isOrientationEquivDoubledQuiver (G : SimpleGraph V) :
    {σ : V → V → ℤ // G.IsOrientation σ} ≃ TauCeti.DoubledQuiver.Orientation G where
  toFun s := s.property.toDoubledQuiverOrientation
  invFun o := ⟨toSignFn o, isOrientation_toSignFn o⟩
  left_inv s := by
    apply Subtype.ext
    funext i j
    change toSignFn s.property.toDoubledQuiverOrientation i j = s.val i j
    by_cases hij : G.Adj i j
    · rcases s.property.eq_one_or_neg_one_of_adj hij with h | h
      · rw [toSignFn_of_mem _ hij
          ((s.property.mem_toDoubledQuiverOrientation_iff ⟨(i, j), hij⟩).mpr h), h]
      · have hne : (⟨(i, j), hij⟩ : G.Dart) ∉ s.property.toDoubledQuiverOrientation := by
          rw [s.property.mem_toDoubledQuiverOrientation_iff]
          change s.val i j ≠ 1
          omega
        rw [toSignFn_of_notMem _ hij hne, h]
    · rw [toSignFn_of_not_adj _ hij, s.property.eq_zero_of_not_adj hij]
  right_inv o := by
    ext d
    change d ∈ (isOrientation_toSignFn o).toDoubledQuiverOrientation ↔ d ∈ o
    rw [IsOrientation.mem_toDoubledQuiverOrientation_iff]
    by_cases hm : d ∈ o
    · simp [hm]
    · simp [hm]

/-- Forward evaluation of `SimpleGraph.isOrientationEquivDoubledQuiver`. -/
@[simp]
theorem isOrientationEquivDoubledQuiver_apply (G : SimpleGraph V)
    (s : {σ : V → V → ℤ // G.IsOrientation σ}) :
    G.isOrientationEquivDoubledQuiver s = s.property.toDoubledQuiverOrientation :=
  rfl

/-- Inverse evaluation of `SimpleGraph.isOrientationEquivDoubledQuiver`. -/
@[simp]
theorem isOrientationEquivDoubledQuiver_symm_apply (G : SimpleGraph V)
    (o : TauCeti.DoubledQuiver.Orientation G) :
    (G.isOrientationEquivDoubledQuiver.symm o).val = toSignFn o :=
  rfl

/-- Canonical equivalence between sign-function orientations of `G` and multigraph edge orientations
`(Graph.ofSimpleGraph G).Orientation`. -/
noncomputable def isOrientationEquivGraphOrientation (G : SimpleGraph V) :
    {σ : V → V → ℤ // G.IsOrientation σ} ≃ (Graph.ofSimpleGraph G).Orientation :=
  G.isOrientationEquivDoubledQuiver.trans G.graphOrientationEquiv.symm

/-- Definitional unfolding of `SimpleGraph.isOrientationEquivGraphOrientation`. -/
theorem isOrientationEquivGraphOrientation_def (G : SimpleGraph V) :
    G.isOrientationEquivGraphOrientation =
      G.isOrientationEquivDoubledQuiver.trans G.graphOrientationEquiv.symm :=
  rfl

/-- A canonical sign-function orientation of an arbitrary simple graph `G`, obtained from a
well-ordering on `V` via `TauCeti.DoubledQuiver.Orientation.ofLinearOrder`. -/
noncomputable def defaultSignOrientation (G : SimpleGraph V) : V → V → ℤ := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  exact toSignFn (TauCeti.DoubledQuiver.Orientation.ofLinearOrder G)

/-- Definitional unfolding of `SimpleGraph.defaultSignOrientation`. -/
theorem defaultSignOrientation_def (G : SimpleGraph V) :
    G.defaultSignOrientation =
      toSignFn (@TauCeti.DoubledQuiver.Orientation.ofLinearOrder V G
        (@linearOrderOfSTO V WellOrderingRel _ (Classical.decRel _))) :=
  rfl

/-- `SimpleGraph.defaultSignOrientation G` is an orientation of `G`. -/
theorem isOrientation_defaultSignOrientation (G : SimpleGraph V) :
    G.IsOrientation G.defaultSignOrientation := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  exact isOrientation_toSignFn (TauCeti.DoubledQuiver.Orientation.ofLinearOrder G)

/-- Every simple graph admits at least one orientation. -/
theorem nonempty_setOf_isOrientation (G : SimpleGraph V) :
    ({σ : V → V → ℤ | G.IsOrientation σ}).Nonempty :=
  ⟨G.defaultSignOrientation, G.isOrientation_defaultSignOrientation⟩

/-- A simple graph on a finite vertex type admits only finitely many orientations. -/
theorem finite_setOf_isOrientation [Finite V] (G : SimpleGraph V) :
    ({σ : V → V → ℤ | G.IsOrientation σ}).Finite := by
  let S : Finset ℤ := {-1, 0, 1}
  let f : {σ : V → V → ℤ // G.IsOrientation σ} → (V × V → S) := fun s p ↦
    ⟨s.val p.1 p.2, by
      by_cases h : G.Adj p.1 p.2
      · rcases s.property.eq_one_or_neg_one_of_adj h with h1 | h1 <;> simp [S, h1]
      · simp [S, s.property.eq_zero_of_not_adj h]⟩
  have hf : Function.Injective f := by
    intro s₁ s₂ h
    apply Subtype.ext
    funext i j
    exact congrArg Subtype.val (congrFun h (i, j))
  have _ : Finite {σ : V → V → ℤ // G.IsOrientation σ} := Finite.of_injective f hf
  exact Set.toFinite _

/-- Negative witness on `Fin 3`: the constant-`1` function is not an orientation of `⊤` (`K₃`). -/
theorem not_isOrientation_const_one_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsOrientation (fun _ _ ↦ (1 : ℤ)) := by
  intro h
  have h0 : (1 : ℤ) = 0 := h.diag_zero 0
  omega

/-! ### Skew Adjacency Matrices -/

/-- The skew adjacency matrix over a ring `R` associated to an integer sign function
`σ : V → V → ℤ`. -/
def skewAdjMatrix (R : Type*) [Ring R] (σ : V → V → ℤ) : Matrix V V R :=
  Matrix.of fun i j ↦ (σ i j : R)

/-- Definitional unfolding of `SimpleGraph.skewAdjMatrix`. -/
theorem skewAdjMatrix_def (R : Type*) [Ring R] (σ : V → V → ℤ) :
    skewAdjMatrix R σ = Matrix.of fun i j ↦ (σ i j : R) :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.skewAdjMatrix`. -/
@[simp, grind =]
theorem skewAdjMatrix_apply (R : Type*) [Ring R] (σ : V → V → ℤ) (i j : V) :
    skewAdjMatrix R σ i j = (σ i j : R) :=
  rfl

/-- The skew adjacency matrix of an orientation is skew-symmetric (`Sᵀ = -S`) over any ring `R`. -/
theorem IsOrientation.transpose_skewAdjMatrix {G : SimpleGraph V} {σ : V → V → ℤ}
    (hσ : G.IsOrientation σ) (R : Type*) [Ring R] :
    (skewAdjMatrix R σ)ᵀ = -skewAdjMatrix R σ := by
  ext i j
  simp [hσ.symm_neg i j]

/-- The skew adjacency matrix of an orientation is alternating over any ring `R`. -/
theorem IsOrientation.isAlternating_skewAdjMatrix {G : SimpleGraph V} {σ : V → V → ℤ}
    (hσ : G.IsOrientation σ) (R : Type*) [Ring R] :
    (skewAdjMatrix R σ).IsAlternating :=
  Matrix.isAlternating_iff.mpr ⟨hσ.transpose_skewAdjMatrix R, fun i ↦ by simp [hσ.diag_zero i]⟩

/-- A real matrix `S : Matrix V V ℝ` is a *skew adjacency matrix* of a simple graph `G` if
`Sᵀ = -S`, `S i j ∈ {1, -1}` whenever `G.Adj i j`, and `S i j = 0` whenever `¬ G.Adj i j`. -/
def IsSkewAdjMatrix (G : SimpleGraph V) (S : Matrix V V ℝ) : Prop :=
  Sᵀ = -S ∧
    (∀ i j, G.Adj i j → S i j = 1 ∨ S i j = -1) ∧
    (∀ i j, ¬ G.Adj i j → S i j = 0)

/-- Definitional unfolding of `SimpleGraph.IsSkewAdjMatrix`. -/
theorem isSkewAdjMatrix_def (G : SimpleGraph V) (S : Matrix V V ℝ) :
    G.IsSkewAdjMatrix S =
      (Sᵀ = -S ∧
        (∀ i j, G.Adj i j → S i j = 1 ∨ S i j = -1) ∧
        (∀ i j, ¬ G.Adj i j → S i j = 0)) :=
  rfl

/-- Characterization of `SimpleGraph.IsSkewAdjMatrix`. -/
@[simp, grind =]
theorem isSkewAdjMatrix_iff {G : SimpleGraph V} {S : Matrix V V ℝ} :
    G.IsSkewAdjMatrix S ↔
      Sᵀ = -S ∧
        (∀ i j, G.Adj i j → S i j = 1 ∨ S i j = -1) ∧
        (∀ i j, ¬ G.Adj i j → S i j = 0) :=
  Iff.rfl

namespace IsSkewAdjMatrix

variable {G : SimpleGraph V} {S : Matrix V V ℝ}

/-- A skew adjacency matrix satisfies `Sᵀ = -S`. -/
theorem transpose_eq_neg (hS : G.IsSkewAdjMatrix S) : Sᵀ = -S :=
  hS.1

/-- Entrywise antisymmetry `S j i = -S i j`. -/
theorem apply_symm (hS : G.IsSkewAdjMatrix S) (i j : V) : S j i = -S i j := by
  simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS.1 i) j

/-- On adjacent vertices, a skew adjacency matrix has entry `1` or `-1`. -/
theorem eq_one_or_neg_one_of_adj (hS : G.IsSkewAdjMatrix S) {i j : V} (hij : G.Adj i j) :
    S i j = 1 ∨ S i j = -1 :=
  hS.2.1 i j hij

/-- On non-adjacent vertices, a skew adjacency matrix has entry `0`. -/
theorem eq_zero_of_not_adj (hS : G.IsSkewAdjMatrix S) {i j : V} (hij : ¬ G.Adj i j) :
    S i j = 0 :=
  hS.2.2 i j hij

/-- Diagonal entries of a skew adjacency matrix vanish. -/
theorem diag_zero (hS : G.IsSkewAdjMatrix S) (i : V) : S i i = 0 :=
  hS.eq_zero_of_not_adj (G.loopless.irrefl i)

/-- The product of opposite entries along an edge equals `-1`. -/
theorem mul_symm_of_adj (hS : G.IsSkewAdjMatrix S) {i j : V} (hij : G.Adj i j) :
    S i j * S j i = -1 := by
  rw [hS.apply_symm i j]
  rcases hS.eq_one_or_neg_one_of_adj hij with h | h <;> simp [h]

/-- Entries on adjacent vertices are nonzero. -/
theorem ne_zero_of_adj (hS : G.IsSkewAdjMatrix S) {i j : V} (hij : G.Adj i j) : S i j ≠ 0 := by
  rcases hS.eq_one_or_neg_one_of_adj hij with h | h <;> simp [h]

/-- Two vertices are adjacent in `G` if and only if the corresponding entry of `S` is nonzero. -/
theorem adj_iff_ne_zero (hS : G.IsSkewAdjMatrix S) (i j : V) : G.Adj i j ↔ S i j ≠ 0 :=
  ⟨hS.ne_zero_of_adj, fun hne ↦ by
    by_contra hadj
    exact hne (hS.eq_zero_of_not_adj hadj)⟩

/-- Every entry of a skew adjacency matrix belongs to `{0, 1, -1}`. -/
theorem mem_zero_one_neg_one (hS : G.IsSkewAdjMatrix S) (i j : V) :
    S i j = 0 ∨ S i j = 1 ∨ S i j = -1 := by
  by_cases hij : G.Adj i j
  · exact Or.inr (hS.eq_one_or_neg_one_of_adj hij)
  · exact Or.inl (hS.eq_zero_of_not_adj hij)

/-- The entrywise absolute value of a skew adjacency matrix equals the adjacency matrix of `G`. -/
theorem abs_apply [DecidableRel G.Adj] (hS : G.IsSkewAdjMatrix S) (i j : V) :
    |S i j| = G.adjMatrix ℝ i j := by
  by_cases hij : G.Adj i j
  · rcases hS.eq_one_or_neg_one_of_adj hij with h | h <;> simp [hij, h]
  · simp [hij, hS.eq_zero_of_not_adj hij]

/-- Negating a skew adjacency matrix yields another skew adjacency matrix of `G`. -/
theorem neg (hS : G.IsSkewAdjMatrix S) : G.IsSkewAdjMatrix (-S) :=
  ⟨by rw [transpose_neg, hS.1],
   fun i j hij ↦ by
     rcases hS.eq_one_or_neg_one_of_adj hij with h | h <;> simp [h],
   fun i j hij ↦ by simp [hS.eq_zero_of_not_adj hij]⟩

/-- Transposing a skew adjacency matrix yields another skew adjacency matrix of `G`. -/
theorem transpose (hS : G.IsSkewAdjMatrix S) : G.IsSkewAdjMatrix Sᵀ := by
  rw [hS.1]
  exact hS.neg

/-- Every skew adjacency matrix of `G` is alternating (`Matrix.IsAlternating`). -/
theorem isAlternating (hS : G.IsSkewAdjMatrix S) : S.IsAlternating :=
  Matrix.isAlternating_iff.mpr ⟨hS.1, hS.diag_zero⟩

/-- Conjugating a skew adjacency matrix by a sign diagonal matrix `D` (`D v ∈ {-1, 1}`) preserves
`SimpleGraph.IsSkewAdjMatrix G`. -/
theorem sign_diagonal_conj [Fintype V] [DecidableEq V] (hS : G.IsSkewAdjMatrix S)
    {d : V → ℝ} (hd : ∀ v, d v = 1 ∨ d v = -1) :
    G.IsSkewAdjMatrix (diagonal d * S * diagonal d) := by
  refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [transpose_mul, transpose_mul, diagonal_transpose, hS.1, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, diagonal_mul, mul_diagonal]
    rcases hd i with hi | hi <;> rcases hd j with hj | hj <;>
      rcases hS.eq_one_or_neg_one_of_adj hij with hs | hs <;> simp [hi, hj, hs]
  · rw [Matrix.mul_assoc, diagonal_mul, mul_diagonal, hS.eq_zero_of_not_adj hij]
    simp

end IsSkewAdjMatrix

/-- Extract an integer sign function `V → V → ℤ` from a real matrix `S` by reading off entries
equal to `1` and `-1` (and mapping all other entries to `0`). -/
noncomputable def matrixToSignFn (S : Matrix V V ℝ) : V → V → ℤ := by
  classical
  exact fun i j ↦ if S i j = 1 then 1 else if S i j = -1 then -1 else 0

/-- Definitional unfolding of `SimpleGraph.matrixToSignFn`. -/
theorem matrixToSignFn_def (S : Matrix V V ℝ) (i j : V) :
    matrixToSignFn S i j =
      @ite _ (S i j = 1) (Classical.propDecidable _) 1
        (@ite _ (S i j = -1) (Classical.propDecidable _) (-1) 0) :=
  rfl

namespace IsSkewAdjMatrix

variable {G : SimpleGraph V} {S : Matrix V V ℝ}

/-- The extracted sign function of a skew adjacency matrix is an orientation of `G`. -/
theorem isOrientation_matrixToSignFn (hS : G.IsSkewAdjMatrix S) :
    G.IsOrientation (matrixToSignFn S) := by
  classical
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rcases hS.mem_zero_one_neg_one i j with h | h | h
    · have hji : S j i = 0 := by rw [hS.apply_symm i j, h, neg_zero]
      simp [matrixToSignFn, h, hji]
    · have hji : S j i = -1 := by rw [hS.apply_symm i j, h]
      simp [matrixToSignFn, h, hji, hne]
    · have hji : S j i = 1 := by rw [hS.apply_symm i j, h, neg_neg]
      simp [matrixToSignFn, h, hji, hne]
  · rcases hS.eq_one_or_neg_one_of_adj hij with h | h <;> simp [matrixToSignFn, h, hne]
  · simp [matrixToSignFn, hS.eq_zero_of_not_adj hij]

/-- Casting the extracted integer sign function back to `ℝ` recovers `S`. -/
theorem skewAdjMatrix_matrixToSignFn (hS : G.IsSkewAdjMatrix S) :
    skewAdjMatrix ℝ (matrixToSignFn S) = S := by
  classical
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  ext i j
  rcases hS.mem_zero_one_neg_one i j with h | h | h <;>
    simp [skewAdjMatrix_apply, matrixToSignFn, h, hne]

end IsSkewAdjMatrix

/-- Every orientation of `G` yields a real skew adjacency matrix of `G`. -/
theorem IsOrientation.isSkewAdjMatrix {G : SimpleGraph V} {σ : V → V → ℤ}
    (hσ : G.IsOrientation σ) :
    G.IsSkewAdjMatrix (skewAdjMatrix ℝ σ) :=
  ⟨hσ.transpose_skewAdjMatrix ℝ,
   fun i j hij ↦ by
     rcases hσ.eq_one_or_neg_one_of_adj hij with h | h <;> simp [h],
   fun i j hij ↦ by simp [hσ.eq_zero_of_not_adj hij]⟩

/-- A real matrix `S` is a skew adjacency matrix of `G` if and only if it is the real skew
adjacency matrix of some integer orientation `σ` of `G`. -/
theorem isSkewAdjMatrix_iff_exists_isOrientation {G : SimpleGraph V} {S : Matrix V V ℝ} :
    G.IsSkewAdjMatrix S ↔ ∃ σ, G.IsOrientation σ ∧ S = skewAdjMatrix ℝ σ :=
  ⟨fun hS ↦ ⟨matrixToSignFn S, hS.isOrientation_matrixToSignFn,
    hS.skewAdjMatrix_matrixToSignFn.symm⟩,
   fun ⟨_, hσ, hEq⟩ ↦ hEq ▸ hσ.isSkewAdjMatrix⟩

/-- A real matrix `S` is a skew adjacency matrix of `G` if and only if `Sᵀ = -S` and
`|S i j| = G.adjMatrix ℝ i j` for all `i, j`. -/
theorem isSkewAdjMatrix_iff_transpose_and_abs {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Matrix V V ℝ} :
    G.IsSkewAdjMatrix S ↔ Sᵀ = -S ∧ ∀ i j, |S i j| = G.adjMatrix ℝ i j := by
  refine ⟨fun hS ↦ ⟨hS.1, hS.abs_apply⟩, fun ⟨hT, habs⟩ ↦ ⟨hT, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · have h := habs i j
    simp only [adjMatrix_apply, hij, ↓reduceIte, abs_eq (zero_le_one' ℝ)] at h
    exact h
  · have h := habs i j
    simp only [adjMatrix_apply, hij, ↓reduceIte, abs_eq_zero] at h
    exact h

/-- A real matrix `S` is a skew adjacency matrix of `G` if and only if `Sᵀ = -S` and
`(S i j) ^ 2 = G.adjMatrix ℝ i j` for all `i, j`. -/
theorem isSkewAdjMatrix_iff_transpose_and_sq {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Matrix V V ℝ} :
    G.IsSkewAdjMatrix S ↔ Sᵀ = -S ∧ ∀ i j, (S i j) ^ 2 = G.adjMatrix ℝ i j := by
  refine ⟨fun hS ↦ ⟨hS.1, fun i j ↦ ?_⟩, fun ⟨hT, hsq⟩ ↦ ⟨hT, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · by_cases hij : G.Adj i j
    · rcases hS.eq_one_or_neg_one_of_adj hij with h | h <;> simp [hij, h]
    · simp [hij, hS.eq_zero_of_not_adj hij]
  · have h := hsq i j
    simp only [adjMatrix_apply, hij, ↓reduceIte] at h
    exact sq_eq_one_iff.mp h
  · have h := hsq i j
    simp only [adjMatrix_apply, hij, ↓reduceIte] at h
    exact sq_eq_zero_iff.mp h

/-- Reindexing a skew adjacency matrix along a graph isomorphism `e : G ≃g H` yields a skew
adjacency matrix of `H`. -/
theorem Iso.isSkewAdjMatrix_reindex {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S) :
    H.IsSkewAdjMatrix (Matrix.reindex e.toEquiv e.toEquiv S) := by
  refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · ext i j
    rw [transpose_apply, Matrix.neg_apply, Matrix.reindex_apply, submatrix_apply, submatrix_apply,
      hS.apply_symm]
  · exact hS.eq_one_or_neg_one_of_adj (e.symm.map_rel_iff.mpr hij)
  · exact hS.eq_zero_of_not_adj (fun h ↦ hij (e.symm.map_rel_iff.mp h))

/-- A canonical real skew adjacency matrix of an arbitrary simple graph `G`, induced by
`SimpleGraph.defaultSignOrientation G`. -/
noncomputable def defaultSkewAdjMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  skewAdjMatrix ℝ G.defaultSignOrientation

/-- Definitional unfolding of `SimpleGraph.defaultSkewAdjMatrix`. -/
theorem defaultSkewAdjMatrix_def (G : SimpleGraph V) :
    G.defaultSkewAdjMatrix = skewAdjMatrix ℝ G.defaultSignOrientation :=
  rfl

/-- `SimpleGraph.defaultSkewAdjMatrix G` is a skew adjacency matrix of `G`. -/
theorem isSkewAdjMatrix_defaultSkewAdjMatrix (G : SimpleGraph V) :
    G.IsSkewAdjMatrix G.defaultSkewAdjMatrix :=
  G.isOrientation_defaultSignOrientation.isSkewAdjMatrix

/-- Every simple graph admits at least one real skew adjacency matrix. -/
theorem nonempty_setOf_isSkewAdjMatrix (G : SimpleGraph V) :
    ({S : Matrix V V ℝ | G.IsSkewAdjMatrix S}).Nonempty :=
  ⟨G.defaultSkewAdjMatrix, G.isSkewAdjMatrix_defaultSkewAdjMatrix⟩

/-- A simple graph on a finite vertex type admits only finitely many real skew adjacency
matrices. -/
theorem finite_setOf_isSkewAdjMatrix [Finite V] (G : SimpleGraph V) :
    ({S : Matrix V V ℝ | G.IsSkewAdjMatrix S}).Finite := by
  refine ((G.finite_setOf_isOrientation).image (skewAdjMatrix ℝ)).subset ?_
  intro S hS
  obtain ⟨σ, hσ, rfl⟩ := isSkewAdjMatrix_iff_exists_isOrientation.mp hS
  exact ⟨σ, hσ, rfl⟩

/-- The zero matrix is the unique skew adjacency matrix of the edgeless graph `⊥`. -/
theorem isSkewAdjMatrix_bot_iff {S : Matrix V V ℝ} :
    (⊥ : SimpleGraph V).IsSkewAdjMatrix S ↔ S = 0 := by
  refine ⟨fun hS ↦ ?_, fun hEq ↦ ?_⟩
  · ext i j
    exact hS.eq_zero_of_not_adj (by simp)
  · subst hEq
    exact ⟨by simp, fun _ _ h ↦ False.elim h, fun _ _ _ ↦ rfl⟩

/-- Positive witness on `Fin 2`: the standard $2 \times 2$ antisymmetric sign matrix is a skew
adjacency matrix of `⊤` (`K₂`). -/
theorem isSkewAdjMatrix_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsSkewAdjMatrix
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 0 then -1
        else 0) := by
  refine ⟨?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all

/-- Negative witness on `Fin 3`: the all-ones matrix is not a skew adjacency matrix of `⊤` (`K₃`).
-/
theorem not_isSkewAdjMatrix_ones_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsSkewAdjMatrix (Matrix.of fun _ _ ↦ (1 : ℝ)) := by
  intro hS
  have h0 : (1 : ℝ) = 0 := hS.diag_zero 0
  exact one_ne_zero h0

end SimpleGraph

/-! ### Skew Characteristic Polynomial Coefficients -/

namespace Matrix

variable {V R : Type*}

/-- The `k`-th skew characteristic polynomial coefficient of a square matrix `S : Matrix V V R`,
defined as the coefficient of `X ^ (Fintype.card V - k)` in `S.charpoly` when `k ≤ Fintype.card V`,
and `0` when `Fintype.card V < k` (guarding against `ℕ` subtraction clamping). -/
noncomputable def skewCharpolyCoeff [Fintype V] [DecidableEq V] [CommRing R]
    (S : Matrix V V R) (k : ℕ) : R :=
  if k ≤ Fintype.card V then S.charpoly.coeff (Fintype.card V - k) else 0

/-- Definitional unfolding of `Matrix.skewCharpolyCoeff`. -/
theorem skewCharpolyCoeff_def [Fintype V] [DecidableEq V] [CommRing R]
    (S : Matrix V V R) (k : ℕ) :
    S.skewCharpolyCoeff k =
      if k ≤ Fintype.card V then S.charpoly.coeff (Fintype.card V - k) else 0 :=
  rfl

/-- Evaluation of `Matrix.skewCharpolyCoeff` in the in-range regime `k ≤ Fintype.card V`. -/
theorem skewCharpolyCoeff_of_le [Fintype V] [DecidableEq V] [CommRing R]
    (S : Matrix V V R) {k : ℕ} (hk : k ≤ Fintype.card V) :
    S.skewCharpolyCoeff k = S.charpoly.coeff (Fintype.card V - k) := by
  simp [skewCharpolyCoeff, hk]

/-- Evaluation of `Matrix.skewCharpolyCoeff` above the matrix dimension (`Fintype.card V < k`). -/
@[simp, grind =]
theorem skewCharpolyCoeff_of_gt [Fintype V] [DecidableEq V] [CommRing R]
    (S : Matrix V V R) {k : ℕ} (hk : Fintype.card V < k) :
    S.skewCharpolyCoeff k = 0 := by
  simp [skewCharpolyCoeff, Nat.not_le_of_gt hk]

/-- The `0`-th skew characteristic polynomial coefficient equals `1` (monicity of `charpoly`). -/
@[simp]
theorem skewCharpolyCoeff_zero [Fintype V] [DecidableEq V] [CommRing R]
    (S : Matrix V V R) :
    S.skewCharpolyCoeff 0 = 1 := by
  nontriviality R
  rw [skewCharpolyCoeff_of_le S (Nat.zero_le _), Nat.sub_zero, ← S.charpoly_natDegree_eq_dim]
  exact S.charpoly_monic.leadingCoeff

/-- Expansion of `S.charpoly` in terms of `Matrix.skewCharpolyCoeff`. -/
theorem charpoly_eq_sum_skewCharpolyCoeff [Fintype V] [DecidableEq V] [CommRing R]
    (S : Matrix V V R) :
    S.charpoly =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        C (S.skewCharpolyCoeff k) * X ^ (Fintype.card V - k) := by
  nontriviality R
  ext m
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m ≤ Fintype.card V
  · rw [Finset.sum_eq_single (Fintype.card V - m)]
    · simp [skewCharpolyCoeff_of_le S (Nat.sub_le _ _), Nat.sub_sub_self hm]
    · intro k hk hne
      rw [coeff_C_mul_X_pow]
      have hk' : k ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne' : m ≠ Fintype.card V - k := fun h ↦ hne (by omega)
      simp [hne']
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)))
  · have hdeg : S.charpoly.natDegree < m := by
      rw [S.charpoly_natDegree_eq_dim]
      omega
    rw [coeff_eq_zero_of_natDegree_lt hdeg]
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [coeff_C_mul_X_pow]
    have hne : m ≠ Fintype.card V - k := by omega
    simp [hne]

/-- Two square matrices have the same characteristic polynomial if and only if all of their skew
characteristic polynomial coefficients agree. -/
theorem charpoly_eq_iff_skewCharpolyCoeff_eq [Fintype V] [DecidableEq V] [CommRing R]
    (S T : Matrix V V R) :
    S.charpoly = T.charpoly ↔ ∀ k, S.skewCharpolyCoeff k = T.skewCharpolyCoeff k := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · by_cases hk : k ≤ Fintype.card V
    · rw [skewCharpolyCoeff_of_le S hk, skewCharpolyCoeff_of_le T hk, h]
    · have hgt : Fintype.card V < k := Nat.lt_of_not_le hk
      rw [skewCharpolyCoeff_of_gt S hgt, skewCharpolyCoeff_of_gt T hgt]
  · rw [S.charpoly_eq_sum_skewCharpolyCoeff, T.charpoly_eq_sum_skewCharpolyCoeff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h k]

/-- Principal-minor expansion of `Matrix.skewCharpolyCoeff`: for every `k ≤ Fintype.card V`,
`S.skewCharpolyCoeff k` equals `(-1)^k` times the sum of all `k × k` principal minors of `S`. -/
theorem skewCharpolyCoeff_eq_sum_minors [Fintype V] [DecidableEq V] [CommRing R]
    (S : Matrix V V R) {k : ℕ} (hk : k ≤ Fintype.card V) :
    S.skewCharpolyCoeff k =
      (-1) ^ k * ∑ s ∈ Finset.univ.powersetCard k,
        (S.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det := by
  rw [skewCharpolyCoeff_of_le S hk]
  exact charpoly_coeff_eq_sum_minors S k hk

/-- Every odd-indexed characteristic polynomial coefficient of an alternating matrix over any
commutative ring vanishes. -/
theorem IsAlternating.skewCharpolyCoeff_eq_zero_of_odd [Fintype V] [DecidableEq V] [CommRing R]
    {S : Matrix V V R} (hS : S.IsAlternating) {k : ℕ} (hk : Odd k) :
    S.skewCharpolyCoeff k = 0 := by
  by_cases hle : k ≤ Fintype.card V
  · rw [skewCharpolyCoeff_eq_sum_minors S hle]
    have hsum : ∑ s ∈ Finset.univ.powersetCard k,
        (S.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hcard : Odd (Fintype.card s) := by
        rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
        exact hk
      exact (hS.submatrix Subtype.val).det_eq_zero_of_odd hcard
    rw [hsum, mul_zero]
  · exact skewCharpolyCoeff_of_gt S (Nat.lt_of_not_le hle)

/-- Whenever doubling is injective at zero in `R`, every odd-indexed characteristic polynomial
coefficient of a skew-symmetric matrix `Sᵀ = -S` vanishes. -/
theorem skewCharpolyCoeff_eq_zero_of_transpose_eq_neg_of_odd [Fintype V] [DecidableEq V]
    [CommRing R] {S : Matrix V V R} (h2 : ∀ x : R, x + x = 0 → x = 0)
    (hS : Sᵀ = -S) {k : ℕ} (hk : Odd k) :
    S.skewCharpolyCoeff k = 0 :=
  ((isAlternating_iff_transpose_eq_neg h2 S).mpr hS).skewCharpolyCoeff_eq_zero_of_odd hk

end Matrix

namespace SimpleGraph

variable {V W : Type*}

/-- Every odd-indexed skew characteristic polynomial coefficient of a skew adjacency matrix
vanishes. -/
theorem IsSkewAdjMatrix.skewCharpolyCoeff_eq_zero_of_odd [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Matrix V V ℝ} (hS : G.IsSkewAdjMatrix S) {k : ℕ} (hk : Odd k) :
    S.skewCharpolyCoeff k = 0 :=
  hS.isAlternating.skewCharpolyCoeff_eq_zero_of_odd hk

/-- Two skew adjacency matrices (possibly of different graphs on the same vertex set) have the same
characteristic polynomial if and only if all of their even-indexed skew characteristic polynomial
coefficients agree. -/
theorem IsSkewAdjMatrix.charpoly_eq_iff_skewCharpolyCoeff_eq_of_even [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {S T : Matrix V V ℝ}
    (hS : G.IsSkewAdjMatrix S) (hT : H.IsSkewAdjMatrix T) :
    S.charpoly = T.charpoly ↔ ∀ k, Even k → S.skewCharpolyCoeff k = T.skewCharpolyCoeff k := by
  rw [Matrix.charpoly_eq_iff_skewCharpolyCoeff_eq]
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  rcases Nat.even_or_odd k with hev | hodd
  · exact h k hev
  · rw [hS.skewCharpolyCoeff_eq_zero_of_odd hodd, hT.skewCharpolyCoeff_eq_zero_of_odd hodd]

/-! ### Odd-Cycle Graphs -/

/-- A simple graph `G` is an *odd-cycle graph* if it contains no cycle of even length (equivalently,
every cycle in `G` has odd length). -/
def IsOddCycleGraph (G : SimpleGraph V) : Prop :=
  ∀ ⦃u : V⦄ (w : G.Walk u u), w.IsCycle → ¬ Even w.length

/-- Definitional unfolding of `SimpleGraph.IsOddCycleGraph`. -/
theorem isOddCycleGraph_def (G : SimpleGraph V) :
    G.IsOddCycleGraph = (∀ ⦃u : V⦄ (w : G.Walk u u), w.IsCycle → ¬ Even w.length) :=
  rfl

/-- Characterization of `SimpleGraph.IsOddCycleGraph`: every cycle in `G` has odd length. -/
theorem isOddCycleGraph_iff {G : SimpleGraph V} :
    G.IsOddCycleGraph ↔ ∀ ⦃u : V⦄ (w : G.Walk u u), w.IsCycle → Odd w.length := by
  simp only [IsOddCycleGraph, Nat.not_even_iff_odd]

namespace IsOddCycleGraph

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every cycle in an odd-cycle graph fails to have even length. -/
theorem not_even (hG : G.IsOddCycleGraph) {u : V} {w : G.Walk u u} (hw : w.IsCycle) :
    ¬ Even w.length :=
  hG w hw

/-- Every cycle in an odd-cycle graph has odd length. -/
theorem odd_length (hG : G.IsOddCycleGraph) {u : V} {w : G.Walk u u} (hw : w.IsCycle) :
    Odd w.length :=
  Nat.not_even_iff_odd.mp (hG w hw)

/-- A graph admitting an injective homomorphism into an odd-cycle graph is an odd-cycle graph. -/
theorem comap (f : G →g H) (hinj : Function.Injective f) (hH : H.IsOddCycleGraph) :
    G.IsOddCycleGraph := by
  intro u w hw
  have hmap : (w.map f).IsCycle := hw.map hinj
  simpa only [Walk.length_map] using hH (w.map f) hmap

/-- A graph embedding into an odd-cycle graph is an odd-cycle graph. -/
theorem embedding (f : G ↪g H) (hH : H.IsOddCycleGraph) : G.IsOddCycleGraph :=
  hH.comap f f.injective

/-- Every induced subgraph of an odd-cycle graph is an odd-cycle graph. -/
theorem induce (hG : G.IsOddCycleGraph) (s : Set V) : (G.induce s).IsOddCycleGraph :=
  hG.embedding (SimpleGraph.Embedding.induce s)

/-- Every subgraph of an odd-cycle graph is an odd-cycle graph. -/
theorem subgraph (hG : G.IsOddCycleGraph) (K : G.Subgraph) : K.coe.IsOddCycleGraph :=
  hG.comap K.hom K.hom_injective

/-- Every spanning subgraph of an odd-cycle graph is an odd-cycle graph. -/
theorem anti {G' : SimpleGraph V} (hsub : G ≤ G') (hG' : G'.IsOddCycleGraph) :
    G.IsOddCycleGraph :=
  hG'.comap ⟨id, fun h ↦ hsub h⟩ Function.injective_id

end IsOddCycleGraph

/-- The edgeless graph `⊥` is vacuously an odd-cycle graph. -/
@[simp]
theorem isOddCycleGraph_bot : (⊥ : SimpleGraph V).IsOddCycleGraph :=
  fun _ _ hw ↦ (hw.ne_bot rfl).elim

/-- Isomorphic graphs are odd-cycle graphs simultaneously. -/
theorem Iso.isOddCycleGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsOddCycleGraph ↔ H.IsOddCycleGraph :=
  ⟨fun h ↦ h.embedding e.symm.toEmbedding, fun h ↦ h.embedding e.toEmbedding⟩

/-- Every acyclic graph (forest) is an odd-cycle graph. -/
theorem IsAcyclic.isOddCycleGraph {G : SimpleGraph V} (hG : G.IsAcyclic) : G.IsOddCycleGraph :=
  fun _ w hw ↦ (hG w hw).elim

/-- Every tree is an odd-cycle graph. -/
theorem IsTree.isOddCycleGraph {G : SimpleGraph V} (hG : G.IsTree) : G.IsOddCycleGraph :=
  hG.isAcyclic.isOddCycleGraph

/-- A simple graph is acyclic if and only if it has no odd cycles and no even cycles. -/
theorem isAcyclic_iff_forall_isCycle_even_and_isOddCycleGraph (G : SimpleGraph V) :
    G.IsAcyclic ↔ (∀ ⦃u : V⦄ (w : G.Walk u u), w.IsCycle → Even w.length) ∧ G.IsOddCycleGraph :=
  ⟨fun h ↦ ⟨fun _ w hw ↦ (h w hw).elim, h.isOddCycleGraph⟩,
   fun ⟨heven, hodd⟩ _ w hw ↦ hodd w hw (heven w hw)⟩

/-- A simple graph is acyclic if and only if it is both bipartite and an odd-cycle graph. -/
theorem isAcyclic_iff_isBipartite_and_isOddCycleGraph (G : SimpleGraph V) :
    G.IsAcyclic ↔ G.IsBipartite ∧ G.IsOddCycleGraph := by
  rw [G.isAcyclic_iff_forall_isCycle_even_and_isOddCycleGraph,
    G.isBipartite_iff_forall_isCycle_even]

/-- A simple graph is a tree if and only if it is connected, bipartite, and an odd-cycle graph. -/
theorem isTree_iff_connected_and_isBipartite_and_isOddCycleGraph (G : SimpleGraph V) :
    G.IsTree ↔ G.Connected ∧ G.IsBipartite ∧ G.IsOddCycleGraph := by
  rw [isTree_iff, G.isAcyclic_iff_isBipartite_and_isOddCycleGraph]

/-- Positive nontrivial witness: the triangle `⊤ : SimpleGraph (Fin 3)` (`K₃`) is an odd-cycle
graph (and contains a `3`-cycle). -/
theorem isOddCycleGraph_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsOddCycleGraph := by
  intro u w hw
  have hlen_ge : 3 ≤ w.length := hw.three_le_length
  have hnodup : w.support.tail.Nodup := hw.support_nodup
  have hcard : w.support.tail.length ≤ Fintype.card (Fin 3) := hnodup.length_le_card
  have htail_len : w.support.tail.length = w.length := by
    simp [Walk.length_support]
  rw [htail_len, Fintype.card_fin] at hcard
  have hlen : w.length = 3 := by omega
  rw [hlen]
  rintro ⟨k, hk⟩
  omega

/-- Negative witness: the `4`-cycle `cycleGraph 4` (`C₄`) is not an odd-cycle graph. -/
theorem not_isOddCycleGraph_cycleGraph_four : ¬ (cycleGraph 4).IsOddCycleGraph := by
  intro h
  have hcyc : (cycleGraph.cycle 1).IsCycle := cycleGraph.isCycle_cycle
  have hlen : (cycleGraph.cycle 1).length = 4 := cycleGraph.length_cycle
  have hev : Even (cycleGraph.cycle 1).length := by
    rw [hlen]
    exact ⟨2, rfl⟩
  exact h (cycleGraph.cycle 1) hcyc hev

end SimpleGraph
