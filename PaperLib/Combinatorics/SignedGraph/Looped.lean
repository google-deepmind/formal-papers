/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Signed Graphs, Balance, Antibalance, and Frustration

This module develops looped signed simple graphs on an arbitrary vertex type `V`, modeled via
`SimpleGraph.LoopedSignedGraph V` as unordered-pair assignments `weight : Sym2 V → Option ℤˣ`
allowing positive/negative edges and loops. It establishes the interaction-matrix interface, sign
negation, edge deletion, induced subgraphs, finite loop and edge counts, walk signs,
balance/antibalance duality, Harary's balance and antibalance characterizations on arbitrary vertex
types, the frustration and antibalancing indices, the quadratic antibalancing objective
`antibalancePhi`, and concrete finite witnesses on `Fin 3` and `Fin 4`.

## Main declarations

* `SimpleGraph.LoopedSignedGraph`, `SimpleGraph.LoopedSignedGraph.weightInt`,
  `SimpleGraph.LoopedSignedGraph.toSimpleGraph`, `SimpleGraph.LoopedSignedGraph.edgeSign`,
  `SimpleGraph.LoopedSignedGraph.matrixWeight`, `SimpleGraph.LoopedSignedGraph.interactionMatrix`,
  `SimpleGraph.LoopedSignedGraph.loopWeight`, `SimpleGraph.LoopedSignedGraph.loopWeight_mem`,
  `SimpleGraph.LoopedSignedGraph.ofSimpleGraph`, `SimpleGraph.LoopedSignedGraph.ofMatrix`,
  `SimpleGraph.LoopedSignedGraph.interactionMatrix_ofMatrix`,
  `SimpleGraph.LoopedSignedGraph.ofMatrix_interactionMatrix`:
  signed graph carrier, projections to simple graphs and `{-1, 0, 1}` interaction matrices, and
  canonical constructors.
* `SimpleGraph.LoopedSignedGraph.instNeg`, `SimpleGraph.LoopedSignedGraph.deleteEdges`,
  `SimpleGraph.LoopedSignedGraph.induce`, `SimpleGraph.LoopedSignedGraph.toSimpleGraph_neg`,
  `SimpleGraph.LoopedSignedGraph.neg_neg`, `SimpleGraph.LoopedSignedGraph.loopWeight_neg`,
  `SimpleGraph.LoopedSignedGraph.matrixWeight_neg_of_ne`,
  `SimpleGraph.LoopedSignedGraph.toSimpleGraph_deleteEdges`,
  `SimpleGraph.LoopedSignedGraph.loopWeight_deleteEdges`,
  `SimpleGraph.LoopedSignedGraph.toSimpleGraph_induce`,
  `SimpleGraph.LoopedSignedGraph.matrixWeight_induce`,
  `SimpleGraph.LoopedSignedGraph.loopWeight_induce`:
  sign negation, edge deletion, induced signed subgraphs, and preservation laws.
* `SimpleGraph.LoopedSignedGraph.dPos`, `SimpleGraph.LoopedSignedGraph.dNeg`,
  `SimpleGraph.LoopedSignedGraph.numEdges`,
  `SimpleGraph.LoopedSignedGraph.sum_diag_interactionMatrix_eq`,
  `SimpleGraph.LoopedSignedGraph.dPos_neg`, `SimpleGraph.LoopedSignedGraph.dNeg_neg`,
  `SimpleGraph.LoopedSignedGraph.numEdges_neg`:
  finite loop/edge counts and the interaction-matrix trace formula.
* `SimpleGraph.LoopedSignedGraph.walkSign`, `SimpleGraph.LoopedSignedGraph.walkSign_nil`,
  `SimpleGraph.LoopedSignedGraph.walkSign_cons`, `SimpleGraph.LoopedSignedGraph.walkSign_append`,
  `SimpleGraph.LoopedSignedGraph.walkSign_reverse`, `SimpleGraph.LoopedSignedGraph.walkSign_neg`,
  `SimpleGraph.LoopedSignedGraph.IsBalanced`, `SimpleGraph.LoopedSignedGraph.IsAntibalanced`,
  `SimpleGraph.LoopedSignedGraph.isAntibalanced_iff_neg_isBalanced`,
  `SimpleGraph.LoopedSignedGraph.isBalanced_iff_exists_coloring`,
  `SimpleGraph.LoopedSignedGraph.isAntibalanced_iff_exists_coloring`:
  walk signs, balance/antibalance duality, and Harary's theorems on arbitrary vertex types.
* `SimpleGraph.LoopedSignedGraph.frustrationIndex`,
  `SimpleGraph.LoopedSignedGraph.antibalanceIndex`,
  `SimpleGraph.LoopedSignedGraph.antibalanceIndex_eq_frustrationIndex_neg`,
  `SimpleGraph.LoopedSignedGraph.antibalanceFrustratedEdges`,
  `SimpleGraph.LoopedSignedGraph.antibalanceIndex_le_card_frustrated`,
  `SimpleGraph.LoopedSignedGraph.exists_coloring_card_frustrated_eq_antibalanceIndex`,
  `SimpleGraph.LoopedSignedGraph.antibalancePhi`,
  `SimpleGraph.LoopedSignedGraph.two_mul_antibalancePhi_eq_sum`,
  `SimpleGraph.LoopedSignedGraph.antibalancePhi_eq_numEdges_sub_two_mul_card`,
  `SimpleGraph.LoopedSignedGraph.antibalancePhi_le`,
  `SimpleGraph.LoopedSignedGraph.exists_coloring_antibalancePhi_eq`:
  frustration/antibalancing indices and quadratic optimization equivalence.
* Concrete witnesses on `Fin 3` and `Fin 4`: `SimpleGraph.LoopedSignedGraph.posTriangle`,
  `SimpleGraph.LoopedSignedGraph.posFourCycle`, `SimpleGraph.LoopedSignedGraph.posCompleteFour`,
  `SimpleGraph.LoopedSignedGraph.frustratedFourCycle`,
  `SimpleGraph.LoopedSignedGraph.antibalancedTriangle`,
  and `SimpleGraph.LoopedSignedGraph.mixedLoopMatrixGraph`.

## References

* Eric Goles, Pedro Montealegre, Martín Ríos-Wilson, Sylvain Sené, *Dynamical Stability of
  Threshold Networks over Undirected Signed Graphs*, arXiv:2309.01854 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-- A signed graph on a vertex type `V`, assigning an optional sign in `ℤˣ` to each unordered pair
`Sym2 V` (allowing signed edges on non-diagonal pairs and signed loops on diagonal pairs). -/
@[ext]
structure LoopedSignedGraph (V : Type*) where
  /-- The signed weight on unordered vertex pairs: `some 1` (positive), `some (-1)` (negative),
  or `none` (absent). -/
  weight : Sym2 V → Option ℤˣ

namespace LoopedSignedGraph

private lemma units_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private lemma units_neg_pow_mul_self (n : ℕ) : (-1 : ℤˣ) ^ n * (-1 : ℤˣ) ^ n = 1 := by
  rw [← mul_pow, show (-1 : ℤˣ) * (-1 : ℤˣ) = 1 from rfl, one_pow]

private lemma units_ne_neg (u : ℤˣ) : u ≠ -u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-! ### 1. Weight Encoding, Underlying Graph, and Interaction Matrices -/

section Core

variable {V : Type*}

/-- Convert an optional unit `ℤˣ` into an integer weight in `{-1, 0, 1}`. -/
def weightInt (o : Option ℤˣ) : ℤ := o.elim 0 Units.val

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.weightInt`. -/
lemma weightInt_def (o : Option ℤˣ) : weightInt o = o.elim 0 Units.val := rfl

@[simp, grind =] lemma weightInt_none : weightInt none = 0 := rfl

@[simp, grind =] lemma weightInt_some (u : ℤˣ) : weightInt (some u) = (u : ℤ) := rfl

/-- Every value of `weightInt` belongs to `{1, -1, 0}`. -/
theorem weightInt_mem (o : Option ℤˣ) :
    weightInt o = 1 ∨ weightInt o = -1 ∨ weightInt o = 0 := by
  cases o with
  | none => exact Or.inr (Or.inr rfl)
  | some u =>
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

@[simp, grind =]
lemma weightInt_map_neg (o : Option ℤˣ) : weightInt (o.map (-·)) = -weightInt o := by
  cases o <;> simp

/-- The underlying simple graph of a signed graph `G`, whose edges are the distinct vertex pairs
with a present (`isSome`) weight. -/
def toSimpleGraph (G : LoopedSignedGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.weight s(u, v)).isSome
  symm.symm u v h := ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩
  loopless.irrefl v h := h.1 rfl

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.toSimpleGraph`. -/
lemma toSimpleGraph_def (G : LoopedSignedGraph V) :
    G.toSimpleGraph =
      { Adj := fun u v ↦ u ≠ v ∧ (G.weight s(u, v)).isSome
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
lemma toSimpleGraph_adj (G : LoopedSignedGraph V) (u v : V) :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ (G.weight s(u, v)).isSome := Iff.rfl

@[simp]
lemma mem_edgeSet_toSimpleGraph (G : LoopedSignedGraph V) (e : Sym2 V) :
    e ∈ G.toSimpleGraph.edgeSet ↔ ¬ e.IsDiag ∧ (G.weight e).isSome := by
  cases e using Sym2.ind with | _ u v => simp [toSimpleGraph_adj]

/-- The edge sign `G.edgeSign e : ℤˣ`, recovering the sign on present pairs and defaulting to `1`
on absent pairs. -/
def edgeSign (G : LoopedSignedGraph V) (e : Sym2 V) : ℤˣ := (G.weight e).getD 1

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.edgeSign`. -/
lemma edgeSign_def (G : LoopedSignedGraph V) (e : Sym2 V) :
    G.edgeSign e = (G.weight e).getD 1 := rfl

/-- Integer matrix entry `G.matrixWeight i j : ℤ` associated with the pair `s(i, j)`. -/
def matrixWeight (G : LoopedSignedGraph V) (i j : V) : ℤ := weightInt (G.weight s(i, j))

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.matrixWeight`. -/
lemma matrixWeight_def (G : LoopedSignedGraph V) (i j : V) :
    G.matrixWeight i j = weightInt (G.weight s(i, j)) := rfl

@[grind =]
lemma matrixWeight_symm (G : LoopedSignedGraph V) (i j : V) :
    G.matrixWeight j i = G.matrixWeight i j := by
  simp [matrixWeight_def, Sym2.eq_swap]

/-- On adjacent vertices, `G.matrixWeight i j` equals the integer coercion of `G.edgeSign s(i, j)`.
-/
theorem matrixWeight_eq_edgeSign_of_adj (G : LoopedSignedGraph V) {i j : V}
    (h : G.toSimpleGraph.Adj i j) : G.matrixWeight i j = (G.edgeSign s(i, j) : ℤ) := by
  rw [toSimpleGraph_adj] at h
  cases hw : G.weight s(i, j) with
  | none => simp [hw] at h
  | some u => simp [matrixWeight_def, edgeSign_def, hw]

/-- Off the diagonal and outside `G.toSimpleGraph`, `G.matrixWeight i j` vanishes. -/
theorem matrixWeight_eq_zero_of_ne_of_not_adj (G : LoopedSignedGraph V) {i j : V} (hne : i ≠ j)
    (h : ¬ G.toSimpleGraph.Adj i j) : G.matrixWeight i j = 0 := by
  rw [toSimpleGraph_adj] at h
  cases hw : G.weight s(i, j) with
  | none => simp [matrixWeight_def, hw]
  | some u => exact False.elim (h ⟨hne, by simp [hw]⟩)

/-- The `V × V` integer interaction matrix `G.interactionMatrix` with entries in `{-1, 0, 1}`. -/
def interactionMatrix (G : LoopedSignedGraph V) : Matrix V V ℤ := Matrix.of G.matrixWeight

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.interactionMatrix`. -/
lemma interactionMatrix_def (G : LoopedSignedGraph V) :
    G.interactionMatrix = Matrix.of G.matrixWeight := rfl

@[simp, grind =]
lemma interactionMatrix_apply (G : LoopedSignedGraph V) (i j : V) :
    G.interactionMatrix i j = G.matrixWeight i j := rfl

/-- The interaction matrix of any signed graph is symmetric. -/
theorem isSymm_interactionMatrix (G : LoopedSignedGraph V) : G.interactionMatrix.IsSymm :=
  Matrix.ext fun i j ↦ G.matrixWeight_symm i j

/-- Every entry of `G.interactionMatrix` lies in `{1, -1, 0}`. -/
theorem interactionMatrix_mem (G : LoopedSignedGraph V) (i j : V) :
    G.interactionMatrix i j = 1 ∨ G.interactionMatrix i j = -1 ∨ G.interactionMatrix i j = 0 :=
  weightInt_mem _

/-- The diagonal loop weight of `G` at vertex `v`, taking values in `{-1, 0, 1}`. -/
def loopWeight (G : LoopedSignedGraph V) (v : V) : ℤ := G.matrixWeight v v

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.loopWeight`. -/
lemma loopWeight_def (G : LoopedSignedGraph V) (v : V) : G.loopWeight v = G.matrixWeight v v := rfl

@[grind =]
lemma interactionMatrix_diag (G : LoopedSignedGraph V) (v : V) :
    G.interactionMatrix v v = G.loopWeight v := rfl

/-- Every loop weight of a signed graph lies in `{1, -1, 0}`. -/
theorem loopWeight_mem (G : LoopedSignedGraph V) (v : V) :
    G.loopWeight v = 1 ∨ G.loopWeight v = -1 ∨ G.loopWeight v = 0 :=
  weightInt_mem _

/-- Construct a signed graph from a simple graph `G`, an edge-sign function `sign : Sym2 V → ℤˣ`,
and a loop weight assignment `loop : V → Option ℤˣ`. -/
noncomputable def ofSimpleGraph (G : SimpleGraph V) (sign : Sym2 V → ℤˣ)
    (loop : V → Option ℤˣ) : LoopedSignedGraph V where
  weight e :=
    @dite _ e.IsDiag (Classical.propDecidable _) (fun h ↦ loop (e.diagElem h))
      (fun _ ↦ @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (some (sign e)) none)

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.ofSimpleGraph`. -/
lemma ofSimpleGraph_def (G : SimpleGraph V) (sign : Sym2 V → ℤˣ) (loop : V → Option ℤˣ) :
    ofSimpleGraph G sign loop =
      ⟨fun e ↦ @dite _ e.IsDiag (Classical.propDecidable _) (fun h ↦ loop (e.diagElem h))
        (fun _ ↦ @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (some (sign e)) none)⟩ :=
  rfl

@[simp, grind =]
theorem toSimpleGraph_ofSimpleGraph (G : SimpleGraph V) (sign : Sym2 V → ℤˣ)
    (loop : V → Option ℤˣ) : (ofSimpleGraph G sign loop).toSimpleGraph = G := by
  classical
  ext u v
  simp only [toSimpleGraph_adj, ofSimpleGraph]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Sym2.mk_isDiag_iff]

/-- On edges of `G`, `ofSimpleGraph G sign loop` has sign equal to `sign e`. -/
theorem edgeSign_ofSimpleGraph_of_mem {G : SimpleGraph V} {sign : Sym2 V → ℤˣ}
    {loop : V → Option ℤˣ} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (ofSimpleGraph G sign loop).edgeSign e = sign e := by
  classical
  have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he
  simp [edgeSign_def, ofSimpleGraph, hnd, he]

@[simp, grind =]
theorem loopWeight_ofSimpleGraph (G : SimpleGraph V) (sign : Sym2 V → ℤˣ)
    (loop : V → Option ℤˣ) (v : V) :
    (ofSimpleGraph G sign loop).loopWeight v = weightInt (loop v) := by
  classical
  simp [loopWeight_def, matrixWeight_def, ofSimpleGraph]

/-- Injectivity of `weightInt : Option ℤˣ → ℤ`. -/
private lemma weightInt_injective : Function.Injective weightInt := by
  intro o₁ o₂ h
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some u =>
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp at h
  | some u₁ =>
    cases o₂ with
    | none =>
      rcases Int.units_eq_one_or u₁ with rfl | rfl <;> simp at h
    | some u₂ =>
      rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or u₂ with rfl | rfl <;> simp at h ⊢

/-- Construct a signed graph from a symmetric integer matrix `W` whose entries lie in
`{1, -1, 0}`. -/
def ofMatrix (W : Matrix V V ℤ) (hsym : W.IsSymm)
    (hval : ∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) : LoopedSignedGraph V where
  weight := Sym2.lift
    ⟨fun i j ↦
      (if h1 : W i j = 1 then ⟨some 1, by simp [h1]⟩
       else if h2 : W i j = -1 then ⟨some (-1), by simp [h2]⟩
       else ⟨none, by rcases hval i j with h | h | h <;> simp_all⟩ :
         { o : Option ℤˣ // weightInt o = W i j }).val,
     fun i j ↦ by
       dsimp only
       have hij := hsym.apply i j
       split_ifs <;> simp_all⟩

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.ofMatrix`. -/
lemma ofMatrix_def (W : Matrix V V ℤ) (hsym : W.IsSymm)
    (hval : ∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) :
    ofMatrix W hsym hval =
      ⟨Sym2.lift ⟨fun i j ↦ if W i j = 1 then some 1 else if W i j = -1 then some (-1) else none,
        fun i j ↦ by simp [hsym.apply i j]⟩⟩ := by
  refine LoopedSignedGraph.ext (funext fun e ↦ ?_)
  cases e using Sym2.ind with | _ i j =>
    dsimp only [ofMatrix, Sym2.lift_mk]
    split_ifs <;> rfl

@[simp, grind =]
theorem interactionMatrix_ofMatrix (W : Matrix V V ℤ) (hsym : W.IsSymm)
    (hval : ∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) :
    (ofMatrix W hsym hval).interactionMatrix = W := by
  ext i j
  simp only [interactionMatrix_apply, matrixWeight_def, ofMatrix, Sym2.lift_mk]
  rcases hval i j with h | h | h <;> simp [h]

/-- Reconstructing a signed graph from its own interaction matrix recovers the original signed
graph. -/
@[simp]
theorem ofMatrix_interactionMatrix (G : LoopedSignedGraph V) :
    ofMatrix G.interactionMatrix G.isSymm_interactionMatrix G.interactionMatrix_mem = G := by
  refine LoopedSignedGraph.ext (funext fun e ↦ ?_)
  cases e using Sym2.ind with | _ i j =>
    apply weightInt_injective
    have hmat := congrFun (congrFun
      (interactionMatrix_ofMatrix G.interactionMatrix G.isSymm_interactionMatrix
        G.interactionMatrix_mem) i) j
    simpa [interactionMatrix_apply, matrixWeight_def] using hmat

end Core

/-! ### 2. Sign Negation, Edge Deletion, Induced Subgraphs, and Finite Counts -/

section Operations

variable {V : Type*}

/-- Sign negation `-G` negates all non-diagonal edge weights of `G` while preserving diagonal loop
weights. -/
noncomputable instance : Neg (LoopedSignedGraph V) where
  neg G := by
    classical
    exact ⟨fun e ↦ if e.IsDiag then G.weight e else (G.weight e).map (-·)⟩

@[simp]
lemma neg_weight_of_isDiag (G : LoopedSignedGraph V) {e : Sym2 V} (he : e.IsDiag) :
    (-G).weight e = G.weight e := by
  classical
  change (if e.IsDiag then G.weight e else (G.weight e).map (-·)) = G.weight e
  simp [he]

@[simp]
lemma neg_weight_of_not_isDiag (G : LoopedSignedGraph V) {e : Sym2 V} (he : ¬ e.IsDiag) :
    (-G).weight e = (G.weight e).map (-·) := by
  classical
  change (if e.IsDiag then G.weight e else (G.weight e).map (-·)) = (G.weight e).map (-·)
  simp [he]

@[grind =]
lemma neg_weight_diag (G : LoopedSignedGraph V) (v : V) : (-G).weight s(v, v) = G.weight s(v, v) :=
  neg_weight_of_isDiag G rfl

lemma neg_weight_of_ne (G : LoopedSignedGraph V) {u v : V} (h : u ≠ v) :
    (-G).weight s(u, v) = (G.weight s(u, v)).map (-·) :=
  neg_weight_of_not_isDiag G h

@[simp, grind =]
theorem toSimpleGraph_neg (G : LoopedSignedGraph V) : (-G).toSimpleGraph = G.toSimpleGraph := by
  ext u v
  simp only [toSimpleGraph_adj]
  by_cases huv : u = v
  · simp [huv]
  · simp [huv, neg_weight_of_ne G huv]

@[simp, grind =]
theorem neg_neg (G : LoopedSignedGraph V) : -(-G) = G := by
  refine LoopedSignedGraph.ext (funext fun e ↦ ?_)
  by_cases he : e.IsDiag
  · simp [he]
  · simp only [neg_weight_of_not_isDiag _ he]
    cases G.weight e <;> simp

@[simp, grind =]
theorem loopWeight_neg (G : LoopedSignedGraph V) (v : V) : (-G).loopWeight v = G.loopWeight v := by
  simp [loopWeight_def, matrixWeight_def]

@[simp, grind =]
theorem matrixWeight_neg_of_ne (G : LoopedSignedGraph V) {i j : V} (h : i ≠ j) :
    (-G).matrixWeight i j = -G.matrixWeight i j := by
  simp [matrixWeight_def, neg_weight_of_ne G h]

/-- On edges of `G.toSimpleGraph`, `(-G).edgeSign` negates `G.edgeSign`. -/
@[simp, grind =]
theorem edgeSign_neg_of_mem (G : LoopedSignedGraph V) {e : Sym2 V}
    (he : e ∈ G.toSimpleGraph.edgeSet) : (-G).edgeSign e = -G.edgeSign e := by
  rw [mem_edgeSet_toSimpleGraph] at he
  rw [edgeSign_def, neg_weight_of_not_isDiag G he.1]
  cases hw : G.weight e with
  | none => simp [hw] at he
  | some u => simp [edgeSign_def, hw]

/-- On adjacent vertices of `G.toSimpleGraph`, `(-G).edgeSign s(u, v)` negates
`G.edgeSign s(u, v)`. -/
@[grind =]
theorem edgeSign_neg_of_adj (G : LoopedSignedGraph V) {u v : V} (h : G.toSimpleGraph.Adj u v) :
    (-G).edgeSign s(u, v) = -G.edgeSign s(u, v) :=
  edgeSign_neg_of_mem G h

/-- Delete all non-diagonal edges belonging to `X` from `G`, preserving diagonal loop weights and
non-`X` edges. -/
noncomputable def deleteEdges (G : LoopedSignedGraph V) (X : Set (Sym2 V)) :
    LoopedSignedGraph V where
  weight e :=
    @ite _ (¬ e.IsDiag ∧ e ∈ X) (Classical.propDecidable _) none (G.weight e)

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.deleteEdges`. -/
lemma deleteEdges_def (G : LoopedSignedGraph V) (X : Set (Sym2 V)) :
    G.deleteEdges X =
      ⟨fun e ↦ @ite _ (¬ e.IsDiag ∧ e ∈ X) (Classical.propDecidable _) none (G.weight e)⟩ := rfl

@[simp]
lemma weight_deleteEdges_of_isDiag (G : LoopedSignedGraph V) (X : Set (Sym2 V)) {e : Sym2 V}
    (he : e.IsDiag) : (G.deleteEdges X).weight e = G.weight e := by
  dsimp only [deleteEdges]
  split_ifs with h
  · exact absurd he h.1
  · rfl

@[simp]
lemma weight_deleteEdges_of_not_mem (G : LoopedSignedGraph V) {X : Set (Sym2 V)} {e : Sym2 V}
    (he : e ∉ X) : (G.deleteEdges X).weight e = G.weight e := by
  dsimp only [deleteEdges]
  split_ifs with h
  · exact absurd h.2 he
  · rfl

@[simp]
lemma weight_deleteEdges_of_mem (G : LoopedSignedGraph V) {X : Set (Sym2 V)} {e : Sym2 V}
    (hnd : ¬ e.IsDiag) (he : e ∈ X) : (G.deleteEdges X).weight e = none := by
  dsimp only [deleteEdges]
  split_ifs with h
  · rfl
  · exact absurd ⟨hnd, he⟩ h

@[simp, grind =]
theorem deleteEdges_empty (G : LoopedSignedGraph V) : G.deleteEdges ∅ = G := by
  refine LoopedSignedGraph.ext (funext fun e ↦ ?_)
  simp

@[simp, grind =]
theorem toSimpleGraph_deleteEdges (G : LoopedSignedGraph V) (X : Set (Sym2 V)) :
    (G.deleteEdges X).toSimpleGraph = G.toSimpleGraph.deleteEdges X := by
  ext u v
  simp only [toSimpleGraph_adj, SimpleGraph.deleteEdges_adj]
  by_cases huv : u = v
  · simp [huv]
  · by_cases hx : s(u, v) ∈ X
    · simp [huv, hx]
    · simp [huv, hx]

@[simp, grind =]
theorem loopWeight_deleteEdges (G : LoopedSignedGraph V) (X : Set (Sym2 V)) (v : V) :
    (G.deleteEdges X).loopWeight v = G.loopWeight v := by
  simp [loopWeight_def, matrixWeight_def]

/-- Edge signs outside the deleted set `X` remain unchanged in `G.deleteEdges X`. -/
theorem edgeSign_deleteEdges_of_not_mem (G : LoopedSignedGraph V) {X : Set (Sym2 V)} {e : Sym2 V}
    (he : e ∉ X) : (G.deleteEdges X).edgeSign e = G.edgeSign e := by
  simp [edgeSign_def, he]

@[simp, grind =]
theorem deleteEdges_neg (G : LoopedSignedGraph V) (X : Set (Sym2 V)) :
    (-G).deleteEdges X = -(G.deleteEdges X) := by
  refine LoopedSignedGraph.ext (funext fun e ↦ ?_)
  by_cases he : e.IsDiag
  · simp [he]
  · by_cases hx : e ∈ X
    · simp [he, hx]
    · simp [he, hx]

/-- The induced signed subgraph of `G` on a vertex subset `S : Set V`. -/
def induce (G : LoopedSignedGraph V) (S : Set V) : LoopedSignedGraph S where
  weight e := G.weight (e.map Subtype.val)

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.induce`. -/
lemma induce_def (G : LoopedSignedGraph V) (S : Set V) :
    G.induce S = ⟨fun e ↦ G.weight (e.map Subtype.val)⟩ := rfl

@[simp, grind =]
lemma weight_induce (G : LoopedSignedGraph V) (S : Set V) (e : Sym2 S) :
    (G.induce S).weight e = G.weight (e.map Subtype.val) := rfl

@[simp, grind =]
theorem toSimpleGraph_induce (G : LoopedSignedGraph V) (S : Set V) :
    (G.induce S).toSimpleGraph = G.toSimpleGraph.induce S := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp [toSimpleGraph_adj, Subtype.ext_iff]

@[simp, grind =]
theorem matrixWeight_induce (G : LoopedSignedGraph V) (S : Set V) (i j : S) :
    (G.induce S).matrixWeight i j = G.matrixWeight i.val j.val := rfl

@[simp, grind =]
theorem loopWeight_induce (G : LoopedSignedGraph V) (S : Set V) (v : S) :
    (G.induce S).loopWeight v = G.loopWeight v.val := rfl

@[simp, grind =]
theorem edgeSign_induce (G : LoopedSignedGraph V) (S : Set V) (e : Sym2 S) :
    (G.induce S).edgeSign e = G.edgeSign (e.map Subtype.val) := rfl

/-- Number of vertices carrying a positive loop (`loopWeight v = 1`) in a finite signed graph. -/
def dPos (G : LoopedSignedGraph V) [Fintype V] : ℕ :=
  (Finset.univ.filter fun v : V ↦ G.loopWeight v = 1).card

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.dPos`. -/
lemma dPos_def (G : LoopedSignedGraph V) [Fintype V] :
    G.dPos = (Finset.univ.filter fun v : V ↦ G.loopWeight v = 1).card := rfl

/-- Number of vertices carrying a negative loop (`loopWeight v = -1`) in a finite signed graph. -/
def dNeg (G : LoopedSignedGraph V) [Fintype V] : ℕ :=
  (Finset.univ.filter fun v : V ↦ G.loopWeight v = -1).card

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.dNeg`. -/
lemma dNeg_def (G : LoopedSignedGraph V) [Fintype V] :
    G.dNeg = (Finset.univ.filter fun v : V ↦ G.loopWeight v = -1).card := rfl

/-- Number of edges of the underlying simple graph `G.toSimpleGraph` on a finite vertex type. -/
noncomputable def numEdges (G : LoopedSignedGraph V) [Fintype V] : ℕ := by
  classical
  exact G.toSimpleGraph.edgeFinset.card

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.numEdges` as the cardinality of
`G.toSimpleGraph.edgeSet`. -/
theorem numEdges_eq_natCard (G : LoopedSignedGraph V) [Fintype V] :
    G.numEdges = Nat.card G.toSimpleGraph.edgeSet := by
  classical
  change G.toSimpleGraph.edgeFinset.card = _
  rw [← SimpleGraph.card_edgeSet, Nat.card_eq_fintype_card]

/-- Equivalence between `G.numEdges` and `G.toSimpleGraph.edgeFinset.card` for any
`Fintype G.toSimpleGraph.edgeSet` instance. -/
theorem numEdges_eq_card_edgeFinset (G : LoopedSignedGraph V) [Fintype V]
    [Fintype G.toSimpleGraph.edgeSet] : G.numEdges = G.toSimpleGraph.edgeFinset.card := by
  rw [numEdges_eq_natCard, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]

/-- The trace of the interaction matrix equals `dPos - dNeg`. -/
theorem sum_diag_interactionMatrix_eq (G : LoopedSignedGraph V) [Fintype V] :
    ∑ i : V, G.interactionMatrix i i = (G.dPos : ℤ) - (G.dNeg : ℤ) := by
  have hdPos : (G.dPos : ℤ) = ∑ i : V, if G.loopWeight i = 1 then (1 : ℤ) else 0 := by
    rw [dPos_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : G.loopWeight i = 1 <;> simp [h]
  have hdNeg : (G.dNeg : ℤ) = ∑ i : V, if G.loopWeight i = -1 then (1 : ℤ) else 0 := by
    rw [dNeg_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : G.loopWeight i = -1 <;> simp [h]
  rw [hdPos, hdNeg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [interactionMatrix_diag]
  rcases G.loopWeight_mem i with h | h | h <;> simp [h]

@[simp, grind =]
theorem dPos_neg (G : LoopedSignedGraph V) [Fintype V] : (-G).dPos = G.dPos := by
  simp [dPos_def]

@[simp, grind =]
theorem dNeg_neg (G : LoopedSignedGraph V) [Fintype V] : (-G).dNeg = G.dNeg := by
  simp [dNeg_def]

@[simp, grind =]
theorem numEdges_neg (G : LoopedSignedGraph V) [Fintype V] : (-G).numEdges = G.numEdges := by
  simp [numEdges_eq_natCard]

end Operations

/-! ### 3. Walk Signs, Balance, Antibalance, and Harary's Theorems -/

section Balance

variable {V : Type*}

/-- The sign of a walk `w` in `G.toSimpleGraph`, given by the product of `G.edgeSign` along its
edges. -/
def walkSign (G : LoopedSignedGraph V) {u v : V} (w : G.toSimpleGraph.Walk u v) : ℤˣ :=
  (w.edges.map G.edgeSign).prod

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.walkSign`. -/
lemma walkSign_def (G : LoopedSignedGraph V) {u v : V} (w : G.toSimpleGraph.Walk u v) :
    G.walkSign w = (w.edges.map G.edgeSign).prod := rfl

@[simp, grind =]
theorem walkSign_nil (G : LoopedSignedGraph V) (u : V) :
    G.walkSign (SimpleGraph.Walk.nil : G.toSimpleGraph.Walk u u) = 1 := rfl

@[simp, grind =]
theorem walkSign_cons (G : LoopedSignedGraph V) {u v w : V} (h : G.toSimpleGraph.Adj u v)
    (p : G.toSimpleGraph.Walk v w) :
    G.walkSign (SimpleGraph.Walk.cons h p) = G.edgeSign s(u, v) * G.walkSign p := rfl

@[simp]
lemma walkSign_copy (G : LoopedSignedGraph V) {u v u' v' : V} (p : G.toSimpleGraph.Walk u v)
    (hu : u = u') (hv : v = v') : G.walkSign (p.copy hu hv) = G.walkSign p := by
  subst_vars
  rfl

@[simp, grind =]
theorem walkSign_append (G : LoopedSignedGraph V) {u v w : V} (p : G.toSimpleGraph.Walk u v)
    (q : G.toSimpleGraph.Walk v w) :
    G.walkSign (p.append q) = G.walkSign p * G.walkSign q := by
  simp [walkSign_def]

@[simp, grind =]
theorem walkSign_reverse (G : LoopedSignedGraph V) {u v : V} (p : G.toSimpleGraph.Walk u v) :
    G.walkSign p.reverse = G.walkSign p := by
  simp [walkSign_def]

/-- Negating all edge signs scales the walk sign of `w` by `(-1) ^ w.length`. -/
theorem walkSign_neg (G : LoopedSignedGraph V) {u v : V} (w : G.toSimpleGraph.Walk u v) :
    (-G).walkSign (w.mapLe (toSimpleGraph_neg G).ge) = (-1 : ℤˣ) ^ w.length * G.walkSign w := by
  induction w with
  | nil => simp
  | @cons a b c hab q ih =>
    simp only [Walk.map_cons, Hom.ofLE_apply, walkSign_cons, edgeSign_neg_of_adj G hab, ih,
      Walk.length_cons]
    rw [show -G.edgeSign s(a, b) = (-1 : ℤˣ) * G.edgeSign s(a, b) by simp, pow_succ']
    ac_rfl

/-- A signed graph `G` is *balanced* if every cycle in `G.toSimpleGraph` has walk sign `1`. -/
def IsBalanced (G : LoopedSignedGraph V) : Prop :=
  ∀ ⦃u : V⦄ (c : G.toSimpleGraph.Walk u u), c.IsCycle → G.walkSign c = 1

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.IsBalanced`. -/
lemma isBalanced_def (G : LoopedSignedGraph V) :
    G.IsBalanced = ∀ ⦃u : V⦄ (c : G.toSimpleGraph.Walk u u), c.IsCycle → G.walkSign c = 1 := rfl

/-- Characterization of `SimpleGraph.LoopedSignedGraph.IsBalanced`. -/
@[grind =]
theorem isBalanced_iff (G : LoopedSignedGraph V) :
    G.IsBalanced ↔ ∀ ⦃u : V⦄ (c : G.toSimpleGraph.Walk u u), c.IsCycle → G.walkSign c = 1 :=
  Iff.rfl

/-- A signed graph `G` is *antibalanced* if every cycle `c` in `G.toSimpleGraph` has walk sign
`(-1) ^ c.length`. -/
def IsAntibalanced (G : LoopedSignedGraph V) : Prop :=
  ∀ ⦃u : V⦄ (c : G.toSimpleGraph.Walk u u), c.IsCycle → G.walkSign c = (-1 : ℤˣ) ^ c.length

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.IsAntibalanced`. -/
lemma isAntibalanced_def (G : LoopedSignedGraph V) :
    G.IsAntibalanced =
      ∀ ⦃u : V⦄ (c : G.toSimpleGraph.Walk u u), c.IsCycle →
        G.walkSign c = (-1 : ℤˣ) ^ c.length := rfl

/-- Characterization of `SimpleGraph.LoopedSignedGraph.IsAntibalanced`. -/
@[grind =]
theorem isAntibalanced_iff (G : LoopedSignedGraph V) :
    G.IsAntibalanced ↔
      ∀ ⦃u : V⦄ (c : G.toSimpleGraph.Walk u u), c.IsCycle →
        G.walkSign c = (-1 : ℤˣ) ^ c.length := Iff.rfl

/-- Duality between antibalance and balance under sign negation:
`G.IsAntibalanced ↔ (-G).IsBalanced`. -/
theorem isAntibalanced_iff_neg_isBalanced (G : LoopedSignedGraph V) :
    G.IsAntibalanced ↔ (-G).IsBalanced := by
  constructor
  · intro h u c hc
    let c' : G.toSimpleGraph.Walk u u := c.mapLe (toSimpleGraph_neg G).le
    have hc' : c'.IsCycle := hc.mapLe _
    have hsign := walkSign_neg G c'
    have hmap : c'.mapLe (toSimpleGraph_neg G).ge = c := by
      apply Walk.ext_support
      dsimp only [c']
      rw [Walk.support_mapLe_eq_support, Walk.support_mapLe_eq_support]
    rw [hmap] at hsign
    rw [hsign, h c' hc', Walk.length_mapLe, units_neg_pow_mul_self]
  · intro h u c hc
    let c' : (-G).toSimpleGraph.Walk u u := c.mapLe (toSimpleGraph_neg G).ge
    have hc' : c'.IsCycle := hc.mapLe _
    have hsign := walkSign_neg G c
    change (-G).walkSign c' = (-1 : ℤˣ) ^ c.length * G.walkSign c at hsign
    rw [h c' hc'] at hsign
    have hmul := congrArg ((-1 : ℤˣ) ^ c.length * ·) hsign
    simpa [← mul_assoc, units_neg_pow_mul_self] using hmul.symm

private lemma exists_closed_subwalk_of_not_isPath {H : SimpleGraph V}
    {v u : V} {p : H.Walk v u} (hp : ¬ p.IsPath) :
    ∃ (x : V) (p₁ : H.Walk v x) (c : H.Walk x x) (p₂ : H.Walk x u),
      p = p₁.append (c.append p₂) ∧ 0 < c.length := by
  classical
  induction p with
  | nil => exact False.elim (hp Walk.IsPath.nil)
  | @cons a b u hadj q ih =>
    rw [Walk.cons_isPath_iff] at hp
    by_cases ha : a ∈ q.support
    · refine ⟨a, Walk.nil, Walk.cons hadj (q.takeUntil a ha), q.dropUntil a ha, ?_, ?_⟩
      · simp
      · simp
    · have hnq : ¬ q.IsPath := fun hq ↦ hp ⟨hq, ha⟩
      obtain ⟨x, q₁, c, q₂, hq, hc⟩ := ih hnq
      refine ⟨x, Walk.cons hadj q₁, c, q₂, ?_, hc⟩
      rw [hq]
      simp

private lemma walkSign_closed_eq_one_of_isBalanced (G : LoopedSignedGraph V) (hbal : G.IsBalanced) :
    ∀ (n : ℕ) ⦃u : V⦄ (w : G.toSimpleGraph.Walk u u), w.length = n → G.walkSign w = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u w hw
    cases w with
    | nil => simp
    | @cons u v u hadj p =>
      by_cases hp : p.IsPath
      · by_cases he : s(u, v) ∈ p.edges
        · have he' : s(v, u) ∈ p.edges := by simpa [Sym2.eq_swap] using he
          have hp_eq : p = (p.adj_of_mem_edges he').toWalk := hp.eq_adj_toWalk_of_mem_edges he'
          rw [walkSign_cons, hp_eq]
          simp [walkSign_cons, Sym2.eq_swap, units_mul_self]
        · exact hbal _ ((Walk.cons_isCycle_iff p hadj).mpr ⟨hp, he⟩)
      · obtain ⟨x, p₁, c, p₂, rfl, hc_pos⟩ := exists_closed_subwalk_of_not_isPath hp
        have hlen_c : c.length < n := by
          rw [← hw]
          simp only [Walk.length_cons, Walk.length_append]
          omega
        have hlen_short : (Walk.cons hadj (p₁.append p₂)).length < n := by
          rw [← hw]
          simp only [Walk.length_cons, Walk.length_append]
          omega
        have hc1 : G.walkSign c = 1 := ih c.length hlen_c c rfl
        have hs1 : G.walkSign (Walk.cons hadj (p₁.append p₂)) = 1 :=
          ih _ hlen_short (Walk.cons hadj (p₁.append p₂)) rfl
        calc G.walkSign (Walk.cons hadj (p₁.append (c.append p₂)))
            = G.edgeSign s(u, v) * (G.walkSign p₁ * (G.walkSign c * G.walkSign p₂)) := by
                simp
          _ = G.walkSign (Walk.cons hadj (p₁.append p₂)) * G.walkSign c := by
                simp only [walkSign_cons, walkSign_append]
                ac_rfl
          _ = 1 := by rw [hs1, hc1, mul_one]

private lemma walkSign_eq_of_coloring {G : LoopedSignedGraph V} {χ : V → ℤˣ}
    (hχ : ∀ ⦃u v : V⦄, G.toSimpleGraph.Adj u v → G.edgeSign s(u, v) = χ u * χ v)
    {u v : V} (w : G.toSimpleGraph.Walk u v) :
    G.walkSign w = χ u * χ v := by
  induction w with
  | nil => simp [units_mul_self]
  | @cons a b c hab q ih =>
    rw [walkSign_cons, hχ hab, ih, mul_assoc, ← mul_assoc (χ b) (χ b), units_mul_self, one_mul]

/-- **Harary's Balance Theorem**: a signed graph `G` on an arbitrary vertex type `V` is balanced
if and only if there exists a vertex signing `χ : V → ℤˣ` satisfying
`G.edgeSign s(u, v) = χ u * χ v` on every edge of `G.toSimpleGraph`. -/
theorem isBalanced_iff_exists_coloring (G : LoopedSignedGraph V) :
    G.IsBalanced ↔
      ∃ χ : V → ℤˣ, ∀ ⦃u v : V⦄, G.toSimpleGraph.Adj u v → G.edgeSign s(u, v) = χ u * χ v := by
  classical
  constructor
  · intro hbal
    have hreach : ∀ v : V,
        G.toSimpleGraph.Reachable (G.toSimpleGraph.connectedComponentMk v).out v := fun v ↦
      ConnectedComponent.exact (G.toSimpleGraph.connectedComponentMk v).out_eq
    let pathOf : ∀ v : V,
        G.toSimpleGraph.Walk (G.toSimpleGraph.connectedComponentMk v).out v :=
      fun v ↦ (hreach v).some
    let χ : V → ℤˣ := fun v ↦ G.walkSign (pathOf v)
    refine ⟨χ, fun u v huv ↦ ?_⟩
    have hcomp : G.toSimpleGraph.connectedComponentMk u =
        G.toSimpleGraph.connectedComponentMk v :=
      ConnectedComponent.connectedComponentMk_eq_of_adj huv
    have hroot : (G.toSimpleGraph.connectedComponentMk v).out =
        (G.toSimpleGraph.connectedComponentMk u).out := congrArg Quot.out hcomp.symm
    let w : G.toSimpleGraph.Walk (G.toSimpleGraph.connectedComponentMk u).out
        (G.toSimpleGraph.connectedComponentMk u).out :=
      ((pathOf u).append huv.toWalk).append ((pathOf v).reverse.copy rfl hroot)
    have hw1 : G.walkSign w = 1 :=
      walkSign_closed_eq_one_of_isBalanced G hbal w.length w rfl
    have hw_eq : G.walkSign w = χ u * G.edgeSign s(u, v) * χ v := by
      simp only [w, walkSign_append, walkSign_cons, walkSign_nil, mul_one, Adj.toWalk,
        walkSign_copy, walkSign_reverse, χ]
    rw [hw_eq] at hw1
    have hmul := congrArg (χ u * · * χ v) hw1
    simp only [mul_one] at hmul
    calc G.edgeSign s(u, v)
        = (χ u * χ u) * G.edgeSign s(u, v) * (χ v * χ v) := by simp [units_mul_self]
      _ = χ u * (χ u * G.edgeSign s(u, v) * χ v) * χ v := by ac_rfl
      _ = χ u * χ v := hmul
  · rintro ⟨χ, hχ⟩ u c _
    rw [walkSign_eq_of_coloring hχ c, units_mul_self]

/-- **Harary's Antibalance Characterization**: a signed graph `G` on an arbitrary vertex type `V`
is antibalanced if and only if there exists a vertex signing `χ : V → ℤˣ` satisfying
`G.edgeSign s(u, v) = -(χ u * χ v)` on every edge of `G.toSimpleGraph`. -/
theorem isAntibalanced_iff_exists_coloring (G : LoopedSignedGraph V) :
    G.IsAntibalanced ↔
      ∃ χ : V → ℤˣ, ∀ ⦃u v : V⦄, G.toSimpleGraph.Adj u v →
        G.edgeSign s(u, v) = -(χ u * χ v) := by
  rw [isAntibalanced_iff_neg_isBalanced, isBalanced_iff_exists_coloring]
  refine exists_congr fun χ ↦ ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · have h' := h (by simpa using huv)
    rw [edgeSign_neg_of_adj G huv] at h'
    exact neg_eq_iff_eq_neg.mp h'
  · have huv' : G.toSimpleGraph.Adj u v := by simpa using huv
    rw [edgeSign_neg_of_adj G huv', h huv']
    simp

end Balance

/-! ### 4. Frustration Index, Antibalancing Index, and Quadratic Objective -/

section Frustration

variable {V : Type*}

private lemma isBalanced_of_toSimpleGraph_eq_bot {G : LoopedSignedGraph V}
    (h : G.toSimpleGraph = ⊥) : G.IsBalanced := by
  intro u c hc
  exfalso
  exact hc.isCircuit.ne_bot h

private lemma isAntibalanced_of_toSimpleGraph_eq_bot {G : LoopedSignedGraph V}
    (h : G.toSimpleGraph = ⊥) : G.IsAntibalanced := by
  intro u c hc
  exfalso
  exact hc.isCircuit.ne_bot h

/-- The frustration index of a finite signed graph `G`: the minimum cardinality of an edge subset
`X ⊆ E(G)` whose deletion yields a balanced signed graph. -/
noncomputable def frustrationIndex (G : LoopedSignedGraph V) [Fintype V] : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ X ⊆ G.toSimpleGraph.edgeFinset,
    X.card = k ∧ (G.deleteEdges X).IsBalanced}

/-- Characterization of `SimpleGraph.LoopedSignedGraph.frustrationIndex` as an `sInf` over
`Set`-level subsets of `G.toSimpleGraph.edgeSet`. -/
theorem frustrationIndex_eq_sInf (G : LoopedSignedGraph V) [Fintype V] :
    G.frustrationIndex = sInf {k : ℕ | ∃ X : Finset (Sym2 V),
      X.card = k ∧ (X : Set (Sym2 V)) ⊆ G.toSimpleGraph.edgeSet ∧
        (G.deleteEdges X).IsBalanced} := by
  classical
  change sInf _ = sInf _
  congr 1
  ext k
  refine exists_congr fun X ↦ ?_
  have hsub : X ⊆ G.toSimpleGraph.edgeFinset ↔ (X : Set (Sym2 V)) ⊆ G.toSimpleGraph.edgeSet := by
    rw [← Finset.coe_subset, SimpleGraph.coe_edgeFinset]
  rw [hsub]
  tauto

/-- The antibalancing index of a finite signed graph `G`: the minimum cardinality of an edge subset
`X ⊆ E(G)` whose deletion yields an antibalanced signed graph. -/
noncomputable def antibalanceIndex (G : LoopedSignedGraph V) [Fintype V] : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ X ⊆ G.toSimpleGraph.edgeFinset,
    X.card = k ∧ (G.deleteEdges X).IsAntibalanced}

/-- Characterization of `SimpleGraph.LoopedSignedGraph.antibalanceIndex` as an `sInf` over
`Set`-level subsets of `G.toSimpleGraph.edgeSet`. -/
theorem antibalanceIndex_eq_sInf (G : LoopedSignedGraph V) [Fintype V] :
    G.antibalanceIndex = sInf {k : ℕ | ∃ X : Finset (Sym2 V),
      X.card = k ∧ (X : Set (Sym2 V)) ⊆ G.toSimpleGraph.edgeSet ∧
        (G.deleteEdges X).IsAntibalanced} := by
  classical
  change sInf _ = sInf _
  congr 1
  ext k
  refine exists_congr fun X ↦ ?_
  have hsub : X ⊆ G.toSimpleGraph.edgeFinset ↔ (X : Set (Sym2 V)) ⊆ G.toSimpleGraph.edgeSet := by
    rw [← Finset.coe_subset, SimpleGraph.coe_edgeFinset]
  rw [hsub]
  tauto

private lemma antibalanceSet_nonempty (G : LoopedSignedGraph V) [Finite V] :
    {k : ℕ | ∃ X : Finset (Sym2 V),
      X.card = k ∧ (X : Set (Sym2 V)) ⊆ G.toSimpleGraph.edgeSet ∧
        (G.deleteEdges X).IsAntibalanced}.Nonempty := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨G.toSimpleGraph.edgeFinset.card, G.toSimpleGraph.edgeFinset, rfl,
    by simp, isAntibalanced_of_toSimpleGraph_eq_bot ?_⟩
  simp

private lemma frustrationSet_nonempty (G : LoopedSignedGraph V) [Finite V] :
    {k : ℕ | ∃ X : Finset (Sym2 V),
      X.card = k ∧ (X : Set (Sym2 V)) ⊆ G.toSimpleGraph.edgeSet ∧
        (G.deleteEdges X).IsBalanced}.Nonempty := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨G.toSimpleGraph.edgeFinset.card, G.toSimpleGraph.edgeFinset, rfl,
    by simp, isBalanced_of_toSimpleGraph_eq_bot ?_⟩
  simp

/-- Upper bound `G.frustrationIndex ≤ G.numEdges`. -/
theorem frustrationIndex_le_numEdges (G : LoopedSignedGraph V) [Fintype V] :
    G.frustrationIndex ≤ G.numEdges := by
  classical
  rw [numEdges_eq_card_edgeFinset]
  rcases frustrationSet_nonempty G with ⟨k, X, hk, hsub, hbal⟩
  subst hk
  have hle : G.frustrationIndex ≤ X.card := by
    rw [frustrationIndex_eq_sInf]
    exact Nat.sInf_le ⟨X, rfl, hsub, hbal⟩
  exact hle.trans (Finset.card_le_card fun e he ↦ G.toSimpleGraph.mem_edgeFinset.mpr (hsub he))

/-- Frustration--antibalancing duality: the antibalancing index of `G` equals the frustration index
of `-G`. -/
theorem antibalanceIndex_eq_frustrationIndex_neg (G : LoopedSignedGraph V) [Fintype V] :
    G.antibalanceIndex = (-G).frustrationIndex := by
  rw [antibalanceIndex_eq_sInf, frustrationIndex_eq_sInf]
  congr 1
  ext k
  refine exists_congr fun X ↦ and_congr_right fun _ ↦ ?_
  rw [toSimpleGraph_neg, deleteEdges_neg, isAntibalanced_iff_neg_isBalanced]

/-- The antibalancing index of `G` vanishes if and only if `G` is antibalanced. -/
theorem antibalanceIndex_eq_zero_iff (G : LoopedSignedGraph V) [Fintype V] :
    G.antibalanceIndex = 0 ↔ G.IsAntibalanced := by
  constructor
  · intro h
    obtain ⟨X, hcard, _, hanti⟩ := Nat.sInf_mem (antibalanceSet_nonempty G)
    rw [← antibalanceIndex_eq_sInf, h] at hcard
    rw [Finset.card_eq_zero.mp hcard, Finset.coe_empty, deleteEdges_empty] at hanti
    exact hanti
  · intro h
    rw [antibalanceIndex_eq_sInf]
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, rfl, by simp, by simpa using h⟩)

/-- The frustration index of `G` vanishes if and only if `G` is balanced. -/
theorem frustrationIndex_eq_zero_iff (G : LoopedSignedGraph V) [Fintype V] :
    G.frustrationIndex = 0 ↔ G.IsBalanced := by
  simpa [antibalanceIndex_eq_frustrationIndex_neg, isAntibalanced_iff_neg_isBalanced] using
    antibalanceIndex_eq_zero_iff (-G)

/-- The set of edges of `G.toSimpleGraph` that are frustrated for antibalancing under a vertex
signing `χ : V → ℤˣ`, i.e., edges `s(u, v)` with `G.edgeSign s(u, v) = χ u * χ v`. -/
noncomputable def antibalanceFrustratedEdges (G : LoopedSignedGraph V) [Fintype V] (χ : V → ℤˣ) :
    Finset (Sym2 V) := by
  classical
  exact G.toSimpleGraph.edgeFinset.filter fun e ↦
    G.edgeSign e = Sym2.lift ⟨fun u v ↦ χ u * χ v, fun _ _ ↦ mul_comm _ _⟩ e

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.antibalanceFrustratedEdges`. -/
lemma antibalanceFrustratedEdges_def (G : LoopedSignedGraph V) [Fintype V] (χ : V → ℤˣ) :
    G.antibalanceFrustratedEdges χ =
      (Set.toFinite G.toSimpleGraph.edgeSet).toFinset.filter (fun e ↦
        @decide (G.edgeSign e = Sym2.lift ⟨fun u v ↦ χ u * χ v, fun _ _ ↦ mul_comm _ _⟩ e)
          (Classical.propDecidable _)) := by
  classical
  ext e
  simp [antibalanceFrustratedEdges]

@[simp, grind =]
lemma mem_antibalanceFrustratedEdges (G : LoopedSignedGraph V) [Fintype V] (χ : V → ℤˣ)
    {e : Sym2 V} :
    e ∈ G.antibalanceFrustratedEdges χ ↔
      e ∈ G.toSimpleGraph.edgeSet ∧
        G.edgeSign e = Sym2.lift ⟨fun u v ↦ χ u * χ v, fun _ _ ↦ mul_comm _ _⟩ e := by
  classical
  simp [antibalanceFrustratedEdges]

@[grind =]
lemma mk_mem_antibalanceFrustratedEdges (G : LoopedSignedGraph V) [Fintype V] (χ : V → ℤˣ)
    (u v : V) :
    s(u, v) ∈ G.antibalanceFrustratedEdges χ ↔
      G.toSimpleGraph.Adj u v ∧ G.edgeSign s(u, v) = χ u * χ v := by
  simp [mem_antibalanceFrustratedEdges]

/-- For every vertex signing `χ`, `G.antibalanceIndex ≤ (G.antibalanceFrustratedEdges χ).card`. -/
theorem antibalanceIndex_le_card_frustrated (G : LoopedSignedGraph V) [Fintype V] (χ : V → ℤˣ) :
    G.antibalanceIndex ≤ (G.antibalanceFrustratedEdges χ).card := by
  rw [antibalanceIndex_eq_sInf]
  refine Nat.sInf_le ⟨G.antibalanceFrustratedEdges χ, rfl, ?_, ?_⟩
  · intro e he
    exact (mem_antibalanceFrustratedEdges G χ).mp (Finset.mem_coe.mp he) |>.1
  · rw [isAntibalanced_iff_exists_coloring]
    refine ⟨χ, fun u v huv ↦ ?_⟩
    rw [toSimpleGraph_deleteEdges, SimpleGraph.deleteEdges_adj, Finset.mem_coe,
      mk_mem_antibalanceFrustratedEdges] at huv
    have hnot : G.edgeSign s(u, v) ≠ χ u * χ v := fun heq ↦ huv.2 ⟨huv.1, heq⟩
    have hnot_mem : s(u, v) ∉ (G.antibalanceFrustratedEdges χ : Set (Sym2 V)) := by
      simpa using huv.2
    rw [edgeSign_deleteEdges_of_not_mem G hnot_mem]
    exact (Int.units_ne_iff_eq_neg).mp hnot

/-- There exists an optimal vertex signing `χ : V → ℤˣ` whose frustrated edge count attains
`G.antibalanceIndex`. -/
theorem exists_coloring_card_frustrated_eq_antibalanceIndex (G : LoopedSignedGraph V) [Fintype V] :
    ∃ χ : V → ℤˣ, (G.antibalanceFrustratedEdges χ).card = G.antibalanceIndex := by
  obtain ⟨X, hcard, _, hanti⟩ := Nat.sInf_mem (antibalanceSet_nonempty G)
  rw [← antibalanceIndex_eq_sInf] at hcard
  obtain ⟨χ, hχ⟩ := (isAntibalanced_iff_exists_coloring _).mp hanti
  refine ⟨χ, le_antisymm ?_ (antibalanceIndex_le_card_frustrated G χ)⟩
  rw [← hcard]
  refine Finset.card_le_card fun e he ↦ ?_
  cases e using Sym2.ind with | _ u v =>
    rw [mk_mem_antibalanceFrustratedEdges] at he
    by_contra hx
    have hadj : (G.deleteEdges X).toSimpleGraph.Adj u v := by
      rw [toSimpleGraph_deleteEdges, SimpleGraph.deleteEdges_adj]
      exact ⟨he.1, hx⟩
    have h1 := hχ hadj
    rw [edgeSign_deleteEdges_of_not_mem G (by simpa using hx), he.2] at h1
    exact units_ne_neg (χ u * χ v) h1

/-- Quadratic antibalancing objective `∑_{e ∈ E(G)} -edgeSign(e) χ(u) χ(v)` associated with a
vertex signing `χ : V → ℤˣ`. -/
noncomputable def antibalancePhi (G : LoopedSignedGraph V) [Fintype V] (χ : V → ℤˣ) : ℤ := by
  classical
  exact ∑ e ∈ G.toSimpleGraph.edgeFinset,
    -((G.edgeSign e : ℤ) *
      Sym2.lift ⟨fun u v ↦ (χ u : ℤ) * (χ v : ℤ), fun _ _ ↦ mul_comm _ _⟩ e)

/-- Definitional unfolding of `SimpleGraph.LoopedSignedGraph.antibalancePhi`. -/
lemma antibalancePhi_def (G : LoopedSignedGraph V) [Fintype V] (χ : V → ℤˣ) :
    G.antibalancePhi χ = ∑ e ∈ (Set.toFinite G.toSimpleGraph.edgeSet).toFinset,
      -((G.edgeSign e : ℤ) *
        Sym2.lift ⟨fun u v ↦ (χ u : ℤ) * (χ v : ℤ), fun _ _ ↦ mul_comm _ _⟩ e) := by
  classical
  change ∑ e ∈ G.toSimpleGraph.edgeFinset, _ = _
  congr 1
  ext e
  simp

/-- Twice `G.antibalancePhi χ` equals the off-diagonal quadratic form of `-G.interactionMatrix`
evaluated on `χ`. -/
theorem two_mul_antibalancePhi_eq_sum (G : LoopedSignedGraph V) [Fintype V] [DecidableEq V]
    (χ : V → ℤˣ) :
    2 * G.antibalancePhi χ =
      ∑ i : V, ∑ j : V,
        if i = j then 0 else -G.interactionMatrix i j * (χ i : ℤ) * (χ j : ℤ) := by
  classical
  rw [antibalancePhi_def]
  have hE : (Set.toFinite G.toSimpleGraph.edgeSet).toFinset = G.toSimpleGraph.edgeFinset := by
    ext e; simp
  rw [hE]
  let f : V → V → ℤ := fun i j ↦ -G.interactionMatrix i j * (χ i : ℤ) * (χ j : ℤ)
  have hf_symm : ∀ i j : V, f i j = f j i := fun i j ↦ by
    simp only [f, interactionMatrix_apply, matrixWeight_symm]
    ring
  have hsum_adj :
      (∑ i : V, ∑ j : V, if i = j then 0 else f i j) =
        ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.toSimpleGraph.Adj p.1 p.2),
          f p.1 p.2 := by
    rw [Finset.sum_filter, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨i, j⟩
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hadj : G.toSimpleGraph.Adj i j
      · simp only [hij, ↓reduceIte, hadj]
      · simp only [hij, ↓reduceIte, hadj, f, G.matrixWeight_eq_zero_of_ne_of_not_adj hij hadj,
          interactionMatrix_apply, neg_zero, zero_mul]
  have hmaps :
      ∀ p ∈ (Finset.univ : Finset (V × V)).filter (fun p ↦ G.toSimpleGraph.Adj p.1 p.2),
        s(p.1, p.2) ∈ G.toSimpleGraph.edgeFinset := fun p hp ↦
    G.toSimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  rw [show (∑ i : V, ∑ j : V,
      if i = j then 0 else -G.interactionMatrix i j * (χ i : ℤ) * (χ j : ℤ)) =
      ∑ i : V, ∑ j : V, if i = j then 0 else f i j from rfl,
    hsum_adj, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  symm
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
    have hab : G.toSimpleGraph.Adj a b := G.toSimpleGraph.mem_edgeFinset.mp he
    have hfib :
        ((Finset.univ : Finset (V × V)).filter (fun p ↦ G.toSimpleGraph.Adj p.1 p.2)).filter
          (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨(·.2), (·.elim (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hab, Or.inl ⟨h1, h2⟩⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hab.symm, Or.inr ⟨h1, h2⟩⟩))⟩
    rw [hfib, Finset.sum_pair (fun h ↦ hab.ne (Prod.mk.inj h).1), hf_symm b a, ← two_mul]
    simp only [f, interactionMatrix_apply, G.matrixWeight_eq_edgeSign_of_adj hab, Sym2.lift_mk]
    ring

/-- Explicit formula relating `G.antibalancePhi χ` to the edge count and the number of
antibalance-frustrated edges. -/
theorem antibalancePhi_eq_numEdges_sub_two_mul_card (G : LoopedSignedGraph V) [Fintype V]
    (χ : V → ℤˣ) :
    G.antibalancePhi χ = (G.numEdges : ℤ) - 2 * ((G.antibalanceFrustratedEdges χ).card : ℤ) := by
  classical
  rw [antibalancePhi_def, numEdges_eq_card_edgeFinset]
  have hE : (Set.toFinite G.toSimpleGraph.edgeSet).toFinset = G.toSimpleGraph.edgeFinset := by
    ext e; simp
  have hsub : G.antibalanceFrustratedEdges χ ⊆ G.toSimpleGraph.edgeFinset := fun e he ↦ by
    rw [mem_antibalanceFrustratedEdges] at he
    exact G.toSimpleGraph.mem_edgeFinset.mpr he.1
  rw [hE]
  have hterm :
      ∀ e ∈ G.toSimpleGraph.edgeFinset,
        -((G.edgeSign e : ℤ) *
          Sym2.lift ⟨fun u v ↦ (χ u : ℤ) * (χ v : ℤ), fun _ _ ↦ mul_comm _ _⟩ e) =
        1 - if e ∈ G.antibalanceFrustratedEdges χ then (2 : ℤ) else 0 := fun e he ↦ by
    cases e using Sym2.ind with | _ u v =>
      have huv : G.toSimpleGraph.Adj u v := G.toSimpleGraph.mem_edgeFinset.mp he
      have hsq : ∀ z : ℤˣ, (z : ℤ) * (z : ℤ) = 1 := fun z ↦ by
        simpa [Units.val_mul] using congrArg Units.val (units_mul_self z)
      simp only [Sym2.lift_mk, mk_mem_antibalanceFrustratedEdges, huv, true_and]
      by_cases hfr : G.edgeSign s(u, v) = χ u * χ v
      · simp only [hfr, ↓reduceIte, Units.val_mul]
        calc -(((χ u : ℤ) * (χ v : ℤ)) * ((χ u : ℤ) * (χ v : ℤ)))
            = -(((χ u : ℤ) * (χ u : ℤ)) * ((χ v : ℤ) * (χ v : ℤ))) := by ring
          _ = 1 - 2 := by rw [hsq (χ u), hsq (χ v)]; ring
      · have hneg : G.edgeSign s(u, v) = -(χ u * χ v) := Int.units_ne_iff_eq_neg.mp hfr
        simp only [hfr, ↓reduceIte]
        rw [hneg, Units.val_neg, Units.val_mul]
        calc -(-((χ u : ℤ) * (χ v : ℤ)) * ((χ u : ℤ) * (χ v : ℤ)))
            = (((χ u : ℤ) * (χ u : ℤ)) * ((χ v : ℤ) * (χ v : ℤ))) := by ring
          _ = 1 - 0 := by rw [hsq (χ u), hsq (χ v)]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Upper bound `G.antibalancePhi χ ≤ G.numEdges - 2 * G.antibalanceIndex` for every signing `χ`.
-/
theorem antibalancePhi_le (G : LoopedSignedGraph V) [Fintype V] (χ : V → ℤˣ) :
    G.antibalancePhi χ ≤ (G.numEdges : ℤ) - 2 * (G.antibalanceIndex : ℤ) := by
  rw [antibalancePhi_eq_numEdges_sub_two_mul_card]
  have hle : (G.antibalanceIndex : ℤ) ≤ ((G.antibalanceFrustratedEdges χ).card : ℤ) :=
    Int.ofNat_le.mpr (antibalanceIndex_le_card_frustrated G χ)
  omega

/-- Sharpness of the upper bound: some vertex signing `χ : V → ℤˣ` achieves
`G.antibalancePhi χ = G.numEdges - 2 * G.antibalanceIndex`. -/
theorem exists_coloring_antibalancePhi_eq (G : LoopedSignedGraph V) [Fintype V] :
    ∃ χ : V → ℤˣ, G.antibalancePhi χ = (G.numEdges : ℤ) - 2 * (G.antibalanceIndex : ℤ) := by
  obtain ⟨χ, hχ⟩ := exists_coloring_card_frustrated_eq_antibalanceIndex G
  exact ⟨χ, by rw [antibalancePhi_eq_numEdges_sub_two_mul_card, hχ]⟩

end Frustration

/-! ### 5. Concrete Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- All-positive triangle `K_3^+` on `Fin 3`. -/
def posTriangle : LoopedSignedGraph (Fin 3) where
  weight := Sym2.lift ⟨fun u v ↦ if u = v then none else some 1,
    fun u v ↦ by simp [eq_comm]⟩

/-- All-positive `4`-cycle `C_4^+` on `Fin 4`. -/
def posFourCycle : LoopedSignedGraph (Fin 4) where
  weight e := if e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(3, 0) then some 1 else none

/-- All-positive complete graph `K_4^+` on `Fin 4`. -/
def posCompleteFour : LoopedSignedGraph (Fin 4) where
  weight := Sym2.lift ⟨fun u v ↦ if u = v then none else some 1,
    fun u v ↦ by simp [eq_comm]⟩

/-- Frustrated `4`-cycle on `Fin 4` with positive edges `(0,1), (1,2), (2,3)` and one negative
edge `(3,0)`. -/
def frustratedFourCycle : LoopedSignedGraph (Fin 4) where
  weight e :=
    if e = s(3, 0) then some (-1)
    else if e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) then some 1 else none

/-- All-negative triangle `K_3^-` on `Fin 3`. -/
def antibalancedTriangle : LoopedSignedGraph (Fin 3) where
  weight := Sym2.lift ⟨fun u v ↦ if u = v then none else some (-1),
    fun u v ↦ by simp [eq_comm]⟩

private lemma not_exists_fin3_coloring {s01 s12 s20 : ℤˣ} (hs : s01 * s12 * s20 = -1) :
    ¬ ∃ χ : Fin 3 → ℤˣ, χ 0 * χ 1 = s01 ∧ χ 1 * χ 2 = s12 ∧ χ 2 * χ 0 = s20 := by
  rintro ⟨χ, h01, h12, h20⟩
  have h1 : (χ 0 * χ 1) * (χ 1 * χ 2) * (χ 2 * χ 0) = -1 := by rw [h01, h12, h20, hs]
  have h2 : (χ 0 * χ 1) * (χ 1 * χ 2) * (χ 2 * χ 0) = 1 := by
    calc (χ 0 * χ 1) * (χ 1 * χ 2) * (χ 2 * χ 0)
        = (χ 0 * χ 0) * (χ 1 * χ 1) * (χ 2 * χ 2) := by ac_rfl
      _ = 1 := by simp [units_mul_self]
  exact (by decide : (1 : ℤˣ) ≠ -1) (h2.symm.trans h1)

private lemma not_exists_fin4_coloring {s01 s12 s23 s30 : ℤˣ}
    (hs : s01 * s12 * s23 * s30 = -1) :
    ¬ ∃ χ : Fin 4 → ℤˣ,
      χ 0 * χ 1 = s01 ∧ χ 1 * χ 2 = s12 ∧ χ 2 * χ 3 = s23 ∧ χ 3 * χ 0 = s30 := by
  rintro ⟨χ, h01, h12, h23, h30⟩
  have h1 : (χ 0 * χ 1) * (χ 1 * χ 2) * (χ 2 * χ 3) * (χ 3 * χ 0) = -1 := by
    rw [h01, h12, h23, h30, hs]
  have h2 : (χ 0 * χ 1) * (χ 1 * χ 2) * (χ 2 * χ 3) * (χ 3 * χ 0) = 1 := by
    calc (χ 0 * χ 1) * (χ 1 * χ 2) * (χ 2 * χ 3) * (χ 3 * χ 0)
        = (χ 0 * χ 0) * (χ 1 * χ 1) * (χ 2 * χ 2) * (χ 3 * χ 3) := by ac_rfl
      _ = 1 := by simp [units_mul_self]
  exact (by decide : (1 : ℤˣ) ≠ -1) (h2.symm.trans h1)

/-- Positive witness: `posTriangle` is balanced. -/
theorem posTriangle_isBalanced : posTriangle.IsBalanced := by
  rw [isBalanced_iff_exists_coloring]
  exact ⟨fun _ ↦ 1, fun u v huv ↦ by simp [edgeSign_def, posTriangle, huv.ne]⟩

/-- Negative witness: `posTriangle` is not antibalanced. -/
theorem posTriangle_not_isAntibalanced : ¬ posTriangle.IsAntibalanced := by
  rw [isAntibalanced_iff_exists_coloring]
  rintro ⟨χ, hχ⟩
  refine not_exists_fin3_coloring (s01 := -1) (s12 := -1) (s20 := -1) rfl ⟨χ, ?_, ?_, ?_⟩
  · have h := hχ (by simp [posTriangle] : posTriangle.toSimpleGraph.Adj 0 1)
    simpa [edgeSign_def, posTriangle, neg_eq_iff_eq_neg] using h.symm
  · have h := hχ (by simp [posTriangle] : posTriangle.toSimpleGraph.Adj 1 2)
    simpa [edgeSign_def, posTriangle, neg_eq_iff_eq_neg] using h.symm
  · have h := hχ (by simp [posTriangle] : posTriangle.toSimpleGraph.Adj 2 0)
    simpa [edgeSign_def, posTriangle, neg_eq_iff_eq_neg] using h.symm

/-- Positive witness: the all-positive `4`-cycle `posFourCycle` is balanced. -/
theorem posFourCycle_isBalanced : posFourCycle.IsBalanced := by
  rw [isBalanced_iff_exists_coloring]
  refine ⟨fun _ ↦ 1, fun u v huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [posFourCycle, edgeSign_def]

/-- Positive witness: the all-positive `4`-cycle `posFourCycle` is also antibalanced (via
bipartite alternation). -/
theorem posFourCycle_isAntibalanced : posFourCycle.IsAntibalanced := by
  rw [isAntibalanced_iff_exists_coloring]
  refine ⟨fun i ↦ if i.val % 2 = 0 then 1 else -1, fun u v huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all [posFourCycle, edgeSign_def]

/-- Positive witness: the all-positive complete graph `posCompleteFour` on `Fin 4` is balanced. -/
theorem posCompleteFour_isBalanced : posCompleteFour.IsBalanced := by
  rw [isBalanced_iff_exists_coloring]
  exact ⟨fun _ ↦ 1, fun u v huv ↦ by simp [edgeSign_def, posCompleteFour, huv.ne]⟩

/-- Negative witness: `posCompleteFour` is not antibalanced (as it contains a positive triangle).
-/
theorem posCompleteFour_not_isAntibalanced : ¬ posCompleteFour.IsAntibalanced := by
  rw [isAntibalanced_iff_exists_coloring]
  rintro ⟨χ, hχ⟩
  refine not_exists_fin3_coloring (s01 := -1) (s12 := -1) (s20 := -1) rfl
    ⟨fun i ↦ χ i.castSucc, ?_, ?_, ?_⟩
  · have h := hχ (by simp [posCompleteFour] : posCompleteFour.toSimpleGraph.Adj 0 1)
    simpa [edgeSign_def, posCompleteFour, neg_eq_iff_eq_neg] using h.symm
  · have h := hχ (by simp [posCompleteFour] : posCompleteFour.toSimpleGraph.Adj 1 2)
    simpa [edgeSign_def, posCompleteFour, neg_eq_iff_eq_neg] using h.symm
  · have h := hχ (by simp [posCompleteFour] : posCompleteFour.toSimpleGraph.Adj 2 0)
    simpa [edgeSign_def, posCompleteFour, neg_eq_iff_eq_neg] using h.symm

/-- Negative witness: `frustratedFourCycle` is not balanced. -/
theorem frustratedFourCycle_not_isBalanced : ¬ frustratedFourCycle.IsBalanced := by
  rw [isBalanced_iff_exists_coloring]
  rintro ⟨χ, hχ⟩
  refine not_exists_fin4_coloring (s01 := 1) (s12 := 1) (s23 := 1) (s30 := -1) rfl
    ⟨χ, ?_, ?_, ?_, ?_⟩
  · have h := hχ (by simp [frustratedFourCycle] : frustratedFourCycle.toSimpleGraph.Adj 0 1)
    simpa [edgeSign_def, frustratedFourCycle] using h.symm
  · have h := hχ (by simp [frustratedFourCycle] : frustratedFourCycle.toSimpleGraph.Adj 1 2)
    simpa [edgeSign_def, frustratedFourCycle] using h.symm
  · have h := hχ (by simp [frustratedFourCycle] : frustratedFourCycle.toSimpleGraph.Adj 2 3)
    simpa [edgeSign_def, frustratedFourCycle] using h.symm
  · have h := hχ (by simp [frustratedFourCycle] : frustratedFourCycle.toSimpleGraph.Adj 3 0)
    simpa [edgeSign_def, frustratedFourCycle] using h.symm

/-- Negative witness: `frustratedFourCycle` is not antibalanced. -/
theorem frustratedFourCycle_not_isAntibalanced : ¬ frustratedFourCycle.IsAntibalanced := by
  rw [isAntibalanced_iff_exists_coloring]
  rintro ⟨χ, hχ⟩
  refine not_exists_fin4_coloring (s01 := -1) (s12 := -1) (s23 := -1) (s30 := 1) rfl
    ⟨χ, ?_, ?_, ?_, ?_⟩
  · have h := hχ (by simp [frustratedFourCycle] : frustratedFourCycle.toSimpleGraph.Adj 0 1)
    simpa [edgeSign_def, frustratedFourCycle, neg_eq_iff_eq_neg] using h.symm
  · have h := hχ (by simp [frustratedFourCycle] : frustratedFourCycle.toSimpleGraph.Adj 1 2)
    simpa [edgeSign_def, frustratedFourCycle, neg_eq_iff_eq_neg] using h.symm
  · have h := hχ (by simp [frustratedFourCycle] : frustratedFourCycle.toSimpleGraph.Adj 2 3)
    simpa [edgeSign_def, frustratedFourCycle, neg_eq_iff_eq_neg] using h.symm
  · have h := hχ (by simp [frustratedFourCycle] : frustratedFourCycle.toSimpleGraph.Adj 3 0)
    simpa [edgeSign_def, frustratedFourCycle, neg_eq_iff_eq_neg] using h.symm

/-- Exact antibalancing index witness: `frustratedFourCycle.antibalanceIndex = 1`. -/
theorem frustratedFourCycle_antibalanceIndex : frustratedFourCycle.antibalanceIndex = 1 := by
  have hne : frustratedFourCycle.antibalanceIndex ≠ 0 :=
    mt (antibalanceIndex_eq_zero_iff frustratedFourCycle).mp frustratedFourCycle_not_isAntibalanced
  let χ : Fin 4 → ℤˣ := fun i ↦ if i.val % 2 = 0 then 1 else -1
  have hsub : frustratedFourCycle.antibalanceFrustratedEdges χ ⊆ {s(3, 0)} := by
    intro e he
    cases e using Sym2.ind with | _ u v =>
      rw [mk_mem_antibalanceFrustratedEdges] at he
      fin_cases u <;> fin_cases v <;> simp_all [frustratedFourCycle, edgeSign_def, χ]
  have hle : frustratedFourCycle.antibalanceIndex ≤ 1 :=
    (antibalanceIndex_le_card_frustrated frustratedFourCycle χ).trans
      ((Finset.card_le_card hsub).trans (Finset.card_singleton _).le)
  omega

/-- Positive witness: `antibalancedTriangle` is antibalanced. -/
theorem antibalancedTriangle_isAntibalanced : antibalancedTriangle.IsAntibalanced := by
  rw [isAntibalanced_iff_exists_coloring]
  exact ⟨fun _ ↦ 1, fun u v huv ↦ by simp [edgeSign_def, antibalancedTriangle, huv.ne]⟩

/-- Exact antibalancing index witness: `antibalancedTriangle.antibalanceIndex = 0`. -/
theorem antibalancedTriangle_antibalanceIndex : antibalancedTriangle.antibalanceIndex = 0 :=
  (antibalanceIndex_eq_zero_iff antibalancedTriangle).mpr antibalancedTriangle_isAntibalanced

/-- Negative witness: `antibalancedTriangle` is not balanced. -/
theorem antibalancedTriangle_not_isBalanced : ¬ antibalancedTriangle.IsBalanced := by
  rw [isBalanced_iff_exists_coloring]
  rintro ⟨χ, hχ⟩
  refine not_exists_fin3_coloring (s01 := -1) (s12 := -1) (s20 := -1) rfl ⟨χ, ?_, ?_, ?_⟩
  · have h := hχ (by simp [antibalancedTriangle] : antibalancedTriangle.toSimpleGraph.Adj 0 1)
    simpa [edgeSign_def, antibalancedTriangle] using h.symm
  · have h := hχ (by simp [antibalancedTriangle] : antibalancedTriangle.toSimpleGraph.Adj 1 2)
    simpa [edgeSign_def, antibalancedTriangle] using h.symm
  · have h := hχ (by simp [antibalancedTriangle] : antibalancedTriangle.toSimpleGraph.Adj 2 0)
    simpa [edgeSign_def, antibalancedTriangle] using h.symm

/-- Symmetric `{-1, 0, 1}` matrix on `Fin 3` with mixed diagonal loops `(+1, -1, 0)`. -/
def mixedLoopMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then -1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1
    else 0

/-- Matrix-induced signed graph on `Fin 3` with mixed diagonal loops `(+1, -1, 0)`. -/
def mixedLoopMatrixGraph : LoopedSignedGraph (Fin 3) :=
  ofMatrix mixedLoopMatrix
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)

/-- The interaction matrix of `mixedLoopMatrixGraph` recovers `mixedLoopMatrix`. -/
theorem mixedLoopMatrixGraph_interactionMatrix :
    mixedLoopMatrixGraph.interactionMatrix = mixedLoopMatrix :=
  interactionMatrix_ofMatrix mixedLoopMatrix _ _

/-- Diagonal trace witness on `mixedLoopMatrixGraph`: `dPos - dNeg = 0` and `dPos = 1`. -/
theorem mixedLoopMatrixGraph_sum_diag :
    (∑ i : Fin 3, mixedLoopMatrixGraph.interactionMatrix i i = 0) ∧
      mixedLoopMatrixGraph.dPos = 1 := by
  have hsum : ∑ i : Fin 3, mixedLoopMatrixGraph.interactionMatrix i i = 0 := by
    rw [mixedLoopMatrixGraph_interactionMatrix]
    decide
  have hdpos : mixedLoopMatrixGraph.dPos = 1 := by
    rw [dPos_def]
    have hfilt : (Finset.univ.filter fun v : Fin 3 ↦ mixedLoopMatrixGraph.loopWeight v = 1) =
        {0} := by
      ext v
      have hv0 : mixedLoopMatrixGraph.loopWeight 0 = 1 := by
        rw [← interactionMatrix_diag, mixedLoopMatrixGraph_interactionMatrix]; decide
      have hv1 : mixedLoopMatrixGraph.loopWeight 1 = -1 := by
        rw [← interactionMatrix_diag, mixedLoopMatrixGraph_interactionMatrix]; decide
      have hv2 : mixedLoopMatrixGraph.loopWeight 2 = 0 := by
        rw [← interactionMatrix_diag, mixedLoopMatrixGraph_interactionMatrix]; decide
      fin_cases v <;> simp [hv0, hv1, hv2]
    rw [hfilt, Finset.card_singleton]
  exact ⟨hsum, hdpos⟩

end Witnesses

end LoopedSignedGraph

end SimpleGraph
