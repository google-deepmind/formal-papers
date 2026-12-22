module

public import PaperLib.Algebra.ClusterAlgebra.OrderedMutation
public import PaperLib.Algebra.ClusterAlgebra.Seed
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.Order.Lattice

/-!
# Directed Weighted Quivers, Support-Graph Connectivity, and Mutation-Class Norm

Develops directed weighted quivers, source/sink mutations, support-graph connectivity invariance,
mutation finiteness and acyclicity, entrywise quiver supremum norms, and uniform mutation-class
boundedness on top of `PaperLib.Algebra.ClusterAlgebra.OrderedMutation`.

## Main declarations

- `Matrix.HasWeightedArrow`, `Matrix.IsAcyclicWeightedQuiver`, `Matrix.IsCyclicWeightedQuiver`,
  `Matrix.IsWeightedSource`, `Matrix.IsWeightedSink`,
  `Matrix.isAcyclicWeightedQuiver_orderedMatrixMutation_of_isWeightedSource`,
  `Matrix.isAcyclicWeightedQuiver_orderedMatrixMutation_of_isWeightedSink`
- `Matrix.quiverSupportGraph`, `Matrix.IsConnectedWeightedQuiver`,
  `Matrix.reachable_quiverSupportGraph_orderedMatrixMutation_iff`,
  `Matrix.isConnectedWeightedQuiver_orderedMatrixMutation_iff`,
  `Matrix.isConnectedWeightedQuiver_of_mem_orderedMutationClass`
- `Matrix.IsMutationFinite`, `Matrix.IsMutationAcyclic`, `Matrix.quiverNorm`,
  `Matrix.continuous_quiverNorm`, `Matrix.mutationClassNorm`, `Matrix.IsMutationBounded`,
  `Matrix.IsMutationFinite.isMutationBounded`,
  `Matrix.isMutationBounded_map_intCast_iff_isMutationFinite`
- `Matrix.orderedMatrixMutation_fin_two`, `Matrix.orderedMutationClass_fin_two`,
  `Matrix.isAcyclicWeightedQuiver_fin_two`, `Matrix.mutationClassNorm_fin_two`,
  `Matrix.a2RealWeightedQuiver`, `Matrix.isConnectedWeightedQuiver_a2RealWeightedQuiver`,
  `Matrix.mutationClassNorm_a2RealWeightedQuiver`

## Source correspondence

- `sec:ca-weighted-quivers`: entire module.
- `def:ca-weighted-quiver-orbit-norm`: `Matrix.HasWeightedArrow`,
  `Matrix.IsAcyclicWeightedQuiver`, `Matrix.IsCyclicWeightedQuiver`, `Matrix.IsWeightedSource`,
  `Matrix.IsWeightedSink`, `Matrix.quiverSupportGraph`, `Matrix.IsConnectedWeightedQuiver`,
  `Matrix.IsMutationFinite`, `Matrix.IsMutationAcyclic`, `Matrix.quiverNorm`,
  `Matrix.mutationClassNorm`, `Matrix.IsMutationBounded`.
- `thm:ca-weighted-quiver-connectivity-boundedness`:
  `Matrix.orderedMatrixMutation_of_isWeightedSource`,
  `Matrix.orderedMatrixMutation_of_isWeightedSink`,
  `Matrix.isAcyclicWeightedQuiver_orderedMatrixMutation_of_isWeightedSource`,
  `Matrix.isAcyclicWeightedQuiver_orderedMatrixMutation_of_isWeightedSink`,
  `Matrix.reachable_quiverSupportGraph_orderedMatrixMutation_iff`,
  `Matrix.isConnectedWeightedQuiver_of_mem_orderedMutationClass`, `Matrix.continuous_quiverNorm`,
  `Matrix.isMutationBounded_iff_bddAbove`, `Matrix.IsMutationFinite.isMutationBounded`,
  `Matrix.isMutationBounded_map_intCast_iff_isMutationFinite`,
  `Matrix.orderedMatrixMutation_fin_two`, `Matrix.orderedMutationClass_fin_two`,
  `Matrix.isAcyclicWeightedQuiver_fin_two`, `Matrix.mutationClassNorm_fin_two`.
- `rem:ca-weighted-quiver-rank-two-sharpness`: `Matrix.a2RealWeightedQuiver`,
  `Matrix.isConnectedWeightedQuiver_a2RealWeightedQuiver`,
  `Matrix.mutationClassNorm_a2RealWeightedQuiver`.

## References

* Roger Casals, Kenton Ke, *Boundedness criteria for real quivers of rank 3*, arXiv:2505.16955
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal ENNReal

namespace Matrix

/-! ### 1. Directed Weighted Quivers, Sources/Sinks, and Support-Graph Connectivity -/

section WeightedQuiverArrows
variable {K K' R : Type*} [Zero R] [LT R]

/-- `B.HasWeightedArrow i j` holds when `B` carries a positive-weight arrow `0 < B i j`. -/
def HasWeightedArrow (B : Matrix K K R) (i j : K) : Prop := 0 < B i j

theorem hasWeightedArrow_def (B : Matrix K K R) (i j : K) :
    B.HasWeightedArrow i j ↔ 0 < B i j := by rfl

@[simp, grind =] theorem hasWeightedArrow_iff {B : Matrix K K R} {i j : K} :
    B.HasWeightedArrow i j ↔ 0 < B i j := by rfl

/-- `B` is an acyclic weighted quiver if it admits no nonempty directed cycle. -/
def IsAcyclicWeightedQuiver (B : Matrix K K R) : Prop :=
  ∀ i : K, ¬ Relation.TransGen B.HasWeightedArrow i i

theorem isAcyclicWeightedQuiver_def (B : Matrix K K R) :
    B.IsAcyclicWeightedQuiver ↔ ∀ i : K, ¬ Relation.TransGen B.HasWeightedArrow i i := by rfl

@[grind =] theorem isAcyclicWeightedQuiver_iff {B : Matrix K K R} :
    B.IsAcyclicWeightedQuiver ↔ ∀ i : K, ¬ Relation.TransGen B.HasWeightedArrow i i := by rfl

/-- `B` is a cyclic weighted quiver if some vertex admits a nonempty directed cycle. -/
def IsCyclicWeightedQuiver (B : Matrix K K R) : Prop :=
  ∃ i : K, Relation.TransGen B.HasWeightedArrow i i

theorem isCyclicWeightedQuiver_def (B : Matrix K K R) :
    B.IsCyclicWeightedQuiver ↔ ∃ i : K, Relation.TransGen B.HasWeightedArrow i i := by rfl

@[grind =] theorem isCyclicWeightedQuiver_iff {B : Matrix K K R} :
    B.IsCyclicWeightedQuiver ↔ ∃ i : K, Relation.TransGen B.HasWeightedArrow i i := by rfl

@[simp, grind =] theorem not_isAcyclicWeightedQuiver_iff {B : Matrix K K R} :
    ¬ B.IsAcyclicWeightedQuiver ↔ B.IsCyclicWeightedQuiver := by
  rw [isAcyclicWeightedQuiver_def, isCyclicWeightedQuiver_def]; push Not; rfl

@[simp, grind =] theorem not_isCyclicWeightedQuiver_iff {B : Matrix K K R} :
    ¬ B.IsCyclicWeightedQuiver ↔ B.IsAcyclicWeightedQuiver := by
  rw [isAcyclicWeightedQuiver_def, isCyclicWeightedQuiver_def]; push Not; rfl

private lemma transGen_hasWeightedArrow_transpose {B : Matrix K K R} {i j : K}
    (h : Relation.TransGen Bᵀ.HasWeightedArrow i j) :
    Relation.TransGen B.HasWeightedArrow j i := by
  induction h with
  | single hab => exact .single hab
  | tail _ hbc ih => exact Relation.TransGen.head hbc ih

@[simp, grind =] theorem isAcyclicWeightedQuiver_transpose_iff (B : Matrix K K R) :
    Bᵀ.IsAcyclicWeightedQuiver ↔ B.IsAcyclicWeightedQuiver := by
  exact ⟨fun h i hi ↦ h i (by simpa using transGen_hasWeightedArrow_transpose (B := Bᵀ) hi),
    fun h i hi ↦ h i (transGen_hasWeightedArrow_transpose hi)⟩

@[simp, grind =] theorem isCyclicWeightedQuiver_transpose_iff (B : Matrix K K R) :
    Bᵀ.IsCyclicWeightedQuiver ↔ B.IsCyclicWeightedQuiver := by
  rw [← not_isAcyclicWeightedQuiver_iff, isAcyclicWeightedQuiver_transpose_iff,
    not_isAcyclicWeightedQuiver_iff]

private lemma transGen_hasWeightedArrow_submatrix (f : K' → K) {B : Matrix K K R} {i j : K'}
    (h : Relation.TransGen (B.submatrix f f).HasWeightedArrow i j) :
    Relation.TransGen B.HasWeightedArrow (f i) (f j) := by
  induction h with
  | single hab => exact .single hab
  | tail _ hbc ih => exact ih.tail hbc

@[simp, grind =] theorem isAcyclicWeightedQuiver_submatrix_equiv_iff (σ : K' ≃ K)
    (B : Matrix K K R) :
    (B.submatrix σ σ).IsAcyclicWeightedQuiver ↔ B.IsAcyclicWeightedQuiver := by
  rw [isAcyclicWeightedQuiver_def, isAcyclicWeightedQuiver_def]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ h (σ i) (transGen_hasWeightedArrow_submatrix σ hi)⟩
  have hi' : Relation.TransGen ((B.submatrix σ σ).submatrix σ.symm σ.symm).HasWeightedArrow i i :=
    by simpa using hi
  exact h (σ.symm i) (transGen_hasWeightedArrow_submatrix σ.symm hi')

@[simp, grind =] theorem isCyclicWeightedQuiver_submatrix_equiv_iff (σ : K' ≃ K)
    (B : Matrix K K R) :
    (B.submatrix σ σ).IsCyclicWeightedQuiver ↔ B.IsCyclicWeightedQuiver := by
  rw [← not_isAcyclicWeightedQuiver_iff, isAcyclicWeightedQuiver_submatrix_equiv_iff,
    not_isAcyclicWeightedQuiver_iff]

private lemma transGen_avoid_no_out {B B' : Matrix K K R} {k u v : K}
    (hout : ∀ j, ¬ B'.HasWeightedArrow k j) (heq : ∀ i j, i ≠ k → j ≠ k → B' i j = B i j)
    (h : Relation.TransGen B'.HasWeightedArrow u v) (hv : v ≠ k) :
    u ≠ k ∧ Relation.TransGen B.HasWeightedArrow u v := by
  induction h with
  | @single z huz =>
    have hu : u ≠ k := fun h ↦ hout z (h ▸ huz)
    exact ⟨hu, .single (by rwa [hasWeightedArrow_iff, ← heq u z hu hv])⟩
  | @tail w z _ hwz ih =>
    have hw : w ≠ k := fun h ↦ hout z (h ▸ hwz)
    exact ⟨(ih hw).1, (ih hw).2.tail (by rwa [hasWeightedArrow_iff, ← heq w z hw hv])⟩

private lemma transGen_avoid_no_in {B B' : Matrix K K R} {k u v : K}
    (hin : ∀ i, ¬ B'.HasWeightedArrow i k) (heq : ∀ i j, i ≠ k → j ≠ k → B' i j = B i j)
    (hu : u ≠ k) (h : Relation.TransGen B'.HasWeightedArrow u v) :
    v ≠ k ∧ Relation.TransGen B.HasWeightedArrow u v := by
  induction h with
  | @single z huz =>
    have hz : z ≠ k := fun h ↦ hin u (h ▸ huz)
    exact ⟨hz, .single (by rwa [hasWeightedArrow_iff, ← heq u z hu hz])⟩
  | @tail w z _ hwz ih =>
    have hz : z ≠ k := fun h ↦ hin w (h ▸ hwz)
    exact ⟨hz, ih.2.tail (by rwa [hasWeightedArrow_iff, ← heq w z ih.1 hz])⟩

end WeightedQuiverArrows

/-- For skew-symmetric `B`, negating `B` reverses all arrows and preserves acyclicity. -/
theorem isAcyclicWeightedQuiver_neg_iff {K R : Type*} [AddGroup R] [LT R] {B : Matrix K K R}
    (hB : Bᵀ = -B) : (-B).IsAcyclicWeightedQuiver ↔ B.IsAcyclicWeightedQuiver := by
  rw [← hB, isAcyclicWeightedQuiver_transpose_iff]

/-- For skew-symmetric `B`, negating `B` reverses all arrows and preserves cyclicity. -/
theorem isCyclicWeightedQuiver_neg_iff {K R : Type*} [AddGroup R] [LT R] {B : Matrix K K R}
    (hB : Bᵀ = -B) : (-B).IsCyclicWeightedQuiver ↔ B.IsCyclicWeightedQuiver := by
  rw [← hB, isCyclicWeightedQuiver_transpose_iff]

section WeightedSourceSinkDefs
variable {K R : Type*} [Zero R] [LE R]

/-- Vertex `k` is a weighted source of `B` if column `k` is nonpositive and row `k` nonnegative. -/
def IsWeightedSource (B : Matrix K K R) (k : K) : Prop :=
  (∀ i : K, B i k ≤ 0) ∧ (∀ j : K, 0 ≤ B k j)

theorem isWeightedSource_def (B : Matrix K K R) (k : K) :
    B.IsWeightedSource k ↔ (∀ i : K, B i k ≤ 0) ∧ (∀ j : K, 0 ≤ B k j) := by rfl

@[simp, grind =] theorem isWeightedSource_iff {B : Matrix K K R} {k : K} :
    B.IsWeightedSource k ↔ (∀ i : K, B i k ≤ 0) ∧ (∀ j : K, 0 ≤ B k j) := by rfl

/-- Vertex `k` is a weighted sink of `B` if column `k` is nonnegative and row `k` nonpositive. -/
def IsWeightedSink (B : Matrix K K R) (k : K) : Prop :=
  (∀ i : K, 0 ≤ B i k) ∧ (∀ j : K, B k j ≤ 0)

theorem isWeightedSink_def (B : Matrix K K R) (k : K) :
    B.IsWeightedSink k ↔ (∀ i : K, 0 ≤ B i k) ∧ (∀ j : K, B k j ≤ 0) := by rfl

@[simp, grind =] theorem isWeightedSink_iff {B : Matrix K K R} {k : K} :
    B.IsWeightedSink k ↔ (∀ i : K, 0 ≤ B i k) ∧ (∀ j : K, B k j ≤ 0) := by rfl

end WeightedSourceSinkDefs

section SourceSinkMutation
variable {K R : Type*} [DecidableEq K] [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Mutating at a weighted source `k` negates row/column `k` and fixes all other entries. -/
theorem orderedMatrixMutation_of_isWeightedSource {B : Matrix K K R} {k : K}
    (hk : B.IsWeightedSource k) :
    B.orderedMatrixMutation k = Matrix.of fun i j ↦ if i = k ∨ j = k then -B i j else B i j := by
  ext i j
  by_cases h : i = k ∨ j = k <;> simp [orderedMatrixMutation_apply, h,
    posPart_eq_zero.mpr (hk.1 i), negPart_eq_zero.mpr (hk.2 j)]

/-- Mutating at a weighted sink `k` negates row/column `k` and fixes all other entries. -/
theorem orderedMatrixMutation_of_isWeightedSink {B : Matrix K K R} {k : K}
    (hk : B.IsWeightedSink k) :
    B.orderedMatrixMutation k = Matrix.of fun i j ↦ if i = k ∨ j = k then -B i j else B i j := by
  ext i j
  by_cases h : i = k ∨ j = k <;> simp [orderedMatrixMutation_apply, h,
    negPart_eq_zero.mpr (hk.1 i), posPart_eq_zero.mpr (hk.2 j)]

/-- Mutating at a weighted source `k` turns `k` into a weighted sink. -/
theorem isWeightedSink_orderedMatrixMutation_of_isWeightedSource {B : Matrix K K R} {k : K}
    (hk : B.IsWeightedSource k) : (B.orderedMatrixMutation k).IsWeightedSink k :=
  ⟨fun i ↦ by simp [hk.1 i], fun j ↦ by simp [hk.2 j]⟩

/-- Mutating at a weighted sink `k` turns `k` into a weighted source. -/
theorem isWeightedSource_orderedMatrixMutation_of_isWeightedSink {B : Matrix K K R} {k : K}
    (hk : B.IsWeightedSink k) : (B.orderedMatrixMutation k).IsWeightedSource k :=
  ⟨fun i ↦ by simp [hk.1 i], fun j ↦ by simp [hk.2 j]⟩

/-- Mutating an acyclic weighted quiver at a weighted source preserves acyclicity. -/
theorem isAcyclicWeightedQuiver_orderedMatrixMutation_of_isWeightedSource {B : Matrix K K R}
    {k : K} (hB : B.IsAcyclicWeightedQuiver) (hk : B.IsWeightedSource k) :
    (B.orderedMatrixMutation k).IsAcyclicWeightedQuiver := by
  intro i hi
  have hout : ∀ j, ¬ (B.orderedMatrixMutation k).HasWeightedArrow k j := fun j hj ↦
    not_lt_of_ge ((isWeightedSink_orderedMatrixMutation_of_isWeightedSource hk).2 j) hj
  have hik : i ≠ k := fun h ↦ by
    rcases Relation.TransGen.head'_iff.mp (h ▸ hi) with ⟨j, hkj, _⟩; exact hout j hkj
  refine hB i (transGen_avoid_no_out hout (fun a b ha hb ↦ ?_) hi hik).2
  rw [orderedMatrixMutation_of_isWeightedSource hk]; simp [ha, hb]

/-- Mutating an acyclic weighted quiver at a weighted sink preserves acyclicity. -/
theorem isAcyclicWeightedQuiver_orderedMatrixMutation_of_isWeightedSink {B : Matrix K K R}
    {k : K} (hB : B.IsAcyclicWeightedQuiver) (hk : B.IsWeightedSink k) :
    (B.orderedMatrixMutation k).IsAcyclicWeightedQuiver := by
  intro i hi
  have hin : ∀ a, ¬ (B.orderedMatrixMutation k).HasWeightedArrow a k := fun a ha ↦
    not_lt_of_ge ((isWeightedSource_orderedMatrixMutation_of_isWeightedSink hk).1 a) ha
  have hik : i ≠ k := by
    rintro rfl; cases hi with | single hkk => exact hin i hkk | tail _ hwk => exact hin _ hwk
  refine hB i (transGen_avoid_no_in hin (fun a b ha hb ↦ ?_) hik hi).2
  rw [orderedMatrixMutation_of_isWeightedSink hk]; simp [ha, hb]

end SourceSinkMutation

section SupportGraphConnectivity
variable {K K' R : Type*}

/-- Undirected support graph on `K` joining `i ≠ j` whenever `B i j ≠ 0` or `B j i ≠ 0`. -/
def quiverSupportGraph [Zero R] (B : Matrix K K R) : SimpleGraph K :=
  SimpleGraph.fromRel fun i j ↦ B i j ≠ 0

theorem quiverSupportGraph_def [Zero R] (B : Matrix K K R) :
    B.quiverSupportGraph = SimpleGraph.fromRel fun i j ↦ B i j ≠ 0 := by rfl

@[simp, grind =] theorem quiverSupportGraph_adj [Zero R] (B : Matrix K K R) (i j : K) :
    B.quiverSupportGraph.Adj i j ↔ i ≠ j ∧ (B i j ≠ 0 ∨ B j i ≠ 0) := by
  exact SimpleGraph.fromRel_adj _ i j

@[simp, grind =] theorem quiverSupportGraph_neg [AddGroup R] (B : Matrix K K R) :
    (-B).quiverSupportGraph = B.quiverSupportGraph := by ext i j; simp

/-- A matrix `B` defines a connected weighted quiver when `B.quiverSupportGraph` is connected. -/
def IsConnectedWeightedQuiver [Zero R] (B : Matrix K K R) : Prop :=
  B.quiverSupportGraph.Connected

theorem isConnectedWeightedQuiver_def [Zero R] (B : Matrix K K R) :
    B.IsConnectedWeightedQuiver ↔ B.quiverSupportGraph.Connected := by rfl

@[grind =] theorem isConnectedWeightedQuiver_iff [Zero R] {B : Matrix K K R} :
    B.IsConnectedWeightedQuiver ↔ B.quiverSupportGraph.Connected := by rfl

@[simp, grind =] theorem isConnectedWeightedQuiver_neg_iff [AddGroup R] (B : Matrix K K R) :
    (-B).IsConnectedWeightedQuiver ↔ B.IsConnectedWeightedQuiver := by
  simp [isConnectedWeightedQuiver_def]

@[simp, grind =] theorem isConnectedWeightedQuiver_submatrix_equiv_iff [Zero R] (σ : K' ≃ K)
    (B : Matrix K K R) :
    (B.submatrix σ σ).IsConnectedWeightedQuiver ↔ B.IsConnectedWeightedQuiver := by
  exact SimpleGraph.Iso.connected_iff { toEquiv := σ, map_rel_iff' := by simp [σ.injective.eq_iff] }

section MutationReachability
variable [DecidableEq K] [Ring R] [LinearOrder R]

private lemma reachable_of_mutated_entry_ne_zero {B : Matrix K K R} {k i j : K} (hij : i ≠ j)
    (hne : B.orderedMatrixMutation k i j ≠ 0) : B.quiverSupportGraph.Reachable i j := by
  obtain rfl | hi := eq_or_ne i k
  · rw [orderedMatrixMutation_apply_row, neg_ne_zero] at hne
    exact SimpleGraph.Adj.reachable ((B.quiverSupportGraph_adj i j).mpr ⟨hij, Or.inl hne⟩)
  obtain rfl | hj := eq_or_ne j k
  · rw [orderedMatrixMutation_apply_col, neg_ne_zero] at hne
    exact SimpleGraph.Adj.reachable ((B.quiverSupportGraph_adj i j).mpr ⟨hij, Or.inl hne⟩)
  by_cases hBij : B i j = 0
  · have hBik : B i k ≠ 0 := fun h0 ↦
      hne ((orderedMatrixMutation_apply_of_apply_col_eq_zero hi h0 j).trans hBij)
    have hBkj : B k j ≠ 0 := fun h0 ↦
      hne ((orderedMatrixMutation_apply_of_apply_row_eq_zero hj h0 i).trans hBij)
    exact (SimpleGraph.Adj.reachable ((B.quiverSupportGraph_adj i k).mpr ⟨hi, Or.inl hBik⟩)).trans
      (SimpleGraph.Adj.reachable
        ((B.quiverSupportGraph_adj k j).mpr ⟨Ne.symm hj, Or.inl hBkj⟩))
  · exact SimpleGraph.Adj.reachable ((B.quiverSupportGraph_adj i j).mpr ⟨hij, Or.inl hBij⟩)

private lemma walk_to_reachable {B : Matrix K K R} {k u v : K}
    (p : (B.orderedMatrixMutation k).quiverSupportGraph.Walk u v) :
    B.quiverSupportGraph.Reachable u v := by
  induction p with
  | nil => exact .rfl
  | @cons a b _ hab _ ih =>
    rw [quiverSupportGraph_adj] at hab
    exact (hab.2.elim (reachable_of_mutated_entry_ne_zero hab.1) fun hba ↦
      (reachable_of_mutated_entry_ne_zero hab.1.symm hba).symm).trans ih

/-- Support-graph reachability is invariant under ordered-ring matrix mutation. -/
@[simp, grind =] theorem reachable_quiverSupportGraph_orderedMatrixMutation_iff
    (B : Matrix K K R) (k u v : K) :
    (B.orderedMatrixMutation k).quiverSupportGraph.Reachable u v ↔
      B.quiverSupportGraph.Reachable u v := by
  refine ⟨fun h ↦ h.elim walk_to_reachable, fun h ↦ ?_⟩
  have h' : ((B.orderedMatrixMutation k).orderedMatrixMutation k).quiverSupportGraph.Reachable
      u v := by
    rwa [orderedMatrixMutation_orderedMatrixMutation]
  exact h'.elim walk_to_reachable

/-- Support-graph connectivity is invariant under ordered-ring matrix mutation. -/
@[simp, grind =] theorem isConnectedWeightedQuiver_orderedMatrixMutation_iff (B : Matrix K K R)
    (k : K) :
    (B.orderedMatrixMutation k).IsConnectedWeightedQuiver ↔ B.IsConnectedWeightedQuiver := by
  simp [isConnectedWeightedQuiver_def, SimpleGraph.connected_iff_exists_forall_reachable]

/-- Support-graph connectivity is preserved across the entire mutation class of `B`. -/
theorem isConnectedWeightedQuiver_of_mem_orderedMutationClass {B B' : Matrix K K R}
    (hB : B.IsConnectedWeightedQuiver) (hB' : B' ∈ B.orderedMutationClass) :
    B'.IsConnectedWeightedQuiver := by
  suffices ∀ w : List K, ∀ A : Matrix K K R,
      A.IsConnectedWeightedQuiver → (A.orderedMatrixAtWord w).IsConnectedWeightedQuiver by
    rcases mem_orderedMutationClass_iff.mp hB' with ⟨w, rfl⟩
    exact this w B hB
  intro w
  induction w with
  | nil => intro A hA; simpa using hA
  | cons k w ih =>
    intro A hA
    rw [orderedMatrixAtWord_cons]
    exact ih _ ((A.isConnectedWeightedQuiver_orderedMatrixMutation_iff k).mpr hA)

end MutationReachability
end SupportGraphConnectivity

/-! ### 2. Mutation Finiteness, Mutation Acyclicity, Quiver Norm, and Boundedness -/

section FinitenessAndAcyclicity
variable {K K' R : Type*} [DecidableEq K] [Ring R] [LinearOrder R]

/-- `B` is mutation-finite if its mutation class `B.orderedMutationClass` is finite. -/
def IsMutationFinite (B : Matrix K K R) : Prop := B.orderedMutationClass.Finite

theorem isMutationFinite_def (B : Matrix K K R) :
    B.IsMutationFinite ↔ B.orderedMutationClass.Finite := by rfl

@[grind =] theorem isMutationFinite_iff {B : Matrix K K R} :
    B.IsMutationFinite ↔ B.orderedMutationClass.Finite := by rfl

theorem isMutationFinite_iff_of_mem {B B' : Matrix K K R} (h : B' ∈ B.orderedMutationClass) :
    B'.IsMutationFinite ↔ B.IsMutationFinite := by
  rw [isMutationFinite_def, isMutationFinite_def, orderedMutationClass_eq_of_mem h]

@[simp, grind =] theorem isMutationFinite_orderedMatrixMutation_iff (B : Matrix K K R) (k : K) :
    (B.orderedMatrixMutation k).IsMutationFinite ↔ B.IsMutationFinite :=
  isMutationFinite_iff_of_mem (B.orderedMatrixMutation_mem_orderedMutationClass k)

@[simp, grind =] theorem isMutationFinite_neg_iff (B : Matrix K K R) :
    (-B).IsMutationFinite ↔ B.IsMutationFinite := by
  have heq : (-B).orderedMutationClass = Neg.neg '' B.orderedMutationClass := by
    ext A; simp [mem_orderedMutationClass_neg_iff]
  rw [isMutationFinite_def, isMutationFinite_def, heq]
  exact Set.finite_image_iff neg_injective.injOn

@[simp, grind =] theorem isMutationFinite_submatrix_equiv_iff [DecidableEq K'] (σ : K' ≃ K)
    (B : Matrix K K R) : (B.submatrix σ σ).IsMutationFinite ↔ B.IsMutationFinite := by
  let e : Matrix K K R ≃ Matrix K' K' R :=
    ⟨fun A ↦ A.submatrix σ σ, fun A ↦ A.submatrix σ.symm σ.symm, fun A ↦ by simp,
      fun A ↦ by simp⟩
  have heq : (B.submatrix σ σ).orderedMutationClass = e '' B.orderedMutationClass := by
    ext A
    exact ⟨fun h ↦ ⟨e.symm A, (mem_orderedMutationClass_submatrix_equiv_iff σ).mp h,
      e.apply_symm_apply A⟩, fun ⟨_, hA₀, hA⟩ ↦
        hA ▸ (submatrix_equiv_mem_orderedMutationClass_iff σ).mpr hA₀⟩
  rw [isMutationFinite_def, isMutationFinite_def, heq]
  exact Set.finite_image_iff e.injective.injOn

/-- `B` is mutation-acyclic if some matrix in `B.orderedMutationClass` is acyclic. -/
def IsMutationAcyclic (B : Matrix K K R) : Prop :=
  ∃ B' ∈ B.orderedMutationClass, B'.IsAcyclicWeightedQuiver

theorem isMutationAcyclic_def (B : Matrix K K R) :
    B.IsMutationAcyclic ↔ ∃ B' ∈ B.orderedMutationClass, B'.IsAcyclicWeightedQuiver := by rfl

@[grind =] theorem isMutationAcyclic_iff {B : Matrix K K R} :
    B.IsMutationAcyclic ↔ ∃ B' ∈ B.orderedMutationClass, B'.IsAcyclicWeightedQuiver := by rfl

theorem IsAcyclicWeightedQuiver.isMutationAcyclic {B : Matrix K K R}
    (hB : B.IsAcyclicWeightedQuiver) : B.IsMutationAcyclic := by
  exact ⟨B, B.self_mem_orderedMutationClass, hB⟩

theorem isMutationAcyclic_iff_of_mem {B B' : Matrix K K R} (h : B' ∈ B.orderedMutationClass) :
    B'.IsMutationAcyclic ↔ B.IsMutationAcyclic := by
  rw [isMutationAcyclic_def, isMutationAcyclic_def, orderedMutationClass_eq_of_mem h]

@[simp, grind =] theorem isMutationAcyclic_orderedMatrixMutation_iff (B : Matrix K K R)
    (k : K) : (B.orderedMatrixMutation k).IsMutationAcyclic ↔ B.IsMutationAcyclic :=
  isMutationAcyclic_iff_of_mem (B.orderedMatrixMutation_mem_orderedMutationClass k)

@[simp, grind =] theorem isMutationAcyclic_submatrix_equiv_iff [DecidableEq K'] (σ : K' ≃ K)
    (B : Matrix K K R) : (B.submatrix σ σ).IsMutationAcyclic ↔ B.IsMutationAcyclic := by
  exact ⟨fun ⟨B', hB', hacyc⟩ ↦ ⟨B'.submatrix σ.symm σ.symm,
      (mem_orderedMutationClass_submatrix_equiv_iff σ).mp hB',
      by rwa [isAcyclicWeightedQuiver_submatrix_equiv_iff σ.symm]⟩,
    fun ⟨B', hB', hacyc⟩ ↦ ⟨B'.submatrix σ σ,
      (submatrix_equiv_mem_orderedMutationClass_iff σ).mpr hB',
      (isAcyclicWeightedQuiver_submatrix_equiv_iff σ B').mpr hacyc⟩⟩

end FinitenessAndAcyclicity

private lemma isMutationAcyclic_neg_imp {K R : Type*} [DecidableEq K] [CommRing R]
    [LinearOrder R] {B : Matrix K K R} (hB : Bᵀ = -B) (h : B.IsMutationAcyclic) :
    (-B).IsMutationAcyclic := by
  rcases h with ⟨B', hB', hacyc⟩
  exact ⟨-B', neg_mem_orderedMutationClass_neg_iff.mpr hB',
    (isAcyclicWeightedQuiver_neg_iff (skewSymm_of_mem_orderedMutationClass hB hB')).mpr hacyc⟩

theorem isMutationAcyclic_neg_iff {K R : Type*} [DecidableEq K] [CommRing R] [LinearOrder R]
    {B : Matrix K K R} (hB : Bᵀ = -B) : (-B).IsMutationAcyclic ↔ B.IsMutationAcyclic :=
  ⟨fun h ↦ by simpa using isMutationAcyclic_neg_imp (by rw [transpose_neg, hB]) h,
    isMutationAcyclic_neg_imp hB⟩

/-- Casting an integer matrix to `ℝ` preserves and reflects `IsMutationFinite`. -/
@[simp, grind =] theorem isMutationFinite_map_intCast_iff {K : Type*} [DecidableEq K]
    (B : Matrix K K ℤ) : (B.map (Int.cast : ℤ → ℝ)).IsMutationFinite ↔ B.IsMutationFinite := by
  have hinj : Function.Injective fun A : Matrix K K ℤ ↦ A.map (Int.cast : ℤ → ℝ) := fun A₁ A₂ h ↦
    Matrix.ext fun i j ↦ Int.cast_injective (congr_fun (congr_fun h i) j)
  have heq : (B.map (Int.cast : ℤ → ℝ)).orderedMutationClass =
      (fun A : Matrix K K ℤ ↦ A.map Int.cast) '' B.orderedMutationClass := by
    ext A
    simp only [Set.mem_image, mem_orderedMutationClass_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨B.orderedMatrixAtWord w, ⟨w, rfl⟩,
        (orderedMatrixAtWord_map_intCast B w).symm.trans hw⟩,
      fun ⟨_, ⟨w, rfl⟩, hA⟩ ↦ ⟨w, (orderedMatrixAtWord_map_intCast B w).trans hA⟩⟩
  rw [isMutationFinite_def, isMutationFinite_def, heq]
  exact Set.finite_image_iff hinj.injOn

section QuiverNorm
variable {K K' : Type*} [Fintype K]

/-- Entrywise supremum norm `sup_{i, j} |B i j|` of `B : Matrix K K ℝ` (`0` when `K` is empty). -/
def quiverNorm (B : Matrix K K ℝ) : ℝ :=
  (((Finset.univ : Finset (K × K)).sup fun p ↦ ‖B p.1 p.2‖₊ : ℝ≥0) : ℝ)

theorem quiverNorm_def (B : Matrix K K ℝ) :
    B.quiverNorm = (((Finset.univ : Finset (K × K)).sup fun p ↦ ‖B p.1 p.2‖₊ : ℝ≥0) : ℝ) := by rfl

theorem quiverNorm_nonneg (B : Matrix K K ℝ) : 0 ≤ B.quiverNorm := by exact NNReal.coe_nonneg _

theorem abs_apply_le_quiverNorm (B : Matrix K K ℝ) (i j : K) : |B i j| ≤ B.quiverNorm := by
  rw [quiverNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun p : K × K ↦ ‖B p.1 p.2‖₊)
    (Finset.mem_univ (i, j)))

theorem quiverNorm_le_iff {B : Matrix K K ℝ} {c : ℝ} (hc : 0 ≤ c) :
    B.quiverNorm ≤ c ↔ ∀ i j : K, |B i j| ≤ c := by
  rw [quiverNorm_def, ← NNReal.coe_mk c hc, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h i j ↦ ?_, fun h ⟨i, j⟩ _ ↦ ?_⟩
  · have hij := NNReal.coe_le_coe.mpr (h (i, j) (Finset.mem_univ _))
    rwa [coe_nnNorm, Real.norm_eq_abs, NNReal.coe_mk] at hij
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_mk]; exact h i j

theorem lt_quiverNorm_iff_of_nonneg {B : Matrix K K ℝ} {c : ℝ} (hc : 0 ≤ c) :
    c < B.quiverNorm ↔ ∃ i j : K, c < |B i j| := by
  rw [← not_le, quiverNorm_le_iff hc]; push Not; rfl

theorem lt_quiverNorm_iff [Nonempty K] {B : Matrix K K ℝ} {c : ℝ} :
    c < B.quiverNorm ↔ ∃ i j : K, c < |B i j| := by
  rcases le_or_gt 0 c with hc | hc
  · exact lt_quiverNorm_iff_of_nonneg hc
  · obtain ⟨i⟩ := ‹Nonempty K›
    exact ⟨fun _ ↦ ⟨i, i, hc.trans_le (abs_nonneg (B i i))⟩,
      fun _ ↦ hc.trans_le B.quiverNorm_nonneg⟩

@[simp, grind =] theorem quiverNorm_zero : (0 : Matrix K K ℝ).quiverNorm = 0 := by
  simp [quiverNorm_def]

@[simp, grind =] theorem quiverNorm_neg (B : Matrix K K ℝ) : (-B).quiverNorm = B.quiverNorm := by
  simp [quiverNorm_def]

@[simp, grind =] theorem quiverNorm_transpose (B : Matrix K K ℝ) :
    Bᵀ.quiverNorm = B.quiverNorm :=
  le_antisymm
    ((quiverNorm_le_iff B.quiverNorm_nonneg).mpr fun i j ↦ B.abs_apply_le_quiverNorm j i)
    ((quiverNorm_le_iff Bᵀ.quiverNorm_nonneg).mpr fun i j ↦ Bᵀ.abs_apply_le_quiverNorm j i)

@[simp, grind =] theorem quiverNorm_submatrix_equiv [Fintype K'] (σ : K' ≃ K)
    (B : Matrix K K ℝ) : (B.submatrix σ σ).quiverNorm = B.quiverNorm := by
  refine le_antisymm ((quiverNorm_le_iff B.quiverNorm_nonneg).mpr fun i j ↦
    B.abs_apply_le_quiverNorm (σ i) (σ j))
    ((quiverNorm_le_iff (B.submatrix σ σ).quiverNorm_nonneg).mpr fun i j ↦ ?_)
  simpa using (B.submatrix σ σ).abs_apply_le_quiverNorm (σ.symm i) (σ.symm j)

/-- `quiverNorm` is continuous on `Matrix K K ℝ`. -/
theorem continuous_quiverNorm : Continuous (quiverNorm : Matrix K K ℝ → ℝ) := by
  classical
  suffices ∀ s : Finset (K × K),
      Continuous fun B : Matrix K K ℝ ↦ s.sup fun p ↦ ‖B p.1 p.2‖₊ from
    NNReal.continuous_coe.comp (this Finset.univ)
  intro s
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert p s _ ih =>
    simp only [Finset.sup_insert]
    exact (continuous_nnNorm.comp (continuous_id.matrix_elem p.1 p.2)).sup ih

end QuiverNorm

section MutationClassNormAndBoundedness
variable {K K' : Type*} [Fintype K] [DecidableEq K]

/-- Extended supremum `⨆ B' ∈ B.orderedMutationClass, ENNReal.ofReal B'.quiverNorm` in `ℝ≥0∞`. -/
noncomputable def mutationClassNorm (B : Matrix K K ℝ) : ℝ≥0∞ :=
  ⨆ B' ∈ B.orderedMutationClass, ENNReal.ofReal B'.quiverNorm

theorem mutationClassNorm_def (B : Matrix K K ℝ) :
    B.mutationClassNorm = ⨆ B' ∈ B.orderedMutationClass, ENNReal.ofReal B'.quiverNorm := by rfl

theorem ennreal_ofReal_quiverNorm_le_mutationClassNorm_of_mem {B B' : Matrix K K ℝ}
    (h : B' ∈ B.orderedMutationClass) : ENNReal.ofReal B'.quiverNorm ≤ B.mutationClassNorm := by
  exact le_biSup (fun A ↦ ENNReal.ofReal A.quiverNorm) h

theorem ennreal_ofReal_quiverNorm_le_mutationClassNorm (B : Matrix K K ℝ) :
    ENNReal.ofReal B.quiverNorm ≤ B.mutationClassNorm :=
  ennreal_ofReal_quiverNorm_le_mutationClassNorm_of_mem B.self_mem_orderedMutationClass

theorem mutationClassNorm_eq_of_mem {B B' : Matrix K K ℝ} (h : B' ∈ B.orderedMutationClass) :
    B'.mutationClassNorm = B.mutationClassNorm := by
  rw [mutationClassNorm_def, mutationClassNorm_def, orderedMutationClass_eq_of_mem h]

@[simp, grind =] theorem mutationClassNorm_orderedMatrixMutation (B : Matrix K K ℝ) (k : K) :
    (B.orderedMatrixMutation k).mutationClassNorm = B.mutationClassNorm :=
  mutationClassNorm_eq_of_mem (B.orderedMatrixMutation_mem_orderedMutationClass k)

@[simp, grind =] theorem mutationClassNorm_neg (B : Matrix K K ℝ) :
    (-B).mutationClassNorm = B.mutationClassNorm := by
  refine le_antisymm (iSup₂_le fun B' hB' ↦ ?_) (iSup₂_le fun B' hB' ↦ ?_)
  · simpa using ennreal_ofReal_quiverNorm_le_mutationClassNorm_of_mem
      (mem_orderedMutationClass_neg_iff.mp hB')
  · simpa using ennreal_ofReal_quiverNorm_le_mutationClassNorm_of_mem
      (neg_mem_orderedMutationClass_neg_iff.mpr hB')

@[simp, grind =] theorem mutationClassNorm_submatrix_equiv [Fintype K'] [DecidableEq K']
    (σ : K' ≃ K) (B : Matrix K K ℝ) :
    (B.submatrix σ σ).mutationClassNorm = B.mutationClassNorm := by
  refine le_antisymm (iSup₂_le fun B' hB' ↦ ?_) (iSup₂_le fun B' hB' ↦ ?_)
  · simpa using ennreal_ofReal_quiverNorm_le_mutationClassNorm_of_mem
      ((mem_orderedMutationClass_submatrix_equiv_iff σ).mp hB')
  · simpa using ennreal_ofReal_quiverNorm_le_mutationClassNorm_of_mem
      ((submatrix_equiv_mem_orderedMutationClass_iff σ).mpr hB')

theorem mutationClassNorm_le_ofReal_iff {B : Matrix K K ℝ} {c : ℝ} (hc : 0 ≤ c) :
    B.mutationClassNorm ≤ ENNReal.ofReal c ↔
      ∀ B' ∈ B.orderedMutationClass, B'.quiverNorm ≤ c := by
  rw [mutationClassNorm_def, iSup₂_le_iff]
  exact forall₂_congr fun _ _ ↦ ENNReal.ofReal_le_ofReal_iff hc

/-- `B : Matrix K K ℝ` is mutation-bounded if `B.mutationClassNorm < ⊤`. -/
def IsMutationBounded (B : Matrix K K ℝ) : Prop := B.mutationClassNorm < ⊤

theorem isMutationBounded_def (B : Matrix K K ℝ) :
    B.IsMutationBounded ↔ B.mutationClassNorm < ⊤ := by rfl

@[grind =] theorem isMutationBounded_iff {B : Matrix K K ℝ} :
    B.IsMutationBounded ↔ B.mutationClassNorm < ⊤ := by rfl

/-- `B` is mutation-bounded iff `quiverNorm` is uniformly bounded on `B.orderedMutationClass`. -/
theorem isMutationBounded_iff_exists_bound {B : Matrix K K ℝ} :
    B.IsMutationBounded ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ B' ∈ B.orderedMutationClass, B'.quiverNorm ≤ M := by
  rw [isMutationBounded_def]
  refine ⟨fun h ↦ ⟨B.mutationClassNorm.toReal, ENNReal.toReal_nonneg, ?_⟩,
    fun ⟨M, hM, hbound⟩ ↦ ((mutationClassNorm_le_ofReal_iff hM).mpr hbound).trans_lt
      ENNReal.ofReal_lt_top⟩
  rw [← mutationClassNorm_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.ne]

/-- `B` is mutation-bounded iff `quiverNorm '' B.orderedMutationClass` is bounded above in `ℝ`. -/
theorem isMutationBounded_iff_bddAbove {B : Matrix K K ℝ} :
    B.IsMutationBounded ↔ BddAbove (quiverNorm '' B.orderedMutationClass) := by
  rw [isMutationBounded_iff_exists_bound]
  exact ⟨fun ⟨M, _, hM⟩ ↦ ⟨M, by rintro _ ⟨B', hB', rfl⟩; exact hM B' hB'⟩,
    fun ⟨M, hM⟩ ↦ ⟨max M 0, le_max_right M 0, fun B' hB' ↦
      (hM ⟨B', hB', rfl⟩).trans (le_max_left M 0)⟩⟩

/-- Entrywise characterization of `IsMutationBounded`. -/
theorem isMutationBounded_iff_exists_entry_bound {B : Matrix K K ℝ} :
    B.IsMutationBounded ↔ ∃ M : ℝ, ∀ B' ∈ B.orderedMutationClass, ∀ i j : K, |B' i j| ≤ M := by
  rw [isMutationBounded_iff_exists_bound]
  exact ⟨fun ⟨M, _, hM⟩ ↦ ⟨M, fun B' hB' i j ↦
      (B'.abs_apply_le_quiverNorm i j).trans (hM B' hB')⟩,
    fun ⟨M, hM⟩ ↦ ⟨max M 0, le_max_right M 0, fun B' hB' ↦
      (quiverNorm_le_iff (le_max_right M 0)).mpr fun i j ↦
        (hM B' hB' i j).trans (le_max_left M 0)⟩⟩

theorem not_isMutationBounded_iff {B : Matrix K K ℝ} :
    ¬ B.IsMutationBounded ↔ ∀ M : ℝ, ∃ B' ∈ B.orderedMutationClass, M < B'.quiverNorm := by
  have haux : B.IsMutationBounded ↔ ∃ M : ℝ, ∀ B' ∈ B.orderedMutationClass, B'.quiverNorm ≤ M := by
    rw [isMutationBounded_iff_exists_bound]
    exact ⟨fun ⟨M, _, h⟩ ↦ ⟨M, h⟩, fun ⟨M, h⟩ ↦
      ⟨max M 0, le_max_right M 0, fun B' hB' ↦ (h B' hB').trans (le_max_left M 0)⟩⟩
  rw [haux]; push Not; rfl

theorem isMutationBounded_iff_of_mem {B B' : Matrix K K ℝ}
    (h : B' ∈ B.orderedMutationClass) :
    B'.IsMutationBounded ↔ B.IsMutationBounded := by
  rw [isMutationBounded_def, isMutationBounded_def, mutationClassNorm_eq_of_mem h]

@[simp, grind =] theorem isMutationBounded_orderedMatrixMutation_iff (B : Matrix K K ℝ)
    (k : K) : (B.orderedMatrixMutation k).IsMutationBounded ↔ B.IsMutationBounded := by
  simp [isMutationBounded_def]

@[simp, grind =] theorem isMutationBounded_neg_iff (B : Matrix K K ℝ) :
    (-B).IsMutationBounded ↔ B.IsMutationBounded := by simp [isMutationBounded_def]

@[simp, grind =] theorem isMutationBounded_submatrix_equiv_iff [Fintype K'] [DecidableEq K']
    (σ : K' ≃ K) (B : Matrix K K ℝ) :
    (B.submatrix σ σ).IsMutationBounded ↔ B.IsMutationBounded := by simp [isMutationBounded_def]

/-- Every mutation-finite real matrix is mutation-bounded. -/
theorem IsMutationFinite.isMutationBounded {B : Matrix K K ℝ} (h : B.IsMutationFinite) :
    B.IsMutationBounded := isMutationBounded_iff_bddAbove.mpr (h.image quiverNorm).bddAbove

/-- For an integer matrix cast to `ℝ`, mutation boundedness is equivalent to mutation finiteness. -/
theorem isMutationBounded_map_intCast_iff_isMutationFinite (B : Matrix K K ℤ) :
    (B.map (Int.cast : ℤ → ℝ)).IsMutationBounded ↔
      (B.map (Int.cast : ℤ → ℝ)).IsMutationFinite := by
  refine ⟨fun h ↦ ?_, IsMutationFinite.isMutationBounded⟩
  rw [isMutationFinite_map_intCast_iff, isMutationFinite_def]
  obtain ⟨M, _, hM⟩ := isMutationBounded_iff_exists_bound.mp h
  let N : ℤ := ⌈M⌉₊
  have hMN : M ≤ (N : ℝ) := by exact_mod_cast Nat.le_ceil M
  let uncurryMat : Matrix K K ℤ → (K × K → ℤ) := fun A p ↦ A p.1 p.2
  have hinj : Function.Injective uncurryMat := fun A₁ A₂ h ↦
    Matrix.ext fun i j ↦ congr_fun h (i, j)
  refine ((Set.Finite.pi fun _ ↦ Set.finite_Icc (-N) N).preimage hinj.injOn).subset ?_
  intro A hA ⟨i, j⟩ _
  rcases mem_orderedMutationClass_iff.mp hA with ⟨w, rfl⟩
  have hmem : (B.orderedMatrixAtWord w).map (Int.cast : ℤ → ℝ) ∈
      (B.map (Int.cast : ℤ → ℝ)).orderedMutationClass :=
    mem_orderedMutationClass_iff.mpr ⟨w, orderedMatrixAtWord_map_intCast B w⟩
  have hij : |((B.orderedMatrixAtWord w i j : ℤ) : ℝ)| ≤ (N : ℝ) :=
    (((B.orderedMatrixAtWord w).map Int.cast).abs_apply_le_quiverNorm i j).trans
      ((hM _ hmem).trans hMN)
  rw [← Int.cast_abs, Int.cast_le] at hij
  exact abs_le.mp hij

end MutationClassNormAndBoundedness

/-! ### 3. Rank-Two Classification and Concrete Witnesses on `Fin 2` -/

section RankTwoAndWitnesses

private lemma apply_self_eq_zero_of_skewSymm {K R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] {B : Matrix K K R} (hB : Bᵀ = -B) (i : K) : B i i = 0 := by
  have hii : B i i = -B i i := congr_fun (congr_fun hB i) i
  rcases lt_trichotomy (B i i) 0 with hlt | heq | hgt
  · exact absurd (hii ▸ neg_pos.mpr hlt) (not_lt_of_gt hlt)
  · exact heq
  · exact absurd (hii ▸ neg_lt_zero.mpr hgt) (not_lt_of_gt hgt)

section FinTwoRing
variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Every skew-symmetric `2 × 2` matrix mutates to its negation in every direction `k : Fin 2`. -/
theorem orderedMatrixMutation_fin_two {B : Matrix (Fin 2) (Fin 2) R} (hB : Bᵀ = -B)
    (k : Fin 2) : B.orderedMatrixMutation k = -B := by
  ext i j
  by_cases h : i = k ∨ j = k; · simp [orderedMatrixMutation_apply, h]
  push Not at h
  have hij : i = j := by fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
  subst hij
  have hdiag := apply_self_eq_zero_of_skewSymm hB i
  have hki : B k i = -B i k := congr_fun (congr_fun hB i) k
  rw [B.orderedMatrixMutation_apply_of_ne h.1 h.1, hdiag, hki, posPart_neg, negPart_neg]
  rcases le_total (B i k) 0 with hle | hge
  · simp [posPart_eq_zero.mpr hle, hdiag]
  · simp [negPart_eq_zero.mpr hge, hdiag]

private lemma orderedMatrixAtWord_fin_two {B : Matrix (Fin 2) (Fin 2) R} (hB : Bᵀ = -B)
    (w : List (Fin 2)) : B.orderedMatrixAtWord w = if Even w.length then B else -B := by
  induction w generalizing B with
  | nil => simp
  | cons k w ih =>
    have hneg : (-B)ᵀ = -(-B) := by rw [transpose_neg, hB]
    rw [orderedMatrixAtWord_cons, orderedMatrixMutation_fin_two hB k, ih hneg, neg_neg]
    simp only [List.length_cons, Nat.even_add_one]
    by_cases hw : Even w.length <;> simp [hw]

/-- The mutation class of any skew-symmetric `2 × 2` matrix `B` is `{B, -B}`. -/
theorem orderedMutationClass_fin_two {B : Matrix (Fin 2) (Fin 2) R} (hB : Bᵀ = -B) :
    B.orderedMutationClass = {B, -B} := by
  ext A
  refine ⟨fun hA ↦ ?_, ?_⟩
  · rcases mem_orderedMutationClass_iff.mp hA with ⟨w, rfl⟩
    rw [orderedMatrixAtWord_fin_two hB w]
    split_ifs <;> simp
  · rintro (h | h) <;> rw [h]
    · exact B.self_mem_orderedMutationClass
    · rw [← orderedMatrixMutation_fin_two hB 0]
      exact B.orderedMatrixMutation_mem_orderedMutationClass 0

/-- Every skew-symmetric `2 × 2` matrix is acyclic. -/
theorem isAcyclicWeightedQuiver_fin_two {B : Matrix (Fin 2) (Fin 2) R} (hB : Bᵀ = -B) :
    B.IsAcyclicWeightedQuiver := by
  intro i hi
  rcases Relation.TransGen.head'_iff.mp hi with ⟨j, hij, hj⟩
  rw [hasWeightedArrow_iff] at hij
  have hne : j ≠ i := fun h ↦
    lt_irrefl (0 : R) (by rwa [h, apply_self_eq_zero_of_skewSymm hB i] at hij)
  rcases hj.cases_head with rfl | ⟨m, hjm, _⟩
  · exact hne rfl
  · rw [hasWeightedArrow_iff] at hjm
    obtain rfl | hmj := eq_or_ne m j
    · rw [apply_self_eq_zero_of_skewSymm hB m] at hjm; exact lt_irrefl (0 : R) hjm
    · have hmi : m = i := by fin_cases i <;> fin_cases j <;> fin_cases m <;> simp_all
      subst hmi
      have hji : B j m = -B m j := congr_fun (congr_fun hB m) j
      exact not_lt_of_ge (hji ▸ neg_nonpos.mpr hij.le) hjm

theorem isMutationAcyclic_fin_two {B : Matrix (Fin 2) (Fin 2) R} (hB : Bᵀ = -B) :
    B.IsMutationAcyclic := (isAcyclicWeightedQuiver_fin_two hB).isMutationAcyclic

/-- Every skew-symmetric `2 × 2` matrix is mutation-finite. -/
theorem isMutationFinite_fin_two {B : Matrix (Fin 2) (Fin 2) R} (hB : Bᵀ = -B) :
    B.IsMutationFinite := by
  rw [isMutationFinite_def, orderedMutationClass_fin_two hB]
  exact (Set.finite_singleton (-B)).insert B

end FinTwoRing

/-- For skew-symmetric `2 × 2` real `B`, `B.mutationClassNorm = ENNReal.ofReal B.quiverNorm`. -/
theorem mutationClassNorm_fin_two {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : Bᵀ = -B) :
    B.mutationClassNorm = ENNReal.ofReal B.quiverNorm := by
  refine le_antisymm ?_ B.ennreal_ofReal_quiverNorm_le_mutationClassNorm
  rw [mutationClassNorm_le_ofReal_iff B.quiverNorm_nonneg, orderedMutationClass_fin_two hB]
  rintro B' (rfl | rfl) <;> simp

/-- Every skew-symmetric `2 × 2` real matrix is mutation-bounded. -/
theorem isMutationBounded_fin_two {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : Bᵀ = -B) :
    B.IsMutationBounded := (isMutationFinite_fin_two hB).isMutationBounded

/-- Concrete connected real-weighted rank-two $A_2$ quiver `TauCeti.a2ExchangeMatrix.map Int.cast`.
-/
def a2RealWeightedQuiver : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

theorem a2RealWeightedQuiver_eq_map_intCast :
    a2RealWeightedQuiver = TauCeti.a2ExchangeMatrix.map Int.cast := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [a2RealWeightedQuiver, TauCeti.a2ExchangeMatrix_apply]

@[simp, grind =] theorem a2RealWeightedQuiver_apply (i j : Fin 2) :
    a2RealWeightedQuiver i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by rfl

theorem skewSymm_a2RealWeightedQuiver : a2RealWeightedQuiverᵀ = -a2RealWeightedQuiver := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `a2RealWeightedQuiver` is connected. -/
theorem isConnectedWeightedQuiver_a2RealWeightedQuiver :
    a2RealWeightedQuiver.IsConnectedWeightedQuiver := by
  rw [isConnectedWeightedQuiver_def, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  fin_cases w; · exact .rfl
  exact SimpleGraph.Adj.reachable (by simp)

theorem isAcyclicWeightedQuiver_a2RealWeightedQuiver :
    a2RealWeightedQuiver.IsAcyclicWeightedQuiver :=
  isAcyclicWeightedQuiver_fin_two skewSymm_a2RealWeightedQuiver

theorem isMutationFinite_a2RealWeightedQuiver : a2RealWeightedQuiver.IsMutationFinite :=
  isMutationFinite_fin_two skewSymm_a2RealWeightedQuiver

theorem isMutationBounded_a2RealWeightedQuiver : a2RealWeightedQuiver.IsMutationBounded :=
  isMutationBounded_fin_two skewSymm_a2RealWeightedQuiver

@[simp, grind =] theorem quiverNorm_a2RealWeightedQuiver :
    a2RealWeightedQuiver.quiverNorm = 1 := by
  refine le_antisymm ((quiverNorm_le_iff zero_le_one).mpr fun i j ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;> norm_num
  · have h01 := a2RealWeightedQuiver.abs_apply_le_quiverNorm 0 1; norm_num at h01; exact h01

@[simp, grind =] theorem mutationClassNorm_a2RealWeightedQuiver :
    a2RealWeightedQuiver.mutationClassNorm = 1 := by
  rw [mutationClassNorm_fin_two skewSymm_a2RealWeightedQuiver, quiverNorm_a2RealWeightedQuiver,
    ENNReal.ofReal_one]

end RankTwoAndWitnesses

end Matrix
