module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.RobustExpander

/-!
# Restricted Subset Degrees, Cycle Bypasses, and Cycle/Path Insertion Lemmas

This module develops restricted subset degrees into a vertex subset `S : Set V` (and finite subset
bridge `Digraph.degreeOn` on `S : Finset V`), cycle bypasses, the Häggkvist–Thomassen cycle
insertion lemma, and the Bondy–Thomassen path insertion lemma under standard Lean axioms:

1. **Restricted degrees into a vertex subset & cycle bypasses**:
   `Digraph.outDegreeIn`, `Digraph.inDegreeIn`, `Digraph.totalDegreeIn` (`Set V`-valued `ncard`
   degrees into a vertex subset `S`) and `Digraph.degreeOn` (`Finset V`-valued alias of
   `totalDegreeIn`), together with empty/converse/universe/`Finset` bridges, complement splitting
   `Digraph.totalDegree_eq_totalDegreeIn_add_compl`, disjoint-union additivity, monotonicity, and
   loopless upper bounds; and `Digraph.IsCycleBypass` with rotation invariance and converse duality.
2. **Häggkvist–Thomassen cycle insertion lemma** (*J. Combin. Theory Ser. B* 20 (1976), 20–40):
   `Digraph.exists_isDirectedCycle_length_mem_of_totalDegreeIn` and
   `Digraph.exists_isDirectedCycle_length_mem_of_degreeOn`.
3. **Bondy–Thomassen path insertion lemma** (*Discrete Math.* 19 (1977), 195–197):
   `Digraph.exists_insert_isDirectedPath_of_totalDegreeIn`,
   `Digraph.exists_insert_into_directedPath_of_degreeOn`, and
   `Digraph.insert_into_directedPathFromTo`.

## Main declarations

- `Digraph.outDegreeIn`, `Digraph.inDegreeIn`, `Digraph.totalDegreeIn`, `Digraph.degreeOn`,
  `Digraph.totalDegree_eq_totalDegreeIn_add_compl`, `Digraph.totalDegreeIn_union_disjoint`,
  `Digraph.totalDegreeIn_mono`, `Digraph.IsLoopless.totalDegreeIn_le_two_mul_ncard_sub_one`
- `Digraph.IsCycleBypass`, `Digraph.IsCycleBypass.of_isRotated`, `Digraph.IsCycleBypass.reverse`
- `Digraph.exists_isDirectedCycle_length_mem_of_totalDegreeIn`,
  `Digraph.exists_isDirectedCycle_length_mem_of_degreeOn`
- `Digraph.exists_insert_isDirectedPath_of_totalDegreeIn`,
  `Digraph.exists_insert_into_directedPath_of_degreeOn`, `Digraph.insert_into_directedPathFromTo`

## References

* Samvel Kh. Darbinyan, *A Note on Hamiltonian Cycles in Digraphs with Large Degrees*,
  arXiv:2306.09655 (2023) (source licensed under CC0 1.0).
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Restricted Degrees into a Vertex Subset & Cycle Bypasses -/

section RestrictedDegrees

variable {V : Type*}

/-- The number of out-neighbors of `v` in `D` belonging to a vertex subset `S : Set V`. -/
noncomputable def outDegreeIn (D : Digraph V) (S : Set V) (v : V) : ℕ :=
  (S ∩ D.outNeighborSet v).ncard

/-- Definitional unfolding of `Digraph.outDegreeIn`. -/
lemma outDegreeIn_def (D : Digraph V) (S : Set V) (v : V) :
    D.outDegreeIn S v = (S ∩ D.outNeighborSet v).ncard := by rfl

/-- The number of in-neighbors of `v` in `D` belonging to a vertex subset `S : Set V`. -/
noncomputable def inDegreeIn (D : Digraph V) (S : Set V) (v : V) : ℕ :=
  (S ∩ D.inNeighborSet v).ncard

/-- Definitional unfolding of `Digraph.inDegreeIn`. -/
lemma inDegreeIn_def (D : Digraph V) (S : Set V) (v : V) :
    D.inDegreeIn S v = (S ∩ D.inNeighborSet v).ncard := by rfl

/-- The total degree `D.outDegreeIn S v + D.inDegreeIn S v` of `v` into a vertex subset `S`. -/
noncomputable def totalDegreeIn (D : Digraph V) (S : Set V) (v : V) : ℕ :=
  D.outDegreeIn S v + D.inDegreeIn S v

/-- Definitional unfolding of `Digraph.totalDegreeIn`. -/
lemma totalDegreeIn_def (D : Digraph V) (S : Set V) (v : V) :
    D.totalDegreeIn S v = D.outDegreeIn S v + D.inDegreeIn S v := by rfl

/-- Restricted outdegree into the empty set is `0`. -/
@[simp] theorem outDegreeIn_empty (D : Digraph V) (v : V) : D.outDegreeIn ∅ v = 0 := by
  simp [outDegreeIn_def]

/-- Restricted indegree into the empty set is `0`. -/
@[simp] theorem inDegreeIn_empty (D : Digraph V) (v : V) : D.inDegreeIn ∅ v = 0 := by
  simp [inDegreeIn_def]

/-- Restricted total degree into the empty set is `0`. -/
@[simp] theorem totalDegreeIn_empty (D : Digraph V) (v : V) : D.totalDegreeIn ∅ v = 0 := by
  simp [totalDegreeIn_def]

/-- Restricted outdegree in the converse digraph `D.reverse` equals restricted indegree in `D`. -/
@[simp] theorem outDegreeIn_reverse (D : Digraph V) (S : Set V) (v : V) :
    D.reverse.outDegreeIn S v = D.inDegreeIn S v := by
  rw [outDegreeIn_def, inDegreeIn_def, outNeighborSet_reverse]

/-- Restricted indegree in the converse digraph `D.reverse` equals restricted outdegree in `D`. -/
@[simp] theorem inDegreeIn_reverse (D : Digraph V) (S : Set V) (v : V) :
    D.reverse.inDegreeIn S v = D.outDegreeIn S v := by
  rw [inDegreeIn_def, outDegreeIn_def, inNeighborSet_reverse]

/-- Restricted total degree is preserved by arc reversal. -/
@[simp] theorem totalDegreeIn_reverse (D : Digraph V) (S : Set V) (v : V) :
    D.reverse.totalDegreeIn S v = D.totalDegreeIn S v := by
  rw [totalDegreeIn_def, totalDegreeIn_def, outDegreeIn_reverse, inDegreeIn_reverse, add_comm]

/-- Restricted outdegree into `Set.univ` equals `D.outDegree v`. -/
@[simp] theorem outDegreeIn_univ [Fintype V] (D : Digraph V) (v : V) :
    D.outDegreeIn Set.univ v = D.outDegree v := by
  rw [outDegreeIn_def, Set.univ_inter, outDegree_def]

/-- Restricted indegree into `Set.univ` equals `D.inDegree v`. -/
@[simp] theorem inDegreeIn_univ [Fintype V] (D : Digraph V) (v : V) :
    D.inDegreeIn Set.univ v = D.inDegree v := by
  rw [inDegreeIn_def, Set.univ_inter, inDegree_def]

/-- Restricted total degree into `Set.univ` equals `D.totalDegree v`. -/
@[simp] theorem totalDegreeIn_univ [Fintype V] (D : Digraph V) (v : V) :
    D.totalDegreeIn Set.univ v = D.totalDegree v := by
  rw [totalDegreeIn_def, totalDegree_def, outDegreeIn_univ, inDegreeIn_univ]

/-- On a `Finset V` with decidable adjacency, `outDegreeIn` equals the cardinality of the
filtered subset `{w ∈ S | D.Adj v w}`. -/
theorem outDegreeIn_coe_eq_card_filter (D : Digraph V) [DecidableRel D.Adj] (S : Finset V)
    (v : V) : D.outDegreeIn (S : Set V) v = #{w ∈ S | D.Adj v w} := by
  rw [outDegreeIn_def, ← Set.ncard_coe_finset]
  congr 1; ext w; simp [mem_outNeighborSet_iff]

/-- On a `Finset V` with decidable adjacency, `inDegreeIn` equals the cardinality of the
filtered subset `{w ∈ S | D.Adj w v}`. -/
theorem inDegreeIn_coe_eq_card_filter (D : Digraph V) [DecidableRel D.Adj] (S : Finset V)
    (v : V) : D.inDegreeIn (S : Set V) v = #{w ∈ S | D.Adj w v} := by
  rw [inDegreeIn_def, ← Set.ncard_coe_finset]
  congr 1; ext w; simp [mem_inNeighborSet_iff]

/-- On a `Finset V` with decidable adjacency, `totalDegreeIn` equals
`#{w ∈ S | D.Adj v w} + #{w ∈ S | D.Adj w v}`. -/
theorem totalDegreeIn_coe_eq_card_filter (D : Digraph V) [DecidableRel D.Adj] (S : Finset V)
    (v : V) :
    D.totalDegreeIn (S : Set V) v = #{w ∈ S | D.Adj v w} + #{w ∈ S | D.Adj w v} := by
  rw [totalDegreeIn_def, outDegreeIn_coe_eq_card_filter, inDegreeIn_coe_eq_card_filter]

/-- Restricted outdegree is monotone in the subset `S` (when `T` is finite). -/
theorem outDegreeIn_mono (D : Digraph V) {S T : Set V} (hST : S ⊆ T) (hT : T.Finite) (v : V) :
    D.outDegreeIn S v ≤ D.outDegreeIn T v := by
  rw [outDegreeIn_def, outDegreeIn_def]
  exact Set.ncard_le_ncard (Set.inter_subset_inter_left _ hST)
    (hT.subset Set.inter_subset_left)

/-- Restricted indegree is monotone in the subset `S` (when `T` is finite). -/
theorem inDegreeIn_mono (D : Digraph V) {S T : Set V} (hST : S ⊆ T) (hT : T.Finite) (v : V) :
    D.inDegreeIn S v ≤ D.inDegreeIn T v := by
  rw [← outDegreeIn_reverse, ← outDegreeIn_reverse]
  exact D.reverse.outDegreeIn_mono hST hT v

/-- Restricted total degree is monotone in the subset `S` (when `T` is finite). -/
theorem totalDegreeIn_mono (D : Digraph V) {S T : Set V} (hST : S ⊆ T) (hT : T.Finite) (v : V) :
    D.totalDegreeIn S v ≤ D.totalDegreeIn T v :=
  Nat.add_le_add (D.outDegreeIn_mono hST hT v) (D.inDegreeIn_mono hST hT v)

/-- Restricted outdegree into a finite subset is monotone in the digraph `D`. -/
@[gcongr] theorem outDegreeIn_mono_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {S : Set V}
    (hS : S.Finite) (v : V) : D₁.outDegreeIn S v ≤ D₂.outDegreeIn S v := by
  rw [outDegreeIn_def, outDegreeIn_def]
  exact Set.ncard_le_ncard
    (Set.inter_subset_inter_right S fun _ hw ↦ hle hw)
    (hS.subset Set.inter_subset_left)

/-- Restricted indegree into a finite subset is monotone in the digraph `D`. -/
@[gcongr] theorem inDegreeIn_mono_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {S : Set V}
    (hS : S.Finite) (v : V) : D₁.inDegreeIn S v ≤ D₂.inDegreeIn S v := by
  rw [← outDegreeIn_reverse, ← outDegreeIn_reverse]
  exact outDegreeIn_mono_digraph (D₁ := D₁.reverse) (D₂ := D₂.reverse) (fun _ _ h ↦ hle h) hS v

/-- Restricted total degree into a finite subset is monotone in the digraph `D`. -/
@[gcongr] theorem totalDegreeIn_mono_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {S : Set V}
    (hS : S.Finite) (v : V) : D₁.totalDegreeIn S v ≤ D₂.totalDegreeIn S v :=
  Nat.add_le_add (outDegreeIn_mono_digraph hle hS v) (inDegreeIn_mono_digraph hle hS v)

/-- Neighbor-implication monotonicity for `Digraph.totalDegreeIn` on finite subsets. -/
theorem totalDegreeIn_le_of_imp {D : Digraph V} {S T : Finset V} {v : V}
    (h : ∀ w ∈ S, (D.Adj v w → w ∈ T) ∧ (D.Adj w v → w ∈ T)) :
    D.totalDegreeIn (S : Set V) v ≤ D.totalDegreeIn (T : Set V) v := by
  classical
  simp only [totalDegreeIn_coe_eq_card_filter]
  exact Nat.add_le_add
    (card_le_card fun _ hw ↦ mem_filter.mpr
      ⟨(h _ (mem_filter.mp hw).1).1 (mem_filter.mp hw).2, (mem_filter.mp hw).2⟩)
    (card_le_card fun _ hw ↦ mem_filter.mpr
      ⟨(h _ (mem_filter.mp hw).1).2 (mem_filter.mp hw).2, (mem_filter.mp hw).2⟩)

/-- Restricted outdegree into a finite set `S` is at most `S.ncard`. -/
theorem outDegreeIn_le_ncard (D : Digraph V) {S : Set V} (hS : S.Finite) (v : V) :
    D.outDegreeIn S v ≤ S.ncard := by
  rw [outDegreeIn_def]
  exact Set.ncard_le_ncard Set.inter_subset_left hS

/-- Restricted indegree into a finite set `S` is at most `S.ncard`. -/
theorem inDegreeIn_le_ncard (D : Digraph V) {S : Set V} (hS : S.Finite) (v : V) :
    D.inDegreeIn S v ≤ S.ncard := by
  rw [← outDegreeIn_reverse]
  exact D.reverse.outDegreeIn_le_ncard hS v

/-- In a loopless digraph, the restricted outdegree of `v ∈ S` into a finite set `S` is at most
`S.ncard - 1`. -/
theorem IsLoopless.outDegreeIn_le_ncard_sub_one {D : Digraph V} (hloop : D.IsLoopless)
    {S : Set V} (hS : S.Finite) {v : V} (hv : v ∈ S) :
    D.outDegreeIn S v ≤ S.ncard - 1 := by
  rw [outDegreeIn_def]
  have hsub : S ∩ D.outNeighborSet v ⊆ S \ {v} := fun w ⟨hwS, hvw⟩ ↦
    ⟨hwS, fun hEq ↦ hloop v ((Set.mem_singleton_iff.mp hEq) ▸ hvw)⟩
  calc
    (S ∩ D.outNeighborSet v).ncard ≤ (S \ {v}).ncard :=
      Set.ncard_le_ncard hsub hS.sdiff
    _ = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hv

/-- In a loopless digraph, the restricted indegree of `v ∈ S` into a finite set `S` is at most
`S.ncard - 1`. -/
theorem IsLoopless.inDegreeIn_le_ncard_sub_one {D : Digraph V} (hloop : D.IsLoopless)
    {S : Set V} (hS : S.Finite) {v : V} (hv : v ∈ S) :
    D.inDegreeIn S v ≤ S.ncard - 1 := by
  rw [← outDegreeIn_reverse]
  exact (isLoopless_reverse_iff.mpr hloop).outDegreeIn_le_ncard_sub_one hS hv

/-- In a loopless digraph, the restricted total degree of `v ∈ S` into a finite set `S` is at most
`2 * (S.ncard - 1)`. -/
theorem IsLoopless.totalDegreeIn_le_two_mul_ncard_sub_one {D : Digraph V} (hloop : D.IsLoopless)
    {S : Set V} (hS : S.Finite) {v : V} (hv : v ∈ S) :
    D.totalDegreeIn S v ≤ 2 * (S.ncard - 1) := by
  rw [totalDegreeIn_def]
  have h1 := hloop.outDegreeIn_le_ncard_sub_one hS hv
  have h2 := hloop.inDegreeIn_le_ncard_sub_one hS hv
  omega

/-- Restricted outdegree is additive over disjoint finite subsets. -/
theorem outDegreeIn_union_disjoint (D : Digraph V) {S T : Set V} (hS : S.Finite) (hT : T.Finite)
    (hdisj : Disjoint S T) (v : V) :
    D.outDegreeIn (S ∪ T) v = D.outDegreeIn S v + D.outDegreeIn T v := by
  rw [outDegreeIn_def, outDegreeIn_def, outDegreeIn_def, Set.union_inter_distrib_right]
  exact Set.ncard_union_eq (hdisj.mono Set.inter_subset_left Set.inter_subset_left)
    (hS.subset Set.inter_subset_left) (hT.subset Set.inter_subset_left)

/-- Restricted indegree is additive over disjoint finite subsets. -/
theorem inDegreeIn_union_disjoint (D : Digraph V) {S T : Set V} (hS : S.Finite) (hT : T.Finite)
    (hdisj : Disjoint S T) (v : V) :
    D.inDegreeIn (S ∪ T) v = D.inDegreeIn S v + D.inDegreeIn T v := by
  rw [← outDegreeIn_reverse, ← outDegreeIn_reverse, ← outDegreeIn_reverse]
  exact D.reverse.outDegreeIn_union_disjoint hS hT hdisj v

/-- Restricted total degree is additive over disjoint finite subsets. -/
theorem totalDegreeIn_union_disjoint (D : Digraph V) {S T : Set V} (hS : S.Finite) (hT : T.Finite)
    (hdisj : Disjoint S T) (v : V) :
    D.totalDegreeIn (S ∪ T) v = D.totalDegreeIn S v + D.totalDegreeIn T v := by
  rw [totalDegreeIn_def, totalDegreeIn_def, totalDegreeIn_def,
    D.outDegreeIn_union_disjoint hS hT hdisj v, D.inDegreeIn_union_disjoint hS hT hdisj v]
  omega

/-- Total degree in a finite digraph splits as restricted total degree into `S` plus restricted
total degree into `Sᶜ`. -/
theorem totalDegree_eq_totalDegreeIn_add_compl [Fintype V] (D : Digraph V) (S : Set V) (v : V) :
    D.totalDegree v = D.totalDegreeIn S v + D.totalDegreeIn Sᶜ v := by
  rw [← totalDegreeIn_univ, ← Set.union_compl_self S]
  exact D.totalDegreeIn_union_disjoint (Set.toFinite S) (Set.toFinite Sᶜ) disjoint_compl_right v

/-- The total degree `d_D(v, S) = D.totalDegreeIn (S : Set V) v` of `v` into a finite vertex
subset `S`. -/
@[expose] noncomputable def degreeOn (D : Digraph V) (S : Finset V) (v : V) : ℕ :=
  D.totalDegreeIn (S : Set V) v

/-- Definitional bridge between `Digraph.degreeOn` and `Digraph.totalDegreeIn`. -/
lemma degreeOn_eq_totalDegreeIn (D : Digraph V) (S : Finset V) (v : V) :
    D.degreeOn S v = D.totalDegreeIn (S : Set V) v := rfl

/-- Definitional unfolding of `Digraph.degreeOn`. -/
lemma degreeOn_def (D : Digraph V) (S : Finset V) (v : V) :
    D.degreeOn S v = @Finset.card V (@Finset.filter V (fun w ↦ D.Adj v w)
      (Classical.decPred _) S) + @Finset.card V (@Finset.filter V (fun w ↦ D.Adj w v)
      (Classical.decPred _) S) := by
  classical
  rw [degreeOn_eq_totalDegreeIn, D.totalDegreeIn_coe_eq_card_filter S v]

/-- On a decidable adjacency relation, `D.degreeOn S v` is the explicit filtered sum. -/
theorem degreeOn_eq_card_filter (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) (v : V) :
    D.degreeOn S v = #{w ∈ S | D.Adj v w} + #{w ∈ S | D.Adj w v} :=
  D.totalDegreeIn_coe_eq_card_filter S v

/-- The total degree of any vertex into the empty set is `0`. -/
@[simp] theorem degreeOn_empty (D : Digraph V) (v : V) : D.degreeOn ∅ v = 0 := by
  simp [degreeOn_eq_totalDegreeIn]

/-- Total degree into `S` is invariant under arc reversal. -/
@[simp] theorem degreeOn_reverse (D : Digraph V) (S : Finset V) (v : V) :
    D.reverse.degreeOn S v = D.degreeOn S v :=
  D.totalDegreeIn_reverse (S : Set V) v

/-- Total degree into `S` is monotone in `D`. -/
@[gcongr] theorem degreeOn_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (S : Finset V) (v : V) :
    D₁.degreeOn S v ≤ D₂.degreeOn S v :=
  totalDegreeIn_mono_digraph hle S.finite_toSet v

/-- Total degree into `S` is monotone in the subset `S`. -/
theorem degreeOn_mono_set (D : Digraph V) {S T : Finset V} (hsub : S ⊆ T) (v : V) :
    D.degreeOn S v ≤ D.degreeOn T v :=
  D.totalDegreeIn_mono (Finset.coe_subset.mpr hsub) T.finite_toSet v

/-- Neighbor-implication monotonicity for `Digraph.degreeOn`. -/
theorem degreeOn_le_of_imp {D : Digraph V} {S T : Finset V} {v : V}
    (h : ∀ w ∈ S, (D.Adj v w → w ∈ T) ∧ (D.Adj w v → w ∈ T)) :
    D.degreeOn S v ≤ D.degreeOn T v :=
  totalDegreeIn_le_of_imp h

/-- `Digraph.degreeOn` is additive on disjoint vertex subsets. -/
theorem degreeOn_union_disjoint [DecidableEq V] (D : Digraph V) {S T : Finset V}
    (h : Disjoint S T) (v : V) :
    D.degreeOn (S ∪ T) v = D.degreeOn S v + D.degreeOn T v := by
  rw [degreeOn_eq_totalDegreeIn, coe_union]
  exact D.totalDegreeIn_union_disjoint S.finite_toSet T.finite_toSet (disjoint_coe.mpr h) v

/-- In a loopless digraph, `D.degreeOn S v ≤ 2 * (#S - 1)` whenever `v ∈ S`. -/
theorem degreeOn_le_two_mul_card_sub_one {D : Digraph V} (hloop : D.IsLoopless) {S : Finset V}
    {v : V} (hv : v ∈ S) : D.degreeOn S v ≤ 2 * (#S - 1) := by
  simpa [degreeOn_eq_totalDegreeIn, Set.ncard_coe_finset] using
    hloop.totalDegreeIn_le_two_mul_ncard_sub_one S.finite_toSet hv

/-- In any digraph, `D.degreeOn S v ≤ 2 * #S`. -/
theorem degreeOn_le_two_mul_card (D : Digraph V) (S : Finset V) (v : V) :
    D.degreeOn S v ≤ 2 * #S := by
  rw [degreeOn_eq_totalDegreeIn, totalDegreeIn_def, two_mul]
  simpa [Set.ncard_coe_finset] using
    Nat.add_le_add (D.outDegreeIn_le_ncard S.finite_toSet v)
      (D.inDegreeIn_le_ncard S.finite_toSet v)

/-- On a finite vertex type, `D.totalDegree v` equals `D.degreeOn univ v`. -/
theorem totalDegree_eq_degreeOn_univ [Fintype V] (D : Digraph V) (v : V) :
    D.totalDegree v = D.degreeOn univ v := by
  rw [degreeOn_eq_totalDegreeIn, coe_univ, totalDegreeIn_univ]

/-- Splitting `D.totalDegree v` across any subset `S` and its complement `univ \ S`. -/
theorem totalDegree_eq_degreeOn_add_compl [Fintype V] [DecidableEq V] (D : Digraph V)
    (S : Finset V) (v : V) :
    D.totalDegree v = D.degreeOn S v + D.degreeOn (univ \ S) v := by
  rw [degreeOn_eq_totalDegreeIn, degreeOn_eq_totalDegreeIn, coe_sdiff, coe_univ,
    ← Set.compl_eq_univ_sdiff]
  exact D.totalDegree_eq_totalDegreeIn_add_compl (S : Set V) v

end RestrictedDegrees

section CycleBypass

variable {V : Type*}

/-- A directed path `P` is a `C`-bypass from `u` to `v` in `D` if `u, v ∈ C` are distinct, `P` is
a directed path from `u` to `v` of length at least `3`, and no interior vertex of `P` belongs to
`C`. -/
@[expose] def IsCycleBypass (D : Digraph V) (C P : List V) (u v : V) : Prop :=
  u ∈ C ∧ v ∈ C ∧ u ≠ v ∧ D.IsDirectedPathFromTo P u v ∧ 3 ≤ P.length ∧
    ∀ w ∈ pathInterior P, w ∉ C

/-- Definitional unfolding of `Digraph.IsCycleBypass`. -/
lemma isCycleBypass_def (D : Digraph V) (C P : List V) (u v : V) :
    D.IsCycleBypass C P u v =
      (u ∈ C ∧ v ∈ C ∧ u ≠ v ∧ D.IsDirectedPathFromTo P u v ∧ 3 ≤ P.length ∧
        ∀ w ∈ pathInterior P, w ∉ C) := by rfl

/-- Characterization of `Digraph.IsCycleBypass`. -/
@[simp, grind =] theorem isCycleBypass_iff {D : Digraph V} {C P : List V} {u v : V} :
    D.IsCycleBypass C P u v ↔
      u ∈ C ∧ v ∈ C ∧ u ≠ v ∧ D.IsDirectedPathFromTo P u v ∧ 3 ≤ P.length ∧
        ∀ w ∈ pathInterior P, w ∉ C := by rfl

/-- Being a cycle bypass is invariant under cyclic rotation of the ambient cycle `C`. -/
theorem IsCycleBypass.of_isRotated {D : Digraph V} {C C' P : List V} {u v : V}
    (hrot : C ~r C') (hb : D.IsCycleBypass C P u v) : D.IsCycleBypass C' P u v := by
  rcases hb with ⟨hu, hv, huv, hP, hP3, hint⟩
  exact ⟨hrot.mem_iff.mp hu, hrot.mem_iff.mp hv, huv, hP, hP3,
    fun w hw hw' ↦ hint w hw (hrot.mem_iff.mpr hw')⟩

/-- Reversing a `C`-bypass from `u` to `v` in `D` yields a `C.reverse`-bypass from `v` to `u` in
`D.reverse`. -/
theorem IsCycleBypass.reverse {D : Digraph V} {C P : List V} {u v : V}
    (hb : D.IsCycleBypass C P u v) : D.reverse.IsCycleBypass C.reverse P.reverse v u := by
  rcases hb with ⟨hu, hv, huv, hP, hP3, hint⟩
  have hPrev : D.reverse.IsDirectedPathFromTo P.reverse v u :=
    ⟨⟨List.reverse_ne_nil_iff.mpr hP.1.ne_nil, List.nodup_reverse.mpr hP.1.nodup,
      List.isChain_reverse.mpr (hP.1.isChain.imp fun _ _ hadj ↦ reverse_adj.mpr hadj)⟩,
      by rw [List.head?_reverse, hP.2.2], by rw [List.getLast?_reverse, hP.2.1]⟩
  refine ⟨List.mem_reverse.mpr hv, List.mem_reverse.mpr hu, huv.symm, hPrev, by simpa using hP3,
    fun w hw hwC ↦ ?_⟩
  rw [mem_pathInterior_iff hPrev.1.nodup hPrev.2.1 hPrev.2.2, List.mem_reverse] at hw
  have hwP : w ∈ pathInterior P := (mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2).mpr
    ⟨hw.1, hw.2.2, hw.2.1⟩
  exact hint w hwP (List.mem_reverse.mp hwC)

end CycleBypass

/-! ### Section 2: Häggkvist–Thomassen Cycle Insertion & Bondy–Thomassen Path Insertion -/

section InsertionLemmas

variable {V : Type*}

private lemma exists_isDirectedCycle_length_mem_of_totalDegreeIn_core {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {x : V} (hx : x ∉ C)
    (hdeg : C.length + 1 ≤ D.totalDegreeIn {w | w ∈ C} x) {k : ℕ} (hk2 : 2 ≤ k)
    (hkm : k ≤ C.length + 1) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = k ∧ x ∈ C' ∧ ∀ w ∈ C', w = x ∨ w ∈ C := by
  classical
  let m := C.length
  have hm_pos : 0 < m := hC.isDirectedPath.length_pos
  let A : Finset (Fin m) := univ.filter fun j : Fin m ↦ D.Adj x C[j.val]
  let B : Finset (Fin m) :=
    univ.filter fun j : Fin m ↦ D.Adj (C[(j.val + (k - 2)) % m]'(Nat.mod_lt _ hm_pos)) x
  have hA_card : #A = D.outDegreeIn {w | w ∈ C} x := by
    have hset : ((A.image fun j : Fin m ↦ C[j.val] : Finset V) : Set V) =
        {w | w ∈ C} ∩ D.outNeighborSet x := by
      ext w
      simp only [coe_image, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and,
        Set.mem_inter_iff, Set.mem_ofPred_eq, mem_outNeighborSet_iff, A]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨List.getElem_mem j.isLt, hj⟩
      · rintro ⟨hwC, hxw⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwC
        exact ⟨⟨i, hi⟩, hxw, rfl⟩
    have hinj : ∀ j₁ ∈ A, ∀ j₂ ∈ A, C[j₁.val] = C[j₂.val] → j₁ = j₂ := fun j₁ _ j₂ _ hEq ↦
      Fin.ext ((List.Nodup.getElem_inj_iff hC.nodup).mp hEq)
    rw [outDegreeIn_def, ← hset, Set.ncard_coe_finset, card_image_of_injOn hinj]
  have hB_card : #B = D.inDegreeIn {w | w ∈ C} x := by
    let f : Fin m → V := fun j ↦ C[(j.val + (k - 2)) % m]'(Nat.mod_lt _ hm_pos)
    have hset : ((B.image f : Finset V) : Set V) = {w | w ∈ C} ∩ D.inNeighborSet x := by
      ext w
      simp only [coe_image, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and,
        Set.mem_inter_iff, Set.mem_ofPred_eq, mem_inNeighborSet_iff, B, f]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨List.getElem_mem _, hj⟩
      · rintro ⟨hwC, hwx⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwC
        let r := (k - 2) % m
        let j₀ := (i + (m - r)) % m
        have hidx : (j₀ + (k - 2)) % m = i := by
          have hr_lt : r < m := Nat.mod_lt _ hm_pos
          have h1 : (j₀ + (k - 2)) % m = (i + (m - r) + r) % m := by
            dsimp only [j₀, r]
            rw [Nat.mod_add_mod, Nat.add_mod, Nat.add_mod (i + (m - (k - 2) % m)), Nat.mod_mod,
              ← Nat.add_mod]
          rw [h1, show i + (m - r) + r = i + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        refine ⟨⟨j₀, Nat.mod_lt _ hm_pos⟩, ?_, ?_⟩
        · simp only [hidx]; exact hwx
        · simp only [hidx]
    have hinj : ∀ j₁ ∈ B, ∀ j₂ ∈ B, f j₁ = f j₂ → j₁ = j₂ := fun j₁ _ j₂ _ hEq ↦ by
      have hmEq := (List.Nodup.getElem_inj_iff hC.nodup).mp hEq
      have h1 : (j₁.val + (k - 2) + (m - (k - 2) % m)) % m =
          (j₂.val + (k - 2) + (m - (k - 2) % m)) % m := by
        rw [← Nat.mod_add_mod, ← Nat.mod_add_mod (j₂.val + (k - 2)), hmEq]
      have hsimpl : ∀ t < m, (t + (k - 2) + (m - (k - 2) % m)) % m = t := fun t ht ↦ by
        have hr_lt : (k - 2) % m < m := Nat.mod_lt _ hm_pos
        have h1 : (t + (k - 2) + (m - (k - 2) % m)) % m =
            (t + (k - 2) % m + (m - (k - 2) % m)) % m :=
          (Nat.ModEq.add_left t (Nat.mod_modEq (k - 2) m).symm).add_right _
        rw [h1, show t + (k - 2) % m + (m - (k - 2) % m) = t + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      exact Fin.ext (by simpa only [hsimpl j₁.val j₁.isLt, hsimpl j₂.val j₂.isLt] using h1)
    rw [inDegreeIn_def, ← hset, Set.ncard_coe_finset, card_image_of_injOn hinj]
  have hAB_sum : m + 1 ≤ #A + #B := by
    rw [hA_card, hB_card, ← totalDegreeIn_def]; exact hdeg
  have hinter : (A ∩ B).Nonempty := by
    rw [← card_pos]
    have h1 := card_inter_add_card_union A B
    have h2 : #(A ∪ B) ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin m)
    omega
  obtain ⟨j, hj⟩ := hinter
  obtain ⟨hjA, hjB⟩ := mem_inter.mp hj
  have hxj : D.Adj x C[j.val] := (mem_filter.mp hjA).2
  have hjkx : D.Adj (C[(j.val + (k - 2)) % m]'(Nat.mod_lt _ hm_pos)) x := (mem_filter.mp hjB).2
  let C₁ := C.rotate j.val
  have hC₁ : D.IsDirectedCycle C₁ := hC.rotate j.val
  have hC₁len : C₁.length = m := List.length_rotate C j.val
  have hC₁_get : ∀ i (hi : i < m),
      C₁[i]'(by rw [hC₁len]; exact hi) = C[(j.val + i) % m]'(Nat.mod_lt _ hm_pos) := fun i hi ↦ by
    have h1 := List.getElem_rotate C j.val i (by rw [List.length_rotate]; exact hi)
    simpa only [C₁, add_comm] using h1
  let P := C₁.take (k - 1)
  have hP_len : P.length = k - 1 := by simp [P, hC₁len]; omega
  have hP : D.IsDirectedPath P := hC₁.isDirectedPath.take (by omega)
  have hPne : P ≠ [] := hP.ne_nil
  have hxP : x ∉ P := fun h ↦ hx ((List.mem_rotate.mp (List.mem_of_mem_take h)))
  let C' := x :: P
  refine ⟨C', ⟨List.cons_ne_nil x P, List.nodup_cons.mpr ⟨hxP, hP.nodup⟩, ?_, ?_⟩,
    by simp [C', hP_len]; omega, List.mem_cons_self, fun w hw ↦ ?_⟩
  · cases hP_eq : P with
    | nil => exact absurd hP_eq hPne
    | cons p₀ pt =>
      have hp₀ : p₀ = C₁[0]'(by rw [hC₁len]; exact hm_pos) := by
        simpa [hP_eq] using
          (by simp [P] : P[0]'(by rw [hP_eq]; simp) = C₁[0]'(by rw [hC₁len]; exact hm_pos))
      have hp₀' : p₀ = C[j.val] := by
        rw [hp₀, hC₁_get 0 hm_pos]; simp [Nat.mod_eq_of_lt j.isLt]
      simpa [C', hP_eq] using List.isChain_cons_cons.mpr ⟨hp₀' ▸ hxj, hP_eq ▸ hP.isChain⟩
  · have hlast : C'.getLast (List.cons_ne_nil x P) = P.getLast hPne := by
      rw [List.getLast_cons hPne]
    have hPlast : P.getLast hPne = C[(j.val + (k - 2)) % m]'(Nat.mod_lt _ hm_pos) := by
      rw [List.getLast_eq_getElem]
      have hidx_eq : P.length - 1 = k - 2 := by omega
      have h1 : P[P.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hPne) Nat.zero_lt_one) =
          C₁[k - 2]'(by rw [hC₁len]; omega) := by
        simp only [P, hidx_eq, List.getElem_take]
      rw [h1, hC₁_get (k - 2) (by omega)]
    rw [hlast, hPlast, List.head_cons]; exact hjkx
  · rcases List.mem_cons.mp hw with rfl | hwP
    · exact .inl rfl
    · exact .inr (List.mem_rotate.mp (List.mem_of_mem_take hwP))

/-- **Häggkvist–Thomassen cycle insertion lemma** (*J. Combin. Theory Ser. B* 20 (1976), 20–40):
if `C` is a directed cycle of length `m ≥ 2` in `D` and `x ∉ C` satisfies
`C.length + 1 ≤ D.totalDegreeIn {w | w ∈ C} x`, then for every integer `k` with
`2 ≤ k ≤ C.length + 1`, there exists a directed cycle `C'` of length `k` containing `x` whose
vertices all belong to `{x} ∪ C`. -/
theorem exists_isDirectedCycle_length_mem_of_totalDegreeIn {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) (_hC2 : 2 ≤ C.length) {x : V} (hx : x ∉ C)
    (hdeg : C.length + 1 ≤ D.totalDegreeIn {w | w ∈ C} x) {k : ℕ} (hk2 : 2 ≤ k)
    (hkm : k ≤ C.length + 1) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = k ∧ x ∈ C' ∧ ∀ w ∈ C', w = x ∨ w ∈ C :=
  exists_isDirectedCycle_length_mem_of_totalDegreeIn_core hC hx hdeg hk2 hkm

/-- **Häggkvist–Thomassen cycle-insertion lemma** (in `Digraph.degreeOn` form): if `C` is a
directed cycle of length `m ≥ 2` in a digraph `D`, `x ∉ C`, and
`C.length + 1 ≤ D.degreeOn C.toFinset x`, then for every integer `r` with `2 ≤ r ≤ C.length + 1`,
`D` contains a directed cycle `C'` of length `r` such that `x ∈ C'`. -/
theorem exists_isDirectedCycle_length_mem_of_degreeOn [DecidableEq V] {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {x : V} (hxC : x ∉ C)
    (hdeg : C.length + 1 ≤ D.degreeOn C.toFinset x) {r : ℕ} (hr2 : 2 ≤ r)
    (hrm : r ≤ C.length + 1) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r ∧ x ∈ C' := by
  have hdeg' : C.length + 1 ≤ D.totalDegreeIn {w | w ∈ C} x := by
    simpa [degreeOn_eq_totalDegreeIn, List.coe_toFinset] using hdeg
  obtain ⟨C', hC', hlen, hx', _⟩ :=
    exists_isDirectedCycle_length_mem_of_totalDegreeIn_core hC hxC hdeg' hr2 hrm
  exact ⟨C', hC', hlen, hx'⟩

/-- **Bondy–Thomassen path insertion lemma** (*Discrete Math.* 19 (1977), 195–197):
let `P` be a directed path of length `m ≥ 2` and `x ∉ P`. Under any of the three degree conditions
(i) `d(x, P) ≥ m + 2`, (ii) `d(x, P) ≥ m + 1` and `x` is missing at least one arc with the
endpoints of `P` (`¬ Adj x head` or `¬ Adj last x`), or (iii) `d(x, P) ≥ m` and both
`¬ Adj x head` and `¬ Adj last x` hold, there exists an index `i` (`i + 1 < P.length`) such that
`D.Adj P[i] x` and `D.Adj x P[i + 1]`, so inserting `x` between `P[i]` and `P[i + 1]` gives a
directed path from `P.head` to `P.getLast` on `P ∪ {x}`. -/
theorem exists_insert_isDirectedPath_of_totalDegreeIn {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) (hP2 : 2 ≤ P.length) {x : V} (hx : x ∉ P)
    (hdeg :
      P.length + 2 ≤ D.totalDegreeIn {w | w ∈ P} x ∨
      (P.length + 1 ≤ D.totalDegreeIn {w | w ∈ P} x ∧
        (¬ D.Adj x (P.head hP.ne_nil) ∨ ¬ D.Adj (P.getLast hP.ne_nil) x)) ∨
      (P.length ≤ D.totalDegreeIn {w | w ∈ P} x ∧
        ¬ D.Adj x (P.head hP.ne_nil) ∧ ¬ D.Adj (P.getLast hP.ne_nil) x)) :
    ∃ i : ℕ, ∃ hi : i + 1 < P.length, D.Adj P[i] x ∧ D.Adj x P[i + 1] ∧
      D.IsDirectedPathFromTo (P.take (i + 1) ++ x :: P.drop (i + 1))
        (P.head hP.ne_nil) (P.getLast hP.ne_nil) := by
  classical
  let m := P.length
  let Sin : Finset (Fin (m + 1)) :=
    univ.filter fun s : Fin (m + 1) ↦ ∃ hs : 1 ≤ s.val, D.Adj (P[s.val - 1]'(by omega)) x
  let Sout : Finset (Fin (m + 1)) :=
    univ.filter fun s : Fin (m + 1) ↦ ∃ hs : s.val < m, D.Adj x (P[s.val]'hs)
  have hSin_card : #Sin = D.inDegreeIn {w | w ∈ P} x := by
    let f : Fin (m + 1) → V := fun s ↦ if hs : 1 ≤ s.val then P[s.val - 1]'(by omega) else x
    have hset : ((Sin.image f : Finset V) : Set V) = {w | w ∈ P} ∩ D.inNeighborSet x := by
      ext w
      simp only [coe_image, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and,
        Set.mem_inter_iff, Set.mem_ofPred_eq, mem_inNeighborSet_iff, Sin]
      constructor
      · rintro ⟨s, ⟨hs, hadj⟩, rfl⟩
        simp only [f, hs, ↓reduceDIte]
        exact ⟨List.getElem_mem (by omega), hadj⟩
      · rintro ⟨hwP, hwx⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwP
        refine ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, ⟨Nat.succ_le_succ (Nat.zero_le i), ?_⟩, ?_⟩
        · simpa using hwx
        · simp [f]
    have hinj : ∀ s₁ ∈ Sin, ∀ s₂ ∈ Sin, f s₁ = f s₂ → s₁ = s₂ := fun s₁ hs₁ s₂ hs₂ hEq ↦ by
      obtain ⟨h1, _⟩ := (mem_filter.mp hs₁).2
      obtain ⟨h2, _⟩ := (mem_filter.mp hs₂).2
      simp only [f, h1, h2, ↓reduceDIte] at hEq
      have hmEq := (List.Nodup.getElem_inj_iff hP.nodup).mp hEq
      exact Fin.ext (by omega)
    rw [inDegreeIn_def, ← hset, Set.ncard_coe_finset, card_image_of_injOn hinj]
  have hSout_card : #Sout = D.outDegreeIn {w | w ∈ P} x := by
    let f : Fin (m + 1) → V := fun s ↦ if hs : s.val < m then P[s.val]'hs else x
    have hset : ((Sout.image f : Finset V) : Set V) = {w | w ∈ P} ∩ D.outNeighborSet x := by
      ext w
      simp only [coe_image, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and,
        Set.mem_inter_iff, Set.mem_ofPred_eq, mem_outNeighborSet_iff, Sout]
      constructor
      · rintro ⟨s, ⟨hs, hadj⟩, rfl⟩
        simp only [f, hs, ↓reduceDIte]
        exact ⟨List.getElem_mem hs, hadj⟩
      · rintro ⟨hwP, hxw⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwP
        refine ⟨⟨i, Nat.lt_succ_of_lt hi⟩, ⟨hi, hxw⟩, ?_⟩
        have hi' : i < m := hi
        simp [f, hi']
    have hinj : ∀ s₁ ∈ Sout, ∀ s₂ ∈ Sout, f s₁ = f s₂ → s₁ = s₂ := fun s₁ hs₁ s₂ hs₂ hEq ↦ by
      obtain ⟨h1, _⟩ := (mem_filter.mp hs₁).2
      obtain ⟨h2, _⟩ := (mem_filter.mp hs₂).2
      simp only [f, h1, h2, ↓reduceDIte] at hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hP.nodup).mp hEq)
    rw [outDegreeIn_def, ← hset, Set.ncard_coe_finset, card_image_of_injOn hinj]
  have hsum_eq : #Sin + #Sout = D.totalDegreeIn {w | w ∈ P} x := by
    rw [hSin_card, hSout_card, totalDegreeIn_def, add_comm]
  have h0_not_in : (0 : Fin (m + 1)) ∉ Sin := by simp [Sin]
  have hm_not_out : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∉ Sout := by simp [Sout]
  have h0_out_iff : (0 : Fin (m + 1)) ∈ Sout ↔ D.Adj x (P.head hP.ne_nil) := by
    simp only [Sout, mem_filter, mem_univ, true_and, Fin.val_zero, List.head_eq_getElem_zero]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
  have hm_in_iff : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∈ Sin ↔
      D.Adj (P.getLast hP.ne_nil) x := by
    simp only [Sin, mem_filter, mem_univ, true_and, List.getLast_eq_getElem]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
  have hunion_lt : #(Sin ∪ Sout) < #Sin + #Sout := by
    have huniv_card : #(univ : Finset (Fin (m + 1))) = m + 1 := Fintype.card_fin (m + 1)
    rcases hdeg with h1 | ⟨h1, hno⟩ | ⟨h1, hno_h, hno_l⟩
    · have : #(Sin ∪ Sout) ≤ m + 1 := (card_le_univ _).trans_eq huniv_card
      omega
    · rcases hno with hno_h | hno_l
      · have h0_not : (0 : Fin (m + 1)) ∉ Sin ∪ Sout :=
          fun h ↦ (mem_union.mp h).elim h0_not_in (h0_out_iff.mp · |> hno_h)
        have hsub : Sin ∪ Sout ⊆ univ.erase (0 : Fin (m + 1)) :=
          fun z hz ↦ mem_erase.mpr ⟨fun hEq ↦ h0_not (hEq ▸ hz), mem_univ z⟩
        have hle := (card_le_card hsub).trans_eq (card_erase_of_mem (mem_univ (0 : Fin (m + 1))))
        rw [huniv_card] at hle; omega
      · have hm_not : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∉ Sin ∪ Sout :=
          fun h ↦ (mem_union.mp h).elim (hm_in_iff.mp · |> hno_l) hm_not_out
        have hsub : Sin ∪ Sout ⊆ univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) :=
          fun z hz ↦ mem_erase.mpr ⟨fun hEq ↦ hm_not (hEq ▸ hz), mem_univ z⟩
        have hle := (card_le_card hsub).trans_eq
          (card_erase_of_mem (mem_univ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))))
        rw [huniv_card] at hle; omega
    · have h0_not : (0 : Fin (m + 1)) ∉ Sin ∪ Sout :=
        fun h ↦ (mem_union.mp h).elim h0_not_in (h0_out_iff.mp · |> hno_h)
      have hm_not : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∉ Sin ∪ Sout :=
        fun h ↦ (mem_union.mp h).elim (hm_in_iff.mp · |> hno_l) hm_not_out
      have hne0m : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hsub : Sin ∪ Sout ⊆ (univ.erase (0 : Fin (m + 1))).erase
          (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) := fun z hz ↦
        mem_erase.mpr ⟨fun hEq ↦ hm_not (hEq ▸ hz),
          mem_erase.mpr ⟨fun hEq ↦ h0_not (hEq ▸ hz), mem_univ z⟩⟩
      have hle := (card_le_card hsub).trans_eq
        (card_erase_of_mem (mem_erase.mpr ⟨hne0m, mem_univ _⟩))
      rw [card_erase_of_mem (mem_univ (0 : Fin (m + 1))), huniv_card] at hle
      omega
  have hinter : (Sin ∩ Sout).Nonempty := by
    rw [← card_pos]; have := card_inter_add_card_union Sin Sout; omega
  obtain ⟨s, hs⟩ := hinter
  obtain ⟨hs_in, hs_out⟩ := mem_inter.mp hs
  obtain ⟨hs1, hadj_in⟩ := (mem_filter.mp hs_in).2
  obtain ⟨hsm, hadj_out⟩ := (mem_filter.mp hs_out).2
  let i := s.val - 1
  have hi_lt : i + 1 < P.length := by change s.val - 1 + 1 < m; omega
  have hadj1 : D.Adj P[i] x := hadj_in
  have hadj2 : D.Adj x P[i + 1] := by simpa [i, Nat.sub_add_cancel hs1] using hadj_out
  let A := P.take (i + 1)
  let B := P.drop (i + 1)
  have hAB : A ++ B = P := List.take_append_drop (i + 1) P
  have hAlen : A.length = i + 1 := by simp [A]; omega
  have hAne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hAlast : A.getLast hAne = P[i] := by
    rw [List.getLast_eq_getElem, List.getElem_take]; congr 1; omega
  have hAhead : A.head hAne = P.head hP.ne_nil := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
  have hnd_AB : (A ++ B).Nodup := hAB.symm ▸ hP.nodup
  have hnd_AxB : (A ++ x :: B).Nodup := List.nodup_append.mpr ⟨hnd_AB.of_append_left,
    List.nodup_cons.mpr ⟨fun hxB ↦ hx (hAB ▸ List.mem_append_right A hxB), hnd_AB.of_append_right⟩,
    fun w₁ hwA _ hwB hEq ↦ by
      subst hEq
      exact (List.mem_cons.mp hwB).elim
        (fun hwx ↦ hx (hAB ▸ List.mem_append_left B (hwx ▸ hwA)))
        fun hwB' ↦ (List.nodup_append.mp hnd_AB).2.2 w₁ hwA w₁ hwB' rfl⟩
  refine ⟨i, hi_lt, hadj1, hadj2, ⟨⟨by simp, hnd_AxB, ?_⟩, ?_, ?_⟩⟩
  · rw [List.isChain_append]
    refine ⟨hP.isChain.take (i + 1), ?_, fun u hu v hv ↦ ?_⟩
    · cases hB : B with
      | nil =>
        have hBlen : B.length = 0 := by rw [hB]; simp
        rw [List.length_drop] at hBlen; omega
      | cons b bs =>
        have hb_eq : b = P[i + 1] := by
          simpa [hB] using (by simp [B] : B[0]'(by rw [hB]; simp) = P[i + 1])
        have hchain_B : List.IsChain D.Adj (b :: bs) :=
          hB ▸ (List.isChain_append.mp (hAB.symm ▸ hP.isChain)).2.1
        change List.IsChain D.Adj (x :: B)
        rw [hB]
        exact List.isChain_cons_cons.mpr ⟨hb_eq ▸ hadj2, hchain_B⟩
    · have hu' : u = P[i] := by
        rw [List.getLast?_eq_some_getLast hAne, hAlast] at hu
        exact (Option.some.inj hu).symm
      have hv' : v = x := (Option.some.inj (by simpa using hv)).symm
      rw [hu', hv']; exact hadj1
  · rw [List.head?_append_of_ne_nil _ hAne, List.head?_eq_some_head hAne, hAhead]
  · cases hB : B with
    | nil =>
      have hBlen : B.length = 0 := by rw [hB]; simp
      rw [List.length_drop] at hBlen; omega
    | cons b bs =>
      have hBne : b :: bs ≠ [] := List.cons_ne_nil _ _
      change (A ++ x :: B).getLast? = some (P.getLast hP.ne_nil)
      rw [hB, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x _), List.getLast?_cons_cons,
        List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]
      have hBlast : (b :: bs).getLast hBne = P.getLast hP.ne_nil := by
        have := List.getLast_append_of_ne_nil (l := A) (by rw [← hB, hAB]; exact hP.ne_nil) hBne
        rw [← this]; congr 1; exact hB ▸ hAB
      simp only [hBlast]

/-- **Bondy–Thomassen path-insertion lemma** (in `Digraph.degreeOn` form): if `P` is a directed
path of `m ≥ 2` vertices in `D` and `x ∉ P` satisfies any of the three sharp thresholds
`(i) d_D(x, V(P)) ≥ m + 2`, `(ii) d_D(x, V(P)) ≥ m + 1` with `(x, P.head) ∉ A` or
`(P.getLast, x) ∉ A`, or `(iii) d_D(x, V(P)) ≥ m` with `(x, P.head) ∉ A` and
`(P.getLast, x) ∉ A`, then there exists an index `i < P.length - 1` such that `D.Adj P[i] x`
and `D.Adj x P[i + 1]`. -/
theorem exists_insert_into_directedPath_of_degreeOn [DecidableEq V] {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) (h2 : 2 ≤ P.length) {x : V} (_hxP : x ∉ P)
    (hdeg : P.length + 2 ≤ D.degreeOn P.toFinset x ∨
      (P.length + 1 ≤ D.degreeOn P.toFinset x ∧
        (¬ D.Adj x (P.head hP.ne_nil) ∨ ¬ D.Adj (P.getLast hP.ne_nil) x)) ∨
      (P.length ≤ D.degreeOn P.toFinset x ∧
        ¬ D.Adj x (P.head hP.ne_nil) ∧ ¬ D.Adj (P.getLast hP.ne_nil) x)) :
    ∃ i : Fin (P.length - 1),
      D.Adj (P[i.val]'(by omega)) x ∧ D.Adj x (P[i.val + 1]'(by omega)) := by
  have hdeg_eq : D.degreeOn P.toFinset x = D.totalDegreeIn {w | w ∈ P} x := by
    simp [degreeOn_eq_totalDegreeIn, List.coe_toFinset]
  rw [hdeg_eq] at hdeg
  obtain ⟨i, hi, hadj1, hadj2, _⟩ :=
    exists_insert_isDirectedPath_of_totalDegreeIn hP h2 _hxP hdeg
  exact ⟨⟨i, by omega⟩, hadj1, hadj2⟩

/-- Inserting `x ∉ P` between `P[i]` and `P[i + 1]` yields an extended directed path from `u` to
`v` of length `P.length + 1` with vertex set `insert x P`. -/
theorem insert_into_directedPathFromTo {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) {x : V} (hxP : x ∉ P) (i : Fin (P.length - 1))
    (h1 : D.Adj (P[i.val]'(by omega)) x) (h2 : D.Adj x (P[i.val + 1]'(by omega))) :
    ∃ P' : List V, D.IsDirectedPathFromTo P' u v ∧ P'.length = P.length + 1 ∧
      (∀ w, w ∈ P' ↔ w ∈ P ∨ w = x) := by
  let A := P.take (i.val + 1)
  let B := P.drop (i.val + 1)
  have hAB : A ++ B = P := List.take_append_drop (i.val + 1) P
  have hAlen : A.length = i.val + 1 := by simp [A]; omega
  have hAne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hBne : B ≠ [] := by
    intro hB; have : B.length = 0 := by simp [hB]
    simp only [B, List.length_drop] at this; omega
  have hnd_AB : (A ++ B).Nodup := hAB.symm ▸ hP.1.nodup
  have hnd : (A ++ x :: B).Nodup := List.nodup_append.mpr ⟨hnd_AB.of_append_left,
    List.nodup_cons.mpr ⟨fun hxB ↦ hxP (hAB ▸ by simp [hxB]), hnd_AB.of_append_right⟩,
    fun w₁ hwA _ hwB hEq ↦ by
      subst hEq; exact (List.mem_cons.mp hwB).elim
        (fun hwx ↦ hxP (hAB ▸ List.mem_append_left B (hwx ▸ hwA)))
        fun hwB' ↦ (List.nodup_append.mp hnd_AB).2.2 w₁ hwA w₁ hwB' rfl⟩
  have hchain_AB := List.isChain_append.mp (hAB.symm ▸ hP.1.isChain)
  have hB0 : B.head hBne = P[i.val + 1]'(by omega) := by
    rw [List.head_eq_getElem_zero]; simp [B]
  have hAlast : A.getLast hAne = P[i.val]'(by omega) := by
    rw [List.getLast_eq_getElem, List.getElem_take]; congr 1; omega
  rcases hB_eq : B with _ | ⟨b, bs⟩
  · exact absurd hB_eq hBne
  · have hb : b = P[i.val + 1]'(by omega) := by simpa [hB_eq] using hB0
    have hchain : (A ++ x :: b :: bs).IsChain D.Adj := by
      rw [List.isChain_append]
      refine ⟨hchain_AB.1, List.isChain_cons_cons.mpr ⟨hb ▸ h2, hB_eq ▸ hchain_AB.2.1⟩,
        fun a ha c hc ↦ ?_⟩
      have ha' : A.getLast hAne = a := by simpa [List.getLast?_eq_some_getLast hAne] using ha
      have hc' : x = c := by simpa using hc
      rw [← ha', ← hc', hAlast]; exact h1
    have hhead : (A ++ x :: b :: bs).head? = some u := by
      rw [List.head?_append_of_ne_nil _ hAne]
      have h := hP.2.1; rw [← hAB, List.head?_append_of_ne_nil _ hAne] at h; exact h
    have hlast : (A ++ x :: b :: bs).getLast? = some v := by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons]
      have h := hP.2.2; rw [← hAB, hB_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        at h
      simpa using h
    refine ⟨A ++ x :: b :: bs, ⟨⟨by simp, hB_eq ▸ hnd, hchain⟩, hhead, hlast⟩, ?_, fun w ↦ ?_⟩
    · have hBlen : (b :: bs).length = B.length := by rw [hB_eq]
      simp [hAlen, hBlen, B, List.length_drop]; omega
    · rw [← hAB, hB_eq]; simp only [List.mem_append, List.mem_cons]; tauto

end InsertionLemmas

end Digraph
