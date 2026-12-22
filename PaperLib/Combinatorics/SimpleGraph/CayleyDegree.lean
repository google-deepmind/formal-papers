module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.NormNum

/-!
# Cayley's Degree-Sequence Tree Enumeration and Multivariate Prüfer Formula

This module develops the degree-refined enumeration of labeled spanning trees on a finite vertex
type `V` under standard Lean axioms, culminating in Cayley's multinomial degree-sequence formula,
the weighted degree-factorial sum identity, the multivariate Prüfer–Cayley polynomial identity
over arbitrary commutative semirings, and Cayley's $n^{n - 2}$ formula.

## Main declarations

* `SimpleGraph.labeledTrees`: the `Finset` of all labeled trees `T : SimpleGraph V` on a finite
  vertex type `V`, characterized by `SimpleGraph.mem_labeledTrees`.
* `SimpleGraph.labeledTreesWithDegree`: the `Finset` of labeled trees on `V` realizing a
  prescribed vertex degree profile `d : V → ℕ`, characterized by
  `SimpleGraph.mem_labeledTreesWithDegree` and
  `SimpleGraph.mem_labeledTreesWithDegree_iff_degree`.
* `SimpleGraph.validTreeDegrees`: the `Finset` of admissible tree degree profiles `d : V → ℕ`
  for `2 ≤ Fintype.card V`, satisfying `1 ≤ d v` and `∑ v, d v = 2 * (Fintype.card V - 1)`,
  characterized by `SimpleGraph.mem_validTreeDegrees`.
* `SimpleGraph.card_labeledTreesWithDegree_mul_prod_factorial` and
  `SimpleGraph.card_labeledTreesWithDegree_eq_multinomial`: Cayley's multinomial theorem counting
  labeled trees on `V` (`2 ≤ Fintype.card V`) with prescribed degree sequence `d`:
  `#(labeledTreesWithDegree V d) * ∏ v, (d v - 1)! = (Fintype.card V - 2)!`.
* `SimpleGraph.labeledTreesWithDegree_nonempty_iff`,
  `SimpleGraph.labeledTreesWithDegree_eq_empty_of_not_valid`, and
  `SimpleGraph.labeledTreesWithDegree_eq_empty_of_sum_ne`: exact degree-sequence realizability by
  labeled trees and emptiness outside `validTreeDegrees V`.
* `SimpleGraph.sum_labeledTrees_prod_pred_degree_factorial`: the identity
  `∑ T ∈ labeledTrees V, ∏ v, (deg_T(v) - 1)! = (Fintype.card V - 2)! * #(validTreeDegrees V)`.
* `SimpleGraph.sum_labeledTrees_prod_pow` and `SimpleGraph.card_labeledTrees`: the multivariate
  Prüfer–Cayley generating polynomial identity
  `∑ T ∈ labeledTrees V, ∏ v, x v ^ (deg_T(v) - 1) = (∑ v, x v) ^ (Fintype.card V - 2)` over any
  `CommSemiring` for `1 ≤ Fintype.card V`, and Cayley's formula
  `#(labeledTrees V) = (Fintype.card V) ^ (Fintype.card V - 2)`.
* Concrete evaluations and sharpness witnesses: `SimpleGraph.card_labeledTrees_fin_zero`,
  `SimpleGraph.card_labeledTrees_fin_one`, `SimpleGraph.card_labeledTrees_fin_two`,
  `SimpleGraph.card_labeledTrees_fin_three`, `SimpleGraph.card_labeledTrees_fin_four`, and
  `SimpleGraph.card_labeledTreesWithDegree_fin_four_path`.

## References

* L. Ferdinand, R. Gurau, C.I. Perez-Sanchez, F. Vignes-Tourneret, *Borel summability of the 1/N
  expansion in quartic O(N)-vector models*, arXiv:2209.09045 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Labeled trees and prescribed degree profiles -/

section Definitions

/-- The finite set of all labeled trees `T : SimpleGraph V` on a finite vertex type `V`. -/
noncomputable def labeledTrees (V : Type*) [Fintype V] [DecidableEq V] :
    Finset (SimpleGraph V) :=
  @Finset.filter (SimpleGraph V) (fun T ↦ T.IsTree) (Classical.decPred _) Finset.univ

theorem labeledTrees_def (V : Type*) [Fintype V] [DecidableEq V] :
    labeledTrees V =
      @Finset.filter (SimpleGraph V) (fun T ↦ T.IsTree) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_labeledTrees {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} :
    T ∈ labeledTrees V ↔ T.IsTree := by
  simp [labeledTrees_def]

/-- An empty vertex type admits no trees since trees are connected and hence nonempty. -/
theorem labeledTrees_eq_empty_of_isEmpty (V : Type*) [Fintype V] [DecidableEq V] [IsEmpty V] :
    labeledTrees V = ∅ := by
  ext T
  simp only [mem_labeledTrees, notMem_empty, iff_false]
  intro hT
  exact isEmpty_iff.mp ‹IsEmpty V› hT.connected.nonempty.some

/-- The finite set of labeled trees `T : SimpleGraph V` realizing vertex degree profile
`d : V → ℕ`, measured via `(T.neighborSet v).ncard` without requiring `[DecidableRel T.Adj]`. -/
noncomputable def labeledTreesWithDegree (V : Type*) [Fintype V] [DecidableEq V] (d : V → ℕ) :
    Finset (SimpleGraph V) :=
  @Finset.filter (SimpleGraph V) (fun T ↦ ∀ v : V, (T.neighborSet v).ncard = d v)
    (Classical.decPred _) (labeledTrees V)

theorem labeledTreesWithDegree_def (V : Type*) [Fintype V] [DecidableEq V] (d : V → ℕ) :
    labeledTreesWithDegree V d =
      @Finset.filter (SimpleGraph V) (fun T ↦ ∀ v : V, (T.neighborSet v).ncard = d v)
        (Classical.decPred _) (labeledTrees V) := by
  rfl

@[simp, grind =]
theorem mem_labeledTreesWithDegree {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {T : SimpleGraph V} :
    T ∈ labeledTreesWithDegree V d ↔ T.IsTree ∧ ∀ v : V, (T.neighborSet v).ncard = d v := by
  simp [labeledTreesWithDegree_def]

/-- Characterization of `labeledTreesWithDegree` in terms of `SimpleGraph.degree` when adjacency
is decidable. -/
theorem mem_labeledTreesWithDegree_iff_degree {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} {T : SimpleGraph V} [DecidableRel T.Adj] :
    T ∈ labeledTreesWithDegree V d ↔ T.IsTree ∧ ∀ v : V, T.degree v = d v := by
  simp [T.ncard_neighborSet]

/-- The finite set of admissible vertex degree profiles `d : V → ℕ` for trees on `V` when
`2 ≤ Fintype.card V`, defined by `d v ∈ [1, Fintype.card V - 1]` and
`∑ v, d v = 2 * (Fintype.card V - 1)`. -/
noncomputable def validTreeDegrees (V : Type*) [Fintype V] : Finset (V → ℕ) :=
  (@Fintype.piFinset V (Classical.decEq V) _ _
    fun _ : V ↦ Finset.Icc 1 (Fintype.card V - 1)).filter
    (fun d ↦ ∑ v : V, d v = 2 * (Fintype.card V - 1))

theorem validTreeDegrees_def (V : Type*) [Fintype V] [DecidableEq V] :
    validTreeDegrees V =
      (Fintype.piFinset fun _ : V ↦ Finset.Icc 1 (Fintype.card V - 1)).filter
        (fun d ↦ ∑ v : V, d v = 2 * (Fintype.card V - 1)) := by
  ext d
  simp [validTreeDegrees]

private lemma le_card_sub_one_of_pos_of_sum {V : Type*} [Fintype V] {d : V → ℕ}
    (hd_pos : ∀ v : V, 1 ≤ d v) (hd_sum : ∑ v : V, d v = 2 * (Fintype.card V - 1)) (v : V) :
    d v ≤ Fintype.card V - 1 := by
  classical
  have hsplit : d v + ∑ u ∈ (Finset.univ : Finset V).erase v, d u = ∑ u : V, d u :=
    Finset.add_sum_erase Finset.univ d (Finset.mem_univ v)
  have hlower : Fintype.card V - 1 ≤ ∑ u ∈ (Finset.univ : Finset V).erase v, d u := by
    calc Fintype.card V - 1
        = ((Finset.univ : Finset V).erase v).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      _ = ∑ _ ∈ (Finset.univ : Finset V).erase v, 1 := by simp
      _ ≤ ∑ u ∈ (Finset.univ : Finset V).erase v, d u :=
            Finset.sum_le_sum fun u _ ↦ hd_pos u
  omega

@[simp, grind =]
theorem mem_validTreeDegrees {V : Type*} [Fintype V] {d : V → ℕ} :
    d ∈ validTreeDegrees V ↔
      (∀ v : V, 1 ≤ d v) ∧ ∑ v : V, d v = 2 * (Fintype.card V - 1) := by
  classical
  rw [validTreeDegrees_def, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]
  refine ⟨fun ⟨h, hsum⟩ ↦ ⟨fun v ↦ (h v).1, hsum⟩, fun ⟨hpos, hsum⟩ ↦ ⟨fun v ↦ ?_, hsum⟩⟩
  exact ⟨hpos v, le_card_sub_one_of_pos_of_sum hpos hsum v⟩

end Definitions

/-! ### 2. Necessary degree conditions on finite trees -/

section NecessaryConditions

/-- In any tree on a finite vertex type `V`, the sum of neighbor-set cardinalities equals
`2 * (Fintype.card V - 1)`. -/
theorem IsTree.sum_ncard_neighborSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    ∑ v : V, (T.neighborSet v).ncard = 2 * (Fintype.card V - 1) := by
  classical
  have hsum : ∑ v : V, (T.neighborSet v).ncard = 2 * T.edgeFinset.card := by
    simp_rw [T.ncard_neighborSet]
    exact T.sum_degrees_eq_twice_card_edges
  have hedge : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  omega

/-- Every vertex of a tree on at least `2` vertices has positive degree. -/
theorem IsTree.one_le_ncard_neighborSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ (T.neighborSet v).ncard := by
  classical
  rw [T.ncard_neighborSet]
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hT.connected v w
  exact Nat.succ_le_of_lt ((T.degree_pos_iff_exists_adj v).mpr
    ⟨p.snd, p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hw.symm)⟩)

/-- The degree profile of any tree on at least `2` vertices belongs to `validTreeDegrees V`. -/
theorem IsTree.mem_validTreeDegrees_ncard_neighborSet {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 2 ≤ Fintype.card V) :
    (fun v ↦ (T.neighborSet v).ncard) ∈ validTreeDegrees V :=
  mem_validTreeDegrees.mpr ⟨hT.one_le_ncard_neighborSet hV, hT.sum_ncard_neighborSet⟩

/-- If `∑ v, d v ≠ 2 * (Fintype.card V - 1)`, no tree on `V` can have degree profile `d`. -/
theorem labeledTreesWithDegree_eq_empty_of_sum_ne {V : Type*} [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hsum : ∑ v : V, d v ≠ 2 * (Fintype.card V - 1)) :
    labeledTreesWithDegree V d = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun T hT ↦ hsum ?_
  obtain ⟨hTree, hdeg⟩ := mem_labeledTreesWithDegree.mp hT
  simpa [hdeg] using hTree.sum_ncard_neighborSet

/-- On a vertex set of size at least `2`, `labeledTreesWithDegree V d` is empty whenever `d` is
not a valid tree degree sequence. -/
theorem labeledTreesWithDegree_eq_empty_of_not_valid {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) {d : V → ℕ}
    (hd : ¬ ((∀ v : V, 1 ≤ d v) ∧ ∑ v : V, d v = 2 * (Fintype.card V - 1))) :
    labeledTreesWithDegree V d = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun T hT ↦ hd ?_
  obtain ⟨hTree, hdeg⟩ := mem_labeledTreesWithDegree.mp hT
  have hmem := hTree.mem_validTreeDegrees_ncard_neighborSet hV
  rwa [funext hdeg, mem_validTreeDegrees] at hmem

end NecessaryConditions

/-! ### 3. Leaf-pruning bijection and Cayley's multinomial degree-sequence theorem -/

section LeafPruning

private def attachLeaf {V : Type*} (v₀ : V) (u : ↑({v₀}ᶜ : Set V))
    (T' : SimpleGraph ↑({v₀}ᶜ : Set V)) : SimpleGraph V where
  Adj x y :=
    (x = v₀ ∧ y = u.val) ∨ (x = u.val ∧ y = v₀) ∨
      ∃ (hx : x ∈ ({v₀}ᶜ : Set V)) (hy : y ∈ ({v₀}ᶜ : Set V)), T'.Adj ⟨x, hx⟩ ⟨y, hy⟩
  symm := ⟨by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx, hy, h⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨hy, hx, h.symm⟩)⟩
  loopless := ⟨by
    rintro x (⟨rfl, h⟩ | ⟨h, rfl⟩ | ⟨hx, _, h⟩)
    · exact Set.mem_compl_singleton_iff.mp u.property h.symm
    · exact Set.mem_compl_singleton_iff.mp u.property h.symm
    · exact T'.loopless.irrefl _ h⟩

private lemma attachLeaf_adj_val {V : Type*} (v₀ : V) (u : ↑({v₀}ᶜ : Set V))
    (T' : SimpleGraph ↑({v₀}ᶜ : Set V)) (x y : ↑({v₀}ᶜ : Set V)) :
    (attachLeaf v₀ u T').Adj x.val y.val ↔ T'.Adj x y := by
  have hx : x.val ≠ v₀ := Set.mem_compl_singleton_iff.mp x.property
  have hy : y.val ≠ v₀ := Set.mem_compl_singleton_iff.mp y.property
  simp [attachLeaf, hx, hy]

private lemma attachLeaf_adj_leaf {V : Type*} (v₀ : V) (u : ↑({v₀}ᶜ : Set V))
    (T' : SimpleGraph ↑({v₀}ᶜ : Set V)) (y : V) :
    (attachLeaf v₀ u T').Adj v₀ y ↔ y = u.val := by
  have hu : v₀ ≠ u.val := (Set.mem_compl_singleton_iff.mp u.property).symm
  simp [attachLeaf, hu]

private lemma induce_attachLeaf {V : Type*} (v₀ : V) (u : ↑({v₀}ᶜ : Set V))
    (T' : SimpleGraph ↑({v₀}ᶜ : Set V)) :
    (attachLeaf v₀ u T').induce {v₀}ᶜ = T' := by
  ext x y
  exact attachLeaf_adj_val v₀ u T' x y

private lemma neighborSet_attachLeaf_leaf {V : Type*} (v₀ : V) (u : ↑({v₀}ᶜ : Set V))
    (T' : SimpleGraph ↑({v₀}ᶜ : Set V)) :
    (attachLeaf v₀ u T').neighborSet v₀ = {u.val} := by
  ext y
  simp [mem_neighborSet, attachLeaf_adj_leaf]

private lemma neighborSet_attachLeaf_anchor {V : Type*} (v₀ : V) (u : ↑({v₀}ᶜ : Set V))
    (T' : SimpleGraph ↑({v₀}ᶜ : Set V)) :
    (attachLeaf v₀ u T').neighborSet u.val = insert v₀ (Subtype.val '' T'.neighborSet u) := by
  ext y
  by_cases hy : y = v₀
  · rw [hy]
    simp only [mem_neighborSet, Set.mem_insert_iff, true_or, iff_true]
    exact ((attachLeaf_adj_leaf v₀ u T' u.val).mpr rfl).symm
  · have hy' : y ∈ ({v₀}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hy
    simp only [mem_neighborSet, Set.mem_insert_iff, hy, false_or, Set.mem_image, Subtype.exists]
    constructor
    · intro hadj
      exact ⟨y, hy', (attachLeaf_adj_val v₀ u T' u ⟨y, hy'⟩).mp hadj, rfl⟩
    · rintro ⟨z, hz, hadj, rfl⟩
      exact (attachLeaf_adj_val v₀ u T' u ⟨z, hz⟩).mpr hadj

private lemma neighborSet_attachLeaf_other {V : Type*} (v₀ : V) (u x : ↑({v₀}ᶜ : Set V))
    (hxu : x ≠ u) (T' : SimpleGraph ↑({v₀}ᶜ : Set V)) :
    (attachLeaf v₀ u T').neighborSet x.val = Subtype.val '' T'.neighborSet x := by
  ext y
  by_cases hy : y = v₀
  · rw [hy]
    have hne : x.val ≠ u.val := fun h ↦ hxu (Subtype.ext h)
    simp only [mem_neighborSet, Set.mem_image, Subtype.exists]
    constructor
    · intro hadj
      exact False.elim (hne ((attachLeaf_adj_leaf v₀ u T' x.val).mp hadj.symm))
    · rintro ⟨z, hz, _, hzv⟩
      exact False.elim (Set.mem_compl_singleton_iff.mp hz hzv)
  · have hy' : y ∈ ({v₀}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hy
    simp only [mem_neighborSet, Set.mem_image, Subtype.exists]
    constructor
    · intro hadj
      exact ⟨y, hy', (attachLeaf_adj_val v₀ u T' x ⟨y, hy'⟩).mp hadj, rfl⟩
    · rintro ⟨z, hz, hadj, rfl⟩
      exact (attachLeaf_adj_val v₀ u T' x ⟨z, hz⟩).mpr hadj

private lemma ncard_neighborSet_attachLeaf_anchor {V : Type*} [Finite V] (v₀ : V)
    (u : ↑({v₀}ᶜ : Set V)) (T' : SimpleGraph ↑({v₀}ᶜ : Set V)) :
    ((attachLeaf v₀ u T').neighborSet u.val).ncard = (T'.neighborSet u).ncard + 1 := by
  rw [neighborSet_attachLeaf_anchor]
  have hnotMem : v₀ ∉ Subtype.val '' T'.neighborSet u := by
    rintro ⟨z, _, hz⟩
    exact Set.mem_compl_singleton_iff.mp z.property hz
  rw [Set.ncard_insert_of_notMem hnotMem, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma ncard_neighborSet_attachLeaf_other {V : Type*} (v₀ : V) (u x : ↑({v₀}ᶜ : Set V))
    (hxu : x ≠ u) (T' : SimpleGraph ↑({v₀}ᶜ : Set V)) :
    ((attachLeaf v₀ u T').neighborSet x.val).ncard = (T'.neighborSet x).ncard := by
  rw [neighborSet_attachLeaf_other v₀ u x hxu T',
    Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma connected_attachLeaf {V : Type*} (v₀ : V) (u : ↑({v₀}ᶜ : Set V))
    {T' : SimpleGraph ↑({v₀}ᶜ : Set V)} (hT' : T'.Connected) :
    (attachLeaf v₀ u T').Connected := by
  have : Nonempty V := ⟨v₀⟩
  let hom : T' →g attachLeaf v₀ u T' :=
    ⟨Subtype.val, fun h ↦ (attachLeaf_adj_val v₀ u T' _ _).mpr h⟩
  have hreach_u : ∀ z : V, (attachLeaf v₀ u T').Reachable u.val z := by
    intro z
    by_cases hz : z = v₀
    · rw [hz]
      exact ((attachLeaf_adj_leaf v₀ u T' u.val).mpr rfl).symm.reachable
    · exact (hT' u ⟨z, Set.mem_compl_singleton_iff.mpr hz⟩).map hom
  exact ⟨fun x y ↦ (hreach_u x).symm.trans (hreach_u y)⟩

private lemma isTree_attachLeaf {V : Type*} [Fintype V] (v₀ : V) (u : ↑({v₀}ᶜ : Set V))
    {T' : SimpleGraph ↑({v₀}ᶜ : Set V)} (hT' : T'.IsTree)
    (hsum : ∑ v : V, ((attachLeaf v₀ u T').neighborSet v).ncard = 2 * (Fintype.card V - 1)) :
    (attachLeaf v₀ u T').IsTree := by
  classical
  let G := attachLeaf v₀ u T'
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_attachLeaf v₀ u hT'.connected, ?_⟩
  have hdeg : 2 * G.edgeFinset.card = 2 * (Fintype.card V - 1) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simp_rw [← G.ncard_neighborSet]
    exact hsum
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, G.card_edgeSet]
  omega

private lemma attachLeaf_sigma_injective {V : Type*} (v₀ : V) :
    Function.Injective
      (fun p : Σ _ : ↑({v₀}ᶜ : Set V), SimpleGraph ↑({v₀}ᶜ : Set V) ↦ attachLeaf v₀ p.1 p.2) := by
  rintro ⟨u₁, T₁⟩ ⟨u₂, T₂⟩ h
  dsimp only at h
  have hu : u₁ = u₂ := by
    apply Subtype.ext
    have hadj : (attachLeaf v₀ u₁ T₁).Adj v₀ u₁.val := (attachLeaf_adj_leaf v₀ u₁ T₁ u₁.val).mpr rfl
    rw [h, attachLeaf_adj_leaf] at hadj
    exact hadj
  subst hu
  have hT : T₁ = T₂ := by
    rw [← induce_attachLeaf v₀ u₁ T₁, h, induce_attachLeaf v₀ u₁ T₂]
  subst hT
  rfl

private lemma sum_compl_singleton {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (v₀ : V) (f : V → M) :
    ∑ v : V, f v = f v₀ + ∑ x : ↑({v₀}ᶜ : Set V), f x.val := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v₀)]
  congr 1
  symm
  refine Finset.sum_bij (fun (x : ↑({v₀}ᶜ : Set V)) _ ↦ x.val) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp x.property, Finset.mem_univ _⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro y hy
    exact ⟨⟨y, Set.mem_compl_singleton_iff.mpr (Finset.mem_erase.mp hy).1⟩,
      Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

private lemma card_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) :
    Fintype.card ↑({v₀}ᶜ : Set V) = Fintype.card V - 1 := by
  have h := sum_compl_singleton v₀ (fun _ : V ↦ (1 : ℕ))
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at h
  omega

private lemma prod_compl_singleton {V M : Type*} [Fintype V] [DecidableEq V] [CommMonoid M]
    (v₀ : V) (f : V → M) :
    ∏ v : V, f v = f v₀ * ∏ x : ↑({v₀}ᶜ : Set V), f x.val := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ v₀)]
  congr 1
  symm
  refine Finset.prod_bij (fun (x : ↑({v₀}ᶜ : Set V)) _ ↦ x.val) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp x.property, Finset.mem_univ _⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro y hy
    exact ⟨⟨y, Set.mem_compl_singleton_iff.mpr (Finset.mem_erase.mp hy).1⟩,
      Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

private lemma exists_eq_one_of_sum_two_mul_sub_one {V : Type*} [Fintype V] {d : V → ℕ}
    (hV : 2 ≤ Fintype.card V) (hd_pos : ∀ v : V, 1 ≤ d v)
    (hd_sum : ∑ v : V, d v = 2 * (Fintype.card V - 1)) :
    ∃ v₀ : V, d v₀ = 1 := by
  by_contra! h
  have hge : ∀ v : V, 2 ≤ d v := fun v ↦ by have := hd_pos v; have := h v; omega
  have hsum_ge : 2 * Fintype.card V ≤ ∑ v : V, d v := by
    calc 2 * Fintype.card V
        = ∑ _ : V, 2 := by simp [mul_comm]
      _ ≤ ∑ v : V, d v := Finset.sum_le_sum fun v _ ↦ hge v
  omega

private lemma card_labeledTreesWithDegree_eq_one_of_card_eq_two {V : Type*} [Fintype V]
    [DecidableEq V] (hV : Fintype.card V = 2) {d : V → ℕ} (hd_pos : ∀ v : V, 1 ≤ d v)
    (hd_sum : ∑ v : V, d v = 2 * (Fintype.card V - 1)) :
    (labeledTreesWithDegree V d).card = 1 := by
  have hcard2 : (Finset.univ : Finset V).card = 2 := by rw [Finset.card_univ, hV]
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp hcard2
  have hd_ab : d a = 1 ∧ d b = 1 := by
    have hsum2 : d a + d b = 2 := by
      simpa [huniv, Finset.sum_pair hab, hV] using hd_sum
    have ha := hd_pos a
    have hb := hd_pos b
    omega
  have hmem_univ : ∀ x : V, x = a ∨ x = b := by
    intro x
    have hx : x ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ x
    simpa using hx
  have hd_one : ∀ x : V, d x = 1 := by
    intro x
    rcases hmem_univ x with rfl | rfl
    · exact hd_ab.1
    · exact hd_ab.2
  have heq : labeledTreesWithDegree V d = {⊤} := by
    ext T
    rw [mem_labeledTreesWithDegree, Finset.mem_singleton]
    constructor
    · rintro ⟨hT, _⟩
      obtain ⟨p⟩ := hT.connected a b
      have hne : p.snd ≠ a := fun h ↦ T.ne_of_adj (p.adj_snd (Walk.not_nil_of_ne hab)) h.symm
      have hsnd : p.snd = b := (hmem_univ p.snd).resolve_left hne
      have hadj_ab : T.Adj a b := hsnd ▸ p.adj_snd (Walk.not_nil_of_ne hab)
      ext x y
      rcases hmem_univ x with rfl | rfl <;> rcases hmem_univ y with rfl | rfl
      · simp
      · simp [hadj_ab, hab]
      · simp [hadj_ab.symm, hab.symm]
      · simp
    · rintro rfl
      have : Nonempty V := ⟨a⟩
      refine ⟨⟨⟨fun x y ↦ ?_⟩, IsAcyclic.of_card_le_two ?_⟩, fun v ↦ ?_⟩
      · by_cases hxy : x = y
        · rw [hxy]
        · exact Adj.reachable (show (⊤ : SimpleGraph V).Adj x y from hxy)
      · rw [ENat.card_eq_coe_fintype_card, hV]
        norm_num
      · rw [(⊤ : SimpleGraph V).ncard_neighborSet v, complete_graph_degree, hV, hd_one v]
  rw [heq, Finset.card_singleton]

private lemma card_labeledTreesWithDegree_leaf_step {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 3 ≤ Fintype.card V) {d : V → ℕ} {v₀ : V} (hv₀ : d v₀ = 1) :
    (labeledTreesWithDegree V d).card =
      ∑ u ∈ (Finset.univ : Finset ↑({v₀}ᶜ : Set V)).filter (fun u ↦ 2 ≤ d u.val),
        (labeledTreesWithDegree ↑({v₀}ᶜ : Set V)
          (fun x ↦ if x = u then d x.val - 1 else d x.val)).card := by
  let W : Type _ := ↑({v₀}ᶜ : Set V)
  let d' : W → W → ℕ := fun u x ↦ if x = u then d x.val - 1 else d x.val
  let U : Finset W := Finset.univ.filter (fun u : W ↦ 2 ≤ d u.val)
  let S : Finset (Σ _ : W, SimpleGraph W) :=
    U.sigma (fun u ↦ labeledTreesWithDegree W (d' u))
  let emb : (Σ _ : W, SimpleGraph W) ↪ SimpleGraph V :=
    ⟨fun p ↦ attachLeaf v₀ p.1 p.2, attachLeaf_sigma_injective v₀⟩
  have hW_card_eq : Fintype.card W = Fintype.card V - 1 := card_compl_singleton v₀
  have hW_card : 2 ≤ Fintype.card W := by omega
  have hmap : S.map emb = labeledTreesWithDegree V d := by
    ext T
    simp only [S, U, emb, Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk, mem_labeledTreesWithDegree, Sigma.exists]
    constructor
    · rintro ⟨u, T', ⟨hu2, hT', hdeg'⟩, rfl⟩
      have hdegV : ∀ v : V, ((attachLeaf v₀ u T').neighborSet v).ncard = d v := by
        intro v
        by_cases hv : v = v₀
        · rw [hv, neighborSet_attachLeaf_leaf, Set.ncard_singleton, hv₀]
        · let x : W := ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩
          by_cases hxu : x = u
          · have hvu : v = u.val := congrArg Subtype.val hxu
            rw [hvu, ncard_neighborSet_attachLeaf_anchor, hdeg' u]
            simp only [d', ↓reduceIte]
            omega
          · change ((attachLeaf v₀ u T').neighborSet x.val).ncard = d x.val
            rw [ncard_neighborSet_attachLeaf_other v₀ u x hxu, hdeg' x]
            simp [d', hxu]
      have hsumV : ∑ v : V, ((attachLeaf v₀ u T').neighborSet v).ncard =
          2 * (Fintype.card V - 1) := by
        simp_rw [hdegV]
        have hs : ∑ v : V, d v = d v₀ + ∑ x : W, d x.val := sum_compl_singleton v₀ d
        rw [hs, hv₀]
        have hsumW : ∑ x : W, d' u x = 2 * (Fintype.card W - 1) := by
          simpa [hdeg'] using hT'.sum_ncard_neighborSet
        have hdiff : (∑ x : W, d' u x) + 1 = ∑ x : W, d x.val := by
          rw [← Finset.add_sum_erase Finset.univ (d' u) (Finset.mem_univ u),
            ← Finset.add_sum_erase Finset.univ (fun x : W ↦ d x.val) (Finset.mem_univ u)]
          have herase : ∑ x ∈ (Finset.univ : Finset W).erase u, d' u x =
              ∑ x ∈ (Finset.univ : Finset W).erase u, d x.val :=
            Finset.sum_congr rfl fun x hx ↦ by simp [d', (Finset.mem_erase.mp hx).1]
          rw [herase]
          simp only [d', ↓reduceIte]
          omega
        omega
      exact ⟨isTree_attachLeaf v₀ u hT' hsumV, hdegV⟩
    · rintro ⟨hT, hdeg⟩
      have hncard_v₀ : (T.neighborSet v₀).ncard = 1 := by rw [hdeg v₀, hv₀]
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hncard_v₀
      have hadj_vw : T.Adj v₀ w := by
        have : w ∈ T.neighborSet v₀ := by simp [hw]
        exact this
      have hw_ne : w ≠ v₀ := (T.ne_of_adj hadj_vw).symm
      let u : W := ⟨w, Set.mem_compl_singleton_iff.mpr hw_ne⟩
      let T' : SimpleGraph W := T.induce {v₀}ᶜ
      have hT_eq : attachLeaf v₀ u T' = T := by
        ext x y
        by_cases hx : x = v₀
        · rw [hx, attachLeaf_adj_leaf, ← mem_neighborSet, hw, Set.mem_singleton_iff]
        · by_cases hy : y = v₀
          · rw [hy, (attachLeaf v₀ u T').adj_comm, T.adj_comm, attachLeaf_adj_leaf,
              ← mem_neighborSet, hw, Set.mem_singleton_iff]
          · exact attachLeaf_adj_val v₀ u T' ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩
              ⟨y, Set.mem_compl_singleton_iff.mpr hy⟩
      have hT'_tree : T'.IsTree := by
        classical
        have hdeg_v₀ : T.degree v₀ = 1 := by rw [← T.ncard_neighborSet, hncard_v₀]
        exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg_v₀,
          hT.isAcyclic.induce {v₀}ᶜ⟩
      have hu2 : 2 ≤ d u.val := by
        have h1 : 1 ≤ (T'.neighborSet u).ncard := hT'_tree.one_le_ncard_neighborSet hW_card u
        have h2 : ((attachLeaf v₀ u T').neighborSet u.val).ncard = d u.val := by rw [hT_eq, hdeg]
        rw [ncard_neighborSet_attachLeaf_anchor] at h2
        omega
      have hdeg' : ∀ x : W, (T'.neighborSet x).ncard = d' u x := by
        intro x
        by_cases hxu : x = u
        · rw [hxu]
          have h2 : ((attachLeaf v₀ u T').neighborSet u.val).ncard = d u.val := by rw [hT_eq, hdeg]
          rw [ncard_neighborSet_attachLeaf_anchor] at h2
          simp only [d', ↓reduceIte]
          omega
        · have h2 : ((attachLeaf v₀ u T').neighborSet x.val).ncard = d x.val := by rw [hT_eq, hdeg]
          rw [ncard_neighborSet_attachLeaf_other v₀ u x hxu] at h2
          simp [d', hxu, h2]
      exact ⟨u, T', ⟨hu2, hT'_tree, hdeg'⟩, hT_eq⟩
  rw [← hmap, Finset.card_map, Finset.card_sigma]

private theorem card_labeledTreesWithDegree_mul_prod_factorial_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (_ : Fintype.card V = n) (_ : 2 ≤ n)
      {d : V → ℕ} (_ : ∀ v : V, 1 ≤ d v) (_ : ∑ v : V, d v = 2 * (n - 1)),
      (labeledTreesWithDegree V d).card * ∏ v : V, (d v - 1).factorial = (n - 2).factorial
  | 0, _, _, _, _, h2, _, _, _ => by omega
  | 1, _, _, _, _, h2, _, _, _ => by omega
  | 2, V, _, _, hn, _, d, hd_pos, hd_sum => by
      have hd_one : ∀ v : V, d v = 1 := by
        intro v
        have hle := le_card_sub_one_of_pos_of_sum hd_pos (by simpa [hn] using hd_sum) v
        have hge := hd_pos v
        omega
      rw [card_labeledTreesWithDegree_eq_one_of_card_eq_two hn hd_pos
        (by simpa [hn] using hd_sum)]
      simp [hd_one]
  | n + 3, V, _, _, hn, _, d, hd_pos, hd_sum => by
      have hV3 : 3 ≤ Fintype.card V := by omega
      obtain ⟨v₀, hv₀⟩ := exists_eq_one_of_sum_two_mul_sub_one (by omega) hd_pos
        (by simpa [hn] using hd_sum)
      let W : Type _ := ↑({v₀}ᶜ : Set V)
      let d' : W → W → ℕ := fun u x ↦ if x = u then d x.val - 1 else d x.val
      let U : Finset W := Finset.univ.filter (fun u : W ↦ 2 ≤ d u.val)
      have hW_card : Fintype.card W = n + 2 := by
        have hc : Fintype.card W = Fintype.card V - 1 := card_compl_singleton v₀
        omega
      have hsumW : ∑ x : W, d x.val = 2 * (n + 2) - 1 := by
        have hs : ∑ v : V, d v = d v₀ + ∑ x : W, d x.val := sum_compl_singleton v₀ d
        omega
      rw [card_labeledTreesWithDegree_leaf_step hV3 hv₀, Finset.sum_mul]
      have hterm : ∀ u ∈ U,
          (labeledTreesWithDegree W (d' u)).card * (∏ v : V, (d v - 1).factorial) =
            (d u.val - 1) * n.factorial := by
        intro u hu
        have hu2 : 2 ≤ d u.val := (Finset.mem_filter.mp hu).2
        have hd'_pos : ∀ x : W, 1 ≤ d' u x := by
          intro x
          by_cases hxu : x = u
          · subst hxu; simp only [d', ↓reduceIte]; omega
          · simp only [d', hxu, ↓reduceIte]; exact hd_pos x.val
        have hd'_sum : ∑ x : W, d' u x = 2 * ((n + 2) - 1) := by
          have hdiff : (∑ x : W, d' u x) + 1 = ∑ x : W, d x.val := by
            rw [← Finset.add_sum_erase Finset.univ (d' u) (Finset.mem_univ u),
              ← Finset.add_sum_erase Finset.univ (fun x : W ↦ d x.val) (Finset.mem_univ u)]
            have herase : ∑ x ∈ (Finset.univ : Finset W).erase u, d' u x =
                ∑ x ∈ (Finset.univ : Finset W).erase u, d x.val :=
              Finset.sum_congr rfl fun x hx ↦ by simp [d', (Finset.mem_erase.mp hx).1]
            rw [herase]
            simp only [d', ↓reduceIte]
            omega
          omega
        have hprodV : ∏ v : V, (d v - 1).factorial =
            (d u.val - 1) * ∏ x : W, (d' u x - 1).factorial := by
          rw [prod_compl_singleton v₀ (fun v ↦ (d v - 1).factorial), hv₀]
          simp only [Nat.sub_self, Nat.factorial_zero, one_mul]
          rw [← Finset.mul_prod_erase Finset.univ (fun x : W ↦ (d x.val - 1).factorial)
            (Finset.mem_univ u),
            ← Finset.mul_prod_erase Finset.univ (fun x : W ↦ (d' u x - 1).factorial)
            (Finset.mem_univ u), ← mul_assoc]
          congr 1
          · obtain ⟨k, hk⟩ : ∃ k, d u.val = k + 2 := ⟨d u.val - 2, by omega⟩
            simp [d', hk, Nat.factorial_succ]
          · refine Finset.prod_congr rfl fun x hx ↦ ?_
            simp [d', (Finset.mem_erase.mp hx).1]
        have hIH := card_labeledTreesWithDegree_mul_prod_factorial_aux (n + 2) hW_card (by omega)
          hd'_pos hd'_sum
        calc (labeledTreesWithDegree W (d' u)).card * ∏ v : V, (d v - 1).factorial
            = (d u.val - 1) *
                ((labeledTreesWithDegree W (d' u)).card * ∏ x : W, (d' u x - 1).factorial) := by
                rw [hprodV]; ring
          _ = (d u.val - 1) * n.factorial := by simpa using congrArg ((d u.val - 1) * ·) hIH
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsumU : ∑ u ∈ U, (d u.val - 1) = n + 1 := by
        have hsub : ∑ u ∈ U, (d u.val - 1) = ∑ x : W, (d x.val - 1) := by
          refine Finset.sum_subset (Finset.subset_univ U) fun x _ hx ↦ ?_
          have hx1 : ¬ 2 ≤ d x.val := by simpa [U] using hx
          have hxge := hd_pos x.val
          omega
        rw [hsub]
        have hadd : (∑ x : W, (d x.val - 1)) + Fintype.card W = ∑ x : W, d x.val := by
          calc (∑ x : W, (d x.val - 1)) + Fintype.card W
              = ∑ x : W, (d x.val - 1) + ∑ _ : W, 1 := by simp
            _ = ∑ x : W, (d x.val - 1 + 1) := (Finset.sum_add_distrib).symm
            _ = ∑ x : W, d x.val :=
                Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hd_pos x.val)
        omega
      rw [hsumU]
      simpa [Nat.add_sub_cancel] using (Nat.factorial_succ n).symm

/-- **Cayley's Multinomial Degree-Sequence Theorem** (division-free form): for any finite vertex
type `V` with `2 ≤ Fintype.card V` and any sequence `d : V → ℕ` with `1 ≤ d v` and
`∑ v, d v = 2 * (Fintype.card V - 1)`,
`#(labeledTreesWithDegree V d) * ∏ v, (d v - 1)! = (Fintype.card V - 2)!`. -/
theorem card_labeledTreesWithDegree_mul_prod_factorial {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) {d : V → ℕ} (hd_pos : ∀ v : V, 1 ≤ d v)
    (hd_sum : ∑ v : V, d v = 2 * (Fintype.card V - 1)) :
    (labeledTreesWithDegree V d).card * ∏ v : V, (d v - 1).factorial =
      (Fintype.card V - 2).factorial :=
  card_labeledTreesWithDegree_mul_prod_factorial_aux (Fintype.card V) rfl hV hd_pos hd_sum

private lemma sum_pred_eq_card_sub_two {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    {d : V → ℕ} (hd_pos : ∀ v : V, 1 ≤ d v)
    (hd_sum : ∑ v : V, d v = 2 * (Fintype.card V - 1)) :
    ∑ v : V, (d v - 1) = Fintype.card V - 2 := by
  have hadd : (∑ v : V, (d v - 1)) + Fintype.card V = ∑ v : V, d v := by
    calc (∑ v : V, (d v - 1)) + Fintype.card V
        = ∑ v : V, (d v - 1) + ∑ _ : V, 1 := by simp
      _ = ∑ v : V, (d v - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ v : V, d v := Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hd_pos v)
  omega

/-- **Cayley's Multinomial Degree-Sequence Theorem** (multinomial coefficient form): the number of
labeled trees on `V` (`2 ≤ Fintype.card V`) realizing an admissible degree profile `d` equals the
multinomial coefficient `Nat.multinomial Finset.univ (fun v ↦ d v - 1)`. -/
theorem card_labeledTreesWithDegree_eq_multinomial {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) {d : V → ℕ} (hd_pos : ∀ v : V, 1 ≤ d v)
    (hd_sum : ∑ v : V, d v = 2 * (Fintype.card V - 1)) :
    (labeledTreesWithDegree V d).card = Nat.multinomial Finset.univ (fun v ↦ d v - 1) := by
  have h1 := card_labeledTreesWithDegree_mul_prod_factorial hV hd_pos hd_sum
  have h2 := Nat.multinomial_spec Finset.univ (fun v : V ↦ d v - 1)
  rw [sum_pred_eq_card_sub_two hV hd_pos hd_sum, mul_comm] at h2
  have hpos : 0 < ∏ v : V, (d v - 1).factorial :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  exact Nat.mul_right_cancel hpos (h1.trans h2.symm)

/-- **Tree Degree Realizability Theorem**: on a finite vertex set of size at least `2`, a degree
profile `d : V → ℕ` is realized by at least one labeled tree if and only if
`d ∈ validTreeDegrees V`. -/
theorem labeledTreesWithDegree_nonempty_iff {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) {d : V → ℕ} :
    (labeledTreesWithDegree V d).Nonempty ↔ d ∈ validTreeDegrees V := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨hTree, hdeg⟩ := mem_labeledTreesWithDegree.mp hT
    simpa [funext hdeg] using hTree.mem_validTreeDegrees_ncard_neighborSet hV
  · intro hd
    obtain ⟨hd_pos, hd_sum⟩ := mem_validTreeDegrees.mp hd
    rw [← Finset.card_pos, card_labeledTreesWithDegree_eq_multinomial hV hd_pos hd_sum]
    exact Nat.multinomial_pos _ _

end LeafPruning

/-! ### 4. Weighted degree-factorial sum, Prüfer–Cayley polynomial, and $n^{n - 2}$ formula -/

section EnumerativeIdentities

private lemma fiber_labeledTrees_eq_labeledTreesWithDegree {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq (V → ℕ)] (d : V → ℕ) :
    (labeledTrees V).filter (fun T : SimpleGraph V ↦ (fun v ↦ (T.neighborSet v).ncard) = d) =
      labeledTreesWithDegree V d := by
  ext T
  simp [funext_iff]

/-- Summing `∏ v, (deg_T(v) - 1)!` over all labeled trees on `V` (`2 ≤ Fintype.card V`) yields
`(Fintype.card V - 2)! * #(validTreeDegrees V)`. -/
theorem sum_labeledTrees_prod_pred_degree_factorial (V : Type*) [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) :
    ∑ T ∈ labeledTrees V, ∏ v : V, ((T.neighborSet v).ncard - 1).factorial =
      (Fintype.card V - 2).factorial * (validTreeDegrees V).card := by
  classical
  have hmaps : ∀ T ∈ labeledTrees V,
      (fun v : V ↦ (T.neighborSet v).ncard) ∈ validTreeDegrees V :=
    fun T hT ↦ (mem_labeledTrees.mp hT).mem_validTreeDegrees_ncard_neighborSet hV
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ d ∈ validTreeDegrees V,
      (∑ T ∈ (labeledTrees V).filter (fun T ↦ (fun v ↦ (T.neighborSet v).ncard) = d),
        ∏ v : V, ((T.neighborSet v).ncard - 1).factorial) =
        (Fintype.card V - 2).factorial := by
    intro d hd
    obtain ⟨hd_pos, hd_sum⟩ := mem_validTreeDegrees.mp hd
    rw [fiber_labeledTrees_eq_labeledTreesWithDegree]
    have hconst : ∀ T ∈ labeledTreesWithDegree V d,
        (∏ v : V, ((T.neighborSet v).ncard - 1).factorial) = ∏ v : V, (d v - 1).factorial := by
      intro T hT
      have hdeg := (mem_labeledTreesWithDegree.mp hT).2
      exact Finset.prod_congr rfl fun v _ ↦ by rw [hdeg v]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      card_labeledTreesWithDegree_mul_prod_factorial hV hd_pos hd_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma labeledTrees_eq_singleton_bot_of_card_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 1) :
    labeledTrees V = {⊥} := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  ext T
  rw [mem_labeledTrees, Finset.mem_singleton]
  refine ⟨fun _ ↦ ?_, fun h ↦ h ▸ IsTree.of_subsingleton⟩
  ext u v
  rw [Subsingleton.elim u v]
  simp

/-- **Multivariate Prüfer–Cayley Polynomial Identity**: for any finite vertex type `V` with
`1 ≤ Fintype.card V` and any vertex weights `x : V → R` in a commutative semiring `R`,
`∑ T ∈ labeledTrees V, ∏ v, x v ^ (deg_T(v) - 1) = (∑ v, x v) ^ (Fintype.card V - 2)`. -/
theorem sum_labeledTrees_prod_pow {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (hV : 1 ≤ Fintype.card V) (x : V → R) :
    ∑ T ∈ labeledTrees V, ∏ v : V, x v ^ ((T.neighborSet v).ncard - 1) =
      (∑ v : V, x v) ^ (Fintype.card V - 2) := by
  by_cases hV1 : Fintype.card V = 1
  · rw [labeledTrees_eq_singleton_bot_of_card_eq_one hV1, hV1]
    simp
  · classical
    have hV2 : 2 ≤ Fintype.card V := by omega
    have hmaps : ∀ T ∈ labeledTrees V,
        (fun v : V ↦ (T.neighborSet v).ncard) ∈ validTreeDegrees V :=
      fun T hT ↦ (mem_labeledTrees.mp hT).mem_validTreeDegrees_ncard_neighborSet hV2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ d ∈ validTreeDegrees V,
        (∑ T ∈ (labeledTrees V).filter (fun T ↦ (fun v ↦ (T.neighborSet v).ncard) = d),
          ∏ v : V, x v ^ ((T.neighborSet v).ncard - 1)) =
          (Nat.multinomial Finset.univ (fun v ↦ d v - 1) : R) * ∏ v : V, x v ^ (d v - 1) := by
      intro d hd
      obtain ⟨hd_pos, hd_sum⟩ := mem_validTreeDegrees.mp hd
      rw [fiber_labeledTrees_eq_labeledTreesWithDegree]
      have hconst : ∀ T ∈ labeledTreesWithDegree V d,
          (∏ v : V, x v ^ ((T.neighborSet v).ncard - 1)) = ∏ v : V, x v ^ (d v - 1) := by
        intro T hT
        have hdeg := (mem_labeledTreesWithDegree.mp hT).2
        exact Finset.prod_congr rfl fun v _ ↦ by rw [hdeg v]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        card_labeledTreesWithDegree_eq_multinomial hV2 hd_pos hd_sum]
    rw [Finset.sum_congr rfl hfiber,
      Finset.sum_pow_eq_sum_piAntidiag Finset.univ x (Fintype.card V - 2)]
    refine Finset.sum_bij' (fun d _ v ↦ d v - 1) (fun k _ v ↦ k v + 1) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd_pos, hd_sum⟩ := mem_validTreeDegrees.mp hd
      rw [Finset.mem_piAntidiag]
      exact ⟨sum_pred_eq_card_sub_two hV2 hd_pos hd_sum, fun _ _ ↦ Finset.mem_univ _⟩
    · intro k hk
      have hk_sum : ∑ v : V, k v = Fintype.card V - 2 := (Finset.mem_piAntidiag.mp hk).1
      rw [mem_validTreeDegrees]
      refine ⟨fun _ ↦ by omega, ?_⟩
      have hadd : ∑ v : V, (k v + 1) = (∑ v : V, k v) + Fintype.card V := by
        rw [Finset.sum_add_distrib]; simp
      omega
    · intro d hd
      obtain ⟨hd_pos, _⟩ := mem_validTreeDegrees.mp hd
      ext v
      exact Nat.sub_add_cancel (hd_pos v)
    · intro _ _
      ext v
      simp
    · intro _ _
      rfl

/-- **Cayley's Formula**: the number of labeled spanning trees on a nonempty finite vertex type
`V` equals `(Fintype.card V) ^ (Fintype.card V - 2)`. -/
theorem card_labeledTrees (V : Type*) [Fintype V] [DecidableEq V] (hV : 1 ≤ Fintype.card V) :
    (labeledTrees V).card = (Fintype.card V) ^ (Fintype.card V - 2) := by
  simpa using sum_labeledTrees_prod_pow hV (fun _ : V ↦ (1 : ℕ))

end EnumerativeIdentities

/-! ### 5. Concrete evaluations and sharpness witnesses -/

section Benchmarks

/-- On `Fin 0`, there are `0` labeled trees, witnessing sharpness of `1 ≤ Fintype.card V` in
`card_labeledTrees` (since `0 ^ (0 - 2) = 1` in `ℕ`). -/
theorem card_labeledTrees_fin_zero : (labeledTrees (Fin 0)).card = 0 := by
  rw [labeledTrees_eq_empty_of_isEmpty (Fin 0), Finset.card_empty]

/-- On `Fin 1`, there is `1` labeled tree (`1 ^ 0 = 1`). -/
theorem card_labeledTrees_fin_one : (labeledTrees (Fin 1)).card = 1 := by
  rw [card_labeledTrees (Fin 1) (by decide)]
  norm_num

/-- On `Fin 2`, there is `1` labeled tree (`2 ^ 0 = 1`). -/
theorem card_labeledTrees_fin_two : (labeledTrees (Fin 2)).card = 1 := by
  rw [card_labeledTrees (Fin 2) (by decide)]
  norm_num

/-- On `Fin 3`, there are `3` labeled trees (`3 ^ 1 = 3`). -/
theorem card_labeledTrees_fin_three : (labeledTrees (Fin 3)).card = 3 := by
  rw [card_labeledTrees (Fin 3) (by decide)]
  norm_num

/-- On `Fin 4`, there are `16` labeled trees (`4 ^ 2 = 16`). -/
theorem card_labeledTrees_fin_four : (labeledTrees (Fin 4)).card = 16 := by
  rw [card_labeledTrees (Fin 4) (by decide)]
  norm_num

/-- On `Fin 4`, the path degree profile `![1, 2, 2, 1]` is realized by exactly `2` labeled trees
(`2! / (0! 1! 1! 0!) = 2`). -/
theorem card_labeledTreesWithDegree_fin_four_path :
    (labeledTreesWithDegree (Fin 4) ![1, 2, 2, 1]).card = 2 := by
  have h := card_labeledTreesWithDegree_mul_prod_factorial (V := Fin 4) (d := ![1, 2, 2, 1])
    (by decide) (by decide) (by decide)
  rw [Fin.prod_univ_four] at h
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  exact h

end Benchmarks

end SimpleGraph
