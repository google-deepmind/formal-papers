module

public import PaperLib.Combinatorics.Digraph.Copy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Complete Directed Bipartite Graphs and the Directed Kővári–Sós–Turán Theorem

This module develops the extremal theory of one-way complete directed bipartite graphs
$\vec{K}_{U, W}$ and asymmetric Zarankiewicz / Kővári–Sós–Turán upper bounds on directed graphs
(`Digraph V`), building on `PaperLib.Combinatorics.Digraph.{Basic, Acyclic, Copy}`:

1. **One-way complete directed bipartite graphs**:
   `Digraph.completeDirectedBipartiteGraph U W` on `U ⊕ W` with all arcs directed from `Sum.inl u`
   to `Sum.inr w` (contrasting with Mathlib's bidirected `Digraph.completeBipartiteGraph`), together
   with decidability, asymmetry (`IsOriented`), looplessness (`IsLoopless`), acyclicity
   (`IsAcyclic`), orientation duality (`IsOrientationOf`, `sup_reverse`), vertex outdegrees and
   indegrees, arc count `Fintype.card U * Fintype.card W`, and the converse summand-swap isomorphism
   `Digraph.completeDirectedBipartiteGraphReverseIso`.
2. **Copy containment and loopless rectangle-freeness**:
   disjoint-subset characterizations `Digraph.containsCopy_completeDirectedBipartiteGraph_iff` and
   `Digraph.isFree_completeDirectedBipartiteGraph_iff` on arbitrary vertex types, together with
   automatic disjointness (`Digraph.IsLoopless.disjoint_of_forall_adj`) on loopless digraphs for all
   `r s: ℕ`, yielding `Digraph.IsLoopless.containsCopy_completeDirectedBipartiteGraph_iff` and
   `Digraph.IsLoopless.isFree_completeDirectedBipartiteGraph_iff`.
3. **Directed star counting and asymmetric Zarankiewicz / Kővári–Sós–Turán bounds**:
   direct double-counting inequalities `Digraph.sum_choose_inDegree_le_of_forall_finset_not_adj` and
   `Digraph.sum_choose_outDegree_le_of_forall_finset_not_adj` on arbitrary finite digraphs (loops
   permitted), the directed Zarankiewicz bounds `Digraph.arcCount_le_of_forall_finset_not_adj` and
   `Digraph.arcCount_le_swap_of_forall_finset_not_adj`, and the loopless directed
   Kővári–Sós–Turán theorem
   `Digraph.arcCount_le_of_isLoopless_of_isFree_completeDirectedBipartiteGraph` with its converse
   dual `Digraph.arcCount_le_swap_of_isLoopless_of_isFree_completeDirectedBipartiteGraph`.
4. **Outdegree / indegree specializations and sharpness benchmarks**:
   exact natural-number `r = 1` and `s = 1` bounds `Digraph.arcCount_le_of_isLoopless_of_isFree_one`
   and `Digraph.arcCount_le_of_isLoopless_of_isFree_right_one`, necessity of `IsLoopless` on
   `⊤: Digraph (Fin 2)` (`Digraph.exists_not_isLoopless_isFree_arcCount_gt`), and nontrivial
   loopless extremal attainment on `Fin 3`
   (`Digraph.exists_fin_three_isLoopless_isFree_arcCount_eq`).

### Boundary regimes
On loopless digraphs, any subsets `A, B: Finset V` with `∀ a ∈ A, ∀ b ∈ B, D.Adj a b` are
automatically disjoint for all `r s: ℕ` (including `r = 0` and `s = 0`), because any common element
`x ∈ A ∩ B` would force `D.Adj x x`. At `s = 0`, excluding `∀ a ∈ A, ∀ b ∈ ∅, D.Adj a b` when
`#A = r` excludes all `r`-element subsets of `V`, forcing `Fintype.card V < r` so both sides of the
star count vanish cleanly under truncated subtraction `0 - 1 = 0`. When self-loops are permitted,
copy containment still enforces `Disjoint A B` via injectivity, so `(⊤: Digraph (Fin 2))` is
$\vec{K}_{1, 2}$-free while exceeding the loopless Kővári–Sós–Turán bound.

## Main declarations

- `Digraph.completeDirectedBipartiteGraph`, `Digraph.completeDirectedBipartiteGraph_def`,
  `Digraph.completeDirectedBipartiteGraph_adj`,
  `Digraph.isOriented_completeDirectedBipartiteGraph`,
  `Digraph.isLoopless_completeDirectedBipartiteGraph`,
  `Digraph.isAcyclic_completeDirectedBipartiteGraph`,
  `Digraph.isOrientationOf_completeDirectedBipartiteGraph`,
  `Digraph.arcCount_completeDirectedBipartiteGraph`,
  `Digraph.completeDirectedBipartiteGraphReverseIso`
- `Digraph.containsCopy_completeDirectedBipartiteGraph_iff`,
  `Digraph.isFree_completeDirectedBipartiteGraph_iff`,
  `Digraph.IsLoopless.disjoint_of_forall_adj`,
  `Digraph.IsLoopless.containsCopy_completeDirectedBipartiteGraph_iff`,
  `Digraph.IsLoopless.isFree_completeDirectedBipartiteGraph_iff`
- `Digraph.sum_choose_inDegree_le_of_forall_finset_not_adj`,
  `Digraph.sum_choose_outDegree_le_of_forall_finset_not_adj`,
  `Digraph.arcCount_le_of_forall_finset_not_adj`,
  `Digraph.arcCount_le_swap_of_forall_finset_not_adj`,
  `Digraph.arcCount_le_of_isLoopless_of_isFree_completeDirectedBipartiteGraph`,
  `Digraph.arcCount_le_swap_of_isLoopless_of_isFree_completeDirectedBipartiteGraph`
- `Digraph.arcCount_le_of_isLoopless_of_isFree_one`,
  `Digraph.arcCount_le_of_isLoopless_of_isFree_right_one`,
  `Digraph.exists_not_isLoopless_isFree_arcCount_gt`,
  `Digraph.exists_fin_three_isLoopless_isFree_arcCount_eq`

## References

* Andrea Lucchini, *A generalization of a question asked by B. H. Neumann*, arXiv:2201.13244
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### 1. One-Way Complete Directed Bipartite Graphs -/

section CompleteDirectedBipartiteGraph

/-- The complete one-way directed bipartite graph $\vec{K}_{U, W}$ on `U ⊕ W`, whose directed arcs
are precisely the pairs `(Sum.inl u, Sum.inr w)` for `u : U` and `w : W` (in contrast to Mathlib's
bidirected `Digraph.completeBipartiteGraph`). -/
def completeDirectedBipartiteGraph (U W : Type*) : Digraph (U ⊕ W) where
  Adj x y := x.isLeft ∧ y.isRight

/-- Definitional unfolding of `Digraph.completeDirectedBipartiteGraph`. -/
lemma completeDirectedBipartiteGraph_def (U W : Type*) :
    completeDirectedBipartiteGraph U W = ⟨fun x y ↦ x.isLeft ∧ y.isRight⟩ := by rfl

/-- Adjacency characterization for `Digraph.completeDirectedBipartiteGraph`. -/
@[grind =]
theorem completeDirectedBipartiteGraph_adj (U W : Type*) (x y : U ⊕ W) :
    (completeDirectedBipartiteGraph U W).Adj x y ↔ x.isLeft ∧ y.isRight := .rfl

/-- Every left vertex `Sum.inl u` is adjacent to every right vertex `Sum.inr w` in
`completeDirectedBipartiteGraph U W`. -/
@[simp]
theorem completeDirectedBipartiteGraph_adj_inl_inr (U W : Type*) (u : U) (w : W) :
    (completeDirectedBipartiteGraph U W).Adj (.inl u) (.inr w) :=
  ⟨Sum.isLeft_inl, Sum.isRight_inr⟩

/-- Left vertices have no internal arcs in `completeDirectedBipartiteGraph U W`. -/
@[simp]
theorem completeDirectedBipartiteGraph_adj_inl_inl (U W : Type*) (u₁ u₂ : U) :
    ¬ (completeDirectedBipartiteGraph U W).Adj (.inl u₁) (.inl u₂) := by
  simp [completeDirectedBipartiteGraph_adj]

/-- No arc goes from the right part to the left part in `completeDirectedBipartiteGraph U W`. -/
@[simp]
theorem completeDirectedBipartiteGraph_adj_inr_inl (U W : Type*) (w : W) (u : U) :
    ¬ (completeDirectedBipartiteGraph U W).Adj (.inr w) (.inl u) := by
  simp [completeDirectedBipartiteGraph_adj]

/-- Right vertices have no internal arcs in `completeDirectedBipartiteGraph U W`. -/
@[simp]
theorem completeDirectedBipartiteGraph_adj_inr_inr (U W : Type*) (w₁ w₂ : W) :
    ¬ (completeDirectedBipartiteGraph U W).Adj (.inr w₁) (.inr w₂) := by
  simp [completeDirectedBipartiteGraph_adj]

/-- Adjacency in `completeDirectedBipartiteGraph U W` is unconditionally decidable. -/
instance instDecidableRelCompleteDirectedBipartiteGraphAdj (U W : Type*) :
    DecidableRel (completeDirectedBipartiteGraph U W).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x.isLeft = true ∧ y.isRight = true))

/-- The one-way complete directed bipartite graph `completeDirectedBipartiteGraph U W` is oriented
(asymmetric). -/
theorem isOriented_completeDirectedBipartiteGraph (U W : Type*) :
    (completeDirectedBipartiteGraph U W).IsOriented := by
  rw [isOriented_iff]
  rintro (u | w) (u' | w') h₁ h₂ <;> simp at h₁ h₂

/-- The one-way complete directed bipartite graph `completeDirectedBipartiteGraph U W` is
loopless. -/
theorem isLoopless_completeDirectedBipartiteGraph (U W : Type*) :
    (completeDirectedBipartiteGraph U W).IsLoopless :=
  (isOriented_completeDirectedBipartiteGraph U W).isLoopless

/-- The one-way complete directed bipartite graph `completeDirectedBipartiteGraph U W` is
acyclic. -/
theorem isAcyclic_completeDirectedBipartiteGraph (U W : Type*) :
    (completeDirectedBipartiteGraph U W).IsAcyclic := by
  rw [isAcyclic_iff]
  intro x hxx
  obtain ⟨y, hxy, hyx⟩ := TransGen.head'_iff.mp hxx
  rcases x with u | w
  · rcases y with u' | w'
    · exact completeDirectedBipartiteGraph_adj_inl_inl U W u u' hxy
    · have hsink : (completeDirectedBipartiteGraph U W).IsSink (.inr w') := by
        rw [isSink_iff]
        rintro (u'' | w'') <;> simp
      exact Sum.inl_ne_inr (hsink.eq_of_reflTransGen hyx)
  · rcases y with u' | w' <;> simp at hxy

/-- The union of `completeDirectedBipartiteGraph U W` with its converse recovers Mathlib's
bidirected `Digraph.completeBipartiteGraph U W`. -/
theorem completeDirectedBipartiteGraph_sup_reverse (U W : Type*) :
    completeDirectedBipartiteGraph U W ⊔ (completeDirectedBipartiteGraph U W).reverse =
      completeBipartiteGraph U W := by
  ext x y
  simp [completeDirectedBipartiteGraph_adj, and_comm]

/-- `completeDirectedBipartiteGraph U W` is a canonical orientation of
`_root_.completeBipartiteGraph U W`. -/
theorem isOrientationOf_completeDirectedBipartiteGraph (U W : Type*) :
    (completeDirectedBipartiteGraph U W).IsOrientationOf
      (_root_.completeBipartiteGraph U W) := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨isOriented_iff_inf_reverse_eq_bot.mp (isOriented_completeDirectedBipartiteGraph U W), ?_⟩
  ext x y
  simp [completeDirectedBipartiteGraph_adj, and_comm]

/-- Outdegree of a left vertex `Sum.inl u` in `completeDirectedBipartiteGraph U W` equals
`Fintype.card W`. -/
@[simp]
theorem outDegree_completeDirectedBipartiteGraph_inl {U W : Type*} [Fintype U] [Fintype W]
    (u : U) :
    (completeDirectedBipartiteGraph U W).outDegree (.inl u) = Fintype.card W := by
  rw [outDegree_eq_card_filter]
  have hset : ({y : U ⊕ W | (completeDirectedBipartiteGraph U W).Adj (.inl u) y} :
      Finset (U ⊕ W)) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (u' | w) <;> simp
  rw [hset, Finset.card_map, Finset.card_univ]

/-- Outdegree of a right vertex `Sum.inr w` in `completeDirectedBipartiteGraph U W` is `0`. -/
@[simp]
theorem outDegree_completeDirectedBipartiteGraph_inr {U W : Type*} [Fintype U] [Fintype W]
    (w : W) :
    (completeDirectedBipartiteGraph U W).outDegree (.inr w) = 0 := by
  rw [outDegree_eq_zero_iff]
  rintro (u | w') <;> simp

/-- Indegree of a left vertex `Sum.inl u` in `completeDirectedBipartiteGraph U W` is `0`. -/
@[simp]
theorem inDegree_completeDirectedBipartiteGraph_inl {U W : Type*} [Fintype U] [Fintype W]
    (u : U) :
    (completeDirectedBipartiteGraph U W).inDegree (.inl u) = 0 := by
  rw [inDegree_eq_zero_iff]
  rintro (u' | w) <;> simp

/-- Indegree of a right vertex `Sum.inr w` in `completeDirectedBipartiteGraph U W` equals
`Fintype.card U`. -/
@[simp]
theorem inDegree_completeDirectedBipartiteGraph_inr {U W : Type*} [Fintype U] [Fintype W]
    (w : W) :
    (completeDirectedBipartiteGraph U W).inDegree (.inr w) = Fintype.card U := by
  rw [inDegree_eq_card_filter]
  have hset : ({x : U ⊕ W | (completeDirectedBipartiteGraph U W).Adj x (.inr w)} :
      Finset (U ⊕ W)) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (u | w') <;> simp
  rw [hset, Finset.card_map, Finset.card_univ]

/-- Total arc count of `completeDirectedBipartiteGraph U W` on finite vertex parts equals
`Fintype.card U * Fintype.card W`. -/
@[simp]
theorem arcCount_completeDirectedBipartiteGraph (U W : Type*) [Fintype U] [Fintype W] :
    (completeDirectedBipartiteGraph U W).arcCount = Fintype.card U * Fintype.card W := by
  rw [← sum_outDegree_eq_arcCount, Fintype.sum_sum_type]
  simp

/-- Canonical digraph isomorphism between `(completeDirectedBipartiteGraph U W).reverse` and
`completeDirectedBipartiteGraph W U` obtained by swapping the two summands. -/
def completeDirectedBipartiteGraphReverseIso (U W : Type*) :
    (completeDirectedBipartiteGraph U W).reverse.Iso (completeDirectedBipartiteGraph W U) where
  toEquiv := Equiv.sumComm U W
  map_rel_iff' := by
    rintro (u | w) (u' | w') <;> simp

/-- Evaluation of `completeDirectedBipartiteGraphReverseIso U W` on a left vertex `Sum.inl u`. -/
@[simp, grind =]
theorem completeDirectedBipartiteGraphReverseIso_apply_inl (U W : Type*) (u : U) :
    completeDirectedBipartiteGraphReverseIso U W (.inl u) = .inr u := by rfl

/-- Evaluation of `completeDirectedBipartiteGraphReverseIso U W` on a right vertex `Sum.inr w`. -/
@[simp, grind =]
theorem completeDirectedBipartiteGraphReverseIso_apply_inr (U W : Type*) (w : W) :
    completeDirectedBipartiteGraphReverseIso U W (.inr w) = .inl w := by rfl

/-- Evaluation of `(completeDirectedBipartiteGraphReverseIso U W).symm` on `Sum.inl w`. -/
@[simp, grind =]
theorem completeDirectedBipartiteGraphReverseIso_symm_apply_inl (U W : Type*) (w : W) :
    (completeDirectedBipartiteGraphReverseIso U W).symm (.inl w) = .inr w := by rfl

/-- Evaluation of `(completeDirectedBipartiteGraphReverseIso U W).symm` on `Sum.inr u`. -/
@[simp, grind =]
theorem completeDirectedBipartiteGraphReverseIso_symm_apply_inr (U W : Type*) (u : U) :
    (completeDirectedBipartiteGraphReverseIso U W).symm (.inr u) = .inl u := by rfl

end CompleteDirectedBipartiteGraph

/-! ### 2. Copy Containment and Loopless Rectangle-Freeness -/

section CopyContainment

variable {V : Type*}

/-- A digraph `D` contains a copy of `completeDirectedBipartiteGraph (Fin r) (Fin s)` if and only if
there exist disjoint finite vertex subsets `A, B : Finset V` of cardinalities `#A = r` and `#B = s`
with every vertex of `A` having a directed arc to every vertex of `B`. -/
theorem containsCopy_completeDirectedBipartiteGraph_iff {D : Digraph V} {r s : ℕ} :
    (completeDirectedBipartiteGraph (Fin r) (Fin s)).ContainsCopy D ↔
      ∃ A B : Finset V, #A = r ∧ #B = s ∧ Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, D.Adj a b := by
  rw [containsCopy_iff]
  constructor
  · rintro ⟨f⟩
    let A : Finset V :=
      Finset.univ.map ⟨fun i : Fin r ↦ f (.inl i), f.injective.comp Sum.inl_injective⟩
    let B : Finset V :=
      Finset.univ.map ⟨fun j : Fin s ↦ f (.inr j), f.injective.comp Sum.inr_injective⟩
    refine ⟨A, B, by simp [A], by simp [B], ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hxA
      obtain ⟨j, -, hxj⟩ := Finset.mem_map.mp hxB
      exact Sum.inl_ne_inr (f.injective hxj.symm)
    · intro a ha b hb
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hb
      exact f.map_adj (by simp)
  · rintro ⟨A, B, hA, hB, hdisj, hadj⟩
    let eA : Fin r ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA])).symm
    let eB : Fin s ≃ B := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB])).symm
    let g : Fin r ⊕ Fin s → V
      | .inl i => (eA i).val
      | .inr j => (eB j).val
    refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
    · rintro (i | j) (i' | j') hxy
      · simp at hxy
      · exact hadj (eA i).val (eA i).property (eB j').val (eB j').property
      · simp at hxy
      · simp at hxy
    · rintro (i₁ | j₁) (i₂ | j₂) heq
      · exact congrArg Sum.inl (eA.injective (Subtype.ext heq))
      · exfalso
        change (eA i₁).val = (eB j₂).val at heq
        exact Finset.disjoint_left.mp hdisj (eA i₁).property (heq ▸ (eB j₂).property)
      · exfalso
        change (eB j₁).val = (eA i₂).val at heq
        exact Finset.disjoint_left.mp hdisj (heq ▸ (eA i₂).property) (eB j₁).property
      · exact congrArg Sum.inr (eB.injective (Subtype.ext heq))

/-- A digraph `D` is free of `completeDirectedBipartiteGraph (Fin r) (Fin s)` if and only if no
disjoint finite subsets `A, B : Finset V` of cardinalities `#A = r` and `#B = s` have all directed
arcs from `A` to `B` present in `D`. -/
theorem isFree_completeDirectedBipartiteGraph_iff {D : Digraph V} {r s : ℕ} :
    (completeDirectedBipartiteGraph (Fin r) (Fin s)).IsFree D ↔
      ∀ A B : Finset V, #A = r → #B = s → Disjoint A B → ¬ ∀ a ∈ A, ∀ b ∈ B, D.Adj a b := by
  rw [isFree_iff, containsCopy_completeDirectedBipartiteGraph_iff]
  push Not
  rfl

/-- In a loopless digraph `D`, any two finite vertex subsets `A, B : Finset V` with all arcs from
`A` to `B` present in `D` are automatically disjoint. -/
theorem IsLoopless.disjoint_of_forall_adj {D : Digraph V} (hD : D.IsLoopless) {A B : Finset V}
    (hadj : ∀ a ∈ A, ∀ b ∈ B, D.Adj a b) : Disjoint A B :=
  Finset.disjoint_left.mpr fun x hxA hxB ↦ hD.not_adj_self x (hadj x hxA x hxB)

/-- In a loopless digraph `D`, containment of a copy of
`completeDirectedBipartiteGraph (Fin r) (Fin s)` holds if and only if there exist finite subsets
`A, B : Finset V` (not assumed disjoint a priori) of sizes `#A = r` and `#B = s` with all directed
arcs from `A` to `B` present in `D`, unconditionally for all `r s : ℕ`. -/
theorem IsLoopless.containsCopy_completeDirectedBipartiteGraph_iff {D : Digraph V}
    (hD : D.IsLoopless) {r s : ℕ} :
    (completeDirectedBipartiteGraph (Fin r) (Fin s)).ContainsCopy D ↔
      ∃ A B : Finset V, #A = r ∧ #B = s ∧ ∀ a ∈ A, ∀ b ∈ B, D.Adj a b := by
  rw [Digraph.containsCopy_completeDirectedBipartiteGraph_iff]
  exact ⟨fun ⟨A, B, hA, hB, _, hadj⟩ ↦ ⟨A, B, hA, hB, hadj⟩,
    fun ⟨A, B, hA, hB, hadj⟩ ↦ ⟨A, B, hA, hB, hD.disjoint_of_forall_adj hadj, hadj⟩⟩

/-- In a loopless digraph `D`, freeness from `completeDirectedBipartiteGraph (Fin r) (Fin s)` holds
if and only if no finite subsets `A, B : Finset V` of sizes `#A = r` and `#B = s` satisfy
`∀ a ∈ A, ∀ b ∈ B, D.Adj a b`, unconditionally for all `r s : ℕ`. -/
theorem IsLoopless.isFree_completeDirectedBipartiteGraph_iff {D : Digraph V}
    (hD : D.IsLoopless) {r s : ℕ} :
    (completeDirectedBipartiteGraph (Fin r) (Fin s)).IsFree D ↔
      ∀ A B : Finset V, #A = r → #B = s → ¬ ∀ a ∈ A, ∀ b ∈ B, D.Adj a b := by
  rw [isFree_iff, hD.containsCopy_completeDirectedBipartiteGraph_iff]
  push Not
  rfl

end CopyContainment

/-! ### 3. Directed Star Counting and Asymmetric Kővári–Sós–Turán Bounds -/

section StarCountingAndKovariSosTuran

/-- **Directed in-star double-counting bound**: for any finite digraph `D` (self-loops permitted)
and any `r s : ℕ` (with truncated subtraction `s - 1 = 0` at `s = 0`, where `hfree` forces
`Fintype.card V < r` so both sides vanish), if no subsets `A, B : Finset V` with `#A = r` and
`#B = s` satisfy `∀ a ∈ A, ∀ b ∈ B, D.Adj a b`, then
`∑ v : V, (D.inDegree v).choose r ≤ (s - 1) * (Fintype.card V).choose r`. -/
theorem sum_choose_inDegree_le_of_forall_finset_not_adj {V : Type*} [Fintype V]
    {D : Digraph V} {r s : ℕ}
    (hfree : ∀ A B : Finset V, #A = r → #B = s → ¬ ∀ a ∈ A, ∀ b ∈ B, D.Adj a b) :
    ∑ v : V, (D.inDegree v).choose r ≤ (s - 1) * (Fintype.card V).choose r := by
  classical
  have hcount :
      ∑ v : V, (D.inDegree v).choose r =
        ∑ A ∈ (Finset.univ : Finset V).powersetCard r,
          #(Finset.univ.filter fun v : V ↦ ∀ a ∈ A, D.Adj a v) := by
    have hrhs :
        ∑ A ∈ (Finset.univ : Finset V).powersetCard r,
            #(Finset.univ.filter fun v : V ↦ ∀ a ∈ A, D.Adj a v) =
          ∑ v : V,
            #(((Finset.univ : Finset V).powersetCard r).filter
              fun A ↦ ∀ a ∈ A, D.Adj a v) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hfilt :
        ((Finset.univ : Finset V).powersetCard r).filter (fun A ↦ ∀ a ∈ A, D.Adj a v) =
          (Finset.univ.filter fun a : V ↦ D.Adj a v).powersetCard r := by
      ext A
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      rw [subset_iff]
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hcard, hadj⟩ ↦ ⟨hadj, hcard⟩, fun ⟨hadj, hcard⟩ ↦ ⟨hcard, hadj⟩⟩
    rw [hfilt, Finset.card_powersetCard, inDegree_eq_card_filter]
  rw [hcount]
  have hterm : ∀ A ∈ (Finset.univ : Finset V).powersetCard r,
      #(Finset.univ.filter fun v : V ↦ ∀ a ∈ A, D.Adj a v) ≤ s - 1 := by
    intro A hA
    by_contra hlt
    have hge : s ≤ #(Finset.univ.filter fun v : V ↦ ∀ a ∈ A, D.Adj a v) := by omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hge
    exact hfree A B (mem_powersetCard.mp hA).2 hBcard
      fun a ha b hb ↦ (mem_filter.mp (hBsub hb)).2 a ha
  calc
    ∑ A ∈ (Finset.univ : Finset V).powersetCard r,
        #(Finset.univ.filter fun v : V ↦ ∀ a ∈ A, D.Adj a v)
      ≤ ∑ _A ∈ (Finset.univ : Finset V).powersetCard r, (s - 1) := Finset.sum_le_sum hterm
    _ = (s - 1) * (Fintype.card V).choose r := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, mul_comm]

/-- **Directed out-star double-counting bound**: for any finite digraph `D` (self-loops permitted)
and any `r s : ℕ`, if no subsets `A, B : Finset V` with `#A = r` and `#B = s` satisfy
`∀ a ∈ A, ∀ b ∈ B, D.Adj a b`, then
`∑ v : V, (D.outDegree v).choose s ≤ (r - 1) * (Fintype.card V).choose s`. -/
theorem sum_choose_outDegree_le_of_forall_finset_not_adj {V : Type*} [Fintype V]
    {D : Digraph V} {r s : ℕ}
    (hfree : ∀ A B : Finset V, #A = r → #B = s → ¬ ∀ a ∈ A, ∀ b ∈ B, D.Adj a b) :
    ∑ v : V, (D.outDegree v).choose s ≤ (r - 1) * (Fintype.card V).choose s := by
  have hrev : ∀ B A : Finset V, #B = s → #A = r → ¬ ∀ b ∈ B, ∀ a ∈ A, D.reverse.Adj b a :=
    fun B A hB hA hadj ↦ hfree A B hA hB fun a ha b hb ↦ hadj b hb a ha
  simpa only [inDegree_reverse] using sum_choose_inDegree_le_of_forall_finset_not_adj hrev

private lemma nat_pow_sub_pred_le_factorial_mul_choose {r : ℕ} (hr : 1 ≤ r) (d : ℕ) :
    (d - (r - 1)) ^ r ≤ r.factorial * d.choose r := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc
    (d - (r - 1)) ^ r = ∏ _i ∈ Finset.range r, (d - (r - 1)) := by simp
    _ ≤ ∏ i ∈ Finset.range r, (d - i) :=
      Finset.prod_le_prod fun i hi ↦ by
        have := Finset.mem_range.mp hi
        omega

private lemma rpow_digraph_kst_algebra {r : ℕ} (hr : 1 ≤ r) {a t X : ℝ}
    (ha : 0 ≤ a) (ht : 0 < t) (hX : 0 ≤ X)
    (hpow : t * X ^ r ≤ a * t ^ r) :
    t * X ≤ a ^ ((1 : ℝ) / (r : ℝ)) * t ^ (2 - (1 : ℝ) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hXr_le : X ^ r ≤ a * t ^ r * t⁻¹ := by
    calc
      X ^ r = t⁻¹ * (t * X ^ r) := by field_simp
      _ ≤ t⁻¹ * (a * t ^ r) := by gcongr
      _ = a * t ^ r * t⁻¹ := by ring
  have hroot : (X ^ r) ^ ((1 : ℝ) / (r : ℝ)) ≤ (a * t ^ r * t⁻¹) ^ ((1 : ℝ) / (r : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hX r) hXr_le (by positivity)
  have hlhs : (X ^ r) ^ ((1 : ℝ) / (r : ℝ)) = X := by
    rw [← Real.rpow_natCast X r, ← Real.rpow_mul hX, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  have hrhs :
      (a * t ^ r * t⁻¹) ^ ((1 : ℝ) / (r : ℝ)) =
        a ^ ((1 : ℝ) / (r : ℝ)) * t * t ^ (-((1 : ℝ) / (r : ℝ))) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow ha (by positivity),
      ← Real.rpow_natCast t r, ← Real.rpow_mul ht.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one,
      Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  rw [hlhs, hrhs] at hroot
  have htpow : t * (t * t ^ (-((1 : ℝ) / (r : ℝ)))) = t ^ (2 - (1 : ℝ) / (r : ℝ)) := by
    rw [← mul_assoc, ← sq, ← Real.rpow_two, ← Real.rpow_add ht, ← sub_eq_add_neg]
  calc
    t * X ≤ t * (a ^ ((1 : ℝ) / (r : ℝ)) * t * t ^ (-((1 : ℝ) / (r : ℝ)))) :=
      mul_le_mul_of_nonneg_left hroot ht.le
    _ = a ^ ((1 : ℝ) / (r : ℝ)) * (t * (t * t ^ (-((1 : ℝ) / (r : ℝ))))) := by ring
    _ = a ^ ((1 : ℝ) / (r : ℝ)) * t ^ (2 - (1 : ℝ) / (r : ℝ)) := by rw [htpow]

/-- **Directed Zarankiewicz upper bound** (self-loops permitted): for any finite digraph `D`, any
`1 ≤ r`, `1 ≤ s`, and `hfree` excluding `r × s` directed rectangles `∀ a ∈ A, ∀ b ∈ B, D.Adj a b`,
`D.arcCount ≤ (s - 1)^(1 / r) * |V|^(2 - 1 / r) + (r - 1) * |V|`. -/
theorem arcCount_le_of_forall_finset_not_adj {V : Type*} [Fintype V] {D : Digraph V} {r s : ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hfree : ∀ A B : Finset V, #A = r → #B = s → ¬ ∀ a ∈ A, ∀ b ∈ B, D.Adj a b) :
    (D.arcCount : ℝ) ≤
      ((s : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) +
        ((r : ℝ) - 1) * (Fintype.card V : ℝ) := by
  have hr_sub_nonneg : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    linarith
  have hs_sub_nonneg : (0 : ℝ) ≤ (s : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    linarith
  by_cases hn : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have hexp_pos : (0 : ℝ) < 2 - (1 : ℝ) / (r : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      have hdiv : (1 : ℝ) / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1 (by positivity)
      linarith
    have he0 : D.arcCount = 0 := by
      rw [← sum_inDegree_eq_arcCount]
      simp
    rw [he0, hn, Nat.cast_zero, Real.zero_rpow hexp_pos.ne']
    positivity
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
    by_cases hsmall : (D.arcCount : ℝ) ≤ ((r : ℝ) - 1) * (Fintype.card V : ℝ)
    · have hterm_nonneg :
          0 ≤ ((s : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)) *
            (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) := by
        positivity
      linarith
    · push Not at hsmall
      set n : ℕ := Fintype.card V
      set X : ℝ := ((D.arcCount : ℝ) - ((r : ℝ) - 1) * (n : ℝ)) / (n : ℝ)
      have hX_nonneg : 0 ≤ X := div_nonneg (by linarith) hn_pos.le
      let g : V → ℝ := fun v ↦ ((D.inDegree v - (r - 1) : ℕ) : ℝ)
      have hdeg_le : ∀ v : V, (D.inDegree v : ℝ) ≤ g v + ((r : ℝ) - 1) := fun v ↦ by
        have hnat : D.inDegree v ≤ (D.inDegree v - (r - 1)) + (r - 1) := by omega
        have hcast : (D.inDegree v : ℝ) ≤
            ((D.inDegree v - (r - 1) : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rwa [Nat.cast_sub hr, Nat.cast_one] at hcast
      have hsum_deg : ∑ v : V, (D.inDegree v : ℝ) = (D.arcCount : ℝ) := by
        exact_mod_cast D.sum_inDegree_eq_arcCount
      have hsum_le : (D.arcCount : ℝ) ≤ (∑ v : V, g v) + (n : ℝ) * ((r : ℝ) - 1) := by
        rw [← hsum_deg]
        calc
          ∑ v : V, (D.inDegree v : ℝ)
            ≤ ∑ v : V, (g v + ((r : ℝ) - 1)) := Finset.sum_le_sum fun v _ ↦ hdeg_le v
          _ = (∑ v : V, g v) + (n : ℝ) * ((r : ℝ) - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hnX : (n : ℝ) * X = (D.arcCount : ℝ) - ((r : ℝ) - 1) * (n : ℝ) :=
        mul_div_cancel₀ _ hn_ne
      have hX_le_mean : X ≤ ∑ v : V, (n : ℝ)⁻¹ * g v := by
        rw [← Finset.mul_sum]
        have hle : (n : ℝ) * X ≤ ∑ v : V, g v := by linarith
        calc
          X = (n : ℝ)⁻¹ * ((n : ℝ) * X) := by field_simp
          _ ≤ (n : ℝ)⁻¹ * ∑ v : V, g v := by gcongr
      have hjensen :
          (∑ v : V, (n : ℝ)⁻¹ * g v) ^ r ≤ ∑ v : V, (n : ℝ)⁻¹ * (g v) ^ r :=
        Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ ↦ (n : ℝ)⁻¹) g
          (fun _ _ ↦ by positivity)
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_ne])
          (fun _ _ ↦ Nat.cast_nonneg _) r
      have hnXr : (n : ℝ) * X ^ r ≤ ∑ v : V, (g v) ^ r := by
        have hpow : X ^ r ≤ (n : ℝ)⁻¹ * ∑ v : V, (g v) ^ r := by
          rw [Finset.mul_sum]
          exact (pow_le_pow_left₀ hX_nonneg hX_le_mean r).trans hjensen
        calc
          (n : ℝ) * X ^ r ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ v : V, (g v) ^ r) := by gcongr
          _ = ∑ v : V, (g v) ^ r := by field_simp
      have hstar : ∑ v : V, (g v) ^ r ≤ ((s : ℝ) - 1) * (n : ℝ) ^ r := by
        have hterm : ∀ v : V, (g v) ^ r ≤
            (r.factorial : ℝ) * ((D.inDegree v).choose r : ℝ) := fun v ↦ by
          dsimp only [g]
          exact_mod_cast nat_pow_sub_pred_le_factorial_mul_choose hr (D.inDegree v)
        have hchoose :
            ∑ v : V, ((D.inDegree v).choose r : ℝ) ≤
              ((s : ℝ) - 1) * (n.choose r : ℝ) := by
          have hcast : (∑ v : V, ((D.inDegree v).choose r : ℝ)) ≤
              ((s - 1 : ℕ) : ℝ) * (n.choose r : ℝ) := by
            exact_mod_cast sum_choose_inDegree_le_of_forall_finset_not_adj hfree
          rwa [Nat.cast_sub hs, Nat.cast_one] at hcast
        have hdesc : (r.factorial : ℝ) * (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
          have hnat : r.factorial * n.choose r ≤ n ^ r := by
            rw [← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow n r
          exact_mod_cast hnat
        calc
          ∑ v : V, (g v) ^ r
            ≤ ∑ v : V, (r.factorial : ℝ) * ((D.inDegree v).choose r : ℝ) :=
              Finset.sum_le_sum fun v _ ↦ hterm v
          _ = (r.factorial : ℝ) * ∑ v : V, ((D.inDegree v).choose r : ℝ) :=
              (Finset.mul_sum ..).symm
          _ ≤ (r.factorial : ℝ) * (((s : ℝ) - 1) * (n.choose r : ℝ)) := by gcongr
          _ = ((s : ℝ) - 1) * ((r.factorial : ℝ) * (n.choose r : ℝ)) := by ring
          _ ≤ ((s : ℝ) - 1) * (n : ℝ) ^ r := by gcongr
      have hmul := rpow_digraph_kst_algebra hr hs_sub_nonneg hn_pos hX_nonneg (hnXr.trans hstar)
      linarith

/-- **Converse-dual directed Zarankiewicz upper bound** (self-loops permitted): under the same
forbidden `r × s` rectangle hypothesis as `arcCount_le_of_forall_finset_not_adj`,
`D.arcCount ≤ (r - 1)^(1 / s) * |V|^(2 - 1 / s) + (s - 1) * |V|`. -/
theorem arcCount_le_swap_of_forall_finset_not_adj {V : Type*} [Fintype V] {D : Digraph V}
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hfree : ∀ A B : Finset V, #A = r → #B = s → ¬ ∀ a ∈ A, ∀ b ∈ B, D.Adj a b) :
    (D.arcCount : ℝ) ≤
      ((r : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) +
        ((s : ℝ) - 1) * (Fintype.card V : ℝ) := by
  have hrev : ∀ B A : Finset V, #B = s → #A = r → ¬ ∀ b ∈ B, ∀ a ∈ A, D.reverse.Adj b a :=
    fun B A hB hA hadj ↦ hfree A B hA hB fun a ha b hb ↦ hadj b hb a ha
  simpa only [arcCount_reverse] using arcCount_le_of_forall_finset_not_adj hs hr hrev

/-- **Directed Kővári–Sós–Turán theorem**: for any `1 ≤ r`, `1 ≤ s`, and any finite loopless
digraph `D` containing no copy of `completeDirectedBipartiteGraph (Fin r) (Fin s)`,
`D.arcCount ≤ (s - 1)^(1 / r) * |V|^(2 - 1 / r) + (r - 1) * |V|`. -/
theorem arcCount_le_of_isLoopless_of_isFree_completeDirectedBipartiteGraph {V : Type*} [Fintype V]
    {D : Digraph V} {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hD : D.IsLoopless)
    (hfree : (completeDirectedBipartiteGraph (Fin r) (Fin s)).IsFree D) :
    (D.arcCount : ℝ) ≤
      ((s : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)) * (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (r : ℝ)) +
        ((r : ℝ) - 1) * (Fintype.card V : ℝ) :=
  arcCount_le_of_forall_finset_not_adj hr hs
    (hD.isFree_completeDirectedBipartiteGraph_iff.mp hfree)

/-- **Dual directed Kővári–Sós–Turán theorem**: for any `1 ≤ r`, `1 ≤ s`, and any finite loopless
digraph `D` containing no copy of `completeDirectedBipartiteGraph (Fin r) (Fin s)`,
`D.arcCount ≤ (r - 1)^(1 / s) * |V|^(2 - 1 / s) + (s - 1) * |V|`. -/
theorem arcCount_le_swap_of_isLoopless_of_isFree_completeDirectedBipartiteGraph {V : Type*}
    [Fintype V] {D : Digraph V} {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hD : D.IsLoopless)
    (hfree : (completeDirectedBipartiteGraph (Fin r) (Fin s)).IsFree D) :
    (D.arcCount : ℝ) ≤
      ((r : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (Fintype.card V : ℝ) ^ (2 - (1 : ℝ) / (s : ℝ)) +
        ((s : ℝ) - 1) * (Fintype.card V : ℝ) := by
  have hfree_rev : (completeDirectedBipartiteGraph (Fin s) (Fin r)).IsFree D.reverse := by
    rw [isFree_iff]
    intro hcont
    have hcont' : (completeDirectedBipartiteGraph (Fin r) (Fin s)).reverse.ContainsCopy D.reverse :=
      (completeDirectedBipartiteGraphReverseIso (Fin r) (Fin s)).containsCopy_iff_left.mpr hcont
    exact isFree_iff.mp hfree (containsCopy_reverse_iff.mp hcont')
  simpa only [arcCount_reverse] using
    arcCount_le_of_isLoopless_of_isFree_completeDirectedBipartiteGraph hs hr
      (isLoopless_reverse_iff.mpr hD) hfree_rev

end StarCountingAndKovariSosTuran

/-! ### 4. Specializations and Sharpness Benchmarks -/

section SpecializationsAndSharpness

/-- Exact natural-number `r = 1` specialization: every finite loopless digraph `D` free of
`completeDirectedBipartiteGraph (Fin 1) (Fin s)` satisfies
`D.arcCount ≤ (s - 1) * Fintype.card V` (including `s = 0`, where `V` must be empty). -/
theorem arcCount_le_of_isLoopless_of_isFree_one {V : Type*} [Fintype V] {D : Digraph V} {s : ℕ}
    (hD : D.IsLoopless)
    (hfree : (completeDirectedBipartiteGraph (Fin 1) (Fin s)).IsFree D) :
    D.arcCount ≤ (s - 1) * Fintype.card V := by
  have hstar := sum_choose_inDegree_le_of_forall_finset_not_adj
    (hD.isFree_completeDirectedBipartiteGraph_iff.mp hfree)
  simpa only [Nat.choose_one_right, sum_inDegree_eq_arcCount] using hstar

/-- Exact natural-number `s = 1` specialization: every finite loopless digraph `D` free of
`completeDirectedBipartiteGraph (Fin r) (Fin 1)` satisfies
`D.arcCount ≤ (r - 1) * Fintype.card V` (including `r = 0`, where `V` must be empty). -/
theorem arcCount_le_of_isLoopless_of_isFree_right_one {V : Type*} [Fintype V] {D : Digraph V}
    {r : ℕ} (hD : D.IsLoopless)
    (hfree : (completeDirectedBipartiteGraph (Fin r) (Fin 1)).IsFree D) :
    D.arcCount ≤ (r - 1) * Fintype.card V := by
  have hfree_rev : (completeDirectedBipartiteGraph (Fin 1) (Fin r)).IsFree D.reverse := by
    rw [isFree_iff]
    intro hcont
    have hcont' : (completeDirectedBipartiteGraph (Fin r) (Fin 1)).reverse.ContainsCopy D.reverse :=
      (completeDirectedBipartiteGraphReverseIso (Fin r) (Fin 1)).containsCopy_iff_left.mpr hcont
    exact isFree_iff.mp hfree (containsCopy_reverse_iff.mp hcont')
  simpa only [arcCount_reverse] using
    arcCount_le_of_isLoopless_of_isFree_one (isLoopless_reverse_iff.mpr hD) hfree_rev

/-- **Sharpness of `IsLoopless`**: the complete looped digraph `⊤ : Digraph (Fin 2)` is not
loopless, is free of `completeDirectedBipartiteGraph (Fin 1) (Fin 2)` (since `1 + 2 = 3 > 2`), and
has `arcCount = 4 > 2 = (2 - 1)^(1 / 1) * 2^(2 - 1 / 1) + (1 - 1) * 2`, refuting the loopless
directed Kővári–Sós–Turán inequality when `D.IsLoopless` is dropped. -/
theorem exists_not_isLoopless_isFree_arcCount_gt :
    ∃ D : Digraph (Fin 2), ¬ D.IsLoopless ∧
      (completeDirectedBipartiteGraph (Fin 1) (Fin 2)).IsFree D ∧
      (((2 : ℝ) - 1) ^ ((1 : ℝ) / (1 : ℝ)) *
          (Fintype.card (Fin 2) : ℝ) ^ (2 - (1 : ℝ) / (1 : ℝ)) +
        ((1 : ℝ) - 1) * (Fintype.card (Fin 2) : ℝ)) < (D.arcCount : ℝ) := by
  refine ⟨⊤, ?_, ?_, ?_⟩
  · rw [isLoopless_iff]
    intro h
    exact h 0 trivial
  · rw [isFree_iff, containsCopy_iff]
    rintro ⟨f⟩
    have hcard := f.card_le
    simp at hcard
  · norm_num [arcCount_top]

/-- **Nontrivial loopless extremal attainment on `Fin 3`**: the complete loopless digraph
`(⊤ : Digraph (Fin 3)).loopless` is loopless, is free of
`completeDirectedBipartiteGraph (Fin 1) (Fin 3)` (since `1 + 3 = 4 > 3`), and attains
`arcCount = 6`, matching both `(3 - 1) * Fintype.card (Fin 3)` and the real Kővári–Sós–Turán upper
bound with equality. -/
theorem exists_fin_three_isLoopless_isFree_arcCount_eq :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧
      (completeDirectedBipartiteGraph (Fin 1) (Fin 3)).IsFree D ∧
      D.arcCount = (3 - 1) * Fintype.card (Fin 3) ∧
      (D.arcCount : ℝ) =
        ((3 : ℝ) - 1) ^ ((1 : ℝ) / (1 : ℝ)) *
            (Fintype.card (Fin 3) : ℝ) ^ (2 - (1 : ℝ) / (1 : ℝ)) +
          ((1 : ℝ) - 1) * (Fintype.card (Fin 3) : ℝ) := by
  let D : Digraph (Fin 3) := (⊤ : Digraph (Fin 3)).loopless
  have hcardD : D.arcCount = 6 := by
    let _ : DecidableRel D.Adj := fun u v ↦ decidable_of_iff (u ≠ v) (by simp [D])
    rw [arcCount_eq_card_filter]
    decide
  refine ⟨D, isLoopless_loopless ⊤, ?_, ?_, ?_⟩
  · rw [isFree_iff, containsCopy_iff]
    rintro ⟨f⟩
    have hcard := f.card_le
    simp at hcard
  · rw [hcardD]
    simp
  · rw [hcardD]
    norm_num

end SpecializationsAndSharpness

end Digraph
