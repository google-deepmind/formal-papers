module

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Single-Arc Reversal, Finite Degree Calculus, and Extremal Orientations

This module develops the theory of single-arc reversal on directed graphs (`Digraph V`) and
establishes finiteness and existence of extremal orientations for simple graphs on finite vertex
types, building on `PaperLib.Combinatorics.Digraph.Basic`:

1. **Single-arc reversal (`Digraph.reverseArc`)**:
   the involutive operator `D.reverseArc u v` reversing the unordered vertex pair `{u, v}` (swapping
   the presence of `(u, v)` and `(v, u)` while fixing every other ordered pair), with decidable
   adjacency transfer, symmetry in `(u, v)`, self-loop invariance, commutation with global converse
   `Digraph.reverse`, preservation of `Digraph.toSimpleGraphInclusive`, `Digraph.IsLoopless`,
   `Digraph.IsOriented`, and `Digraph.IsOrientationOf`, and functoriality under `Digraph.Iso`.
2. **Finite degree calculus and orientation bounds**:
   exact outdegree and indegree update laws under reversing an asymmetric arc `(u, v)` (where
   `D.Adj u v` and `¬ D.Adj v u`), unconditional arc-count invariance `Digraph.arcCount_reverseArc`
   for arbitrary (possibly looped or bidirected) digraphs, and orientation degree bounds against
   `SimpleGraph.degree` and `SimpleGraph.maxDegree`.
3. **Finiteness and extremal orientations (`SimpleGraph.finite_orientations`,
   `SimpleGraph.exists_min_orientation`)**:
   every simple graph on a finite vertex type has finitely many digraph orientations and therefore
   attains the minimum of any linearly ordered objective `Φ : Digraph V → α` over its orientations.
4. **Concrete witnesses on `Fin 2` and `Fin 3`**:
   explicit arc reversals on orientations of `⊤ : SimpleGraph (Fin 2)` and
   `⊤ : SimpleGraph (Fin 3)`, verifying nontriviality, exact outdegree shifts (transforming the
   transitive tournament degree sequence `(2, 1, 0)` into `(1, 1, 1)`), and orientation
   preservation.

## Main declarations

- `Digraph.reverseArc`, `Digraph.instDecidableRelReverseArcAdj`, `Digraph.reverseArc_adj`,
  `Digraph.reverseArc_symm`, `Digraph.reverseArc_self`, `Digraph.reverseArc_reverseArc`,
  `Digraph.reverse_reverseArc`, `Digraph.toSimpleGraphInclusive_reverseArc`,
  `Digraph.isLoopless_reverseArc_iff`, `Digraph.isOriented_reverseArc_iff`,
  `Digraph.isOrientationOf_reverseArc_iff`, `Digraph.Iso.reverseArc`
- `Digraph.outDegree_reverseArc_left_add_one`, `Digraph.outDegree_reverseArc_left`,
  `Digraph.outDegree_reverseArc_right`, `Digraph.outDegree_reverseArc_of_ne`,
  `Digraph.inDegree_reverseArc_left`, `Digraph.inDegree_reverseArc_right_add_one`,
  `Digraph.inDegree_reverseArc_right`, `Digraph.inDegree_reverseArc_of_ne`,
  `Digraph.arcCount_reverseArc`
- `Digraph.outDegree_pos_of_adj`, `Digraph.inDegree_pos_of_adj`,
  `Digraph.IsOrientationOf.outDegree_le_degree`, `Digraph.IsOrientationOf.inDegree_le_degree`,
  `Digraph.IsOrientationOf.outDegree_le_maxDegree`, `Digraph.IsOrientationOf.inDegree_le_maxDegree`,
  `Digraph.IsOrientationOf.outDegree_reverseArc_left_add_one`,
  `Digraph.IsOrientationOf.outDegree_reverseArc_right`
- `SimpleGraph.finite_orientations`, `SimpleGraph.exists_min_orientation`
- `Digraph.exists_fin_two_reverseArc_witness`, `Digraph.exists_fin_three_reverseArc_witness`

## References

* Pierre Charbit, Stéphan Thomassé, *Dichromatic Number and Cycle Inversions*, arXiv:2401.15130
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph
section ReverseArc
variable {V : Type*}

/-- Single-arc reversal `D.reverseArc u v` of a digraph `D` on `V`, swapping the adjacency status
of the ordered pairs `(u, v)` and `(v, u)` while leaving all other ordered pairs unchanged. -/
def reverseArc (D : Digraph V) (u v : V) : Digraph V where
  Adj x y :=
    (((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ D.Adj y x) ∨
      (¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ D.Adj x y)

/-- Decidability of adjacency in `D.reverseArc u v` when `V` has decidable equality and `D.Adj` is
decidable. -/
instance instDecidableRelReverseArcAdj [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (u v : V) : DecidableRel (D.reverseArc u v).Adj := fun x y ↦
  inferInstanceAs (Decidable
    ((((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ D.Adj y x) ∨
      (¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ D.Adj x y)))

/-- Definitional unfolding of `Digraph.reverseArc`. -/
lemma reverseArc_def (D : Digraph V) (u v : V) :
    D.reverseArc u v =
      ⟨fun x y ↦
        (((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ D.Adj y x) ∨
          (¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ D.Adj x y)⟩ := rfl

/-- Adjacency characterization for single-arc reversal `D.reverseArc u v`. -/
@[simp, grind =] theorem reverseArc_adj (D : Digraph V) (u v x y : V) :
    (D.reverseArc u v).Adj x y ↔
      (((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ D.Adj y x) ∨
        (¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ D.Adj x y) := .rfl

-- `@[simp]` omitted: subsumed by `reverseArc_adj` (`simpNF`).
/-- At `(u, v)`, adjacency in `D.reverseArc u v` holds if and only if `D.Adj v u`. -/
theorem reverseArc_adj_left_right (D : Digraph V) (u v : V) :
    (D.reverseArc u v).Adj u v ↔ D.Adj v u := by
  simp

-- `@[simp]` omitted: subsumed by `reverseArc_adj` (`simpNF`).
/-- At `(v, u)`, adjacency in `D.reverseArc u v` holds if and only if `D.Adj u v`. -/
theorem reverseArc_adj_right_left (D : Digraph V) (u v : V) :
    (D.reverseArc u v).Adj v u ↔ D.Adj u v := by
  simp

/-- Away from `(u, v)` and `(v, u)`, adjacency in `D.reverseArc u v` agrees with `D`. -/
theorem reverseArc_adj_of_ne {D : Digraph V} {u v x y : V}
    (h₁ : ¬ (x = u ∧ y = v)) (h₂ : ¬ (x = v ∧ y = u)) :
    (D.reverseArc u v).Adj x y ↔ D.Adj x y := by
  simp [h₁, h₂]

private lemma reverseArc_adj_self (D : Digraph V) (u v x : V) :
    (D.reverseArc u v).Adj x x ↔ D.Adj x x := by
  by_cases h : (x = u ∧ x = v) ∨ (x = v ∧ x = u) <;> simp [h]

/-- Single-arc reversal is symmetric in its two endpoint arguments. -/
theorem reverseArc_symm (D : Digraph V) (u v : V) : D.reverseArc v u = D.reverseArc u v := by
  ext x y
  simp only [reverseArc_adj, or_comm]

/-- Reversing the degenerate pair `(u, u)` leaves every digraph unchanged. -/
@[simp] theorem reverseArc_self (D : Digraph V) (u : V) : D.reverseArc u u = D := by
  ext x y
  by_cases h : x = u ∧ y = u
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h]

/-- Reversing the same unordered pair `{u, v}` twice recovers the original digraph. -/
@[simp] theorem reverseArc_reverseArc (D : Digraph V) (u v : V) :
    (D.reverseArc u v).reverseArc u v = D := by
  ext x y
  by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp [h, h']
  · simp [h]

/-- Single-arc reversal at `(u, v)` is an involution on `Digraph V`. -/
theorem reverseArc_involutive (u v : V) : Involutive (fun D : Digraph V ↦ D.reverseArc u v) :=
  fun D ↦ D.reverseArc_reverseArc u v

/-- Single-arc reversal at `(u, v)` is injective on `Digraph V`. -/
theorem reverseArc_injective (u v : V) : Injective (fun D : Digraph V ↦ D.reverseArc u v) :=
  (reverseArc_involutive u v).injective

/-- Single-arc reversal commutes with global converse `Digraph.reverse`. -/
@[simp] theorem reverse_reverseArc (D : Digraph V) (u v : V) :
    (D.reverseArc u v).reverse = D.reverse.reverseArc u v := by
  ext x y
  by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp [h, h']
  · have h' : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by
      intro h'; apply h; rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp [h, h']

/-- Single-arc reversal preserves the inclusive underlying simple graph. -/
@[simp] theorem toSimpleGraphInclusive_reverseArc (D : Digraph V) (u v : V) :
    (D.reverseArc u v).toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
  ext x y
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp [h, h', or_comm]
  · have h' : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by
      intro h'; apply h; rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp [h, h']

/-- Single-arc reversal preserves and reflects looplessness. -/
@[simp] theorem isLoopless_reverseArc_iff {D : Digraph V} {u v : V} :
    (D.reverseArc u v).IsLoopless ↔ D.IsLoopless := by
  simp only [isLoopless_iff, reverseArc_adj_self]

/-- Reversing an arc in a loopless digraph yields a loopless digraph. -/
theorem IsLoopless.reverseArc {D : Digraph V} (h : D.IsLoopless) (u v : V) :
    (D.reverseArc u v).IsLoopless :=
  isLoopless_reverseArc_iff.mpr h

/-- Single-arc reversal preserves and reflects asymmetry (`IsOriented`). -/
@[simp] theorem isOriented_reverseArc_iff {D : Digraph V} {u v : V} :
    (D.reverseArc u v).IsOriented ↔ D.IsOriented := by
  have forward : ∀ E : Digraph V, E.IsOriented → (E.reverseArc u v).IsOriented := by
    intro E hE x y hxy hyx
    by_cases h : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · have h' : (y = u ∧ x = v) ∨ (y = v ∧ x = u) := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      simp only [reverseArc_adj, h, h', true_and, not_true_eq_false, false_and, or_false] at hxy hyx
      exact hE hyx hxy
    · have h' : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := by
        intro h'; apply h; rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      simp only [reverseArc_adj, h, h', false_and, not_false_eq_true, true_and, false_or] at hxy hyx
      exact hE hxy hyx
  exact ⟨fun h ↦ by simpa using forward (D.reverseArc u v) h, forward D⟩

/-- Reversing an arc in an oriented digraph yields an oriented digraph. -/
theorem IsOriented.reverseArc {D : Digraph V} (h : D.IsOriented) (u v : V) :
    (D.reverseArc u v).IsOriented :=
  isOriented_reverseArc_iff.mpr h

/-- Single-arc reversal preserves and reflects being an orientation of a simple graph `G`. -/
@[simp] theorem isOrientationOf_reverseArc_iff {D : Digraph V} {G : SimpleGraph V} {u v : V} :
    (D.reverseArc u v).IsOrientationOf G ↔ D.IsOrientationOf G := by
  simp [isOrientationOf_iff]

/-- Reversing an arc in an orientation of `G` produces another orientation of `G`. -/
theorem IsOrientationOf.reverseArc {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) (u v : V) : (D.reverseArc u v).IsOrientationOf G :=
  isOrientationOf_reverseArc_iff.mpr h

/-- A digraph isomorphism `φ : D.Iso E` induces an isomorphism between `D.reverseArc u v` and
`E.reverseArc (φ u) (φ v)`. -/
def Iso.reverseArc {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (u v : V) :
    (D.reverseArc u v).Iso (E.reverseArc (φ u) (φ v)) where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro x y
    change (E.reverseArc (φ u) (φ v)).Adj (φ x) (φ y) ↔ (D.reverseArc u v).Adj x y
    simp only [reverseArc_adj, φ.injective.eq_iff, φ.map_rel_iff]

/-- The forward map of `φ.reverseArc u v` agrees with `φ` on vertices. -/
@[simp] theorem Iso.reverseArc_apply {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (u v x : V) : Iso.reverseArc φ u v x = φ x := rfl

/-- The inverse map of `φ.reverseArc u v` agrees with `φ.symm` on vertices. -/
@[simp] theorem Iso.reverseArc_symm_apply {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (u v : V) (w : W) : (Iso.reverseArc φ u v).symm w = φ.symm w := rfl

end ReverseArc

section FiniteDegrees
variable {V : Type*} [Fintype V]

/-- Reversing an asymmetric arc `(u, v)` decreases the outdegree of `u` by `1` (additive form). -/
theorem outDegree_reverseArc_left_add_one {D : Digraph V} {u v : V}
    (huv : D.Adj u v) (hvu : ¬ D.Adj v u) :
    (D.reverseArc u v).outDegree u + 1 = D.outDegree u := by
  have hne : u ≠ v := fun h ↦ hvu (h ▸ huv)
  rw [outDegree_def, outDegree_def]
  have hv_not : v ∉ (D.reverseArc u v).outNeighborSet u := by
    simpa [mem_outNeighborSet_iff] using hvu
  have hins : insert v ((D.reverseArc u v).outNeighborSet u) = D.outNeighborSet u := by
    ext w
    simp only [Set.mem_insert_iff, mem_outNeighborSet_iff]
    by_cases hwv : w = v
    · subst hwv; simp [huv]
    · simp [hwv, hne]
  rw [← hins, Set.ncard_insert_of_notMem hv_not (Set.toFinite _)]

/-- Reversing an asymmetric arc `(u, v)` decreases the outdegree of `u` by `1`. -/
theorem outDegree_reverseArc_left {D : Digraph V} {u v : V}
    (huv : D.Adj u v) (hvu : ¬ D.Adj v u) :
    (D.reverseArc u v).outDegree u = D.outDegree u - 1 := by
  have h := outDegree_reverseArc_left_add_one huv hvu
  omega

/-- Reversing an asymmetric arc `(u, v)` increases the outdegree of `v` by `1`. -/
theorem outDegree_reverseArc_right {D : Digraph V} {u v : V}
    (huv : D.Adj u v) (hvu : ¬ D.Adj v u) :
    (D.reverseArc u v).outDegree v = D.outDegree v + 1 := by
  have hne : u ≠ v := fun h ↦ hvu (h ▸ huv)
  rw [outDegree_def, outDegree_def]
  have hu_not : u ∉ D.outNeighborSet v := by
    simpa [mem_outNeighborSet_iff] using hvu
  have hins : (D.reverseArc u v).outNeighborSet v = insert u (D.outNeighborSet v) := by
    ext w
    simp only [Set.mem_insert_iff, mem_outNeighborSet_iff]
    by_cases hwu : w = u
    · subst hwu; simp [huv]
    · simp [hwu, hne.symm]
  rw [hins, Set.ncard_insert_of_notMem hu_not (Set.toFinite _)]

/-- Reversing the pair `{u, v}` leaves the outdegree of every other vertex `w` unchanged. -/
theorem outDegree_reverseArc_of_ne {D : Digraph V} {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    (D.reverseArc u v).outDegree w = D.outDegree w := by
  rw [outDegree_def, outDegree_def]
  congr 1
  ext z
  simp [mem_outNeighborSet_iff, hwu, hwv]

/-- Reversing an asymmetric arc `(u, v)` increases the indegree of `u` by `1`. -/
theorem inDegree_reverseArc_left {D : Digraph V} {u v : V}
    (huv : D.Adj u v) (hvu : ¬ D.Adj v u) :
    (D.reverseArc u v).inDegree u = D.inDegree u + 1 := by
  have h := outDegree_reverseArc_right (D := D.reverse) (u := v) (v := u) huv hvu
  simpa [reverseArc_symm, ← reverse_reverseArc] using h

/-- Reversing an asymmetric arc `(u, v)` decreases the indegree of `v` by `1` (additive form). -/
theorem inDegree_reverseArc_right_add_one {D : Digraph V} {u v : V}
    (huv : D.Adj u v) (hvu : ¬ D.Adj v u) :
    (D.reverseArc u v).inDegree v + 1 = D.inDegree v := by
  have h := outDegree_reverseArc_left_add_one (D := D.reverse) (u := v) (v := u) huv hvu
  simpa [reverseArc_symm, ← reverse_reverseArc] using h

/-- Reversing an asymmetric arc `(u, v)` decreases the indegree of `v` by `1`. -/
theorem inDegree_reverseArc_right {D : Digraph V} {u v : V}
    (huv : D.Adj u v) (hvu : ¬ D.Adj v u) :
    (D.reverseArc u v).inDegree v = D.inDegree v - 1 := by
  have h := inDegree_reverseArc_right_add_one huv hvu
  omega

/-- Reversing the pair `{u, v}` leaves the indegree of every other vertex `w` unchanged. -/
theorem inDegree_reverseArc_of_ne {D : Digraph V} {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    (D.reverseArc u v).inDegree w = D.inDegree w := by
  have h := outDegree_reverseArc_of_ne (D := D.reverse) (u := u) (v := v) hwu hwv
  simpa [← reverse_reverseArc] using h

/-- Single-arc reversal unconditionally preserves the total arc count of any finite digraph. -/
@[simp] theorem arcCount_reverseArc (D : Digraph V) (u v : V) :
    (D.reverseArc u v).arcCount = D.arcCount := by
  classical
  rw [arcCount_eq_card_filter, arcCount_eq_card_filter]
  let σ : V × V → V × V := fun p ↦
    if (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) then p.swap else p
  have hσ_invol : ∀ p : V × V, σ (σ p) = p := by
    intro p
    by_cases h : (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)
    · have h' : (p.2 = u ∧ p.1 = v) ∨ (p.2 = v ∧ p.1 = u) := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      simp [σ, h, h']
    · simp [σ, h]
  have hσ_adj : ∀ p : V × V, (D.reverseArc u v).Adj p.1 p.2 ↔ D.Adj (σ p).1 (σ p).2 := by
    intro p
    by_cases h : (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) <;> simp [σ, h]
  refine Finset.card_bij (fun p _ ↦ σ p)
    (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (hσ_adj p).mp (mem_filter.mp hp).2⟩)
    (fun p₁ _ p₂ _ h ↦ by simpa [hσ_invol] using congrArg σ h)
    (fun p hp ↦ ⟨σ p,
      mem_filter.mpr ⟨mem_univ _,
        (hσ_adj (σ p)).mpr (by simpa [hσ_invol p] using (mem_filter.mp hp).2)⟩,
      hσ_invol p⟩)

/-- An outgoing arc `(u, v)` witnesses that `u` has positive outdegree. -/
theorem outDegree_pos_of_adj {D : Digraph V} {u v : V} (huv : D.Adj u v) :
    0 < D.outDegree u :=
  outDegree_pos_iff.mpr ⟨v, huv⟩

/-- An incoming arc `(u, v)` witnesses that `v` has positive indegree. -/
theorem inDegree_pos_of_adj {D : Digraph V} {u v : V} (huv : D.Adj u v) :
    0 < D.inDegree v :=
  inDegree_pos_iff.mpr ⟨u, huv⟩

/-- At every vertex of an orientation `D` of `G`, the outdegree is bounded by `G.degree v`. -/
theorem IsOrientationOf.outDegree_le_degree {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : D.IsOrientationOf G) (v : V) :
    D.outDegree v ≤ G.degree v := by
  have hsum := h.outDegree_add_inDegree v
  omega

/-- At every vertex of an orientation `D` of `G`, the indegree is bounded by `G.degree v`. -/
theorem IsOrientationOf.inDegree_le_degree {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : D.IsOrientationOf G) (v : V) :
    D.inDegree v ≤ G.degree v := by
  have hsum := h.outDegree_add_inDegree v
  omega

/-- At every vertex of an orientation `D` of `G`, the outdegree is bounded by `G.maxDegree`. -/
theorem IsOrientationOf.outDegree_le_maxDegree {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : D.IsOrientationOf G) (v : V) :
    D.outDegree v ≤ G.maxDegree :=
  (h.outDegree_le_degree v).trans (G.degree_le_maxDegree v)

/-- At every vertex of an orientation `D` of `G`, the indegree is bounded by `G.maxDegree`. -/
theorem IsOrientationOf.inDegree_le_maxDegree {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : D.IsOrientationOf G) (v : V) :
    D.inDegree v ≤ G.maxDegree :=
  (h.inDegree_le_degree v).trans (G.degree_le_maxDegree v)

/-- Reversing an arc `(u, v)` of an orientation `D` of `G` decreases `u`'s outdegree by `1`
(additive form). -/
theorem IsOrientationOf.outDegree_reverseArc_left_add_one {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) {u v : V} (huv : D.Adj u v) :
    (D.reverseArc u v).outDegree u + 1 = D.outDegree u :=
  Digraph.outDegree_reverseArc_left_add_one huv (h.isOriented.not_adj_symm huv)

/-- Reversing an arc `(u, v)` of an orientation `D` of `G` decreases `u`'s outdegree by `1`. -/
theorem IsOrientationOf.outDegree_reverseArc_left {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) {u v : V} (huv : D.Adj u v) :
    (D.reverseArc u v).outDegree u = D.outDegree u - 1 :=
  Digraph.outDegree_reverseArc_left huv (h.isOriented.not_adj_symm huv)

/-- Reversing an arc `(u, v)` of an orientation `D` of `G` increases `v`'s outdegree by `1`. -/
theorem IsOrientationOf.outDegree_reverseArc_right {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) {u v : V} (huv : D.Adj u v) :
    (D.reverseArc u v).outDegree v = D.outDegree v + 1 :=
  Digraph.outDegree_reverseArc_right huv (h.isOriented.not_adj_symm huv)

/-- Reversing an arc `(u, v)` of an orientation `D` of `G` increases `u`'s indegree by `1`. -/
theorem IsOrientationOf.inDegree_reverseArc_left {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) {u v : V} (huv : D.Adj u v) :
    (D.reverseArc u v).inDegree u = D.inDegree u + 1 :=
  Digraph.inDegree_reverseArc_left huv (h.isOriented.not_adj_symm huv)

/-- Reversing an arc `(u, v)` of an orientation `D` of `G` decreases `v`'s indegree by `1`
(additive form). -/
theorem IsOrientationOf.inDegree_reverseArc_right_add_one {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) {u v : V} (huv : D.Adj u v) :
    (D.reverseArc u v).inDegree v + 1 = D.inDegree v :=
  Digraph.inDegree_reverseArc_right_add_one huv (h.isOriented.not_adj_symm huv)

/-- Reversing an arc `(u, v)` of an orientation `D` of `G` decreases `v`'s indegree by `1`. -/
theorem IsOrientationOf.inDegree_reverseArc_right {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) {u v : V} (huv : D.Adj u v) :
    (D.reverseArc u v).inDegree v = D.inDegree v - 1 :=
  Digraph.inDegree_reverseArc_right huv (h.isOriented.not_adj_symm huv)

end FiniteDegrees
end Digraph

namespace SimpleGraph
section ExtremalOrientations

/-- Every simple graph on a finite vertex type has finitely many digraph orientations. -/
theorem finite_orientations {V : Type*} [Finite V] (G : SimpleGraph V) :
    {D : Digraph V | D.IsOrientationOf G}.Finite := by
  have : Finite (Digraph V) := Finite.of_injective Digraph.Adj Digraph.adj_injective
  exact Set.toFinite _

/-- Every simple graph on a finite vertex type admits an orientation minimizing any linearly
ordered objective `Φ : Digraph V → α`. -/
theorem exists_min_orientation {V : Type*} [Finite V] {α : Type*} [LinearOrder α]
    (G : SimpleGraph V) (Φ : Digraph V → α) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧
      ∀ D' : Digraph V, D'.IsOrientationOf G → Φ D ≤ Φ D' := by
  classical
  have hne : G.finite_orientations.toFinset.Nonempty := by
    obtain ⟨D, hD⟩ := G.exists_isOrientationOf
    exact ⟨D, (Set.Finite.mem_toFinset _).mpr hD⟩
  obtain ⟨D, hD, hmin⟩ := G.finite_orientations.toFinset.exists_min_image Φ hne
  exact ⟨D, (Set.Finite.mem_toFinset _).mp hD,
    fun D' hD' ↦ hmin D' ((Set.Finite.mem_toFinset _).mpr hD')⟩

end ExtremalOrientations
end SimpleGraph

namespace Digraph
section Witnesses

private lemma isOrientationOf_top_lt {n : ℕ} :
    (⟨fun u v : Fin n ↦ u < v⟩ : Digraph (Fin n)).IsOrientationOf (⊤ : SimpleGraph (Fin n)) := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext; simp only [inf_adj, reverse_adj, bot_adj, iff_false, not_and]; exact lt_asymm
  · ext; simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.elim ne_of_lt (ne_of_gt ·), lt_or_gt_of_ne⟩

/-- Concrete nontrivial witness on `Fin 2`: reversing the single arc `(0, 1)` in the transitive
orientation of `⊤ : SimpleGraph (Fin 2)` yields a distinct orientation of `⊤` whose outdegrees
shift from `(1, 0)` to `(0, 1)`. -/
theorem exists_fin_two_reverseArc_witness :
    ∃ D : Digraph (Fin 2),
      D.IsOrientationOf (⊤ : SimpleGraph (Fin 2)) ∧
      (D.reverseArc 0 1).IsOrientationOf (⊤ : SimpleGraph (Fin 2)) ∧
      D.reverseArc 0 1 ≠ D ∧
      D.outDegree 0 = 1 ∧ D.outDegree 1 = 0 ∧
      (D.reverseArc 0 1).outDegree 0 = 0 ∧ (D.reverseArc 0 1).outDegree 1 = 1 := by
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u < v⟩
  have hD : D.IsOrientationOf (⊤ : SimpleGraph (Fin 2)) := isOrientationOf_top_lt
  have h01 : D.Adj 0 1 := by decide
  have hne : D.reverseArc 0 1 ≠ D := by
    intro heq
    have hnot : ¬ (D.reverseArc 0 1).Adj 0 1 := by
      rw [reverseArc_adj_left_right]; exact hD.isOriented.not_adj_symm h01
    rw [heq] at hnot
    exact hnot h01
  have hd0 : D.outDegree 0 = 1 := by
    rw [outDegree_eq_card_filter (D := D)]
    decide
  have hd1 : D.outDegree 1 = 0 := by
    rw [outDegree_eq_card_filter (D := D)]
    decide
  have hr0 : (D.reverseArc 0 1).outDegree 0 = 0 := by
    have := hD.outDegree_reverseArc_left_add_one h01
    omega
  have hr1 : (D.reverseArc 0 1).outDegree 1 = 1 := by
    rw [hD.outDegree_reverseArc_right h01, hd1]
  exact ⟨D, hD, hD.reverseArc 0 1, hne, hd0, hd1, hr0, hr1⟩

/-- Concrete nontrivial witness on `Fin 3`: reversing the single arc `(0, 2)` in the transitive
orientation of `⊤ : SimpleGraph (Fin 3)` preserves orientation of `⊤`, preserves the outdegree `1`
of vertex `1`, and shifts outdegrees from `(2, 1, 0)` to `(1, 1, 1)`. -/
theorem exists_fin_three_reverseArc_witness :
    ∃ D : Digraph (Fin 3),
      D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) ∧
      (D.reverseArc 0 2).IsOrientationOf (⊤ : SimpleGraph (Fin 3)) ∧
      D.outDegree 0 = 2 ∧ D.outDegree 1 = 1 ∧ D.outDegree 2 = 0 ∧
      (D.reverseArc 0 2).outDegree 0 = 1 ∧
      (D.reverseArc 0 2).outDegree 1 = 1 ∧
      (D.reverseArc 0 2).outDegree 2 = 1 := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ u < v⟩
  have hD : D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) := isOrientationOf_top_lt
  have h02 : D.Adj 0 2 := by decide
  have hd0 : D.outDegree 0 = 2 := by
    rw [outDegree_eq_card_filter (D := D)]
    decide
  have hd1 : D.outDegree 1 = 1 := by
    rw [outDegree_eq_card_filter (D := D)]
    decide
  have hd2 : D.outDegree 2 = 0 := by
    rw [outDegree_eq_card_filter (D := D)]
    decide
  have hr0 : (D.reverseArc 0 2).outDegree 0 = 1 := by
    have := hD.outDegree_reverseArc_left_add_one h02
    omega
  have hr1 : (D.reverseArc 0 2).outDegree 1 = 1 := by
    rw [outDegree_reverseArc_of_ne (by decide) (by decide), hd1]
  have hr2 : (D.reverseArc 0 2).outDegree 2 = 1 := by
    rw [hD.outDegree_reverseArc_right h02, hd2]
  exact ⟨D, hD, hD.reverseArc 0 2, hd0, hd1, hd2, hr0, hr1, hr2⟩

end Witnesses
end Digraph
