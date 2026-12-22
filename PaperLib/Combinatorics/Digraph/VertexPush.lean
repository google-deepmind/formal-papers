module

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity

/-!
# Vertex Pushing and Vertex-Transitive Push Invariance on Digraphs

This module develops the local vertex-pushing operation `Digraph.pushVertex` (reversing every arc
incident with a chosen vertex `v`) and its basepoint-selected counterpart `Digraph.pushed` on
arbitrary and finite vertex types, building on `PaperLib.Combinatorics.Digraph.Boundary` and
`PaperLib.Combinatorics.HypergraphRegularity.AbsorbingHamiltonicity`:

1. **Local vertex pushing (`Digraph.pushVertex`)**:
   decidable adjacency, endpoint evaluation lemmas, involutive and injective algebra
   (`pushVertex_pushVertex`, `pushVertex_involutive`, `pushVertex_injective`), commutation with
   global converse `Digraph.reverse`, preservation and reflection of `toSimpleGraphInclusive`,
   `IsLoopless`, `IsOriented`, and `IsOrientationOf`, induced subdigraph invariance away from `v`
   (`induce_pushVertex_of_notMem`), and isomorphism functoriality (`Iso.pushVertex`).
2. **Vertex-transitive push independence and degree calculus (`Digraph.pushed`)**:
   isomorphism of `D.pushVertex u` and `D.pushVertex v` on vertex-transitive digraphs,
   unconditional out- and in-neighborhood swaps at `v` (`outNeighborSet_pushVertex_self`,
   `inNeighborSet_pushVertex_self`), unconditional finite degree swaps (`outDegree_pushVertex_self`,
   `inDegree_pushVertex_self`) and total arc-count invariance (`arcCount_pushVertex`), plus
   `IsVertexTransitive.pushed_iso_pushVertex` and
   `IsVertexTransitive.hasDirectedHamiltonCycle_pushed_iff`.
3. **Concrete positive and negative witnesses on `Fin 3`**:
   `directedCycle_three_pushVertex_witness` shows that `directedCycle 3` is vertex-transitive,
   oriented, and Hamiltonian, whereas pushing at `0` (or taking `pushed`) preserves orientation and
   arc count `3` while giving vertex `1` indegree `0` and destroying directed Hamiltonicity.

## Main declarations

- `Digraph.pushVertex`, `Digraph.pushVertex_def`, `Digraph.pushVertex_adj`,
  `Digraph.instDecidableRelPushVertexAdj`, `Digraph.pushVertex_pushVertex`,
  `Digraph.pushVertex_involutive`, `Digraph.pushVertex_injective`, `Digraph.reverse_pushVertex`,
  `Digraph.toSimpleGraphInclusive_pushVertex`, `Digraph.isLoopless_pushVertex_iff`,
  `Digraph.isOriented_pushVertex_iff`, `Digraph.isOrientationOf_pushVertex_iff`,
  `Digraph.induce_pushVertex_of_notMem`, `Digraph.Iso.pushVertex`,
  `Digraph.IsVertexTransitive.pushVertex_iso`
- `Digraph.outNeighborSet_pushVertex_self`, `Digraph.inNeighborSet_pushVertex_self`,
  `Digraph.outDegree_pushVertex_self`, `Digraph.inDegree_pushVertex_self`,
  `Digraph.arcCount_pushVertex`
- `Digraph.pushed`, `Digraph.pushed_def`, `Digraph.pushed_eq_pushVertex`,
  `Digraph.pushed_eq_self_of_isEmpty`, `Digraph.isLoopless_pushed_iff`,
  `Digraph.isOriented_pushed_iff`, `Digraph.arcCount_pushed`,
  `Digraph.IsVertexTransitive.pushed_iso_pushVertex`,
  `Digraph.IsVertexTransitive.hasDirectedHamiltonCycle_pushed_iff`
- `Digraph.directedCycle_three_pushVertex_witness`

## References

* Dave Witte Morris, *Hamiltonicity after reversing the directed edges at a vertex of a
  Cartesian product*, arXiv:2204.02391 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace Digraph
section PushVertex
variable {V W : Type*}

/-- The digraph `D.pushVertex v` obtained from `D` by reversing every arc incident with `v`. -/
def pushVertex (D : Digraph V) (v : V) : Digraph V where
  Adj x y := ((x = v ∨ y = v) ∧ D.Adj y x) ∨ (x ≠ v ∧ y ≠ v ∧ D.Adj x y)

/-- Definitional unfolding of `Digraph.pushVertex`. -/
lemma pushVertex_def (D : Digraph V) (v : V) :
    D.pushVertex v =
      ⟨fun x y ↦ ((x = v ∨ y = v) ∧ D.Adj y x) ∨ (x ≠ v ∧ y ≠ v ∧ D.Adj x y)⟩ := (rfl)

/-- Adjacency characterization for `Digraph.pushVertex`. -/
@[simp, grind =] theorem pushVertex_adj (D : Digraph V) (v x y : V) :
    (D.pushVertex v).Adj x y ↔
      ((x = v ∨ y = v) ∧ D.Adj y x) ∨ (x ≠ v ∧ y ≠ v ∧ D.Adj x y) := .rfl

/-- Decidability of adjacency in `D.pushVertex v` when equality on `V` and `D.Adj` are decidable. -/
instance instDecidableRelPushVertexAdj [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (v : V) : DecidableRel (D.pushVertex v).Adj := fun x y ↦
  decidable_of_iff
    (((x = v ∨ y = v) ∧ D.Adj y x) ∨ (x ≠ v ∧ y ≠ v ∧ D.Adj x y)) (pushVertex_adj D v x y).symm

-- `@[simp]` omitted: subsumed by `pushVertex_adj` (`simpNF`).
/-- At `(v, v)`, pushing at `v` preserves self-adjacency. -/
theorem pushVertex_adj_self (D : Digraph V) (v : V) : (D.pushVertex v).Adj v v ↔ D.Adj v v := by
  simp

-- `@[simp]` omitted: subsumed by `pushVertex_adj` (`simpNF`).
/-- From the pushed vertex `v` to any `y ≠ v`, `(D.pushVertex v).Adj v y` reverses `D.Adj y v`. -/
theorem pushVertex_adj_left {D : Digraph V} {v y : V} (hy : y ≠ v) :
    (D.pushVertex v).Adj v y ↔ D.Adj y v := by simp [hy]

-- `@[simp]` omitted: subsumed by `pushVertex_adj` (`simpNF`).
/-- From any `x ≠ v` into the pushed vertex `v`, `(D.pushVertex v).Adj x v` reverses `D.Adj v x`. -/
theorem pushVertex_adj_right {D : Digraph V} {v x : V} (hx : x ≠ v) :
    (D.pushVertex v).Adj x v ↔ D.Adj v x := by simp [hx]

/-- Between vertices `x ≠ v` and `y ≠ v`, pushing at `v` leaves adjacency unchanged. -/
theorem pushVertex_adj_of_ne {D : Digraph V} {v x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    (D.pushVertex v).Adj x y ↔ D.Adj x y := by simp [hx, hy]

private lemma pushVertex_adj_diag (D : Digraph V) (v x : V) :
    (D.pushVertex v).Adj x x ↔ D.Adj x x := by by_cases hx : x = v <;> simp [hx]

/-- Pushing at the same vertex `v` twice recovers the original digraph `D`. -/
@[simp] theorem pushVertex_pushVertex (D : Digraph V) (v : V) :
    (D.pushVertex v).pushVertex v = D := by
  ext x y; by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy]

/-- Pushing at `v` is an involution on `Digraph V`. -/
theorem pushVertex_involutive (v : V) : Involutive (fun D : Digraph V ↦ D.pushVertex v) :=
  fun D ↦ D.pushVertex_pushVertex v

/-- Pushing at `v` is injective on `Digraph V`. -/
theorem pushVertex_injective (v : V) : Injective (fun D : Digraph V ↦ D.pushVertex v) :=
  (pushVertex_involutive v).injective

/-- Pushing at `v` commutes with the global converse `Digraph.reverse`. -/
@[simp] theorem reverse_pushVertex (D : Digraph V) (v : V) :
    (D.pushVertex v).reverse = D.reverse.pushVertex v := by
  ext x y; by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy]

/-- Pushing at `v` preserves the inclusive underlying simple graph. -/
@[simp] theorem toSimpleGraphInclusive_pushVertex (D : Digraph V) (v : V) :
    (D.pushVertex v).toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
  ext x y; simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy, or_comm]

/-- Pushing at `v` preserves and reflects looplessness. -/
@[simp] theorem isLoopless_pushVertex_iff {D : Digraph V} {v : V} :
    (D.pushVertex v).IsLoopless ↔ D.IsLoopless := by
  simp only [isLoopless_iff, pushVertex_adj_diag]

/-- Pushing a loopless digraph at `v` yields a loopless digraph. -/
theorem IsLoopless.pushVertex {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    (D.pushVertex v).IsLoopless := isLoopless_pushVertex_iff.mpr hD

/-- Pushing at `v` preserves and reflects asymmetry (`IsOriented`). -/
@[simp] theorem isOriented_pushVertex_iff {D : Digraph V} {v : V} :
    (D.pushVertex v).IsOriented ↔ D.IsOriented := by
  have forward : ∀ E : Digraph V, E.IsOriented → (E.pushVertex v).IsOriented := by
    intro E hE x y hxy hyx
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst hx hy
      rw [pushVertex_adj_self] at hxy hyx
      exact hE hxy hyx
    · subst hx
      rw [pushVertex_adj_left hy] at hxy
      rw [pushVertex_adj_right hy] at hyx
      exact hE hyx hxy
    · subst hy
      rw [pushVertex_adj_right hx] at hxy
      rw [pushVertex_adj_left hx] at hyx
      exact hE hyx hxy
    · rw [pushVertex_adj_of_ne hx hy] at hxy
      rw [pushVertex_adj_of_ne hy hx] at hyx
      exact hE hxy hyx
  exact ⟨fun h ↦ by simpa using forward (D.pushVertex v) h, forward D⟩

/-- Pushing an oriented digraph at `v` yields an oriented digraph. -/
theorem IsOriented.pushVertex {D : Digraph V} (hD : D.IsOriented) (v : V) :
    (D.pushVertex v).IsOriented := isOriented_pushVertex_iff.mpr hD

/-- Pushing at `v` preserves and reflects being an orientation of a simple graph `G`. -/
@[simp] theorem isOrientationOf_pushVertex_iff {D : Digraph V} {G : SimpleGraph V} {v : V} :
    (D.pushVertex v).IsOrientationOf G ↔ D.IsOrientationOf G := by simp [isOrientationOf_iff]

/-- Pushing an orientation of `G` at `v` produces another orientation of `G`. -/
theorem IsOrientationOf.pushVertex {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) (v : V) : (D.pushVertex v).IsOrientationOf G :=
  isOrientationOf_pushVertex_iff.mpr hD

/-- Away from the pushed vertex `v`, the induced subdigraph on `S` (`v ∉ S`) is unchanged. -/
theorem induce_pushVertex_of_notMem {D : Digraph V} {v : V} {S : Set V} (hv : v ∉ S) :
    (D.pushVertex v).induce S = D.induce S := by
  ext x y; simp only [induce_adj]
  exact pushVertex_adj_of_ne (fun h ↦ hv (h ▸ x.property)) (fun h ↦ hv (h ▸ y.property))

/-- Every digraph isomorphism `φ : D.Iso E` induces `(D.pushVertex v).Iso (E.pushVertex (φ v))`. -/
def Iso.pushVertex {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    (D.pushVertex v).Iso (E.pushVertex (φ v)) where
  toEquiv := φ.toEquiv
  map_rel_iff' {x y} := by
    change (E.pushVertex (φ v)).Adj (φ x) (φ y) ↔ (D.pushVertex v).Adj x y
    simp only [pushVertex_adj, φ.injective.eq_iff, ne_eq, φ.map_rel_iff]

/-- Definitional unfolding of `Digraph.Iso.pushVertex`. -/
lemma Iso.pushVertex_def {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    (φ.pushVertex v).toEquiv = φ.toEquiv := (rfl)

@[simp] theorem Iso.pushVertex_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v x : V) :
    φ.pushVertex v x = φ x := (rfl)

@[simp] theorem Iso.pushVertex_symm_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V)
    (w : W) : (φ.pushVertex v).symm w = φ.symm w := (rfl)

/-- In a vertex-transitive digraph `D`, pushing at any two vertices yields isomorphic digraphs. -/
theorem IsVertexTransitive.pushVertex_iso {D : Digraph V} (hD : D.IsVertexTransitive) (u v : V) :
    Nonempty ((D.pushVertex u).Iso (D.pushVertex v)) :=
  let ⟨φ, hφ⟩ := hD u v; ⟨hφ ▸ φ.pushVertex u⟩

/-- At the pushed vertex `v`, `(D.pushVertex v).outNeighborSet v` equals `D.inNeighborSet v`. -/
@[simp] theorem outNeighborSet_pushVertex_self (D : Digraph V) (v : V) :
    (D.pushVertex v).outNeighborSet v = D.inNeighborSet v := by ext w; simp

/-- At the pushed vertex `v`, `(D.pushVertex v).inNeighborSet v` equals `D.outNeighborSet v`. -/
@[simp] theorem inNeighborSet_pushVertex_self (D : Digraph V) (v : V) :
    (D.pushVertex v).inNeighborSet v = D.outNeighborSet v := by ext w; simp

/-- In a finite digraph `D`, pushing at `v` swaps outdegree of `v` to `D.inDegree v`. -/
@[simp] theorem outDegree_pushVertex_self [Fintype V] (D : Digraph V) (v : V) :
    (D.pushVertex v).outDegree v = D.inDegree v := by
  rw [outDegree_eq_ncard, inDegree_eq_ncard, outNeighborSet_pushVertex_self]

/-- In a finite digraph `D`, pushing at `v` swaps indegree of `v` to `D.outDegree v`. -/
@[simp] theorem inDegree_pushVertex_self [Fintype V] (D : Digraph V) (v : V) :
    (D.pushVertex v).inDegree v = D.outDegree v := by
  rw [inDegree_eq_ncard, outDegree_eq_ncard, inNeighborSet_pushVertex_self]

/-- Pushing at any vertex unconditionally preserves the total arc count of a finite digraph. -/
@[simp] theorem arcCount_pushVertex [Fintype V] (D : Digraph V) (v : V) :
    (D.pushVertex v).arcCount = D.arcCount := by
  classical
  rw [arcCount_eq_card_filter, arcCount_eq_card_filter]
  let τ : V × V → V × V := fun p ↦ if p.1 = v ∨ p.2 = v then p.swap else p
  have hτ_invol : ∀ p : V × V, τ (τ p) = p := fun p ↦ by
    by_cases h : p.1 = v ∨ p.2 = v
    · have h' : p.2 = v ∨ p.1 = v := h.symm; simp [τ, h, h']
    · simp [τ, h]
  have hτ_adj : ∀ p : V × V, (D.pushVertex v).Adj p.1 p.2 ↔ D.Adj (τ p).1 (τ p).2 := by
    rintro ⟨x, y⟩; by_cases hx : x = v <;> by_cases hy : y = v <;> simp [τ, hx, hy]
  refine Finset.card_bij (fun p _ ↦ τ p)
    (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (hτ_adj p).mp (mem_filter.mp hp).2⟩)
    (fun p₁ _ p₂ _ h ↦ by simpa [hτ_invol] using congrArg τ h)
    (fun p hp ↦ ⟨τ p, mem_filter.mpr ⟨mem_univ _,
      (hτ_adj (τ p)).mpr (by simpa [hτ_invol p] using (mem_filter.mp hp).2)⟩, hτ_invol p⟩)

/-- The canonical pushed digraph `D.pushed`, pushing at a chosen vertex when `V` is nonempty and
returning `D` when `V` is empty (well-defined up to isomorphism when `D` is vertex-transitive). -/
noncomputable def pushed (D : Digraph V) : Digraph V := by
  classical exact if h : Nonempty V then D.pushVertex (Classical.choice h) else D

/-- Definitional unfolding of `Digraph.pushed`. -/
lemma pushed_def (D : Digraph V) [Decidable (Nonempty V)] :
    D.pushed = if h : Nonempty V then D.pushVertex (Classical.choice h) else D := by
  unfold pushed; exact dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- On nonempty vertex types, `D.pushed` equals `D.pushVertex (Classical.choice h)`. -/
theorem pushed_eq_pushVertex {D : Digraph V} (h : Nonempty V) :
    D.pushed = D.pushVertex (Classical.choice h) := by
  classical rw [pushed_def, dite_eq_left_of_eq_true (eq_true h)]

/-- On empty vertex types, `D.pushed` equals `D`. -/
theorem pushed_eq_self_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.pushed = D := by
  classical rw [pushed_def,
    dite_eq_right_of_eq_false (eq_false (not_nonempty_iff.mpr inferInstance))]

/-- `Digraph.pushed` preserves and reflects looplessness. -/
@[simp] theorem isLoopless_pushed_iff {D : Digraph V} : D.pushed.IsLoopless ↔ D.IsLoopless := by
  classical rw [pushed_def]; split_ifs <;> simp

/-- `Digraph.pushed` preserves and reflects asymmetry (`IsOriented`). -/
@[simp] theorem isOriented_pushed_iff {D : Digraph V} : D.pushed.IsOriented ↔ D.IsOriented := by
  classical rw [pushed_def]; split_ifs <;> simp

/-- `Digraph.pushed` preserves the total arc count on any finite vertex type. -/
@[simp] theorem arcCount_pushed [Fintype V] (D : Digraph V) : D.pushed.arcCount = D.arcCount := by
  classical rw [pushed_def]; split_ifs <;> simp

/-- For vertex-transitive `D` and `v : V`, `D.pushed` is isomorphic to `D.pushVertex v`. -/
theorem IsVertexTransitive.pushed_iso_pushVertex {D : Digraph V} (hD : D.IsVertexTransitive)
    (v : V) : Nonempty (D.pushed.Iso (D.pushVertex v)) := by
  have hne : Nonempty V := ⟨v⟩
  rw [pushed_eq_pushVertex hne]
  exact hD.pushVertex_iso (Classical.choice hne) v

/-- On a finite vertex-transitive digraph `D`, `D.pushed` has a directed Hamilton cycle if and only
if `D.pushVertex v` has a directed Hamilton cycle. -/
theorem IsVertexTransitive.hasDirectedHamiltonCycle_pushed_iff [Fintype V] {D : Digraph V}
    (hD : D.IsVertexTransitive) (v : V) :
    D.pushed.HasDirectedHamiltonCycle ↔ (D.pushVertex v).HasDirectedHamiltonCycle := by
  obtain ⟨φ⟩ := hD.pushed_iso_pushVertex v; exact φ.hasDirectedHamiltonCycle_iff

end PushVertex

section Witnesses

private instance instDecidableRelDirectedCycle3Adj : DecidableRel (directedCycle 3).Adj :=
  fun i j ↦ decidable_of_iff ((i.val + 1) % 3 = j.val) (directedCycle_adj i j).symm

private lemma directedCycle3_isVertexTransitive : (directedCycle 3).IsVertexTransitive := by
  intro u v
  refine ⟨{ toEquiv := Equiv.addRight (v - u)
            map_rel_iff' := fun {x y} ↦ ?_ }, add_sub_cancel u v⟩
  fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> decide

private lemma directedCycle3_isOriented : (directedCycle 3).IsOriented := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Nontrivial positive and negative witness on `Fin 3`: `directedCycle 3` is vertex-transitive,
oriented, and Hamiltonian, whereas pushing at `0` (or taking `pushed`) preserves orientation and
arc count `3` while giving vertex `1` indegree `0` and destroying directed Hamiltonicity. -/
theorem directedCycle_three_pushVertex_witness :
    (directedCycle 3).IsVertexTransitive ∧ (directedCycle 3).IsOriented ∧
    (directedCycle 3).HasDirectedHamiltonCycle ∧
    ((directedCycle 3).pushVertex 0).IsOriented ∧
    ((directedCycle 3).pushVertex 0).arcCount = 3 ∧
    ((directedCycle 3).pushVertex 0).inDegree 1 = 0 ∧
    ¬ ((directedCycle 3).pushVertex 0).HasDirectedHamiltonCycle ∧
    ¬ (directedCycle 3).pushed.HasDirectedHamiltonCycle := by
  have hvt : (directedCycle 3).IsVertexTransitive := directedCycle3_isVertexTransitive
  have hor : (directedCycle 3).IsOriented := directedCycle3_isOriented
  have hham : (directedCycle 3).HasDirectedHamiltonCycle :=
    hasDirectedHamiltonCycle_cycle (by decide)
  have harc3 : (directedCycle 3).arcCount = 3 := by
    rw [arcCount_eq_card_filter]; decide
  have hin0 : ((directedCycle 3).pushVertex 0).inDegree 1 = 0 := by
    rw [inDegree_eq_zero_iff]; intro u; fin_cases u <;> decide
  have hno_ham : ¬ ((directedCycle 3).pushVertex 0).HasDirectedHamiltonCycle := by
    intro h
    obtain ⟨ψ, hψ⟩ := hasDirectedHamiltonCycle_iff.mp h
    have hadj : ((directedCycle 3).pushVertex 0).Adj (ψ (ψ.symm 1 - 1)) 1 := by
      simpa using hψ (ψ.symm 1 - 1)
    exact ((inDegree_eq_zero_iff.mp hin0) _) hadj
  have hno_pushed : ¬ (directedCycle 3).pushed.HasDirectedHamiltonCycle := by
    rwa [hvt.hasDirectedHamiltonCycle_pushed_iff 0]
  exact ⟨hvt, hor, hham, hor.pushVertex 0,
    by rw [arcCount_pushVertex, harc3], hin0, hno_ham, hno_pushed⟩

end Witnesses
end Digraph
