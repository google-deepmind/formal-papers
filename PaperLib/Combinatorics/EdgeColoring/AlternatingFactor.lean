module

public import PaperLib.Combinatorics.EdgeColoring.AlternatingCycle

import Mathlib.Data.Set.Finite.Lattice

/-!
# Hamiltonian Alternating Cycles, Cycle Factors, and Closed-Alternating Multigraphs

This module defines Hamiltonian path/cycle predicates, cycle factors and alternating cycle factors,
and the closed-alternating condition on `Graph α β`:

- `Graph.Walk.IsHamiltonianPath`, `Graph.Walk.IsHamiltonianCycle`,
  `Graph.Walk.IsAlternatingHamiltonianPath`, `Graph.Walk.IsAlternatingHamiltonianCycle`,
  `Graph.HasAlternatingHamiltonianCycle`: Hamiltonian walks and cycles under arbitrary colorings.
- `Graph.IsCycleFactor`, `Graph.IsAlternatingCycleFactor`, `Graph.HasCycleFactor`,
  `Graph.HasAlternatingCycleFactor`: finite vertex-partitioning cycle factors and basic
  finiteness / single-cycle bridges.
- `Graph.Walk.IsClosedAlternatingThreePath`, `Graph.IsClosedAlternating`: closed-alternating
  3-paths and closed-alternating 2-edge-colored multigraphs.

## References

* Alejandro Contreras-Balbuena, Hortensia Galeana-Sánchez, Ilan A. Goldfeder, *Alternating
  Hamiltonian cycles in $2$-edge-colored multigraphs*, arXiv:1810.04372 (2018) (source licensed
  under CC BY 4.0).
-/

public section

open Set

universe u v w

namespace Graph

/-! ### Hamiltonian walks and alternating cycle factors -/

namespace Walk

variable {α : Type u} {β : Type v} {κ : Type w} {G : Graph α β}

/-- A walk is a Hamiltonian path of `G` if it is a path whose vertex set equals `V(G)`. -/
def IsHamiltonianPath {x y : α} (p : G.Walk x y) : Prop :=
  p.IsPath ∧ p.vertexSet = V(G)

theorem isHamiltonianPath_def {x y : α} (p : G.Walk x y) :
    p.IsHamiltonianPath ↔ p.IsPath ∧ p.vertexSet = V(G) := Iff.rfl

/-- Extracts `IsPath` from `IsHamiltonianPath`. -/
theorem IsHamiltonianPath.isPath {x y : α} {p : G.Walk x y} (hp : p.IsHamiltonianPath) :
    p.IsPath := hp.1

/-- A closed walk is a Hamiltonian cycle of `G` if it is a cycle whose vertex set equals `V(G)`. -/
def IsHamiltonianCycle {x : α} (p : G.Walk x x) : Prop :=
  p.IsCycle ∧ p.vertexSet = V(G)

theorem isHamiltonianCycle_def {x : α} (p : G.Walk x x) :
    p.IsHamiltonianCycle ↔ p.IsCycle ∧ p.vertexSet = V(G) := Iff.rfl

/-- Extracts `IsCycle` from `IsHamiltonianCycle`. -/
theorem IsHamiltonianCycle.isCycle {x : α} {p : G.Walk x x} (hp : p.IsHamiltonianCycle) :
    p.IsCycle := hp.1

/-- An alternating Hamiltonian path of `G` under `c`. -/
def IsAlternatingHamiltonianPath {x y : α} (p : G.Walk x y) (c : E(G) → κ) : Prop :=
  p.IsAlternatingPath c ∧ p.vertexSet = V(G)

theorem isAlternatingHamiltonianPath_def {x y : α} (p : G.Walk x y) (c : E(G) → κ) :
    p.IsAlternatingHamiltonianPath c ↔ p.IsAlternatingPath c ∧ p.vertexSet = V(G) := Iff.rfl

/-- An alternating Hamiltonian cycle of `G` under `c`. -/
def IsAlternatingHamiltonianCycle {x : α} (p : G.Walk x x) (c : E(G) → κ) : Prop :=
  p.IsAlternatingCycle c ∧ p.vertexSet = V(G)

theorem isAlternatingHamiltonianCycle_def {x : α} (p : G.Walk x x) (c : E(G) → κ) :
    p.IsAlternatingHamiltonianCycle c ↔ p.IsAlternatingCycle c ∧ p.vertexSet = V(G) := Iff.rfl

@[simp]
theorem isHamiltonianPath_reverse {x y : α} (p : G.Walk x y) :
    p.reverse.IsHamiltonianPath ↔ p.IsHamiltonianPath := by
  simp [IsHamiltonianPath]

@[simp]
theorem isHamiltonianCycle_reverse {x : α} (p : G.Walk x x) :
    p.reverse.IsHamiltonianCycle ↔ p.IsHamiltonianCycle := by
  simp [IsHamiltonianCycle]

@[simp]
theorem isAlternatingHamiltonianPath_reverse {x y : α} (p : G.Walk x y) (c : E(G) → κ) :
    p.reverse.IsAlternatingHamiltonianPath c ↔ p.IsAlternatingHamiltonianPath c := by
  simp [IsAlternatingHamiltonianPath]

@[simp]
theorem isAlternatingHamiltonianCycle_reverse {x : α} (p : G.Walk x x) (c : E(G) → κ) :
    p.reverse.IsAlternatingHamiltonianCycle c ↔ p.IsAlternatingHamiltonianCycle c := by
  simp [IsAlternatingHamiltonianCycle]

@[simp]
theorem isAlternatingHamiltonianCycle_copy {x x' : α} (p : G.Walk x x) (hx : x = x')
    (c : E(G) → κ) :
    (p.copy hx hx).IsAlternatingHamiltonianCycle c ↔ p.IsAlternatingHamiltonianCycle c := by
  simp [IsAlternatingHamiltonianCycle]

end Walk

section CycleFactor

variable {α : Type u} {β : Type v} {κ : Type w} (G : Graph α β)

/-- `G` has an alternating Hamiltonian cycle under coloring `c`. -/
def HasAlternatingHamiltonianCycle (c : E(G) → κ) : Prop :=
  ∃ x : α, ∃ p : G.Walk x x, p.IsAlternatingHamiltonianCycle c

theorem hasAlternatingHamiltonianCycle_def (c : E(G) → κ) :
    G.HasAlternatingHamiltonianCycle c ↔
      ∃ x : α, ∃ p : G.Walk x x, p.IsAlternatingHamiltonianCycle c := Iff.rfl

/-- A finite family of cycles `Cᵢ` (with basepoints `xᵢ`) forms a cycle factor of `G` if their
vertex sets are pairwise disjoint and their union equals `V(G)`. -/
def IsCycleFactor {k : ℕ} (x : Fin k → α) (C : ∀ i : Fin k, G.Walk (x i) (x i)) : Prop :=
  (∀ i : Fin k, (C i).IsCycle) ∧
    (∀ i j : Fin k, i ≠ j → Disjoint (C i).vertexSet (C j).vertexSet) ∧
    (⋃ i : Fin k, (C i).vertexSet) = V(G)

theorem isCycleFactor_def {k : ℕ} (x : Fin k → α) (C : ∀ i : Fin k, G.Walk (x i) (x i)) :
    G.IsCycleFactor x C ↔
      (∀ i : Fin k, (C i).IsCycle) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (C i).vertexSet (C j).vertexSet) ∧
      (⋃ i : Fin k, (C i).vertexSet) = V(G) := Iff.rfl

@[simp]
theorem isCycleFactor_fin_zero (x : Fin 0 → α) (C : ∀ i : Fin 0, G.Walk (x i) (x i)) :
    G.IsCycleFactor x C ↔ V(G) = ∅ := by
  simp [IsCycleFactor, eq_comm]

/-- A finite family of alternating cycles `Cᵢ` forms an alternating cycle factor of `(G, c)` if
their vertex sets partition `V(G)`. -/
def IsAlternatingCycleFactor (c : E(G) → κ) {k : ℕ} (x : Fin k → α)
    (C : ∀ i : Fin k, G.Walk (x i) (x i)) : Prop :=
  (∀ i : Fin k, (C i).IsAlternatingCycle c) ∧
    (∀ i j : Fin k, i ≠ j → Disjoint (C i).vertexSet (C j).vertexSet) ∧
    (⋃ i : Fin k, (C i).vertexSet) = V(G)

theorem isAlternatingCycleFactor_def (c : E(G) → κ) {k : ℕ} (x : Fin k → α)
    (C : ∀ i : Fin k, G.Walk (x i) (x i)) :
    G.IsAlternatingCycleFactor c x C ↔
      (∀ i : Fin k, (C i).IsAlternatingCycle c) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (C i).vertexSet (C j).vertexSet) ∧
      (⋃ i : Fin k, (C i).vertexSet) = V(G) := Iff.rfl

@[simp]
theorem isAlternatingCycleFactor_fin_zero (c : E(G) → κ) (x : Fin 0 → α)
    (C : ∀ i : Fin 0, G.Walk (x i) (x i)) :
    G.IsAlternatingCycleFactor c x C ↔ V(G) = ∅ := by
  simp [IsAlternatingCycleFactor, eq_comm]

/-- Every alternating cycle factor is a cycle factor. -/
theorem IsAlternatingCycleFactor.isCycleFactor {G : Graph α β} {c : E(G) → κ} {k : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C) : G.IsCycleFactor x C :=
  ⟨fun i ↦ (hF.1 i).isCycle, hF.2.1, hF.2.2⟩

/-- Any graph admitting a cycle factor has a finite vertex set. -/
theorem IsCycleFactor.finite_vertexSet {G : Graph α β} {k : ℕ} {x : Fin k → α}
    {C : ∀ i : Fin k, G.Walk (x i) (x i)} (hF : G.IsCycleFactor x C) : V(G).Finite := by
  rw [← hF.2.2]
  exact Set.finite_iUnion fun i ↦ (C i).vertexSet_finite

/-- Any graph admitting an alternating cycle factor has a finite vertex set. -/
theorem IsAlternatingCycleFactor.finite_vertexSet {G : Graph α β} {c : E(G) → κ} {k : ℕ}
    {x : Fin k → α} {C : ∀ i : Fin k, G.Walk (x i) (x i)}
    (hF : G.IsAlternatingCycleFactor c x C) : V(G).Finite :=
  hF.isCycleFactor.finite_vertexSet

/-- `G` admits a cycle factor. -/
def HasCycleFactor : Prop :=
  ∃ (k : ℕ) (x : Fin k → α) (C : ∀ i : Fin k, G.Walk (x i) (x i)), G.IsCycleFactor x C

theorem hasCycleFactor_def :
    G.HasCycleFactor ↔
      ∃ (k : ℕ) (x : Fin k → α) (C : ∀ i : Fin k, G.Walk (x i) (x i)), G.IsCycleFactor x C :=
  Iff.rfl

/-- `(G, c)` admits an alternating cycle factor. -/
def HasAlternatingCycleFactor (c : E(G) → κ) : Prop :=
  ∃ (k : ℕ) (x : Fin k → α) (C : ∀ i : Fin k, G.Walk (x i) (x i)),
    G.IsAlternatingCycleFactor c x C

theorem hasAlternatingCycleFactor_def (c : E(G) → κ) :
    G.HasAlternatingCycleFactor c ↔
      ∃ (k : ℕ) (x : Fin k → α) (C : ∀ i : Fin k, G.Walk (x i) (x i)),
        G.IsAlternatingCycleFactor c x C := Iff.rfl

/-- Any graph with an alternating cycle factor has a finite vertex set. -/
theorem HasAlternatingCycleFactor.finite_vertexSet {G : Graph α β} {c : E(G) → κ}
    (hF : G.HasAlternatingCycleFactor c) : V(G).Finite := by
  obtain ⟨_, _, _, h⟩ := hF
  exact h.finite_vertexSet

/-- Every graph with an alternating Hamiltonian cycle admits an alternating cycle factor. -/
theorem HasAlternatingHamiltonianCycle.hasAlternatingCycleFactor {G : Graph α β} {c : E(G) → κ}
    (h : G.HasAlternatingHamiltonianCycle c) : G.HasAlternatingCycleFactor c := by
  obtain ⟨x, C, hC, hV⟩ := h
  refine ⟨1, fun _ ↦ x, fun _ ↦ C, fun _ ↦ hC, fun i j hij ↦ ?_, ?_⟩
  · exact (hij (Subsingleton.elim i j)).elim
  · rw [Set.iUnion_const]; exact hV

/-- An alternating cycle `C` is an alternating Hamiltonian cycle iff the singleton family `{C}`
is an alternating cycle factor of `(G, c)`. -/
theorem isAlternatingHamiltonianCycle_iff_isAlternatingCycleFactor_one {G : Graph α β}
    {c : E(G) → κ} {x : α} (C : G.Walk x x) :
    C.IsAlternatingHamiltonianCycle c ↔
      G.IsAlternatingCycleFactor c (fun _ : Fin 1 ↦ x) (fun _ ↦ C) := by
  simp only [Walk.isAlternatingHamiltonianCycle_def, isAlternatingCycleFactor_def]
  have hu : (⋃ _ : Fin 1, C.vertexSet) = C.vertexSet := Set.iUnion_const C.vertexSet
  constructor
  · rintro ⟨hC, hV⟩
    exact ⟨fun _ ↦ hC, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, hu.trans hV⟩
  · rintro ⟨hC, _, hV⟩
    exact ⟨hC 0, hu.symm.trans hV⟩

end CycleFactor

/-! ### Closed-alternating condition (`IsClosedAlternating`) -/

section ClosedAlternating

variable {α : Type u} {β : Type v}

/-- An alternating `3`-path `p` from `x₁` to `x₄` is closed-alternating if there exist vertices
`y, w ∈ V(G)` such that `(x₁, y, w, x₄, x₁)` is an alternating `4`-cycle in `(G, c)`. -/
def Walk.IsClosedAlternatingThreePath {G : Graph α β} {x₁ x₄ : α} (p : G.Walk x₁ x₄)
    (c : G.TwoEdgeColoring) : Prop :=
  p.IsAlternatingPath c ∧ p.length = 3 ∧
    ∃ (y w : α) (C : G.Walk x₁ x₁),
      C.IsAlternatingCycle c ∧ C.length = 4 ∧
        C.cycVert 1 = y ∧ C.cycVert 2 = w ∧ C.cycVert 3 = x₄

theorem Walk.isClosedAlternatingThreePath_def {G : Graph α β} {x₁ x₄ : α} (p : G.Walk x₁ x₄)
    (c : G.TwoEdgeColoring) :
    p.IsClosedAlternatingThreePath c ↔
      p.IsAlternatingPath c ∧ p.length = 3 ∧
        ∃ (y w : α) (C : G.Walk x₁ x₁),
          C.IsAlternatingCycle c ∧ C.length = 4 ∧
            C.cycVert 1 = y ∧ C.cycVert 2 = w ∧ C.cycVert 3 = x₄ :=
  Iff.rfl

/-- `(G, c)` is closed-alternating if every alternating `3`-path is closed-alternating. -/
def IsClosedAlternating (G : Graph α β) (c : G.TwoEdgeColoring) : Prop :=
  ∀ {x₁ x₄ : α} (p : G.Walk x₁ x₄), p.IsAlternatingPath c → p.length = 3 →
    p.IsClosedAlternatingThreePath c

theorem isClosedAlternating_def (G : Graph α β) (c : G.TwoEdgeColoring) :
    G.IsClosedAlternating c ↔
      ∀ {x₁ x₄ : α} (p : G.Walk x₁ x₄), p.IsAlternatingPath c → p.length = 3 →
        p.IsClosedAlternatingThreePath c :=
  Iff.rfl

end ClosedAlternating

end Graph
