module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Tactic.FinCases

/-!
# Complemented, Uniquely Complemented Graphs, and Graph Cores

General theory of orthogonal vertex pairs (triangle-free edges), complemented and uniquely
complemented graphs, the unique-complement involution, graph cycle cores, and clique-number
bounds on infinite graphs:

1. **Orthogonality**: `SimpleGraph.IsOrthogonal` (`u ⊥ v` iff `u ~ v` and `u, v` share no common
   neighbor, equivalently the edge `s(u, v)` belongs to no simple $3$-cycle),
   neighborhood-disjointness, symmetry, irreflexivity, and isomorphism invariance.
2. **Complemented graph hierarchy**: `SimpleGraph.IsComplemented`,
   `SimpleGraph.IsUniquelyComplemented`, and `SimpleGraph.HasUniqueComplement`, the equivalence
   between pairwise-distinct and arbitrary uniqueness of neighbor sets, the deduction
   `HasUniqueComplement.isUniquelyComplemented`, the involution `HasUniqueComplement.complement`,
   and isomorphism invariance.
3. **Graph cores and clique-number bounds**: `SimpleGraph.coreSet`, `SimpleGraph.core`, empty-core
   characterization, $3$-cycle and $4$-cycle membership criteria, isomorphism transport, and
   `bddAbove_isNClique_of_cliqueNum_ne_zero` / `IsClique.card_le_cliqueNum_of_ne_zero` (removing
   `[Finite V]` whenever `G.cliqueNum ≠ 0`).
4. **Finite separation witnesses**: $K_2$ (unique complements, empty core), the $6$-vertex
   coronated triangle (unique complements, nonempty core), $C_4$ (uniquely complemented with full
   core, failing unique complements), $K_3$ (not complemented), and $P_4$ (complemented, not
   uniquely complemented).

## Main declarations

- `SimpleGraph.IsOrthogonal`, `SimpleGraph.isOrthogonal_def`, `SimpleGraph.isOrthogonal_iff`,
  `SimpleGraph.isOrthogonal_iff_disjoint_neighborSet`,
  `SimpleGraph.isOrthogonal_iff_adj_and_no_triangle`, `SimpleGraph.Iso.isOrthogonal_iff`.
- `SimpleGraph.IsComplemented`, `SimpleGraph.IsUniquelyComplemented`,
  `SimpleGraph.HasUniqueComplement`, `SimpleGraph.HasUniqueComplement.isUniquelyComplemented`,
  `SimpleGraph.HasUniqueComplement.complement`,
  `SimpleGraph.HasUniqueComplement.complement_complement`,
  `SimpleGraph.Iso.isComplemented_iff`, `SimpleGraph.Iso.isUniquelyComplemented_iff`,
  `SimpleGraph.Iso.hasUniqueComplement_iff`.
- `SimpleGraph.coreSet`, `SimpleGraph.core`, `SimpleGraph.coreSet_eq_empty_iff`,
  `SimpleGraph.mem_coreSet_of_isCycle_of_mem_support`, `SimpleGraph.mem_coreSet_of_triangle`,
  `SimpleGraph.mem_coreSet_of_four_cycle`, `SimpleGraph.Iso.coreIso`,
  `SimpleGraph.bddAbove_isNClique_of_cliqueNum_ne_zero`,
  `SimpleGraph.IsClique.card_le_cliqueNum_of_ne_zero`, `SimpleGraph.Iso.cliqueNum_eq`.

## References

* Anagha Khiste, Ganesh Tarte, Vinayak Joshi, *A Proof of the Conjecture on complemented
  zero-divisor graphs of semigroups*, arXiv:2604.15535 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Orthogonality -/

section Orthogonality

variable {V W : Type*}

/-- Two vertices `u` and `v` are *orthogonal* (`u ⊥ v`) in `G` if `G.Adj u v` and they share no
common neighbor. -/
@[expose] def IsOrthogonal (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w)

/-- Definitional expansion of `SimpleGraph.IsOrthogonal`. -/
theorem isOrthogonal_def (G : SimpleGraph V) (u v : V) :
    G.IsOrthogonal u v = (G.Adj u v ∧ ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w)) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsOrthogonal`. -/
@[grind =]
theorem isOrthogonal_iff {G : SimpleGraph V} {u v : V} :
    G.IsOrthogonal u v ↔ G.Adj u v ∧ ∀ w : V, ¬ (G.Adj u w ∧ G.Adj v w) :=
  Iff.rfl

/-- Vertices `u` and `v` are orthogonal iff they are adjacent and have disjoint neighborhoods. -/
theorem isOrthogonal_iff_disjoint_neighborSet {G : SimpleGraph V} {u v : V} :
    G.IsOrthogonal u v ↔ G.Adj u v ∧ Disjoint (G.neighborSet u) (G.neighborSet v) := by
  rw [SimpleGraph.isOrthogonal_iff, Set.disjoint_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w ⟨hu, hv⟩ ↦ h w ⟨hu, hv⟩, fun h w ⟨hu, hv⟩ ↦ h ⟨hu, hv⟩⟩

/-- Adjacent vertices `u` and `v` are orthogonal iff no simple $3$-cycle in `G` contains the edge
`s(u, v)`. -/
theorem isOrthogonal_iff_adj_and_no_triangle {G : SimpleGraph V} {u v : V} :
    G.IsOrthogonal u v ↔
      G.Adj u v ∧ ∀ w : G.Walk u u, w.IsCycle → w.length = 3 → s(u, v) ∉ w.edges := by
  rw [SimpleGraph.isOrthogonal_iff]
  refine and_congr_right fun huv ↦ ⟨fun hno w _ hlen hedge ↦ ?_, fun hnotri z ⟨huz, hvz⟩ ↦ ?_⟩
  · have hstep : ∀ (p : G.Walk u u), p.length = 3 →
        ∃ (a b : V) (h₁ : G.Adj u a) (h₂ : G.Adj a b) (h₃ : G.Adj b u),
          p = .cons h₁ (.cons h₂ (.cons h₃ .nil)) := by
      intro p hp
      cases p with
      | nil => simp at hp
      | cons h₁ p₁ =>
        cases p₁ with
        | nil => simp at hp
        | cons h₂ p₂ =>
          cases p₂ with
          | nil => simp at hp
          | cons h₃ p₃ =>
            cases p₃ with
            | cons _ _ => simp at hp
            | nil => exact ⟨_, _, h₁, h₂, h₃, rfl⟩
    obtain ⟨a, b, h₁, h₂, h₃, rfl⟩ := hstep w hlen
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hedge
    rcases hedge with he | he | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hno b ⟨h₃.symm, h₂⟩
      · exact h₁.ne rfl
    · have humem : u ∈ s(a, b) := he ▸ Sym2.mem_mk_left u v
      simp only [Sym2.mem_iff] at humem
      rcases humem with rfl | rfl
      · exact h₁.ne rfl
      · exact h₃.ne rfl
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact h₃.ne rfl
      · exact hno a ⟨h₁, h₂.symm⟩
  · have hcyc : (Walk.cons huv (Walk.cons hvz (Walk.cons huz.symm .nil))).IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by simp⟩
      rw [Walk.isPath_def]
      simp [hvz.ne, huz.ne.symm, huv.ne.symm]
    exact hnotri _ hcyc rfl (by simp)

/-- Orthogonality implies adjacency. -/
theorem IsOrthogonal.adj {G : SimpleGraph V} {u v : V} (h : G.IsOrthogonal u v) : G.Adj u v :=
  h.1

/-- Orthogonal vertices are distinct. -/
theorem IsOrthogonal.ne {G : SimpleGraph V} {u v : V} (h : G.IsOrthogonal u v) : u ≠ v :=
  h.1.ne

/-- Symmetry of orthogonality. -/
@[symm]
theorem IsOrthogonal.symm {G : SimpleGraph V} {u v : V} (h : G.IsOrthogonal u v) :
    G.IsOrthogonal v u :=
  ⟨h.1.symm, fun w ⟨hvw, huw⟩ ↦ h.2 w ⟨huw, hvw⟩⟩

/-- Orthogonality is symmetric. -/
theorem isOrthogonal_comm {G : SimpleGraph V} {u v : V} :
    G.IsOrthogonal u v ↔ G.IsOrthogonal v u :=
  ⟨IsOrthogonal.symm, IsOrthogonal.symm⟩

/-- No vertex is orthogonal to itself. -/
theorem IsOrthogonal.irrefl {G : SimpleGraph V} (u : V) : ¬ G.IsOrthogonal u u :=
  fun h ↦ h.ne rfl

/-- If `u ⊥ v` and `u ~ w`, then `¬ G.Adj v w`. -/
theorem IsOrthogonal.not_adj_of_adj_left {G : SimpleGraph V} {u v w : V}
    (h : G.IsOrthogonal u v) (huw : G.Adj u w) : ¬ G.Adj v w :=
  fun hvw ↦ h.2 w ⟨huw, hvw⟩

/-- If `u ⊥ v` and `v ~ w`, then `¬ G.Adj u w`. -/
theorem IsOrthogonal.not_adj_of_adj_right {G : SimpleGraph V} {u v w : V}
    (h : G.IsOrthogonal u v) (hvw : G.Adj v w) : ¬ G.Adj u w :=
  fun huw ↦ h.2 w ⟨huw, hvw⟩

/-- Orthogonal vertices have disjoint neighborhoods. -/
theorem IsOrthogonal.disjoint_neighborSet {G : SimpleGraph V} {u v : V}
    (h : G.IsOrthogonal u v) : Disjoint (G.neighborSet u) (G.neighborSet v) :=
  (isOrthogonal_iff_disjoint_neighborSet.mp h).2

/-- Graph isomorphisms preserve and reflect orthogonality. -/
@[simp]
theorem Iso.isOrthogonal_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {u v : V} :
    H.IsOrthogonal (e u) (e v) ↔ G.IsOrthogonal u v := by
  rw [SimpleGraph.isOrthogonal_iff, SimpleGraph.isOrthogonal_iff, e.map_adj_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w ⟨huw, hvw⟩ ↦ h (e w) ?_, fun h x ⟨hux, hvx⟩ ↦ ?_⟩
  · exact ⟨e.map_adj_iff.mpr huw, e.map_adj_iff.mpr hvw⟩
  · have h1 : G.Adj u (e.symm x) := by simpa using e.symm.map_adj_iff.mpr hux
    have h2 : G.Adj v (e.symm x) := by simpa using e.symm.map_adj_iff.mpr hvx
    exact h (e.symm x) ⟨h1, h2⟩

end Orthogonality

/-! ### 2. Complemented and Uniquely Complemented Graphs -/

section ComplementedClasses

variable {V W : Type*}

/-- A graph `G` is *complemented* if every vertex `u` has at least one orthogonal vertex `v`. -/
@[expose] def IsComplemented (G : SimpleGraph V) : Prop :=
  ∀ u : V, ∃ v : V, G.IsOrthogonal u v

/-- Definitional expansion of `SimpleGraph.IsComplemented`. -/
theorem isComplemented_def (G : SimpleGraph V) :
    G.IsComplemented = ∀ u : V, ∃ v : V, G.IsOrthogonal u v :=
  rfl

/-- Logical characterization of `SimpleGraph.IsComplemented`. -/
@[grind =]
theorem isComplemented_iff (G : SimpleGraph V) :
    G.IsComplemented ↔ ∀ u : V, ∃ v : V, G.IsOrthogonal u v :=
  Iff.rfl

/-- A graph `G` is *uniquely complemented* if it is complemented and any two complements `v, w`
of a vertex `u` have identical neighborhoods `G.neighborSet v = G.neighborSet w`. -/
@[expose] def IsUniquelyComplemented (G : SimpleGraph V) : Prop :=
  G.IsComplemented ∧ ∀ ⦃u v w : V⦄, G.IsOrthogonal u v → G.IsOrthogonal u w →
    G.neighborSet v = G.neighborSet w

/-- Definitional expansion of `SimpleGraph.IsUniquelyComplemented`. -/
theorem isUniquelyComplemented_def (G : SimpleGraph V) :
    G.IsUniquelyComplemented =
      (G.IsComplemented ∧ ∀ ⦃u v w : V⦄, G.IsOrthogonal u v → G.IsOrthogonal u w →
        G.neighborSet v = G.neighborSet w) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsUniquelyComplemented`. -/
@[grind =]
theorem isUniquelyComplemented_iff (G : SimpleGraph V) :
    G.IsUniquelyComplemented ↔
      G.IsComplemented ∧ ∀ ⦃u v w : V⦄, G.IsOrthogonal u v → G.IsOrthogonal u w →
        G.neighborSet v = G.neighborSet w :=
  Iff.rfl

/-- Equivalence with the pairwise-distinct formulation of unique complementation. -/
theorem isUniquelyComplemented_iff_pairwise_ne (G : SimpleGraph V) :
    G.IsUniquelyComplemented ↔
      G.IsComplemented ∧
        ∀ ⦃u v w : V⦄, u ≠ v → u ≠ w → v ≠ w →
          G.IsOrthogonal u v → G.IsOrthogonal u w → G.neighborSet v = G.neighborSet w := by
  refine ⟨fun ⟨hc, hu⟩ ↦ ⟨hc, fun _ _ _ _ _ _ huv huw ↦ hu huv huw⟩,
    fun ⟨hc, hu⟩ ↦ ⟨hc, fun u v w huv huw ↦ ?_⟩⟩
  by_cases hvw : v = w
  · subst hvw; rfl
  · exact hu huv.ne huw.ne hvw huv huw

/-- Every uniquely complemented graph is complemented. -/
theorem IsUniquelyComplemented.isComplemented {G : SimpleGraph V}
    (h : G.IsUniquelyComplemented) : G.IsComplemented :=
  h.1

/-- A graph `G` satisfies `HasUniqueComplement` if every vertex `u` has a unique orthogonal
partner `v`. -/
@[expose] def HasUniqueComplement (G : SimpleGraph V) : Prop :=
  ∀ u : V, ∃! v : V, G.IsOrthogonal u v

/-- Definitional expansion of `SimpleGraph.HasUniqueComplement`. -/
theorem hasUniqueComplement_def (G : SimpleGraph V) :
    G.HasUniqueComplement = ∀ u : V, ∃! v : V, G.IsOrthogonal u v :=
  rfl

/-- Logical characterization of `SimpleGraph.HasUniqueComplement`. -/
@[grind =]
theorem hasUniqueComplement_iff (G : SimpleGraph V) :
    G.HasUniqueComplement ↔ ∀ u : V, ∃! v : V, G.IsOrthogonal u v :=
  Iff.rfl

/-- Equivalent decomposition of `HasUniqueComplement` into complementedness and uniqueness. -/
theorem hasUniqueComplement_iff_isComplemented_and_unique (G : SimpleGraph V) :
    G.HasUniqueComplement ↔
      G.IsComplemented ∧ ∀ ⦃u v w : V⦄, G.IsOrthogonal u v → G.IsOrthogonal u w → v = w := by
  refine ⟨fun h ↦ ⟨fun u ↦ (h u).exists, fun u v w huv huw ↦ (h u).unique huv huw⟩,
    fun ⟨hc, hu⟩ u ↦ let ⟨v, hv⟩ := hc u; ⟨v, hv, fun w hw ↦ hu hw hv⟩⟩

/-- If every vertex of `G` has a unique complement, then `G` is complemented. -/
theorem HasUniqueComplement.isComplemented {G : SimpleGraph V} (h : G.HasUniqueComplement) :
    G.IsComplemented :=
  fun u ↦ (h u).exists

/-- If every vertex of `G` has a unique complement, then `G` is uniquely complemented. -/
theorem HasUniqueComplement.isUniquelyComplemented {G : SimpleGraph V}
    (h : G.HasUniqueComplement) : G.IsUniquelyComplemented :=
  ⟨h.isComplemented, fun u v w huv huw ↦ by rw [(h u).unique huv huw]⟩

/-- The unique complement `h.complement u` of a vertex `u` when `h : G.HasUniqueComplement`. -/
noncomputable def HasUniqueComplement.complement {G : SimpleGraph V} (h : G.HasUniqueComplement)
    (u : V) : V :=
  (h u).choose

/-- Every vertex is orthogonal to its unique complement. -/
@[simp]
theorem HasUniqueComplement.isOrthogonal_complement {G : SimpleGraph V}
    (h : G.HasUniqueComplement) (u : V) : G.IsOrthogonal u (h.complement u) :=
  (h u).choose_spec.1

/-- Every vertex is adjacent to its unique complement. -/
theorem HasUniqueComplement.adj_complement {G : SimpleGraph V} (h : G.HasUniqueComplement)
    (u : V) : G.Adj u (h.complement u) :=
  (h.isOrthogonal_complement u).adj

/-- No vertex equals its unique complement. -/
theorem HasUniqueComplement.complement_ne {G : SimpleGraph V} (h : G.HasUniqueComplement)
    (u : V) : h.complement u ≠ u :=
  (h.isOrthogonal_complement u).ne.symm

/-- Characterization `h.complement u = v ↔ G.IsOrthogonal u v`. -/
theorem HasUniqueComplement.complement_eq_iff {G : SimpleGraph V} (h : G.HasUniqueComplement)
    {u v : V} : h.complement u = v ↔ G.IsOrthogonal u v :=
  ⟨fun heq ↦ heq ▸ h.isOrthogonal_complement u, fun huv ↦ ((h u).choose_spec.2 v huv).symm⟩

/-- Taking unique complements is an involution: `(u⊥)⊥ = u`. -/
@[simp]
theorem HasUniqueComplement.complement_complement {G : SimpleGraph V}
    (h : G.HasUniqueComplement) (u : V) : h.complement (h.complement u) = u :=
  h.complement_eq_iff.mpr (h.isOrthogonal_complement u).symm

/-- `HasUniqueComplement.complement` is injective. -/
theorem HasUniqueComplement.complement_injective {G : SimpleGraph V}
    (h : G.HasUniqueComplement) : Function.Injective h.complement :=
  Function.LeftInverse.injective h.complement_complement

/-- `HasUniqueComplement.complement` is surjective. -/
theorem HasUniqueComplement.complement_surjective {G : SimpleGraph V}
    (h : G.HasUniqueComplement) : Function.Surjective h.complement :=
  Function.RightInverse.surjective h.complement_complement

/-- `HasUniqueComplement.complement` is bijective. -/
theorem HasUniqueComplement.complement_bijective {G : SimpleGraph V}
    (h : G.HasUniqueComplement) : Function.Bijective h.complement :=
  ⟨h.complement_injective, h.complement_surjective⟩

/-- Graph isomorphisms preserve and reflect `IsComplemented`. -/
theorem Iso.isComplemented_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsComplemented ↔ H.IsComplemented := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, hv⟩ := h (e.symm w)
    exact ⟨e v, by simpa using (e.isOrthogonal_iff).mpr hv⟩
  · obtain ⟨w, hw⟩ := h (e v)
    exact ⟨e.symm w, (e.isOrthogonal_iff).mp (by simpa using hw)⟩

private lemma neighborSet_eq_of_map_neighborSet_eq {A B : Type*}
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} (φ : G₁ ≃g G₂) {a₁ a₂ : A}
    (hEq : G₂.neighborSet (φ a₁) = G₂.neighborSet (φ a₂)) :
    G₁.neighborSet a₁ = G₁.neighborSet a₂ := by
  ext x
  have hx := congrArg (fun S ↦ φ x ∈ S) hEq
  simpa only [mem_neighborSet, φ.map_adj_iff, eq_iff_iff] using hx

/-- Graph isomorphisms preserve and reflect `IsUniquelyComplemented`. -/
theorem Iso.isUniquelyComplemented_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsUniquelyComplemented ↔ H.IsUniquelyComplemented := by
  refine ⟨fun ⟨hc, hu⟩ ↦ ⟨(e.isComplemented_iff).mp hc, fun x y z hxy hxz ↦ ?_⟩,
    fun ⟨hc, hu⟩ ↦ ⟨(e.isComplemented_iff).mpr hc, fun u v w huv huw ↦ ?_⟩⟩
  · have hxy' : G.IsOrthogonal (e.symm x) (e.symm y) :=
      (e.symm.isOrthogonal_iff).mpr (by simpa using hxy)
    have hxz' : G.IsOrthogonal (e.symm x) (e.symm z) :=
      (e.symm.isOrthogonal_iff).mpr (by simpa using hxz)
    exact neighborSet_eq_of_map_neighborSet_eq e.symm (hu hxy' hxz')
  · exact neighborSet_eq_of_map_neighborSet_eq e
      (hu ((e.isOrthogonal_iff).mpr huv) ((e.isOrthogonal_iff).mpr huw))

/-- Graph isomorphisms preserve and reflect `HasUniqueComplement`. -/
theorem Iso.hasUniqueComplement_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasUniqueComplement ↔ H.HasUniqueComplement := by
  rw [hasUniqueComplement_iff_isComplemented_and_unique,
    hasUniqueComplement_iff_isComplemented_and_unique]
  refine and_congr e.isComplemented_iff ⟨fun hu x y z hxy hxz ↦ ?_, fun hu u v w huv huw ↦ ?_⟩
  · have hxy' : G.IsOrthogonal (e.symm x) (e.symm y) :=
      (e.symm.isOrthogonal_iff).mpr (by simpa using hxy)
    have hxz' : G.IsOrthogonal (e.symm x) (e.symm z) :=
      (e.symm.isOrthogonal_iff).mpr (by simpa using hxz)
    exact e.symm.injective (hu hxy' hxz')
  · exact e.injective (hu ((e.isOrthogonal_iff).mpr huv) ((e.isOrthogonal_iff).mpr huw))

/-- Graph isomorphisms commute with taking unique complements. -/
theorem Iso.map_complement {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.HasUniqueComplement) (u : V) :
    e (hG.complement u) = ((e.hasUniqueComplement_iff).mp hG).complement (e u) := by
  symm
  exact (((e.hasUniqueComplement_iff).mp hG).complement_eq_iff).mpr
    ((e.isOrthogonal_iff).mpr (hG.isOrthogonal_complement u))

end ComplementedClasses

/-! ### 3. Graph Cores and Clique Number Bounds -/

section CoreAndCliqueNum

variable {V W : Type*}

/-- The set of vertices of `G` that belong to at least one simple cycle. -/
@[expose] def coreSet (G : SimpleGraph V) : Set V :=
  {v : V | ∃ w : G.Walk v v, w.IsCycle}

/-- Definitional expansion of `SimpleGraph.coreSet`. -/
theorem coreSet_def (G : SimpleGraph V) :
    G.coreSet = {v : V | ∃ w : G.Walk v v, w.IsCycle} :=
  rfl

/-- Membership characterization for `SimpleGraph.coreSet`. -/
@[simp, grind =]
theorem mem_coreSet_iff {G : SimpleGraph V} {v : V} :
    v ∈ G.coreSet ↔ ∃ w : G.Walk v v, w.IsCycle :=
  Iff.rfl

/-- The core of `G`: the subgraph induced on all vertices contained in some cycle. -/
@[expose] def core (G : SimpleGraph V) : SimpleGraph G.coreSet :=
  G.induce G.coreSet

/-- Definitional expansion of `SimpleGraph.core`. -/
theorem core_def (G : SimpleGraph V) : G.core = G.induce G.coreSet := rfl

/-- Adjacency characterization for `SimpleGraph.core`. -/
@[simp, grind =]
theorem core_adj {G : SimpleGraph V} {u v : G.coreSet} :
    G.core.Adj u v ↔ G.Adj u.val v.val :=
  Iff.rfl

/-- `G.coreSet` is empty iff `G` contains no simple cycles. -/
theorem coreSet_eq_empty_iff (G : SimpleGraph V) :
    G.coreSet = ∅ ↔ ∀ ⦃u : V⦄ (w : G.Walk u u), ¬ w.IsCycle := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h u w hw ↦ h u ⟨w, hw⟩, fun h v ⟨w, hw⟩ ↦ h w hw⟩

/-- `G.coreSet` is nonempty iff `G` contains at least one simple cycle. -/
theorem nonempty_coreSet_iff (G : SimpleGraph V) :
    G.coreSet.Nonempty ↔ ∃ (u : V) (w : G.Walk u u), w.IsCycle := by
  rw [← Set.ne_empty_iff_nonempty, ne_eq, coreSet_eq_empty_iff]
  push Not
  rfl

/-- Any vertex appearing in the support of a simple cycle belongs to `G.coreSet`. -/
theorem mem_coreSet_of_isCycle_of_mem_support {G : SimpleGraph V} {u v : V} {w : G.Walk u u}
    (hw : w.IsCycle) (hv : v ∈ w.support) : v ∈ G.coreSet := by
  classical
  exact ⟨w.rotate v hv, hw.rotate hv⟩

/-- Any vertex belonging to a triangle `u ~ v ~ z ~ u` lies in `G.coreSet`. -/
theorem mem_coreSet_of_triangle {G : SimpleGraph V} {u v z : V}
    (huv : G.Adj u v) (hvz : G.Adj v z) (hzu : G.Adj z u) : u ∈ G.coreSet := by
  refine ⟨Walk.cons huv (Walk.cons hvz (Walk.cons hzu .nil)), ?_⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp⟩
  rw [Walk.isPath_def]
  simp [hvz.ne, hzu.ne, huv.ne.symm]

/-- Any vertex belonging to a $4$-cycle `u₁ ~ u₂ ~ u₃ ~ u₄ ~ u₁` (`u₁ ≠ u₃`, `u₂ ≠ u₄`) lies
in `G.coreSet`. -/
theorem mem_coreSet_of_four_cycle {G : SimpleGraph V} {u₁ u₂ u₃ u₄ : V}
    (h13 : u₁ ≠ u₃) (h24 : u₂ ≠ u₄)
    (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃) (h34 : G.Adj u₃ u₄) (h41 : G.Adj u₄ u₁) :
    u₁ ∈ G.coreSet := by
  refine ⟨Walk.cons h12 (Walk.cons h23 (Walk.cons h34 (Walk.cons h41 .nil))), ?_⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp⟩
  rw [Walk.isPath_def]
  simp [h23.ne, h24, h12.ne.symm, h34.ne, h13.symm, h41.ne]

/-- Graph isomorphisms preserve and reflect `coreSet` membership. -/
theorem Iso.mem_coreSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {v : V} :
    e v ∈ H.coreSet ↔ v ∈ G.coreSet := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨w.map e.toHom, hw.map e.injective⟩⟩
  refine ⟨(w.map e.symm.toHom).copy (e.symm_apply_apply v) (e.symm_apply_apply v), ?_⟩
  rw [Walk.isCycle_copy]
  exact hw.map e.symm.injective

/-- Graph isomorphisms map `G.coreSet` onto `H.coreSet`. -/
theorem Iso.image_coreSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    e '' G.coreSet = H.coreSet := by
  ext w
  refine ⟨fun ⟨v, hv, hev⟩ ↦ hev ▸ (e.mem_coreSet_iff).mpr hv, fun hw ↦ ?_⟩
  have hw' : e (e.symm w) ∈ H.coreSet := by simpa using hw
  exact ⟨e.symm w, (e.mem_coreSet_iff).mp hw', e.apply_symm_apply w⟩

/-- A graph isomorphism `e : G ≃g H` restricts to a core isomorphism `G.core ≃g H.core`. -/
def Iso.coreIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.core ≃g H.core where
  toFun v := ⟨e v.val, (e.mem_coreSet_iff).mpr v.property⟩
  invFun w := ⟨e.symm w.val, (e.mem_coreSet_iff).mp (by rw [e.apply_symm_apply]; exact w.property)⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.val)
  right_inv w := Subtype.ext (e.apply_symm_apply w.val)
  map_rel_iff' := e.map_rel_iff'

/-- On any graph (possibly infinite), `G.cliqueNum ≠ 0` implies that the set of clique sizes is
bounded above. -/
theorem bddAbove_isNClique_of_cliqueNum_ne_zero {G : SimpleGraph V} (hne : G.cliqueNum ≠ 0) :
    BddAbove {n : ℕ | ∃ s : Finset V, G.IsNClique n s} := by
  by_contra hnot
  exact hne (Nat.sSup_of_not_bddAbove hnot)

/-- On any graph with `G.cliqueNum ≠ 0`, every finite clique has cardinality at most
`G.cliqueNum`. -/
theorem IsClique.card_le_cliqueNum_of_ne_zero {G : SimpleGraph V} (hne : G.cliqueNum ≠ 0)
    {s : Finset V} (hs : G.IsClique (s : Set V)) : s.card ≤ G.cliqueNum :=
  le_csSup (bddAbove_isNClique_of_cliqueNum_ne_zero hne) ⟨s, hs, rfl⟩

/-- Graph isomorphisms preserve `SimpleGraph.cliqueNum`. -/
theorem Iso.cliqueNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueNum = H.cliqueNum := by
  classical
  have hset : {n : ℕ | ∃ s : Finset V, G.IsNClique n s} =
      {n : ℕ | ∃ t : Finset W, H.IsNClique n t} := by
    ext n
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨s.map e.toEquiv.toEmbedding, ?_, ?_⟩,
      fun ⟨t, ht⟩ ↦ ⟨t.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩⟩
    · intro x hx y hy hxy
      rw [Finset.coe_map, Set.mem_image] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact e.map_adj_iff.mpr (hs.isClique ha hb (fun h ↦ hxy (congrArg e h)))
    · simp [hs.card_eq]
    · intro x hx y hy hxy
      rw [Finset.coe_map, Set.mem_image] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact e.symm.map_adj_iff.mpr (ht.isClique ha hb (fun h ↦ hxy (congrArg e.symm h)))
    · simp [ht.card_eq]
  simp only [cliqueNum, hset]

end CoreAndCliqueNum

/-! ### 4. Finite Separation Witnesses -/

section Witnesses

/-- Non-vacuity witness: `K₂` (`⊤ : SimpleGraph (Fin 2)`) has unique complements. -/
theorem hasUniqueComplement_top_fin_two : (⊤ : SimpleGraph (Fin 2)).HasUniqueComplement := by
  intro u
  fin_cases u
  · refine ⟨1, ⟨by decide, fun w ⟨h0, h1⟩ ↦ by fin_cases w <;> simp_all⟩, fun v hv ↦ ?_⟩
    fin_cases v
    · exact absurd hv.ne (by decide)
    · rfl
  · refine ⟨0, ⟨by decide, fun w ⟨h0, h1⟩ ↦ by fin_cases w <;> simp_all⟩, fun v hv ↦ ?_⟩
    fin_cases v
    · rfl
    · exact absurd hv.ne (by decide)

/-- Non-tautology witness for `coreSet`: `K₂` contains no cycles, so its core is empty. -/
theorem coreSet_top_fin_two_eq_empty : (⊤ : SimpleGraph (Fin 2)).coreSet = ∅ := by
  rw [coreSet_eq_empty_iff]
  intro u w hw
  have hlen : 3 ≤ w.length := hw.three_le_length
  have hnodup : w.support.tail.Nodup := hw.support_nodup
  have hcard : w.support.tail.length ≤ Fintype.card (Fin 2) := hnodup.length_le_card
  have htail : w.support.tail.length = w.length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  simp only [Fintype.card_fin] at hcard
  omega

/-- Adjacency predicate for the $6$-vertex coronated triangle (`{0, 1, 2}` triangle with leaves
`3, 4, 5` attached to `0, 1, 2` respectively). -/
@[expose] def coronatedTriangleAdj (u v : Fin 6) : Prop :=
  (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
    (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2)

/-- Decidable adjacency for `coronatedTriangleAdj`. -/
instance instDecidableRelCoronatedTriangleAdj : DecidableRel coronatedTriangleAdj :=
  fun u v ↦ inferInstanceAs <| Decidable
    ((u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
      (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2))

/-- The $6$-vertex coronated triangle `K₃ ⊙ K₁`: a triangle `{0, 1, 2}` with one pendant leaf
attached to each triangle vertex. -/
@[expose] def coronatedTriangleGraph : SimpleGraph (Fin 6) where
  Adj := coronatedTriangleAdj
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> revert h <;> decide⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> revert h <;> decide⟩

/-- Decidable adjacency for `coronatedTriangleGraph`. -/
instance instDecidableRelCoronatedTriangleGraphAdj :
    DecidableRel coronatedTriangleGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (coronatedTriangleAdj u v))

/-- Positive witness separating `HasUniqueComplement` + nonempty `coreSet` from `K₂`: the
$6$-vertex coronated triangle has unique complements. -/
theorem hasUniqueComplement_coronatedTriangle :
    coronatedTriangleGraph.HasUniqueComplement := by
  intro u
  fin_cases u
  · refine ⟨3, ⟨by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩, fun v hv ↦ ?_⟩
    exact (by decide : ∀ v : Fin 6, coronatedTriangleGraph.Adj 0 v →
      (∀ w : Fin 6, ¬ (coronatedTriangleGraph.Adj 0 w ∧ coronatedTriangleGraph.Adj v w)) →
      v = 3) v hv.1 hv.2
  · refine ⟨4, ⟨by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩, fun v hv ↦ ?_⟩
    exact (by decide : ∀ v : Fin 6, coronatedTriangleGraph.Adj 1 v →
      (∀ w : Fin 6, ¬ (coronatedTriangleGraph.Adj 1 w ∧ coronatedTriangleGraph.Adj v w)) →
      v = 4) v hv.1 hv.2
  · refine ⟨5, ⟨by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩, fun v hv ↦ ?_⟩
    exact (by decide : ∀ v : Fin 6, coronatedTriangleGraph.Adj 2 v →
      (∀ w : Fin 6, ¬ (coronatedTriangleGraph.Adj 2 w ∧ coronatedTriangleGraph.Adj v w)) →
      v = 5) v hv.1 hv.2
  · refine ⟨0, ⟨by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩, fun v hv ↦ ?_⟩
    exact (by decide : ∀ v : Fin 6, coronatedTriangleGraph.Adj 3 v →
      (∀ w : Fin 6, ¬ (coronatedTriangleGraph.Adj 3 w ∧ coronatedTriangleGraph.Adj v w)) →
      v = 0) v hv.1 hv.2
  · refine ⟨1, ⟨by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩, fun v hv ↦ ?_⟩
    exact (by decide : ∀ v : Fin 6, coronatedTriangleGraph.Adj 4 v →
      (∀ w : Fin 6, ¬ (coronatedTriangleGraph.Adj 4 w ∧ coronatedTriangleGraph.Adj v w)) →
      v = 1) v hv.1 hv.2
  · refine ⟨2, ⟨by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩, fun v hv ↦ ?_⟩
    exact (by decide : ∀ v : Fin 6, coronatedTriangleGraph.Adj 5 v →
      (∀ w : Fin 6, ¬ (coronatedTriangleGraph.Adj 5 w ∧ coronatedTriangleGraph.Adj v w)) →
      v = 2) v hv.1 hv.2

/-- Vertex `0` of the $6$-vertex coronated triangle belongs to its cycle core. -/
theorem zero_mem_coreSet_coronatedTriangle : (0 : Fin 6) ∈ coronatedTriangleGraph.coreSet :=
  mem_coreSet_of_triangle (u := 0) (v := 1) (z := 2) (by decide) (by decide) (by decide)

/-- Witness: `cycleGraph 4` (`C₄`) is uniquely complemented. -/
theorem isUniquelyComplemented_cycleGraph_four :
    (cycleGraph 4).IsUniquelyComplemented := by
  refine ⟨fun u ↦ ?_, fun u v w ⟨huv, _⟩ ⟨huw, _⟩ ↦ ?_⟩
  · fin_cases u
    · exact ⟨1, by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩
    · exact ⟨2, by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩
    · exact ⟨3, by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩
    · exact ⟨0, by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩
  · ext x
    fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases x <;>
      revert huv huw <;> decide

/-- Separation witness: `cycleGraph 4` (`C₄`) is uniquely complemented yet fails
`HasUniqueComplement` (every vertex has two orthogonal neighbors with the same neighborhood). -/
theorem not_hasUniqueComplement_cycleGraph_four :
    ¬ (cycleGraph 4).HasUniqueComplement := by
  intro h
  have h1 : (cycleGraph 4).IsOrthogonal 0 1 :=
    ⟨by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩
  have h3 : (cycleGraph 4).IsOrthogonal 0 3 :=
    ⟨by decide, fun w hw ↦ by fin_cases w <;> revert hw <;> decide⟩
  exact absurd ((h 0).unique h1 h3) (by decide)

/-- Every vertex of `cycleGraph 4` (`C₄`) belongs to `coreSet`. -/
theorem coreSet_cycleGraph_four_eq_univ : (cycleGraph 4).coreSet = Set.univ := by
  ext u
  simp only [Set.mem_univ, iff_true]
  fin_cases u
  · exact mem_coreSet_of_four_cycle (u₁ := 0) (u₂ := 1) (u₃ := 2) (u₄ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact mem_coreSet_of_four_cycle (u₁ := 1) (u₂ := 2) (u₃ := 3) (u₄ := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact mem_coreSet_of_four_cycle (u₁ := 2) (u₂ := 3) (u₃ := 0) (u₄ := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact mem_coreSet_of_four_cycle (u₁ := 3) (u₂ := 0) (u₃ := 1) (u₄ := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Non-tautology witness: `K₃` (`⊤ : SimpleGraph (Fin 3)`) is not complemented. -/
theorem not_isComplemented_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsComplemented := by
  intro h
  obtain ⟨v, hv⟩ := h 0
  fin_cases v
  · exact hv.ne rfl
  · exact hv.2 2 (by decide)
  · exact hv.2 1 (by decide)

/-- Non-vacuity witness: `pathGraph 4` (`P₄`) is complemented. -/
theorem isComplemented_pathGraph_four : (pathGraph 4).IsComplemented := by
  intro u
  fin_cases u
  · exact ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  · exact ⟨0, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  · exact ⟨3, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  · exact ⟨2, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩

/-- Separation witness: `pathGraph 4` (`P₄`) is complemented yet not uniquely complemented. -/
theorem not_isUniquelyComplemented_pathGraph_four :
    ¬ (pathGraph 4).IsUniquelyComplemented := by
  intro ⟨_, hu⟩
  have h10 : (pathGraph 4).IsOrthogonal 1 0 :=
    ⟨by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  have h12 : (pathGraph 4).IsOrthogonal 1 2 :=
    ⟨by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  have h3 := congrArg (fun S : Set (Fin 4) ↦ (3 : Fin 4) ∈ S) (hu h10 h12)
  simp [pathGraph_adj] at h3

end Witnesses

end SimpleGraph
