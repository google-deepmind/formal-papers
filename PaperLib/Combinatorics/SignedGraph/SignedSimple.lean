module

public import PaperLib.Combinatorics.SignedGraph.Simple
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Signed Simple Graphs and Edge-Colored Templates

Foundational theory of signed simple graphs (`SignedSimpleGraph V`, consolidated as an alias of
`SimpleGraph.SignedGraph V`) on Mathlib's `SimpleGraph V`, with induced signed embeddings, signed
graph isomorphisms, local edge operations, and three-valued edge-colored templates
(`SimpleGraph.SignedSimpleGraph.Template W`) for forbidden induced signed-subgraph theory.

## Main declarations

- `SimpleGraph.SignedSimpleGraph`, `SimpleGraph.SignedSimpleGraph.negGraph`,
  `SimpleGraph.SignedSimpleGraph.Adj`, `SimpleGraph.SignedSimpleGraph.PosAdj`,
  `SimpleGraph.SignedSimpleGraph.NegAdj`, `SimpleGraph.SignedSimpleGraph.edgeSet`,
  `SimpleGraph.SignedSimpleGraph.neighborSet`.
- `SimpleGraph.SignedSimpleGraph.IsPositive`, `SimpleGraph.SignedSimpleGraph.IsNegative`,
  `SimpleGraph.SignedSimpleGraph.allPos`, `SimpleGraph.SignedSimpleGraph.allNeg`,
  `SimpleGraph.SignedSimpleGraph.bot`, `SimpleGraph.SignedSimpleGraph.IsNontrivial`.
- `SimpleGraph.SignedSimpleGraph.induce`, `SimpleGraph.SignedSimpleGraph.deleteEdges`,
  `SimpleGraph.SignedSimpleGraph.makePositiveOn`,
  `SimpleGraph.SignedSimpleGraph.withEdge`, `SimpleGraph.SignedSimpleGraph.induce_deleteEdges`,
  `SimpleGraph.SignedSimpleGraph.SignLE`.
- `SimpleGraph.SignedSimpleGraph.Embedding` (`H ↪sg G`),
  `SimpleGraph.SignedSimpleGraph.Embedding.isoInduceRange`, `SimpleGraph.SignedSimpleGraph.Iso`
  (`H ≃sg G`), `SimpleGraph.SignedSimpleGraph.induceInduceIso`,
  `SimpleGraph.SignedSimpleGraph.IsInducedSubgraph`.
- `SimpleGraph.SignedSimpleGraph.Template`, `SimpleGraph.SignedSimpleGraph.Template.blkGraph`,
  `SimpleGraph.SignedSimpleGraph.Realizes`,
  `SimpleGraph.SignedSimpleGraph.Template.minPos`, `SimpleGraph.SignedSimpleGraph.Template.maxPos`,
  `SimpleGraph.SignedSimpleGraph.realizes_iff_signLE`,
  `SimpleGraph.SignedSimpleGraph.MatchesTemplate`,
  `SimpleGraph.SignedSimpleGraph.MatchesTemplate.pullback`,
  `SimpleGraph.SignedSimpleGraph.matchesTemplate_iff_existsUnique_realizes`,
  `SimpleGraph.SignedSimpleGraph.ContainsTemplate`,
  `SimpleGraph.SignedSimpleGraph.containsTemplate_iff`.

## References

* Jing Huang, Ying Ying Ye, *Chordal signed graphs and signed bigraphs*, arXiv:2512.14886 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-- A signed simple graph on vertex type `V`, consolidated onto `SimpleGraph.SignedGraph V`. -/
abbrev SignedSimpleGraph (V : Type*) : Type _ := SignedGraph V

namespace SignedSimpleGraph

/-! ### Negative-edge graph, signed adjacency, and basic predicates -/

section Basic
variable {V : Type*}

/-- The underlying unsigned simple graph of `G`, coinciding with `G.ground`. -/
abbrev toSimpleGraph (G : SignedSimpleGraph V) : SimpleGraph V := G.ground

/-- The spanning subgraph of positive edges of `G`. -/
@[expose] def posGraph (G : SignedSimpleGraph V) : SimpleGraph V where
  Adj u v := ∃ h : G.ground.Adj u v, G.edgeSign h = 1
  symm := ⟨fun _ _ ⟨h, hs⟩ ↦ ⟨h.symm, (G.edgeSign_symm h).trans hs⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩

/-- Every positive edge is an edge of the underlying simple graph. -/
theorem posGraph_le (G : SignedSimpleGraph V) : G.posGraph ≤ G.toSimpleGraph :=
  fun _ _ ⟨h, _⟩ ↦ h

/-- Construct a signed simple graph from an underlying simple graph `toSimpleGraph` and a
positive spanning subgraph `posGraph ≤ toSimpleGraph`. -/
@[expose] noncomputable def mk (toSimpleGraph posGraph : SimpleGraph V)
    (_posGraph_le : posGraph ≤ toSimpleGraph) : SignedSimpleGraph V where
  ground := toSimpleGraph
  sign e := by classical exact if e.val ∈ posGraph.edgeSet then 1 else -1

/-- Two signed simple graphs on `V` coincide when their underlying simple graphs and positive
spanning subgraphs agree. -/
theorem ext {G H : SignedSimpleGraph V} (h_ground : G.toSimpleGraph = H.toSimpleGraph)
    (h_pos : G.posGraph = H.posGraph) : G = H := by
  refine SignedGraph.ext_edgeSign h_ground fun u v h₁ h₂ ↦ ?_
  have hpos_iff : G.edgeSign h₁ = 1 ↔ H.edgeSign h₂ = 1 := by
    have hadj : G.posGraph.Adj u v ↔ H.posGraph.Adj u v := by rw [h_pos]
    exact ⟨fun hs ↦ (hadj.mp ⟨h₁, hs⟩).2, fun hs ↦ (hadj.mpr ⟨h₂, hs⟩).2⟩
  rcases Int.units_eq_one_or (G.edgeSign h₁) with h1 | h1 <;>
    rcases Int.units_eq_one_or (H.edgeSign h₂) with h2 | h2
  · exact h1.trans h2.symm
  · have hh := hpos_iff.mp h1; rw [h2] at hh; exact absurd hh (by decide)
  · have hh := hpos_iff.mpr h2; rw [h1] at hh; exact absurd hh.symm (by decide)
  · exact h1.trans h2.symm

/-- Characterization of equality of signed simple graphs via `toSimpleGraph` and `posGraph`. -/
theorem ext_iff {G H : SignedSimpleGraph V} :
    G = H ↔ G.toSimpleGraph = H.toSimpleGraph ∧ G.posGraph = H.posGraph :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ SignedSimpleGraph.ext h₁ h₂⟩

/-- The spanning subgraph of negative edges `G.toSimpleGraph \ G.posGraph`. -/
@[expose] def negGraph (G : SignedSimpleGraph V) : SimpleGraph V := G.toSimpleGraph \ G.posGraph

theorem negGraph_def (G : SignedSimpleGraph V) : G.negGraph = G.toSimpleGraph \ G.posGraph := rfl

theorem negGraph_le (G : SignedSimpleGraph V) : G.negGraph ≤ G.toSimpleGraph := sdiff_le

theorem disjoint_posGraph_negGraph (G : SignedSimpleGraph V) : Disjoint G.posGraph G.negGraph :=
  disjoint_sdiff_self_right

@[simp] theorem posGraph_sup_negGraph (G : SignedSimpleGraph V) :
    G.posGraph ⊔ G.negGraph = G.toSimpleGraph := sup_sdiff_cancel_right G.posGraph_le

/-- Underlying adjacency in `G`, coinciding with `G.toSimpleGraph.Adj`. -/
@[expose] def Adj (G : SignedSimpleGraph V) (u v : V) : Prop := G.toSimpleGraph.Adj u v

theorem adj_def (G : SignedSimpleGraph V) (u v : V) : G.Adj u v = G.toSimpleGraph.Adj u v := rfl

/-- Positive adjacency in `G`, coinciding with `G.posGraph.Adj`. -/
@[expose] def PosAdj (G : SignedSimpleGraph V) (u v : V) : Prop := G.posGraph.Adj u v

theorem posAdj_def (G : SignedSimpleGraph V) (u v : V) : G.PosAdj u v = G.posGraph.Adj u v := rfl

/-- Negative adjacency in `G`, coinciding with `G.negGraph.Adj`. -/
@[expose] def NegAdj (G : SignedSimpleGraph V) (u v : V) : Prop := G.negGraph.Adj u v

theorem negAdj_def (G : SignedSimpleGraph V) (u v : V) : G.NegAdj u v = G.negGraph.Adj u v := rfl

/-- Decidability of `G.Adj u v` inherited from `G.toSimpleGraph`. -/
instance instDecidableAdj (G : SignedSimpleGraph V) (u v : V)
    [d : Decidable (G.toSimpleGraph.Adj u v)] :
    Decidable (G.Adj u v) := d

/-- Decidability of `G.PosAdj u v` inherited from `G.posGraph`. -/
instance instDecidablePosAdj (G : SignedSimpleGraph V) (u v : V)
    [d : Decidable (G.posGraph.Adj u v)] :
    Decidable (G.PosAdj u v) := d

/-- Decidability of `G.NegAdj u v` inherited from `G.toSimpleGraph` and `G.posGraph`. -/
instance instDecidableNegAdj (G : SignedSimpleGraph V) (u v : V)
    [Decidable (G.toSimpleGraph.Adj u v)] [Decidable (G.posGraph.Adj u v)] :
    Decidable (G.NegAdj u v) :=
  inferInstanceAs (Decidable (G.toSimpleGraph.Adj u v ∧ ¬ G.posGraph.Adj u v))

@[simp, grind =] theorem mk_adj (H P : SimpleGraph V) (h : P ≤ H) (u v : V) :
    (SignedSimpleGraph.mk H P h).Adj u v ↔ H.Adj u v := Iff.rfl

@[simp, grind =] theorem mk_posAdj (H P : SimpleGraph V) (h : P ≤ H) (u v : V) :
    (SignedSimpleGraph.mk H P h).PosAdj u v ↔ P.Adj u v := by
  classical
  refine ⟨fun ⟨_, hs⟩ ↦ ?_,
    fun hp ↦ ⟨h hp, by simp [SignedGraph.edgeSign, SignedSimpleGraph.mk, hp]⟩⟩
  dsimp [SignedGraph.edgeSign, SignedSimpleGraph.mk] at hs
  split_ifs at hs with hmem
  · exact P.mem_edgeSet.mp hmem
  · exact absurd hs (by decide)

@[simp, grind =] theorem mk_negAdj (H P : SimpleGraph V) (h : P ≤ H) (u v : V) :
    (SignedSimpleGraph.mk H P h).NegAdj u v ↔ H.Adj u v ∧ ¬ P.Adj u v := by
  change (SignedSimpleGraph.mk H P h).Adj u v ∧ ¬ (SignedSimpleGraph.mk H P h).PosAdj u v ↔ _
  rw [mk_adj, mk_posAdj]

@[grind =] theorem negAdj_iff {G : SignedSimpleGraph V} {u v : V} :
    G.NegAdj u v ↔ G.Adj u v ∧ ¬ G.PosAdj u v := Iff.rfl

@[simp] theorem not_adj_self (G : SignedSimpleGraph V) (v : V) : ¬ G.Adj v v :=
  G.toSimpleGraph.loopless.irrefl v

@[simp] theorem not_posAdj_self (G : SignedSimpleGraph V) (v : V) : ¬ G.PosAdj v v :=
  G.posGraph.loopless.irrefl v

@[simp] theorem not_negAdj_self (G : SignedSimpleGraph V) (v : V) : ¬ G.NegAdj v v :=
  G.negGraph.loopless.irrefl v

/-- Adjacency in a signed graph is symmetric. -/
@[symm] theorem Adj.symm {G : SignedSimpleGraph V} {u v : V} (h : G.Adj u v) : G.Adj v u :=
  SimpleGraph.Adj.symm h

/-- Positive adjacency in a signed graph is symmetric. -/
@[symm] theorem PosAdj.symm {G : SignedSimpleGraph V} {u v : V} (h : G.PosAdj u v) : G.PosAdj v u :=
  SimpleGraph.Adj.symm h

/-- Negative adjacency in a signed graph is symmetric. -/
@[symm] theorem NegAdj.symm {G : SignedSimpleGraph V} {u v : V} (h : G.NegAdj u v) : G.NegAdj v u :=
  SimpleGraph.Adj.symm h

theorem adj_comm (G : SignedSimpleGraph V) (u v : V) : G.Adj u v ↔ G.Adj v u := ⟨Adj.symm, Adj.symm⟩

theorem posAdj_comm (G : SignedSimpleGraph V) (u v : V) : G.PosAdj u v ↔ G.PosAdj v u :=
  ⟨PosAdj.symm, PosAdj.symm⟩

theorem negAdj_comm (G : SignedSimpleGraph V) (u v : V) : G.NegAdj u v ↔ G.NegAdj v u :=
  ⟨NegAdj.symm, NegAdj.symm⟩

/-- Adjacent vertices in a signed graph are distinct. -/
theorem Adj.ne {G : SignedSimpleGraph V} {u v : V} (h : G.Adj u v) : u ≠ v := SimpleGraph.Adj.ne h

/-- Positive adjacency implies underlying adjacency. -/
theorem PosAdj.adj {G : SignedSimpleGraph V} {u v : V} (h : G.PosAdj u v) : G.Adj u v :=
  G.posGraph_le h

theorem PosAdj.ne {G : SignedSimpleGraph V} {u v : V} (h : G.PosAdj u v) : u ≠ v := h.adj.ne

/-- Negative adjacency implies underlying adjacency. -/
theorem NegAdj.adj {G : SignedSimpleGraph V} {u v : V} (h : G.NegAdj u v) : G.Adj u v :=
  G.negGraph_le h

theorem NegAdj.ne {G : SignedSimpleGraph V} {u v : V} (h : G.NegAdj u v) : u ≠ v := h.adj.ne

/-- Positive adjacency excludes negative adjacency on the same pair. -/
theorem PosAdj.not_negAdj {G : SignedSimpleGraph V} {u v : V} (h : G.PosAdj u v) : ¬ G.NegAdj u v :=
  fun hneg ↦ hneg.2 h

/-- Negative adjacency excludes positive adjacency on the same pair. -/
theorem NegAdj.not_posAdj {G : SignedSimpleGraph V} {u v : V} (h : G.NegAdj u v) :
    ¬ G.PosAdj u v := h.2

/-- Every edge of a signed graph is either positive or negative. -/
theorem adj_iff_posAdj_or_negAdj {G : SignedSimpleGraph V} {u v : V} :
    G.Adj u v ↔ G.PosAdj u v ∨ G.NegAdj u v := by
  rw [negAdj_iff]
  exact ⟨fun h ↦ by by_cases hp : G.PosAdj u v; exacts [.inl hp, .inr ⟨h, hp⟩],
    fun h ↦ h.elim PosAdj.adj And.left⟩

/-- Two signed graphs on `V` are equal iff they agree on `Adj` and `PosAdj`. -/
theorem ext_adj {G H : SignedSimpleGraph V}
    (hadj : ∀ u v, G.Adj u v ↔ H.Adj u v) (hpos : ∀ u v, G.PosAdj u v ↔ H.PosAdj u v) : G = H :=
  SignedSimpleGraph.ext (by ext u v; exact hadj u v) (by ext u v; exact hpos u v)

/-- The edge set of `G` in `Sym2 V`, coinciding with `G.toSimpleGraph.edgeSet`. -/
@[expose] def edgeSet (G : SignedSimpleGraph V) : Set (Sym2 V) := G.toSimpleGraph.edgeSet

theorem edgeSet_def (G : SignedSimpleGraph V) : G.edgeSet = G.toSimpleGraph.edgeSet := rfl

@[simp, grind =] theorem mem_edgeSet {G : SignedSimpleGraph V} {u v : V} :
    s(u, v) ∈ G.edgeSet ↔ G.Adj u v := Iff.rfl

/-- The neighborhood of `v` in `G`, coinciding with `G.toSimpleGraph.neighborSet v`. -/
@[expose] def neighborSet (G : SignedSimpleGraph V) (v : V) : Set V :=
  G.toSimpleGraph.neighborSet v

theorem neighborSet_def (G : SignedSimpleGraph V) (v : V) :
    G.neighborSet v = G.toSimpleGraph.neighborSet v := rfl

@[simp, grind =] theorem mem_neighborSet {G : SignedSimpleGraph V} {v w : V} :
    w ∈ G.neighborSet v ↔ G.Adj v w := Iff.rfl

/-- A signed graph is positive (all-positive) when every edge is positive. -/
@[expose] def IsPositive (G : SignedSimpleGraph V) : Prop := G.posGraph = G.toSimpleGraph

theorem isPositive_def (G : SignedSimpleGraph V) :
    G.IsPositive = (G.posGraph = G.toSimpleGraph) := rfl

@[grind =] theorem isPositive_iff {G : SignedSimpleGraph V} :
    G.IsPositive ↔ G.posGraph = G.toSimpleGraph := Iff.rfl

/-- A signed graph is positive iff every adjacent pair is positively adjacent. -/
theorem isPositive_iff_forall {G : SignedSimpleGraph V} :
    G.IsPositive ↔ ∀ u v, G.Adj u v → G.PosAdj u v :=
  ⟨fun h u v hadj ↦ by rw [posAdj_def, h]; exact hadj,
    fun h ↦ le_antisymm G.posGraph_le fun u v hadj ↦ h u v hadj⟩

/-- A signed graph is positive iff its negative-edge subgraph is `⊥`. -/
theorem isPositive_iff_negGraph_eq_bot {G : SignedSimpleGraph V} :
    G.IsPositive ↔ G.negGraph = ⊥ := by
  rw [isPositive_iff, negGraph_def, sdiff_eq_bot_iff]
  exact ⟨le_of_eq ∘ Eq.symm, le_antisymm G.posGraph_le⟩

theorem IsPositive.posAdj_of_adj {G : SignedSimpleGraph V} (hG : G.IsPositive) {u v : V}
    (h : G.Adj u v) : G.PosAdj u v := isPositive_iff_forall.mp hG u v h

theorem IsPositive.not_negAdj {G : SignedSimpleGraph V} (hG : G.IsPositive) {u v : V} :
    ¬ G.NegAdj u v := fun h ↦ h.not_posAdj (hG.posAdj_of_adj h.adj)

/-- A signed graph is negative (all-negative) when it has no positive edges. -/
@[expose] def IsNegative (G : SignedSimpleGraph V) : Prop := G.posGraph = ⊥

theorem isNegative_def (G : SignedSimpleGraph V) : G.IsNegative = (G.posGraph = ⊥) := rfl

@[grind =] theorem isNegative_iff {G : SignedSimpleGraph V} :
    G.IsNegative ↔ G.posGraph = ⊥ := Iff.rfl

/-- A signed graph is negative iff every adjacent pair is negatively adjacent. -/
theorem isNegative_iff_forall {G : SignedSimpleGraph V} :
    G.IsNegative ↔ ∀ u v, G.Adj u v → G.NegAdj u v := by
  rw [isNegative_iff, SimpleGraph.eq_bot_iff_forall_not_adj]
  exact ⟨fun h u v hadj ↦ ⟨hadj, h u v⟩,
    fun h u v hpos ↦ (h u v (G.posGraph_le hpos)).not_posAdj hpos⟩

/-- The all-positive signed graph on an unsigned simple graph `H`. -/
@[expose] def allPos (H : SimpleGraph V) : SignedSimpleGraph V := H.toAllPos

@[simp] theorem allPos_toSimpleGraph (H : SimpleGraph V) : (allPos H).toSimpleGraph = H := rfl

@[simp] theorem allPos_posGraph (H : SimpleGraph V) : (allPos H).posGraph = H := by
  ext u v; simp [posGraph, allPos]

@[simp] theorem allPos_negGraph (H : SimpleGraph V) : (allPos H).negGraph = ⊥ := by
  rw [negGraph_def, allPos_toSimpleGraph, allPos_posGraph, sdiff_self]

@[simp, grind =] theorem allPos_adj (H : SimpleGraph V) (u v : V) :
    (allPos H).Adj u v ↔ H.Adj u v := Iff.rfl

@[simp, grind =] theorem allPos_posAdj (H : SimpleGraph V) (u v : V) :
    (allPos H).PosAdj u v ↔ H.Adj u v := by
  simp [PosAdj, allPos_posGraph]

@[simp] theorem allPos_negAdj (H : SimpleGraph V) (u v : V) : ¬ (allPos H).NegAdj u v := by
  simp [NegAdj, allPos_negGraph]

@[simp] theorem allPos_isPositive (H : SimpleGraph V) : (allPos H).IsPositive :=
  isPositive_iff.mpr (allPos_posGraph H)

/-- The all-negative signed graph on an unsigned simple graph `H`. -/
@[expose] def allNeg (H : SimpleGraph V) : SignedSimpleGraph V := H.toAllNeg

@[simp] theorem allNeg_toSimpleGraph (H : SimpleGraph V) : (allNeg H).toSimpleGraph = H := rfl

@[simp] theorem allNeg_posGraph (H : SimpleGraph V) : (allNeg H).posGraph = ⊥ := by
  ext u v; simp [posGraph, allNeg]

@[simp] theorem allNeg_negGraph (H : SimpleGraph V) : (allNeg H).negGraph = H := by
  rw [negGraph_def, allNeg_toSimpleGraph, allNeg_posGraph, sdiff_bot]

@[simp, grind =] theorem allNeg_adj (H : SimpleGraph V) (u v : V) :
    (allNeg H).Adj u v ↔ H.Adj u v := Iff.rfl

@[simp] theorem allNeg_posAdj (H : SimpleGraph V) (u v : V) : ¬ (allNeg H).PosAdj u v := by
  simp [PosAdj, allNeg_posGraph]

@[simp, grind =] theorem allNeg_negAdj (H : SimpleGraph V) (u v : V) :
    (allNeg H).NegAdj u v ↔ H.Adj u v := by
  simp [NegAdj, allNeg_negGraph]

@[simp] theorem allNeg_isNegative (H : SimpleGraph V) : (allNeg H).IsNegative :=
  isNegative_iff.mpr (allNeg_posGraph H)

/-- The edgeless signed graph on `V`. -/
@[expose] def bot : SignedSimpleGraph V := allPos ⊥

/-- `SignedSimpleGraph V` is inhabited by `SimpleGraph.SignedSimpleGraph.bot`. -/
instance instInhabited : Inhabited (SignedSimpleGraph V) := ⟨bot⟩

@[simp] theorem bot_toSimpleGraph : (bot : SignedSimpleGraph V).toSimpleGraph = ⊥ := rfl

@[simp] theorem bot_posGraph : (bot : SignedSimpleGraph V).posGraph = ⊥ := allPos_posGraph ⊥

@[simp] theorem bot_negGraph : (bot : SignedSimpleGraph V).negGraph = ⊥ := allPos_negGraph ⊥

@[simp] theorem bot_adj (u v : V) : ¬ (bot : SignedSimpleGraph V).Adj u v := id

@[simp] theorem bot_posAdj (u v : V) : ¬ (bot : SignedSimpleGraph V).PosAdj u v := by
  simp [PosAdj, bot_posGraph]

@[simp] theorem bot_negAdj (u v : V) : ¬ (bot : SignedSimpleGraph V).NegAdj u v := by
  simp [NegAdj, bot_negGraph]

@[simp] theorem bot_edgeSet : (bot : SignedSimpleGraph V).edgeSet = ∅ := SimpleGraph.edgeSet_bot

@[simp] theorem bot_neighborSet (v : V) : (bot : SignedSimpleGraph V).neighborSet v = ∅ :=
  SimpleGraph.neighborSet_bot

@[simp] theorem bot_isPositive : (bot : SignedSimpleGraph V).IsPositive := allPos_isPositive ⊥

@[simp] theorem bot_isNegative : (bot : SignedSimpleGraph V).IsNegative :=
  isNegative_iff.mpr bot_posGraph

/-- A signed graph is nontrivial when it has at least one edge. -/
@[expose] def IsNontrivial (G : SignedSimpleGraph V) : Prop := G.toSimpleGraph.edgeSet.Nonempty

theorem isNontrivial_def (G : SignedSimpleGraph V) :
    G.IsNontrivial = G.toSimpleGraph.edgeSet.Nonempty := rfl

/-- A signed graph is nontrivial iff there exists a pair of adjacent vertices. -/
theorem isNontrivial_iff {G : SignedSimpleGraph V} : G.IsNontrivial ↔ ∃ u v, G.Adj u v := by
  rw [isNontrivial_def, Set.Nonempty, Sym2.exists]; rfl

theorem isNontrivial_iff_toSimpleGraph_ne_bot {G : SignedSimpleGraph V} :
    G.IsNontrivial ↔ G.toSimpleGraph ≠ ⊥ := SimpleGraph.edgeSet_nonempty

@[simp] theorem not_bot_isNontrivial : ¬ (bot : SignedSimpleGraph V).IsNontrivial := by
  simp [isNontrivial_iff]
end Basic

/-! ### Graph operations: induced subgraphs, edge deletion, sign switching, and edge addition -/

section Operations
variable {V : Type*} (G : SignedSimpleGraph V)

/-- The signed subgraph of `G` induced by a vertex subset `s : Set V`. -/
@[expose] def induce (s : Set V) : SignedSimpleGraph s := SignedGraph.induce G s

@[simp] theorem induce_toSimpleGraph (s : Set V) :
    (G.induce s).toSimpleGraph = G.toSimpleGraph.induce s := rfl

@[simp] theorem induce_posGraph (s : Set V) : (G.induce s).posGraph = G.posGraph.induce s := rfl

@[simp] theorem induce_negGraph (s : Set V) : (G.induce s).negGraph = G.negGraph.induce s := rfl

@[simp, grind =] theorem induce_adj (s : Set V) (u v : s) : (G.induce s).Adj u v ↔ G.Adj u v :=
  Iff.rfl

@[simp, grind =] theorem induce_posAdj (s : Set V) (u v : s) :
    (G.induce s).PosAdj u v ↔ G.PosAdj u v := Iff.rfl

@[simp, grind =] theorem induce_negAdj (s : Set V) (u v : s) :
    (G.induce s).NegAdj u v ↔ G.NegAdj u v := Iff.rfl

/-- Remove a set of edges `s : Set (Sym2 V)` from `G`, preserving the signs of remaining edges. -/
@[expose] def deleteEdges (s : Set (Sym2 V)) : SignedSimpleGraph V where
  ground := G.ground.deleteEdges s
  sign e := G.sign ⟨e.val, ((G.ground.edgeSet_deleteEdges s).subset e.property).1⟩

@[simp] theorem deleteEdges_toSimpleGraph (s : Set (Sym2 V)) :
    (G.deleteEdges s).toSimpleGraph = G.toSimpleGraph.deleteEdges s := rfl

@[simp] theorem deleteEdges_posGraph (s : Set (Sym2 V)) :
    (G.deleteEdges s).posGraph = G.posGraph.deleteEdges s := by
  ext u v; constructor
  · rintro ⟨⟨huv, hnot⟩, hs⟩; exact ⟨⟨huv, hs⟩, hnot⟩
  · rintro ⟨⟨huv, hs⟩, hnot⟩; exact ⟨⟨huv, hnot⟩, hs⟩

@[simp] theorem deleteEdges_negGraph (s : Set (Sym2 V)) :
    (G.deleteEdges s).negGraph = G.negGraph.deleteEdges s := by
  ext u v; simp only [negGraph_def, deleteEdges_toSimpleGraph, deleteEdges_posGraph,
    SimpleGraph.deleteEdges_adj, SimpleGraph.sdiff_adj]; tauto

@[simp, grind =] theorem deleteEdges_adj (s : Set (Sym2 V)) (u v : V) :
    (G.deleteEdges s).Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ s := SimpleGraph.deleteEdges_adj

@[simp, grind =] theorem deleteEdges_posAdj (s : Set (Sym2 V)) (u v : V) :
    (G.deleteEdges s).PosAdj u v ↔ G.PosAdj u v ∧ s(u, v) ∉ s := by
  simp [PosAdj, deleteEdges_posGraph]

@[simp, grind =] theorem deleteEdges_negAdj (s : Set (Sym2 V)) (u v : V) :
    (G.deleteEdges s).NegAdj u v ↔ G.NegAdj u v ∧ s(u, v) ∉ s := by
  rw [negAdj_def, deleteEdges_negGraph, SimpleGraph.deleteEdges_adj, ← negAdj_def]

@[simp] theorem deleteEdges_empty : G.deleteEdges ∅ = G :=
  SignedSimpleGraph.ext SimpleGraph.deleteEdges_empty
    (by rw [deleteEdges_posGraph, SimpleGraph.deleteEdges_empty])

@[simp] theorem deleteEdges_deleteEdges (s t : Set (Sym2 V)) :
    (G.deleteEdges s).deleteEdges t = G.deleteEdges (s ∪ t) :=
  SignedSimpleGraph.ext (G.toSimpleGraph.deleteEdges_deleteEdges s t)
    (by simp only [deleteEdges_posGraph, SimpleGraph.deleteEdges_deleteEdges])

@[simp] theorem deleteEdges_edgeSet (s : Set (Sym2 V)) :
    (G.deleteEdges s).edgeSet = G.edgeSet \ s := G.toSimpleGraph.edgeSet_deleteEdges s

/-- Inducing on `s` commutes with deleting edge set `F` via `Sym2.map Subtype.val ⁻¹' F`. -/
@[simp] theorem induce_deleteEdges (s : Set V) (F : Set (Sym2 V)) :
    (G.deleteEdges F).induce s = (G.induce s).deleteEdges (Sym2.map Subtype.val ⁻¹' F) := by
  refine ext_adj (fun u v ↦ ?_) (fun u v ↦ ?_) <;>
    simp only [induce_adj, deleteEdges_adj, induce_posAdj, deleteEdges_posAdj,
      Set.mem_preimage, Sym2.map_mk]

/-- Relabel all existing edges of `G` belonging to `s : Set (Sym2 V)` as positive, without adding
any new edges or altering edges outside `s`. -/
@[expose] noncomputable def makePositiveOn (s : Set (Sym2 V)) : SignedSimpleGraph V where
  ground := G.ground
  sign e := by classical exact if e.val ∈ s then 1 else G.sign e

@[simp] theorem makePositiveOn_toSimpleGraph (s : Set (Sym2 V)) :
    (G.makePositiveOn s).toSimpleGraph = G.toSimpleGraph := rfl

theorem makePositiveOn_posGraph (s : Set (Sym2 V)) :
    (G.makePositiveOn s).posGraph =
      G.posGraph ⊔ (G.toSimpleGraph ⊓ SimpleGraph.fromEdgeSet s) := by
  classical
  ext u v
  simp only [posGraph, SignedGraph.edgeSign, makePositiveOn, SimpleGraph.sup_adj,
    SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨huv, hs⟩
    by_cases hmem : s(u, v) ∈ s
    · exact .inr ⟨huv, hmem, huv.ne⟩
    · simp only [hmem, ↓reduceIte] at hs; exact .inl ⟨huv, hs⟩
  · rintro (⟨huv, hs⟩ | ⟨huv, hmem, _⟩)
    · refine ⟨huv, ?_⟩; split_ifs <;> simp [hs]
    · exact ⟨huv, by simp [hmem]⟩

@[simp] theorem posGraph_le_makePositiveOn (s : Set (Sym2 V)) :
    G.posGraph ≤ (G.makePositiveOn s).posGraph := by
  rw [makePositiveOn_posGraph]; exact le_sup_left

@[simp] theorem makePositiveOn_edgeSet (s : Set (Sym2 V)) :
    (G.makePositiveOn s).edgeSet = G.edgeSet := rfl

@[simp, grind =] theorem makePositiveOn_adj (s : Set (Sym2 V)) (u v : V) :
    (G.makePositiveOn s).Adj u v ↔ G.Adj u v := Iff.rfl

@[simp, grind =] theorem makePositiveOn_posAdj (s : Set (Sym2 V)) (u v : V) :
    (G.makePositiveOn s).PosAdj u v ↔ G.PosAdj u v ∨ G.Adj u v ∧ s(u, v) ∈ s := by
  rw [PosAdj, makePositiveOn_posGraph]
  simp only [SimpleGraph.sup_adj, SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj]
  exact or_congr_right (and_congr_right fun h : G.Adj u v ↦ and_iff_left h.ne)

@[simp, grind =] theorem makePositiveOn_negAdj (s : Set (Sym2 V)) (u v : V) :
    (G.makePositiveOn s).NegAdj u v ↔ G.NegAdj u v ∧ s(u, v) ∉ s := by
  simp only [negAdj_iff, makePositiveOn_adj, makePositiveOn_posAdj]; tauto

/-- Adjoin (or overwrite the sign of) the edge between `u` and `v` in `G` with sign `isPos`
(`true` for positive, `false` for negative); this is a no-op when `u = v`. -/
@[expose] noncomputable def withEdge (u v : V) (isPos : Bool) : SignedSimpleGraph V where
  ground := G.ground ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  sign e := by
    classical
    exact if e.val = s(u, v) then (if isPos then 1 else -1)
      else if hG : e.val ∈ G.ground.edgeSet then G.sign ⟨e.val, hG⟩ else 1

@[simp] theorem withEdge_toSimpleGraph (u v : V) (isPos : Bool) :
    (G.withEdge u v isPos).toSimpleGraph =
      G.toSimpleGraph ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := rfl

/-- Adjacency in `G.withEdge u v isPos` holds iff already adjacent in `G` or `{x, y} = {u, v}`. -/
@[grind =] theorem withEdge_adj (u v : V) (isPos : Bool) (x y : V) :
    (G.withEdge u v isPos).Adj x y ↔ G.Adj x y ∨ s(x, y) = s(u, v) ∧ x ≠ y := by
  change (G.toSimpleGraph ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj x y ↔ _
  rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]; rfl

/-- Positive adjacency in `G.withEdge u v true` adds `{u, v}` (for `u ≠ v`) to `G.posGraph`. -/
@[grind =] theorem withEdge_posAdj_true (u v : V) (x y : V) :
    (G.withEdge u v true).PosAdj x y ↔ G.PosAdj x y ∨ s(x, y) = s(u, v) ∧ x ≠ y := by
  classical
  simp only [PosAdj, posGraph, SignedGraph.edgeSign, withEdge]
  constructor
  · rintro ⟨hadj, hs⟩
    by_cases heq : s(x, y) = s(u, v)
    · exact .inr ⟨heq, hadj.ne⟩
    · simp only [heq, ↓reduceIte] at hs
      by_cases hmem : s(x, y) ∈ G.ground.edgeSet
      · simp only [hmem, ↓reduceDIte] at hs
        exact .inl ⟨G.ground.mem_edgeSet.mp hmem, hs⟩
      · rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hadj
        rcases hadj with h | ⟨hf, _⟩
        · exact absurd (G.ground.mem_edgeSet.mpr h) hmem
        · exact absurd hf heq
  · rintro (⟨hG, hs⟩ | ⟨heq, hne⟩)
    · refine ⟨(SimpleGraph.sup_adj _ _ _ _).mpr (.inl hG), ?_⟩
      simp [G.ground.mem_edgeSet.mpr hG, hs]
    · refine ⟨(SimpleGraph.sup_adj _ _ _ _).mpr
        (.inr ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨heq, hne⟩)), ?_⟩
      simp [heq]

/-- Positive adjacency in `G.withEdge u v false` removes `{u, v}` from `G.posGraph`. -/
@[grind =] theorem withEdge_posAdj_false (u v : V) (x y : V) :
    (G.withEdge u v false).PosAdj x y ↔ G.PosAdj x y ∧ s(x, y) ≠ s(u, v) := by
  classical
  simp only [PosAdj, posGraph, SignedGraph.edgeSign, withEdge]
  constructor
  · rintro ⟨hadj, hs⟩
    by_cases heq : s(x, y) = s(u, v)
    · simp only [heq, ↓reduceIte, Bool.false_eq_true] at hs
      exact absurd hs (by decide)
    · simp only [heq, ↓reduceIte] at hs
      split_ifs at hs with hG
      · exact ⟨⟨G.ground.mem_edgeSet.mp hG, hs⟩, heq⟩
      · rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hadj
        rcases hadj with h | ⟨hf, _⟩
        · exact absurd (G.ground.mem_edgeSet.mpr h) hG
        · exact absurd hf heq
  · rintro ⟨⟨hG, hs⟩, hne⟩
    refine ⟨(SimpleGraph.sup_adj _ _ _ _).mpr (.inl hG), ?_⟩
    simp [hne, G.ground.mem_edgeSet.mpr hG, hs]

variable {G}

theorem IsPositive.induce (h : G.IsPositive) (s : Set V) : (G.induce s).IsPositive := by
  rw [isPositive_iff, induce_posGraph, induce_toSimpleGraph, h]

theorem IsNegative.induce (h : G.IsNegative) (s : Set V) : (G.induce s).IsNegative := by
  rw [isNegative_iff, induce_posGraph, h, SimpleGraph.induce_bot]

/-- Deleting `{s(u, v)}` after adjoining a signed edge between non-adjacent vertices `u` and `v`
recovers the original signed graph `G`. -/
theorem deleteEdges_withEdge_of_not_adj {u v : V} (h : ¬ G.Adj u v) (isPos : Bool) :
    (G.withEdge u v isPos).deleteEdges {s(u, v)} = G := by
  have hnot : ∀ {x y : V}, G.Adj x y → s(x, y) ≠ s(u, v) := by
    intro x y hxy heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h hxy, h hxy.symm]
  refine ext_adj (fun x y ↦ ?_) (fun x y ↦ ?_)
  · rw [deleteEdges_adj, withEdge_adj, Set.mem_singleton_iff]
    exact ⟨fun ⟨ha, hne⟩ ↦ ha.elim id fun ⟨heq, _⟩ ↦ (hne heq).elim, fun ha ↦ ⟨.inl ha, hnot ha⟩⟩
  · cases isPos
    · rw [deleteEdges_posAdj, withEdge_posAdj_false, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨hp, _⟩, _⟩ ↦ hp, fun hp ↦ ⟨⟨hp, hnot hp.adj⟩, hnot hp.adj⟩⟩
    · rw [deleteEdges_posAdj, withEdge_posAdj_true, Set.mem_singleton_iff]
      exact ⟨fun ⟨hp, hne⟩ ↦ hp.elim id fun ⟨heq, _⟩ ↦ (hne heq).elim,
        fun hp ↦ ⟨.inl hp, hnot hp.adj⟩⟩
end Operations

/-! ### Sign-strengthening partial order -/

section SignOrder
variable {V : Type*}

/-- Sign-strengthening order `G ⪯_sgn G'`: `G` and `G'` have the same underlying simple graph and
every positive edge of `G` is positive in `G'`. -/
@[expose] def SignLE (G G' : SignedSimpleGraph V) : Prop :=
  G.toSimpleGraph = G'.toSimpleGraph ∧ G.posGraph ≤ G'.posGraph

theorem signLE_def (G G' : SignedSimpleGraph V) :
    G.SignLE G' = (G.toSimpleGraph = G'.toSimpleGraph ∧ G.posGraph ≤ G'.posGraph) := rfl

@[simp, grind =] theorem signLE_iff {G G' : SignedSimpleGraph V} :
    G.SignLE G' ↔ G.toSimpleGraph = G'.toSimpleGraph ∧ G.posGraph ≤ G'.posGraph := Iff.rfl

/-- Sign strengthening is reflexive. -/
@[refl] theorem SignLE.refl (G : SignedSimpleGraph V) : G.SignLE G := ⟨rfl, le_rfl⟩

/-- Sign strengthening is antisymmetric. -/
theorem SignLE.antisymm {G G' : SignedSimpleGraph V} (h₁ : G.SignLE G') (h₂ : G'.SignLE G) :
    G = G' :=
  SignedSimpleGraph.ext h₁.1 (le_antisymm h₁.2 h₂.2)

/-- Sign strengthening is transitive. -/
@[trans] theorem SignLE.trans {G₁ G₂ G₃ : SignedSimpleGraph V} (h₁ : G₁.SignLE G₂)
    (h₂ : G₂.SignLE G₃) :
    G₁.SignLE G₃ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Sign strengthening reverses inclusion of negative-edge subgraphs. -/
theorem SignLE.negGraph_ge {G G' : SignedSimpleGraph V} (h : G.SignLE G') :
    G'.negGraph ≤ G.negGraph := by
  rw [negGraph_def, negGraph_def, h.1]; exact sdiff_le_sdiff_left h.2

/-- `allNeg G.toSimpleGraph` is the minimum signed graph with underlying graph `G.toSimpleGraph`. -/
theorem allNeg_signLE (G : SignedSimpleGraph V) : (allNeg G.toSimpleGraph).SignLE G :=
  ⟨rfl, by rw [allNeg_posGraph]; exact bot_le⟩

/-- `allPos G.toSimpleGraph` is the maximum signed graph with underlying graph `G.toSimpleGraph`. -/
theorem signLE_allPos (G : SignedSimpleGraph V) : G.SignLE (allPos G.toSimpleGraph) :=
  ⟨rfl, by rw [allPos_posGraph]; exact G.posGraph_le⟩

/-- Relabeling edges in `s` to positive sign yields a sign strengthening of `G`. -/
theorem signLE_makePositiveOn (G : SignedSimpleGraph V) (s : Set (Sym2 V)) :
    G.SignLE (G.makePositiveOn s) := ⟨rfl, G.posGraph_le_makePositiveOn s⟩

/-- Switching an existing edge `{u, v}` of `G` to positive sign yields a sign strengthening. -/
theorem signLE_withEdge_true {G : SignedSimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.SignLE (G.withEdge u v true) :=
  ⟨by rw [withEdge_toSimpleGraph, eq_comm, sup_eq_left]; intro x y hxy
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hxy.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h, h.symm],
   fun x y hp ↦ (withEdge_posAdj_true G u v x y).mpr (.inl hp)⟩

/-- Sign strengthening is preserved by passing to induced signed subgraphs. -/
theorem SignLE.induce {G G' : SignedSimpleGraph V} (h : G.SignLE G') (s : Set V) :
    (G.induce s).SignLE (G'.induce s) :=
  ⟨by rw [induce_toSimpleGraph, h.1, induce_toSimpleGraph], fun _ _ hp ↦ h.2 hp⟩

/-- Sign strengthening is preserved by edge deletion. -/
theorem SignLE.deleteEdges {G G' : SignedSimpleGraph V} (h : G.SignLE G') (s : Set (Sym2 V)) :
    (G.deleteEdges s).SignLE (G'.deleteEdges s) :=
  ⟨by rw [deleteEdges_toSimpleGraph, h.1, deleteEdges_toSimpleGraph],
    fun u v hp ↦ by
      rw [← PosAdj, deleteEdges_posAdj] at hp ⊢
      exact ⟨h.2 hp.1, hp.2⟩⟩
end SignOrder

/-! ### Induced signed embeddings, signed graph isomorphisms, and induced subgraphs -/

section Morphisms
variable {V W X : Type*}

/-- An induced signed-graph embedding from `H` into `G`: an induced `SimpleGraph` embedding on the
underlying graphs that reflects and preserves positive adjacency (and hence negative adjacency). -/
structure Embedding (H : SignedSimpleGraph W) (G : SignedSimpleGraph V) where
  /-- The underlying induced simple-graph embedding. -/
  toEmbedding : H.toSimpleGraph ↪g G.toSimpleGraph
  /-- Positive adjacency is preserved and reflected along `toEmbedding`. -/
  map_posAdj_iff' : ∀ {u v : W}, G.PosAdj (toEmbedding u) (toEmbedding v) ↔ H.PosAdj u v

@[inherit_doc] scoped infixl:50 " ↪sg " => SignedSimpleGraph.Embedding

namespace Embedding
variable {H : SignedSimpleGraph W} {G : SignedSimpleGraph V}

/-- Coerce a signed-graph embedding `H ↪sg G` to its underlying vertex function `W → V`. -/
instance instFunLike : FunLike (H ↪sg G) W V where
  coe f := f.toEmbedding
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact DFunLike.coe_injective h

@[ext] theorem ext {f g : H ↪sg G} (h : ∀ u, f u = g u) : f = g := DFunLike.ext f g h

theorem coe_toEmbedding (f : H ↪sg G) : ⇑f.toEmbedding = f := rfl

@[simp] theorem toEmbedding_apply (f : H ↪sg G) (u : W) : f.toEmbedding u = f u := rfl

@[simp] theorem coe_mk (f : H.toSimpleGraph ↪g G.toSimpleGraph)
    (h : ∀ {u v : W}, G.PosAdj (f u) (f v) ↔ H.PosAdj u v) : ⇑(Embedding.mk f h) = f := rfl

/-- The identity embedding of a signed graph into itself. -/
@[expose] protected def refl {G : SignedSimpleGraph V} : G ↪sg G :=
  ⟨SimpleGraph.Embedding.refl, Iff.rfl⟩

@[simp] theorem refl_apply {G : SignedSimpleGraph V} (u : V) :
    (Embedding.refl : G ↪sg G) u = u := rfl

/-- Composition of signed-graph embeddings. -/
@[expose] def comp {G₁ : SignedSimpleGraph V} {G₂ : SignedSimpleGraph W}
    {G₃ : SignedSimpleGraph X} (g : G₂ ↪sg G₃) (f : G₁ ↪sg G₂) : G₁ ↪sg G₃ :=
  ⟨g.toEmbedding.comp f.toEmbedding, g.map_posAdj_iff'.trans f.map_posAdj_iff'⟩

@[simp] theorem comp_apply {G₁ : SignedSimpleGraph V} {G₂ : SignedSimpleGraph W}
    {G₃ : SignedSimpleGraph X}
    (g : G₂ ↪sg G₃) (f : G₁ ↪sg G₂) (u : V) : (g.comp f) u = g (f u) := rfl

/-- Canonical signed-graph embedding from `G.induce s` into `G`. -/
@[expose] protected def induce (G : SignedSimpleGraph V) (s : Set V) : G.induce s ↪sg G :=
  ⟨SimpleGraph.Embedding.induce s, Iff.rfl⟩

@[simp] theorem induce_apply (G : SignedSimpleGraph V) (s : Set V) (u : s) :
    Embedding.induce G s u = u.val := rfl

@[simp, grind =] theorem map_adj_iff (f : H ↪sg G) {u v : W} :
    G.Adj (f u) (f v) ↔ H.Adj u v := f.toEmbedding.map_adj_iff

@[simp, grind =] theorem map_posAdj_iff (f : H ↪sg G) {u v : W} :
    G.PosAdj (f u) (f v) ↔ H.PosAdj u v := f.map_posAdj_iff'

@[simp, grind =] theorem map_negAdj_iff (f : H ↪sg G) {u v : W} :
    G.NegAdj (f u) (f v) ↔ H.NegAdj u v := by
  simp only [negAdj_iff, f.map_adj_iff, f.map_posAdj_iff]

theorem map_adj (f : H ↪sg G) {u v : W} (h : H.Adj u v) : G.Adj (f u) (f v) := f.map_adj_iff.mpr h

theorem map_posAdj (f : H ↪sg G) {u v : W} (h : H.PosAdj u v) : G.PosAdj (f u) (f v) :=
  f.map_posAdj_iff.mpr h

theorem map_negAdj (f : H ↪sg G) {u v : W} (h : H.NegAdj u v) : G.NegAdj (f u) (f v) :=
  f.map_negAdj_iff.mpr h

/-- The underlying vertex map of a signed-graph embedding is injective. -/
theorem injective (f : H ↪sg G) : Function.Injective f := f.toEmbedding.injective

@[simp] theorem inj_iff (f : H ↪sg G) {u v : W} : f u = f v ↔ u = v := f.injective.eq_iff
end Embedding

/-- An isomorphism between signed graphs `H` and `G`: a `SimpleGraph` isomorphism between their
underlying graphs that preserves and reflects positive adjacency. -/
structure Iso (H : SignedSimpleGraph W) (G : SignedSimpleGraph V) where
  /-- The underlying simple-graph isomorphism. -/
  toIso : H.toSimpleGraph ≃g G.toSimpleGraph
  /-- Positive adjacency is preserved and reflected along `toIso`. -/
  map_posAdj_iff' : ∀ {u v : W}, G.PosAdj (toIso u) (toIso v) ↔ H.PosAdj u v

@[inherit_doc] scoped infixl:50 " ≃sg " => SignedSimpleGraph.Iso

namespace Iso
variable {H : SignedSimpleGraph W} {G : SignedSimpleGraph V}

/-- Coerce a signed-graph isomorphism `H ≃sg G` to its underlying vertex function `W → V`. -/
instance instFunLike : FunLike (H ≃sg G) W V where
  coe e := e.toIso
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr; exact DFunLike.coe_injective h

@[ext] theorem ext {e₁ e₂ : H ≃sg G} (h : ∀ u, e₁ u = e₂ u) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

theorem coe_toIso (e : H ≃sg G) : ⇑e.toIso = e := rfl

@[simp] theorem toIso_apply (e : H ≃sg G) (u : W) : e.toIso u = e u := rfl

@[simp] theorem coe_mk (e : H.toSimpleGraph ≃g G.toSimpleGraph)
    (h : ∀ {u v : W}, G.PosAdj (e u) (e v) ↔ H.PosAdj u v) : ⇑(Iso.mk e h) = e := rfl

/-- View a signed-graph isomorphism as an induced signed-graph embedding. -/
@[expose] def toEmbedding (e : H ≃sg G) : H ↪sg G := ⟨e.toIso.toEmbedding, e.map_posAdj_iff'⟩

@[simp] theorem toEmbedding_apply (e : H ≃sg G) (u : W) : e.toEmbedding u = e u := rfl

/-- The identity isomorphism on a signed graph. -/
@[expose] protected def refl {G : SignedSimpleGraph V} : G ≃sg G :=
  ⟨SimpleGraph.Iso.refl, Iff.rfl⟩

@[simp] theorem refl_apply {G : SignedSimpleGraph V} (u : V) : (Iso.refl : G ≃sg G) u = u := rfl

/-- Inverse of a signed-graph isomorphism. -/
@[expose, symm] def symm (e : H ≃sg G) : G ≃sg H where
  toIso := e.toIso.symm
  map_posAdj_iff' := by intro u v; rw [← e.map_posAdj_iff']; simp only [RelIso.apply_symm_apply]

@[simp] theorem symm_symm (e : H ≃sg G) : e.symm.symm = e := rfl

@[simp] theorem apply_symm_apply (e : H ≃sg G) (v : V) : e (e.symm v) = v :=
  e.toIso.apply_symm_apply v

@[simp] theorem symm_apply_apply (e : H ≃sg G) (u : W) : e.symm (e u) = u :=
  e.toIso.symm_apply_apply u

/-- Transitive composition of signed-graph isomorphisms. -/
@[expose, trans] def trans {G₁ : SignedSimpleGraph V} {G₂ : SignedSimpleGraph W}
    {G₃ : SignedSimpleGraph X} (e₁ : G₁ ≃sg G₂) (e₂ : G₂ ≃sg G₃) : G₁ ≃sg G₃ :=
  ⟨e₁.toIso.trans e₂.toIso, e₂.map_posAdj_iff'.trans e₁.map_posAdj_iff'⟩

@[simp] theorem trans_apply {G₁ : SignedSimpleGraph V} {G₂ : SignedSimpleGraph W}
    {G₃ : SignedSimpleGraph X}
    (e₁ : G₁ ≃sg G₂) (e₂ : G₂ ≃sg G₃) (u : V) : (e₁.trans e₂) u = e₂ (e₁ u) := rfl

@[simp, grind =] theorem map_adj_iff (e : H ≃sg G) {u v : W} :
    G.Adj (e u) (e v) ↔ H.Adj u v := e.toEmbedding.map_adj_iff

@[simp, grind =] theorem map_posAdj_iff (e : H ≃sg G) {u v : W} :
    G.PosAdj (e u) (e v) ↔ H.PosAdj u v := e.map_posAdj_iff'

@[simp, grind =] theorem map_negAdj_iff (e : H ≃sg G) {u v : W} :
    G.NegAdj (e u) (e v) ↔ H.NegAdj u v := e.toEmbedding.map_negAdj_iff

theorem bijective (e : H ≃sg G) : Function.Bijective e := e.toIso.bijective

/-- A signed-graph isomorphism is injective on vertices. -/
theorem injective (e : H ≃sg G) : Function.Injective e := e.toIso.injective

theorem surjective (e : H ≃sg G) : Function.Surjective e := e.toIso.surjective
end Iso

/-- Corestrict an induced signed-graph embedding to an isomorphism onto its range. -/
@[expose] noncomputable def Embedding.isoInduceRange {H : SignedSimpleGraph W}
    {G : SignedSimpleGraph V} (f : H ↪sg G) : H ≃sg G.induce (Set.range f) :=
  ⟨f.toEmbedding.isoInduceRange, f.map_posAdj_iff⟩

@[simp] theorem Embedding.isoInduceRange_apply {H : SignedSimpleGraph W} {G : SignedSimpleGraph V}
    (f : H ↪sg G) (u : W) : f.isoInduceRange u = ⟨f u, u, rfl⟩ := rfl

@[simp] theorem Embedding.isoInduceRange_symm_apply {H : SignedSimpleGraph W}
    {G : SignedSimpleGraph V}
    (f : H ↪sg G) (u : W) : f.isoInduceRange.symm ⟨f u, u, rfl⟩ = u := by
  rw [← Embedding.isoInduceRange_apply f u, Iso.symm_apply_apply]

/-- Nested vertex induction on `s' ⊆ s` is canonically isomorphic to `G.induce s'`. -/
@[expose] def induceInduceIso (G : SignedSimpleGraph V) {s s' : Set V} (h : s' ⊆ s) :
    (G.induce s).induce (Subtype.val ⁻¹' s') ≃sg G.induce s' :=
  ⟨⟨⟨fun v ↦ ⟨v.val.val, v.property⟩, fun v ↦ ⟨⟨v.val, h v.property⟩, v.property⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩, Iff.rfl⟩, Iff.rfl⟩

@[simp] theorem induceInduceIso_apply (G : SignedSimpleGraph V) {s s' : Set V} (h : s' ⊆ s)
    (v : (Subtype.val ⁻¹' s' : Set s)) : G.induceInduceIso h v = ⟨v.val.val, v.property⟩ := rfl

@[simp] theorem induceInduceIso_symm_apply (G : SignedSimpleGraph V) {s s' : Set V} (h : s' ⊆ s)
    (v : s') : (G.induceInduceIso h).symm v = ⟨⟨v.val, h v.property⟩, v.property⟩ := rfl

/-- `H.IsInducedSubgraph G` means that `H` embeds into `G` as an induced signed subgraph. -/
@[expose] def IsInducedSubgraph (H : SignedSimpleGraph W) (G : SignedSimpleGraph V) : Prop :=
  Nonempty (H ↪sg G)

theorem isInducedSubgraph_def (H : SignedSimpleGraph W) (G : SignedSimpleGraph V) :
    H.IsInducedSubgraph G = Nonempty (H ↪sg G) := rfl

@[simp, grind =] theorem isInducedSubgraph_iff {H : SignedSimpleGraph W} {G : SignedSimpleGraph V} :
    H.IsInducedSubgraph G ↔ Nonempty (H ↪sg G) := Iff.rfl

/-- Every signed graph is an induced signed subgraph of itself. -/
@[refl] theorem IsInducedSubgraph.refl (G : SignedSimpleGraph V) : G.IsInducedSubgraph G :=
  ⟨Embedding.refl⟩

/-- The induced signed-subgraph relation is transitive. -/
theorem IsInducedSubgraph.trans {G₁ : SignedSimpleGraph V} {G₂ : SignedSimpleGraph W}
    {G₃ : SignedSimpleGraph X}
    (h₁ : G₁.IsInducedSubgraph G₂) (h₂ : G₂.IsInducedSubgraph G₃) : G₁.IsInducedSubgraph G₃ := by
  obtain ⟨f⟩ := h₁; obtain ⟨g⟩ := h₂; exact ⟨g.comp f⟩

/-- Any induced signed-graph embedding witnesses `IsInducedSubgraph`. -/
theorem IsInducedSubgraph.of_embedding {H : SignedSimpleGraph W} {G : SignedSimpleGraph V}
    (f : H ↪sg G) :
    H.IsInducedSubgraph G := ⟨f⟩

/-- For any vertex subset `s : Set V`, `G.induce s` is an induced signed subgraph of `G`. -/
theorem IsInducedSubgraph.of_induce (G : SignedSimpleGraph V) (s : Set V) :
    (G.induce s).IsInducedSubgraph G := ⟨Embedding.induce G s⟩
end Morphisms

/-! ### Three-colored edge templates and template containment -/

section Templates
variable {V W X : Type*}

/-- A three-colored induced signed-graph template on vertex type `W`: an underlying simple graph
`toSimpleGraph` together with disjoint spanning subgraphs `reqPos` (required positive edges) and
`reqNeg` (required negative edges); remaining edges of `toSimpleGraph` are sign-unrestricted. -/
@[ext]
structure Template (W : Type*) where
  /-- The underlying unsigned simple graph of the template. -/
  toSimpleGraph : SimpleGraph W
  /-- Subgraph of edges required to be positive. -/
  reqPos : SimpleGraph W
  /-- Subgraph of edges required to be negative. -/
  reqNeg : SimpleGraph W
  /-- Every required-positive edge belongs to `toSimpleGraph`. -/
  reqPos_le : reqPos ≤ toSimpleGraph
  /-- Every required-negative edge belongs to `toSimpleGraph`. -/
  reqNeg_le : reqNeg ≤ toSimpleGraph
  /-- No edge is simultaneously required to be positive and required to be negative. -/
  disjoint_pos_neg : Disjoint reqPos reqNeg

/-- `S.Realizes T` holds when `S` has underlying graph `T.toSimpleGraph`, every `T.reqPos` edge is
positive in `S`, and every `T.reqNeg` edge is negative in `S`. -/
@[expose] def Realizes (S : SignedSimpleGraph W) (T : Template W) : Prop :=
  S.toSimpleGraph = T.toSimpleGraph ∧ T.reqPos ≤ S.posGraph ∧ T.reqNeg ≤ S.negGraph

theorem realizes_def (S : SignedSimpleGraph W) (T : Template W) : S.Realizes T =
    (S.toSimpleGraph = T.toSimpleGraph ∧ T.reqPos ≤ S.posGraph ∧ T.reqNeg ≤ S.negGraph) := rfl

@[grind =] theorem realizes_iff {S : SignedSimpleGraph W} {T : Template W} : S.Realizes T ↔
    S.toSimpleGraph = T.toSimpleGraph ∧ T.reqPos ≤ S.posGraph ∧ T.reqNeg ≤ S.negGraph := Iff.rfl

/-- The spanning subgraph of sign-unrestricted (black) edges of `T`. -/
@[expose] def Template.blkGraph (T : Template W) : SimpleGraph W :=
  T.toSimpleGraph \ (T.reqPos ⊔ T.reqNeg)

theorem Template.blkGraph_def (T : Template W) :
    T.blkGraph = T.toSimpleGraph \ (T.reqPos ⊔ T.reqNeg) := rfl

theorem Template.blkGraph_le (T : Template W) : T.blkGraph ≤ T.toSimpleGraph := sdiff_le

@[simp, grind =] theorem Template.blkGraph_adj (T : Template W) (u v : W) : T.blkGraph.Adj u v ↔
    T.toSimpleGraph.Adj u v ∧ ¬ T.reqPos.Adj u v ∧ ¬ T.reqNeg.Adj u v := by
  simp [blkGraph_def, not_or]

/-- Canonical realization of `T` assigning negative sign to every non-`reqPos` edge. -/
@[expose] noncomputable def Template.minPos (T : Template W) : SignedSimpleGraph W :=
  SignedSimpleGraph.mk T.toSimpleGraph T.reqPos T.reqPos_le

@[simp] theorem Template.minPos_toSimpleGraph (T : Template W) :
    T.minPos.toSimpleGraph = T.toSimpleGraph := rfl

@[simp] theorem Template.minPos_posGraph (T : Template W) : T.minPos.posGraph = T.reqPos := by
  ext u v; exact mk_posAdj _ _ _ u v

@[simp] theorem Template.minPos_negGraph (T : Template W) :
    T.minPos.negGraph = T.toSimpleGraph \ T.reqPos := by
  rw [negGraph_def, minPos_toSimpleGraph, minPos_posGraph]

/-- Every template `T` is realized by `T.minPos`. -/
theorem Template.minPos_realizes (T : Template W) : T.minPos.Realizes T :=
  ⟨rfl, T.minPos_posGraph.symm.le, fun u v hn ↦ by
    rw [minPos_negGraph]
    exact ⟨T.reqNeg_le hn, SimpleGraph.disjoint_left.mp T.disjoint_pos_neg.symm u v hn⟩⟩

/-- Canonical realization of `T` assigning positive sign to every non-`reqNeg` edge. -/
@[expose] noncomputable def Template.maxPos (T : Template W) : SignedSimpleGraph W :=
  SignedSimpleGraph.mk T.toSimpleGraph (T.toSimpleGraph \ T.reqNeg) sdiff_le

@[simp] theorem Template.maxPos_toSimpleGraph (T : Template W) :
    T.maxPos.toSimpleGraph = T.toSimpleGraph := rfl

@[simp] theorem Template.maxPos_posGraph (T : Template W) :
    T.maxPos.posGraph = T.toSimpleGraph \ T.reqNeg := by
  ext u v; exact mk_posAdj _ _ _ u v

@[simp] theorem Template.maxPos_negGraph (T : Template W) : T.maxPos.negGraph = T.reqNeg := by
  rw [negGraph_def, maxPos_toSimpleGraph, maxPos_posGraph, sdiff_sdiff_eq_self T.reqNeg_le]

/-- Every template `T` is realized by `T.maxPos`. -/
theorem Template.maxPos_realizes (T : Template W) : T.maxPos.Realizes T :=
  ⟨rfl, fun u v hp ↦ by
    rw [maxPos_posGraph]
    exact ⟨T.reqPos_le hp, SimpleGraph.disjoint_left.mp T.disjoint_pos_neg u v hp⟩,
    T.maxPos_negGraph.symm.le⟩

/-- `S` realizes `T` iff `S` lies in the sign-strengthening interval `[T.minPos, T.maxPos]`. -/
theorem realizes_iff_signLE {S : SignedSimpleGraph W} {T : Template W} :
    S.Realizes T ↔ T.minPos.SignLE S ∧ S.SignLE T.maxPos := by
  refine ⟨fun ⟨h_eq, hpos, hneg⟩ ↦ ⟨⟨h_eq.symm, ?_⟩, ⟨h_eq, fun _ _ hp ↦ ?_⟩⟩,
    fun ⟨⟨_, hpos⟩, ⟨h_eq, hmax⟩⟩ ↦ ⟨h_eq, ?_, fun _ _ hn ↦ ?_⟩⟩
  · rw [Template.minPos_posGraph]; exact hpos
  · rw [Template.maxPos_posGraph]; exact ⟨h_eq ▸ S.posGraph_le hp, fun hn ↦ (hneg hn).2 hp⟩
  · rw [← T.minPos_posGraph]; exact hpos
  · refine ⟨h_eq ▸ T.reqNeg_le hn, fun hp ↦ ?_⟩
    have hmp := hmax hp
    rw [Template.maxPos_posGraph] at hmp
    exact hmp.2 hn

/-- `G.MatchesTemplate T φ` holds when `φ : W → V` is an injection matching `T` as an induced
template in `G`. -/
@[expose] def MatchesTemplate (G : SignedSimpleGraph V) (T : Template W) (φ : W → V) : Prop :=
  Function.Injective φ ∧ (∀ u v, T.toSimpleGraph.Adj u v ↔ G.Adj (φ u) (φ v)) ∧
    (∀ u v, T.reqPos.Adj u v → G.PosAdj (φ u) (φ v)) ∧
    (∀ u v, T.reqNeg.Adj u v → G.NegAdj (φ u) (φ v))

theorem matchesTemplate_def (G : SignedSimpleGraph V) (T : Template W) (φ : W → V) :
    G.MatchesTemplate T φ = (Function.Injective φ ∧ (∀ u v, T.toSimpleGraph.Adj u v ↔
      G.Adj (φ u) (φ v)) ∧ (∀ u v, T.reqPos.Adj u v → G.PosAdj (φ u) (φ v)) ∧
      (∀ u v, T.reqNeg.Adj u v → G.NegAdj (φ u) (φ v))) := rfl
section Pullback
variable {G : SignedSimpleGraph V} {T : Template W} {φ : W → V}
@[grind =] theorem matchesTemplate_iff : G.MatchesTemplate T φ ↔ Function.Injective φ ∧
    (∀ u v, T.toSimpleGraph.Adj u v ↔ G.Adj (φ u) (φ v)) ∧ (∀ u v, T.reqPos.Adj u v →
      G.PosAdj (φ u) (φ v)) ∧ (∀ u v, T.reqNeg.Adj u v → G.NegAdj (φ u) (φ v)) := Iff.rfl

/-- `φ : W → V` matches `T` in `G` iff `φ` is injective and maps `T.reqPos` to positive edges,
`T.reqNeg` to negative edges, `T.blkGraph` to edges, and distinct non-adjacent pairs to
non-edges of `G`. -/
theorem matchesTemplate_iff_blkGraph : G.MatchesTemplate T φ ↔ Function.Injective φ ∧
    (∀ u v, T.reqPos.Adj u v → G.PosAdj (φ u) (φ v)) ∧ (∀ u v, T.reqNeg.Adj u v →
      G.NegAdj (φ u) (φ v)) ∧ (∀ u v, T.blkGraph.Adj u v → G.Adj (φ u) (φ v)) ∧
    (∀ u v, u ≠ v → ¬ T.toSimpleGraph.Adj u v → ¬ G.Adj (φ u) (φ v)) := by
  classical
  refine ⟨fun ⟨hinj, hadj, hpos, hneg⟩ ↦ ⟨hinj, hpos, hneg,
    fun u v hb ↦ (hadj u v).mp (T.blkGraph_le hb), fun u v _ hna hg ↦ hna ((hadj u v).mpr hg)⟩,
    fun ⟨hinj, hpos, hneg, hblk, hnon⟩ ↦ ⟨hinj, fun u v ↦ ⟨fun h ↦
      if hp : T.reqPos.Adj u v then (hpos u v hp).adj else if hn : T.reqNeg.Adj u v then
        (hneg u v hn).adj else hblk u v ((T.blkGraph_adj u v).mpr ⟨h, hp, hn⟩),
      fun h ↦ by_contra fun hna ↦ hnon u v (by rintro rfl; exact G.not_adj_self _ h) hna h⟩,
    hpos, hneg⟩⟩

/-- The canonical pullback realization of `T` along a matching injection `φ : W → V`. -/
@[expose] noncomputable def MatchesTemplate.pullback (h : G.MatchesTemplate T φ) :
    SignedSimpleGraph W :=
  mk T.toSimpleGraph (G.posGraph.comap φ) (fun _ _ hp ↦ (h.2.1 _ _).mpr (G.posGraph_le hp))

@[simp] theorem MatchesTemplate.pullback_toSimpleGraph (h : G.MatchesTemplate T φ) :
    h.pullback.toSimpleGraph = T.toSimpleGraph := rfl

@[simp] theorem MatchesTemplate.pullback_posGraph (h : G.MatchesTemplate T φ) :
    h.pullback.posGraph = G.posGraph.comap φ := by
  ext u v; exact mk_posAdj _ _ _ u v

/-- The pullback realization along a matching injection realizes `T`. -/
theorem MatchesTemplate.pullback_realizes (h : G.MatchesTemplate T φ) : h.pullback.Realizes T :=
  ⟨rfl, fun u v hp ↦ by rw [pullback_posGraph]; exact h.2.2.1 u v hp,
    fun u v hn ↦ ⟨T.reqNeg_le hn, by
      rw [pullback_posGraph]; exact (h.2.2.2 u v hn).not_posAdj⟩⟩

/-- The induced signed-graph embedding `h.pullback ↪sg G` whose underlying map is `φ`. -/
@[expose] noncomputable def MatchesTemplate.pullbackEmbedding (h : G.MatchesTemplate T φ) :
    h.pullback ↪sg G :=
  ⟨⟨⟨φ, h.1⟩, fun {u v} ↦ (h.2.1 u v).symm⟩, by
    intro u v; change G.PosAdj (φ u) (φ v) ↔ h.pullback.PosAdj u v
    rw [posAdj_def (G := h.pullback), MatchesTemplate.pullback_posGraph]; rfl⟩

@[simp] theorem MatchesTemplate.pullbackEmbedding_apply (h : G.MatchesTemplate T φ) (u : W) :
    h.pullbackEmbedding u = φ u := rfl

/-- Any realization `S` of `T` embedding into `G` via `φ` coincides with `h.pullback`. -/
theorem MatchesTemplate.eq_pullback (h : G.MatchesTemplate T φ) {S : SignedSimpleGraph W}
    (hS : S.Realizes T) {e : S ↪sg G} (he : ⇑e = φ) : S = h.pullback :=
  ext_adj (fun _ _ ↦ by rw [adj_def, adj_def, hS.1, pullback_toSimpleGraph])
    (fun _ _ ↦ by
      rw [← e.map_posAdj_iff, he, posAdj_def (G := h.pullback), pullback_posGraph]; rfl)

/-- Any signed embedding from a realization `S` of `T` into `G` yields a matching injection. -/
theorem Realizes.matchesTemplate {S : SignedSimpleGraph W} (hS : S.Realizes T) (e : S ↪sg G) :
    G.MatchesTemplate T e :=
  ⟨e.injective, fun u v ↦ by rw [← hS.1]; exact e.map_adj_iff.symm,
    fun u v hp ↦ e.map_posAdj (hS.2.1 hp), fun u v hn ↦ e.map_negAdj (hS.2.2 hn)⟩

/-- An injection `φ : W → V` matches `T` in `G` iff there exists a unique realization `S` of `T`
admitting a signed embedding `S ↪sg G` with underlying vertex map `φ`. -/
theorem matchesTemplate_iff_existsUnique_realizes :
    G.MatchesTemplate T φ ↔ ∃! S : SignedSimpleGraph W, S.Realizes T ∧ ∃ e : S ↪sg G, ⇑e = φ := by
  refine ⟨fun h ↦ ⟨h.pullback, ⟨h.pullback_realizes, h.pullbackEmbedding, rfl⟩,
    fun _ ⟨hS, _, he⟩ ↦ h.eq_pullback hS he⟩, ?_⟩
  rintro ⟨_, ⟨hS, e, rfl⟩, _⟩; exact hS.matchesTemplate e
end Pullback

/-- `G.ContainsTemplate T` holds when some realization `S` of `T` embeds into `G` as an induced
signed subgraph. -/
@[expose] def ContainsTemplate (G : SignedSimpleGraph V) (T : Template W) : Prop :=
  ∃ S : SignedSimpleGraph W, S.Realizes T ∧ Nonempty (S ↪sg G)

theorem containsTemplate_def (G : SignedSimpleGraph V) (T : Template W) :
    G.ContainsTemplate T = ∃ S : SignedSimpleGraph W, S.Realizes T ∧ Nonempty (S ↪sg G) := rfl

/-- `G` contains `T` iff there is an induced `SimpleGraph` embedding `f : T.toSimpleGraph ↪g
G.toSimpleGraph` sending `T.reqPos` edges to positive edges of `G` and `T.reqNeg` edges to negative
edges of `G`. -/
theorem containsTemplate_iff {G : SignedSimpleGraph V} {T : Template W} : G.ContainsTemplate T ↔
    ∃ f : T.toSimpleGraph ↪g G.toSimpleGraph,
      (∀ u v, T.reqPos.Adj u v → G.PosAdj (f u) (f v)) ∧
      (∀ u v, T.reqNeg.Adj u v → G.NegAdj (f u) (f v)) :=
  ⟨fun ⟨_, hS, ⟨e⟩⟩ ↦ let hm := hS.matchesTemplate e
      ⟨⟨⟨e, hm.1⟩, fun {u v} ↦ (hm.2.1 u v).symm⟩, hm.2.2.1, hm.2.2.2⟩,
    fun ⟨f, hpos, hneg⟩ ↦ let hm : G.MatchesTemplate T f :=
        ⟨f.injective, fun _ _ ↦ f.map_adj_iff.symm, hpos, hneg⟩
      ⟨hm.pullback, hm.pullback_realizes, ⟨hm.pullbackEmbedding⟩⟩⟩

/-- Template containment pushes forward along induced signed-graph embeddings. -/
theorem ContainsTemplate.of_embedding {H : SignedSimpleGraph X} {G : SignedSimpleGraph V}
    {T : Template W}
    (h : H.ContainsTemplate T) (f : H ↪sg G) : G.ContainsTemplate T := by
  obtain ⟨S, hS, ⟨e⟩⟩ := h; exact ⟨S, hS, ⟨f.comp e⟩⟩

/-- Template containment in `G.induce s` implies template containment in `G`. -/
theorem ContainsTemplate.of_induce {G : SignedSimpleGraph V} {s : Set V} {T : Template W}
    (h : (G.induce s).ContainsTemplate T) : G.ContainsTemplate T :=
  h.of_embedding (Embedding.induce G s)

/-- Signed-graph isomorphisms preserve and reflect template containment. -/
theorem Iso.containsTemplate_iff {H : SignedSimpleGraph X} {G : SignedSimpleGraph V}
    {T : Template W}
    (e : H ≃sg G) : H.ContainsTemplate T ↔ G.ContainsTemplate T :=
  ⟨fun h ↦ h.of_embedding e.toEmbedding, fun h ↦ h.of_embedding e.symm.toEmbedding⟩
end Templates

/-! ### Concrete benchmark witnesses on `Fin 2` and `Fin 3` -/

section Benchmarks

/-- The all-positive complete signed graph on `Fin 2` is nontrivial and not all-negative. -/
theorem isNontrivial_allPos_top_fin2 : (allPos (⊤ : SimpleGraph (Fin 2))).IsNontrivial ∧
    ¬ (allPos (⊤ : SimpleGraph (Fin 2))).IsNegative :=
  ⟨isNontrivial_iff.mpr ⟨0, 1, by simp⟩,
    fun h ↦ allPos_negAdj _ 0 1 (isNegative_iff_forall.mp h 0 1 (by simp))⟩

/-- The all-positive edge on `Fin 2` does not embed as an induced signed subgraph into the
all-negative edge on `Fin 2`, even though both have underlying simple graph `⊤`. -/
theorem not_isInducedSubgraph_allPos_allNeg_top_fin2 :
    ¬ (allPos (⊤ : SimpleGraph (Fin 2))).IsInducedSubgraph
        (allNeg (⊤ : SimpleGraph (Fin 2))) := by
  rintro ⟨f⟩; exact allNeg_posAdj _ (f 0) (f 1) (f.map_posAdj (u := 0) (v := 1) (by simp))

private def mixedTriangleTemplate : Template (Fin 3) where
  toSimpleGraph := ⊤
  reqPos := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1)}
  reqNeg := SimpleGraph.fromEdgeSet {s((1 : Fin 3), 2)}
  reqPos_le := le_top
  reqNeg_le := le_top
  disjoint_pos_neg := by
    rw [SimpleGraph.disjoint_left]; intro u v hp hn
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hp hn; omega

private lemma mem_fromEdgeSet_pair {V : Type*} {a b u v : V} {P : V → V → Prop}
    (hsymm : ∀ x y, P x y → P y x) (hab : P a b)
    (h : (SimpleGraph.fromEdgeSet {s(a, b)}).Adj u v) : P u v := by
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hab, hsymm _ _ hab]

/-- Concrete mixed-sign benchmark on `Fin 3`: there exist a three-colored triangle template `T`
with `{0, 1}` required positive, `{1, 2}` required negative, and `{0, 2}` sign-unrestricted, and
nontrivial mixed-sign triangles `G₁, G₂` (with `{0, 2}` positive in `G₁` and negative in `G₂`) such
that `G₁` is neither positive nor negative, both `G₁` and `G₂` contain `T`, and `allPos ⊤` on
`Fin 3` avoids `T`. -/
theorem exists_mixed_signedGraph_fin3_benchmark :
    ∃ (T : Template (Fin 3)) (G₁ G₂ : SignedSimpleGraph (Fin 3)),
      T.toSimpleGraph = ⊤ ∧ T.reqPos.Adj 0 1 ∧ T.reqNeg.Adj 1 2 ∧
      ¬ T.reqPos.Adj 0 2 ∧ ¬ T.reqNeg.Adj 0 2 ∧
      G₁.IsNontrivial ∧ ¬ G₁.IsPositive ∧ ¬ G₁.IsNegative ∧
      G₁.PosAdj 0 2 ∧ G₂.NegAdj 0 2 ∧ G₁.ContainsTemplate T ∧ G₂.ContainsTemplate T ∧
      ¬ (allPos (⊤ : SimpleGraph (Fin 3))).ContainsTemplate T := by
  let G₁ : SignedSimpleGraph (Fin 3) := (allPos (⊤ : SimpleGraph (Fin 3))).withEdge 1 2 false
  let G₂ : SignedSimpleGraph (Fin 3) := (allNeg (⊤ : SimpleGraph (Fin 3))).withEdge 0 1 true
  have hG₁_pos01 : G₁.PosAdj 0 1 := (withEdge_posAdj_false _ 1 2 0 1).mpr ⟨by simp, by decide⟩
  have hG₁_neg12 : G₁.NegAdj 1 2 := by
    rw [negAdj_iff, withEdge_adj, withEdge_posAdj_false]
    exact ⟨.inl (by simp), fun ⟨_, hne⟩ ↦ hne rfl⟩
  have hG₁_pos02 : G₁.PosAdj 0 2 := (withEdge_posAdj_false _ 1 2 0 2).mpr ⟨by simp, by decide⟩
  have hG₂_pos01 : G₂.PosAdj 0 1 := (withEdge_posAdj_true _ 0 1 0 1).mpr (.inr ⟨rfl, by decide⟩)
  have hG₂_neg12 : G₂.NegAdj 1 2 := by
    rw [negAdj_iff, withEdge_adj, withEdge_posAdj_true]
    exact ⟨.inl (by simp), fun h ↦ h.elim (allNeg_posAdj _ 1 2) fun ⟨heq, _⟩ ↦ by
      revert heq; decide⟩
  have hG₂_neg02 : G₂.NegAdj 0 2 := by
    rw [negAdj_iff, withEdge_adj, withEdge_posAdj_true]
    exact ⟨.inl (by simp), fun h ↦ h.elim (allNeg_posAdj _ 0 2) fun ⟨heq, _⟩ ↦ by
      revert heq; decide⟩
  have hT₁ : G₁.ContainsTemplate mixedTriangleTemplate :=
    containsTemplate_iff.mpr ⟨⟨Function.Embedding.refl _, by simp [G₁, mixedTriangleTemplate]⟩,
      fun _ _ h ↦ mem_fromEdgeSet_pair (fun _ _ ↦ PosAdj.symm) hG₁_pos01 h,
      fun _ _ h ↦ mem_fromEdgeSet_pair (fun _ _ ↦ NegAdj.symm) hG₁_neg12 h⟩
  have hT₂ : G₂.ContainsTemplate mixedTriangleTemplate :=
    containsTemplate_iff.mpr ⟨⟨Function.Embedding.refl _, by simp [G₂, mixedTriangleTemplate]⟩,
      fun _ _ h ↦ mem_fromEdgeSet_pair (fun _ _ ↦ PosAdj.symm) hG₂_pos01 h,
      fun _ _ h ↦ mem_fromEdgeSet_pair (fun _ _ ↦ NegAdj.symm) hG₂_neg12 h⟩
  have hNot : ¬ (allPos (⊤ : SimpleGraph (Fin 3))).ContainsTemplate mixedTriangleTemplate := by
    rw [containsTemplate_iff]; rintro ⟨f, _, hneg⟩
    exact allPos_negAdj _ (f 1) (f 2) (hneg 1 2 (by simp [mixedTriangleTemplate]))
  exact ⟨mixedTriangleTemplate, G₁, G₂, rfl, by simp [mixedTriangleTemplate],
    by simp [mixedTriangleTemplate], by simp [mixedTriangleTemplate],
    by simp [mixedTriangleTemplate], isNontrivial_iff.mpr ⟨0, 1, hG₁_pos01.adj⟩,
    fun hp ↦ hp.not_negAdj hG₁_neg12,
    fun hn ↦ (isNegative_iff_forall.mp hn 0 1 hG₁_pos01.adj).not_posAdj hG₁_pos01,
    hG₁_pos02, hG₂_neg02, hT₁, hT₂, hNot⟩
end Benchmarks

end SignedSimpleGraph

end SimpleGraph
