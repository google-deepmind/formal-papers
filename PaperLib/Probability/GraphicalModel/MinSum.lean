module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Discrete Factor Graphs and Exact Min-Sum Belief Propagation on Forests

Discrete factor graphs with extended-real (`WithTop ℝ`) unary and local factor energy functions,
their bipartite incidence graphs, minimum-energy marginals, directed subtree decompositions on
acyclic factor graphs, exact min-sum message-passing fixed-point equations on forests, exactness
of min-sum beliefs on trees, global MAP optimality under unique energy minimizers, and explicit
chain and four-cycle witnesses.

## Main declarations
- `ProbabilityTheory.DiscreteFactorGraph`, `ProbabilityTheory.DiscreteFactorGraph.bipartiteGraph`,
  `ProbabilityTheory.DiscreteFactorGraph.IsAcyclic`,
  `ProbabilityTheory.DiscreteFactorGraph.IsTree`: discrete factor graphs and bipartite incidence.
- `ProbabilityTheory.DiscreteFactorGraph.energy`, `ProbabilityTheory.DiscreteFactorGraph.minEnergy`,
  `ProbabilityTheory.DiscreteFactorGraph.configFiber`,
  `ProbabilityTheory.DiscreteFactorGraph.minMarginal`,
  `ProbabilityTheory.DiscreteFactorGraph.minMarginal_le_energy`,
  `ProbabilityTheory.DiscreteFactorGraph.minEnergy_eq_inf_minMarginal`,
  `ProbabilityTheory.DiscreteFactorGraph.eq_of_isMin_energy_of_unique`: global energy and
  min-marginals.
- `ProbabilityTheory.subtreeVerts`, `ProbabilityTheory.DiscreteFactorGraph.regionEnergy`,
  `ProbabilityTheory.DiscreteFactorGraph.directedSubtreeEnergy`,
  `ProbabilityTheory.DiscreteFactorGraph.varToFactorMsg`,
  `ProbabilityTheory.DiscreteFactorGraph.factorToVarMsg`,
  `ProbabilityTheory.DiscreteFactorGraph.minSumBelief`: directed subtree energies and min-sum
  messages.
- `ProbabilityTheory.DiscreteFactorGraph.varToFactorMsg_eq`,
  `ProbabilityTheory.DiscreteFactorGraph.factorToVarMsg_eq`,
  `ProbabilityTheory.DiscreteFactorGraph.minMarginal_eq_minSumBelief_add_offComponent`,
  `ProbabilityTheory.DiscreteFactorGraph.minSumBelief_eq_minMarginal`,
  `ProbabilityTheory.DiscreteFactorGraph.minSumBelief_lt_of_unique_isMin`: min-sum recursion,
  exactness on trees, and global MAP optimality on forests.
- `ProbabilityTheory.chainParityFG`, `ProbabilityTheory.chainParityMinConfig`,
  `ProbabilityTheory.isAcyclic_chainParityFG`, `ProbabilityTheory.minSumBelief_chainParityFG_lt`,
  `ProbabilityTheory.fourCycleFG`, `ProbabilityTheory.not_isAcyclic_fourCycleFG`: concrete chain
  and four-cycle witnesses.

## References

* Mohammad Rowshan, *Bias-Aware BP Decoding of Quantum Codes via Directional Degeneracy*,
  arXiv:2601.07240 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Discrete Factor Graphs and Bipartite Incidence -/

section FactorGraphDef

/-- A discrete factor graph over variable index set `V`, factor index set `F`, and local state
spaces `α : V → Type*`, with extended-real (`WithTop ℝ`) unary potentials and local factors. -/
@[ext]
structure DiscreteFactorGraph (V F : Type*) (α : V → Type*) where
  /-- Incidence relation `adj i a` indicating that variable `i` participates in factor `a`. -/
  adj : V → F → Prop
  /-- Unary cost function at variable `i`. -/
  unary : ∀ i : V, α i → WithTop ℝ
  /-- Factor cost function at factor `a`. -/
  factor : F → (∀ i : V, α i) → WithTop ℝ
  /-- Locality: factor `a` depends only on variables adjacent to `a`. -/
  factor_local : ∀ a (x y : ∀ i : V, α i), (∀ i, adj i a → x i = y i) → factor a x = factor a y

namespace DiscreteFactorGraph

variable {V F : Type*} {α : V → Type*}

/-- Bipartite simple graph on `V ⊕ F` connecting `.inl i` and `.inr a` iff `FG.adj i a`. -/
def bipartiteGraph (FG : DiscreteFactorGraph V F α) : SimpleGraph (V ⊕ F) where
  Adj u v := match u, v with
    | .inl i, .inr a => FG.adj i a
    | .inr a, .inl i => FG.adj i a
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

/-- Definitional equality for `DiscreteFactorGraph.bipartiteGraph`. -/
lemma bipartiteGraph_def (FG : DiscreteFactorGraph V F α) :
    FG.bipartiteGraph =
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inr a => FG.adj i a
          | .inr a, .inl i => FG.adj i a
          | _, _ => False
        symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
        loopless := ⟨fun u ↦ by cases u <;> simp⟩ } := rfl

/-- Adjacency in `FG.bipartiteGraph` from variable `.inl i` to factor `.inr a`. -/
@[simp, grind =]
lemma bipartiteGraph_adj_inl_inr (FG : DiscreteFactorGraph V F α) (i : V) (a : F) :
    FG.bipartiteGraph.Adj (.inl i) (.inr a) ↔ FG.adj i a := Iff.rfl

/-- Adjacency in `FG.bipartiteGraph` from factor `.inr a` to variable `.inl i`. -/
@[simp, grind =]
lemma bipartiteGraph_adj_inr_inl (FG : DiscreteFactorGraph V F α) (a : F) (i : V) :
    FG.bipartiteGraph.Adj (.inr a) (.inl i) ↔ FG.adj i a := Iff.rfl

/-- Variable vertices are never adjacent in `FG.bipartiteGraph`. -/
@[simp, grind =]
lemma bipartiteGraph_adj_inl_inl (FG : DiscreteFactorGraph V F α) (i j : V) :
    FG.bipartiteGraph.Adj (.inl i) (.inl j) ↔ False := Iff.rfl

/-- Factor vertices are never adjacent in `FG.bipartiteGraph`. -/
@[simp, grind =]
lemma bipartiteGraph_adj_inr_inr (FG : DiscreteFactorGraph V F α) (a b : F) :
    FG.bipartiteGraph.Adj (.inr a) (.inr b) ↔ False := Iff.rfl

/-- A discrete factor graph is *acyclic* (a forest) if its bipartite incidence graph is acyclic. -/
def IsAcyclic (FG : DiscreteFactorGraph V F α) : Prop :=
  FG.bipartiteGraph.IsAcyclic

/-- Definitional equality for `DiscreteFactorGraph.IsAcyclic`. -/
lemma isAcyclic_def (FG : DiscreteFactorGraph V F α) :
    FG.IsAcyclic = FG.bipartiteGraph.IsAcyclic := rfl

/-- Characterization of `FG.IsAcyclic` via acyclicity of `FG.bipartiteGraph`. -/
@[simp, grind =]
lemma isAcyclic_iff (FG : DiscreteFactorGraph V F α) :
    FG.IsAcyclic ↔ FG.bipartiteGraph.IsAcyclic := Iff.rfl

/-- A discrete factor graph is a *tree* if its bipartite incidence graph is a tree. -/
def IsTree (FG : DiscreteFactorGraph V F α) : Prop :=
  FG.bipartiteGraph.IsTree

/-- Definitional equality for `DiscreteFactorGraph.IsTree`. -/
lemma isTree_def (FG : DiscreteFactorGraph V F α) :
    FG.IsTree = FG.bipartiteGraph.IsTree := rfl

/-- Characterization of `FG.IsTree` via `FG.bipartiteGraph.IsTree`. -/
@[simp, grind =]
lemma isTree_iff (FG : DiscreteFactorGraph V F α) :
    FG.IsTree ↔ FG.bipartiteGraph.IsTree := Iff.rfl

/-- Every tree factor graph is acyclic. -/
lemma IsTree.isAcyclic {FG : DiscreteFactorGraph V F α} (h : FG.IsTree) : FG.IsAcyclic :=
  SimpleGraph.IsTree.isAcyclic h

end DiscreteFactorGraph

end FactorGraphDef

/-! ### 2. Global Energy, Minimum Energy, and Min-Marginals -/

section EnergyAndMarginals

namespace DiscreteFactorGraph

variable {V F : Type*} [Fintype V] [Fintype F] {α : V → Type*}

/-- Total extended-real energy $E(x) = \sum_{i \in V} \theta_i(x_i) + \sum_{a \in F} \psi_a(x)$. -/
def energy (FG : DiscreteFactorGraph V F α) (x : ∀ i : V, α i) : WithTop ℝ :=
  (∑ i : V, FG.unary i (x i)) + ∑ a : F, FG.factor a x

/-- Definitional equality for `DiscreteFactorGraph.energy`. -/
lemma energy_def (FG : DiscreteFactorGraph V F α) (x : ∀ i : V, α i) :
    FG.energy x = (∑ i : V, FG.unary i (x i)) + ∑ a : F, FG.factor a x := rfl

/-- Fiber of global configurations `x : ∀ j, α j` satisfying `x i = s`. -/
noncomputable def configFiber [∀ i, Fintype (α i)] (i : V) (s : α i) :
    Finset (∀ j : V, α j) := by
  classical
  exact Finset.univ.filter (fun x : ∀ j : V, α j ↦ x i = s)

/-- Membership in `configFiber i s`. -/
@[simp, grind =]
lemma mem_configFiber_iff [∀ i, Fintype (α i)] {i : V} {s : α i} {x : ∀ j : V, α j} :
    x ∈ configFiber i s ↔ x i = s := by
  dsimp only [configFiber]; simp

/-- Every configuration fiber `configFiber i s` is nonempty when each local alphabet is nonempty. -/
lemma configFiber_nonempty [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (i : V) (s : α i) : (configFiber i s).Nonempty := by
  classical
  refine ⟨fun j ↦ if h : j = i then h ▸ s else Classical.arbitrary (α j), ?_⟩
  rw [mem_configFiber_iff]; simp

/-- Global minimum energy $\min_{x} E(x)$ over all configurations. -/
noncomputable def minEnergy [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (FG : DiscreteFactorGraph V F α) : WithTop ℝ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty FG.energy

/-- Definitional equality for `DiscreteFactorGraph.minEnergy` with explicit `Fintype`. -/
lemma minEnergy_def [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (FG : DiscreteFactorGraph V F α) [inst : Fintype (∀ i : V, α i)] :
    FG.minEnergy = (@Finset.univ _ inst).inf' (@Finset.univ_nonempty _ inst _) FG.energy := by
  dsimp only [minEnergy]
  exact congrArg (fun i : Fintype (∀ j : V, α j) ↦
    (@Finset.univ _ i).inf' (@Finset.univ_nonempty _ i _) FG.energy)
    (Subsingleton.elim _ inst)

/-- The global minimum energy is bounded above by the energy of any configuration. -/
theorem minEnergy_le_energy [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (FG : DiscreteFactorGraph V F α) (x : ∀ i : V, α i) :
    FG.minEnergy ≤ FG.energy x := by
  classical
  rw [minEnergy_def]
  exact Finset.inf'_le FG.energy (Finset.mem_univ x)

/-- There exists a configuration attaining `FG.minEnergy`. -/
theorem exists_eq_minEnergy [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (FG : DiscreteFactorGraph V F α) :
    ∃ x : ∀ i : V, α i, FG.minEnergy = FG.energy x := by
  classical
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty FG.energy
  exact ⟨x, by rw [minEnergy_def]; exact hx⟩

/-- Minimum-energy marginal $\mu_i(s) = \min_{x : x_i = s} E(x)$ at variable `i` and state `s`. -/
noncomputable def minMarginal [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (FG : DiscreteFactorGraph V F α) (i : V) (s : α i) : WithTop ℝ :=
  (configFiber i s).inf' (configFiber_nonempty i s) FG.energy

/-- Definitional equality for `DiscreteFactorGraph.minMarginal`. -/
lemma minMarginal_def [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (FG : DiscreteFactorGraph V F α) (i : V) (s : α i) :
    FG.minMarginal i s = (configFiber i s).inf' (configFiber_nonempty i s) FG.energy := rfl

/-- The min-marginal at `(i, x i)` is at most `FG.energy x`. -/
theorem minMarginal_le_energy [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (FG : DiscreteFactorGraph V F α) (i : V) (x : ∀ j : V, α j) :
    FG.minMarginal i (x i) ≤ FG.energy x :=
  Finset.inf'_le FG.energy (mem_configFiber_iff.mpr rfl)

/-- For every `(i, s)`, there exists a configuration `x` with `x i = s` attaining
`FG.minMarginal i s`. -/
theorem exists_eq_minMarginal [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (FG : DiscreteFactorGraph V F α) (i : V) (s : α i) :
    ∃ x : ∀ j : V, α j, x i = s ∧ FG.minMarginal i s = FG.energy x := by
  obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_inf' (configFiber_nonempty i s) FG.energy
  exact ⟨x, mem_configFiber_iff.mp hx, heq⟩

/-- The global minimum energy is at most every min-marginal. -/
theorem minEnergy_le_minMarginal [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (FG : DiscreteFactorGraph V F α) (i : V) (s : α i) :
    FG.minEnergy ≤ FG.minMarginal i s := by
  obtain ⟨x, -, hx⟩ := FG.exists_eq_minMarginal i s
  rw [hx]
  exact FG.minEnergy_le_energy x

/-- Minimizing the min-marginal at any variable `i` recovers the global minimum energy. -/
theorem minEnergy_eq_inf_minMarginal [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (FG : DiscreteFactorGraph V F α) (i : V) :
    FG.minEnergy = Finset.univ.inf' Finset.univ_nonempty (FG.minMarginal i) := by
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦
    FG.minEnergy_le_minMarginal i s) ?_
  obtain ⟨x, hx⟩ := FG.exists_eq_minEnergy
  rw [hx]
  exact le_trans (Finset.inf'_le (FG.minMarginal i) (Finset.mem_univ (x i)))
    (FG.minMarginal_le_energy i x)

/-- If `xStar` is the unique global minimizer of `FG.energy`, then for every variable `i` and
every state `s ≠ xStar i`, `FG.minMarginal i (xStar i) < FG.minMarginal i s`. -/
theorem eq_of_isMin_energy_of_unique [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (FG : DiscreteFactorGraph V F α) {xStar : ∀ j : V, α j}
    (hmin : ∀ x : ∀ j : V, α j, FG.energy xStar ≤ FG.energy x)
    (huniq : ∀ x : ∀ j : V, α j, FG.energy x = FG.energy xStar → x = xStar)
    (i : V) {s : α i} (hs : s ≠ xStar i) :
    FG.minMarginal i (xStar i) < FG.minMarginal i s := by
  obtain ⟨x', hx's, hx'eq⟩ := FG.exists_eq_minMarginal i s
  have hne : x' ≠ xStar := fun h ↦ hs (hx's.symm.trans (congrFun h i))
  have hlt : FG.energy xStar < FG.energy x' :=
    lt_of_le_of_ne (hmin x') (fun heq ↦ hne (huniq x' heq.symm))
  exact lt_of_le_of_lt (FG.minMarginal_le_energy i xStar) (hx'eq ▸ hlt)

end DiscreteFactorGraph

end EnergyAndMarginals

/-! ### 3. Directed Subtree Decomposition and Exact Min-Sum Belief Propagation -/

section SubtreeDecomposition

/-- Set of vertices in the `v`-component of `G \ {s(u, v)}`, representing the directed subtree
rooted at `v` away from `u`. -/
def subtreeVerts {W : Type*} (G : SimpleGraph W) (u v : W) : Set W :=
  {w : W | (G.deleteEdges {s(u, v)}).Reachable v w}

/-- Definitional equality for `subtreeVerts`. -/
lemma subtreeVerts_def {W : Type*} (G : SimpleGraph W) (u v : W) :
    subtreeVerts G u v = {w : W | (G.deleteEdges {s(u, v)}).Reachable v w} := rfl

/-- Membership characterization of `subtreeVerts G u v`. -/
@[simp, grind =]
lemma mem_subtreeVerts_iff {W : Type*} {G : SimpleGraph W} {u v w : W} :
    w ∈ subtreeVerts G u v ↔ (G.deleteEdges {s(u, v)}).Reachable v w := Iff.rfl

/-- The target endpoint `v` always lies in `subtreeVerts G u v`. -/
lemma mem_subtreeVerts_self {W : Type*} (G : SimpleGraph W) (u v : W) :
    v ∈ subtreeVerts G u v :=
  SimpleGraph.Reachable.refl v

/-- In an acyclic graph, the source endpoint `u` of an edge `G.Adj u v` does not belong to
`subtreeVerts G u v`. -/
lemma notMem_subtreeVerts_left {W : Type*} {G : SimpleGraph W} (hacyc : G.IsAcyclic)
    {u v : W} (hadj : G.Adj u v) : u ∉ subtreeVerts G u v := by
  have hbr : ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
    SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hacyc hadj)
  exact fun hvu ↦ hbr hvu.symm

/-- Stepping along an edge `G.Adj w z` with `z ≠ u` preserves membership in `subtreeVerts G u v`
when `G` is acyclic and `G.Adj u v`. -/
lemma mem_subtreeVerts_of_adj {W : Type*} {G : SimpleGraph W} (hacyc : G.IsAcyclic)
    {u v w z : W} (hadj : G.Adj u v) (hw : w ∈ subtreeVerts G u v)
    (hwz : G.Adj w z) (hzu : z ≠ u) : z ∈ subtreeVerts G u v := by
  refine hw.trans (SimpleGraph.Adj.reachable ?_)
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨hwz, fun heq ↦ ?_⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
  · exact notMem_subtreeVerts_left hacyc hadj hw
  · exact hzu rfl

/-- In an acyclic graph, directed subtrees toward distinct neighbors `w₁ ≠ w₂` of `r` are
disjoint. -/
lemma subtreeVerts_disjoint_of_ne {W : Type*} {G : SimpleGraph W} (hacyc : G.IsAcyclic)
    {r w₁ w₂ : W} (hw₁ : G.Adj r w₁) (hw₂ : G.Adj r w₂) (hne : w₁ ≠ w₂) :
    Disjoint (subtreeVerts G r w₁) (subtreeVerts G r w₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨p₁, hp₁⟩ := hz₁.exists_isPath
  obtain ⟨p₂, hp₂⟩ := hz₂.exists_isPath
  let f₁ : G.deleteEdges {s(r, w₁)} →g G := SimpleGraph.Hom.ofLE (G.deleteEdges_le _)
  let f₂ : G.deleteEdges {s(r, w₂)} →g G := SimpleGraph.Hom.ofLE (G.deleteEdges_le _)
  have hp₁' : (p₁.map f₁).IsPath := hp₁.map Function.injective_id
  have hp₂' : (p₂.map f₂).IsPath := hp₂.map Function.injective_id
  have hr₁ : r ∉ (p₁.map f₁).support := fun hmem ↦ by
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
    obtain ⟨x, hx, hxr⟩ := hmem
    have hxr' : x = r := hxr
    rw [hxr'] at hx
    exact notMem_subtreeVerts_left hacyc hw₁ (p₁.reachable_of_mem_support p₁.start_mem_support hx)
  have hr₂ : r ∉ (p₂.map f₂).support := fun hmem ↦ by
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
    obtain ⟨x, hx, hxr⟩ := hmem
    have hxr' : x = r := hxr
    rw [hxr'] at hx
    exact notMem_subtreeVerts_left hacyc hw₂ (p₂.reachable_of_mem_support p₂.start_mem_support hx)
  have hq₁ : (SimpleGraph.Walk.cons hw₁ (p₁.map f₁)).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff hw₁ _).mpr ⟨hp₁', hr₁⟩
  have hq₂ : (SimpleGraph.Walk.cons hw₂ (p₂.map f₂)).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff hw₂ _).mpr ⟨hp₂', hr₂⟩
  have heq : SimpleGraph.Walk.cons hw₁ (p₁.map f₁) = SimpleGraph.Walk.cons hw₂ (p₂.map f₂) :=
    Subtype.ext_iff.mp ((hacyc.subsingleton_path r z).elim ⟨_, hq₁⟩ ⟨_, hq₂⟩)
  exact hne (by simpa using congrArg SimpleGraph.Walk.snd heq)

/-- Recursive decomposition of `subtreeVerts G u v` around `v` into `{v}` and the child subtrees
`subtreeVerts G v w` for neighbors `w ≠ u` of `v`. -/
theorem subtreeVerts_eq_insert_biUnion {W : Type*} {G : SimpleGraph W} (hacyc : G.IsAcyclic)
    {u v : W} (hadj : G.Adj u v) :
    subtreeVerts G u v = insert v (⋃ w ∈ {w : W | G.Adj v w ∧ w ≠ u}, subtreeVerts G v w) := by
  ext z
  simp only [mem_subtreeVerts_iff, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    exists_prop]
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · by_cases hzv : z = v
    · exact Or.inl hzv
    · obtain ⟨p, hp⟩ := hz.exists_isPath
      have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hzv)
      have hadj_snd := p.adj_snd hnil
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj_snd
      refine Or.inr ⟨p.snd, ⟨hadj_snd.1, fun hwu ↦ hadj_snd.2 ?_⟩, ?_⟩
      · rw [hwu]; exact Sym2.eq_swap
      · let f : G.deleteEdges {s(u, v)} →g G := SimpleGraph.Hom.ofLE (G.deleteEdges_le _)
        have hv_not : v ∉ (p.tail.map f).support := fun hmem ↦ by
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
          obtain ⟨x, hx, hxv⟩ := hmem
          have hxv' : x = v := hxv
          rw [hxv', p.support_tail_of_not_nil hnil] at hx
          exact hp.start_notMem_tail_support hx
        refine SimpleGraph.Walk.reachable ((p.tail.map f).transfer (G.deleteEdges {s(v, p.snd)})
          fun e he ↦ ?_)
        induction e using Sym2.ind with | _ x y =>
        have hedge : G.Adj x y :=
          G.mem_edgeSet.mp (SimpleGraph.Walk.edges_subset_edgeSet _ he)
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨hedge, fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨hx_eq, _⟩ | ⟨_, hy_eq⟩
        · have hfst := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he
          rw [hx_eq] at hfst
          exact hv_not hfst
        · have hsnd := SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he
          rw [hy_eq] at hsnd
          exact hv_not hsnd
  · rcases h with hzv | ⟨w, ⟨hvw, hwu⟩, hzw⟩
    · rw [hzv]
    · obtain ⟨q, hq⟩ := hzw.exists_isPath
      let f : G.deleteEdges {s(v, w)} →g G := SimpleGraph.Hom.ofLE (G.deleteEdges_le _)
      have hq' : (q.map f).IsPath := hq.map Function.injective_id
      have hv_not : v ∉ (q.map f).support := fun hmem ↦ by
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
        obtain ⟨x, hx, hxv⟩ := hmem
        have hxv' : x = v := hxv
        rw [hxv'] at hx
        exact notMem_subtreeVerts_left hacyc hvw (q.reachable_of_mem_support q.start_mem_support hx)
      let p : G.Walk v z := SimpleGraph.Walk.cons hvw (q.map f)
      have hp : p.IsPath := (SimpleGraph.Walk.cons_isPath_iff hvw _).mpr ⟨hq', hv_not⟩
      refine SimpleGraph.Walk.reachable (p.transfer (G.deleteEdges {s(u, v)}) fun e he ↦ ?_)
      induction e using Sym2.ind with | _ x y =>
      have hedge : G.Adj x y := G.mem_edgeSet.mp (SimpleGraph.Walk.edges_subset_edgeSet p he)
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨hedge, fun heq ↦ ?_⟩
      have hu_mem : u ∈ p.support := by
        rcases Sym2.eq_iff.mp heq with ⟨hx_eq, _⟩ | ⟨_, hy_eq⟩
        · have hfst := SimpleGraph.Walk.fst_mem_support_of_mem_edges p he
          rw [hx_eq] at hfst
          exact hfst
        · have hsnd := SimpleGraph.Walk.snd_mem_support_of_mem_edges p he
          rw [hy_eq] at hsnd
          exact hsnd
      exact hwu (by simpa [p] using (hacyc.eq_snd_of_adj_start hp hadj.symm hu_mem).symm)

/-- Decomposition of the connected component of `r` in a graph into `{r}` and the subgraphs
`subtreeVerts G r w` for neighbors `G.Adj r w`. -/
theorem reachable_eq_insert_biUnion {W : Type*} (G : SimpleGraph W) (r : W) :
    {z : W | G.Reachable r z} = insert r (⋃ w ∈ {w : W | G.Adj r w}, subtreeVerts G r w) := by
  ext z
  simp only [Set.mem_ofPred_eq, mem_subtreeVerts_iff, Set.mem_insert_iff, Set.mem_iUnion,
    exists_prop]
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · by_cases hzr : z = r
    · exact Or.inl hzr
    · obtain ⟨p, hp⟩ := hz.exists_isPath
      have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hzr)
      refine Or.inr ⟨p.snd, p.adj_snd hnil, ?_⟩
      have hr_not : r ∉ p.tail.support :=
        (p.support_tail_of_not_nil hnil) ▸ hp.start_notMem_tail_support
      refine SimpleGraph.Walk.reachable (p.tail.transfer (G.deleteEdges {s(r, p.snd)})
        fun e he ↦ ?_)
      induction e using Sym2.ind with | _ x y =>
      have hedge : G.Adj x y := G.mem_edgeSet.mp (SimpleGraph.Walk.edges_subset_edgeSet _ he)
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨hedge, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨hx_eq, _⟩ | ⟨_, hy_eq⟩
      · have hfst := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he
        rw [hx_eq] at hfst
        exact hr_not hfst
      · have hsnd := SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he
        rw [hy_eq] at hsnd
        exact hr_not hsnd
  · rcases h with hzr | ⟨w, hrw, hwz⟩
    · rw [hzr]
    · exact hrw.reachable.trans (hwz.mono (G.deleteEdges_le _))

/-- On an acyclic graph, `subtreeVerts G u v` consists precisely of vertices reachable from `u` in
`G` that become unreachable from `u` after deleting `s(u, v)`. -/
theorem mem_subtreeVerts_iff_reachable_and_not_reachable {W : Type*} {G : SimpleGraph W}
    (hacyc : G.IsAcyclic) {u v w : W} (hadj : G.Adj u v) :
    w ∈ subtreeVerts G u v ↔ G.Reachable u w ∧ ¬ (G.deleteEdges {s(u, v)}).Reachable u w := by
  refine ⟨fun hw ↦ ⟨hadj.reachable.trans (hw.mono (G.deleteEdges_le _)), fun huw ↦ ?_⟩, ?_⟩
  · exact notMem_subtreeVerts_left hacyc hadj (hw.trans huw.symm)
  · rintro ⟨huw, hnot⟩
    have hmem := Set.ext_iff.mp (reachable_eq_insert_biUnion G u) w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_iUnion, exists_prop] at hmem
    rcases hmem.mp huw with hwu | ⟨z, huz, hzw⟩
    · rw [hwu] at hnot
      exact False.elim (hnot (SimpleGraph.Reachable.refl u))
    · by_cases hzv : z = v
      · exact hzv ▸ hzw
      · exfalso
        apply hnot
        have hedge_ne : s(u, z) ≠ s(u, v) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, hy_eq⟩ | ⟨hx_eq, _⟩
          · exact hzv hy_eq
          · exact G.ne_of_adj hadj hx_eq
        have hadj_uz : (G.deleteEdges {s(u, v)}).Adj u z := by
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨huz, hedge_ne⟩
        obtain ⟨p, _⟩ := hzw.exists_isPath
        have hu_not : u ∉ p.support := fun hmem ↦
          notMem_subtreeVerts_left hacyc huz (p.reachable_of_mem_support p.start_mem_support hmem)
        refine hadj_uz.reachable.trans (SimpleGraph.Walk.reachable
          (p.transfer (G.deleteEdges {s(u, v)}) fun e he ↦ ?_))
        induction e using Sym2.ind with | _ x y =>
        have hedge : G.Adj x y :=
          ((G.deleteEdges {s(u, z)}).mem_edgeSet.mp (SimpleGraph.Walk.edges_subset_edgeSet p he)).1
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨hedge, fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨hx_eq, _⟩ | ⟨_, hy_eq⟩
        · exact hu_not (hx_eq ▸ SimpleGraph.Walk.fst_mem_support_of_mem_edges p he)
        · exact hu_not (hy_eq ▸ SimpleGraph.Walk.snd_mem_support_of_mem_edges p he)

/-- On a tree (`IsAcyclic` and `Connected`), `subtreeVerts G u v` coincides with
`{w | ¬ (G.deleteEdges {s(u, v)}).Reachable u w}`. -/
theorem subtreeVerts_eq_compl_reachable {W : Type*} {G : SimpleGraph W}
    (hacyc : G.IsAcyclic) (hconn : G.Connected) {u v : W} (hadj : G.Adj u v) :
    subtreeVerts G u v = {w : W | ¬ (G.deleteEdges {s(u, v)}).Reachable u w} := by
  ext w
  rw [mem_subtreeVerts_iff_reachable_and_not_reachable hacyc hadj]
  simp [hconn u w]

private lemma not_adj_left_of_mem_subtreeVerts {W : Type*} {G : SimpleGraph W}
    (hacyc : G.IsAcyclic) {u v w : W} (hadj : G.Adj u v)
    (hw : w ∈ subtreeVerts G u v) (hwu : G.Adj w u) (hwv : w ≠ v) : False := by
  refine notMem_subtreeVerts_left hacyc hadj (hw.trans (SimpleGraph.Adj.reachable ?_))
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨hwu, fun heq ↦ ?_⟩
  rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact G.ne_of_adj hadj rfl
  · exact hwv rfl

namespace DiscreteFactorGraph

section ConfigExtension

variable {V F : Type*} {α : V → Type*} [∀ i, Nonempty (α i)]

/-- Configuration extending `x i = s` and `x j = y j` for neighbors `j ≠ i` of factor `a`. -/
noncomputable def extendAdjConfig (FG : DiscreteFactorGraph V F α) (i : V) (s : α i) (a : F)
    (y : ∀ j : {j : V // FG.adj j a ∧ j ≠ i}, α j.val) (k : V) : α k := by
  classical
  exact if hki : k = i then hki ▸ s
    else if hka : FG.adj k a then y ⟨k, hka, hki⟩
    else Classical.arbitrary (α k)

/-- Value of `extendAdjConfig` at the target variable `i`. -/
@[simp, grind =]
lemma extendAdjConfig_self (FG : DiscreteFactorGraph V F α) (i : V) (s : α i) (a : F)
    (y : ∀ j : {j : V // FG.adj j a ∧ j ≠ i}, α j.val) :
    FG.extendAdjConfig i s a y i = s := by
  dsimp only [extendAdjConfig]; simp

/-- Value of `extendAdjConfig` at any neighbor `k ≠ i` of factor `a`. -/
@[simp, grind =]
lemma extendAdjConfig_of_adj_ne (FG : DiscreteFactorGraph V F α) (i : V) (s : α i) (a : F)
    (y : ∀ j : {j : V // FG.adj j a ∧ j ≠ i}, α j.val) {k : V} (hka : FG.adj k a) (hki : k ≠ i) :
    FG.extendAdjConfig i s a y k = y ⟨k, hka, hki⟩ := by
  dsimp only [extendAdjConfig]; simp [hki, hka]

end ConfigExtension

private lemma subtreeVerts_factorClosed {V F : Type*} {α : V → Type*}
    (FG : DiscreteFactorGraph V F α) (hacyc : FG.IsAcyclic)
    {u v : V ⊕ F} (hadj : FG.bipartiteGraph.Adj u v) :
    ∀ (a : F) (k : V), .inr a ∈ subtreeVerts FG.bipartiteGraph u v →
      FG.adj k a → (.inl k : V ⊕ F) = u ∨ .inl k ∈ subtreeVerts FG.bipartiteGraph u v := by
  intro a k ha hka
  by_cases hku : (.inl k : V ⊕ F) = u
  · exact Or.inl hku
  · exact Or.inr (mem_subtreeVerts_of_adj hacyc hadj ha
      ((FG.bipartiteGraph_adj_inr_inl a k).mpr hka) hku)

private lemma inf'_sum_of_disjoint_regions {V ι : Type*} {α : V → Type*} [∀ i, Nonempty (α i)]
    (I : Finset ι) (B : Set V) (b : ∀ k : B, α k.val) (Vreg : ι → Set V)
    (hdisj_B : ∀ e ∈ I, Disjoint B (Vreg e))
    (hdisj_V : (I : Set ι).PairwiseDisjoint Vreg)
    (C : Finset (∀ k : V, α k)) (hC : C.Nonempty)
    (hC_mem : ∀ x : ∀ k : V, α k, x ∈ C ↔ ∀ k : B, x k.val = b k)
    (xBase : ∀ k : V, α k) (hxBase : ∀ k : B, xBase k.val = b k)
    (f₀ : (∀ k : V, α k) → WithTop ℝ)
    (hf₀ : ∀ x y : ∀ k : V, α k, (∀ k ∈ B, x k = y k) → f₀ x = f₀ y)
    (f : ι → (∀ k : V, α k) → WithTop ℝ)
    (hf : ∀ e ∈ I, ∀ x y : ∀ k : V, α k, (∀ k ∈ B ∪ Vreg e, x k = y k) → f e x = f e y) :
    C.inf' hC (fun x ↦ f₀ x + ∑ e ∈ I, f e x) = f₀ xBase + ∑ e ∈ I, C.inf' hC (f e) := by
  classical
  refine le_antisymm ?_ (Finset.le_inf' hC _ fun x hx ↦ ?_)
  · have hex : ∀ e ∈ I, ∃ x_e ∈ C, C.inf' hC (f e) = f e x_e := fun e _ ↦
      Finset.exists_mem_eq_inf' hC (f e)
    choose xOf hxOfC hxOfeq using hex
    let xStar : ∀ k : V, α k := fun k ↦
      if hk : k ∈ B then b ⟨k, hk⟩
      else if he : ∃ e ∈ I, k ∈ Vreg e then xOf (Classical.choose he) (Classical.choose_spec he).1 k
      else Classical.arbitrary (α k)
    have hxStarC : xStar ∈ C := (hC_mem xStar).mpr fun k ↦ by simp [xStar, k.property]
    have hf₀_star : f₀ xStar = f₀ xBase :=
      hf₀ xStar xBase fun k hk ↦ by simp [xStar, hk, hxBase ⟨k, hk⟩]
    have hf_star : ∀ e ∈ I, f e xStar = C.inf' hC (f e) := by
      intro e he
      rw [hxOfeq e he]
      refine hf e he xStar (xOf e he) fun k hk ↦ ?_
      rcases hk with hkB | hkV
      · have hxb := (hC_mem (xOf e he)).mp (hxOfC e he) ⟨k, hkB⟩
        simp [xStar, hkB, hxb]
      · have hkNotB : k ∉ B := fun hkB ↦ Set.disjoint_left.mp (hdisj_B e he) hkB hkV
        have hexk : ∃ e' ∈ I, k ∈ Vreg e' := ⟨e, he, hkV⟩
        have hch_spec := Classical.choose_spec hexk
        have heq_e : Classical.choose hexk = e := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj_V hch_spec.1 he hne) hch_spec.2 hkV
        have hxstar_val : xStar k = xOf (Classical.choose hexk) hch_spec.1 k := by
          simp [xStar, hkNotB, hexk]
        rw [hxstar_val]
        subst heq_e
        rfl
    calc C.inf' hC (fun x ↦ f₀ x + ∑ e ∈ I, f e x)
        ≤ f₀ xStar + ∑ e ∈ I, f e xStar := Finset.inf'_le _ hxStarC
      _ = f₀ xBase + ∑ e ∈ I, C.inf' hC (f e) := by
          rw [hf₀_star, Finset.sum_congr rfl hf_star]
  · have hxB : f₀ xBase = f₀ x :=
      hf₀ xBase x fun k hk ↦ (hxBase ⟨k, hk⟩).trans ((hC_mem x).mp hx ⟨k, hk⟩).symm
    rw [hxB]
    exact add_le_add le_rfl (Finset.sum_le_sum fun e _ ↦ Finset.inf'_le (f e) hx)

variable {V F : Type*} [Fintype V] [Fintype F] {α : V → Type*}

/-- Subgraph energy $E_U(x) = \sum_{i : \mathrm{inl}\, i \in U} \theta_i(x_i) +
\sum_{a : \mathrm{inr}\, a \in U} \psi_a(x)$ restricted to `U : Set (V ⊕ F)`. -/
noncomputable def regionEnergy (FG : DiscreteFactorGraph V F α) (U : Set (V ⊕ F))
    (x : ∀ i : V, α i) : WithTop ℝ := by
  classical
  exact (∑ i ∈ Finset.univ.filter (fun i ↦ .inl i ∈ U), FG.unary i (x i)) +
    ∑ a ∈ Finset.univ.filter (fun a ↦ .inr a ∈ U), FG.factor a x

/-- Definitional equality for `DiscreteFactorGraph.regionEnergy` with explicit decidability. -/
lemma regionEnergy_def (FG : DiscreteFactorGraph V F α) (U : Set (V ⊕ F)) (x : ∀ i : V, α i)
    [DecidablePred (fun i : V ↦ .inl i ∈ U)] [DecidablePred (fun a : F ↦ .inr a ∈ U)] :
    FG.regionEnergy U x =
      (∑ i ∈ Finset.univ.filter (fun i ↦ .inl i ∈ U), FG.unary i (x i)) +
      ∑ a ∈ Finset.univ.filter (fun a ↦ .inr a ∈ U), FG.factor a x := by
  dsimp only [regionEnergy]
  congr 1 <;> (congr 1; ext; simp)

/-- Subtree energy $E_{u \to v}(x)$ summing unary and factor terms over `subtreeVerts G u v`. -/
noncomputable def directedSubtreeEnergy (FG : DiscreteFactorGraph V F α) (u v : V ⊕ F)
    (x : ∀ i : V, α i) : WithTop ℝ :=
  FG.regionEnergy (subtreeVerts FG.bipartiteGraph u v) x

/-- Definitional equality for `DiscreteFactorGraph.directedSubtreeEnergy` with explicit decidability
instances. -/
lemma directedSubtreeEnergy_def (FG : DiscreteFactorGraph V F α) (u v : V ⊕ F) (x : ∀ i : V, α i)
    [DecidablePred (fun i : V ↦ .inl i ∈ subtreeVerts FG.bipartiteGraph u v)]
    [DecidablePred (fun a : F ↦ .inr a ∈ subtreeVerts FG.bipartiteGraph u v)] :
    FG.directedSubtreeEnergy u v x =
      (∑ i ∈ Finset.univ.filter (fun i ↦ .inl i ∈ subtreeVerts FG.bipartiteGraph u v),
        FG.unary i (x i)) +
      ∑ a ∈ Finset.univ.filter (fun a ↦ .inr a ∈ subtreeVerts FG.bipartiteGraph u v),
        FG.factor a x :=
  FG.regionEnergy_def _ x

private lemma regionEnergy_univ (FG : DiscreteFactorGraph V F α) (x : ∀ i : V, α i) :
    FG.regionEnergy Set.univ x = FG.energy x := by
  dsimp only [regionEnergy, energy]; simp

private lemma regionEnergy_union_of_disjoint (FG : DiscreteFactorGraph V F α)
    {U₁ U₂ : Set (V ⊕ F)} (hdisj : Disjoint U₁ U₂) (x : ∀ i : V, α i) :
    FG.regionEnergy (U₁ ∪ U₂) x = FG.regionEnergy U₁ x + FG.regionEnergy U₂ x := by
  classical
  dsimp only [regionEnergy]
  rw [add_add_add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun i _ h₁ h₂ ↦
      Set.disjoint_left.mp hdisj h₁ h₂)]
    exact Finset.sum_congr (by ext i; simp [Set.mem_union]) fun _ _ ↦ rfl
  · rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun a _ h₁ h₂ ↦
      Set.disjoint_left.mp hdisj h₁ h₂)]
    exact Finset.sum_congr (by ext a; simp [Set.mem_union]) fun _ _ ↦ rfl

private lemma regionEnergy_singleton_inl (FG : DiscreteFactorGraph V F α) (i : V)
    (x : ∀ j : V, α j) :
    FG.regionEnergy ({.inl i} : Set (V ⊕ F)) x = FG.unary i (x i) := by
  classical
  dsimp only [regionEnergy]
  rw [← add_zero (FG.unary i (x i))]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Finset.sum_singleton (fun j ↦ FG.unary j (x j)) i]
    exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  · rw [← Finset.sum_empty (f := fun a : F ↦ FG.factor a x)]
    exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl

private lemma regionEnergy_singleton_inr (FG : DiscreteFactorGraph V F α) (a : F)
    (x : ∀ j : V, α j) :
    FG.regionEnergy ({.inr a} : Set (V ⊕ F)) x = FG.factor a x := by
  classical
  dsimp only [regionEnergy]
  rw [← zero_add (FG.factor a x)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Finset.sum_empty (f := fun j : V ↦ FG.unary j (x j))]
    exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  · rw [← Finset.sum_singleton (fun b ↦ FG.factor b x) a]
    exact Finset.sum_congr (by ext b; simp) fun _ _ ↦ rfl

private lemma regionEnergy_biUnion_of_pairwiseDisjoint (FG : DiscreteFactorGraph V F α)
    {ι : Type*} (I : Finset ι) (S : ι → Set (V ⊕ F))
    (hdisj : (I : Set ι).PairwiseDisjoint S) (x : ∀ j : V, α j) :
    FG.regionEnergy (⋃ e ∈ I, S e) x = ∑ e ∈ I, FG.regionEnergy (S e) x := by
  classical
  induction I using Finset.induction_on with
  | empty => dsimp only [regionEnergy]; simp
  | @insert e I he ih =>
    have hset : (⋃ e' ∈ insert e I, S e') = S e ∪ ⋃ e' ∈ I, S e' := by ext z; simp
    have hdisj_e : Disjoint (S e) (⋃ e' ∈ I, S e') := by
      rw [Set.disjoint_iUnion₂_right]
      intro e' he'
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self e I))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem he')) (fun h ↦ he (h ▸ he'))
    rw [hset, FG.regionEnergy_union_of_disjoint hdisj_e, Finset.sum_insert he,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert e I)))]

private lemma regionEnergy_congr_of_factorClosed (FG : DiscreteFactorGraph V F α)
    {U : Set (V ⊕ F)} {B : Set V}
    (hcl : ∀ (a : F) (k : V), .inr a ∈ U → FG.adj k a → k ∈ B ∨ .inl k ∈ U)
    {x y : ∀ k : V, α k} (hB : ∀ k ∈ B, x k = y k)
    (hxy : ∀ k : V, .inl k ∈ U → x k = y k) :
    FG.regionEnergy U x = FG.regionEnergy U y := by
  classical
  dsimp only [regionEnergy]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    (Finset.sum_congr rfl fun a ha ↦ FG.factor_local a x y fun k hka ↦ ?_)
  · rw [hxy k (Finset.mem_filter.mp hk).2]
  · rcases hcl a k (Finset.mem_filter.mp ha).2 hka with hkB | hkU
    · exact hB k hkB
    · exact hxy k hkU

variable [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]

/-- Canonical variable-to-factor min-sum message $\mu_{i \to a}(s)$ minimizing the `.inl i`-side
subtree energy over configurations with `x i = s`. -/
noncomputable def varToFactorMsg (FG : DiscreteFactorGraph V F α) (i : V) (a : F) (s : α i) :
    WithTop ℝ :=
  (configFiber i s).inf' (configFiber_nonempty i s)
    (FG.directedSubtreeEnergy (.inr a) (.inl i))

/-- Definitional equality for `DiscreteFactorGraph.varToFactorMsg`. -/
lemma varToFactorMsg_def (FG : DiscreteFactorGraph V F α) (i : V) (a : F) (s : α i) :
    FG.varToFactorMsg i a s =
      (configFiber i s).inf' (configFiber_nonempty i s)
        (FG.directedSubtreeEnergy (.inr a) (.inl i)) := rfl

/-- Canonical factor-to-variable min-sum message $\mu_{a \to i}(s)$ minimizing the `.inr a`-side
subtree energy over configurations with `x i = s`. -/
noncomputable def factorToVarMsg (FG : DiscreteFactorGraph V F α) (a : F) (i : V) (s : α i) :
    WithTop ℝ :=
  (configFiber i s).inf' (configFiber_nonempty i s)
    (FG.directedSubtreeEnergy (.inl i) (.inr a))

/-- Definitional equality for `DiscreteFactorGraph.factorToVarMsg`. -/
lemma factorToVarMsg_def (FG : DiscreteFactorGraph V F α) (a : F) (i : V) (s : α i) :
    FG.factorToVarMsg a i s =
      (configFiber i s).inf' (configFiber_nonempty i s)
        (FG.directedSubtreeEnergy (.inl i) (.inr a)) := rfl

/-- Min-sum belief $b_i(s) = \theta_i(s) + \sum_{a \in N(i)} \mu_{a \to i}(s)$ at variable `i`
and state `s`. -/
noncomputable def minSumBelief (FG : DiscreteFactorGraph V F α) (i : V) (s : α i) : WithTop ℝ := by
  classical
  exact FG.unary i s +
    ∑ a ∈ Finset.univ.filter (fun a ↦ FG.adj i a), FG.factorToVarMsg a i s

/-- Definitional equality for `DiscreteFactorGraph.minSumBelief` with explicit decidability. -/
lemma minSumBelief_def (FG : DiscreteFactorGraph V F α) (i : V) (s : α i)
    [DecidablePred (fun a : F ↦ FG.adj i a)] :
    FG.minSumBelief i s = FG.unary i s +
      ∑ a ∈ Finset.univ.filter (fun a ↦ FG.adj i a), FG.factorToVarMsg a i s := by
  dsimp only [minSumBelief]
  congr 2
  ext a
  simp

/-- **Variable-to-Factor Min-Sum Recursion** on acyclic factor graphs (`hacyc : FG.IsAcyclic`):
for every adjacent pair `FG.adj i a` and state `s : α i`,
$$\mu_{i \to a}(s) = \theta_i(s) + \sum_{b \in N(i) \setminus \{a\}} \mu_{b \to i}(s).$$ -/
theorem varToFactorMsg_eq (FG : DiscreteFactorGraph V F α) (hacyc : FG.IsAcyclic)
    {i : V} {a : F} [DecidablePred (fun b : F ↦ FG.adj i b ∧ b ≠ a)]
    (hadj : FG.adj i a) (s : α i) :
    FG.varToFactorMsg i a s =
      FG.unary i s +
        ∑ b ∈ Finset.univ.filter (fun b ↦ FG.adj i b ∧ b ≠ a), FG.factorToVarMsg b i s := by
  classical
  let I : Finset F := Finset.univ.filter (fun b ↦ FG.adj i b ∧ b ≠ a)
  have hsub : subtreeVerts FG.bipartiteGraph (.inr a) (.inl i) =
      insert (.inl i) (⋃ b ∈ I, subtreeVerts FG.bipartiteGraph (.inl i) (.inr b)) := by
    have h := subtreeVerts_eq_insert_biUnion hacyc ((FG.bipartiteGraph_adj_inr_inl a i).mpr hadj)
    convert h using 2
    ext b; simp [I]
  have hdisj_I : (I : Set F).PairwiseDisjoint
      (fun b ↦ subtreeVerts FG.bipartiteGraph (.inl i) (.inr b)) := by
    intro b₁ hb₁ b₂ hb₂ hne
    exact subtreeVerts_disjoint_of_ne hacyc
      ((FG.bipartiteGraph_adj_inl_inr i b₁).mpr (Finset.mem_filter.mp hb₁).2.1)
      ((FG.bipartiteGraph_adj_inl_inr i b₂).mpr (Finset.mem_filter.mp hb₂).2.1)
      (fun h ↦ hne (Sum.inr.inj h))
  have hnot_inl : (.inl i : V ⊕ F) ∉
      ⋃ b ∈ I, subtreeVerts FG.bipartiteGraph (.inl i) (.inr b) := by
    simp only [Set.mem_iUnion, exists_prop]
    rintro ⟨b, hb, hmem⟩
    exact notMem_subtreeVerts_left hacyc
      ((FG.bipartiteGraph_adj_inl_inr i b).mpr (Finset.mem_filter.mp hb).2.1) hmem
  have hE : ∀ x : ∀ j : V, α j, FG.directedSubtreeEnergy (.inr a) (.inl i) x =
      FG.unary i (x i) + ∑ b ∈ I, FG.directedSubtreeEnergy (.inl i) (.inr b) x := by
    intro x
    rw [directedSubtreeEnergy, hsub, Set.insert_eq,
      FG.regionEnergy_union_of_disjoint (Set.disjoint_singleton_left.mpr hnot_inl),
      FG.regionEnergy_singleton_inl, FG.regionEnergy_biUnion_of_pairwiseDisjoint I _ hdisj_I]
    rfl
  rw [varToFactorMsg_def]
  simp_rw [hE]
  let B : Set V := {i}
  let bAssign : ∀ k : B, α k.val := fun k ↦ k.property ▸ s
  let xBase : ∀ k : V, α k := fun k ↦ if hk : k = i then hk ▸ s else Classical.arbitrary (α k)
  rw [inf'_sum_of_disjoint_regions I B bAssign
    (fun b ↦ {k : V | .inl k ∈ subtreeVerts FG.bipartiteGraph (.inl i) (.inr b)})
    (fun b hb ↦ Set.disjoint_singleton_left.mpr fun hmem ↦ notMem_subtreeVerts_left hacyc
      ((FG.bipartiteGraph_adj_inl_inr i b).mpr (Finset.mem_filter.mp hb).2.1) hmem)
    (fun b₁ hb₁ b₂ hb₂ hne ↦ Set.disjoint_left.mpr fun k hk₁ hk₂ ↦
      Set.disjoint_left.mp (hdisj_I hb₁ hb₂ hne) hk₁ hk₂)
    (configFiber i s) (configFiber_nonempty i s)
    (fun x ↦ by
      simp only [mem_configFiber_iff, B, bAssign]
      refine ⟨fun hxi ⟨k, hk⟩ ↦ ?_, fun h ↦ h ⟨i, rfl⟩⟩
      subst hk; exact hxi)
    xBase (fun k ↦ by
      have hk : k.val = i := k.property
      have hk_eq : k = ⟨i, rfl⟩ := Subtype.ext hk
      subst hk_eq
      simp [xBase, bAssign])
    (fun x ↦ FG.unary i (x i))
    (fun x y hxy ↦ congrArg (FG.unary i) (hxy i rfl))
    (fun b x ↦ FG.directedSubtreeEnergy (.inl i) (.inr b) x)
    (fun b hb x y hxy ↦ FG.regionEnergy_congr_of_factorClosed (B := B)
      (fun a' k ha' hka' ↦ by
        rcases subtreeVerts_factorClosed FG hacyc
          ((FG.bipartiteGraph_adj_inl_inr i b).mpr (Finset.mem_filter.mp hb).2.1)
          a' k ha' hka' with hki | hksub
        · exact Or.inl (Sum.inl.inj hki)
        · exact Or.inr hksub)
      (fun k hkB ↦ hxy k (Or.inl hkB))
      (fun k hkU ↦ hxy k (Or.inr hkU)))]
  simp only [xBase, ↓reduceDIte]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [factorToVarMsg_def]

/-- **Factor-to-Variable Min-Sum Recursion** on acyclic factor graphs (`hacyc : FG.IsAcyclic`):
for every adjacent pair `FG.adj i a` and state `s : α i`,
$$\mu_{a \to i}(s) = \min_{y : N(a) \setminus \{i\}}
  \Bigl(\psi_a(s, y) + \sum_{j \in N(a) \setminus \{i\}} \mu_{j \to a}(y_j)\Bigr).$$ -/
theorem factorToVarMsg_eq (FG : DiscreteFactorGraph V F α) (hacyc : FG.IsAcyclic)
    {i : V} {a : F} [DecidableEq V] [DecidablePred (fun j : V ↦ FG.adj j a ∧ j ≠ i)]
    (hadj : FG.adj i a) (s : α i) :
    FG.factorToVarMsg a i s =
      Finset.univ.inf' Finset.univ_nonempty
    (fun y : ∀ j : {j : V // FG.adj j a ∧ j ≠ i}, α j.val ↦
      FG.factor a (FG.extendAdjConfig i s a y) +
      ∑ j : {j : V // FG.adj j a ∧ j ≠ i}, FG.varToFactorMsg j.val a (y j)) := by
  classical
  let Jfin : Finset V := Finset.univ.filter (fun j ↦ FG.adj j a ∧ j ≠ i)
  have hsub : subtreeVerts FG.bipartiteGraph (.inl i) (.inr a) =
      insert (.inr a) (⋃ j ∈ Jfin, subtreeVerts FG.bipartiteGraph (.inr a) (.inl j)) := by
    have h := subtreeVerts_eq_insert_biUnion hacyc
      ((FG.bipartiteGraph_adj_inl_inr i a).mpr hadj)
    convert h using 2
    ext j; simp [Jfin]
  have hdisj_J : (Jfin : Set V).PairwiseDisjoint
      (fun j ↦ subtreeVerts FG.bipartiteGraph (.inr a) (.inl j)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    exact subtreeVerts_disjoint_of_ne hacyc
      ((FG.bipartiteGraph_adj_inr_inl a j₁).mpr (Finset.mem_filter.mp hj₁).2.1)
      ((FG.bipartiteGraph_adj_inr_inl a j₂).mpr (Finset.mem_filter.mp hj₂).2.1)
      (fun h ↦ hne (Sum.inl.inj h))
  have hnot_inr : (.inr a : V ⊕ F) ∉
      ⋃ j ∈ Jfin, subtreeVerts FG.bipartiteGraph (.inr a) (.inl j) := by
    simp only [Set.mem_iUnion, exists_prop]
    rintro ⟨j, hj, hmem⟩
    exact notMem_subtreeVerts_left hacyc
      ((FG.bipartiteGraph_adj_inr_inl a j).mpr (Finset.mem_filter.mp hj).2.1) hmem
  have hE : ∀ x : ∀ k : V, α k, FG.directedSubtreeEnergy (.inl i) (.inr a) x =
      FG.factor a x + ∑ j ∈ Jfin, FG.directedSubtreeEnergy (.inr a) (.inl j) x := by
    intro x
    rw [directedSubtreeEnergy, hsub, Set.insert_eq,
      FG.regionEnergy_union_of_disjoint (Set.disjoint_singleton_left.mpr hnot_inr),
      FG.regionEnergy_singleton_inr, FG.regionEnergy_biUnion_of_pairwiseDisjoint Jfin _ hdisj_J]
    rfl
  rw [factorToVarMsg_def]
  simp_rw [hE]
  let Y := ∀ j : {j : V // FG.adj j a ∧ j ≠ i}, α j.val
  let fiberY : Y → Finset (∀ k : V, α k) := fun y ↦
    Finset.univ.filter (fun x : ∀ k : V, α k ↦
      x i = s ∧ ∀ j : {j : V // FG.adj j a ∧ j ≠ i}, x j.val = y j)
  have hfiberY_ne : ∀ y : Y, (fiberY y).Nonempty := fun y ↦ by
    refine ⟨FG.extendAdjConfig i s a y, ?_⟩
    simp only [fiberY, Finset.mem_filter, Finset.mem_univ, true_and, extendAdjConfig_self]
    exact fun j ↦ FG.extendAdjConfig_of_adj_ne i s a y j.property.1 j.property.2
  have hfib_eq : configFiber i s = Finset.univ.biUnion fiberY := by
    ext x
    simp only [mem_configFiber_iff, Finset.mem_biUnion, Finset.mem_univ, true_and, fiberY,
      Finset.mem_filter]
    refine ⟨fun hxi ↦ ⟨fun j ↦ x j.val, hxi, fun _ ↦ rfl⟩, fun ⟨_, hxi, _⟩ ↦ hxi⟩
  have hinf_biUnion : (configFiber i s).inf' (configFiber_nonempty i s)
      (fun x ↦ FG.factor a x + ∑ j ∈ Jfin, FG.directedSubtreeEnergy (.inr a) (.inl j) x) =
      Finset.univ.inf' Finset.univ_nonempty (fun y : Y ↦
        (fiberY y).inf' (hfiberY_ne y)
          (fun x ↦ FG.factor a x + ∑ j ∈ Jfin, FG.directedSubtreeEnergy (.inr a) (.inl j) x)) := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' Finset.univ_nonempty _ fun y _ ↦ ?_
      obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_inf' (hfiberY_ne y)
        (fun x ↦ FG.factor a x + ∑ j ∈ Jfin, FG.directedSubtreeEnergy (.inr a) (.inl j) x)
      rw [heq]
      exact Finset.inf'_le _ (hfib_eq ▸ Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, hx⟩)
    · refine Finset.le_inf' (configFiber_nonempty i s) _ fun x hx ↦ ?_
      obtain ⟨y, _, hxy⟩ := Finset.mem_biUnion.mp (hfib_eq ▸ hx)
      exact le_trans (Finset.inf'_le _ (Finset.mem_univ y)) (Finset.inf'_le _ hxy)
  rw [hinf_biUnion]
  refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun y ↦ ?_)
  let B : Set V := {k : V | FG.adj k a}
  let bAssign : ∀ k : B, α k.val := fun k ↦ FG.extendAdjConfig i s a y k.val
  let Vreg : V → Set V := fun j ↦
    {k : V | .inl k ∈ subtreeVerts FG.bipartiteGraph (.inr a) (.inl j)} \ {j}
  rw [inf'_sum_of_disjoint_regions Jfin B bAssign Vreg
    (fun j hj ↦ Set.disjoint_left.mpr fun k hkB hkV ↦ by
      have hadj_ja := (FG.bipartiteGraph_adj_inr_inl a j).mpr (Finset.mem_filter.mp hj).2.1
      have hadj_ak := (FG.bipartiteGraph_adj_inr_inl a k).mpr hkB
      exact not_adj_left_of_mem_subtreeVerts hacyc hadj_ja hkV.1 hadj_ak.symm
        (fun h ↦ hkV.2 (Sum.inl.inj h)))
    (fun j₁ hj₁ j₂ hj₂ hne ↦ Set.disjoint_left.mpr fun k hk₁ hk₂ ↦
      Set.disjoint_left.mp (hdisj_J hj₁ hj₂ hne) hk₁.1 hk₂.1)
    (fiberY y) (hfiberY_ne y)
    (fun x ↦ by
      simp only [fiberY, Finset.mem_filter, Finset.mem_univ, true_and, B, bAssign,
        Set.mem_ofPred_eq]
      refine ⟨fun ⟨hxi, hxy⟩ ⟨k, hka⟩ ↦ ?_,
        fun h ↦ ⟨(h ⟨i, hadj⟩).trans (FG.extendAdjConfig_self i s a y),
          fun j ↦ (h ⟨j.val,
            j.property.1⟩).trans (FG.extendAdjConfig_of_adj_ne i s a y j.property.1 j.property.2)⟩⟩
      by_cases hki : k = i
      · subst hki; simp [hxi]
      · exact (hxy ⟨k, hka, hki⟩).trans (FG.extendAdjConfig_of_adj_ne i s a y hka hki).symm)
    (FG.extendAdjConfig i s a y) (fun _ ↦ rfl)
    (fun x ↦ FG.factor a x)
    (fun x y' hxy ↦ FG.factor_local a x y' hxy)
    (fun j x ↦ FG.directedSubtreeEnergy (.inr a) (.inl j) x)
    (fun j hj x y' hxy ↦ FG.regionEnergy_congr_of_factorClosed (B := ∅)
      (fun a' k ha' hka' ↦ by
        rcases subtreeVerts_factorClosed FG hacyc
          ((FG.bipartiteGraph_adj_inr_inl a j).mpr (Finset.mem_filter.mp hj).2.1)
          a' k ha' hka' with hka | hksub
        · nomatch hka
        · exact Or.inr hksub)
      (fun _ hk ↦ False.elim hk)
      (fun k hk ↦ by
        by_cases hkj : k = j
        · subst hkj; exact hxy k (Or.inl (Finset.mem_filter.mp hj).2.1)
        · exact hxy k (Or.inr ⟨hk, hkj⟩)))]
  refine congrArg (_ + ·) ?_
  have hsum_subtype : (∑ j ∈ Jfin, (fiberY y).inf' (hfiberY_ne y)
      (FG.directedSubtreeEnergy (.inr a) (.inl j))) =
      ∑ j : {j : V // FG.adj j a ∧ j ≠ i},
        (fiberY y).inf' (hfiberY_ne y) (FG.directedSubtreeEnergy (.inr a) (.inl j.val)) :=
    Finset.sum_subtype Jfin (fun j ↦ by simp [Jfin])
      (fun j ↦ (fiberY y).inf' (hfiberY_ne y) (FG.directedSubtreeEnergy (.inr a) (.inl j)))
  rw [hsum_subtype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [varToFactorMsg_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀, heq₀⟩ := Finset.exists_mem_eq_inf' (configFiber_nonempty j.val (y j))
      (FG.directedSubtreeEnergy (.inr a) (.inl j.val))
    rw [heq₀]
    let xPatch : ∀ k : V, α k := fun k ↦
      if k ∈ B then FG.extendAdjConfig i s a y k else x₀ k
    have hxPatch_in : xPatch ∈ fiberY y := by
      simp only [fiberY, Finset.mem_filter, Finset.mem_univ, true_and, xPatch, B, Set.mem_ofPred_eq]
      exact ⟨by simp [hadj], fun j' ↦ by simp [j'.property.1, j'.property.2]⟩
    have hcongr_j : FG.directedSubtreeEnergy (.inr a) (.inl j.val) xPatch =
        FG.directedSubtreeEnergy (.inr a) (.inl j.val) x₀ := by
      refine FG.regionEnergy_congr_of_factorClosed (B := ∅)
        (fun a' k ha' hka' ↦ by
          rcases subtreeVerts_factorClosed FG hacyc
            ((FG.bipartiteGraph_adj_inr_inl a j.val).mpr j.property.1) a' k ha' hka' with hka
              | hksub
          · nomatch hka
          · exact Or.inr hksub)
        (fun _ hk ↦ False.elim hk)
        fun k hk ↦ ?_
      by_cases hkB : k ∈ B
      · by_cases hkj : k = j.val
        · subst hkj
          have hx₀j := mem_configFiber_iff.mp hx₀
          simp [xPatch, hkB, j.property.1, j.property.2, hx₀j]
        · exfalso
          have hadj_ja := (FG.bipartiteGraph_adj_inr_inl a j.val).mpr j.property.1
          have hadj_ak := (FG.bipartiteGraph_adj_inr_inl a k).mpr hkB
          exact not_adj_left_of_mem_subtreeVerts hacyc hadj_ja hk hadj_ak.symm
            (fun h ↦ hkj (Sum.inl.inj h))
      · simp [xPatch, hkB]
    exact le_trans (Finset.inf'_le _ hxPatch_in) (le_of_eq hcongr_j)
  · refine Finset.le_inf' _ _ fun x hx ↦ ?_
    have hxj : x j.val = y j := (Finset.mem_filter.mp hx).2.2 j
    exact Finset.inf'_le _ (mem_configFiber_iff.mpr hxj)

/-- Off-component minimum energy $\min_{x} E_{(V \oplus F) \setminus C(i)}(x)$ over vertices in
connected components of `FG.bipartiteGraph` not containing `.inl i`. -/
noncomputable def offComponentMinEnergy (FG : DiscreteFactorGraph V F α) (i : V) : WithTop ℝ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty
    (FG.regionEnergy {w : V ⊕ F | ¬ FG.bipartiteGraph.Reachable (.inl i) w})

/-- **Exact Forest Decomposition of Min-Marginals**: on any acyclic factor graph
(`hacyc : FG.IsAcyclic`), the min-marginal at `(i, s)` equals `FG.minSumBelief i s` plus the
component-independent constant `FG.offComponentMinEnergy i`. -/
theorem minMarginal_eq_minSumBelief_add_offComponent (FG : DiscreteFactorGraph V F α)
    (hacyc : FG.IsAcyclic) (i : V) (s : α i) :
    FG.minMarginal i s = FG.minSumBelief i s + FG.offComponentMinEnergy i := by
  classical
  let Nfin : Finset F := Finset.univ.filter (fun a ↦ FG.adj i a)
  let Uoff : Set (V ⊕ F) := {w : V ⊕ F | ¬ FG.bipartiteGraph.Reachable (.inl i) w}
  have huniv : (Set.univ : Set (V ⊕ F)) =
      insert (.inl i) ((⋃ a ∈ Nfin, subtreeVerts FG.bipartiteGraph (.inl i) (.inr a)) ∪ Uoff) := by
    ext w
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion,
      Uoff, Set.mem_ofPred_eq, true_iff]
    by_cases hr : FG.bipartiteGraph.Reachable (.inl i) w
    · have hw := Set.ext_iff.mp (reachable_eq_insert_biUnion FG.bipartiteGraph (.inl i)) w
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_iUnion, exists_prop] at hw
      rcases hw.mp hr with rfl | ⟨v, hadj_v, hv⟩
      · exact Or.inl rfl
      · cases v with
        | inl j => rw [FG.bipartiteGraph_adj_inl_inl] at hadj_v; exact False.elim hadj_v
        | inr a =>
          have ha : FG.adj i a := (FG.bipartiteGraph_adj_inl_inr i a).mp hadj_v
          exact Or.inr (Or.inl ⟨a, by simp [Nfin, ha], hv⟩)
    · exact Or.inr (Or.inr hr)
  let I : Finset (Option F) := insert none (Nfin.image some)
  let S : Option F → Set (V ⊕ F) := fun o ↦ match o with
    | none => Uoff
    | some a => subtreeVerts FG.bipartiteGraph (.inl i) (.inr a)
  have hS_union : (⋃ o ∈ I, S o) =
      (⋃ a ∈ Nfin, subtreeVerts FG.bipartiteGraph (.inl i) (.inr a)) ∪ Uoff := by
    ext w
    simp only [I, S, Finset.mem_insert, Finset.mem_image, Set.mem_iUnion, exists_prop,
      Set.mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨o, rfl | ⟨a, ha, rfl⟩, hw⟩
      · exact Or.inr hw
      · exact Or.inl ⟨a, ha, hw⟩
    · rintro (⟨a, ha, hw⟩ | hw)
      · exact ⟨some a, Or.inr ⟨a, ha, rfl⟩, hw⟩
      · exact ⟨none, Or.inl rfl, hw⟩
  have hmem_I : ∀ a : F, some a ∈ I → FG.adj i a := by
    intro a ha
    simp only [I, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq,
      exists_eq_right, false_or, Nfin, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ha
  have hdisj_S : (I : Set (Option F)).PairwiseDisjoint S := by
    intro o₁ ho₁ o₂ ho₂ hne
    rcases o₁ with _ | a₁ <;> rcases o₂ with _ | a₂
    · exact False.elim (hne rfl)
    · rw [Function.onFun, Set.disjoint_left]
      intro w hwOff hwSub
      exact hwOff (((FG.bipartiteGraph_adj_inl_inr i a₂).mpr (hmem_I a₂ ho₂)).reachable.trans
        (hwSub.mono (FG.bipartiteGraph.deleteEdges_le _)))
    · rw [Function.onFun, Set.disjoint_right]
      intro w hwOff hwSub
      exact hwOff (((FG.bipartiteGraph_adj_inl_inr i a₁).mpr (hmem_I a₁ ho₁)).reachable.trans
        (hwSub.mono (FG.bipartiteGraph.deleteEdges_le _)))
    · exact subtreeVerts_disjoint_of_ne hacyc
        ((FG.bipartiteGraph_adj_inl_inr i a₁).mpr (hmem_I a₁ ho₁))
        ((FG.bipartiteGraph_adj_inl_inr i a₂).mpr (hmem_I a₂ ho₂))
        (fun h ↦ hne (congrArg some (Sum.inr.inj h)))
  have hnot_inl : (.inl i : V ⊕ F) ∉ ⋃ o ∈ I, S o := by
    rw [hS_union]
    rintro (hsub | hoff)
    · simp only [Set.mem_iUnion, exists_prop] at hsub
      obtain ⟨a, ha, hmem⟩ := hsub
      exact notMem_subtreeVerts_left hacyc
        ((FG.bipartiteGraph_adj_inl_inr i a).mpr (Finset.mem_filter.mp ha).2) hmem
    · exact hoff (SimpleGraph.Reachable.refl (.inl i : V ⊕ F))
  have hE : ∀ x : ∀ k : V, α k, FG.energy x =
      FG.unary i (x i) + ∑ o ∈ I, FG.regionEnergy (S o) x := by
    intro x
    rw [← FG.regionEnergy_univ, huniv, ← hS_union, Set.insert_eq,
      FG.regionEnergy_union_of_disjoint (Set.disjoint_singleton_left.mpr hnot_inl),
      FG.regionEnergy_singleton_inl, FG.regionEnergy_biUnion_of_pairwiseDisjoint I S hdisj_S]
  have hUoff_cl : ∀ (a : F) (k : V), .inr a ∈ Uoff → FG.adj k a → k ∈ (∅ : Set V) ∨ .inl k ∈ Uoff :=
    fun a k ha hka ↦ Or.inr fun hk ↦
      ha (hk.trans ((FG.bipartiteGraph_adj_inl_inr k a).mpr hka).reachable)
  let B : Set V := {i}
  let bAssign : ∀ k : B, α k.val := fun k ↦ k.property ▸ s
  let xBase : ∀ k : V, α k := fun k ↦ if hk : k = i then hk ▸ s else Classical.arbitrary (α k)
  rw [minMarginal_def]
  simp_rw [hE]
  rw [inf'_sum_of_disjoint_regions I B bAssign
    (fun o ↦ {k : V | (.inl k : V ⊕ F) ∈ S o})
    (fun o ho ↦ Set.disjoint_singleton_left.mpr fun hmem ↦ by
      cases o with
      | none => exact hmem (SimpleGraph.Reachable.refl (.inl i : V ⊕ F))
      | some a =>
        exact notMem_subtreeVerts_left hacyc
          ((FG.bipartiteGraph_adj_inl_inr i a).mpr (hmem_I a ho)) hmem)
    (fun o₁ ho₁ o₂ ho₂ hne ↦ Set.disjoint_left.mpr fun k hk₁ hk₂ ↦
      Set.disjoint_left.mp (hdisj_S ho₁ ho₂ hne) hk₁ hk₂)
    (configFiber i s) (configFiber_nonempty i s)
    (fun x ↦ by
      simp only [mem_configFiber_iff, B, bAssign]
      refine ⟨fun hxi ⟨k, hk⟩ ↦ ?_, fun h ↦ h ⟨i, rfl⟩⟩
      subst hk; exact hxi)
    xBase (fun k ↦ by
      have hk : k.val = i := k.property
      have hk_eq : k = ⟨i, rfl⟩ := Subtype.ext hk
      subst hk_eq
      simp [xBase, bAssign])
    (fun x ↦ FG.unary i (x i))
    (fun x y hxy ↦ congrArg (FG.unary i) (hxy i rfl))
    (fun o x ↦ FG.regionEnergy (S o) x)
    (fun o ho x y hxy ↦ by
      cases o with
      | none =>
        exact FG.regionEnergy_congr_of_factorClosed hUoff_cl
          (fun _ hk ↦ False.elim hk) (fun k hk ↦ hxy k (Or.inr hk))
      | some a =>
        exact FG.regionEnergy_congr_of_factorClosed (B := B)
          (fun a' k ha' hka' ↦ by
            rcases subtreeVerts_factorClosed FG hacyc
              ((FG.bipartiteGraph_adj_inl_inr i a).mpr (hmem_I a ho))
              a' k ha' hka' with hki | hksub
            · exact Or.inl (Sum.inl.inj hki)
            · exact Or.inr hksub)
          (fun k hkB ↦ hxy k (Or.inl hkB))
          (fun k hkU ↦ hxy k (Or.inr hkU)))]
  simp only [xBase, ↓reduceDIte]
  have hnone_not : (none : Option F) ∉ Nfin.image some := by simp
  rw [Finset.sum_insert hnone_not, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  have hoff_eq : (configFiber i s).inf' (configFiber_nonempty i s) (FG.regionEnergy (S none)) =
      FG.offComponentMinEnergy i := by
    dsimp only [offComponentMinEnergy, S]
    refine le_antisymm ?_ ?_
    · obtain ⟨x₀, -, heq₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (FG.regionEnergy Uoff)
      rw [heq₀]
      let xPatch : ∀ k : V, α k := fun k ↦ if hk : k = i then hk ▸ s else x₀ k
      have hxPatch_in : xPatch ∈ configFiber i s := by simp [xPatch]
      have hcongr : FG.regionEnergy Uoff xPatch = FG.regionEnergy Uoff x₀ := by
        refine FG.regionEnergy_congr_of_factorClosed hUoff_cl
          (fun _ hk ↦ False.elim hk) fun k hk ↦ ?_
        have hki : k ≠ i := fun hki ↦ by
          subst hki
          exact hk (SimpleGraph.Reachable.refl (.inl k : V ⊕ F))
        simp [xPatch, hki]
      exact le_trans (Finset.inf'_le _ hxPatch_in) (le_of_eq hcongr)
    · refine Finset.le_inf' _ _ fun x _ ↦ Finset.inf'_le _ (Finset.mem_univ x)
  rw [hoff_eq, ← add_assoc, add_right_comm (FG.unary i s)]
  refine congrArg (· + FG.offComponentMinEnergy i) ?_
  rw [minSumBelief_def]
  simp only [Nfin]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
  dsimp only [S]
  rfl

/-- **Exactness of Min-Sum Belief Propagation on Trees**: when `FG.bipartiteGraph` is acyclic and
connected (`htree : FG.IsTree`), the min-sum belief `FG.minSumBelief i s` coincides identically
with the exact minimum-energy marginal `FG.minMarginal i s` for every `i : V` and `s : α i`. -/
theorem minSumBelief_eq_minMarginal (FG : DiscreteFactorGraph V F α) (htree : FG.IsTree)
    (i : V) (s : α i) :
    FG.minSumBelief i s = FG.minMarginal i s := by
  classical
  have hoff : FG.offComponentMinEnergy i = 0 := by
    dsimp only [offComponentMinEnergy]
    have hemp : {w : V ⊕ F | ¬ FG.bipartiteGraph.Reachable (.inl i) w} = ∅ := by
      ext w; simp [htree.connected (.inl i) w]
    have hzero : ∀ x : ∀ j : V, α j, FG.regionEnergy ∅ x = 0 := fun x ↦ by
      dsimp only [regionEnergy]; simp
    simp [hemp, hzero]
  rw [FG.minMarginal_eq_minSumBelief_add_offComponent htree.isAcyclic i s, hoff, add_zero]

/-- **Global MAP / Min-Sum Optimality on Forests**: on any acyclic factor graph
(`hacyc : FG.IsAcyclic`), if `xStar` is the unique global minimizer of `FG.energy`, then for every
variable `i : V` and every state `s ≠ xStar i`,
`FG.minSumBelief i (xStar i) < FG.minSumBelief i s`. -/
theorem minSumBelief_lt_of_unique_isMin (FG : DiscreteFactorGraph V F α) (hacyc : FG.IsAcyclic)
    {xStar : ∀ j : V, α j}
    (hmin : ∀ x : ∀ j : V, α j, FG.energy xStar ≤ FG.energy x)
    (huniq : ∀ x : ∀ j : V, α j, FG.energy x = FG.energy xStar → x = xStar)
    (i : V) {s : α i} (hs : s ≠ xStar i) :
    FG.minSumBelief i (xStar i) < FG.minSumBelief i s := by
  have hlt := FG.eq_of_isMin_energy_of_unique hmin huniq i hs
  rw [FG.minMarginal_eq_minSumBelief_add_offComponent hacyc i (xStar i),
    FG.minMarginal_eq_minSumBelief_add_offComponent hacyc i s] at hlt
  have hfin : FG.offComponentMinEnergy i ≠ ⊤ := by
    intro htop
    rw [htop, add_top, add_top] at hlt
    exact lt_irrefl _ hlt
  cases hoff : FG.offComponentMinEnergy i with
  | top => exact False.elim (hfin hoff)
  | coe c =>
    rw [hoff] at hlt
    cases hb₁ : FG.minSumBelief i (xStar i) with
    | top =>
      rw [hb₁, top_add] at hlt
      exact False.elim (not_top_lt hlt)
    | coe r₁ =>
      cases hb₂ : FG.minSumBelief i s with
      | top => simp
      | coe r₂ =>
        rw [hb₁, hb₂, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt
        exact WithTop.coe_lt_coe.mpr (lt_of_add_lt_add_right hlt)

end DiscreteFactorGraph

end SubtreeDecomposition

/-! ### 4. Concrete Chain and Four-Cycle Witnesses -/

section ConcreteWitnesses

/-- A 3-variable, 2-factor chain factor graph over binary variables (`Fin 3 → ZMod 2`) encoding
parity checks $x_0 + x_1 = 1$ and $x_1 + x_2 = 0$ with unary weights $(1, 2, 3)$. -/
noncomputable def chainParityFG : DiscreteFactorGraph (Fin 3) (Fin 2) (fun _ ↦ ZMod 2) where
  adj i a := (a = 0 ∧ (i = 0 ∨ i = 1)) ∨ (a = 1 ∧ (i = 1 ∨ i = 2))
  unary i s := if s = 0 then (0 : WithTop ℝ) else (((i.val + 1 : ℕ) : ℝ) : WithTop ℝ)
  factor a x :=
    if a = 0 then (if x 0 + x 1 = 1 then (0 : WithTop ℝ) else ⊤)
    else (if x 1 + x 2 = 0 then (0 : WithTop ℝ) else ⊤)
  factor_local a x y hxy := by
    fin_cases a
    · simp only [Fin.zero_eta, ↓reduceIte]
      rw [hxy 0 (Or.inl ⟨rfl, Or.inl rfl⟩), hxy 1 (Or.inl ⟨rfl, Or.inr rfl⟩)]
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      rw [hxy 1 (Or.inr ⟨rfl, Or.inl rfl⟩), hxy 2 (Or.inr ⟨rfl, Or.inr rfl⟩)]

/-- Unique minimum-energy configuration `(1, 0, 0)` of `chainParityFG`. -/
def chainParityMinConfig : Fin 3 → ZMod 2
  | 0 => 1
  | 1 => 0
  | 2 => 0

private def chainEmbed : Fin 3 ⊕ Fin 2 → Fin 5
  | .inl 0 => 0
  | .inr 0 => 1
  | .inl 1 => 2
  | .inr 1 => 3
  | .inl 2 => 4

private lemma chainEmbed_injective : Function.Injective chainEmbed := by
  intro u v h
  rcases u with i | a <;> rcases v with j | b
  · fin_cases i <;> fin_cases j <;> simp [chainEmbed] at h ⊢
  · fin_cases i <;> fin_cases b <;> simp [chainEmbed] at h
  · fin_cases a <;> fin_cases j <;> simp [chainEmbed] at h
  · fin_cases a <;> fin_cases b <;> simp [chainEmbed] at h ⊢

private def chainHom : chainParityFG.bipartiteGraph →g SimpleGraph.pathGraph 5 where
  toFun := chainEmbed
  map_rel' {u v} hadj := by
    rcases u with i | a <;> rcases v with j | b
    · simp [chainParityFG] at hadj
    · fin_cases i <;> fin_cases b <;>
        simp [chainParityFG, chainEmbed, SimpleGraph.pathGraph_adj] at hadj ⊢
    · fin_cases a <;> fin_cases j <;>
        simp [chainParityFG, chainEmbed, SimpleGraph.pathGraph_adj] at hadj ⊢
    · simp [chainParityFG] at hadj

/-- `chainParityFG` is acyclic (a path forest of length 4). -/
theorem isAcyclic_chainParityFG : chainParityFG.IsAcyclic :=
  (SimpleGraph.isAcyclic_pathGraph 5).comap chainHom chainEmbed_injective

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_one_add_one : (1 + 1 : ZMod 2) = 0 := by decide

private lemma two_nsmul_top_withTop : (2 : ℕ) • (⊤ : WithTop ℝ) = ⊤ := rfl

private lemma chainParityFG_energy_minimizer (x : Fin 3 → ZMod 2) :
    chainParityFG.energy chainParityMinConfig ≤ chainParityFG.energy x := by
  rcases zmod2_cases (x 0) with h0 | h0 <;>
    rcases zmod2_cases (x 1) with h1 | h1 <;>
    rcases zmod2_cases (x 2) with h2 | h2 <;>
    simp [DiscreteFactorGraph.energy_def, chainParityFG, chainParityMinConfig,
      Fin.sum_univ_three, Fin.sum_univ_two, zmod2_one_add_one,
      two_nsmul_top_withTop, h0, h1, h2];
    norm_cast

private lemma chainParityFG_energy_unique (x : Fin 3 → ZMod 2)
    (heq : chainParityFG.energy x = chainParityFG.energy chainParityMinConfig) :
    x = chainParityMinConfig := by
  rcases zmod2_cases (x 0) with h0 | h0 <;>
    rcases zmod2_cases (x 1) with h1 | h1 <;>
    rcases zmod2_cases (x 2) with h2 | h2
  · simp [DiscreteFactorGraph.energy_def, chainParityFG, chainParityMinConfig,
      Fin.sum_univ_three, h0, h1, h2] at heq
  · simp [DiscreteFactorGraph.energy_def, chainParityFG, chainParityMinConfig,
      Fin.sum_univ_three, two_nsmul_top_withTop, h0, h1, h2] at heq
  · simp [DiscreteFactorGraph.energy_def, chainParityFG, chainParityMinConfig,
      Fin.sum_univ_three, h0, h1, h2] at heq
  · simp [DiscreteFactorGraph.energy_def, chainParityFG, chainParityMinConfig,
      Fin.sum_univ_three, zmod2_one_add_one, h0, h1, h2] at heq
    norm_cast at heq
  · ext i; fin_cases i <;> simp [chainParityMinConfig, h0, h1, h2]
  · simp [DiscreteFactorGraph.energy_def, chainParityFG, chainParityMinConfig,
      Fin.sum_univ_three, h0, h1, h2] at heq
  · simp [DiscreteFactorGraph.energy_def, chainParityFG, chainParityMinConfig,
      Fin.sum_univ_three, two_nsmul_top_withTop, h0, h1, h2] at heq
  · simp [DiscreteFactorGraph.energy_def, chainParityFG, chainParityMinConfig,
      Fin.sum_univ_three, zmod2_one_add_one, h0, h1, h2] at heq

/-- On `chainParityFG`, the min-sum belief strictly selects `chainParityMinConfig` (`(1, 0, 0)`)
at every variable. -/
theorem minSumBelief_chainParityFG_lt (i : Fin 3) {s : ZMod 2}
    (hs : s ≠ chainParityMinConfig i) :
    chainParityFG.minSumBelief i (chainParityMinConfig i) < chainParityFG.minSumBelief i s :=
  chainParityFG.minSumBelief_lt_of_unique_isMin isAcyclic_chainParityFG
    chainParityFG_energy_minimizer chainParityFG_energy_unique i hs

/-- A 2-variable, 2-factor complete bipartite ($K_{2,2}$) factor graph with a 4-cycle. -/
def fourCycleFG : DiscreteFactorGraph (Fin 2) (Fin 2) (fun _ ↦ Bool) where
  adj _ _ := True
  unary _ _ := 0
  factor _ _ := 0
  factor_local _ _ _ _ := rfl

private def fourCycleWalk : fourCycleFG.bipartiteGraph.Walk (Sum.inl 0) (Sum.inl 0) :=
  SimpleGraph.Walk.cons (u := Sum.inl 0) (v := Sum.inr 0) (w := Sum.inl 0) trivial
    (SimpleGraph.Walk.cons (u := Sum.inr 0) (v := Sum.inl 1) (w := Sum.inl 0) trivial
      (SimpleGraph.Walk.cons (u := Sum.inl 1) (v := Sum.inr 1) (w := Sum.inl 0) trivial
        (SimpleGraph.Walk.cons (u := Sum.inr 1) (v := Sum.inl 0) (w := Sum.inl 0) trivial
          SimpleGraph.Walk.nil)))

/-- `fourCycleFG` is not acyclic because its bipartite incidence graph contains a 4-cycle. -/
theorem not_isAcyclic_fourCycleFG : ¬ fourCycleFG.IsAcyclic := by
  rw [DiscreteFactorGraph.isAcyclic_iff, SimpleGraph.isAcyclic_iff_forall_not_isCycle]
  push Not
  refine ⟨Sum.inl 0, fourCycleWalk, ?_⟩
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  constructor
  · simp [fourCycleWalk, SimpleGraph.Walk.edges, SimpleGraph.Walk.darts, SimpleGraph.Dart.edge]
  · refine ⟨(fun h ↦ by cases h), ?_⟩
    dsimp [fourCycleWalk, SimpleGraph.Walk.support]
    simp

end ConcreteWitnesses

end ProbabilityTheory
