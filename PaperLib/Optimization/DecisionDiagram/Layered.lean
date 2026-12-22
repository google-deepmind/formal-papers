module

public import PaperLib.Optimization.Bilevel.LayeredDAG
public import PaperLib.Optimization.DecisionDiagram.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Layered Decision Diagrams, Acyclic Shortest Paths, and Exact Optimization

Foundational theory of arc-based layered decision diagrams (`ArcLayeredDD`) in combinatorial
optimization: pure-data diagram carriers (`Optimization.DecisionDiagram.ArcLayeredDD`),
well-formedness and uniformity typeclasses (`Optimization.DecisionDiagram.IsLayeredDD`,
`Optimization.DecisionDiagram.IsUniformLayeredDD`), finite layer and incidence finsets
(`layerNodes`, `outArcs`, `inArcs`), directed arc paths, path labels and label-determinism,
additive path costs, acyclic dynamic-programming shortest node distances in `WithTop ℝ`
(`ddNodeDist`), explicit bridges to `Optimization.Bilevel.LayeredDAG` and
`Optimization.DecisionDiagram.MDD`, exact discrete optimization representations
(`Optimization.DecisionDiagram.IsExactDDFor`), and a concrete 2-layer 4-node diamond benchmark.

## Main declarations

- **Carriers and axioms**: `Optimization.DecisionDiagram.ArcLayeredDD`,
  `Optimization.DecisionDiagram.IsLayeredDD`,
  `Optimization.DecisionDiagram.IsUniformLayeredDD`,
  `ArcLayeredDD.root_ne_terminal`, `ArcLayeredDD.arcOut_ne_terminal`,
  `ArcLayeredDD.arcIn_ne_root`, `ArcLayeredDD.arcOut_ne_arcIn`.
- **Layers and incidence**: `ArcLayeredDD.layerNodes`, `ArcLayeredDD.outArcs`,
  `ArcLayeredDD.inArcs`, `ArcLayeredDD.layerNodes_zero`, `ArcLayeredDD.layerNodes_last`,
  `ArcLayeredDD.disjoint_layerNodes`, `ArcLayeredDD.sum_card_layerNodes`,
  `ArcLayeredDD.inArcs_root`, `ArcLayeredDD.outArcs_terminal`,
  `ArcLayeredDD.sum_card_outArcs`, `ArcLayeredDD.sum_card_inArcs`.
- **Directed paths, labels, and costs**: `ArcLayeredDD.IsArcPath`,
  `ArcLayeredDD.IsRootTerminalPath`, `ArcLayeredDD.pathVals`,
  `Optimization.DecisionDiagram.pathCost`, `ArcLayeredDD.isArcPath_self_iff_nil`,
  `ArcLayeredDD.length_eq_layer_sub_of_isArcPath`, `ArcLayeredDD.nodup_of_isArcPath`,
  `ArcLayeredDD.eq_of_isArcPath_of_pathVals_eq`, `ArcLayeredDD.finite_isArcPath`.
- **Acyclic DP shortest paths and exact optimization**: `ArcLayeredDD.ddNodeDist`,
  `ArcLayeredDD.ddNodeDist_le_pathCost`, `ArcLayeredDD.exists_isArcPath_of_ddNodeDist_eq_coe`,
  `ArcLayeredDD.ddNodeDist_terminal_le_iff`, `ArcLayeredDD.isGLB_ddNodeDist`,
  `Optimization.DecisionDiagram.IsExactDDFor`, `IsExactDDFor.pathEquivOfInjective`,
  `IsExactDDFor.coe_f_eq_ddNodeDist_iff_isMinOn`, `IsExactDDFor.exists_isMinOn_of_nonempty`.
- **Upstream bridges & benchmark**: `ArcLayeredDD.Hom`, `ArcLayeredDD.toLayeredDAG`,
  `Optimization.DecisionDiagram.MDD.Arc`, `Optimization.DecisionDiagram.MDD.toArcLayeredDD`,
  `Optimization.DecisionDiagram.MDD.isUniformLayeredDD_toArcLayeredDD`,
  `Optimization.DecisionDiagram.diamondDD`, `Optimization.DecisionDiagram.diamondCost`,
  `Optimization.DecisionDiagram.diamondDD_ddNodeDist_nodes`,
  `Optimization.DecisionDiagram.diamondDD_shortestPath_witness`.

## References

* Nicolás Casassus, Margarita Castro, Gustavo Angulo, *A Decision Diagram Approach for the
  Parallel Machine Scheduling Problem with Chance Constraints*, arXiv:2504.20889 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization.DecisionDiagram

/-! ### 1. Layered Decision Diagram carrier and mixins -/

/-- Pure-data carrier of a `k`-layer decision diagram with node type `N`, arc type `A`, and
arc-label value type `V`. Layers are indexed by `Fin (k + 1)` with distinguished root and terminal
nodes, arc endpoints `arcOut`/`arcIn`, and arc decision values `arcVal`. -/
@[ext]
structure ArcLayeredDD (N A V : Type*) (k : ℕ) where
  /-- Layer assignment mapping each node into `Fin (k + 1)`. -/
  layer : N → Fin (k + 1)
  /-- Distinguished root node at layer `0`. -/
  root : N
  /-- Distinguished terminal node at layer `k`. -/
  terminal : N
  /-- Source (outgoing) node of an arc. -/
  arcOut : A → N
  /-- Target (incoming) node of an arc. -/
  arcIn : A → N
  /-- Decision value label carried by an arc. -/
  arcVal : A → V

/-- Well-formedness axioms for a layered decision diagram `D`: positive number of decision layers
`0 < k`, unique root at layer `0`, unique terminal at layer `Fin.last k`, strictly layer-increasing
arcs, and outgoing-label determinism (`arcOut a = arcOut b → arcVal a = arcVal b → a = b`). -/
class IsLayeredDD {N A V : Type*} {k : ℕ} (D : ArcLayeredDD N A V k) : Prop where
  /-- Number of decision layers is strictly positive. -/
  pos_layers : 0 < k
  /-- The root lies in layer `0`. -/
  layer_root : D.layer D.root = 0
  /-- The terminal lies in the last layer `Fin.last k`. -/
  layer_terminal : D.layer D.terminal = Fin.last k
  /-- Only the root lies in layer `0`. -/
  eq_root_of_layer_zero : ∀ n, D.layer n = 0 → n = D.root
  /-- Only the terminal lies in the last layer `Fin.last k`. -/
  eq_terminal_of_layer_last : ∀ n, D.layer n = Fin.last k → n = D.terminal
  /-- Every arc strictly increases the layer index. -/
  layer_arcOut_lt_arcIn : ∀ a, D.layer (D.arcOut a) < D.layer (D.arcIn a)
  /-- Outgoing arcs at any node are uniquely determined by their decision labels. -/
  arc_ext_val : ∀ {a b}, D.arcOut a = D.arcOut b → D.arcVal a = D.arcVal b → a = b

/-- Uniformly layered decision diagram: a layered decision diagram in which every arc connects
consecutive layers `(D.layer (D.arcIn a)).val = (D.layer (D.arcOut a)).val + 1`. -/
class IsUniformLayeredDD {N A V : Type*} {k : ℕ} (D : ArcLayeredDD N A V k) : Prop extends
    IsLayeredDD D where
  /-- Every arc advances the layer index by exactly `1`. -/
  layer_arcIn_eq_succ : ∀ a, (D.layer (D.arcIn a)).val = (D.layer (D.arcOut a)).val + 1

namespace ArcLayeredDD

section LayeredBasics
variable {N A V : Type*} {k : ℕ} (D : ArcLayeredDD N A V k) [IsLayeredDD D]

/-- The root node lies at layer `0`. -/
@[simp]
theorem layer_root : D.layer D.root = 0 := IsLayeredDD.layer_root

/-- The terminal node lies at the final layer `Fin.last k`. -/
@[simp]
theorem layer_terminal : D.layer D.terminal = Fin.last k := IsLayeredDD.layer_terminal

/-- In a layered decision diagram, the root and terminal nodes are distinct. -/
theorem root_ne_terminal : D.root ≠ D.terminal := by
  intro h
  have hlayer : (0 : Fin (k + 1)) = Fin.last k := by
    rw [← D.layer_root, h, D.layer_terminal]
  have hval := congrArg Fin.val hlayer
  have hpos : 0 < k := IsLayeredDD.pos_layers (D := D)
  simp only [Fin.val_zero, Fin.val_last] at hval
  omega

/-- No arc exits the terminal node in a layered decision diagram. -/
theorem arcOut_ne_terminal (a : A) : D.arcOut a ≠ D.terminal := by
  intro h
  have hlt := IsLayeredDD.layer_arcOut_lt_arcIn (D := D) a
  rw [h, D.layer_terminal] at hlt
  have hltv : k < (D.layer (D.arcIn a)).val := by simpa [Fin.lt_def] using hlt
  have hislt := (D.layer (D.arcIn a)).isLt
  omega

/-- No arc enters the root node in a layered decision diagram. -/
theorem arcIn_ne_root (a : A) : D.arcIn a ≠ D.root := by
  intro h
  have hlt := IsLayeredDD.layer_arcOut_lt_arcIn (D := D) a
  rw [h, D.layer_root] at hlt
  exact Fin.not_lt_zero _ hlt

/-- Every arc in a layered decision diagram has distinct source and target nodes. -/
theorem arcOut_ne_arcIn (a : A) : D.arcOut a ≠ D.arcIn a := by
  intro h
  have hlt := IsLayeredDD.layer_arcOut_lt_arcIn (D := D) a
  rw [h] at hlt
  exact lt_irrefl _ hlt

/-- Characterization of nodes at layer `0`: `D.layer n = 0 ↔ n = D.root`. -/
@[simp]
theorem layer_eq_zero_iff {n : N} : D.layer n = 0 ↔ n = D.root :=
  ⟨IsLayeredDD.eq_root_of_layer_zero n, fun h ↦ h ▸ D.layer_root⟩

/-- Characterization of nodes at the last layer: `D.layer n = Fin.last k ↔ n = D.terminal`. -/
@[simp]
theorem layer_eq_last_iff {n : N} : D.layer n = Fin.last k ↔ n = D.terminal :=
  ⟨IsLayeredDD.eq_terminal_of_layer_last n, fun h ↦ h ▸ D.layer_terminal⟩

end LayeredBasics

/-! ### 2. Finite layer and incidence sets -/

section IncidenceSets
variable {N A V : Type*} {k : ℕ}

/-- The finite set of nodes in layer `l` of `D`. -/
noncomputable def layerNodes [Fintype N] (D : ArcLayeredDD N A V k) (l : Fin (k + 1)) :
    Finset N :=
  @Finset.filter N (fun n ↦ D.layer n = l) (Classical.decPred _) Finset.univ

/-- Definitional formula for `Optimization.DecisionDiagram.ArcLayeredDD.layerNodes`. -/
lemma layerNodes_def [Fintype N] (D : ArcLayeredDD N A V k) (l : Fin (k + 1)) :
    D.layerNodes l =
      @Finset.filter N (fun n ↦ D.layer n = l) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `Optimization.DecisionDiagram.ArcLayeredDD.layerNodes`. -/
@[simp, grind =]
theorem mem_layerNodes_iff [Fintype N] (D : ArcLayeredDD N A V k) {l : Fin (k + 1)} {n : N} :
    n ∈ D.layerNodes l ↔ D.layer n = l := by
  classical
  simp [layerNodes_def]

/-- The finite set of arcs leaving node `n` in `D`. -/
noncomputable def outArcs [Fintype A] (D : ArcLayeredDD N A V k) (n : N) : Finset A :=
  @Finset.filter A (fun a ↦ D.arcOut a = n) (Classical.decPred _) Finset.univ

/-- Definitional formula for `Optimization.DecisionDiagram.ArcLayeredDD.outArcs`. -/
lemma outArcs_def [Fintype A] (D : ArcLayeredDD N A V k) (n : N) :
    D.outArcs n =
      @Finset.filter A (fun a ↦ D.arcOut a = n) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `Optimization.DecisionDiagram.ArcLayeredDD.outArcs`. -/
@[simp, grind =]
theorem mem_outArcs_iff [Fintype A] (D : ArcLayeredDD N A V k) {n : N} {a : A} :
    a ∈ D.outArcs n ↔ D.arcOut a = n := by
  classical
  simp [outArcs_def]

/-- The finite set of arcs entering node `n` in `D`. -/
noncomputable def inArcs [Fintype A] (D : ArcLayeredDD N A V k) (n : N) : Finset A :=
  @Finset.filter A (fun a ↦ D.arcIn a = n) (Classical.decPred _) Finset.univ

/-- Definitional formula for `Optimization.DecisionDiagram.ArcLayeredDD.inArcs`. -/
lemma inArcs_def [Fintype A] (D : ArcLayeredDD N A V k) (n : N) :
    D.inArcs n =
      @Finset.filter A (fun a ↦ D.arcIn a = n) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `Optimization.DecisionDiagram.ArcLayeredDD.inArcs`. -/
@[simp, grind =]
theorem mem_inArcs_iff [Fintype A] (D : ArcLayeredDD N A V k) {n : N} {a : A} :
    a ∈ D.inArcs n ↔ D.arcIn a = n := by
  classical
  simp [inArcs_def]

/-- Layer `0` of a layered decision diagram consists solely of the root node. -/
@[simp]
theorem layerNodes_zero [Fintype N] (D : ArcLayeredDD N A V k) [IsLayeredDD D] :
    D.layerNodes 0 = {D.root} := by
  ext n
  simp

/-- The final layer `Fin.last k` of a layered decision diagram consists solely of the terminal
node. -/
@[simp]
theorem layerNodes_last [Fintype N] (D : ArcLayeredDD N A V k) [IsLayeredDD D] :
    D.layerNodes (Fin.last k) = {D.terminal} := by
  ext n
  simp

/-- Distinct layers of a decision diagram are disjoint as finite node sets. -/
theorem disjoint_layerNodes [Fintype N] (D : ArcLayeredDD N A V k) {l₁ l₂ : Fin (k + 1)}
    (hl : l₁ ≠ l₂) : Disjoint (D.layerNodes l₁) (D.layerNodes l₂) := by
  rw [Finset.disjoint_left]
  intro n h₁ h₂
  rw [mem_layerNodes_iff] at h₁ h₂
  exact hl (h₁.symm.trans h₂)

/-- The layer finsets `D.layerNodes` are pairwise disjoint across `Fin (k + 1)`. -/
theorem pairwiseDisjoint_layerNodes [Fintype N] (D : ArcLayeredDD N A V k) :
    (Set.univ : Set (Fin (k + 1))).PairwiseDisjoint D.layerNodes :=
  fun _ _ _ _ hl ↦ D.disjoint_layerNodes hl

/-- The layer node cardinalities sum to `Fintype.card N`. -/
theorem sum_card_layerNodes [Fintype N] (D : ArcLayeredDD N A V k) :
    ∑ l : Fin (k + 1), (D.layerNodes l).card = Fintype.card N := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := D.layer) (s := (Finset.univ : Finset N)) (t := (Finset.univ : Finset (Fin (k + 1))))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hfib
  refine (Finset.sum_congr rfl fun l _ ↦ congrArg Finset.card ?_).trans hfib.symm
  ext n
  simp [mem_layerNodes_iff]

/-- No arcs enter the root node of a layered decision diagram. -/
@[simp]
theorem inArcs_root [Fintype A] (D : ArcLayeredDD N A V k) [IsLayeredDD D] :
    D.inArcs D.root = ∅ := by
  ext a
  simp [D.arcIn_ne_root a]

/-- No arcs leave the terminal node of a layered decision diagram. -/
@[simp]
theorem outArcs_terminal [Fintype A] (D : ArcLayeredDD N A V k) [IsLayeredDD D] :
    D.outArcs D.terminal = ∅ := by
  ext a
  simp [D.arcOut_ne_terminal a]

/-- The outgoing arc counts across all nodes sum to `Fintype.card A`. -/
theorem sum_card_outArcs [Fintype N] [Fintype A] (D : ArcLayeredDD N A V k) :
    ∑ n : N, (D.outArcs n).card = Fintype.card A := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := D.arcOut) (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset N))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hfib
  refine (Finset.sum_congr rfl fun n _ ↦ congrArg Finset.card ?_).trans hfib.symm
  ext a
  simp [mem_outArcs_iff]

/-- The incoming arc counts across all nodes sum to `Fintype.card A`. -/
theorem sum_card_inArcs [Fintype N] [Fintype A] (D : ArcLayeredDD N A V k) :
    ∑ n : N, (D.inArcs n).card = Fintype.card A := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := D.arcIn) (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset N))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hfib
  refine (Finset.sum_congr rfl fun n _ ↦ congrArg Finset.card ?_).trans hfib.symm
  ext a
  simp [mem_inArcs_iff]

end IncidenceSets

/-! ### 3. Directed arc paths, root-to-terminal paths, labels, and costs -/

section ArcPaths
variable {N A V : Type*} {k : ℕ}

/-- `D.IsArcPath u v p` holds when `p : List A` is a directed path of arcs from node `u` to node
`v` in `D`. -/
def IsArcPath (D : ArcLayeredDD N A V k) : N → N → List A → Prop
  | u, v, [] => u = v
  | u, v, a :: p => D.arcOut a = u ∧ D.IsArcPath (D.arcIn a) v p

/-- Definitional formula for `Optimization.DecisionDiagram.ArcLayeredDD.IsArcPath`. -/
lemma isArcPath_def (D : ArcLayeredDD N A V k) (u v : N) (p : List A) :
    D.IsArcPath u v p =
      match p with
      | [] => u = v
      | a :: q => D.arcOut a = u ∧ D.IsArcPath (D.arcIn a) v q := by
  cases p <;> rfl

/-- Characterization of empty directed arc paths. -/
@[simp, grind =]
theorem isArcPath_nil_iff (D : ArcLayeredDD N A V k) {u v : N} : D.IsArcPath u v [] ↔ u = v :=
  Iff.rfl

/-- Cons decomposition of a directed arc path. -/
theorem isArcPath_cons_iff (D : ArcLayeredDD N A V k) {u v : N} {a : A} {p : List A} :
    D.IsArcPath u v (a :: p) ↔ D.arcOut a = u ∧ D.IsArcPath (D.arcIn a) v p := Iff.rfl

/-- Characterization of single-arc directed paths. -/
@[simp, grind =]
theorem isArcPath_singleton_iff (D : ArcLayeredDD N A V k) {u v : N} {a : A} :
    D.IsArcPath u v [a] ↔ D.arcOut a = u ∧ D.arcIn a = v := Iff.rfl

/-- Concatenation decomposition of directed arc paths. -/
@[simp, grind =]
theorem isArcPath_append_iff (D : ArcLayeredDD N A V k) {u w : N} {p q : List A} :
    D.IsArcPath u w (p ++ q) ↔ ∃ m, D.IsArcPath u m p ∧ D.IsArcPath m w q := by
  induction p generalizing u with
  | nil =>
    simp only [List.nil_append, isArcPath_nil_iff]
    exact ⟨fun h ↦ ⟨u, rfl, h⟩, fun ⟨_, hu, hmw⟩ ↦ hu ▸ hmw⟩
  | cons a p ih =>
    simp only [List.cons_append, isArcPath_cons_iff, ih]
    exact ⟨fun ⟨hout, m, hp, hq⟩ ↦ ⟨m, ⟨hout, hp⟩, hq⟩,
      fun ⟨m, ⟨hout, hp⟩, hq⟩ ↦ ⟨hout, m, hp, hq⟩⟩

/-- Snoc decomposition of a directed arc path ending with arc `a`. -/
theorem isArcPath_concat_iff (D : ArcLayeredDD N A V k) {u w : N} {p : List A} {a : A} :
    D.IsArcPath u w (p ++ [a]) ↔ D.IsArcPath u (D.arcOut a) p ∧ D.arcIn a = w := by
  rw [isArcPath_append_iff]
  simp only [isArcPath_singleton_iff]
  exact ⟨fun ⟨_, hp, rfl, hin⟩ ↦ ⟨hp, hin⟩, fun ⟨hp, hin⟩ ↦ ⟨D.arcOut a, hp, rfl, hin⟩⟩

/-- Any nonempty directed arc path splits off its last arc. -/
theorem IsArcPath.exists_snoc_of_ne_nil {D : ArcLayeredDD N A V k} {u v : N} {p : List A}
    (hp : D.IsArcPath u v p) (hne : p ≠ []) :
    ∃ (q : List A) (a : A), p = q ++ [a] ∧ D.IsArcPath u (D.arcOut a) q ∧ D.arcIn a = v := by
  induction p using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton q a _ =>
    rw [isArcPath_concat_iff] at hp
    exact ⟨q, a, rfl, hp.1, hp.2⟩

/-- Any directed arc path between distinct nodes splits off its last arc. -/
theorem IsArcPath.exists_snoc_of_ne {D : ArcLayeredDD N A V k} {u v : N} {p : List A}
    (hp : D.IsArcPath u v p) (hne : u ≠ v) :
    ∃ (q : List A) (a : A), p = q ++ [a] ∧ D.IsArcPath u (D.arcOut a) q ∧ D.arcIn a = v :=
  hp.exists_snoc_of_ne_nil fun hnil ↦ hne (by rwa [hnil, isArcPath_nil_iff] at hp)

/-- Along any directed arc path in a layered decision diagram, the layer index is nondecreasing. -/
theorem layer_le_of_isArcPath (D : ArcLayeredDD N A V k) [IsLayeredDD D] {u v : N}
    {p : List A} (hp : D.IsArcPath u v p) : D.layer u ≤ D.layer v := by
  induction p generalizing u with
  | nil =>
    rw [isArcPath_nil_iff] at hp
    subst hp
    exact le_rfl
  | cons a p ih =>
    rw [isArcPath_cons_iff] at hp
    have hlt := IsLayeredDD.layer_arcOut_lt_arcIn (D := D) a
    rw [hp.1] at hlt
    exact hlt.le.trans (ih hp.2)

/-- Along any nonempty directed arc path in a layered decision diagram, the layer index strictly
increases. -/
theorem layer_lt_of_isArcPath_of_ne_nil (D : ArcLayeredDD N A V k) [IsLayeredDD D] {u v : N}
    {p : List A} (hp : D.IsArcPath u v p) (hne : p ≠ []) : D.layer u < D.layer v := by
  rcases p with _ | ⟨a, q⟩
  · exact absurd rfl hne
  · rw [isArcPath_cons_iff] at hp
    have hlt := IsLayeredDD.layer_arcOut_lt_arcIn (D := D) a
    rw [hp.1] at hlt
    exact lt_of_lt_of_le hlt (D.layer_le_of_isArcPath hp.2)

/-- Endpoints of a nonempty directed arc path in a layered decision diagram are distinct. -/
theorem ne_of_isArcPath_of_ne_nil (D : ArcLayeredDD N A V k) [IsLayeredDD D] {u v : N}
    {p : List A} (hp : D.IsArcPath u v p) (hne : p ≠ []) : u ≠ v :=
  fun heq ↦ lt_irrefl _ (heq ▸ D.layer_lt_of_isArcPath_of_ne_nil hp hne)

/-- Acyclicity: in a layered decision diagram, the only directed arc path from a node to itself is
the empty path. -/
@[simp]
theorem isArcPath_self_iff_nil (D : ArcLayeredDD N A V k) [IsLayeredDD D] {u : N}
    {p : List A} : D.IsArcPath u u p ↔ p = [] := by
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  exact lt_irrefl _ (D.layer_lt_of_isArcPath_of_ne_nil hp hne)

/-- In a layered decision diagram, the length of a directed arc path from `u` to `v` is bounded
above by the layer difference `(D.layer v).val - (D.layer u).val`. -/
theorem length_le_layer_sub_of_isArcPath (D : ArcLayeredDD N A V k) [IsLayeredDD D] {u v : N}
    {p : List A} (hp : D.IsArcPath u v p) : p.length ≤ (D.layer v).val - (D.layer u).val := by
  induction p generalizing u with
  | nil => simp
  | cons a q ih =>
    rw [isArcPath_cons_iff] at hp
    have hlt : (D.layer u).val < (D.layer (D.arcIn a)).val := by
      rw [← hp.1]
      exact IsLayeredDD.layer_arcOut_lt_arcIn (D := D) a
    have hle : (D.layer (D.arcIn a)).val ≤ (D.layer v).val := D.layer_le_of_isArcPath hp.2
    have hq := ih hp.2
    simp only [List.length_cons]
    omega

/-- In a `k`-layer decision diagram, every directed arc path has length at most `k`. -/
theorem length_le_of_isArcPath (D : ArcLayeredDD N A V k) [IsLayeredDD D] {u v : N}
    {p : List A} (hp : D.IsArcPath u v p) : p.length ≤ k := by
  have hsub := D.length_le_layer_sub_of_isArcPath hp
  have hlt : (D.layer v).val < k + 1 := (D.layer v).isLt
  omega

/-- Every arc `b` on a directed arc path starting at `u` satisfies
`D.layer u ≤ D.layer (D.arcOut b)`. -/
theorem layer_le_layer_arcOut_of_mem_isArcPath (D : ArcLayeredDD N A V k) [IsLayeredDD D]
    {u v : N} {p : List A} (hp : D.IsArcPath u v p) {b : A} (hb : b ∈ p) :
    D.layer u ≤ D.layer (D.arcOut b) := by
  induction p generalizing u with
  | nil => simp at hb
  | cons a q ih =>
    rw [D.isArcPath_cons_iff] at hp
    rcases List.mem_cons.mp hb with rfl | hbq
    · rw [hp.1]
    · have hlt := IsLayeredDD.layer_arcOut_lt_arcIn (D := D) a
      rw [hp.1] at hlt
      exact hlt.le.trans (ih hp.2 hbq)

/-- Along any directed arc path in a layered decision diagram, `D.layer (D.arcOut a)` is strictly
increasing. -/
theorem pairwise_layer_arcOut_lt_of_isArcPath (D : ArcLayeredDD N A V k) [IsLayeredDD D]
    {u v : N} {p : List A} (hp : D.IsArcPath u v p) :
    p.Pairwise (fun a b ↦ D.layer (D.arcOut a) < D.layer (D.arcOut b)) := by
  induction p generalizing u with
  | nil => exact List.Pairwise.nil
  | cons a q ih =>
    rw [D.isArcPath_cons_iff] at hp
    exact List.pairwise_cons.mpr ⟨fun b hb ↦ lt_of_lt_of_le
      (IsLayeredDD.layer_arcOut_lt_arcIn (D := D) a)
      (D.layer_le_layer_arcOut_of_mem_isArcPath hp.2 hb), ih hp.2⟩

/-- Every directed arc path in a layered decision diagram traverses pairwise distinct arcs. -/
theorem nodup_of_isArcPath (D : ArcLayeredDD N A V k) [IsLayeredDD D] {u v : N} {p : List A}
    (hp : D.IsArcPath u v p) : p.Nodup :=
  (D.pairwise_layer_arcOut_lt_of_isArcPath hp).imp fun hlt heq ↦
    ne_of_lt hlt (congrArg (fun a ↦ D.layer (D.arcOut a)) heq)

/-- In a uniformly layered decision diagram, the length of any directed arc path from `u` to `v`
equals `(D.layer v).val - (D.layer u).val`. -/
theorem length_eq_layer_sub_of_isArcPath (D : ArcLayeredDD N A V k) [IsUniformLayeredDD D]
    {u v : N} {p : List A} (hp : D.IsArcPath u v p) :
    p.length = (D.layer v).val - (D.layer u).val := by
  induction p generalizing u with
  | nil =>
    rw [isArcPath_nil_iff] at hp
    subst hp
    simp
  | cons a q ih =>
    rw [isArcPath_cons_iff] at hp
    have hsucc := IsUniformLayeredDD.layer_arcIn_eq_succ (D := D) a
    rw [hp.1] at hsucc
    have hle : (D.layer (D.arcIn a)).val ≤ (D.layer v).val := D.layer_le_of_isArcPath hp.2
    have hq := ih hp.2
    simp only [List.length_cons]
    omega

/-- Predicate asserting that `p : List A` is a root-to-terminal path in `D`. -/
def IsRootTerminalPath (D : ArcLayeredDD N A V k) (p : List A) : Prop :=
  D.IsArcPath D.root D.terminal p

/-- Definitional formula for `Optimization.DecisionDiagram.ArcLayeredDD.IsRootTerminalPath`. -/
lemma isRootTerminalPath_def (D : ArcLayeredDD N A V k) (p : List A) :
    D.IsRootTerminalPath p = D.IsArcPath D.root D.terminal p := rfl

/-- Characterization of root-to-terminal paths via `IsArcPath`. -/
@[simp, grind =]
theorem isRootTerminalPath_iff (D : ArcLayeredDD N A V k) {p : List A} :
    D.IsRootTerminalPath p ↔ D.IsArcPath D.root D.terminal p := Iff.rfl

/-- Every root-to-terminal path in a layered decision diagram is nonempty. -/
theorem ne_nil_of_isRootTerminalPath (D : ArcLayeredDD N A V k) [IsLayeredDD D] {p : List A}
    (hp : D.IsRootTerminalPath p) : p ≠ [] := by
  intro hnil
  rw [isRootTerminalPath_iff, hnil, isArcPath_nil_iff] at hp
  exact D.root_ne_terminal hp

/-- Every root-to-terminal path in a layered decision diagram traverses pairwise distinct arcs. -/
theorem nodup_of_isRootTerminalPath (D : ArcLayeredDD N A V k) [IsLayeredDD D] {p : List A}
    (hp : D.IsRootTerminalPath p) : p.Nodup :=
  D.nodup_of_isArcPath (D.isRootTerminalPath_iff.mp hp)

/-- Every root-to-terminal path in a `k`-layer uniformly layered decision diagram has length `k`.
-/
theorem length_eq_of_isRootTerminalPath (D : ArcLayeredDD N A V k) [IsUniformLayeredDD D]
    {p : List A} (hp : D.IsRootTerminalPath p) : p.length = k := by
  have h := D.length_eq_layer_sub_of_isArcPath hp
  rw [D.layer_root, D.layer_terminal] at h
  simpa using h

/-- Sequence of arc decision values along a list of arcs `p`. -/
def pathVals (D : ArcLayeredDD N A V k) (p : List A) : List V := p.map D.arcVal

/-- Definitional formula for `Optimization.DecisionDiagram.ArcLayeredDD.pathVals`. -/
lemma pathVals_def (D : ArcLayeredDD N A V k) (p : List A) : D.pathVals p = p.map D.arcVal := rfl

/-- Value sequence of the empty arc list. -/
@[simp]
theorem pathVals_nil (D : ArcLayeredDD N A V k) : D.pathVals [] = [] := rfl

/-- Value sequence of a cons arc list. -/
@[simp]
theorem pathVals_cons (D : ArcLayeredDD N A V k) (a : A) (p : List A) :
    D.pathVals (a :: p) = D.arcVal a :: D.pathVals p := rfl

/-- Value sequence distributes over list concatenation. -/
@[simp]
theorem pathVals_append (D : ArcLayeredDD N A V k) (p q : List A) :
    D.pathVals (p ++ q) = D.pathVals p ++ D.pathVals q := List.map_append

/-- Length of `D.pathVals p` equals `p.length`. -/
@[simp]
theorem pathVals_length (D : ArcLayeredDD N A V k) (p : List A) :
    (D.pathVals p).length = p.length := List.length_map _

/-- Label-determinism from a common starting node `u`: two directed paths starting at `u` with
identical decision-value lists must be identical arc lists ending at the same target node. -/
theorem eq_of_isArcPath_of_pathVals_eq (D : ArcLayeredDD N A V k) [IsLayeredDD D]
    {u v₁ v₂ : N} {p₁ p₂ : List A} (hp₁ : D.IsArcPath u v₁ p₁) (hp₂ : D.IsArcPath u v₂ p₂)
    (hvals : D.pathVals p₁ = D.pathVals p₂) : p₁ = p₂ ∧ v₁ = v₂ := by
  induction p₁ generalizing u p₂ with
  | nil =>
    cases p₂ with
    | nil =>
      rw [isArcPath_nil_iff] at hp₁ hp₂
      exact ⟨rfl, hp₁.symm.trans hp₂⟩
    | cons a₂ q₂ => simp at hvals
  | cons a₁ q₁ ih =>
    cases p₂ with
    | nil => simp at hvals
    | cons a₂ q₂ =>
      simp only [pathVals_cons, List.cons.injEq] at hvals
      rw [isArcPath_cons_iff] at hp₁ hp₂
      have ha : a₁ = a₂ := IsLayeredDD.arc_ext_val (hp₁.1.trans hp₂.1.symm) hvals.1
      subst ha
      obtain ⟨hq, hv⟩ := ih hp₁.2 hp₂.2 hvals.2
      exact ⟨congrArg (a₁ :: ·) hq, hv⟩

/-- Label-determinism for root-to-terminal paths: two root-to-terminal paths with the same
decision-value sequence are equal. -/
theorem eq_of_isRootTerminalPath_of_pathVals_eq (D : ArcLayeredDD N A V k) [IsLayeredDD D]
    {p₁ p₂ : List A} (hp₁ : D.IsRootTerminalPath p₁) (hp₂ : D.IsRootTerminalPath p₂)
    (hvals : D.pathVals p₁ = D.pathVals p₂) : p₁ = p₂ :=
  (D.eq_of_isArcPath_of_pathVals_eq hp₁ hp₂ hvals).1

end ArcPaths

end ArcLayeredDD

section PathCost
variable {A : Type*}

/-- Additive cost of an arc list `p` under arc-cost function `c : A → ℝ`. -/
def pathCost (c : A → ℝ) (p : List A) : ℝ := (p.map c).sum

/-- Definitional formula for `Optimization.DecisionDiagram.pathCost`. -/
lemma pathCost_def (c : A → ℝ) (p : List A) : pathCost c p = (p.map c).sum := rfl

/-- Additive cost of the empty path is `0`. -/
@[simp]
theorem pathCost_nil (c : A → ℝ) : pathCost c [] = 0 := rfl

/-- Additive cost of a cons path. -/
@[simp]
theorem pathCost_cons (c : A → ℝ) (a : A) (p : List A) :
    pathCost c (a :: p) = c a + pathCost c p := by simp [pathCost_def]

/-- Additive cost distributes over path concatenation. -/
@[simp]
theorem pathCost_append (c : A → ℝ) (p q : List A) :
    pathCost c (p ++ q) = pathCost c p + pathCost c q := by simp [pathCost_def]

/-- Additive cost of a single-arc path `[a]` equals `c a`. -/
@[simp high]
theorem pathCost_singleton (c : A → ℝ) (a : A) : pathCost c [a] = c a := by simp

end PathCost

namespace ArcLayeredDD

/-- In a layered decision diagram over a finite arc set `A`, the set of directed arc paths between
any two nodes `u` and `v` is finite. -/
theorem finite_isArcPath {N A V : Type*} {k : ℕ} [Finite A] (D : ArcLayeredDD N A V k)
    [IsLayeredDD D] (u v : N) : Set.Finite {p : List A | D.IsArcPath u v p} :=
  (List.finite_length_le A ((D.layer v).val - (D.layer u).val)).subset fun _ hp ↦
    D.length_le_layer_sub_of_isArcPath hp

/-- In a layered decision diagram over a finite arc set `A`, the set of root-to-terminal paths is
finite. -/
theorem finite_isRootTerminalPath {N A V : Type*} {k : ℕ} [Finite A]
    (D : ArcLayeredDD N A V k) [IsLayeredDD D] :
    Set.Finite {p : List A | D.IsRootTerminalPath p} :=
  D.finite_isArcPath D.root D.terminal

/-! ### 4. Acyclic dynamic-programming shortest node distances -/

section NodeDist
variable {N A V : Type*} {k : ℕ}

/-- Acyclic dynamic-programming shortest distance in `WithTop ℝ` from `D.root` to `n`, defined
by well-founded recursion on `(D.layer n).val` (`⊤` when `n` is unreachable from `D.root`). -/
noncomputable def ddNodeDist [Fintype A] (D : ArcLayeredDD N A V k) [IsLayeredDD D]
    (c : A → ℝ) (n : N) : WithTop ℝ :=
  if D.layer n = 0 then ((0 : ℝ) : WithTop ℝ)
  else (D.inArcs n).attach.inf fun a ↦ ddNodeDist D c (D.arcOut a.val) + (c a.val : WithTop ℝ)
termination_by (D.layer n).val
decreasing_by
  have ha : D.arcIn a.val = n := (D.mem_inArcs_iff).mp a.property
  have hlt := IsLayeredDD.layer_arcOut_lt_arcIn (D := D) a.val
  rw [ha] at hlt
  exact hlt

variable [Fintype A] (D : ArcLayeredDD N A V k) [IsLayeredDD D]

/-- Recursive dynamic-programming equation for
`Optimization.DecisionDiagram.ArcLayeredDD.ddNodeDist`. -/
theorem ddNodeDist_def (c : A → ℝ) (n : N) :
    D.ddNodeDist c n =
      if D.layer n = 0 then ((0 : ℝ) : WithTop ℝ)
      else (D.inArcs n).inf fun a ↦ D.ddNodeDist c (D.arcOut a) + (c a : WithTop ℝ) := by
  rw [ddNodeDist]
  split_ifs
  · rfl
  · exact Finset.inf_attach (D.inArcs n)
      (fun a ↦ D.ddNodeDist c (D.arcOut a) + (c a : WithTop ℝ))

/-- The shortest distance to the root node is `0`. -/
@[simp]
theorem ddNodeDist_root (c : A → ℝ) : D.ddNodeDist c D.root = ((0 : ℝ) : WithTop ℝ) := by
  rw [D.ddNodeDist_def]
  simp

/-- Dynamic-programming incoming-arc relaxation identity at every non-root node `n ≠ D.root`. -/
theorem ddNodeDist_of_ne_root (c : A → ℝ) {n : N} (hn : n ≠ D.root) :
    D.ddNodeDist c n =
      (D.inArcs n).inf fun a ↦ D.ddNodeDist c (D.arcOut a) + (c a : WithTop ℝ) := by
  have h0 : D.layer n ≠ 0 := fun h ↦ hn (IsLayeredDD.eq_root_of_layer_zero n h)
  rw [D.ddNodeDist_def]
  simp [h0]

/-- One-step Bellman inequality along any arc `a` entering `n`. -/
theorem ddNodeDist_le_add (c : A → ℝ) {n : N} (a : A) (ha : D.arcIn a = n) :
    D.ddNodeDist c n ≤ D.ddNodeDist c (D.arcOut a) + (c a : WithTop ℝ) := by
  have hn : n ≠ D.root := ha ▸ D.arcIn_ne_root a
  rw [D.ddNodeDist_of_ne_root c hn]
  exact Finset.inf_le (D.mem_inArcs_iff.mpr ha)

/-- **Soundness lower bound**: `D.ddNodeDist c n` lower-bounds the cost of every directed path
from `D.root` to `n`. -/
theorem ddNodeDist_le_pathCost (c : A → ℝ) {n : N} {p : List A} (hp : D.IsArcPath D.root n p) :
    D.ddNodeDist c n ≤ (pathCost c p : WithTop ℝ) := by
  induction p using List.reverseRecOn generalizing n with
  | nil =>
    rw [isArcPath_nil_iff] at hp
    subst hp
    simp
  | append_singleton q a ih =>
    rw [isArcPath_concat_iff] at hp
    have hq := ih hp.1
    have hstep := D.ddNodeDist_le_add c a hp.2
    have hadd : D.ddNodeDist c (D.arcOut a) + (c a : WithTop ℝ) ≤
        (pathCost c q : WithTop ℝ) + (c a : WithTop ℝ) :=
      add_le_add hq le_rfl
    simpa [pathCost_append, WithTop.coe_add] using hstep.trans hadd

private theorem exists_isArcPath_of_ddNodeDist_eq_coe_aux (c : A → ℝ) :
    ∀ (m : ℕ) (n : N) (v : ℝ), (D.layer n).val = m →
      D.ddNodeDist c n = (v : WithTop ℝ) → ∃ p, D.IsArcPath D.root n p ∧ pathCost c p = v := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n v hm hv
    by_cases hn : n = D.root
    · subst hn
      rw [D.ddNodeDist_root, WithTop.coe_zero, WithTop.zero_eq_coe] at hv
      exact ⟨[], rfl, by simp [hv]⟩
    · rw [D.ddNodeDist_of_ne_root c hn] at hv
      have hne : (D.inArcs n).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.inf_empty] at hv
        exact WithTop.top_ne_coe hv
      obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_inf (D.inArcs n) hne
        (fun a ↦ D.ddNodeDist c (D.arcOut a) + (c a : WithTop ℝ))
      rw [ha_eq] at hv
      have hne_top : D.ddNodeDist c (D.arcOut a) ≠ ⊤ := by
        intro htop
        rw [htop, WithTop.top_add] at hv
        exact WithTop.top_ne_coe hv
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hsum : u + c a = v := by
        rw [← hu, ← WithTop.coe_add, WithTop.coe_inj] at hv
        exact hv
      have hain : D.arcIn a = n := D.mem_inArcs_iff.mp ha_mem
      have hlt : (D.layer (D.arcOut a)).val < m := by
        rw [← hm, ← hain]
        exact IsLayeredDD.layer_arcOut_lt_arcIn (D := D) a
      obtain ⟨q, hq_path, hq_cost⟩ := ih _ hlt (D.arcOut a) u rfl hu.symm
      refine ⟨q ++ [a], (D.isArcPath_concat_iff).mpr ⟨hq_path, hain⟩, ?_⟩
      simp [pathCost_append, hq_cost, hsum]

/-- **Exact attainment**: whenever `D.ddNodeDist c n` equals a finite real value `(v : WithTop ℝ)`,
there exists a directed path from `D.root` to `n` of cost exactly `v`. -/
theorem exists_isArcPath_of_ddNodeDist_eq_coe (c : A → ℝ) {n : N} {v : ℝ}
    (hv : D.ddNodeDist c n = (v : WithTop ℝ)) :
    ∃ p, D.IsArcPath D.root n p ∧ pathCost c p = v :=
  D.exists_isArcPath_of_ddNodeDist_eq_coe_aux c (D.layer n).val n v rfl hv

/-- Reachability characterization: `D.ddNodeDist c n = ⊤` if and only if no directed arc path
connects `D.root` to `n`. -/
theorem ddNodeDist_eq_top_iff (c : A → ℝ) {n : N} :
    D.ddNodeDist c n = ⊤ ↔ ¬ ∃ p, D.IsArcPath D.root n p := by
  refine ⟨fun htop ⟨p, hp⟩ ↦ ?_, fun hno ↦ ?_⟩
  · have hle := D.ddNodeDist_le_pathCost c hp
    rw [htop] at hle
    exact WithTop.coe_ne_top (top_le_iff.mp hle)
  · by_contra hne
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨p, hp, _⟩ := D.exists_isArcPath_of_ddNodeDist_eq_coe c hv.symm
    exact hno ⟨p, hp⟩

/-- Finite-distance characterization: `D.ddNodeDist c n ≠ ⊤` if and only if `n` is reachable from
`D.root` by a directed arc path. -/
theorem ddNodeDist_ne_top_iff (c : A → ℝ) {n : N} :
    D.ddNodeDist c n ≠ ⊤ ↔ ∃ p, D.IsArcPath D.root n p :=
  (D.ddNodeDist_eq_top_iff c).not.trans not_not

/-- Threshold equivalence at an arbitrary node `n`: `D.ddNodeDist c n ≤ T` if and only if there
exists a directed path from `D.root` to `n` of cost at most `T`. -/
theorem ddNodeDist_le_iff (c : A → ℝ) {n : N} {T : ℝ} :
    D.ddNodeDist c n ≤ (T : WithTop ℝ) ↔ ∃ p, D.IsArcPath D.root n p ∧ pathCost c p ≤ T := by
  refine ⟨fun hle ↦ ?_, fun ⟨p, hp, hcost⟩ ↦ ?_⟩
  · have hne : D.ddNodeDist c n ≠ ⊤ := fun htop ↦ by
      rw [htop] at hle
      exact WithTop.coe_ne_top (top_le_iff.mp hle)
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨p, hp, hcost⟩ := D.exists_isArcPath_of_ddNodeDist_eq_coe c hv.symm
    have hvle : v ≤ T := by
      rw [← hv, WithTop.coe_le_coe] at hle
      exact hle
    exact ⟨p, hp, hcost.symm ▸ hvle⟩
  · exact (D.ddNodeDist_le_pathCost c hp).trans (WithTop.coe_le_coe.mpr hcost)

/-- **DP Shortest-Path Threshold Theorem**: `D.ddNodeDist c D.terminal ≤ T` if and only if there
exists a root-to-terminal path of cost at most `T`. -/
theorem ddNodeDist_terminal_le_iff (c : A → ℝ) (T : ℝ) :
    D.ddNodeDist c D.terminal ≤ (T : WithTop ℝ) ↔
      ∃ p, D.IsRootTerminalPath p ∧ pathCost c p ≤ T :=
  D.ddNodeDist_le_iff c

/-- Unreachability at the terminal node: `D.ddNodeDist c D.terminal = ⊤` if and only if `D` has no
root-to-terminal paths. -/
theorem ddNodeDist_terminal_eq_top_iff (c : A → ℝ) :
    D.ddNodeDist c D.terminal = ⊤ ↔ ¬ ∃ p, D.IsRootTerminalPath p :=
  D.ddNodeDist_eq_top_iff c

/-- `D.ddNodeDist c n` is the greatest lower bound in `WithTop ℝ` of the path costs over all
directed paths from `D.root` to `n`. -/
theorem isGLB_ddNodeDist (c : A → ℝ) (n : N) :
    IsGLB ((fun p ↦ (pathCost c p : WithTop ℝ)) '' {p : List A | D.IsArcPath D.root n p})
      (D.ddNodeDist c n) := by
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact D.ddNodeDist_le_pathCost c hp
  · cases hdist : D.ddNodeDist c n with
    | top => exact le_top
    | coe v =>
      obtain ⟨p, hp, hcost⟩ := D.exists_isArcPath_of_ddNodeDist_eq_coe c hdist
      exact hcost ▸ hy ⟨p, hp, rfl⟩

/-- A directed path `p` from `D.root` to `n` attains `D.ddNodeDist c n` if and only if `p`
minimizes `pathCost c` over all directed paths from `D.root` to `n`. -/
theorem coe_pathCost_eq_ddNodeDist_iff_isMinOn (c : A → ℝ) {n : N} {p : List A}
    (hp : D.IsArcPath D.root n p) :
    (pathCost c p : WithTop ℝ) = D.ddNodeDist c n ↔
      IsMinOn (pathCost c) {q : List A | D.IsArcPath D.root n q} p := by
  rw [isMinOn_iff]
  refine ⟨fun heq q hq ↦ ?_, fun hmin ↦ ?_⟩
  · have hle := D.ddNodeDist_le_pathCost c hq
    rw [← heq, WithTop.coe_le_coe] at hle
    exact hle
  · refine le_antisymm ?_ (D.ddNodeDist_le_pathCost c hp)
    have hne : D.ddNodeDist c n ≠ ⊤ := (D.ddNodeDist_ne_top_iff c).mpr ⟨p, hp⟩
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨q, hq, hqcost⟩ := D.exists_isArcPath_of_ddNodeDist_eq_coe c hv.symm
    rw [← hv, WithTop.coe_le_coe, ← hqcost]
    exact hmin q hq

/-- A root-to-terminal path `p` attains `D.ddNodeDist c D.terminal` if and only if `p` minimizes
`pathCost c` over all root-to-terminal paths. -/
theorem coe_pathCost_eq_ddNodeDist_terminal_iff_isMinOn (c : A → ℝ) {p : List A}
    (hp : D.IsRootTerminalPath p) :
    (pathCost c p : WithTop ℝ) = D.ddNodeDist c D.terminal ↔
      IsMinOn (pathCost c) {q : List A | D.IsRootTerminalPath q} p :=
  D.coe_pathCost_eq_ddNodeDist_iff_isMinOn c hp

end NodeDist

/-! ### 5. Bridge to `Optimization.Bilevel.LayeredDAG` -/

section LayeredDAGBridge
variable {N A V : Type*} {k : ℕ}

/-- Directed arc type `D.Hom u v` from node `u` to node `v` in an `ArcLayeredDD`, bundling an
arc `a : A` with proofs `D.arcOut a = u` and `D.arcIn a = v`. -/
def Hom (D : ArcLayeredDD N A V k) (u v : N) : Type _ :=
  { a : A // D.arcOut a = u ∧ D.arcIn a = v }

/-- Definitional formula for `Optimization.DecisionDiagram.ArcLayeredDD.Hom`. -/
lemma hom_def (D : ArcLayeredDD N A V k) (u v : N) :
    D.Hom u v = { a : A // D.arcOut a = u ∧ D.arcIn a = v } := rfl

/-- Extensionality for `Optimization.DecisionDiagram.ArcLayeredDD.Hom`. -/
@[ext]
theorem Hom.ext {D : ArcLayeredDD N A V k} {u v : N} {e₁ e₂ : D.Hom u v} (h : e₁.val = e₂.val) :
    e₁ = e₂ := Subtype.ext h

/-- Decidable equality on `D.Hom u v` when `A` has decidable equality. -/
instance instDecidableEqHom (D : ArcLayeredDD N A V k) [DecidableEq A] (u v : N) :
    DecidableEq (D.Hom u v) :=
  inferInstanceAs (DecidableEq { a : A // D.arcOut a = u ∧ D.arcIn a = v })

/-- `D.Hom u v` is finite when `A` is a `Fintype` and `N` has decidable equality. -/
instance instFintypeHom (D : ArcLayeredDD N A V k) [Fintype A] [DecidableEq N] (u v : N) :
    Fintype (D.Hom u v) :=
  Subtype.fintype fun a : A ↦ D.arcOut a = u ∧ D.arcIn a = v

/-- `D.Hom u v` is finite whenever `A` is finite. -/
instance instFiniteHom (D : ArcLayeredDD N A V k) [Finite A] (u v : N) : Finite (D.Hom u v) :=
  Subtype.finite

/-- Bridge from a layered decision diagram `D` (`[IsLayeredDD D]`) to
`Optimization.Bilevel.LayeredDAG D.Hom`. -/
def toLayeredDAG (D : ArcLayeredDD N A V k) [IsLayeredDD D] :
    Optimization.Bilevel.LayeredDAG D.Hom where
  root := D.root
  sink := D.terminal
  layer n := (D.layer n).val
  layer_lt e := by
    have h := IsLayeredDD.layer_arcOut_lt_arcIn (D := D) e.val
    rwa [e.property.1, e.property.2] at h
  root_lt_sink := by simpa [D.layer_root, D.layer_terminal] using IsLayeredDD.pos_layers (D := D)

/-- The root of `D.toLayeredDAG` is `D.root`. -/
@[simp, grind =]
theorem toLayeredDAG_root (D : ArcLayeredDD N A V k) [IsLayeredDD D] :
    D.toLayeredDAG.root = D.root := rfl

/-- The sink of `D.toLayeredDAG` is `D.terminal`. -/
@[simp, grind =]
theorem toLayeredDAG_sink (D : ArcLayeredDD N A V k) [IsLayeredDD D] :
    D.toLayeredDAG.sink = D.terminal := rfl

/-- The layer function of `D.toLayeredDAG` is `(D.layer ·).val`. -/
@[simp, grind =]
theorem toLayeredDAG_layer (D : ArcLayeredDD N A V k) [IsLayeredDD D] (n : N) :
    D.toLayeredDAG.layer n = (D.layer n).val := rfl

end LayeredDAGBridge

end ArcLayeredDD

/-! ### 6. Exact discrete optimization representation -/

section ExactRepresentation
variable {N A V α : Type*} {k : ℕ}

/-- A decision diagram `D` with arc costs `c` *exactly represents* minimizing `f : α → ℝ` over
feasible set `X : Set α` via decoder `decode : List V → α` when every root-to-terminal path
decodes into `X` with matching cost and every point `x ∈ X` is realized by at least one
root-to-terminal path. -/
structure IsExactDDFor (D : ArcLayeredDD N A V k) (c : A → ℝ) (X : Set α)
    (decode : List V → α) (f : α → ℝ) : Prop where
  /-- Every root-to-terminal path decodes into `X` with `pathCost c p = f (decode (D.pathVals p))`.
-/
  paths_mem : ∀ p, D.IsRootTerminalPath p →
    decode (D.pathVals p) ∈ X ∧ pathCost c p = f (decode (D.pathVals p))
  /-- Every feasible solution `x ∈ X` is decoded from at least one root-to-terminal path. -/
  mem_exists_path : ∀ x ∈ X, ∃ p, D.IsRootTerminalPath p ∧ decode (D.pathVals p) = x

/-- Characterization of `Optimization.DecisionDiagram.IsExactDDFor`. -/
@[simp, grind =]
theorem isExactDDFor_iff {D : ArcLayeredDD N A V k} {c : A → ℝ} {X : Set α}
    {decode : List V → α} {f : α → ℝ} :
    IsExactDDFor D c X decode f ↔
      (∀ p, D.IsRootTerminalPath p →
        decode (D.pathVals p) ∈ X ∧ pathCost c p = f (decode (D.pathVals p))) ∧
      (∀ x ∈ X, ∃ p, D.IsRootTerminalPath p ∧ decode (D.pathVals p) = x) :=
  ⟨fun h ↦ ⟨h.paths_mem, h.mem_exists_path⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsExactDDFor
variable {D : ArcLayeredDD N A V k} {c : A → ℝ} {X : Set α} {decode : List V → α}
  {f : α → ℝ}

/-- Minimizer transfer: a root-to-terminal path `p` minimizes `pathCost c` over root-to-terminal
paths if and only if its decoded point minimizes `f` over `X`. -/
theorem isMinOn_decode_iff (hD : IsExactDDFor D c X decode f) {p : List A}
    (hp : D.IsRootTerminalPath p) :
    IsMinOn f X (decode (D.pathVals p)) ↔
      IsMinOn (pathCost c) {q : List A | D.IsRootTerminalPath q} p := by
  have hp_info := hD.paths_mem p hp
  simp only [isMinOn_iff, Set.mem_ofPred_eq]
  refine ⟨fun hmin q hq ↦ ?_, fun hmin x hx ↦ ?_⟩
  · have hq_info := hD.paths_mem q hq
    rw [hp_info.2, hq_info.2]
    exact hmin _ hq_info.1
  · obtain ⟨q, hq, hdec⟩ := hD.mem_exists_path x hx
    have hq_info := hD.paths_mem q hq
    rw [← hp_info.2, ← hdec, ← hq_info.2]
    exact hmin q hq

/-- If a layered decision diagram has finitely many arcs and exactly represents `(X, f)`, then
`X` is finite. -/
theorem finite [Finite A] [IsLayeredDD D] (hD : IsExactDDFor D c X decode f) : X.Finite :=
  (D.finite_isRootTerminalPath.image fun p ↦ decode (D.pathVals p)).subset fun x hx ↦
    let ⟨p, hp, hpx⟩ := hD.mem_exists_path x hx
    ⟨p, hp, hpx⟩

/-- When the decoder `decode` is injective on a layered decision diagram exact for `X`,
`fun p ↦ decode (D.pathVals p.1)` induces a bijection between root-to-terminal paths and `X`. -/
noncomputable def pathEquivOfInjective [IsLayeredDD D] (hD : IsExactDDFor D c X decode f)
    (hdec : Function.Injective decode) :
    {p : List A // D.IsRootTerminalPath p} ≃ X :=
  Equiv.ofBijective
    (fun p ↦ ⟨decode (D.pathVals p.val), (hD.paths_mem p.val p.property).1⟩)
    ⟨fun p₁ p₂ h ↦ Subtype.ext <|
        D.eq_of_isRootTerminalPath_of_pathVals_eq p₁.property p₂.property <|
        hdec (congrArg Subtype.val h),
      fun ⟨x, hx⟩ ↦ let ⟨p, hp, hpx⟩ := hD.mem_exists_path x hx
        ⟨⟨p, hp⟩, Subtype.ext hpx⟩⟩

/-- Forward evaluation of
`Optimization.DecisionDiagram.IsExactDDFor.pathEquivOfInjective`. -/
@[simp]
theorem pathEquivOfInjective_apply [IsLayeredDD D] (hD : IsExactDDFor D c X decode f)
    (hdec : Function.Injective decode) (p : {p : List A // D.IsRootTerminalPath p}) :
    (hD.pathEquivOfInjective hdec p).val = decode (D.pathVals p.val) :=
  rfl

/-- When `decode = id`, `D.pathVals` gives a bijection between root-to-terminal paths in a layered
exact decision diagram and the feasible set `X`. -/
noncomputable def pathEquiv [IsLayeredDD D] {X : Set (List V)} {f : List V → ℝ}
    (hD : IsExactDDFor D c X id f) :
    {p : List A // D.IsRootTerminalPath p} ≃ X :=
  hD.pathEquivOfInjective Function.injective_id

/-- Forward evaluation of `Optimization.DecisionDiagram.IsExactDDFor.pathEquiv`. -/
@[simp]
theorem pathEquiv_apply [IsLayeredDD D] {X : Set (List V)} {f : List V → ℝ}
    (hD : IsExactDDFor D c X id f) (p : {p : List A // D.IsRootTerminalPath p}) :
    (hD.pathEquiv p).val = D.pathVals p.val :=
  rfl

section Layered
variable [Fintype A] [IsLayeredDD D]

/-- Exact optimization threshold equivalence: `D.ddNodeDist c D.terminal ≤ T` if and only if
some feasible point `x ∈ X` satisfies `f x ≤ T`. -/
theorem ddNodeDist_terminal_le_iff (hD : IsExactDDFor D c X decode f) (T : ℝ) :
    D.ddNodeDist c D.terminal ≤ (T : WithTop ℝ) ↔ ∃ x ∈ X, f x ≤ T := by
  rw [D.ddNodeDist_terminal_le_iff c T]
  refine ⟨fun ⟨p, hp, hcost⟩ ↦ ?_, fun ⟨x, hx, hfx⟩ ↦ ?_⟩
  · have hinfo := hD.paths_mem p hp
    exact ⟨decode (D.pathVals p), hinfo.1, hinfo.2 ▸ hcost⟩
  · obtain ⟨p, hp, hdec⟩ := hD.mem_exists_path x hx
    have hinfo := hD.paths_mem p hp
    exact ⟨p, hp, by rw [hinfo.2, hdec]; exact hfx⟩

/-- Feasibility characterization: `D.ddNodeDist c D.terminal = ⊤` if and only if `X = ∅`. -/
theorem ddNodeDist_terminal_eq_top_iff (hD : IsExactDDFor D c X decode f) :
    D.ddNodeDist c D.terminal = ⊤ ↔ X = ∅ := by
  rw [D.ddNodeDist_terminal_eq_top_iff c, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hno x hx ↦ ?_, fun hemp ⟨p, hp⟩ ↦ ?_⟩
  · obtain ⟨p, hp, _⟩ := hD.mem_exists_path x hx
    exact hno ⟨p, hp⟩
  · exact hemp _ (hD.paths_mem p hp).1

/-- `D.ddNodeDist c D.terminal` lower-bounds `f x` for every feasible solution `x ∈ X`. -/
theorem ddNodeDist_terminal_le_f (hD : IsExactDDFor D c X decode f) {x : α} (hx : x ∈ X) :
    D.ddNodeDist c D.terminal ≤ (f x : WithTop ℝ) :=
  (hD.ddNodeDist_terminal_le_iff (f x)).mpr ⟨x, hx, le_rfl⟩

/-- A feasible point `x ∈ X` realizes `D.ddNodeDist c D.terminal` if and only if `x` minimizes
`f` over `X`. -/
theorem coe_f_eq_ddNodeDist_iff_isMinOn (hD : IsExactDDFor D c X decode f) {x : α} (hx : x ∈ X) :
    (f x : WithTop ℝ) = D.ddNodeDist c D.terminal ↔ IsMinOn f X x := by
  obtain ⟨p, hp, hdec⟩ := hD.mem_exists_path x hx
  have hinfo := hD.paths_mem p hp
  have hcost : f x = pathCost c p := by rw [← hdec, hinfo.2]
  rw [hcost, D.coe_pathCost_eq_ddNodeDist_terminal_iff_isMinOn c hp, ← hdec,
    ← hD.isMinOn_decode_iff hp]

/-- `D.ddNodeDist c D.terminal` is the greatest lower bound in `WithTop ℝ` of `(f x : WithTop ℝ)`
over `x ∈ X`. -/
theorem isGLB_ddNodeDist_terminal (hD : IsExactDDFor D c X decode f) :
    IsGLB ((fun x ↦ (f x : WithTop ℝ)) '' X) (D.ddNodeDist c D.terminal) := by
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hD.ddNodeDist_terminal_le_f hx
  · cases hdist : D.ddNodeDist c D.terminal with
    | top => exact le_top
    | coe v =>
      obtain ⟨p, hp, hcost⟩ := D.exists_isArcPath_of_ddNodeDist_eq_coe c hdist
      have hinfo := hD.paths_mem p hp
      exact hcost ▸ hinfo.2 ▸ hy ⟨decode (D.pathVals p), hinfo.1, rfl⟩

/-- When `X` is nonempty, `D.ddNodeDist c D.terminal` is finite and attained by a global
minimizer `x ∈ X` of `f`. -/
theorem exists_isMinOn_of_nonempty (hD : IsExactDDFor D c X decode f) (hX : X.Nonempty) :
    ∃ x ∈ X, (f x : WithTop ℝ) = D.ddNodeDist c D.terminal ∧ IsMinOn f X x := by
  have hne : D.ddNodeDist c D.terminal ≠ ⊤ := by
    rw [ne_eq, hD.ddNodeDist_terminal_eq_top_iff]
    exact hX.ne_empty
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hne
  obtain ⟨p, hp, hcost⟩ := D.exists_isArcPath_of_ddNodeDist_eq_coe c hv.symm
  have hinfo := hD.paths_mem p hp
  have heq : (f (decode (D.pathVals p)) : WithTop ℝ) = D.ddNodeDist c D.terminal := by
    rw [← hinfo.2, hcost, hv]
  exact ⟨decode (D.pathVals p), hinfo.1, heq,
    (hD.coe_f_eq_ddNodeDist_iff_isMinOn hinfo.1).mp heq⟩

end Layered
end IsExactDDFor
end ExactRepresentation

/-! ### 7. Bridge from `Optimization.DecisionDiagram.MDD` to `ArcLayeredDD` -/

namespace MDD

section ArcLayeredBridge
variable {n : ℕ} {L K : Type*}

/-- Bundled arc type of a multivalued decision diagram `M`, pairing a layer transition step
`i : Fin n` with an arc `a ∈ M.arcs i`. -/
def Arc (M : MDD n L K) : Type _ :=
  { ia : Fin n × MDArc L K // ia.2 ∈ M.arcs ia.1 }

/-- Definitional formula for `Optimization.DecisionDiagram.MDD.Arc`. -/
lemma arc_def (M : MDD n L K) :
    M.Arc = { ia : Fin n × MDArc L K // ia.2 ∈ M.arcs ia.1 } :=
  rfl

/-- `M.Arc` has decidable equality when `L` and `K` have decidable equality. -/
instance instDecidableEqArc (M : MDD n L K) [DecidableEq L] [DecidableEq K] :
    DecidableEq M.Arc :=
  inferInstanceAs (DecidableEq { ia : Fin n × MDArc L K // ia.2 ∈ M.arcs ia.1 })

/-- `M.Arc` is finite for arbitrary label and weight types `L` and `K`. -/
instance instFintypeArc (M : MDD n L K) : Fintype M.Arc :=
  Fintype.ofEquiv (Σ i : Fin n, M.arcs i)
    { toFun := fun p ↦ ⟨(p.1, p.2.val), p.2.property⟩
      invFun := fun a ↦ ⟨a.val.1, a.val.2, a.property⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

/-- View a multivalued decision diagram `M : MDD n L K` as an `ArcLayeredDD` with vertex type
`M.Vertex`, arc type `M.Arc`, and decision-label type `L`. -/
def toArcLayeredDD (M : MDD n L K) : ArcLayeredDD M.Vertex M.Arc L n where
  layer v := v.val.1
  root := M.rootNode
  terminal := M.termNode
  arcOut a := ⟨(a.val.1.castSucc, a.val.2.src), M.arc_src_mem_vertexFinset a.property⟩
  arcIn a := ⟨(a.val.1.succ, a.val.2.dst), M.arc_dst_mem_vertexFinset a.property⟩
  arcVal a := a.val.2.label

/-- The layer assignment of `M.toArcLayeredDD` returns the layer index `v.1.1`. -/
@[simp, grind =]
theorem toArcLayeredDD_layer (M : MDD n L K) (v : M.Vertex) :
    M.toArcLayeredDD.layer v = v.val.1 := rfl

/-- The root node of `M.toArcLayeredDD` is `M.rootNode`. -/
@[simp, grind =]
theorem toArcLayeredDD_root (M : MDD n L K) : M.toArcLayeredDD.root = M.rootNode := rfl

/-- The terminal node of `M.toArcLayeredDD` is `M.termNode`. -/
@[simp, grind =]
theorem toArcLayeredDD_terminal (M : MDD n L K) : M.toArcLayeredDD.terminal = M.termNode := rfl

/-- The source node of an arc `a : M.Arc` in `M.toArcLayeredDD`. -/
@[simp, grind =]
theorem toArcLayeredDD_arcOut (M : MDD n L K) (a : M.Arc) :
    M.toArcLayeredDD.arcOut a =
      ⟨(a.val.1.castSucc, a.val.2.src), M.arc_src_mem_vertexFinset a.property⟩ :=
  rfl

/-- The target node of an arc `a : M.Arc` in `M.toArcLayeredDD`. -/
@[simp, grind =]
theorem toArcLayeredDD_arcIn (M : MDD n L K) (a : M.Arc) :
    M.toArcLayeredDD.arcIn a =
      ⟨(a.val.1.succ, a.val.2.dst), M.arc_dst_mem_vertexFinset a.property⟩ :=
  rfl

/-- The decision label of an arc `a : M.Arc` in `M.toArcLayeredDD`. -/
@[simp, grind =]
theorem toArcLayeredDD_arcVal (M : MDD n L K) (a : M.Arc) :
    M.toArcLayeredDD.arcVal a = a.val.2.label := rfl

private lemma vertex_snd_mem_nodes_of_isWellFormed {M : MDD n L K} (hWF : M.IsWellFormed)
    (v : M.Vertex) : v.val.2 ∈ M.nodes v.val.1 := by
  classical
  obtain ⟨⟨k, u⟩, hv⟩ := v
  rw [vertexFinset_def] at hv
  rcases Finset.mem_insert.mp hv with hv | hv
  · rcases Prod.ext_iff.mp hv with ⟨rfl, rfl⟩
    exact hWF.root_mem
  · rcases Finset.mem_insert.mp hv with hv | hv
    · rcases Prod.ext_iff.mp hv with ⟨rfl, rfl⟩
      exact hWF.terminal_mem
    · rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hi
        rcases Prod.ext_iff.mp hweq with ⟨rfl, rfl⟩
        exact hw
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
        rcases Finset.mem_union.mp hi with hi | hi <;>
          obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hi <;>
          rcases Prod.ext_iff.mp haeq with ⟨rfl, rfl⟩
        · exact hWF.src_mem ha
        · exact hWF.dst_mem ha

/-- Every full, outgoing-label-deterministic `MDD` with positive horizon `0 < n` defines a
uniformly layered `ArcLayeredDD` via `MDD.toArcLayeredDD`. -/
theorem isUniformLayeredDD_toArcLayeredDD (M : MDD n L K) (hn : 0 < n) (hFull : M.IsFull)
    (hdet : ∀ (i : Fin n) {a b : MDArc L K}, a ∈ M.arcs i → b ∈ M.arcs i →
      a.src = b.src → a.label = b.label → a = b) :
    IsUniformLayeredDD M.toArcLayeredDD where
  pos_layers := hn
  layer_root := by simp [hFull.rootLayer_eq]
  layer_terminal := by simp [hFull.termLayer_eq, Fin.last]
  eq_root_of_layer_zero v hv := by
    have hv0 : v.val.1 = 0 := hv
    have hmem : v.val.2 ∈ M.nodes 0 := by
      rw [← hv0]; exact vertex_snd_mem_nodes_of_isWellFormed hFull.isWellFormed v
    rw [← hFull.rootLayer_eq, hFull.isWellFormed.2.1, Finset.mem_singleton] at hmem
    exact Subtype.ext (Prod.ext (by simpa [hFull.rootLayer_eq] using hv0) (by simpa using hmem))
  eq_terminal_of_layer_last v hv := by
    have hvlast : v.val.1 = Fin.last n := hv
    have hterm : M.termLayer = Fin.last n := hFull.termLayer_eq
    have hmem : v.val.2 ∈ M.nodes (Fin.last n) := by
      rw [← hvlast]; exact vertex_snd_mem_nodes_of_isWellFormed hFull.isWellFormed v
    rw [← hterm, hFull.isWellFormed.2.2.1, Finset.mem_singleton] at hmem
    exact Subtype.ext (Prod.ext (by simpa [hterm] using hvlast) (by simpa using hmem))
  layer_arcOut_lt_arcIn a := Fin.castSucc_lt_succ
  arc_ext_val {a b} hout hval := by
    rcases a with ⟨⟨i, a⟩, ha⟩
    rcases b with ⟨⟨j, b⟩, hb⟩
    change (⟨(i.castSucc, a.src), _⟩ : M.Vertex) = ⟨(j.castSucc, b.src), _⟩ at hout
    have hout1 : (i.castSucc, a.src) = (j.castSucc, b.src) := congrArg Subtype.val hout
    have hij : i = j := by simpa using congrArg Prod.fst hout1
    subst hij
    have hab : a = b := hdet i ha hb (congrArg Prod.snd hout1) hval
    subst hab; rfl
  layer_arcIn_eq_succ a := by dsimp [toArcLayeredDD]

end ArcLayeredBridge

end MDD

/-! ### 8. Non-vacuity benchmark: 2-layer 4-node diamond -/

section DiamondBenchmark

/-- Concrete 2-layer 4-node diamond decision diagram on `Fin 4` nodes and `Fin 4` `Bool`-labeled
arcs: `0 → 1` (`false`), `0 → 2` (`true`), `1 → 3` (`false`), and `2 → 3` (`true`). -/
def diamondDD : ArcLayeredDD (Fin 4) (Fin 4) Bool 2 where
  layer n := if n = 0 then 0 else if n = 3 then 2 else 1
  root := 0
  terminal := 3
  arcOut a := if a = 0 ∨ a = 1 then 0 else if a = 2 then 1 else 2
  arcIn a := if a = 0 then 1 else if a = 1 then 2 else 3
  arcVal a := a == 1 || a == 3

/-- Definitional formula for `Optimization.DecisionDiagram.diamondDD`. -/
lemma diamondDD_def :
    diamondDD =
      ⟨fun n : Fin 4 ↦ if n = 0 then 0 else if n = 3 then 2 else 1, 0, 3,
       fun a : Fin 4 ↦ if a = 0 ∨ a = 1 then 0 else if a = 2 then 1 else 2,
       fun a : Fin 4 ↦ if a = 0 then 1 else if a = 1 then 2 else 3,
       fun a : Fin 4 ↦ a == 1 || a == 3⟩ :=
  rfl

/-- `Optimization.DecisionDiagram.diamondDD` is a uniformly layered 2-layer decision diagram. -/
instance instIsUniformLayeredDDDiamondDD : IsUniformLayeredDD diamondDD where
  pos_layers := by decide
  layer_root := by decide
  layer_terminal := by decide
  eq_root_of_layer_zero := by decide
  eq_terminal_of_layer_last := by decide
  layer_arcOut_lt_arcIn := by decide
  arc_ext_val := by decide
  layer_arcIn_eq_succ := by decide

/-- Concrete unequal arc costs on `Optimization.DecisionDiagram.diamondDD`: `[0, 2]` has cost
`2 + 5 = 7`, while `[1, 3]` has cost `4 + 1 = 5`, demonstrating non-greedy shortest-path selection
at layer `2`. -/
def diamondCost (a : Fin 4) : ℝ :=
  if a = 0 then 2 else if a = 1 then 4 else if a = 2 then 5 else 1

/-- Pointwise evaluation of `Optimization.DecisionDiagram.diamondCost`. -/
@[simp, grind =]
theorem diamondCost_apply (a : Fin 4) :
    diamondCost a = if a = 0 then 2 else if a = 1 then 4 else if a = 2 then 5 else 1 :=
  rfl

private lemma diamondDD_inArcs_1 : diamondDD.inArcs 1 = {0} := by
  ext a
  simp only [ArcLayeredDD.mem_inArcs_iff, Finset.mem_singleton]
  fin_cases a <;> decide

private lemma diamondDD_inArcs_2 : diamondDD.inArcs 2 = {1} := by
  ext a
  simp only [ArcLayeredDD.mem_inArcs_iff, Finset.mem_singleton]
  fin_cases a <;> decide

private lemma diamondDD_inArcs_3 : diamondDD.inArcs 3 = {2, 3} := by
  ext a
  simp only [ArcLayeredDD.mem_inArcs_iff, Finset.mem_insert, Finset.mem_singleton]
  fin_cases a <;> decide

private lemma diamondDD_ddNodeDist_1 :
    diamondDD.ddNodeDist diamondCost 1 = ((2 : ℝ) : WithTop ℝ) := by
  rw [diamondDD.ddNodeDist_of_ne_root diamondCost (by decide), diamondDD_inArcs_1,
    Finset.inf_singleton]
  change diamondDD.ddNodeDist diamondCost 0 + ((2 : ℝ) : WithTop ℝ) = _
  rw [show (0 : Fin 4) = diamondDD.root from rfl, diamondDD.ddNodeDist_root, WithTop.coe_zero,
    zero_add]

private lemma diamondDD_ddNodeDist_2 :
    diamondDD.ddNodeDist diamondCost 2 = ((4 : ℝ) : WithTop ℝ) := by
  rw [diamondDD.ddNodeDist_of_ne_root diamondCost (by decide), diamondDD_inArcs_2,
    Finset.inf_singleton]
  change diamondDD.ddNodeDist diamondCost 0 + ((4 : ℝ) : WithTop ℝ) = _
  rw [show (0 : Fin 4) = diamondDD.root from rfl, diamondDD.ddNodeDist_root, WithTop.coe_zero,
    zero_add]

private lemma diamondDD_ddNodeDist_3 :
    diamondDD.ddNodeDist diamondCost 3 = ((5 : ℝ) : WithTop ℝ) := by
  rw [diamondDD.ddNodeDist_of_ne_root diamondCost (by decide), diamondDD_inArcs_3,
    Finset.inf_insert, Finset.inf_singleton]
  have ha2 : diamondDD.arcOut 2 = 1 := rfl
  have ha3 : diamondDD.arcOut 3 = 2 := rfl
  have hc2 : diamondCost 2 = 5 := by simp
  have hc3 : diamondCost 3 = 1 := by simp
  rw [ha2, ha3, diamondDD_ddNodeDist_1, diamondDD_ddNodeDist_2, hc2, hc3,
    ← WithTop.coe_add, ← WithTop.coe_add,
    show (2 : ℝ) + 5 = 7 by norm_num, show (4 : ℝ) + 1 = 5 by norm_num]
  exact inf_eq_right.mpr (WithTop.coe_le_coe.mpr (by norm_num))

/-- Exact shortest-path node distances across all four nodes of
`Optimization.DecisionDiagram.diamondDD` under `Optimization.DecisionDiagram.diamondCost`. -/
theorem diamondDD_ddNodeDist_nodes :
    diamondDD.ddNodeDist diamondCost 0 = ((0 : ℝ) : WithTop ℝ) ∧
      diamondDD.ddNodeDist diamondCost 1 = ((2 : ℝ) : WithTop ℝ) ∧
      diamondDD.ddNodeDist diamondCost 2 = ((4 : ℝ) : WithTop ℝ) ∧
      diamondDD.ddNodeDist diamondCost 3 = ((5 : ℝ) : WithTop ℝ) :=
  ⟨diamondDD.ddNodeDist_root diamondCost, diamondDD_ddNodeDist_1,
    diamondDD_ddNodeDist_2, diamondDD_ddNodeDist_3⟩

private lemma diamondDD_paths_eq {p : List (Fin 4)}
    (hp : diamondDD.IsRootTerminalPath p) : p = [0, 2] ∨ p = [1, 3] := by
  have hlen : p.length = 2 := diamondDD.length_eq_of_isRootTerminalPath hp
  rcases p with _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · rw [ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_cons_iff,
      ArcLayeredDD.isArcPath_singleton_iff] at hp
    rcases hp with ⟨hout1, hout2, _⟩
    fin_cases a₁ <;> fin_cases a₂
    all_goals
      try exact absurd hout1 (by decide)
      try exact absurd hout2 (by decide)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp at hlen

/-- Concrete non-vacuity and exact-representation witness on
`Optimization.DecisionDiagram.diamondDD`: both `[0, 2]` (cost `7`) and `[1, 3]` (cost `5`) are
root-to-terminal paths, `[1, 3]` uniquely achieves the terminal DP shortest-path value `5`, and
`diamondDD` exactly represents minimizing `fun x : Bool × Bool ↦ if x.1 then 5 else 7` over the
diagonal `{x : Bool × Bool | x.1 = x.2}`. -/
theorem diamondDD_shortestPath_witness :
    diamondDD.IsRootTerminalPath [0, 2] ∧
      diamondDD.IsRootTerminalPath [1, 3] ∧
      pathCost diamondCost [0, 2] = 7 ∧
      pathCost diamondCost [1, 3] = 5 ∧
      (pathCost diamondCost [1, 3] : WithTop ℝ) = diamondDD.ddNodeDist diamondCost 3 ∧
      IsMinOn (pathCost diamondCost) {q | diamondDD.IsRootTerminalPath q} [1, 3] ∧
      (∀ q, diamondDD.IsRootTerminalPath q →
        IsMinOn (pathCost diamondCost) {p | diamondDD.IsRootTerminalPath p} q → q = [1, 3]) ∧
      IsExactDDFor diamondDD diamondCost {x : Bool × Bool | x.1 = x.2}
        (fun vs ↦ match vs with | [b₁, b₂] => (b₁, b₂) | _ => (false, false))
        (fun x ↦ if x.1 then 5 else 7) := by
  have hp02 : diamondDD.IsRootTerminalPath [0, 2] := by
    simp [ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_cons_iff, diamondDD_def]
  have hp13 : diamondDD.IsRootTerminalPath [1, 3] := by
    simp [ArcLayeredDD.isRootTerminalPath_iff, ArcLayeredDD.isArcPath_cons_iff, diamondDD_def]
  have hc02 : pathCost diamondCost [0, 2] = 7 := by simp; norm_num
  have hc13 : pathCost diamondCost [1, 3] = 5 := by simp; norm_num
  have heq : (pathCost diamondCost [1, 3] : WithTop ℝ) = diamondDD.ddNodeDist diamondCost 3 := by
    rw [hc13, diamondDD_ddNodeDist_3]
  have hmin : IsMinOn (pathCost diamondCost) {q | diamondDD.IsRootTerminalPath q} [1, 3] :=
    (diamondDD.coe_pathCost_eq_ddNodeDist_terminal_iff_isMinOn diamondCost hp13).mp heq
  refine ⟨hp02, hp13, hc02, hc13, heq, hmin, fun q hq hqmin ↦ ?_, ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩⟩
  · rcases diamondDD_paths_eq hq with rfl | rfl
    · have hle : pathCost diamondCost [0, 2] ≤ pathCost diamondCost [1, 3] := hqmin hp13
      linarith
    · rfl
  · rcases diamondDD_paths_eq hp with rfl | rfl
    · exact ⟨by simp [diamondDD_def], by simp [diamondDD_def]; norm_num⟩
    · exact ⟨by simp [diamondDD_def], by simp [diamondDD_def]; norm_num⟩
  · rcases x with ⟨b₁, b₂⟩
    have hbb : b₁ = b₂ := hx
    subst hbb
    cases b₁
    · exact ⟨[0, 2], hp02, by simp [diamondDD_def]⟩
    · exact ⟨[1, 3], hp13, by simp [diamondDD_def]⟩

end DiamondBenchmark

end Optimization.DecisionDiagram
