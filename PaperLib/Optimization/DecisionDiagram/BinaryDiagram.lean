module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Quotient

import Mathlib.Tactic.FinCases

/-!
# Layered Binary Decision Diagrams and Bottom-Up Reduction

Combinatorial and polyhedral foundations for layered binary decision diagrams over `{0, 1}^n ⊆ ℝ^n`:
finite layered directed acyclic multigraphs with singleton root and terminal layers, zero- and
one-labeled stage arcs, layer and diagram widths, root-to-terminal directed paths and their binary
solution encodings, exact, restricted, and relaxed set representations with convex-hull sandwich
bounds, and stagewise/iterated bottom-up node reduction preserving the encoded solution set without
increasing layer widths.

## Main declarations

- **Core diagram, nodes, arcs, and widths**:
  `Optimization.DecisionDiagram`, `Optimization.DecisionDiagram.root`,
  `Optimization.DecisionDiagram.terminal`, `Optimization.DecisionDiagram.Node`,
  `Optimization.DecisionDiagram.rootNode`, `Optimization.DecisionDiagram.terminalNode`,
  `Optimization.DecisionDiagram.rootNode_ne_terminalNode`, `Optimization.DecisionDiagram.Arc`,
  `Optimization.DecisionDiagram.arcSrc`, `Optimization.DecisionDiagram.arcDst`,
  `Optimization.DecisionDiagram.arcSrc_ne_arcDst`, `Optimization.DecisionDiagram.zeroArcs`,
  `Optimization.DecisionDiagram.oneArcs`, `Optimization.DecisionDiagram.disjoint_zeroArcs_oneArcs`,
  `Optimization.DecisionDiagram.zeroArcs_union_oneArcs`, `Optimization.DecisionDiagram.layerWidth`,
  `Optimization.DecisionDiagram.width`, `Optimization.DecisionDiagram.layerWidth_le_width`,
  `Optimization.DecisionDiagram.width_le_iff`.
- **Paths, binary encoding, solution sets, and polyhedral sandwich bounds**:
  `Optimization.DecisionDiagram.Path`, `Optimization.DecisionDiagram.Path.toBinaryVec`,
  `Optimization.DecisionDiagram.solutionSet`, `Optimization.DecisionDiagram.IsExactFor`,
  `Optimization.DecisionDiagram.IsRestrictedFor`, `Optimization.DecisionDiagram.IsRelaxedFor`,
  `Optimization.DecisionDiagram.isBinaryVec_toBinaryVec`,
  `Optimization.DecisionDiagram.isBinaryVec_of_mem_solutionSet`,
  `Optimization.DecisionDiagram.isUnitIntervalVec_of_mem_solutionSet`,
  `Optimization.DecisionDiagram.finite_solutionSet`,
  `Optimization.DecisionDiagram.isExactFor_iff_isRestrictedFor_and_isRelaxedFor`,
  `Optimization.DecisionDiagram.convexHull_solutionSet_subset_of_isRestrictedFor`,
  `Optimization.DecisionDiagram.convexHull_subset_convexHull_solutionSet_of_isRelaxedFor`,
  `Optimization.DecisionDiagram.convexHull_solutionSet_eq_of_isExactFor`.
- **Bottom-up node reduction and benchmark witness**:
  `Optimization.DecisionDiagram.outgoingSig`, `Optimization.DecisionDiagram.sigSetoid`,
  `Optimization.DecisionDiagram.SigQuot`, `Optimization.DecisionDiagram.reduceLayer`,
  `Optimization.DecisionDiagram.reduce`, `Optimization.DecisionDiagram.solutionSet_reduceLayer`,
  `Optimization.DecisionDiagram.layerWidth_reduceLayer_le`,
  `Optimization.DecisionDiagram.solutionSet_reduce`,
  `Optimization.DecisionDiagram.layerWidth_reduce_le`,
  `Optimization.DecisionDiagram.width_reduce_le`,
  `Optimization.DecisionDiagram.unreducedTwinBDD`,
  `Optimization.DecisionDiagram.layerWidth_reduce_unreducedTwinBDD_lt`.

## References

* Merve Bodur, Timothy C. Y. Chan, Ian Yihang Zhu, *Network Flow Models for Robust Binary
  Optimization with Selective Adaptability*, arXiv:2403.19471 (2024) (source licensed under CC
  BY 4.0).
-/

universe u

@[expose] public section

namespace Optimization

/-- A layered binary decision diagram of depth `n`, consisting of `n + 1` nonempty finite node
layers `Layer 0, ..., Layer n` with singleton root layer `Layer 0` and singleton terminal layer
`Layer (Fin.last n)`, together with finite stagewise arc sets `ArcAt i` (`i : Fin n`) from
`Layer i.castSucc` to `Layer i.succ` carrying binary labels in `Bool` (`false` for `0`, `true`
for `1`). -/
structure DecisionDiagram (n : ℕ) : Type (u + 1) where
  /-- Finite node type at each layer `k : Fin (n + 1)`. -/
  Layer : Fin (n + 1) → Type u
  /-- Finite enumeration of each layer. -/
  fintypeLayer : ∀ k, Fintype (Layer k)
  /-- Decidable equality on each layer. -/
  decidableEqLayer : ∀ k, DecidableEq (Layer k)
  /-- Witness that every layer `k` is nonempty. -/
  layerWitness : ∀ k, Layer k
  /-- Singleton structure on root layer `0`. -/
  uniqueRoot : Unique (Layer 0)
  /-- Singleton structure on terminal layer `Fin.last n`. -/
  uniqueTerminal : Unique (Layer (Fin.last n))
  /-- Finite arc index type from layer `i.castSucc` to layer `i.succ`. -/
  ArcAt : Fin n → Type u
  /-- Finite enumeration of arcs in each layer. -/
  fintypeArcAt : ∀ i, Fintype (ArcAt i)
  /-- Decidable equality on arcs in each layer. -/
  decidableEqArcAt : ∀ i, DecidableEq (ArcAt i)
  /-- Source node of an arc in layer `i`. -/
  src : ∀ {i : Fin n}, ArcAt i → Layer i.castSucc
  /-- Destination node of an arc in layer `i`. -/
  dst : ∀ {i : Fin n}, ArcAt i → Layer i.succ
  /-- Binary zero-one label (`false` for `0`, `true` for `1`) of an arc in layer `i`. -/
  arcLabel : ∀ {i : Fin n}, ArcAt i → Bool

attribute [instance]
  DecisionDiagram.fintypeLayer
  DecisionDiagram.decidableEqLayer
  DecisionDiagram.uniqueRoot
  DecisionDiagram.uniqueTerminal
  DecisionDiagram.fintypeArcAt
  DecisionDiagram.decidableEqArcAt

namespace DecisionDiagram

/-! ### Nodes, arcs, zero/one arc partitions, and diagram widths -/

section NodesArcsAndWidths
variable {n : ℕ}

/-- Every layer `k` of a decision diagram is inhabited via `layerWitness`. -/
instance (priority := low) instInhabitedLayer (D : DecisionDiagram n) (k : Fin (n + 1)) :
    Inhabited (D.Layer k) := ⟨D.layerWitness k⟩

/-- Every layer `k` of a decision diagram is nonempty via `layerWitness`. -/
instance instNonemptyLayer (D : DecisionDiagram n) (k : Fin (n + 1)) :
    Nonempty (D.Layer k) := ⟨D.layerWitness k⟩

/-- Distinguished root node in singleton layer `0`. -/
def root (D : DecisionDiagram n) : D.Layer 0 := D.uniqueRoot.default

lemma root_def (D : DecisionDiagram n) : D.root = D.uniqueRoot.default := rfl

/-- Every node in layer `0` equals `D.root`. -/
theorem eq_root (D : DecisionDiagram n) (u : D.Layer 0) : u = D.root := Subsingleton.elim u D.root

/-- Distinguished terminal node in singleton layer `Fin.last n`. -/
def terminal (D : DecisionDiagram n) : D.Layer (Fin.last n) := D.uniqueTerminal.default

lemma terminal_def (D : DecisionDiagram n) : D.terminal = D.uniqueTerminal.default := rfl

/-- Every node in terminal layer `Fin.last n` equals `D.terminal`. -/
theorem eq_terminal (D : DecisionDiagram n) (u : D.Layer (Fin.last n)) : u = D.terminal :=
  Subsingleton.elim u D.terminal

/-- Total node type `Σ k : Fin (n + 1), D.Layer k` of a decision diagram `D`. -/
def Node (D : DecisionDiagram.{u} n) : Type u := Σ k : Fin (n + 1), D.Layer k

lemma node_def (D : DecisionDiagram.{u} n) : D.Node = (Σ k : Fin (n + 1), D.Layer k) := rfl

/-- Finite enumeration of the total node set `D.Node`. -/
instance instFintypeNode (D : DecisionDiagram n) : Fintype D.Node :=
  inferInstanceAs (Fintype (Σ k : Fin (n + 1), D.Layer k))

/-- Decidable equality on the total node set `D.Node`. -/
instance instDecidableEqNode (D : DecisionDiagram n) : DecidableEq D.Node :=
  inferInstanceAs (DecidableEq (Σ k : Fin (n + 1), D.Layer k))

/-- Total root node `⟨0, D.root⟩` in `D.Node`. -/
def rootNode (D : DecisionDiagram n) : D.Node := ⟨0, D.root⟩

lemma rootNode_def (D : DecisionDiagram n) : D.rootNode = ⟨0, D.root⟩ := rfl

@[simp, grind =] lemma fst_rootNode (D : DecisionDiagram n) : D.rootNode.1 = 0 := rfl

@[simp, grind =] lemma snd_rootNode (D : DecisionDiagram n) : D.rootNode.2 = D.root := rfl

/-- Total terminal node `⟨Fin.last n, D.terminal⟩` in `D.Node`. -/
def terminalNode (D : DecisionDiagram n) : D.Node := ⟨Fin.last n, D.terminal⟩

lemma terminalNode_def (D : DecisionDiagram n) : D.terminalNode = ⟨Fin.last n, D.terminal⟩ := rfl

@[simp, grind =] lemma fst_terminalNode (D : DecisionDiagram n) :
    D.terminalNode.1 = Fin.last n := rfl

@[simp, grind =] lemma snd_terminalNode (D : DecisionDiagram n) :
    D.terminalNode.2 = D.terminal := rfl

/-- `D.Node` is inhabited by `D.rootNode`. -/
instance instInhabitedNode (D : DecisionDiagram n) : Inhabited D.Node := ⟨D.rootNode⟩

/-- `D.Node` is nonempty. -/
instance instNonemptyNode (D : DecisionDiagram n) : Nonempty D.Node := ⟨D.rootNode⟩

/-- Whenever `0 < n`, the total root node and total terminal node lie in distinct layers and are
therefore distinct. -/
theorem rootNode_ne_terminalNode (D : DecisionDiagram n) (hn : 0 < n) :
    D.rootNode ≠ D.terminalNode := fun h ↦
  hn.ne (congrArg Fin.val (congrArg Sigma.fst h))

/-- At depth `0`, `D.rootNode` and `D.terminalNode` coincide in the unique single layer. -/
theorem rootNode_eq_terminalNode_zero (D : DecisionDiagram 0) :
    D.rootNode = D.terminalNode :=
  congrArg (Sigma.mk 0) (Subsingleton.elim D.root D.terminal)

/-- Total arc type `Σ i : Fin n, D.ArcAt i` of a decision diagram `D`. -/
def Arc (D : DecisionDiagram.{u} n) : Type u := Σ i : Fin n, D.ArcAt i

lemma arc_def (D : DecisionDiagram.{u} n) : D.Arc = (Σ i : Fin n, D.ArcAt i) := rfl

/-- Finite enumeration of the total arc set `D.Arc`. -/
instance instFintypeArc (D : DecisionDiagram n) : Fintype D.Arc :=
  inferInstanceAs (Fintype (Σ i : Fin n, D.ArcAt i))

/-- Decidable equality on the total arc set `D.Arc`. -/
instance instDecidableEqArc (D : DecisionDiagram n) : DecidableEq D.Arc :=
  inferInstanceAs (DecidableEq (Σ i : Fin n, D.ArcAt i))

/-- Source node in `D.Node` of a bundled arc `a : D.Arc`. -/
def arcSrc (D : DecisionDiagram n) (a : D.Arc) : D.Node := ⟨a.1.castSucc, D.src a.2⟩

lemma arcSrc_def (D : DecisionDiagram n) (a : D.Arc) : D.arcSrc a = ⟨a.1.castSucc, D.src a.2⟩ := rfl

@[simp, grind =] lemma arcSrc_mk (D : DecisionDiagram n) (i : Fin n) (e : D.ArcAt i) :
    D.arcSrc ⟨i, e⟩ = ⟨i.castSucc, D.src e⟩ := rfl

/-- Destination node in `D.Node` of a bundled arc `a : D.Arc`. -/
def arcDst (D : DecisionDiagram n) (a : D.Arc) : D.Node := ⟨a.1.succ, D.dst a.2⟩

lemma arcDst_def (D : DecisionDiagram n) (a : D.Arc) : D.arcDst a = ⟨a.1.succ, D.dst a.2⟩ := rfl

@[simp, grind =] lemma arcDst_mk (D : DecisionDiagram n) (i : Fin n) (e : D.ArcAt i) :
    D.arcDst ⟨i, e⟩ = ⟨i.succ, D.dst e⟩ := rfl

/-- Every arc `a : D.Arc` has distinct source and destination nodes because its layer index
strictly advances from `a.1.castSucc` to `a.1.succ`. -/
theorem arcSrc_ne_arcDst (D : DecisionDiagram n) (a : D.Arc) :
    D.arcSrc a ≠ D.arcDst a := fun h ↦
  a.1.castSucc_lt_succ.ne (congrArg Sigma.fst h)

/-- Finite set of zero-labeled (`false`) arcs at stage `i : Fin n`. -/
def zeroArcs (D : DecisionDiagram n) (i : Fin n) : Finset (D.ArcAt i) :=
  Finset.univ.filter (fun e ↦ D.arcLabel e = false)

lemma zeroArcs_def (D : DecisionDiagram n) (i : Fin n) :
    D.zeroArcs i = Finset.univ.filter (fun e ↦ D.arcLabel e = false) := rfl

@[simp, grind =] lemma mem_zeroArcs_iff {D : DecisionDiagram n} {i : Fin n} {e : D.ArcAt i} :
    e ∈ D.zeroArcs i ↔ D.arcLabel e = false := by simp [zeroArcs]

/-- Finite set of one-labeled (`true`) arcs at stage `i : Fin n`. -/
def oneArcs (D : DecisionDiagram n) (i : Fin n) : Finset (D.ArcAt i) :=
  Finset.univ.filter (fun e ↦ D.arcLabel e = true)

lemma oneArcs_def (D : DecisionDiagram n) (i : Fin n) :
    D.oneArcs i = Finset.univ.filter (fun e ↦ D.arcLabel e = true) := rfl

@[simp, grind =] lemma mem_oneArcs_iff {D : DecisionDiagram n} {i : Fin n} {e : D.ArcAt i} :
    e ∈ D.oneArcs i ↔ D.arcLabel e = true := by simp [oneArcs]

/-- `D.zeroArcs i` and `D.oneArcs i` are disjoint at every stage `i : Fin n`. -/
theorem disjoint_zeroArcs_oneArcs (D : DecisionDiagram n) (i : Fin n) :
    Disjoint (D.zeroArcs i) (D.oneArcs i) :=
  Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
    rw [mem_zeroArcs_iff] at h0; rw [mem_oneArcs_iff, h0] at h1; exact Bool.false_ne_true h1

/-- `D.zeroArcs i` and `D.oneArcs i` partition all stage-`i` arcs `Finset.univ`. -/
@[simp, grind =] theorem zeroArcs_union_oneArcs (D : DecisionDiagram n) (i : Fin n) :
    D.zeroArcs i ∪ D.oneArcs i = Finset.univ := by
  ext e
  simp only [Finset.mem_union, mem_zeroArcs_iff, mem_oneArcs_iff, Finset.mem_univ, iff_true]
  cases D.arcLabel e <;> simp

/-- The cardinalities of `D.zeroArcs i` and `D.oneArcs i` sum to `Fintype.card (D.ArcAt i)`. -/
theorem card_zeroArcs_add_card_oneArcs (D : DecisionDiagram n) (i : Fin n) :
    (D.zeroArcs i).card + (D.oneArcs i).card = Fintype.card (D.ArcAt i) := by
  rw [← Finset.card_union_of_disjoint (D.disjoint_zeroArcs_oneArcs i), D.zeroArcs_union_oneArcs i,
    Finset.card_univ]

/-- Width `|V_k|` of layer `k : Fin (n + 1)` in `D`. -/
def layerWidth (D : DecisionDiagram n) (k : Fin (n + 1)) : ℕ := Fintype.card (D.Layer k)

lemma layerWidth_def (D : DecisionDiagram n) (k : Fin (n + 1)) :
    D.layerWidth k = Fintype.card (D.Layer k) := rfl

@[grind =] lemma layerWidth_apply (D : DecisionDiagram n) (k : Fin (n + 1)) :
    D.layerWidth k = Fintype.card (D.Layer k) := rfl

/-- Every layer of `D` has positive width. -/
theorem layerWidth_pos (D : DecisionDiagram n) (k : Fin (n + 1)) : 0 < D.layerWidth k :=
  Fintype.card_pos

/-- Root layer `0` has width `1`. -/
@[simp, grind =] theorem layerWidth_zero (D : DecisionDiagram n) : D.layerWidth 0 = 1 :=
  Fintype.card_unique

/-- Terminal layer `Fin.last n` has width `1`. -/
@[simp, grind =] theorem layerWidth_last (D : DecisionDiagram n) : D.layerWidth (Fin.last n) = 1 :=
  Fintype.card_unique

/-- Diagram width `W(D) = max_{0 ≤ k ≤ n} |V_k|`. -/
def width (D : DecisionDiagram n) : ℕ := (Finset.univ.image D.layerWidth).max' (by simp)

lemma width_def (D : DecisionDiagram n) :
    D.width = (Finset.univ.image D.layerWidth).max' (by simp) := rfl

/-- Every layer width is bounded above by the diagram width `D.width`. -/
theorem layerWidth_le_width (D : DecisionDiagram n) (k : Fin (n + 1)) :
    D.layerWidth k ≤ D.width :=
  Finset.le_max' (Finset.univ.image D.layerWidth) (D.layerWidth k)
    (Finset.mem_image_of_mem D.layerWidth (Finset.mem_univ k))

/-- `D.width ≤ W` holds if and only if every layer width `D.layerWidth k` is at most `W`. -/
@[simp, grind =] theorem width_le_iff {D : DecisionDiagram n} {W : ℕ} :
    D.width ≤ W ↔ ∀ k : Fin (n + 1), D.layerWidth k ≤ W := by simp [width_def]

/-- Every decision diagram has width at least `1`. -/
theorem one_le_width (D : DecisionDiagram n) : 1 ≤ D.width :=
  D.layerWidth_zero ▸ D.layerWidth_le_width 0

/-- Every decision diagram has positive width. -/
theorem width_pos (D : DecisionDiagram n) : 0 < D.width :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one D.one_le_width

end NodesArcsAndWidths

/-! ### Root-to-terminal paths, binary encodings, and exact/restricted/relaxed diagrams -/

section PathsAndSolutionSets
variable {n : ℕ}

/-- A root-to-terminal directed path in `D`, consisting of a layerwise node sequence `node` and a
stagewise arc sequence `arc` satisfying `D.src (arc i) = node i.castSucc` and
`D.dst (arc i) = node i.succ` for all `i : Fin n`. -/
@[ext]
structure Path (D : DecisionDiagram n) where
  /-- Node visited at each layer `k : Fin (n + 1)`. -/
  node : ∀ k : Fin (n + 1), D.Layer k
  /-- Arc traversed at each stage `i : Fin n`. -/
  arc : ∀ i : Fin n, D.ArcAt i
  /-- Source compatibility at stage `i`. -/
  src_arc : ∀ i : Fin n, D.src (arc i) = node i.castSucc
  /-- Destination compatibility at stage `i`. -/
  dst_arc : ∀ i : Fin n, D.dst (arc i) = node i.succ

namespace Path

/-- Every root-to-terminal path starts at `D.root` in layer `0`. -/
@[simp, grind =] theorem node_zero {D : DecisionDiagram n} (p : D.Path) : p.node 0 = D.root :=
  Subsingleton.elim _ _

/-- Every root-to-terminal path ends at `D.terminal` in layer `Fin.last n`. -/
@[simp, grind =] theorem node_last {D : DecisionDiagram n} (p : D.Path) :
    p.node (Fin.last n) = D.terminal := Subsingleton.elim _ _

/-- Two paths in `D` traversing the same arc at every stage are equal. -/
theorem ext_arc {D : DecisionDiagram n} {p q : D.Path} (h : ∀ i : Fin n, p.arc i = q.arc i) :
    p = q := by
  ext k
  · refine Fin.cases (Subsingleton.elim _ _) (fun i ↦ ?_) k
    rw [← p.dst_arc i, ← q.dst_arc i, h i]
  · exact h _

/-- Canonical equivalence between `D.Path` and the subtype of compatible `(node, arc)` pairs. -/
def equivSubtype (D : DecisionDiagram n) :
    D.Path ≃ { x : (∀ k : Fin (n + 1), D.Layer k) × (∀ i : Fin n, D.ArcAt i) //
      (∀ i : Fin n, D.src (x.2 i) = x.1 i.castSucc) ∧
        (∀ i : Fin n, D.dst (x.2 i) = x.1 i.succ) } where
  toFun p := ⟨(p.node, p.arc), ⟨p.src_arc, p.dst_arc⟩⟩
  invFun x := ⟨x.val.1, x.val.2, x.property.1, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma equivSubtype_apply_fst {D : DecisionDiagram n} (p : D.Path) :
    (equivSubtype D p).val.1 = p.node := rfl

@[simp, grind =] lemma equivSubtype_apply_snd {D : DecisionDiagram n} (p : D.Path) :
    (equivSubtype D p).val.2 = p.arc := rfl

@[simp, grind =] lemma equivSubtype_symm_node {D : DecisionDiagram n}
    (x : { x : (∀ k : Fin (n + 1), D.Layer k) × (∀ i : Fin n, D.ArcAt i) //
      (∀ i : Fin n, D.src (x.2 i) = x.1 i.castSucc) ∧
        (∀ i : Fin n, D.dst (x.2 i) = x.1 i.succ) }) :
    ((equivSubtype D).symm x).node = x.val.1 := rfl

@[simp, grind =] lemma equivSubtype_symm_arc {D : DecisionDiagram n}
    (x : { x : (∀ k : Fin (n + 1), D.Layer k) × (∀ i : Fin n, D.ArcAt i) //
      (∀ i : Fin n, D.src (x.2 i) = x.1 i.castSucc) ∧
        (∀ i : Fin n, D.dst (x.2 i) = x.1 i.succ) }) :
    ((equivSubtype D).symm x).arc = x.val.2 := rfl

/-- Decidable equality on `D.Path`. -/
instance instDecidableEq (D : DecisionDiagram n) : DecidableEq D.Path :=
  Equiv.decidableEq (equivSubtype D)

/-- Finite enumeration of all root-to-terminal paths `D.Path`. -/
instance instFintype (D : DecisionDiagram n) : Fintype D.Path :=
  Fintype.ofEquiv _ (equivSubtype D).symm

/-- Binary vector `y(p) ∈ {0, 1}^n ⊆ ℝ^n` encoded by a root-to-terminal path `p : D.Path`. -/
def toBinaryVec {n : ℕ} {D : DecisionDiagram n} (p : D.Path) : Fin n → ℝ :=
  fun i ↦ if D.arcLabel (p.arc i) then 1 else 0

lemma toBinaryVec_def {n : ℕ} {D : DecisionDiagram n} (p : D.Path) :
    p.toBinaryVec = fun i ↦ if D.arcLabel (p.arc i) then 1 else 0 := rfl

@[simp, grind =] lemma toBinaryVec_apply {n : ℕ} {D : DecisionDiagram n} (p : D.Path) (i : Fin n) :
    p.toBinaryVec i = if D.arcLabel (p.arc i) then 1 else 0 := rfl

end Path

/-- Every path encoding `p.toBinaryVec` is a binary vector in `{0, 1}^n`. -/
theorem isBinaryVec_toBinaryVec {D : DecisionDiagram n} (p : D.Path) :
    IsBinaryVec p.toBinaryVec := fun i ↦ isBinary_ite (D.arcLabel (p.arc i) = true)

/-- Encoded binary solution set `Sol(D) = {y(p) ∈ ℝ^n : p ∈ P(D)}` of a decision diagram `D`. -/
def solutionSet (D : DecisionDiagram n) : Set (Fin n → ℝ) := Set.range (Path.toBinaryVec (D := D))

lemma solutionSet_def (D : DecisionDiagram n) :
    D.solutionSet = Set.range (Path.toBinaryVec (D := D)) := rfl

@[simp, grind =] lemma mem_solutionSet_iff {D : DecisionDiagram n} {y : Fin n → ℝ} :
    y ∈ D.solutionSet ↔ ∃ p : D.Path, p.toBinaryVec = y := Iff.rfl

/-- For every path `p : D.Path`, its binary encoding `p.toBinaryVec` belongs to `D.solutionSet`. -/
theorem toBinaryVec_mem_solutionSet {D : DecisionDiagram n} (p : D.Path) :
    p.toBinaryVec ∈ D.solutionSet := ⟨p, rfl⟩

/-- Every vector in `D.solutionSet` is binary (`y ∈ {0, 1}^n`). -/
theorem isBinaryVec_of_mem_solutionSet {D : DecisionDiagram n} {y : Fin n → ℝ}
    (hy : y ∈ D.solutionSet) : IsBinaryVec y := by
  rcases hy with ⟨p, rfl⟩; exact isBinaryVec_toBinaryVec p

/-- Every vector in `D.solutionSet` lies in the unit hypercube `[0, 1]^n`. -/
theorem isUnitIntervalVec_of_mem_solutionSet {D : DecisionDiagram n} {y : Fin n → ℝ}
    (hy : y ∈ D.solutionSet) : IsUnitIntervalVec y :=
  (isBinaryVec_of_mem_solutionSet hy).isUnitIntervalVec

/-- The encoded solution set `D.solutionSet` of any decision diagram `D` is finite. -/
theorem finite_solutionSet (D : DecisionDiagram n) : D.solutionSet.Finite := Set.finite_range _

/-- `D` is an *exact* decision diagram for `Y ⊆ ℝ^n` if `D.solutionSet = Y`. -/
def IsExactFor (D : DecisionDiagram n) (Y : Set (Fin n → ℝ)) : Prop := D.solutionSet = Y

lemma isExactFor_def (D : DecisionDiagram n) (Y : Set (Fin n → ℝ)) :
    D.IsExactFor Y = (D.solutionSet = Y) := rfl

@[simp, grind =] lemma isExactFor_iff {D : DecisionDiagram n} {Y : Set (Fin n → ℝ)} :
    D.IsExactFor Y ↔ D.solutionSet = Y := Iff.rfl

/-- `D` is a *restricted* decision diagram for `Y ⊆ ℝ^n` if `D.solutionSet ⊆ Y`. -/
def IsRestrictedFor (D : DecisionDiagram n) (Y : Set (Fin n → ℝ)) : Prop := D.solutionSet ⊆ Y

lemma isRestrictedFor_def (D : DecisionDiagram n) (Y : Set (Fin n → ℝ)) :
    D.IsRestrictedFor Y = (D.solutionSet ⊆ Y) := rfl

@[simp, grind =] lemma isRestrictedFor_iff {D : DecisionDiagram n} {Y : Set (Fin n → ℝ)} :
    D.IsRestrictedFor Y ↔ D.solutionSet ⊆ Y := Iff.rfl

/-- `D` is a *relaxed* decision diagram for `Y ⊆ ℝ^n` if `Y ⊆ D.solutionSet`. -/
def IsRelaxedFor (D : DecisionDiagram n) (Y : Set (Fin n → ℝ)) : Prop := Y ⊆ D.solutionSet

lemma isRelaxedFor_def (D : DecisionDiagram n) (Y : Set (Fin n → ℝ)) :
    D.IsRelaxedFor Y = (Y ⊆ D.solutionSet) := rfl

@[simp, grind =] lemma isRelaxedFor_iff {D : DecisionDiagram n} {Y : Set (Fin n → ℝ)} :
    D.IsRelaxedFor Y ↔ Y ⊆ D.solutionSet := Iff.rfl

/-- `D` is exact for `Y` if and only if `D` is both restricted for `Y` and relaxed for `Y`. -/
theorem isExactFor_iff_isRestrictedFor_and_isRelaxedFor {D : DecisionDiagram n}
    {Y : Set (Fin n → ℝ)} :
    D.IsExactFor Y ↔ D.IsRestrictedFor Y ∧ D.IsRelaxedFor Y := Set.Subset.antisymm_iff

/-- Every exact decision diagram for `Y` is restricted for `Y`. -/
theorem IsExactFor.isRestrictedFor {D : DecisionDiagram n} {Y : Set (Fin n → ℝ)}
    (h : D.IsExactFor Y) : D.IsRestrictedFor Y := h.subset

/-- Every exact decision diagram for `Y` is relaxed for `Y`. -/
theorem IsExactFor.isRelaxedFor {D : DecisionDiagram n} {Y : Set (Fin n → ℝ)}
    (h : D.IsExactFor Y) : D.IsRelaxedFor Y := h.symm.subset

/-- Inner polyhedral bound: if `D` is restricted for `Y`, then
`convexHull ℝ D.solutionSet ⊆ convexHull ℝ Y`. -/
theorem convexHull_solutionSet_subset_of_isRestrictedFor {D : DecisionDiagram n}
    {Y : Set (Fin n → ℝ)} (h : D.IsRestrictedFor Y) :
    convexHull ℝ D.solutionSet ⊆ convexHull ℝ Y := convexHull_mono h

/-- Outer polyhedral bound: if `D` is relaxed for `Y`, then
`convexHull ℝ Y ⊆ convexHull ℝ D.solutionSet`. -/
theorem convexHull_subset_convexHull_solutionSet_of_isRelaxedFor {D : DecisionDiagram n}
    {Y : Set (Fin n → ℝ)} (h : D.IsRelaxedFor Y) :
    convexHull ℝ Y ⊆ convexHull ℝ D.solutionSet := convexHull_mono h

/-- Exact polyhedral identity: if `D` is exact for `Y`, then
`convexHull ℝ D.solutionSet = convexHull ℝ Y`. -/
theorem convexHull_solutionSet_eq_of_isExactFor {D : DecisionDiagram n}
    {Y : Set (Fin n → ℝ)} (h : D.IsExactFor Y) :
    convexHull ℝ D.solutionSet = convexHull ℝ Y := congrArg (convexHull ℝ) h

/-- Sandwich inclusions for a restricted diagram `Din` and a relaxed diagram `Dout` of `Y`. -/
theorem convexHull_sandwich_of_isRestrictedFor_of_isRelaxedFor
    {Din Dout : DecisionDiagram n} {Y : Set (Fin n → ℝ)}
    (hIn : Din.IsRestrictedFor Y) (hOut : Dout.IsRelaxedFor Y) :
    convexHull ℝ Din.solutionSet ⊆ convexHull ℝ Y ∧
      convexHull ℝ Y ⊆ convexHull ℝ Dout.solutionSet :=
  ⟨convexHull_solutionSet_subset_of_isRestrictedFor hIn,
    convexHull_subset_convexHull_solutionSet_of_isRelaxedFor hOut⟩

end PathsAndSolutionSets
end DecisionDiagram
end Optimization
end

public section

namespace Optimization
namespace DecisionDiagram

/-! ### Outgoing signatures and bottom-up node reduction -/

section BottomUpReduction
variable {n : ℕ}

private lemma cast_symm_cast {α β : Type u} (h : α = β) (x : α) :
    cast h.symm (cast h x) = x := by cases h; rfl

private lemma cast_cast_symm {α β : Type u} (h : α = β) (y : β) :
    cast h (cast h.symm y) = y := by cases h; rfl

private lemma eq_rec_symm_rec {α : Type*} {P : α → Type*} {a b : α} (h : a = b) (x : P a) :
    h.symm ▸ (h ▸ x) = x := by cases h; rfl

/-- Outgoing signature `Sig_i(u)` of node `u : D.Layer i.castSucc` at stage `i : Fin n`: the
finite set of labeled target pairs `(D.arcLabel e, D.dst e)` over all stage-`i` outgoing arcs
`e : D.ArcAt i` with `D.src e = u`. -/
@[expose] def outgoingSig (D : DecisionDiagram n) (i : Fin n) (u : D.Layer i.castSucc) :
    Finset (Bool × D.Layer i.succ) :=
  (Finset.univ.filter (fun e : D.ArcAt i ↦ D.src e = u)).image
    (fun e ↦ (D.arcLabel e, D.dst e))

lemma outgoingSig_def (D : DecisionDiagram n) (i : Fin n) (u : D.Layer i.castSucc) :
    D.outgoingSig i u =
      (Finset.univ.filter (fun e : D.ArcAt i ↦ D.src e = u)).image
        (fun e ↦ (D.arcLabel e, D.dst e)) := rfl

@[simp, grind =] lemma mem_outgoingSig_iff {D : DecisionDiagram n} {i : Fin n}
    {u : D.Layer i.castSucc} {bw : Bool × D.Layer i.succ} :
    bw ∈ D.outgoingSig i u ↔
      ∃ e : D.ArcAt i, D.src e = u ∧ D.arcLabel e = bw.1 ∧ D.dst e = bw.2 := by
  simp only [outgoingSig, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.ext_iff]

/-- Equivalence relation on `D.Layer i.castSucc` identifying nodes with identical outgoing
signatures `D.outgoingSig i`. -/
@[expose] def sigSetoid (D : DecisionDiagram n) (i : Fin n) : Setoid (D.Layer i.castSucc) where
  r u u' := D.outgoingSig i u = D.outgoingSig i u'
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma sigSetoid_def (D : DecisionDiagram n) (i : Fin n) (u u' : D.Layer i.castSucc) :
    (D.sigSetoid i).r u u' = (D.outgoingSig i u = D.outgoingSig i u') := rfl

@[simp, grind =] lemma sigSetoid_equiv_iff {D : DecisionDiagram n} {i : Fin n}
    {u u' : D.Layer i.castSucc} :
    @HasEquiv.Equiv (D.Layer i.castSucc) (@instHasEquivOfSetoid _ (D.sigSetoid i)) u u' ↔
      D.outgoingSig i u = D.outgoingSig i u' := Iff.rfl

/-- Decidable relation instance for outgoing-signature equivalence `D.sigSetoid i`. -/
instance instDecidableRelSigSetoid (D : DecisionDiagram n) (i : Fin n) :
    DecidableRel (D.sigSetoid i).r :=
  fun u u' ↦ inferInstanceAs (Decidable (D.outgoingSig i u = D.outgoingSig i u'))

/-- Quotient node type `D.Layer i.castSucc / ~_i` modulo outgoing-signature equivalence. -/
@[expose] def SigQuot (D : DecisionDiagram.{u} n) (i : Fin n) : Type u := Quotient (D.sigSetoid i)

lemma sigQuot_def (D : DecisionDiagram.{u} n) (i : Fin n) :
    D.SigQuot i = Quotient (D.sigSetoid i) := rfl

/-- Finite enumeration of `D.SigQuot i`. -/
instance instFintypeSigQuot (D : DecisionDiagram n) (i : Fin n) : Fintype (D.SigQuot i) :=
  Quotient.fintype (D.sigSetoid i)

/-- Decidable equality on `D.SigQuot i`. -/
instance instDecidableEqSigQuot (D : DecisionDiagram n) (i : Fin n) : DecidableEq (D.SigQuot i) :=
  inferInstanceAs (DecidableEq (Quotient (D.sigSetoid i)))

/-- Well-defined outgoing signature of an equivalence class `c : D.SigQuot i`. -/
@[expose] def sigQuotOutgoing (D : DecisionDiagram n) (i : Fin n) (c : D.SigQuot i) :
    Finset (Bool × D.Layer i.succ) :=
  Quotient.liftOn c (D.outgoingSig i) (fun _ _ h ↦ h)

lemma sigQuotOutgoing_def (D : DecisionDiagram n) (i : Fin n) (c : D.SigQuot i) :
    D.sigQuotOutgoing i c = Quotient.liftOn c (D.outgoingSig i) (fun _ _ h ↦ h) := rfl

@[simp, grind =] lemma sigQuotOutgoing_mk (D : DecisionDiagram n) (i : Fin n)
    (u : D.Layer i.castSucc) :
    D.sigQuotOutgoing i (Quotient.mk (D.sigSetoid i) u) = D.outgoingSig i u := rfl

/-! #### Stage-`0` parallel-arc deduplication helper -/

private def ZeroDedupArcAt (D : DecisionDiagram.{u} n) (i : Fin n) : Type u :=
  { bw : Bool × D.Layer i.succ // bw ∈ D.outgoingSig i (D.layerWitness i.castSucc) }

private instance instFintypeZeroDedupArcAt (D : DecisionDiagram n) (i : Fin n) :
    Fintype (ZeroDedupArcAt D i) :=
  inferInstanceAs
    (Fintype { bw : Bool × D.Layer i.succ // bw ∈ D.outgoingSig i (D.layerWitness i.castSucc) })

private instance instDecidableEqZeroDedupArcAt (D : DecisionDiagram n) (i : Fin n) :
    DecidableEq (ZeroDedupArcAt D i) :=
  inferInstanceAs (DecidableEq
    { bw : Bool × D.Layer i.succ // bw ∈ D.outgoingSig i (D.layerWitness i.castSucc) })

private def reduceLayerZeroArc (D : DecisionDiagram.{u} n) (i j : Fin n) : Type u :=
  if j = i then ZeroDedupArcAt D i else D.ArcAt j

private def toZeroDedupArc {D : DecisionDiagram n} {i j : Fin n} (hj : j = i)
    (e : reduceLayerZeroArc D i j) : ZeroDedupArcAt D i := cast (ite_eq_left hj) e

private def ofZeroDedupArc {D : DecisionDiagram n} {i j : Fin n} (hj : j = i)
    (e : ZeroDedupArcAt D i) : reduceLayerZeroArc D i j := cast (ite_eq_left hj).symm e

private def toZeroOrigArc {D : DecisionDiagram n} {i j : Fin n} (hj : j ≠ i)
    (e : reduceLayerZeroArc D i j) : D.ArcAt j := cast (ite_eq_right hj) e

private def ofZeroOrigArc {D : DecisionDiagram n} {i j : Fin n} (hj : j ≠ i)
    (e : D.ArcAt j) : reduceLayerZeroArc D i j := cast (ite_eq_right hj).symm e

@[simp] private lemma toZeroDedupArc_ofZeroDedupArc {D : DecisionDiagram n} {i j : Fin n}
    (hj : j = i) (e : ZeroDedupArcAt D i) :
    toZeroDedupArc hj (ofZeroDedupArc hj e) = e := cast_cast_symm _ e

@[simp] private lemma toZeroOrigArc_ofZeroOrigArc {D : DecisionDiagram n} {i j : Fin n}
    (hj : j ≠ i) (e : D.ArcAt j) :
    toZeroOrigArc hj (ofZeroOrigArc hj e) = e := cast_cast_symm _ e

private def reduceLayerZero (D : DecisionDiagram n) (i : Fin n) : DecisionDiagram n where
  Layer := D.Layer
  fintypeLayer := D.fintypeLayer
  decidableEqLayer := D.decidableEqLayer
  layerWitness := D.layerWitness
  uniqueRoot := D.uniqueRoot
  uniqueTerminal := D.uniqueTerminal
  ArcAt := reduceLayerZeroArc D i
  fintypeArcAt j := by dsimp [reduceLayerZeroArc]; split_ifs <;> infer_instance
  decidableEqArcAt j := by dsimp [reduceLayerZeroArc]; split_ifs <;> infer_instance
  src {j} e := if hj : j = i then hj ▸ D.layerWitness i.castSucc else D.src (toZeroOrigArc hj e)
  dst {j} e := if hj : j = i then hj ▸ (toZeroDedupArc hj e).val.2 else D.dst (toZeroOrigArc hj e)
  arcLabel {j} e :=
    if hj : j = i then (toZeroDedupArc hj e).val.1 else D.arcLabel (toZeroOrigArc hj e)

private lemma zero_src_eq {D : DecisionDiagram n} {i : Fin n} (e : (reduceLayerZero D i).ArcAt i) :
    (reduceLayerZero D i).src e = D.layerWitness i.castSucc := dite_eq_left rfl

private lemma zero_src_ne {D : DecisionDiagram n} {i j : Fin n} (hj : j ≠ i)
    (e : (reduceLayerZero D i).ArcAt j) :
    (reduceLayerZero D i).src e = D.src (toZeroOrigArc hj e) := dite_eq_right hj

private lemma zero_dst_eq {D : DecisionDiagram n} {i : Fin n} (e : (reduceLayerZero D i).ArcAt i) :
    (reduceLayerZero D i).dst e = (toZeroDedupArc rfl e).val.2 := dite_eq_left rfl

private lemma zero_dst_ne {D : DecisionDiagram n} {i j : Fin n} (hj : j ≠ i)
    (e : (reduceLayerZero D i).ArcAt j) :
    (reduceLayerZero D i).dst e = D.dst (toZeroOrigArc hj e) := dite_eq_right hj

private lemma zero_lbl_eq {D : DecisionDiagram n} {i : Fin n} (e : (reduceLayerZero D i).ArcAt i) :
    (reduceLayerZero D i).arcLabel e = (toZeroDedupArc rfl e).val.1 := dite_eq_left rfl

private lemma zero_lbl_ne {D : DecisionDiagram n} {i j : Fin n} (hj : j ≠ i)
    (e : (reduceLayerZero D i).ArcAt j) :
    (reduceLayerZero D i).arcLabel e = D.arcLabel (toZeroOrigArc hj e) := dite_eq_right hj

private lemma solutionSet_reduceLayerZero (D : DecisionDiagram n) (i : Fin n)
    (hi : (i : ℕ) = 0) : (reduceLayerZero D i).solutionSet = D.solutionSet := by
  have hi0 : i.castSucc = 0 := Fin.ext hi
  have hSub : Subsingleton (D.Layer i.castSucc) := hi0 ▸ inferInstance
  ext y
  simp only [mem_solutionSet_iff]
  constructor
  · rintro ⟨p, rfl⟩
    rcases mem_outgoingSig_iff.mp (toZeroDedupArc rfl (p.arc i)).property with ⟨e₀, _, hLbl, hDst⟩
    have hpDst : (toZeroDedupArc rfl (p.arc i)).val.2 = p.node i.succ := by
      rw [← zero_dst_eq]; exact p.dst_arc i
    let arcFun : ∀ j : Fin n, D.ArcAt j :=
      fun j ↦ if hj : j = i then hj.symm ▸ e₀ else toZeroOrigArc hj (p.arc j)
    refine ⟨{
      node := p.node
      arc := arcFun
      src_arc := fun j ↦ by
        by_cases hj : j = i
        · subst hj; exact hSub.elim _ _
        · dsimp [arcFun]; rw [dite_eq_right hj, ← zero_src_ne hj]; exact p.src_arc j
      dst_arc := fun j ↦ by
        by_cases hj : j = i
        · subst hj; dsimp [arcFun]; rw [dite_eq_left rfl, hDst, hpDst]
        · dsimp [arcFun]; rw [dite_eq_right hj, ← zero_dst_ne hj]; exact p.dst_arc j
    }, ?_⟩
    funext j
    simp only [Path.toBinaryVec_apply]
    refine congrArg (fun b : Bool ↦ if b then (1 : ℝ) else 0) ?_
    by_cases hj : j = i
    · subst hj; dsimp [arcFun]; rw [dite_eq_left rfl, zero_lbl_eq, hLbl]
    · dsimp [arcFun]; rw [dite_eq_right hj, zero_lbl_ne hj]
  · rintro ⟨p, rfl⟩
    have hMem : (D.arcLabel (p.arc i), p.node i.succ) ∈
        D.outgoingSig i (D.layerWitness i.castSucc) :=
      mem_outgoingSig_iff.mpr ⟨p.arc i, hSub.elim _ _, rfl, p.dst_arc i⟩
    let eRed : ZeroDedupArcAt D i := ⟨(D.arcLabel (p.arc i), p.node i.succ), hMem⟩
    let arcFun : ∀ j : Fin n, reduceLayerZeroArc D i j :=
      fun j ↦ if hj : j = i then ofZeroDedupArc hj eRed else ofZeroOrigArc hj (p.arc j)
    have hArcEq : arcFun i = ofZeroDedupArc rfl eRed := dite_eq_left rfl
    have hArcNe : ∀ {j : Fin n} (hj : j ≠ i), arcFun j = ofZeroOrigArc hj (p.arc j) :=
      fun hj ↦ dite_eq_right hj
    refine ⟨{
      node := p.node
      arc := arcFun
      src_arc := fun j ↦ by
        by_cases hj : j = i
        · subst hj; exact hSub.elim _ _
        · exact (zero_src_ne hj (arcFun j)).trans (by
            rw [hArcNe hj, toZeroOrigArc_ofZeroOrigArc]; exact p.src_arc j)
      dst_arc := fun j ↦ by
        by_cases hj : j = i
        · subst hj
          exact (zero_dst_eq (arcFun j)).trans (by rw [hArcEq, toZeroDedupArc_ofZeroDedupArc])
        · exact (zero_dst_ne hj (arcFun j)).trans (by
            rw [hArcNe hj, toZeroOrigArc_ofZeroOrigArc]; exact p.dst_arc j)
    }, ?_⟩
    funext j
    simp only [Path.toBinaryVec_apply]
    refine congrArg (fun b : Bool ↦ if b then (1 : ℝ) else 0) ?_
    by_cases hj : j = i
    · subst hj
      exact (zero_lbl_eq (arcFun j)).trans (by rw [hArcEq, toZeroDedupArc_ofZeroDedupArc])
    · exact (zero_lbl_ne hj (arcFun j)).trans (by rw [hArcNe hj, toZeroOrigArc_ofZeroOrigArc])

/-! #### Positive-stage quotient & arc-redirection helper -/

private def PosDedupArcAt (D : DecisionDiagram.{u} n) (i : Fin n) : Type u :=
  { cbw : D.SigQuot i × Bool × D.Layer i.succ //
    (cbw.2.1, cbw.2.2) ∈ D.sigQuotOutgoing i cbw.1 }

private instance instFintypePosDedupArcAt (D : DecisionDiagram n) (i : Fin n) :
    Fintype (PosDedupArcAt D i) :=
  inferInstanceAs (Fintype
    { cbw : D.SigQuot i × Bool × D.Layer i.succ //
      (cbw.2.1, cbw.2.2) ∈ D.sigQuotOutgoing i cbw.1 })

private instance instDecidableEqPosDedupArcAt (D : DecisionDiagram n) (i : Fin n) :
    DecidableEq (PosDedupArcAt D i) :=
  inferInstanceAs (DecidableEq
    { cbw : D.SigQuot i × Bool × D.Layer i.succ //
      (cbw.2.1, cbw.2.2) ∈ D.sigQuotOutgoing i cbw.1 })

private def reduceLayerPosLayer (D : DecisionDiagram.{u} n) (i : Fin n)
    (k : Fin (n + 1)) : Type u :=
  if k = i.castSucc then D.SigQuot i else D.Layer k

private def toSigQuot {D : DecisionDiagram n} {i : Fin n} {k : Fin (n + 1)}
    (hk : k = i.castSucc) (x : reduceLayerPosLayer D i k) : D.SigQuot i :=
  cast (ite_eq_left hk) x

private def ofSigQuot {D : DecisionDiagram n} {i : Fin n} {k : Fin (n + 1)}
    (hk : k = i.castSucc) (c : D.SigQuot i) : reduceLayerPosLayer D i k :=
  cast (ite_eq_left hk).symm c

private def toOrigLayer {D : DecisionDiagram n} {i : Fin n} {k : Fin (n + 1)}
    (hk : k ≠ i.castSucc) (x : reduceLayerPosLayer D i k) : D.Layer k :=
  cast (ite_eq_right hk) x

private def ofOrigLayer {D : DecisionDiagram n} {i : Fin n} {k : Fin (n + 1)}
    (hk : k ≠ i.castSucc) (u : D.Layer k) : reduceLayerPosLayer D i k :=
  cast (ite_eq_right hk).symm u

@[simp] private lemma toSigQuot_ofSigQuot {D : DecisionDiagram n} {i : Fin n} {k : Fin (n + 1)}
    (hk : k = i.castSucc) (c : D.SigQuot i) :
    toSigQuot hk (ofSigQuot hk c) = c := cast_cast_symm _ c

@[simp] private lemma ofSigQuot_toSigQuot {D : DecisionDiagram n} {i : Fin n} {k : Fin (n + 1)}
    (hk : k = i.castSucc) (x : reduceLayerPosLayer D i k) :
    ofSigQuot hk (toSigQuot hk x) = x := cast_symm_cast _ x

@[simp] private lemma toOrigLayer_ofOrigLayer {D : DecisionDiagram n} {i : Fin n} {k : Fin (n + 1)}
    (hk : k ≠ i.castSucc) (u : D.Layer k) :
    toOrigLayer hk (ofOrigLayer hk u) = u := cast_cast_symm _ u

@[simp] private lemma ofOrigLayer_toOrigLayer {D : DecisionDiagram n} {i : Fin n} {k : Fin (n + 1)}
    (hk : k ≠ i.castSucc) (x : reduceLayerPosLayer D i k) :
    ofOrigLayer hk (toOrigLayer hk x) = x := cast_symm_cast _ x

private lemma toSigQuot_congr {D : DecisionDiagram n} {i : Fin n} {k : Fin (n + 1)}
    (hk : k = i.castSucc) (f : ∀ m : Fin (n + 1), reduceLayerPosLayer D i m) :
    toSigQuot hk (f k) = toSigQuot rfl (f i.castSucc) := by cases hk; rfl

private def projPosLayer (D : DecisionDiagram n) (i : Fin n) (k : Fin (n + 1))
    (u : D.Layer k) : reduceLayerPosLayer D i k :=
  if hk : k = i.castSucc then
    ofSigQuot hk (Quotient.mk (D.sigSetoid i) (hk ▸ u))
  else
    ofOrigLayer hk u

private lemma projPosLayer_eq {D : DecisionDiagram n} {i : Fin n} {k : Fin (n + 1)}
    (hk : k = i.castSucc) (u : D.Layer k) :
    projPosLayer D i k u = ofSigQuot hk (Quotient.mk (D.sigSetoid i) (hk ▸ u)) :=
  dite_eq_left hk

private lemma projPosLayer_ne {D : DecisionDiagram n} {i : Fin n} {k : Fin (n + 1)}
    (hk : k ≠ i.castSucc) (u : D.Layer k) :
    projPosLayer D i k u = ofOrigLayer hk u := dite_eq_right hk

private def reduceLayerPosArc (D : DecisionDiagram.{u} n) (i j : Fin n) : Type u :=
  if j = i then PosDedupArcAt D i else D.ArcAt j

private def toPosDedupArc {D : DecisionDiagram n} {i j : Fin n} (hj : j = i)
    (e : reduceLayerPosArc D i j) : PosDedupArcAt D i := cast (ite_eq_left hj) e

private def ofPosDedupArc {D : DecisionDiagram n} {i j : Fin n} (hj : j = i)
    (e : PosDedupArcAt D i) : reduceLayerPosArc D i j := cast (ite_eq_left hj).symm e

private def toPosOrigArc {D : DecisionDiagram n} {i j : Fin n} (hj : j ≠ i)
    (e : reduceLayerPosArc D i j) : D.ArcAt j := cast (ite_eq_right hj) e

private def ofPosOrigArc {D : DecisionDiagram n} {i j : Fin n} (hj : j ≠ i)
    (e : D.ArcAt j) : reduceLayerPosArc D i j := cast (ite_eq_right hj).symm e

@[simp] private lemma toPosDedupArc_ofPosDedupArc {D : DecisionDiagram n} {i j : Fin n}
    (hj : j = i) (e : PosDedupArcAt D i) :
    toPosDedupArc hj (ofPosDedupArc hj e) = e := cast_cast_symm _ e

@[simp] private lemma toPosOrigArc_ofPosOrigArc {D : DecisionDiagram n} {i j : Fin n}
    (hj : j ≠ i) (e : D.ArcAt j) :
    toPosOrigArc hj (ofPosOrigArc hj e) = e := cast_cast_symm _ e

private def origLayerEquivPos {D : DecisionDiagram n} {i : Fin n} {k : Fin (n + 1)}
    (hk : k ≠ i.castSucc) : D.Layer k ≃ reduceLayerPosLayer D i k :=
  ⟨ofOrigLayer hk, toOrigLayer hk, toOrigLayer_ofOrigLayer hk, ofOrigLayer_toOrigLayer hk⟩

private def sigQuotEquivPos {D : DecisionDiagram n} {i : Fin n} :
    D.SigQuot i ≃ reduceLayerPosLayer D i i.castSucc :=
  ⟨ofSigQuot rfl, toSigQuot rfl, toSigQuot_ofSigQuot rfl, ofSigQuot_toSigQuot rfl⟩

private def reduceLayerPos (D : DecisionDiagram n) (i : Fin n) (hi : 0 < (i : ℕ)) :
    DecisionDiagram n where
  Layer := reduceLayerPosLayer D i
  fintypeLayer k := by dsimp [reduceLayerPosLayer]; split_ifs <;> infer_instance
  decidableEqLayer k := by dsimp [reduceLayerPosLayer]; split_ifs <;> infer_instance
  layerWitness k := projPosLayer D i k (D.layerWitness k)
  uniqueRoot := by
    have h0 : (0 : Fin (n + 1)) ≠ i.castSucc := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_castSucc] at hv; omega
    exact (origLayerEquivPos h0).symm.unique
  uniqueTerminal := by
    have hLast : Fin.last n ≠ i.castSucc := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_castSucc] at hv
      exact i.isLt.ne' hv
    exact (origLayerEquivPos hLast).symm.unique
  ArcAt := reduceLayerPosArc D i
  fintypeArcAt j := by dsimp [reduceLayerPosArc]; split_ifs <;> infer_instance
  decidableEqArcAt j := by dsimp [reduceLayerPosArc]; split_ifs <;> infer_instance
  src {j} e :=
    if hj : j = i then ofSigQuot (congrArg Fin.castSucc hj) (toPosDedupArc hj e).val.1
    else projPosLayer D i j.castSucc (D.src (toPosOrigArc hj e))
  dst {j} e :=
    if hj : j = i then projPosLayer D i j.succ (hj.symm ▸ (toPosDedupArc hj e).val.2.2)
    else projPosLayer D i j.succ (D.dst (toPosOrigArc hj e))
  arcLabel {j} e :=
    if hj : j = i then (toPosDedupArc hj e).val.2.1 else D.arcLabel (toPosOrigArc hj e)

private lemma pos_src_eq {D : DecisionDiagram n} {i : Fin n} {hi : 0 < (i : ℕ)}
    (e : (reduceLayerPos D i hi).ArcAt i) :
    (reduceLayerPos D i hi).src e = ofSigQuot rfl (toPosDedupArc rfl e).val.1 := dite_eq_left rfl

private lemma pos_src_ne {D : DecisionDiagram n} {i j : Fin n} {hi : 0 < (i : ℕ)} (hj : j ≠ i)
    (e : (reduceLayerPos D i hi).ArcAt j) :
    (reduceLayerPos D i hi).src e = projPosLayer D i j.castSucc (D.src (toPosOrigArc hj e)) :=
  dite_eq_right hj

private lemma pos_dst_eq {D : DecisionDiagram n} {i : Fin n} {hi : 0 < (i : ℕ)}
    (e : (reduceLayerPos D i hi).ArcAt i) :
    (reduceLayerPos D i hi).dst e = projPosLayer D i i.succ (toPosDedupArc rfl e).val.2.2 :=
  dite_eq_left rfl

private lemma pos_dst_ne {D : DecisionDiagram n} {i j : Fin n} {hi : 0 < (i : ℕ)} (hj : j ≠ i)
    (e : (reduceLayerPos D i hi).ArcAt j) :
    (reduceLayerPos D i hi).dst e = projPosLayer D i j.succ (D.dst (toPosOrigArc hj e)) :=
  dite_eq_right hj

private lemma pos_lbl_eq {D : DecisionDiagram n} {i : Fin n} {hi : 0 < (i : ℕ)}
    (e : (reduceLayerPos D i hi).ArcAt i) :
    (reduceLayerPos D i hi).arcLabel e = (toPosDedupArc rfl e).val.2.1 := dite_eq_left rfl

private lemma pos_lbl_ne {D : DecisionDiagram n} {i j : Fin n} {hi : 0 < (i : ℕ)} (hj : j ≠ i)
    (e : (reduceLayerPos D i hi).ArcAt j) :
    (reduceLayerPos D i hi).arcLabel e = D.arcLabel (toPosOrigArc hj e) := dite_eq_right hj

private lemma solutionSet_reduceLayerPos (D : DecisionDiagram n) (i : Fin n) (hi : 0 < (i : ℕ)) :
    (reduceLayerPos D i hi).solutionSet = D.solutionSet := by
  ext y
  simp only [mem_solutionSet_iff]
  constructor
  · rintro ⟨p, rfl⟩
    let j₀ : Fin n := ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    have hj₀_ne : j₀ ≠ i := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [j₀] at hv; omega
    have hj₀_succ : j₀.succ = i.castSucc := Fin.ext (by
      simp only [Fin.val_succ, Fin.val_castSucc, j₀]; omega)
    let ePrev : D.ArcAt j₀ := toPosOrigArc hj₀_ne (p.arc j₀)
    let v_i : D.Layer i.castSucc := hj₀_succ ▸ D.dst ePrev
    have hClass : Quotient.mk (D.sigSetoid i) v_i = toSigQuot rfl (p.node i.castSucc) := by
      have hDst0 := p.dst_arc j₀
      rw [pos_dst_ne hj₀_ne, projPosLayer_eq hj₀_succ] at hDst0
      exact (toSigQuot_ofSigQuot hj₀_succ _).symm.trans
        ((congrArg (toSigQuot hj₀_succ) hDst0).trans (toSigQuot_congr hj₀_succ p.node))
    let a_i : PosDedupArcAt D i := toPosDedupArc rfl (p.arc i)
    have haSrc : a_i.val.1 = toSigQuot rfl (p.node i.castSucc) := by
      have hSrc := p.src_arc i; rw [pos_src_eq] at hSrc
      simpa only [toSigQuot_ofSigQuot] using congrArg (toSigQuot rfl) hSrc
    have hSuccNe : i.succ ≠ i.castSucc := i.castSucc_lt_succ.ne'
    have haDst : a_i.val.2.2 = toOrigLayer hSuccNe (p.node i.succ) := by
      have hDst := p.dst_arc i; rw [pos_dst_eq, projPosLayer_ne hSuccNe] at hDst
      simpa only [toOrigLayer_ofOrigLayer] using congrArg (toOrigLayer hSuccNe) hDst
    have hMemSig : (a_i.val.2.1, a_i.val.2.2) ∈ D.outgoingSig i v_i := by
      have hMem := a_i.property; rw [haSrc, ← hClass, sigQuotOutgoing_mk] at hMem; exact hMem
    rcases mem_outgoingSig_iff.mp hMemSig with ⟨e_i, heSrc, heLbl, heDst⟩
    let nodeFun : ∀ k : Fin (n + 1), D.Layer k :=
      fun k ↦ if hk : k = i.castSucc then hk.symm ▸ v_i else toOrigLayer hk (p.node k)
    let arcFun : ∀ j : Fin n, D.ArcAt j :=
      fun j ↦ if hj : j = i then hj.symm ▸ e_i else toPosOrigArc hj (p.arc j)
    refine ⟨{
      node := nodeFun
      arc := arcFun
      src_arc := fun j ↦ by
        by_cases hj : j = i
        · subst hj; dsimp [arcFun, nodeFun]; rw [dite_eq_left rfl, dite_eq_left rfl]; exact heSrc
        · have hCastNe : j.castSucc ≠ i.castSucc := Fin.castSucc_inj.not.mpr hj
          dsimp [arcFun, nodeFun]; rw [dite_eq_right hj, dite_eq_right hCastNe]
          have h := p.src_arc j; rw [pos_src_ne hj, projPosLayer_ne hCastNe] at h
          simpa only [toOrigLayer_ofOrigLayer] using congrArg (toOrigLayer hCastNe) h
      dst_arc := fun j ↦ by
        by_cases hj : j = i
        · subst hj
          dsimp [arcFun, nodeFun]
          rw [dite_eq_left rfl, dite_eq_right hSuccNe, heDst, haDst]
        · dsimp [arcFun, nodeFun]; rw [dite_eq_right hj]
          by_cases hSuccEq : j.succ = i.castSucc
          · have hjEq : j = j₀ := Fin.ext (by
              have hv := congrArg Fin.val hSuccEq
              simp only [Fin.val_succ, Fin.val_castSucc] at hv; dsimp [j₀]; omega)
            subst hjEq; rw [dite_eq_left hj₀_succ]
            exact (eq_rec_symm_rec hj₀_succ (D.dst ePrev)).symm
          · rw [dite_eq_right hSuccEq]
            have h := p.dst_arc j; rw [pos_dst_ne hj, projPosLayer_ne hSuccEq] at h
            simpa only [toOrigLayer_ofOrigLayer] using congrArg (toOrigLayer hSuccEq) h
    }, ?_⟩
    funext j
    simp only [Path.toBinaryVec_apply]
    refine congrArg (fun b : Bool ↦ if b then (1 : ℝ) else 0) ?_
    by_cases hj : j = i
    · subst hj; dsimp [arcFun]; rw [dite_eq_left rfl, pos_lbl_eq, heLbl]
    · dsimp [arcFun]; rw [dite_eq_right hj, pos_lbl_ne hj]
  · rintro ⟨p, rfl⟩
    let c_i : D.SigQuot i := Quotient.mk (D.sigSetoid i) (p.node i.castSucc)
    have hMem : (D.arcLabel (p.arc i), p.node i.succ) ∈ D.sigQuotOutgoing i c_i := by
      rw [sigQuotOutgoing_mk, mem_outgoingSig_iff]; exact ⟨p.arc i, p.src_arc i, rfl, p.dst_arc i⟩
    let eRed : PosDedupArcAt D i := ⟨(c_i, D.arcLabel (p.arc i), p.node i.succ), hMem⟩
    let arcFun : ∀ j : Fin n, reduceLayerPosArc D i j :=
      fun j ↦ if hj : j = i then ofPosDedupArc hj eRed else ofPosOrigArc hj (p.arc j)
    have hArcEq : arcFun i = ofPosDedupArc rfl eRed := dite_eq_left rfl
    have hArcNe : ∀ {j : Fin n} (hj : j ≠ i), arcFun j = ofPosOrigArc hj (p.arc j) :=
      fun hj ↦ dite_eq_right hj
    refine ⟨{
      node := fun k ↦ projPosLayer D i k (p.node k)
      arc := arcFun
      src_arc := fun j ↦ by
        by_cases hj : j = i
        · subst hj
          exact (pos_src_eq (arcFun j)).trans (by
            rw [hArcEq, toPosDedupArc_ofPosDedupArc, projPosLayer_eq rfl])
        · exact (pos_src_ne hj (arcFun j)).trans (by
            rw [hArcNe hj, toPosOrigArc_ofPosOrigArc, p.src_arc j])
      dst_arc := fun j ↦ by
        by_cases hj : j = i
        · subst hj
          exact (pos_dst_eq (arcFun j)).trans (by rw [hArcEq, toPosDedupArc_ofPosDedupArc])
        · exact (pos_dst_ne hj (arcFun j)).trans (by
            rw [hArcNe hj, toPosOrigArc_ofPosOrigArc, p.dst_arc j])
    }, ?_⟩
    funext j
    simp only [Path.toBinaryVec_apply]
    refine congrArg (fun b : Bool ↦ if b then (1 : ℝ) else 0) ?_
    by_cases hj : j = i
    · subst hj
      exact (pos_lbl_eq (arcFun j)).trans (by rw [hArcEq, toPosDedupArc_ofPosDedupArc])
    · exact (pos_lbl_ne hj (arcFun j)).trans (by rw [hArcNe hj, toPosOrigArc_ofPosOrigArc])

private lemma layerWidth_reduceLayerPos_le (D : DecisionDiagram n) (i : Fin n)
    (hi : 0 < (i : ℕ)) (k : Fin (n + 1)) :
    (reduceLayerPos D i hi).layerWidth k ≤ D.layerWidth k := by
  simp only [layerWidth_apply, reduceLayerPos, reduceLayerPosLayer]
  split_ifs with hk
  · subst hk; exact Fintype.card_quotient_le (D.sigSetoid i)
  · exact le_rfl

/-- Single-layer bottom-up reduction `Red_i(D)` at stage `i : Fin n`: when `(i : ℕ) = 0`, keeps
the singleton root layer `D.Layer 0` and deduplicates parallel identical-`(label, dst)` arcs in
`ArcAt 0`; when `0 < (i : ℕ)`, replaces `D.Layer i.castSucc` by the quotient `D.SigQuot i` modulo
outgoing-signature equality, redirects incoming arcs from stage `i - 1` into `D.SigQuot i`, and
deduplicates outgoing arcs at stage `i`. -/
def reduceLayer (D : DecisionDiagram n) (i : Fin n) : DecisionDiagram n :=
  if hi : (i : ℕ) = 0 then reduceLayerZero D i else reduceLayerPos D i (Nat.pos_of_ne_zero hi)

private lemma reduceLayer_eq (D : DecisionDiagram n) (i : Fin n) :
    D.reduceLayer i =
      if hi : (i : ℕ) = 0 then reduceLayerZero D i
      else reduceLayerPos D i (Nat.pos_of_ne_zero hi) := rfl

/-- At stage `0`, `reduceLayer` leaves every node layer width unchanged. -/
theorem layerWidth_reduceLayer_of_val_eq_zero (D : DecisionDiagram n) (i : Fin n)
    (hi : (i : ℕ) = 0) (k : Fin (n + 1)) :
    (D.reduceLayer i).layerWidth k = D.layerWidth k := by
  rw [reduceLayer_eq, dite_eq_left hi]; rfl

/-- At positive stage `i`, `reduceLayer` replaces layer `i.castSucc` by `D.SigQuot i`. -/
theorem layerWidth_reduceLayer_self_of_pos (D : DecisionDiagram n) (i : Fin n)
    (hi : 0 < (i : ℕ)) :
    (D.reduceLayer i).layerWidth i.castSucc = Fintype.card (D.SigQuot i) := by
  rw [reduceLayer_eq, dite_eq_right hi.ne', layerWidth_apply]
  exact Fintype.card_congr (sigQuotEquivPos (D := D) (i := i)).symm

/-- Single-layer reduction preserves the encoded binary solution set:
`(D.reduceLayer i).solutionSet = D.solutionSet`. -/
@[simp, grind =] theorem solutionSet_reduceLayer (D : DecisionDiagram n) (i : Fin n) :
    (D.reduceLayer i).solutionSet = D.solutionSet := by
  rw [reduceLayer_eq]
  split_ifs with hi
  · exact solutionSet_reduceLayerZero D i hi
  · exact solutionSet_reduceLayerPos D i (Nat.pos_of_ne_zero hi)

/-- Single-layer reduction never increases any layer width:
`(D.reduceLayer i).layerWidth k ≤ D.layerWidth k`. -/
theorem layerWidth_reduceLayer_le (D : DecisionDiagram n) (i : Fin n) (k : Fin (n + 1)) :
    (D.reduceLayer i).layerWidth k ≤ D.layerWidth k := by
  rw [reduceLayer_eq]
  split_ifs with hi
  · exact le_rfl
  · exact layerWidth_reduceLayerPos_le D i (Nat.pos_of_ne_zero hi) k

/-- Single-layer reduction never increases the diagram width:
`(D.reduceLayer i).width ≤ D.width`. -/
theorem width_reduceLayer_le (D : DecisionDiagram n) (i : Fin n) :
    (D.reduceLayer i).width ≤ D.width :=
  width_le_iff.mpr fun k ↦ (D.layerWidth_reduceLayer_le i k).trans (D.layerWidth_le_width k)

/-- Exactness for `Y` is preserved under `reduceLayer`. -/
theorem isExactFor_reduceLayer_iff {D : DecisionDiagram n} {i : Fin n} {Y : Set (Fin n → ℝ)} :
    (D.reduceLayer i).IsExactFor Y ↔ D.IsExactFor Y := by simp

/-- Restrictedness for `Y` is preserved under `reduceLayer`. -/
theorem isRestrictedFor_reduceLayer_iff {D : DecisionDiagram n} {i : Fin n}
    {Y : Set (Fin n → ℝ)} :
    (D.reduceLayer i).IsRestrictedFor Y ↔ D.IsRestrictedFor Y := by simp

/-- Relaxedness for `Y` is preserved under `reduceLayer`. -/
theorem isRelaxedFor_reduceLayer_iff {D : DecisionDiagram n} {i : Fin n} {Y : Set (Fin n → ℝ)} :
    (D.reduceLayer i).IsRelaxedFor Y ↔ D.IsRelaxedFor Y := by simp

/-- Auxiliary bottom-up sweep applying `reduceLayer` sequentially from stage `m - 1` down to `0`
for any `m ≤ n`. -/
@[expose] def reduceDownFrom : ∀ (m : ℕ), m ≤ n → DecisionDiagram n → DecisionDiagram n
  | 0, _, D => D
  | m + 1, hm, D => reduceDownFrom m (Nat.le_of_succ_le hm) (D.reduceLayer ⟨m, hm⟩)

@[simp, grind =] lemma reduceDownFrom_zero (h0 : 0 ≤ n) (D : DecisionDiagram n) :
    reduceDownFrom 0 h0 D = D := rfl

@[simp, grind =] lemma reduceDownFrom_succ (m : ℕ) (hm : m + 1 ≤ n) (D : DecisionDiagram n) :
    reduceDownFrom (m + 1) hm D =
      reduceDownFrom m (Nat.le_of_succ_le hm) (D.reduceLayer ⟨m, hm⟩) := rfl

private lemma solutionSet_reduceDownFrom :
    ∀ (m : ℕ) (hm : m ≤ n) (D : DecisionDiagram n),
      (reduceDownFrom m hm D).solutionSet = D.solutionSet
  | 0, _, _ => rfl
  | m + 1, hm, D => by
    rw [reduceDownFrom_succ, solutionSet_reduceDownFrom m, solutionSet_reduceLayer]

private lemma layerWidth_reduceDownFrom_le :
    ∀ (m : ℕ) (hm : m ≤ n) (D : DecisionDiagram n) (k : Fin (n + 1)),
      (reduceDownFrom m hm D).layerWidth k ≤ D.layerWidth k
  | 0, _, _, _ => le_rfl
  | m + 1, hm, D, k =>
    (layerWidth_reduceDownFrom_le m (Nat.le_of_succ_le hm) (D.reduceLayer ⟨m, hm⟩) k).trans
      (D.layerWidth_reduceLayer_le ⟨m, hm⟩ k)

/-- Iterated bottom-up reduced decision diagram `Red(D)`, obtained by applying `reduceLayer`
sequentially from stage `n - 1` down to stage `0`. -/
@[expose] def reduce (D : DecisionDiagram n) : DecisionDiagram n := reduceDownFrom n le_rfl D

lemma reduce_def (D : DecisionDiagram n) : D.reduce = reduceDownFrom n le_rfl D := rfl

/-- Bottom-up reduction preserves the encoded binary solution set:
`D.reduce.solutionSet = D.solutionSet`. -/
@[simp, grind =] theorem solutionSet_reduce (D : DecisionDiagram n) :
    D.reduce.solutionSet = D.solutionSet :=
  solutionSet_reduceDownFrom n le_rfl D

/-- Bottom-up reduction never increases any layer width:
`D.reduce.layerWidth k ≤ D.layerWidth k`. -/
theorem layerWidth_reduce_le (D : DecisionDiagram n) (k : Fin (n + 1)) :
    D.reduce.layerWidth k ≤ D.layerWidth k :=
  layerWidth_reduceDownFrom_le n le_rfl D k

/-- Bottom-up reduction never increases the diagram width:
`D.reduce.width ≤ D.width`. -/
theorem width_reduce_le (D : DecisionDiagram n) : D.reduce.width ≤ D.width :=
  width_le_iff.mpr fun k ↦ (D.layerWidth_reduce_le k).trans (D.layerWidth_le_width k)

/-- Exactness for `Y` is preserved under bottom-up reduction `D.reduce`. -/
theorem isExactFor_reduce_iff {D : DecisionDiagram n} {Y : Set (Fin n → ℝ)} :
    D.reduce.IsExactFor Y ↔ D.IsExactFor Y := by simp

/-- Restrictedness for `Y` is preserved under bottom-up reduction `D.reduce`. -/
theorem isRestrictedFor_reduce_iff {D : DecisionDiagram n} {Y : Set (Fin n → ℝ)} :
    D.reduce.IsRestrictedFor Y ↔ D.IsRestrictedFor Y := by simp

/-- Relaxedness for `Y` is preserved under bottom-up reduction `D.reduce`. -/
theorem isRelaxedFor_reduce_iff {D : DecisionDiagram n} {Y : Set (Fin n → ℝ)} :
    D.reduce.IsRelaxedFor Y ↔ D.IsRelaxedFor Y := by simp

end BottomUpReduction

/-! ### Non-trivial benchmark witness for strict width reduction -/

section BenchmarkWitness

/-- Concrete unreduced depth-`2` decision diagram with twin nodes `false, true` in layer `1`
encoding the two-element binary solution set `{(0, 1), (1, 1)} ⊆ {0, 1}^2`: stage `0` branches to
`false` on label `0` and `true` on label `1`, while both layer-`1` nodes transition to the
terminal on label `1`. -/
@[expose] def unreducedTwinBDD : DecisionDiagram.{u} 2 where
  Layer k := if (k : ℕ) = 1 then ULift.{u} Bool else PUnit.{u + 1}
  fintypeLayer k := by split_ifs <;> infer_instance
  decidableEqLayer k := by split_ifs <;> infer_instance
  layerWitness k := if hk : (k : ℕ) = 1 then cast (ite_eq_left hk).symm (ULift.up false)
    else cast (ite_eq_right hk).symm PUnit.unit
  uniqueRoot := inferInstanceAs (Unique PUnit.{u + 1})
  uniqueTerminal := inferInstanceAs (Unique PUnit.{u + 1})
  ArcAt _ := ULift.{u} Bool
  fintypeArcAt _ := inferInstance
  decidableEqArcAt _ := inferInstance
  src {i} b :=
    if hi : (i.castSucc : ℕ) = 1 then cast (ite_eq_left hi).symm b
    else cast (ite_eq_right hi).symm PUnit.unit
  dst {i} b :=
    if hi : (i.succ : ℕ) = 1 then cast (ite_eq_left hi).symm b
    else cast (ite_eq_right hi).symm PUnit.unit
  arcLabel {i} b := if (i : ℕ) = 0 then b.down else true

/-- Layer `1` of `unreducedTwinBDD` has width `2`. -/
@[simp] theorem layerWidth_one_unreducedTwinBDD : (unreducedTwinBDD.{u}).layerWidth 1 = 2 := by
  change Fintype.card (ULift.{u} Bool) = 2
  rw [Fintype.card_ulift, Fintype.card_bool]

/-- The overall width of `unreducedTwinBDD` is `2`. -/
@[simp] theorem width_unreducedTwinBDD : (unreducedTwinBDD.{u}).width = 2 := by
  refine le_antisymm ?_
    (layerWidth_one_unreducedTwinBDD.symm.trans_le ((unreducedTwinBDD.{u}).layerWidth_le_width 1))
  rw [width_le_iff]
  intro k
  fin_cases k
  · exact (unreducedTwinBDD.{u}).layerWidth_zero.trans_le (by omega)
  · exact layerWidth_one_unreducedTwinBDD.le
  · exact (unreducedTwinBDD.{u}).layerWidth_last.trans_le (by omega)

/-- Explicit description of the two-element binary solution set encoded by `unreducedTwinBDD`. -/
theorem solutionSet_unreducedTwinBDD :
    (unreducedTwinBDD.{u}).solutionSet =
      { fun i : Fin 2 ↦ if i = 0 then 0 else 1, fun _ : Fin 2 ↦ 1 } := by
  ext y
  simp only [mem_solutionSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, rfl⟩
    cases hb : (p.arc 0).down
    · left
      funext i
      fin_cases i
      · change (if (p.arc 0).down then (1 : ℝ) else 0) = 0; rw [hb]; rfl
      · rfl
    · right
      funext i
      fin_cases i
      · change (if (p.arc 0).down then (1 : ℝ) else 0) = 1; rw [hb]; rfl
      · rfl
  · rintro (rfl | rfl)
    · refine ⟨{
        node := fun k ↦ if hk : (k : ℕ) = 1 then cast (ite_eq_left hk).symm (ULift.up false)
          else cast (ite_eq_right hk).symm PUnit.unit
        arc := fun _ ↦ ULift.up false
        src_arc := fun i ↦ by fin_cases i <;> rfl
        dst_arc := fun i ↦ by fin_cases i <;> rfl
      }, ?_⟩
      funext i; fin_cases i <;> rfl
    · refine ⟨{
        node := fun k ↦ if hk : (k : ℕ) = 1 then cast (ite_eq_left hk).symm (ULift.up true)
          else cast (ite_eq_right hk).symm PUnit.unit
        arc := fun _ ↦ ULift.up true
        src_arc := fun i ↦ by fin_cases i <;> rfl
        dst_arc := fun i ↦ by fin_cases i <;> rfl
      }, ?_⟩
      funext i; fin_cases i <;> rfl

/-- After bottom-up reduction, layer `1` of `unreducedTwinBDD` collapses to width `1`. -/
@[simp] theorem layerWidth_one_reduce_unreducedTwinBDD :
    (unreducedTwinBDD.{u}).reduce.layerWidth 1 = 1 := by
  let uFalse : (unreducedTwinBDD.{u}).Layer (1 : Fin 2).castSucc := ULift.up false
  let uTrue : (unreducedTwinBDD.{u}).Layer (1 : Fin 2).castSucc := ULift.up true
  have hSig : (unreducedTwinBDD.{u}).outgoingSig 1 uFalse =
      (unreducedTwinBDD.{u}).outgoingSig 1 uTrue :=
    Finset.ext fun bw ↦
      (mem_outgoingSig_iff (D := unreducedTwinBDD.{u}) (i := 1) (u := uFalse) (bw := bw)).trans
        ((Iff.intro (fun ⟨_, _, hLbl, hDst⟩ ↦ ⟨ULift.up true, rfl, hLbl, hDst⟩)
          (fun ⟨_, _, hLbl, hDst⟩ ↦ ⟨ULift.up false, rfl, hLbl, hDst⟩)).trans
          (mem_outgoingSig_iff (D := unreducedTwinBDD.{u}) (i := 1) (u := uTrue) (bw := bw)).symm)
  have hSub : Subsingleton ((unreducedTwinBDD.{u}).SigQuot 1) :=
    ⟨Quotient.ind₂ fun (a : ULift.{u} Bool) (b : ULift.{u} Bool) ↦ Quotient.sound (by
      change (unreducedTwinBDD.{u}).outgoingSig 1 a = (unreducedTwinBDD.{u}).outgoingSig 1 b
      cases a with | up a' => cases b with | up b' =>
      cases a' <;> cases b'
      · rfl
      · exact hSig
      · exact hSig.symm
      · rfl)⟩
  let _ : Unique ((unreducedTwinBDD.{u}).SigQuot 1) :=
    ⟨⟨Quotient.mk _ (ULift.up false)⟩, fun x ↦ hSub.elim x _⟩
  rw [reduce_def, reduceDownFrom_succ, reduceDownFrom_succ, reduceDownFrom_zero,
    layerWidth_reduceLayer_of_val_eq_zero _ _ rfl]
  have h1 : (⟨1, Nat.one_lt_two⟩ : Fin 2) = 1 := rfl
  have hCast : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  rw [h1, hCast, layerWidth_reduceLayer_self_of_pos _ 1 Nat.zero_lt_one]
  exact Fintype.card_unique

/-- Strict layer-width contraction under bottom-up reduction on `unreducedTwinBDD`, while
preserving the exact encoded binary solution set. -/
theorem layerWidth_reduce_unreducedTwinBDD_lt :
    (unreducedTwinBDD.{u}).reduce.layerWidth 1 < (unreducedTwinBDD.{u}).layerWidth 1 ∧
      (unreducedTwinBDD.{u}).reduce.solutionSet = (unreducedTwinBDD.{u}).solutionSet := by
  refine ⟨?_, (unreducedTwinBDD.{u}).solutionSet_reduce⟩
  rw [layerWidth_one_reduce_unreducedTwinBDD, layerWidth_one_unreducedTwinBDD]
  exact Nat.one_lt_two

/-- Strict overall diagram-width contraction
`unreducedTwinBDD.reduce.width < unreducedTwinBDD.width` under bottom-up reduction. -/
theorem width_reduce_unreducedTwinBDD_lt :
    (unreducedTwinBDD.{u}).reduce.width < (unreducedTwinBDD.{u}).width := by
  have hLe : (unreducedTwinBDD.{u}).reduce.width ≤ 1 := by
    rw [width_le_iff]
    intro k
    fin_cases k
    · exact (unreducedTwinBDD.{u}).reduce.layerWidth_zero.le
    · exact layerWidth_one_reduce_unreducedTwinBDD.le
    · exact (unreducedTwinBDD.{u}).reduce.layerWidth_last.le
  rw [width_unreducedTwinBDD]
  omega

end BenchmarkWitness

end DecisionDiagram

end Optimization
