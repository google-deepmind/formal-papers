module

public import PaperLib.Optimization.Bilevel.LayeredDAG
public import PaperLib.Optimization.Combinatorial.ShortestPath

/-!
# Multivalued Decision Diagrams: Foundations, Width Bounds, and Primal-Dual Bounds

Reusable infrastructure for multivalued decision diagrams (`MDD`) over arbitrary label and
weight types, bridging `MDD` directly to `Quiver`, `Optimization.Bilevel.LayeredDAG`, and
`Quiver.shortestPathDist` from `PaperLib.Optimization.Combinatorial.ShortestPath`.

## Main declarations

- `Optimization.DecisionDiagram.MDArc`, `Optimization.DecisionDiagram.MDD`,
  `Optimization.DecisionDiagram.MDD.IsWellFormed`,
  `Optimization.DecisionDiagram.MDD.IsFull`.
- `Optimization.DecisionDiagram.MDD.vertexFinset`, `Optimization.DecisionDiagram.MDD.Vertex`,
  `Optimization.DecisionDiagram.MDD.rootNode`, `Optimization.DecisionDiagram.MDD.termNode`,
  `Optimization.DecisionDiagram.MDD.Arrow`, `Optimization.DecisionDiagram.MDD.instQuiverVertex`,
  `Optimization.DecisionDiagram.MDD.arcWeight`, `Optimization.DecisionDiagram.MDD.toLayeredDAG`,
  `Optimization.DecisionDiagram.MDD.isConservativeWeight`.
- `Optimization.DecisionDiagram.MDD.layerWidth`, `Optimization.DecisionDiagram.MDD.width`,
  `Optimization.DecisionDiagram.MDD.totalNodes`,
  `Optimization.DecisionDiagram.MDD.totalNodes_le_of_isWellFormed`,
  `Optimization.DecisionDiagram.MDD.totalNodes_le_of_isFull`.
- `Optimization.DecisionDiagram.MDD.pathLabels`, `Optimization.DecisionDiagram.MDD.Sol`,
  `Optimization.DecisionDiagram.MDD.pathAssign`, `Optimization.DecisionDiagram.MDD.SolFn`,
  `Optimization.DecisionDiagram.MDD.shortestDist`, `Optimization.DecisionDiagram.MDD.shortestValue`,
  `Optimization.DecisionDiagram.probOptVal`, `Optimization.DecisionDiagram.MDD.IsRestricted`,
  `Optimization.DecisionDiagram.MDD.IsRelaxed`, `Optimization.DecisionDiagram.MDD.IsExact`.
- `Optimization.DecisionDiagram.MDD.IsRestricted.probOptVal_le_shortestValue`,
  `Optimization.DecisionDiagram.MDD.IsRelaxed.shortestValue_le_probOptVal`,
  `Optimization.DecisionDiagram.MDD.IsExact.shortestValue_eq_probOptVal`.
- `Optimization.DecisionDiagram.sampleExactMDD`, `Optimization.DecisionDiagram.sampleRelaxedMDD`,
  `Optimization.DecisionDiagram.sampleRestrictedMDD`,
  `Optimization.DecisionDiagram.exists_nontrivial_sampleMDD_separation`,
  `Optimization.DecisionDiagram.sampleBadMDD_not_isWellFormed`.

## References

* Isaac Rudich, Quentin Cappart, Louis-Martin Rousseau, *Peel-and-Bound: Generating Stronger
  Relaxed Bounds with Multivalued Decision Diagrams*, arXiv:2205.05216 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Optimization.DecisionDiagram

/-! ### Arcs, Layered MDD Carrier, and Well-Formedness -/

/-- A directed arc inside a multivalued decision diagram connecting node `src` to node `dst` with
variable assignment `label : L` and additive arc weight `val : K`. -/
@[ext]
structure MDArc (L K : Type*) where
  /-- Source node identifier on layer `i`. -/
  src : ℕ
  /-- Target node identifier on layer `i + 1`. -/
  dst : ℕ
  /-- Variable assignment label carried by the arc. -/
  label : L
  /-- Additive transition cost carried by the arc. -/
  val : K
deriving DecidableEq

section MDArcAPI
variable {L K : Type*}

/-- Definitional extensionality characterization for `MDArc`. -/
lemma mdArc_eq_iff (a b : MDArc L K) :
    a = b ↔ a.src = b.src ∧ a.dst = b.dst ∧ a.label = b.label ∧ a.val = b.val := by
  cases a; cases b; simp [MDArc.ext_iff]

@[simp] lemma mdArc_src_mk (s t : ℕ) (l : L) (k : K) :
    (MDArc.mk s t l k).src = s := rfl

@[simp] lemma mdArc_dst_mk (s t : ℕ) (l : L) (k : K) :
    (MDArc.mk s t l k).dst = t := rfl

@[simp] lemma mdArc_label_mk (s t : ℕ) (l : L) (k : K) :
    (MDArc.mk s t l k).label = l := rfl

@[simp] lemma mdArc_val_mk (s t : ℕ) (l : L) (k : K) :
    (MDArc.mk s t l k).val = k := rfl
end MDArcAPI

/-- A layered multivalued decision diagram (`MDD`) on `n + 1` layers (`0` through `n`), spanning
active layers from `rootLayer` to `termLayer`, with distinguished `root` and `terminal` node
identifiers, layer node sets `nodes`, and forward inter-layer arc sets `arcs`. -/
@[ext]
structure MDD (n : ℕ) (L K : Type*) where
  /-- Layer index of the unique root node. -/
  rootLayer : Fin (n + 1)
  /-- Layer index of the unique terminal node. -/
  termLayer : Fin (n + 1)
  /-- Node identifier of the root node on `rootLayer`. -/
  root : ℕ
  /-- Node identifier of the terminal node on `termLayer`. -/
  terminal : ℕ
  /-- Finite set of node identifiers present at each layer `i : Fin (n + 1)`. -/
  nodes : Fin (n + 1) → Finset ℕ
  /-- Finite set of directed arcs from layer `i.castSucc` to layer `i.succ`. -/
  arcs : Fin n → Finset (MDArc L K)

namespace MDD

section WellFormed
variable {n : ℕ} {L K : Type*}

/-- Well-formedness of a layered multivalued decision diagram `M`: `rootLayer ≤ termLayer`,
`rootLayer` contains solely `{M.root}`, `termLayer` contains solely `{M.terminal}`, layers outside
`[rootLayer, termLayer]` are empty, and every arc connects registered nodes on adjacent layers. -/
def IsWellFormed (M : MDD n L K) : Prop :=
  M.rootLayer ≤ M.termLayer ∧
    M.nodes M.rootLayer = {M.root} ∧
    M.nodes M.termLayer = {M.terminal} ∧
    (∀ i : Fin (n + 1), i < M.rootLayer ∨ M.termLayer < i → M.nodes i = ∅) ∧
    (∀ i : Fin n, ∀ a ∈ M.arcs i, a.src ∈ M.nodes i.castSucc ∧ a.dst ∈ M.nodes i.succ)

/-- Definitional equality for `MDD.IsWellFormed`. -/
lemma isWellFormed_def (M : MDD n L K) :
    M.IsWellFormed = (M.rootLayer ≤ M.termLayer ∧
      M.nodes M.rootLayer = {M.root} ∧
      M.nodes M.termLayer = {M.terminal} ∧
      (∀ i : Fin (n + 1), i < M.rootLayer ∨ M.termLayer < i → M.nodes i = ∅) ∧
      (∀ i : Fin n, ∀ a ∈ M.arcs i, a.src ∈ M.nodes i.castSucc ∧ a.dst ∈ M.nodes i.succ)) := rfl

/-- Characterization of `MDD.IsWellFormed`. -/
@[simp, grind =] lemma isWellFormed_iff (M : MDD n L K) :
    M.IsWellFormed ↔ M.rootLayer ≤ M.termLayer ∧
      M.nodes M.rootLayer = {M.root} ∧
      M.nodes M.termLayer = {M.terminal} ∧
      (∀ i : Fin (n + 1), i < M.rootLayer ∨ M.termLayer < i → M.nodes i = ∅) ∧
      (∀ i : Fin n, ∀ a ∈ M.arcs i, a.src ∈ M.nodes i.castSucc ∧ a.dst ∈ M.nodes i.succ) :=
  Iff.rfl

/-- Full-span predicate: `M` is well-formed with root at layer `0` and terminal at layer `n`. -/
def IsFull (M : MDD n L K) : Prop :=
  M.IsWellFormed ∧ M.rootLayer = 0 ∧ M.termLayer = ⟨n, Nat.lt_succ_self n⟩

/-- Definitional equality for `MDD.IsFull`. -/
lemma isFull_def (M : MDD n L K) :
    M.IsFull = (M.IsWellFormed ∧ M.rootLayer = 0 ∧ M.termLayer = ⟨n, Nat.lt_succ_self n⟩) := rfl

/-- Characterization of `MDD.IsFull`. -/
@[simp, grind =] lemma isFull_iff (M : MDD n L K) :
    M.IsFull ↔ M.IsWellFormed ∧ M.rootLayer = 0 ∧ M.termLayer = ⟨n, Nat.lt_succ_self n⟩ :=
  Iff.rfl

lemma IsFull.isWellFormed {M : MDD n L K} (h : M.IsFull) : M.IsWellFormed := h.1

lemma IsFull.rootLayer_eq {M : MDD n L K} (h : M.IsFull) : M.rootLayer = 0 := h.2.1

lemma IsFull.termLayer_eq {M : MDD n L K} (h : M.IsFull) :
    M.termLayer = ⟨n, Nat.lt_succ_self n⟩ := h.2.2

lemma IsWellFormed.rootLayer_le {M : MDD n L K} (h : M.IsWellFormed) :
    M.rootLayer ≤ M.termLayer := h.1

lemma IsWellFormed.root_mem {M : MDD n L K} (h : M.IsWellFormed) :
    M.root ∈ M.nodes M.rootLayer := by rw [h.2.1]; exact Finset.mem_singleton_self _

lemma IsWellFormed.terminal_mem {M : MDD n L K} (h : M.IsWellFormed) :
    M.terminal ∈ M.nodes M.termLayer := by rw [h.2.2.1]; exact Finset.mem_singleton_self _

lemma IsWellFormed.card_nodes_rootLayer {M : MDD n L K} (h : M.IsWellFormed) :
    (M.nodes M.rootLayer).card = 1 := by rw [h.2.1, Finset.card_singleton]

lemma IsWellFormed.card_nodes_termLayer {M : MDD n L K} (h : M.IsWellFormed) :
    (M.nodes M.termLayer).card = 1 := by rw [h.2.2.1, Finset.card_singleton]

lemma IsWellFormed.nodes_eq_empty_of_lt {M : MDD n L K} (h : M.IsWellFormed)
    {i : Fin (n + 1)} (hi : i < M.rootLayer) : M.nodes i = ∅ :=
  h.2.2.2.1 i (.inl hi)

lemma IsWellFormed.nodes_eq_empty_of_gt {M : MDD n L K} (h : M.IsWellFormed)
    {i : Fin (n + 1)} (hi : M.termLayer < i) : M.nodes i = ∅ :=
  h.2.2.2.1 i (.inr hi)

lemma IsWellFormed.src_mem {M : MDD n L K} (h : M.IsWellFormed) {i : Fin n} {a : MDArc L K}
    (ha : a ∈ M.arcs i) : a.src ∈ M.nodes i.castSucc := (h.2.2.2.2 i a ha).1

lemma IsWellFormed.dst_mem {M : MDD n L K} (h : M.IsWellFormed) {i : Fin n} {a : MDArc L K}
    (ha : a ∈ M.arcs i) : a.dst ∈ M.nodes i.succ := (h.2.2.2.2 i a ha).2

lemma IsWellFormed.arcs_eq_empty_of_lt {M : MDD n L K} (h : M.IsWellFormed)
    {i : Fin n} (hi : i.castSucc < M.rootLayer) : M.arcs i = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
    have hs := h.src_mem ha
    rw [h.nodes_eq_empty_of_lt hi] at hs
    exact Finset.notMem_empty _ hs

lemma IsWellFormed.arcs_eq_empty_of_ge {M : MDD n L K} (h : M.IsWellFormed)
    {i : Fin n} (hi : M.termLayer ≤ i.castSucc) : M.arcs i = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
    have hd := h.dst_mem ha
    have hgt : M.termLayer < i.succ := lt_of_le_of_lt hi (Fin.castSucc_lt_succ (i := i))
    rw [h.nodes_eq_empty_of_gt hgt] at hd
    exact Finset.notMem_empty _ hd
end WellFormed

/-! ### Vertex Set, Quiver Representation, and `LayeredDAG` Bridge -/

section QuiverRep
variable {n : ℕ} {L K : Type*}

/-- Finite ambient vertex set of `M`, collecting the root pair `(M.rootLayer, M.root)`, the
terminal pair `(M.termLayer, M.terminal)`, all layer nodes `(i, u)`, and all arc endpoints
`(i.castSucc, a.src)` and `(i.succ, a.dst)` so arrows always connect valid vertices even when `M`
is not well-formed. -/
noncomputable def vertexFinset (M : MDD n L K) : Finset (Fin (n + 1) × ℕ) := by
  classical
  exact insert (M.rootLayer, M.root) (insert (M.termLayer, M.terminal)
    ((Finset.univ.biUnion fun i : Fin (n + 1) ↦ (M.nodes i).image (i, ·)) ∪
      (Finset.univ.biUnion fun i : Fin n ↦
        (M.arcs i).image (fun a ↦ (i.castSucc, a.src)) ∪
        (M.arcs i).image (fun a ↦ (i.succ, a.dst)))))

/-- Definitional formula for `MDD.vertexFinset`. -/
lemma vertexFinset_def (M : MDD n L K) :
    M.vertexFinset = (by
      classical
      exact insert (M.rootLayer, M.root) (insert (M.termLayer, M.terminal)
        ((Finset.univ.biUnion fun i : Fin (n + 1) ↦ (M.nodes i).image (i, ·)) ∪
          (Finset.univ.biUnion fun i : Fin n ↦
            (M.arcs i).image (fun a ↦ (i.castSucc, a.src)) ∪
            (M.arcs i).image (fun a ↦ (i.succ, a.dst)))))) := rfl

lemma root_mem_vertexFinset (M : MDD n L K) : (M.rootLayer, M.root) ∈ M.vertexFinset := by
  classical
  rw [vertexFinset_def]; exact Finset.mem_insert_self _ _

lemma terminal_mem_vertexFinset (M : MDD n L K) : (M.termLayer, M.terminal) ∈ M.vertexFinset := by
  classical
  rw [vertexFinset_def]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

lemma mem_vertexFinset_of_mem_nodes (M : MDD n L K) {i : Fin (n + 1)} {u : ℕ}
    (hu : u ∈ M.nodes i) : (i, u) ∈ M.vertexFinset := by
  classical
  rw [vertexFinset_def]
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_))
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩

lemma arc_src_mem_vertexFinset (M : MDD n L K) {i : Fin n} {a : MDArc L K}
    (ha : a ∈ M.arcs i) : (i.castSucc, a.src) ∈ M.vertexFinset := by
  classical
  rw [vertexFinset_def]
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_))
  exact Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)⟩

lemma arc_dst_mem_vertexFinset (M : MDD n L K) {i : Fin n} {a : MDArc L K}
    (ha : a ∈ M.arcs i) : (i.succ, a.dst) ∈ M.vertexFinset := by
  classical
  rw [vertexFinset_def]
  refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_))
  exact Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)⟩

/-- The finite vertex subtype of `M`, carrying `(layer, nodeId) ∈ M.vertexFinset`. -/
def Vertex (M : MDD n L K) : Type := { v : Fin (n + 1) × ℕ // v ∈ M.vertexFinset }

/-- `MDD.Vertex M` is a finite type. -/
noncomputable instance instFintypeVertex (M : MDD n L K) : Fintype M.Vertex :=
  Finset.Subtype.fintype M.vertexFinset

/-- `MDD.Vertex M` has decidable equality. -/
instance instDecidableEqVertex (M : MDD n L K) : DecidableEq M.Vertex :=
  inferInstanceAs (DecidableEq { v : Fin (n + 1) × ℕ // v ∈ M.vertexFinset })

/-- The root vertex `(M.rootLayer, M.root)` in `M.Vertex`. -/
def rootNode (M : MDD n L K) : M.Vertex := ⟨(M.rootLayer, M.root), M.root_mem_vertexFinset⟩

/-- The terminal vertex `(M.termLayer, M.terminal)` in `M.Vertex`. -/
def termNode (M : MDD n L K) : M.Vertex := ⟨(M.termLayer, M.terminal), M.terminal_mem_vertexFinset⟩

@[simp, grind =] lemma rootNode_val (M : MDD n L K) :
    M.rootNode.val = (M.rootLayer, M.root) := rfl

@[simp, grind =] lemma termNode_val (M : MDD n L K) :
    M.termNode.val = (M.termLayer, M.terminal) := rfl

/-- Directed arrows in `M` from `u : M.Vertex` to `v : M.Vertex`: a layer step `i : Fin n` and
an arc `a ∈ M.arcs i` matching `(i.castSucc, a.src) = u.val` and `(i.succ, a.dst) = v.val`. -/
def Arrow (M : MDD n L K) (u v : M.Vertex) : Type _ :=
  { p : Σ i : Fin n, M.arcs i //
      (p.1.castSucc, p.2.val.src) = u.val ∧ (p.1.succ, p.2.val.dst) = v.val }

/-- `MDD.Arrow M u v` is finite for arbitrary label and weight types `L` and `K`. -/
instance instFintypeArrow (M : MDD n L K) (u v : M.Vertex) : Fintype (M.Arrow u v) := by
  classical
  exact Subtype.fintype _

/-- Canonical `Quiver` instance on `M.Vertex` using `M.Arrow`. -/
instance instQuiverVertex (M : MDD n L K) : Quiver M.Vertex where
  Hom := M.Arrow

/-- `u ⟶ v` in `M` is finite for arbitrary label and weight types `L` and `K`. -/
instance instFiniteHom (M : MDD n L K) (u v : M.Vertex) : Finite (u ⟶ v) :=
  inferInstanceAs (Finite (M.Arrow u v))

/-- Construct an arrow `u ⟶ v` in `M` from a step `i : Fin n` and an arc `a ∈ M.arcs i` whose
layer-augmented endpoints equal `u.val` and `v.val`. -/
def Arrow.mk' {M : MDD n L K} {u v : M.Vertex} (i : Fin n) (a : MDArc L K) (ha : a ∈ M.arcs i)
    (hsrc : (i.castSucc, a.src) = u.val) (hdst : (i.succ, a.dst) = v.val) : u ⟶ v :=
  ⟨⟨i, ⟨a, ha⟩⟩, hsrc, hdst⟩

/-- The layer step `i : Fin n` traversed by an arrow `e : u ⟶ v`. -/
def arrowStep {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) : Fin n := e.val.1

/-- The underlying `MDArc L K` carried by an arrow `e : u ⟶ v`. -/
def arrowArc {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) : MDArc L K := e.val.2.val

/-- The variable label carried by an arrow `e : u ⟶ v`. -/
def arrowLabel {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) : L := e.val.2.val.label

/-- The additive transition weight carried by an arrow `e : u ⟶ v`. -/
def arrowVal {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) : K := e.val.2.val.val

/-- Arc weight assignment for `Quiver` shortest-path algorithms. -/
def arcWeight (M : MDD n L K) {u v : M.Vertex} (e : u ⟶ v) : K := e.val.2.val.val

lemma arrowStep_def {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    M.arrowStep e = e.val.1 := rfl

lemma arrowArc_def {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    M.arrowArc e = e.val.2.val := rfl

lemma arrowLabel_def {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    M.arrowLabel e = e.val.2.val.label := rfl

lemma arrowVal_def {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    M.arrowVal e = e.val.2.val.val := rfl

lemma arcWeight_def {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    M.arcWeight e = e.val.2.val.val := rfl

@[simp, grind =] lemma arrowStep_mk' {M : MDD n L K} {u v : M.Vertex} (i : Fin n) (a : MDArc L K)
    (ha : a ∈ M.arcs i) (hsrc : (i.castSucc, a.src) = u.val) (hdst : (i.succ, a.dst) = v.val) :
    M.arrowStep (Arrow.mk' i a ha hsrc hdst) = i := rfl

@[simp, grind =] lemma arrowArc_mk' {M : MDD n L K} {u v : M.Vertex} (i : Fin n) (a : MDArc L K)
    (ha : a ∈ M.arcs i) (hsrc : (i.castSucc, a.src) = u.val) (hdst : (i.succ, a.dst) = v.val) :
    M.arrowArc (Arrow.mk' i a ha hsrc hdst) = a := rfl

@[simp, grind =] lemma arrowLabel_mk' {M : MDD n L K} {u v : M.Vertex} (i : Fin n) (a : MDArc L K)
    (ha : a ∈ M.arcs i) (hsrc : (i.castSucc, a.src) = u.val) (hdst : (i.succ, a.dst) = v.val) :
    M.arrowLabel (Arrow.mk' i a ha hsrc hdst) = a.label := rfl

@[simp, grind =] lemma arrowVal_mk' {M : MDD n L K} {u v : M.Vertex} (i : Fin n) (a : MDArc L K)
    (ha : a ∈ M.arcs i) (hsrc : (i.castSucc, a.src) = u.val) (hdst : (i.succ, a.dst) = v.val) :
    M.arrowVal (Arrow.mk' i a ha hsrc hdst) = a.val := rfl

@[simp, grind =] lemma arcWeight_mk' {M : MDD n L K} {u v : M.Vertex} (i : Fin n) (a : MDArc L K)
    (ha : a ∈ M.arcs i) (hsrc : (i.castSucc, a.src) = u.val) (hdst : (i.succ, a.dst) = v.val) :
    M.arcWeight (Arrow.mk' i a ha hsrc hdst) = a.val := rfl

@[simp, grind =] lemma arrowArc_label {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    (M.arrowArc e).label = M.arrowLabel e := rfl

@[simp, grind =] lemma arrowArc_val {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    (M.arrowArc e).val = M.arrowVal e := rfl

@[simp, grind =] lemma arcWeight_eq_arrowVal {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    M.arcWeight e = M.arrowVal e := rfl

lemma arrowLabel_eq_arrowArc_label {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    M.arrowLabel e = (M.arrowArc e).label := rfl

lemma arrowVal_eq_arrowArc_val {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    M.arrowVal e = (M.arrowArc e).val := rfl

lemma arrowArc_mem {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    M.arrowArc e ∈ M.arcs (M.arrowStep e) := e.val.2.property

lemma arrow_castSucc_src {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    ((M.arrowStep e).castSucc, (M.arrowArc e).src) = u.val := e.property.1

lemma arrow_succ_dst {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    ((M.arrowStep e).succ, (M.arrowArc e).dst) = v.val := e.property.2

/-- Every arrow `e : u ⟶ v` in `M` advances the layer index by exactly `1`. -/
lemma arrow_layer_succ {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) :
    v.val.1.val = u.val.1.val + 1 := by
  have hu : (M.arrowStep e).castSucc = u.val.1 := congrArg Prod.fst e.property.1
  have hv : (M.arrowStep e).succ = v.val.1 := congrArg Prod.fst e.property.2
  rw [← hv, ← hu, Fin.val_succ, Fin.val_castSucc]

/-- Every arrow `e : u ⟶ v` strictly increases the layer index. -/
lemma arrow_layer_lt {M : MDD n L K} {u v : M.Vertex} (e : u ⟶ v) : u.val.1.val < v.val.1.val := by
  rw [arrow_layer_succ e]; exact Nat.lt_succ_self _

/-- For any directed walk `p : Quiver.Path u v` in `M`, `u.val.1.val + p.length = v.val.1.val`. -/
theorem path_length_add_layer {M : MDD n L K} {u v : M.Vertex} (p : Quiver.Path u v) :
    u.val.1.val + p.length = v.val.1.val := by
  induction p with
  | nil => simp
  | cons _ e ih => rw [Quiver.Path.length_cons, ← Nat.add_assoc, ih, arrow_layer_succ e]

/-- Every closed walk `p : Quiver.Path u u` in `M` is `Quiver.Path.nil`. -/
theorem path_self_eq_nil {M : MDD n L K} {u : M.Vertex} (p : Quiver.Path u u) :
    p = Quiver.Path.nil :=
  Quiver.Path.eq_nil_of_length_zero p (by have h := path_length_add_layer p; omega)

/-- Any additive weight assignment on `M.Vertex` is automatically conservative because `M` admits
no non-trivial directed cycles. -/
theorem isConservativeWeight (M : MDD n L K) [AddCommMonoid K] [Preorder K] :
    Quiver.IsConservativeWeight M.arcWeight := fun u p ↦ by
  rw [path_self_eq_nil p, Quiver.Path.addWeight_nil]

/-- Bridge to `Optimization.Bilevel.LayeredDAG` whenever `M.rootLayer < M.termLayer`. -/
def toLayeredDAG (M : MDD n L K) (h : M.rootLayer < M.termLayer) :
    Optimization.Bilevel.LayeredDAG M.Arrow where
  root := M.rootNode
  sink := M.termNode
  layer v := v.val.1.val
  layer_lt e := arrow_layer_lt e
  root_lt_sink := h

@[simp, grind =] lemma toLayeredDAG_root (M : MDD n L K) (h : M.rootLayer < M.termLayer) :
    (M.toLayeredDAG h).root = M.rootNode := rfl

@[simp, grind =] lemma toLayeredDAG_sink (M : MDD n L K) (h : M.rootLayer < M.termLayer) :
    (M.toLayeredDAG h).sink = M.termNode := rfl

@[simp, grind =] lemma toLayeredDAG_layer (M : MDD n L K) (h : M.rootLayer < M.termLayer)
    (v : M.Vertex) : (M.toLayeredDAG h).layer v = v.val.1.val := rfl
end QuiverRep

/-! ### Width and Node Count Bounds -/

section WidthBounds
variable {n : ℕ} {L K : Type*}

/-- Number of registered nodes on layer `i : Fin (n + 1)` of `M`. -/
def layerWidth (M : MDD n L K) (i : Fin (n + 1)) : ℕ := (M.nodes i).card

lemma layerWidth_def (M : MDD n L K) (i : Fin (n + 1)) :
    M.layerWidth i = (M.nodes i).card := rfl

/-- Maximum layer width `w(M) = max_i |M.nodes i|` across all layers of `M`. -/
def width (M : MDD n L K) : ℕ := Finset.univ.sup M.layerWidth

lemma width_def (M : MDD n L K) : M.width = Finset.univ.sup M.layerWidth := rfl

/-- Total number of registered nodes `∑ i, |M.nodes i|` across all `n + 1` layers of `M`. -/
def totalNodes (M : MDD n L K) : ℕ := ∑ i : Fin (n + 1), (M.nodes i).card

lemma totalNodes_def (M : MDD n L K) :
    M.totalNodes = ∑ i : Fin (n + 1), (M.nodes i).card := rfl

lemma layerWidth_le_width (M : MDD n L K) (i : Fin (n + 1)) : M.layerWidth i ≤ M.width :=
  Finset.le_sup (Finset.mem_univ i)

lemma card_nodes_le_width (M : MDD n L K) (i : Fin (n + 1)) : (M.nodes i).card ≤ M.width :=
  M.layerWidth_le_width i

/-- **Node-count bound for well-formed MDDs**: if `M` is well-formed with
`M.rootLayer < M.termLayer` and width `M.width ≤ w`, then
`M.totalNodes ≤ (M.termLayer.val - M.rootLayer.val - 1) * w + 2`. -/
theorem totalNodes_le_of_isWellFormed {M : MDD n L K} (hwf : M.IsWellFormed)
    (hlt : M.rootLayer < M.termLayer) {w : ℕ} (hw : M.width ≤ w) :
    M.totalNodes ≤ (M.termLayer.val - M.rootLayer.val - 1) * w + 2 := by
  let S : Finset (Fin (n + 1)) := Finset.Ioo M.rootLayer M.termLayer
  have hdisj : Disjoint ({M.rootLayer, M.termLayer} : Finset (Fin (n + 1))) S := by
    rw [Finset.disjoint_left]
    intro i hi hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [S, Finset.mem_Ioo] at hS
    rcases hi with rfl | rfl
    · exact lt_irrefl _ hS.1
    · exact lt_irrefl _ hS.2
  have hsum_split : M.totalNodes =
      ∑ i ∈ ({M.rootLayer, M.termLayer} : Finset (Fin (n + 1))) ∪ S, (M.nodes i).card := by
    rw [totalNodes_def]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, S, Finset.mem_Ioo,
      not_or, not_and, not_lt] at hi
    rcases lt_or_gt_of_ne hi.1.1 with h1 | h1
    · rw [hwf.nodes_eq_empty_of_lt h1, Finset.card_empty]
    · have h2 : M.termLayer < i := lt_of_le_of_ne (hi.2 h1) (Ne.symm hi.1.2)
      rw [hwf.nodes_eq_empty_of_gt h2, Finset.card_empty]
  have hS_sum : ∑ i ∈ S, (M.nodes i).card ≤ (M.termLayer.val - M.rootLayer.val - 1) * w := by
    calc ∑ i ∈ S, (M.nodes i).card
        ≤ ∑ _ ∈ S, w := Finset.sum_le_sum fun i _ ↦ (M.card_nodes_le_width i).trans hw
      _ = S.card * w := Finset.sum_const w
      _ = (M.termLayer.val - M.rootLayer.val - 1) * w := by simp [S, Fin.card_Ioo]
  have hrt_sum :
      ∑ i ∈ ({M.rootLayer, M.termLayer} : Finset (Fin (n + 1))), (M.nodes i).card = 2 := by
    rw [Finset.sum_pair hlt.ne, hwf.card_nodes_rootLayer, hwf.card_nodes_termLayer]
  rw [hsum_split, Finset.sum_union hdisj, hrt_sum, Nat.add_comm]
  exact Nat.add_le_add_right hS_sum 2

/-- **Full-MDD node-count bound**: if `0 < n`, `M.IsFull`, and `M.width ≤ w`, then
`M.totalNodes ≤ (n - 1) * w + 2`. -/
theorem totalNodes_le_of_isFull {M : MDD n L K} (hfull : M.IsFull) (hn : 0 < n)
    {w : ℕ} (hw : M.width ≤ w) :
    M.totalNodes ≤ (n - 1) * w + 2 := by
  have hlt : M.rootLayer < M.termLayer := by
    change M.rootLayer.val < M.termLayer.val
    rw [hfull.rootLayer_eq, hfull.termLayer_eq]
    exact hn
  have h := totalNodes_le_of_isWellFormed hfull.isWellFormed hlt hw
  simpa [hfull.rootLayer_eq, hfull.termLayer_eq] using h

/-- **Root-offset node-count bound**: if `M` is well-formed with `1 ≤ M.rootLayer.val`,
`M.termLayer.val = n`, and `M.rootLayer < M.termLayer`, then
`M.totalNodes ≤ (n - M.rootLayer.val - 1) * w + 2 ≤ (n - 2) * w + 2`. -/
theorem totalNodes_le_of_rootLayer_ge_one {M : MDD n L K} (hwf : M.IsWellFormed)
    (hroot : 1 ≤ M.rootLayer.val) (hterm : M.termLayer.val = n) (hlt : M.rootLayer < M.termLayer)
    {w : ℕ} (hw : M.width ≤ w) :
    M.totalNodes ≤ (n - M.rootLayer.val - 1) * w + 2 ∧
      (n - M.rootLayer.val - 1) * w + 2 ≤ (n - 2) * w + 2 := by
  refine ⟨?_, ?_⟩
  · simpa [hterm] using totalNodes_le_of_isWellFormed hwf hlt hw
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right w (by omega)) 2

end WidthBounds

/-! ### Path Labels, Assignments, Shortest Paths, and Restricted / Relaxed / Exact MDDs -/

section Solutions
variable {n : ℕ} {L K : Type*}

/-- Sequence of variable assignment labels traversed along a directed walk `p : Quiver.Path u v`. -/
def pathLabels (M : MDD n L K) : ∀ {u v : M.Vertex}, Quiver.Path u v → List L
  | _, _, .nil => []
  | _, _, .cons p e => M.pathLabels p ++ [M.arrowLabel e]

@[simp, grind =] lemma pathLabels_nil (M : MDD n L K) (u : M.Vertex) :
    M.pathLabels (Quiver.Path.nil : Quiver.Path u u) = [] := by simp [pathLabels]

@[simp, grind =] lemma pathLabels_cons (M : MDD n L K) {u v w : M.Vertex}
    (p : Quiver.Path u v) (e : v ⟶ w) :
    M.pathLabels (p.cons e) = M.pathLabels p ++ [M.arrowLabel e] := by simp [pathLabels]

@[simp] lemma pathLabels_comp (M : MDD n L K) {u v w : M.Vertex}
    (p : Quiver.Path u v) (q : Quiver.Path v w) :
    M.pathLabels (p.comp q) = M.pathLabels p ++ M.pathLabels q := by
  induction q with
  | nil => simp
  | cons q e ih => simp [ih]

/-- Length of `M.pathLabels p` equals `v.val.1.val - u.val.1.val`. -/
@[simp] lemma pathLabels_length (M : MDD n L K) {u v : M.Vertex} (p : Quiver.Path u v) :
    (M.pathLabels p).length = v.val.1.val - u.val.1.val := by
  have hlen : (M.pathLabels p).length = p.length := by
    induction p with
    | nil => simp
    | cons _ _ ih => simp [ih]
  have hlayer := path_length_add_layer p
  omega

/-- Set of variable-label lists represented by root-to-terminal directed walks in `M`. -/
def Sol (M : MDD n L K) : Set (List L) :=
  Set.range fun p : Quiver.Path M.rootNode M.termNode ↦ M.pathLabels p

lemma sol_def (M : MDD n L K) :
    M.Sol = Set.range fun p : Quiver.Path M.rootNode M.termNode ↦ M.pathLabels p := rfl

@[simp, grind =] lemma mem_sol_iff (M : MDD n L K) {xs : List L} :
    xs ∈ M.Sol ↔ ∃ p : Quiver.Path M.rootNode M.termNode, M.pathLabels p = xs := Iff.rfl

/-- Variable assignment `Fin n → L` read off from a root-to-terminal walk in a full MDD. -/
def pathAssign (M : MDD n L K) (hFull : M.IsFull)
    (p : Quiver.Path M.rootNode M.termNode) : Fin n → L :=
  fun i ↦ (M.pathLabels p)[i.val]'(by
    rw [pathLabels_length, termNode_val, rootNode_val, hFull.termLayer_eq, hFull.rootLayer_eq]
    simp)

lemma pathAssign_def (M : MDD n L K) (hFull : M.IsFull)
    (p : Quiver.Path M.rootNode M.termNode) :
    M.pathAssign hFull p = fun i : Fin n ↦ (M.pathLabels p)[i.val]'(by
      rw [pathLabels_length, termNode_val, rootNode_val, hFull.termLayer_eq, hFull.rootLayer_eq]
      simp) := rfl

@[simp] lemma ofFn_pathAssign (M : MDD n L K) (hFull : M.IsFull)
    (p : Quiver.Path M.rootNode M.termNode) :
    List.ofFn (M.pathAssign hFull p) = M.pathLabels p := by
  apply List.ext_getElem
  · rw [List.length_ofFn, pathLabels_length, termNode_val, rootNode_val,
      hFull.termLayer_eq, hFull.rootLayer_eq]
    simp
  · intro i hi1 hi2
    simp [pathAssign]

/-- Set of full-length variable assignments `Fin n → L` encoded by root-to-terminal walks. -/
def SolFn (M : MDD n L K) : Set (Fin n → L) := { x | List.ofFn x ∈ M.Sol }

lemma solFn_def (M : MDD n L K) : M.SolFn = { x | List.ofFn x ∈ M.Sol } := rfl

/-- Characterization of `x ∈ M.SolFn` in terms of `M.pathAssign` for full MDDs. -/
theorem mem_solFn_iff (M : MDD n L K) (hFull : M.IsFull) {x : Fin n → L} :
    x ∈ M.SolFn ↔ ∃ p : Quiver.Path M.rootNode M.termNode, M.pathAssign hFull p = x := by
  simp only [SolFn, Set.mem_ofPred_eq, mem_sol_iff]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, List.ofFn_injective ?_⟩
    rw [ofFn_pathAssign, hp]
  · rintro ⟨p, rfl⟩
    exact ⟨p, (ofFn_pathAssign M hFull p).symm⟩

section ShortestPaths
variable [AddCommMonoid K]

/-- Shortest-path distance in `WithTop K` from `M.rootNode` to `u : M.Vertex`
under `M.arcWeight`. -/
noncomputable def shortestDist [LE K] (M : MDD n L K) (u : M.Vertex) : WithTop K :=
  Quiver.shortestPathDist M.arcWeight M.rootNode u

lemma shortestDist_def [LE K] (M : MDD n L K) (u : M.Vertex) :
    M.shortestDist u = Quiver.shortestPathDist M.arcWeight M.rootNode u := rfl

/-- Optimal shortest-path value `z*(M)` in `WithTop K` from `M.rootNode` to `M.termNode`. -/
noncomputable def shortestValue [LE K] (M : MDD n L K) : WithTop K :=
  M.shortestDist M.termNode

lemma shortestValue_def [LE K] (M : MDD n L K) :
    M.shortestValue = M.shortestDist M.termNode := rfl

section ShortestPathOrdered
variable [LinearOrder K] [IsOrderedAddMonoid K]

/-- Any root-to-terminal walk weight bounds `M.shortestValue` from above. -/
theorem shortestValue_le_pathWeight (M : MDD n L K)
    (p : Quiver.Path M.rootNode M.termNode) :
    M.shortestValue ≤ ((p.addWeight M.arcWeight : K) : WithTop K) :=
  M.isConservativeWeight.shortestPathDist_le_addWeight p

/-- Whenever `M.termNode` is reachable from `M.rootNode`, `M.shortestValue` is attained by a
root-to-terminal walk. -/
theorem exists_path_addWeight_eq_shortestValue (M : MDD n L K)
    (hreach : Nonempty (Quiver.Path M.rootNode M.termNode)) :
    ∃ p : Quiver.Path M.rootNode M.termNode,
      ((p.addWeight M.arcWeight : K) : WithTop K) = M.shortestValue := by
  obtain ⟨p, -, -, hp⟩ :=
    M.isConservativeWeight.exists_lt_card_addWeight_eq_shortestPathDist hreach
  exact ⟨p, hp⟩

/-- `M.shortestDist u = ⊤` if and only if no walk from `M.rootNode` to `u` exists. -/
@[simp, grind =] theorem shortestDist_eq_top_iff (M : MDD n L K) {u : M.Vertex} :
    M.shortestDist u = ⊤ ↔ IsEmpty (Quiver.Path M.rootNode u) :=
  M.isConservativeWeight.shortestPathDist_eq_top_iff

/-- `M.shortestValue = ⊤` if and only if no root-to-terminal walk exists. -/
@[simp, grind =] theorem shortestValue_eq_top_iff (M : MDD n L K) :
    M.shortestValue = ⊤ ↔ IsEmpty (Quiver.Path M.rootNode M.termNode) :=
  M.shortestDist_eq_top_iff
end ShortestPathOrdered
end ShortestPaths

end Solutions

end MDD

/-! ### Optimal Objective Value and Restricted / Relaxed / Exact MDD Bounds -/

section ProblemOpt
variable {X K : Type*} [LE K]

/-- Optimal objective value in `WithTop K` of minimizing `obj : X → K` over `feasible : Set X`,
defined as the greatest lower bound of `{ ((obj x : K) : WithTop K) | x ∈ feasible }` when it
exists, and `⊤` otherwise. -/
noncomputable def probOptVal (feasible : Set X) (obj : X → K) : WithTop K := by
  classical
  exact if h : ∃ d : WithTop K,
      IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d
    then h.choose else ⊤

/-- Definitional formula for `Optimization.DecisionDiagram.probOptVal`. -/
lemma probOptVal_def (feasible : Set X) (obj : X → K) :
    probOptVal feasible obj = (by
      classical
      exact if h : ∃ d : WithTop K,
          IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d
        then h.choose else ⊤) := rfl

/-- When the feasible objective values admit a GLB in `WithTop K`, `probOptVal` is one. -/
theorem isGLB_probOptVal_of_exists {feasible : Set X} {obj : X → K}
    (h : ∃ d : WithTop K,
      IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d) :
    IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y }
      (probOptVal feasible obj) := by
  rw [probOptVal_def]; split_ifs; exact h.choose_spec

/-- If `d` is a greatest lower bound of feasible objective values, `probOptVal = d`. -/
theorem probOptVal_eq_of_isGLB {K : Type*} [PartialOrder K] {feasible : Set X} {obj : X → K}
    {d : WithTop K}
    (hd : IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d) :
    probOptVal feasible obj = d :=
  (isGLB_probOptVal_of_exists ⟨d, hd⟩).unique hd

/-- On an empty feasible set, `probOptVal = ⊤`. -/
theorem probOptVal_empty {K : Type*} [PartialOrder K] (obj : X → K) :
    probOptVal (∅ : Set X) obj = ⊤ := by
  apply probOptVal_eq_of_isGLB
  have hemp : { y : WithTop K | ∃ x ∈ (∅ : Set X), (obj x : WithTop K) = y } = ∅ := by
    ext y; simp
  rw [hemp]; exact isGLB_empty

/-- For any feasible `x ∈ feasible`, `probOptVal feasible obj ≤ obj x` whenever a GLB exists. -/
theorem probOptVal_le_of_mem {feasible : Set X} {obj : X → K}
    (hglb : ∃ d : WithTop K,
      IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d)
    {x : X} (hx : x ∈ feasible) :
    probOptVal feasible obj ≤ (obj x : WithTop K) :=
  (isGLB_probOptVal_of_exists hglb).1 ⟨x, hx, rfl⟩

/-- Greatest-lower-bound characterization of `y ≤ probOptVal feasible obj` when a GLB exists. -/
theorem le_probOptVal_iff {K : Type*} [PartialOrder K] {feasible : Set X} {obj : X → K}
    (hglb : ∃ d : WithTop K,
      IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d)
    {y : WithTop K} :
    y ≤ probOptVal feasible obj ↔ ∀ x ∈ feasible, y ≤ (obj x : WithTop K) := by
  rw [isGLB_iff_le_iff.mp (isGLB_probOptVal_of_exists hglb) y, mem_lowerBounds]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hxy⟩ ↦ hxy ▸ h x hx⟩

/-- Every finite feasible set admits a GLB in `WithTop K` for any linearly ordered `K`. -/
theorem exists_isGLB_of_finite {K : Type*} [LinearOrder K] {feasible : Set X}
    (hfin : feasible.Finite) (obj : X → K) :
    ∃ d : WithTop K,
      IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d := by
  rcases feasible.eq_empty_or_nonempty with rfl | hne
  · refine ⟨⊤, ?_⟩
    have hemp : { y : WithTop K | ∃ x ∈ (∅ : Set X), (obj x : WithTop K) = y } = ∅ := by
      ext y; simp
    rw [hemp]; exact isGLB_empty
  · have hne_f : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
    obtain ⟨x₀, hx₀, hmin⟩ := hfin.toFinset.exists_min_image obj hne_f
    refine ⟨(obj x₀ : WithTop K), IsLeast.isGLB ⟨⟨x₀, hfin.mem_toFinset.mp hx₀, rfl⟩, ?_⟩⟩
    rintro _ ⟨x, hx, rfl⟩
    exact WithTop.coe_le_coe.mpr (hmin x (hfin.mem_toFinset.mpr hx))

/-- On a finite feasible set, `probOptVal` is always a greatest lower bound. -/
theorem isGLB_probOptVal_of_finite {K : Type*} [LinearOrder K] {feasible : Set X}
    (hfin : feasible.Finite) (obj : X → K) :
    IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y }
      (probOptVal feasible obj) :=
  isGLB_probOptVal_of_exists (exists_isGLB_of_finite hfin obj)

/-- On a finite feasible set, `probOptVal feasible obj ≤ obj x` for every `x ∈ feasible`. -/
theorem probOptVal_le_of_mem_of_finite {K : Type*} [LinearOrder K] {feasible : Set X}
    (hfin : feasible.Finite) (obj : X → K) {x : X} (hx : x ∈ feasible) :
    probOptVal feasible obj ≤ (obj x : WithTop K) :=
  probOptVal_le_of_mem (exists_isGLB_of_finite hfin obj) hx

/-- On a finite feasible set, `y ≤ probOptVal feasible obj` iff `y ≤ obj x` for all `x`. -/
theorem le_probOptVal_iff_of_finite {K : Type*} [LinearOrder K] {feasible : Set X}
    (hfin : feasible.Finite) (obj : X → K) {y : WithTop K} :
    y ≤ probOptVal feasible obj ↔ ∀ x ∈ feasible, y ≤ (obj x : WithTop K) :=
  le_probOptVal_iff (exists_isGLB_of_finite hfin obj)
end ProblemOpt

namespace MDD

section PrimalDualBounds
variable {n : ℕ} {L K : Type*}

/-- A full MDD `M` is *restricted* for `(feasible, obj)` if every root-to-terminal walk encodes
a feasible assignment in `feasible` whose walk weight overestimates (or equals) `obj`. -/
def IsRestricted [LE K] [AddMonoid K] (M : MDD n L K) (feasible : Set (Fin n → L))
    (obj : (Fin n → L) → K) : Prop :=
  M.IsFull ∧ ∀ hFull : M.IsFull, ∀ p : Quiver.Path M.rootNode M.termNode,
    M.pathAssign hFull p ∈ feasible ∧ obj (M.pathAssign hFull p) ≤ p.addWeight M.arcWeight

lemma isRestricted_def [LE K] [AddMonoid K] (M : MDD n L K) (feasible : Set (Fin n → L))
    (obj : (Fin n → L) → K) :
    M.IsRestricted feasible obj = (M.IsFull ∧ ∀ hFull : M.IsFull,
      ∀ p : Quiver.Path M.rootNode M.termNode,
        M.pathAssign hFull p ∈ feasible ∧ obj (M.pathAssign hFull p) ≤ p.addWeight M.arcWeight) :=
  rfl

@[simp, grind =] lemma isRestricted_iff [LE K] [AddMonoid K] (M : MDD n L K)
    (feasible : Set (Fin n → L)) (obj : (Fin n → L) → K) :
    M.IsRestricted feasible obj ↔ M.IsFull ∧ ∀ hFull : M.IsFull,
      ∀ p : Quiver.Path M.rootNode M.termNode,
        M.pathAssign hFull p ∈ feasible ∧ obj (M.pathAssign hFull p) ≤ p.addWeight M.arcWeight :=
  Iff.rfl

/-- A full MDD `M` is *relaxed* for `(feasible, obj)` if every feasible assignment `x ∈ feasible`
is realized by a root-to-terminal walk whose walk weight underestimates (or equals) `obj x`. -/
def IsRelaxed [LE K] [AddMonoid K] (M : MDD n L K) (feasible : Set (Fin n → L))
    (obj : (Fin n → L) → K) : Prop :=
  M.IsFull ∧ ∀ hFull : M.IsFull, ∀ x ∈ feasible,
    ∃ p : Quiver.Path M.rootNode M.termNode,
      M.pathAssign hFull p = x ∧ p.addWeight M.arcWeight ≤ obj x

lemma isRelaxed_def [LE K] [AddMonoid K] (M : MDD n L K) (feasible : Set (Fin n → L))
    (obj : (Fin n → L) → K) :
    M.IsRelaxed feasible obj = (M.IsFull ∧ ∀ hFull : M.IsFull, ∀ x ∈ feasible,
      ∃ p : Quiver.Path M.rootNode M.termNode,
        M.pathAssign hFull p = x ∧ p.addWeight M.arcWeight ≤ obj x) := rfl

@[simp, grind =] lemma isRelaxed_iff [LE K] [AddMonoid K] (M : MDD n L K)
    (feasible : Set (Fin n → L)) (obj : (Fin n → L) → K) :
    M.IsRelaxed feasible obj ↔ M.IsFull ∧ ∀ hFull : M.IsFull, ∀ x ∈ feasible,
      ∃ p : Quiver.Path M.rootNode M.termNode,
        M.pathAssign hFull p = x ∧ p.addWeight M.arcWeight ≤ obj x := Iff.rfl

/-- A full MDD `M` is *exact* for `(feasible, obj)` if its root-to-terminal walks encode
precisely `feasible` and every such walk has weight equal to `obj`. -/
def IsExact [AddMonoid K] (M : MDD n L K) (feasible : Set (Fin n → L))
    (obj : (Fin n → L) → K) : Prop :=
  M.IsFull ∧ ∀ hFull : M.IsFull,
    (∀ p : Quiver.Path M.rootNode M.termNode,
      M.pathAssign hFull p ∈ feasible ∧ p.addWeight M.arcWeight = obj (M.pathAssign hFull p)) ∧
    (∀ x ∈ feasible, ∃ p : Quiver.Path M.rootNode M.termNode,
      M.pathAssign hFull p = x ∧ p.addWeight M.arcWeight = obj x)

lemma isExact_def [AddMonoid K] (M : MDD n L K) (feasible : Set (Fin n → L))
    (obj : (Fin n → L) → K) :
    M.IsExact feasible obj = (M.IsFull ∧ ∀ hFull : M.IsFull,
      (∀ p : Quiver.Path M.rootNode M.termNode,
        M.pathAssign hFull p ∈ feasible ∧ p.addWeight M.arcWeight = obj (M.pathAssign hFull p)) ∧
      (∀ x ∈ feasible, ∃ p : Quiver.Path M.rootNode M.termNode,
        M.pathAssign hFull p = x ∧ p.addWeight M.arcWeight = obj x)) := rfl

@[simp, grind =] lemma isExact_iff [AddMonoid K] (M : MDD n L K) (feasible : Set (Fin n → L))
    (obj : (Fin n → L) → K) :
    M.IsExact feasible obj ↔ M.IsFull ∧ ∀ hFull : M.IsFull,
      (∀ p : Quiver.Path M.rootNode M.termNode,
        M.pathAssign hFull p ∈ feasible ∧ p.addWeight M.arcWeight = obj (M.pathAssign hFull p)) ∧
      (∀ x ∈ feasible, ∃ p : Quiver.Path M.rootNode M.termNode,
        M.pathAssign hFull p = x ∧ p.addWeight M.arcWeight = obj x) := Iff.rfl

lemma IsRestricted.isFull [LE K] [AddMonoid K] {M : MDD n L K} {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} (h : M.IsRestricted feasible obj) : M.IsFull := h.1

lemma IsRestricted.solFn_subset [LE K] [AddMonoid K] {M : MDD n L K} {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} (h : M.IsRestricted feasible obj) : M.SolFn ⊆ feasible := by
  intro x hx
  obtain ⟨p, rfl⟩ := (M.mem_solFn_iff h.isFull).mp hx
  exact (h.2 h.isFull p).1

lemma IsRelaxed.isFull [LE K] [AddMonoid K] {M : MDD n L K} {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} (h : M.IsRelaxed feasible obj) : M.IsFull := h.1

lemma IsRelaxed.subset_solFn [LE K] [AddMonoid K] {M : MDD n L K} {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} (h : M.IsRelaxed feasible obj) : feasible ⊆ M.SolFn := by
  intro x hx
  obtain ⟨p, hp, -⟩ := h.2 h.isFull x hx
  exact (M.mem_solFn_iff h.isFull).mpr ⟨p, hp⟩

lemma IsExact.isFull [AddMonoid K] {M : MDD n L K} {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} (h : M.IsExact feasible obj) : M.IsFull := h.1

lemma IsExact.isRestricted [Preorder K] [AddMonoid K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K} (h : M.IsExact feasible obj) :
    M.IsRestricted feasible obj :=
  ⟨h.1, fun hFull p ↦ ⟨((h.2 hFull).1 p).1, ((h.2 hFull).1 p).2.symm.le⟩⟩

lemma IsExact.isRelaxed [Preorder K] [AddMonoid K] {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K} (h : M.IsExact feasible obj) :
    M.IsRelaxed feasible obj :=
  ⟨h.1, fun hFull x hx ↦ let ⟨p, hp, hwt⟩ := (h.2 hFull).2 x hx; ⟨p, hp, hwt.le⟩⟩

lemma IsExact.solFn_eq [AddMonoid K] {M : MDD n L K} {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} (h : M.IsExact feasible obj) : M.SolFn = feasible := by
  ext x
  rw [M.mem_solFn_iff h.isFull]
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ ((h.2 h.isFull).1 p).1,
    fun hx ↦ let ⟨p, hp, _⟩ := (h.2 h.isFull).2 x hx; ⟨p, hp⟩⟩

section LinearOrderedBounds
variable [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- **Primal bound for restricted MDDs**: when `feasible` admits a GLB in `WithTop K`, every
restricted MDD satisfies `probOptVal feasible obj ≤ M.shortestValue`. -/
theorem IsRestricted.probOptVal_le_shortestValue {M : MDD n L K} {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} (h : M.IsRestricted feasible obj)
    (hglb : ∃ d : WithTop K,
      IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d) :
    probOptVal feasible obj ≤ M.shortestValue := by
  rw [shortestValue_def, shortestDist_def]
  refine (M.isConservativeWeight.le_shortestPathDist_iff).mpr fun p ↦ ?_
  obtain ⟨hmem, hle⟩ := h.2 h.isFull p
  exact (probOptVal_le_of_mem hglb hmem).trans (WithTop.coe_le_coe.mpr hle)

/-- **Primal bound for restricted MDDs (finite feasible set)**: if `feasible.Finite`, every
restricted MDD satisfies `probOptVal feasible obj ≤ M.shortestValue`. -/
theorem IsRestricted.probOptVal_le_shortestValue_of_finite {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K} (h : M.IsRestricted feasible obj)
    (hfin : feasible.Finite) :
    probOptVal feasible obj ≤ M.shortestValue :=
  h.probOptVal_le_shortestValue (exists_isGLB_of_finite hfin obj)

/-- **Dual bound for relaxed MDDs**: when `feasible` admits a GLB in `WithTop K`, every
relaxed MDD satisfies `M.shortestValue ≤ probOptVal feasible obj`. -/
theorem IsRelaxed.shortestValue_le_probOptVal {M : MDD n L K} {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} (h : M.IsRelaxed feasible obj)
    (hglb : ∃ d : WithTop K,
      IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d) :
    M.shortestValue ≤ probOptVal feasible obj := by
  refine (le_probOptVal_iff hglb).mpr fun x hx ↦ ?_
  obtain ⟨p, -, hp_le⟩ := h.2 h.isFull x hx
  exact (M.shortestValue_le_pathWeight p).trans (WithTop.coe_le_coe.mpr hp_le)

/-- **Dual bound for relaxed MDDs (finite feasible set)**: if `feasible.Finite`, every relaxed
MDD satisfies `M.shortestValue ≤ probOptVal feasible obj`. -/
theorem IsRelaxed.shortestValue_le_probOptVal_of_finite {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K} (h : M.IsRelaxed feasible obj)
    (hfin : feasible.Finite) :
    M.shortestValue ≤ probOptVal feasible obj :=
  h.shortestValue_le_probOptVal (exists_isGLB_of_finite hfin obj)

/-- **Exact MDD optimality**: when `feasible` admits a GLB in `WithTop K`, every exact MDD
satisfies `M.shortestValue = probOptVal feasible obj`. -/
theorem IsExact.shortestValue_eq_probOptVal {M : MDD n L K} {feasible : Set (Fin n → L)}
    {obj : (Fin n → L) → K} (h : M.IsExact feasible obj)
    (hglb : ∃ d : WithTop K,
      IsGLB { y : WithTop K | ∃ x ∈ feasible, (obj x : WithTop K) = y } d) :
    M.shortestValue = probOptVal feasible obj :=
  le_antisymm (h.isRelaxed.shortestValue_le_probOptVal hglb)
    (h.isRestricted.probOptVal_le_shortestValue hglb)

/-- **Exact MDD optimality (finite feasible set)**: if `feasible.Finite`, every exact MDD
satisfies `M.shortestValue = probOptVal feasible obj`. -/
theorem IsExact.shortestValue_eq_probOptVal_of_finite {M : MDD n L K}
    {feasible : Set (Fin n → L)} {obj : (Fin n → L) → K} (h : M.IsExact feasible obj)
    (hfin : feasible.Finite) :
    M.shortestValue = probOptVal feasible obj :=
  h.shortestValue_eq_probOptVal (exists_isGLB_of_finite hfin obj)
end LinearOrderedBounds

end PrimalDualBounds

end MDD

/-! ### Concrete `[Nontrivial]` Positive and Negative Witnesses (`n = 3`) -/

section Witnesses

/-- Sample finite feasible set of 3-element assignments `Fin 3 → ℕ`:
`![0, 1, 2]` and `![1, 0, 2]`. -/
def sampleFeasible : Set (Fin 3 → ℕ) :=
  { x | x = ![0, 1, 2] ∨ x = ![1, 0, 2] }

/-- Sample integer objective `obj(x) = 3 * x 0 + x 1 + 2 * x 2` on `Fin 3 → ℕ`:
evaluates to `5` on `![0, 1, 2]` and `7` on `![1, 0, 2]`. -/
def sampleObj (x : Fin 3 → ℕ) : ℤ :=
  3 * (x 0 : ℤ) + (x 1 : ℤ) + 2 * (x 2 : ℤ)

@[simp, grind =] lemma sampleObj_apply (x : Fin 3 → ℕ) :
    sampleObj x = 3 * (x 0 : ℤ) + (x 1 : ℤ) + 2 * (x 2 : ℤ) := rfl

/-- Exact 3-variable MDD representing `sampleFeasible` and `sampleObj` (`shortestValue = 5`). -/
def sampleExactMDD : MDD 3 ℕ ℤ where
  rootLayer := 0
  termLayer := 3
  root := 0
  terminal := 0
  nodes
    | 0 => {0}
    | 1 => {0, 1}
    | 2 => {0, 1}
    | 3 => {0}
  arcs
    | 0 => { ⟨0, 0, 0, 0⟩, ⟨0, 1, 1, 3⟩ }
    | 1 => { ⟨0, 0, 1, 1⟩, ⟨1, 1, 0, 0⟩ }
    | 2 => { ⟨0, 0, 2, 4⟩, ⟨1, 0, 2, 4⟩ }

/-- Relaxed 3-variable width-1 MDD containing `sampleFeasible` and adding a cheap infeasible
shortcut (`shortestValue = 4`). -/
def sampleRelaxedMDD : MDD 3 ℕ ℤ where
  rootLayer := 0
  termLayer := 3
  root := 0
  terminal := 0
  nodes
    | 0 => {0}
    | 1 => {0}
    | 2 => {0}
    | 3 => {0}
  arcs
    | 0 => { ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 3⟩ }
    | 1 => { ⟨0, 0, 0, 0⟩, ⟨0, 0, 1, 1⟩ }
    | 2 => { ⟨0, 0, 2, 4⟩ }

/-- Restricted 3-variable width-1 MDD keeping only `![1, 0, 2]` (`shortestValue = 7`). -/
def sampleRestrictedMDD : MDD 3 ℕ ℤ where
  rootLayer := 0
  termLayer := 3
  root := 0
  terminal := 0
  nodes
    | 0 => {0}
    | 1 => {1}
    | 2 => {1}
    | 3 => {0}
  arcs
    | 0 => { ⟨0, 1, 1, 3⟩ }
    | 1 => { ⟨1, 1, 0, 0⟩ }
    | 2 => { ⟨1, 0, 2, 4⟩ }

/-- Negative witness failing `IsWellFormed` (an arc has unregistered source node `1 ∉ {0}`). -/
def sampleBadMDD : MDD 3 ℕ ℤ where
  rootLayer := 0
  termLayer := 3
  root := 0
  terminal := 0
  nodes
    | 0 => {0}
    | 1 => {0}
    | 2 => {0}
    | 3 => {0}
  arcs
    | 0 => { ⟨1, 0, 0, 0⟩ }
    | 1 => ∅
    | 2 => ∅

/-- Negative well-formedness check on `sampleBadMDD`. -/
lemma sampleBadMDD_not_isWellFormed : ¬ sampleBadMDD.IsWellFormed := by
  intro hwf
  have hmem := hwf.src_mem (i := 0) (a := ⟨1, 0, 0, 0⟩) (by decide)
  simp [sampleBadMDD] at hmem

/-- `sampleExactMDD` is a full well-formed MDD. -/
lemma sampleExactMDD_isFull : sampleExactMDD.IsFull := by
  refine ⟨⟨by decide, rfl, rfl, ?_, ?_⟩, rfl, rfl⟩
  · intro i hi
    rcases hi with h | h <;> fin_cases i <;> contradiction
  · intro i a ha
    fin_cases i
    · simp only [sampleExactMDD, Fin.zero_eta, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> decide
    · simp only [sampleExactMDD, Fin.mk_one, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> decide
    · simp only [sampleExactMDD, Fin.reduceFinMk, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> decide

/-- `sampleRelaxedMDD` is a full well-formed MDD. -/
lemma sampleRelaxedMDD_isFull : sampleRelaxedMDD.IsFull := by
  refine ⟨⟨by decide, rfl, rfl, ?_, ?_⟩, rfl, rfl⟩
  · intro i hi
    rcases hi with h | h <;> fin_cases i <;> contradiction
  · intro i a ha
    fin_cases i
    · simp only [sampleRelaxedMDD, Fin.zero_eta, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> decide
    · simp only [sampleRelaxedMDD, Fin.mk_one, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> decide
    · simp only [sampleRelaxedMDD, Fin.reduceFinMk, Finset.mem_singleton] at ha
      subst ha; decide

/-- `sampleRestrictedMDD` is a full well-formed MDD. -/
lemma sampleRestrictedMDD_isFull : sampleRestrictedMDD.IsFull := by
  refine ⟨⟨by decide, rfl, rfl, ?_, ?_⟩, rfl, rfl⟩
  · intro i hi
    rcases hi with h | h <;> fin_cases i <;> contradiction
  · intro i a ha
    fin_cases i
    · simp only [sampleRestrictedMDD, Fin.zero_eta, Finset.mem_singleton] at ha
      subst ha; decide
    · simp only [sampleRestrictedMDD, Fin.mk_one, Finset.mem_singleton] at ha
      subst ha; decide
    · simp only [sampleRestrictedMDD, Fin.reduceFinMk, Finset.mem_singleton] at ha
      subst ha; decide

/-- Width of `sampleExactMDD` is `2`. -/
lemma sampleExactMDD_width : sampleExactMDD.width = 2 := by
  decide

/-- Width of `sampleRelaxedMDD` is `1`. -/
lemma sampleRelaxedMDD_width : sampleRelaxedMDD.width = 1 := by
  decide

/-- Width of `sampleRestrictedMDD` is `1`. -/
lemma sampleRestrictedMDD_width : sampleRestrictedMDD.width = 1 := by
  decide

/-- `sampleFeasible` is finite (two assignments). -/
lemma sampleFeasible_finite : sampleFeasible.Finite := by
  have heq : sampleFeasible = {![0, 1, 2], ![1, 0, 2]} := by
    ext x; simp [sampleFeasible]
  rw [heq]; exact Set.toFinite _

/-- Exact optimal value of `(sampleFeasible, sampleObj)` is `5`. -/
lemma sampleProbOptVal :
    probOptVal sampleFeasible sampleObj = ((5 : ℤ) : WithTop ℤ) := by
  refine probOptVal_eq_of_isGLB (IsLeast.isGLB ⟨⟨![0, 1, 2], by simp [sampleFeasible], rfl⟩, ?_⟩)
  rintro _ ⟨x, (rfl | rfl), rfl⟩
  · simp [sampleObj]
  · simp only [WithTop.coe_ofNat, sampleObj_apply, Fin.isValue, Matrix.cons_val_zero,
      Nat.cast_one, mul_one, Matrix.cons_val_one, Nat.cast_zero, add_zero, Matrix.cons_val,
      Nat.cast_ofNat]
    decide

private lemma mdd_path_length_three_cases {M : MDD 3 ℕ ℤ} (hFull : M.IsFull)
    (p : Quiver.Path M.rootNode M.termNode) :
    ∃ (u₁ u₂ : M.Vertex) (e₀ : M.rootNode ⟶ u₁) (e₁ : u₁ ⟶ u₂) (e₂ : u₂ ⟶ M.termNode),
      p = ((Quiver.Path.nil.cons e₀).cons e₁).cons e₂ ∧
      u₁.val.1 = 1 ∧ u₂.val.1 = 2 := by
  have hp_len : p.length = 3 := by
    have h := M.path_length_add_layer p
    rw [M.rootNode_val, M.termNode_val, hFull.rootLayer_eq, hFull.termLayer_eq] at h
    simpa using h
  obtain ⟨u₂, p₂, e₂, hp⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p).mp (by omega)
  subst hp
  have hu₂_1 : u₂.val.1.val = 2 := by
    have hstep := M.arrow_layer_succ e₂
    rw [M.termNode_val, hFull.termLayer_eq] at hstep
    change (3 : ℕ) = u₂.val.1.val + 1 at hstep
    omega
  have hu₂ : u₂.val.1 = 2 := Fin.ext hu₂_1
  have hp₂_len : p₂.length = 2 := by
    rw [Quiver.Path.length_cons] at hp_len; exact Nat.succ.inj hp_len
  obtain ⟨u₁, p₁, e₁, hp₂⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₂).mp (by omega)
  subst hp₂
  have hu₁_1 : u₁.val.1.val = 1 := by
    have hstep := M.arrow_layer_succ e₁
    omega
  have hu₁ : u₁.val.1 = 1 := Fin.ext hu₁_1
  have hp₁_len : p₁.length = 1 := by
    rw [Quiver.Path.length_cons] at hp₂_len; exact Nat.succ.inj hp₂_len
  obtain ⟨u₀, p₀, e₀, hp₁⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p₁).mp (by omega)
  subst hp₁
  have hp₀_len : p₀.length = 0 := by
    rw [Quiver.Path.length_cons] at hp₁_len; exact Nat.succ.inj hp₁_len
  obtain rfl := Quiver.Path.eq_of_length_zero p₀ hp₀_len
  obtain rfl := Quiver.Path.eq_nil_of_length_zero p₀ hp₀_len
  exact ⟨u₁, u₂, e₀, e₁, e₂, rfl, hu₁, hu₂⟩

private lemma arrow_step_eq_of_src_layer {M : MDD 3 ℕ ℤ} {u v : M.Vertex} (e : u ⟶ v)
    (k : Fin 3) (hk : u.val.1 = k.castSucc) : M.arrowStep e = k := by
  have hs := congrArg Prod.fst e.property.1
  rw [hk] at hs
  exact Fin.ext (by simpa [MDD.arrowStep, Fin.val_castSucc] using congrArg Fin.val hs)

private lemma arrowArc_eq_of_mem_singleton {M : MDD 3 ℕ ℤ} {u v : M.Vertex} (e : u ⟶ v)
    (k : Fin 3) (hk : u.val.1 = k.castSucc) {a : MDArc ℕ ℤ} (h : M.arcs k = {a}) :
    M.arrowArc e = a := by
  have hm := M.arrowArc_mem e
  rw [arrow_step_eq_of_src_layer e k hk, h, Finset.mem_singleton] at hm
  exact hm

private lemma arrowArc_src_eq {M : MDD 3 ℕ ℤ} {u v : M.Vertex} (e : u ⟶ v) :
    (M.arrowArc e).src = u.val.2 :=
  congrArg Prod.snd e.property.1

private lemma arrowArc_dst_eq {M : MDD 3 ℕ ℤ} {u v : M.Vertex} (e : u ⟶ v) :
    (M.arrowArc e).dst = v.val.2 :=
  congrArg Prod.snd e.property.2

private lemma sampleMDD_arrow_val_sum {M : MDD 3 ℕ ℤ} {u₁ u₂ : M.Vertex}
    (e₀ : M.rootNode ⟶ u₁) (e₁ : u₁ ⟶ u₂) (e₂ : u₂ ⟶ M.termNode) :
    (((Quiver.Path.nil.cons e₀).cons e₁).cons e₂).addWeight M.arcWeight =
      (M.arrowArc e₀).val + (M.arrowArc e₁).val + (M.arrowArc e₂).val := by
  simp [Quiver.Path.addWeight_cons]

private lemma sampleMDD_pathAssign_eq {M : MDD 3 ℕ ℤ} (hFull : M.IsFull)
    {u₁ u₂ : M.Vertex} (e₀ : M.rootNode ⟶ u₁) (e₁ : u₁ ⟶ u₂) (e₂ : u₂ ⟶ M.termNode)
    {a b c : ℕ} (ha : (M.arrowArc e₀).label = a) (hb : (M.arrowArc e₁).label = b)
    (hc : (M.arrowArc e₂).label = c) :
    M.pathAssign hFull (((Quiver.Path.nil.cons e₀).cons e₁).cons e₂) = ![a, b, c] := by
  ext i
  fin_cases i
  · simpa [MDD.pathAssign, MDD.arrowArc_label] using ha
  · simpa [MDD.pathAssign, MDD.arrowArc_label] using hb
  · simpa [MDD.pathAssign, MDD.arrowArc_label] using hc

/-- `sampleExactMDD` is exact for `(sampleFeasible, sampleObj)`. -/
lemma sampleExactMDD_isExact : sampleExactMDD.IsExact sampleFeasible sampleObj := by
  refine ⟨sampleExactMDD_isFull, fun hFull ↦ ⟨fun p ↦ ?_, fun x hx ↦ ?_⟩⟩
  · obtain ⟨u₁, u₂, e₀, e₁, e₂, rfl, hu₁, hu₂⟩ := mdd_path_length_three_cases hFull p
    have ha₀ := sampleExactMDD.arrowArc_mem e₀
    rw [arrow_step_eq_of_src_layer e₀ 0 rfl] at ha₀
    have ha₁ := sampleExactMDD.arrowArc_mem e₁
    rw [arrow_step_eq_of_src_layer e₁ 1 hu₁] at ha₁
    have ha₂ := sampleExactMDD.arrowArc_mem e₂
    rw [arrow_step_eq_of_src_layer e₂ 2 hu₂] at ha₂
    simp only [sampleExactMDD, Finset.mem_insert, Finset.mem_singleton] at ha₀ ha₁ ha₂
    have h1 : (sampleExactMDD.arrowArc e₀).dst = (sampleExactMDD.arrowArc e₁).src := by
      rw [arrowArc_dst_eq, arrowArc_src_eq]
    have h2 : (sampleExactMDD.arrowArc e₁).dst = (sampleExactMDD.arrowArc e₂).src := by
      rw [arrowArc_dst_eq, arrowArc_src_eq]
    rcases ha₀ with h₀ | h₀ <;> rcases ha₁ with h₁ | h₁ <;> rcases ha₂ with h₂ | h₂
    · have hAssign : sampleExactMDD.pathAssign hFull
          (((Quiver.Path.nil.cons e₀).cons e₁).cons e₂) = ![0, 1, 2] :=
        sampleMDD_pathAssign_eq hFull e₀ e₁ e₂
          (congrArg MDArc.label h₀) (congrArg MDArc.label h₁) (congrArg MDArc.label h₂)
      refine ⟨hAssign ▸ .inl rfl, ?_⟩
      rw [hAssign, sampleMDD_arrow_val_sum]; erw [h₀, h₁, h₂]
      simp [sampleObj]
    · exfalso; erw [h₁, h₂] at h2; simp at h2
    · exfalso; erw [h₀, h₁] at h1; simp at h1
    · exfalso; erw [h₀, h₁] at h1; simp at h1
    · exfalso; erw [h₀, h₁] at h1; simp at h1
    · exfalso; erw [h₀, h₁] at h1; simp at h1
    · exfalso; erw [h₁, h₂] at h2; simp at h2
    · have hAssign : sampleExactMDD.pathAssign hFull
          (((Quiver.Path.nil.cons e₀).cons e₁).cons e₂) = ![1, 0, 2] :=
        sampleMDD_pathAssign_eq hFull e₀ e₁ e₂
          (congrArg MDArc.label h₀) (congrArg MDArc.label h₁) (congrArg MDArc.label h₂)
      refine ⟨hAssign ▸ .inr rfl, ?_⟩
      rw [hAssign, sampleMDD_arrow_val_sum]; erw [h₀, h₁, h₂]
      simp [sampleObj]
  · rcases hx with rfl | rfl
    · let u₁ : sampleExactMDD.Vertex := ⟨(1, 0), sampleExactMDD.mem_vertexFinset_of_mem_nodes
        (i := 1) (u := 0) (by decide)⟩
      let u₂ : sampleExactMDD.Vertex := ⟨(2, 0), sampleExactMDD.mem_vertexFinset_of_mem_nodes
        (i := 2) (u := 0) (by decide)⟩
      let e₀ : sampleExactMDD.rootNode ⟶ u₁ :=
        MDD.Arrow.mk' 0 ⟨0, 0, 0, 0⟩ (by decide) rfl rfl
      let e₁ : u₁ ⟶ u₂ :=
        MDD.Arrow.mk' 1 ⟨0, 0, 1, 1⟩ (by decide) rfl rfl
      let e₂ : u₂ ⟶ sampleExactMDD.termNode :=
        MDD.Arrow.mk' 2 ⟨0, 0, 2, 4⟩ (by decide) rfl rfl
      refine ⟨((Quiver.Path.nil.cons e₀).cons e₁).cons e₂, ?_, ?_⟩
      · exact sampleMDD_pathAssign_eq hFull e₀ e₁ e₂ rfl rfl rfl
      · rw [sampleMDD_arrow_val_sum]
        simp only [e₀, e₁, e₂, MDD.arrowArc_mk', sampleObj_apply, Fin.isValue,
          Matrix.cons_val_zero, Nat.cast_zero, mul_zero, Matrix.cons_val_one, Nat.cast_one,
          zero_add, Matrix.cons_val, Nat.cast_ofNat]
        decide
    · let u₁ : sampleExactMDD.Vertex := ⟨(1, 1), sampleExactMDD.mem_vertexFinset_of_mem_nodes
        (i := 1) (u := 1) (by decide)⟩
      let u₂ : sampleExactMDD.Vertex := ⟨(2, 1), sampleExactMDD.mem_vertexFinset_of_mem_nodes
        (i := 2) (u := 1) (by decide)⟩
      let e₀ : sampleExactMDD.rootNode ⟶ u₁ :=
        MDD.Arrow.mk' 0 ⟨0, 1, 1, 3⟩ (by decide) rfl rfl
      let e₁ : u₁ ⟶ u₂ :=
        MDD.Arrow.mk' 1 ⟨1, 1, 0, 0⟩ (by decide) rfl rfl
      let e₂ : u₂ ⟶ sampleExactMDD.termNode :=
        MDD.Arrow.mk' 2 ⟨1, 0, 2, 4⟩ (by decide) rfl rfl
      refine ⟨((Quiver.Path.nil.cons e₀).cons e₁).cons e₂, ?_, ?_⟩
      · exact sampleMDD_pathAssign_eq hFull e₀ e₁ e₂ rfl rfl rfl
      · rw [sampleMDD_arrow_val_sum]
        simp only [e₀, e₁, e₂, MDD.arrowArc_mk', sampleObj_apply, Fin.isValue,
          Matrix.cons_val_zero, Nat.cast_one, mul_one, Matrix.cons_val_one, Nat.cast_zero,
          add_zero, Matrix.cons_val, Nat.cast_ofNat]
        decide

/-- `sampleRelaxedMDD` is a valid relaxation for `(sampleFeasible, sampleObj)`. -/
lemma sampleRelaxedMDD_isRelaxed : sampleRelaxedMDD.IsRelaxed sampleFeasible sampleObj := by
  refine ⟨sampleRelaxedMDD_isFull, fun hFull x hx ↦ ?_⟩
  let u₁ : sampleRelaxedMDD.Vertex := ⟨(1, 0), sampleRelaxedMDD.mem_vertexFinset_of_mem_nodes
    (i := 1) (u := 0) (by decide)⟩
  let u₂ : sampleRelaxedMDD.Vertex := ⟨(2, 0), sampleRelaxedMDD.mem_vertexFinset_of_mem_nodes
    (i := 2) (u := 0) (by decide)⟩
  rcases hx with rfl | rfl
  · let e₀ : sampleRelaxedMDD.rootNode ⟶ u₁ :=
      MDD.Arrow.mk' 0 ⟨0, 0, 0, 0⟩ (by decide) rfl rfl
    let e₁ : u₁ ⟶ u₂ :=
      MDD.Arrow.mk' 1 ⟨0, 0, 1, 1⟩ (by decide) rfl rfl
    let e₂ : u₂ ⟶ sampleRelaxedMDD.termNode :=
      MDD.Arrow.mk' 2 ⟨0, 0, 2, 4⟩ (by decide) rfl rfl
    refine ⟨((Quiver.Path.nil.cons e₀).cons e₁).cons e₂, ?_, ?_⟩
    · exact sampleMDD_pathAssign_eq hFull e₀ e₁ e₂ rfl rfl rfl
    · rw [sampleMDD_arrow_val_sum]
      simp only [e₀, e₁, e₂, MDD.arrowArc_mk', sampleObj_apply, Fin.isValue,
        Matrix.cons_val_zero, Nat.cast_zero, mul_zero, Matrix.cons_val_one, Nat.cast_one,
        zero_add, Matrix.cons_val, Nat.cast_ofNat]
      decide
  · let e₀ : sampleRelaxedMDD.rootNode ⟶ u₁ :=
      MDD.Arrow.mk' 0 ⟨0, 0, 1, 3⟩ (by decide) rfl rfl
    let e₁ : u₁ ⟶ u₂ :=
      MDD.Arrow.mk' 1 ⟨0, 0, 0, 0⟩ (by decide) rfl rfl
    let e₂ : u₂ ⟶ sampleRelaxedMDD.termNode :=
      MDD.Arrow.mk' 2 ⟨0, 0, 2, 4⟩ (by decide) rfl rfl
    refine ⟨((Quiver.Path.nil.cons e₀).cons e₁).cons e₂, ?_, ?_⟩
    · exact sampleMDD_pathAssign_eq hFull e₀ e₁ e₂ rfl rfl rfl
    · rw [sampleMDD_arrow_val_sum]
      simp only [e₀, e₁, e₂, MDD.arrowArc_mk', sampleObj_apply, Fin.isValue,
        Matrix.cons_val_zero, Nat.cast_one, mul_one, Matrix.cons_val_one, Nat.cast_zero,
        add_zero, Matrix.cons_val, Nat.cast_ofNat]
      decide

/-- `sampleRestrictedMDD` is a valid restriction for `(sampleFeasible, sampleObj)`. -/
lemma sampleRestrictedMDD_isRestricted :
    sampleRestrictedMDD.IsRestricted sampleFeasible sampleObj := by
  refine ⟨sampleRestrictedMDD_isFull, fun hFull p ↦ ?_⟩
  obtain ⟨u₁, u₂, e₀, e₁, e₂, rfl, hu₁, hu₂⟩ := mdd_path_length_three_cases hFull p
  have ha₀ := arrowArc_eq_of_mem_singleton e₀ 0 rfl (show sampleRestrictedMDD.arcs 0 = _ from rfl)
  have ha₁ := arrowArc_eq_of_mem_singleton e₁ 1 hu₁ (show sampleRestrictedMDD.arcs 1 = _ from rfl)
  have ha₂ := arrowArc_eq_of_mem_singleton e₂ 2 hu₂ (show sampleRestrictedMDD.arcs 2 = _ from rfl)
  have hAssign : sampleRestrictedMDD.pathAssign hFull
      (((Quiver.Path.nil.cons e₀).cons e₁).cons e₂) = ![1, 0, 2] :=
    sampleMDD_pathAssign_eq hFull e₀ e₁ e₂ (by rw [ha₀]) (by rw [ha₁]) (by rw [ha₂])
  refine ⟨hAssign ▸ .inr rfl, ?_⟩
  rw [hAssign, sampleMDD_arrow_val_sum, ha₀, ha₁, ha₂]
  simp [sampleObj]

/-- Shortest-path value of `sampleExactMDD` is `5`. -/
lemma sampleExactMDD_shortestValue :
    sampleExactMDD.shortestValue = ((5 : ℤ) : WithTop ℤ) := by
  rw [sampleExactMDD_isExact.shortestValue_eq_probOptVal_of_finite sampleFeasible_finite,
    sampleProbOptVal]

/-- Shortest-path value of `sampleRelaxedMDD` is `4`. -/
lemma sampleRelaxedMDD_shortestValue :
    sampleRelaxedMDD.shortestValue = ((4 : ℤ) : WithTop ℤ) := by
  let u₁ : sampleRelaxedMDD.Vertex := ⟨(1, 0), sampleRelaxedMDD.mem_vertexFinset_of_mem_nodes
    (i := 1) (u := 0) (by decide)⟩
  let u₂ : sampleRelaxedMDD.Vertex := ⟨(2, 0), sampleRelaxedMDD.mem_vertexFinset_of_mem_nodes
    (i := 2) (u := 0) (by decide)⟩
  let e₀ : sampleRelaxedMDD.rootNode ⟶ u₁ :=
    MDD.Arrow.mk' 0 ⟨0, 0, 0, 0⟩ (by decide) rfl rfl
  let e₁ : u₁ ⟶ u₂ :=
    MDD.Arrow.mk' 1 ⟨0, 0, 0, 0⟩ (by decide) rfl rfl
  let e₂ : u₂ ⟶ sampleRelaxedMDD.termNode :=
    MDD.Arrow.mk' 2 ⟨0, 0, 2, 4⟩ (by decide) rfl rfl
  let pMin := ((Quiver.Path.nil.cons e₀).cons e₁).cons e₂
  have hpMin : pMin.addWeight sampleRelaxedMDD.arcWeight = 4 := by
    rw [sampleMDD_arrow_val_sum]; simp only [e₀, e₁, e₂, MDD.arrowArc_mk']; decide
  refine le_antisymm ?_ ?_
  · simpa [hpMin] using sampleRelaxedMDD.shortestValue_le_pathWeight pMin
  · refine sampleRelaxedMDD.isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
    obtain ⟨v₁, v₂, f₀, f₁, f₂, rfl, hv₁, hv₂⟩ :=
      mdd_path_length_three_cases sampleRelaxedMDD_isFull p
    have ha₀ := sampleRelaxedMDD.arrowArc_mem f₀
    rw [arrow_step_eq_of_src_layer f₀ 0 rfl] at ha₀
    have ha₁ := sampleRelaxedMDD.arrowArc_mem f₁
    rw [arrow_step_eq_of_src_layer f₁ 1 hv₁] at ha₁
    have ha₂ := arrowArc_eq_of_mem_singleton f₂ 2 hv₂ (show sampleRelaxedMDD.arcs 2 = _ from rfl)
    simp only [sampleRelaxedMDD, Finset.mem_insert, Finset.mem_singleton] at ha₀ ha₁
    rw [WithTop.coe_le_coe, sampleMDD_arrow_val_sum, ha₂]
    rcases ha₀ with h₀ | h₀ <;> rcases ha₁ with h₁ | h₁
    · erw [h₀, h₁]; decide
    · erw [h₀, h₁]; decide
    · erw [h₀, h₁]; decide
    · erw [h₀, h₁]; decide

/-- Shortest-path value of `sampleRestrictedMDD` is `7`. -/
lemma sampleRestrictedMDD_shortestValue :
    sampleRestrictedMDD.shortestValue = ((7 : ℤ) : WithTop ℤ) := by
  let u₁ : sampleRestrictedMDD.Vertex := ⟨(1, 1), sampleRestrictedMDD.mem_vertexFinset_of_mem_nodes
    (i := 1) (u := 1) (by decide)⟩
  let u₂ : sampleRestrictedMDD.Vertex := ⟨(2, 1), sampleRestrictedMDD.mem_vertexFinset_of_mem_nodes
    (i := 2) (u := 1) (by decide)⟩
  let e₀ : sampleRestrictedMDD.rootNode ⟶ u₁ :=
    MDD.Arrow.mk' 0 ⟨0, 1, 1, 3⟩ (by decide) rfl rfl
  let e₁ : u₁ ⟶ u₂ :=
    MDD.Arrow.mk' 1 ⟨1, 1, 0, 0⟩ (by decide) rfl rfl
  let e₂ : u₂ ⟶ sampleRestrictedMDD.termNode :=
    MDD.Arrow.mk' 2 ⟨1, 0, 2, 4⟩ (by decide) rfl rfl
  let pMin := ((Quiver.Path.nil.cons e₀).cons e₁).cons e₂
  have hpMin : pMin.addWeight sampleRestrictedMDD.arcWeight = 7 := by
    rw [sampleMDD_arrow_val_sum]; simp only [e₀, e₁, e₂, MDD.arrowArc_mk']; decide
  refine le_antisymm ?_ ?_
  · simpa [hpMin] using sampleRestrictedMDD.shortestValue_le_pathWeight pMin
  · refine sampleRestrictedMDD.isConservativeWeight.le_shortestPathDist_iff.mpr fun p ↦ ?_
    obtain ⟨v₁, v₂, f₀, f₁, f₂, rfl, hv₁, hv₂⟩ :=
      mdd_path_length_three_cases sampleRestrictedMDD_isFull p
    have ha₀ := arrowArc_eq_of_mem_singleton f₀ 0 rfl (show sampleRestrictedMDD.arcs 0 = _ from rfl)
    have ha₁ := arrowArc_eq_of_mem_singleton f₁ 1 hv₁ (show sampleRestrictedMDD.arcs 1 = _ from rfl)
    have ha₂ := arrowArc_eq_of_mem_singleton f₂ 2 hv₂ (show sampleRestrictedMDD.arcs 2 = _ from rfl)
    rw [WithTop.coe_le_coe, sampleMDD_arrow_val_sum, ha₀, ha₁, ha₂]
    decide

/-- Concrete 3-variable witness (`Nontrivial (Fin 3)`) certifying strict separation
`sampleRelaxedMDD.shortestValue < sampleExactMDD.shortestValue < sampleRestrictedMDD.shortestValue`,
exact width/node-count bounds, and a negative well-formedness counterexample. -/
theorem exists_nontrivial_sampleMDD_separation :
    Nontrivial (Fin 3) ∧
      sampleRelaxedMDD.IsRelaxed sampleFeasible sampleObj ∧
      sampleExactMDD.IsExact sampleFeasible sampleObj ∧
      sampleRestrictedMDD.IsRestricted sampleFeasible sampleObj ∧
      sampleRelaxedMDD.shortestValue < sampleExactMDD.shortestValue ∧
      sampleExactMDD.shortestValue < sampleRestrictedMDD.shortestValue ∧
      sampleExactMDD.totalNodes ≤ (3 - 1) * sampleExactMDD.width + 2 ∧
      ¬ sampleBadMDD.IsWellFormed := by
  refine ⟨inferInstance, sampleRelaxedMDD_isRelaxed, sampleExactMDD_isExact,
    sampleRestrictedMDD_isRestricted, ?_, ?_,
    sampleExactMDD.totalNodes_le_of_isFull sampleExactMDD_isFull (by decide) le_rfl,
    sampleBadMDD_not_isWellFormed⟩
  · rw [sampleRelaxedMDD_shortestValue, sampleExactMDD_shortestValue]
    exact WithTop.coe_lt_coe.mpr (by decide)
  · rw [sampleExactMDD_shortestValue, sampleRestrictedMDD_shortestValue]
    exact WithTop.coe_lt_coe.mpr (by decide)

end Witnesses

end Optimization.DecisionDiagram
