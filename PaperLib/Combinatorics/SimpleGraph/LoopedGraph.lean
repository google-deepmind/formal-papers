module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.Computability.Complexity.PolynomialTime.Defs

import Mathlib.Data.Fintype.Pi
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Undirected Graphs Allowing Self-Loops, Homomorphism Counting, and Retraction Counting

Undirected graphs allowing self-loops (`PaperLib.LoopedGraph V`), their underlying loopless simple
graphs (`toSimpleGraph`), adjacency-preserving homomorphisms (`Hom`) and isomorphisms (`Iso`),
encoded homomorphism counting (`#Hom(H)`) and retraction / singleton-or-full list homomorphism
counting (`#Ret(H)`), together with the structural graph classes appearing in the square-free
retraction counting classification of Focke, Goldberg, and Živný (2021):

* `IsConnected`: connectedness of the underlying simple graph (`toSimpleGraph.Connected`).
* `IsSquareFree`: absence of 4-cycles in the underlying simple graph.
* `IsReflexiveClique`: complete graph with a self-loop on every vertex.
* `IsIrreflexiveCompleteBipartite`: loopless complete bipartite graph.
* `IsIrreflexiveCaterpillar`: loopless caterpillar tree (a tree admitting a simple spine path that
  dominates every vertex).
* `HasBISLoopedSkeleton`: existence of the looped clique-chain skeleton of Definition 10 of Focke,
  Goldberg, and Živný (2021) for the class $\mathcal{H}_{\mathrm{BIS}}$ (`m ≥ 1`, distinct looped
  pivots `p₀, …, p_{m+1}`, and reflexive cliques `K₀, …, K_m` covering the looped vertices and
  looped edges with `p_i, p_{i+1} ∈ K_i` and `K_{i-1} ∩ K_i = {p_i}`).

## Main definitions

* `PaperLib.LoopedGraph`, `PaperLib.LoopedGraph.ofSimpleGraph`,
  `PaperLib.LoopedGraph.toSimpleGraph`, `PaperLib.LoopedGraph.HasLoop`,
  `PaperLib.LoopedGraph.IsLoopless`.
* `PaperLib.LoopedGraph.Hom`, `PaperLib.LoopedGraph.Iso`.
* `PaperLib.LoopedGraph.homCount`, `PaperLib.PinnedGraph`, `PaperLib.encPinnedGraph`,
  `PaperLib.LoopedGraph.IsRetraction`, `PaperLib.LoopedGraph.retCount`.
* `PaperLib.LoopedGraph.IsConnected`, `PaperLib.LoopedGraph.IsSquareFree`,
  `PaperLib.LoopedGraph.IsReflexiveClique`,
  `PaperLib.LoopedGraph.IsIrreflexiveCompleteBipartite`,
  `PaperLib.LoopedGraph.IsIrreflexiveCaterpillar`,
  `PaperLib.LoopedGraph.HasBISLoopedSkeleton`.

## Main results

* `PaperLib.LoopedGraph.homCount_eq_card_filter`, `PaperLib.LoopedGraph.retCount_eq_card_filter`:
  explicit finite-coloring formulas for `#Hom(H)` and `#Ret(H)`.
* `PaperLib.LoopedGraph.retCount_of_nil_eq_homCount`: unpinned `#Ret(H)` coincides with
  `#Hom(H)`.
* `PaperLib.LoopedGraph.Iso.homCount_eq`: `#Hom(H)` is invariant under looped-graph isomorphism.

## References

* Pavol Hell and Jaroslav Nešetřil, *Graphs and Homomorphisms*, Oxford Lecture Series in
  Mathematics and Its Applications, Vol. 28, Oxford University Press, 2004,
  ISBN 978-0-19-852817-3, Chapter 1.
* Jacob Focke, Leslie Ann Goldberg, and Stanislav Živný, *The complexity of approximately counting
  retractions to square-free graphs*, ACM Transactions on Algorithms 17(3):22:1–22:51, 2021,
  doi:10.1145/3451990.
-/

public section

namespace PaperLib

open Computability

/-- A finite undirected graph represented by a vertex list and an edge list of natural-number
labels. -/
@[ext]
structure FinGraph where
  /-- Declared vertex labels. -/
  vertices : List ℕ
  /-- Declared edge pairs. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq

namespace FinGraph

/-- Deduplicated list of declared vertices. -/
@[expose] def distinctVertices (G : FinGraph) : List ℕ :=
  G.vertices.dedup

/-- The simple graph induced by `G` on its declared vertex set `{v // v ∈ G.vertices}`. -/
@[expose] def induced (G : FinGraph) : SimpleGraph {v // v ∈ G.vertices} where
  Adj u v := u ≠ v ∧ ((u.val, v.val) ∈ G.edges ∨ (v.val, u.val) ∈ G.edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelInducedAdj (G : FinGraph) : DecidableRel G.induced.Adj :=
  fun u v => inferInstanceAs
    (Decidable (u ≠ v ∧ ((u.val, v.val) ∈ G.edges ∨ (v.val, u.val) ∈ G.edges)))

/-- Bijection between `Fin G.distinctVertices.length` and the declared vertex subtype. -/
@[expose] def vertexEquiv (G : FinGraph) :
    Fin G.distinctVertices.length ≃ {v // v ∈ G.vertices} where
  toFun i := ⟨G.distinctVertices[i], List.mem_dedup.mp (List.getElem_mem i.isLt)⟩
  invFun v := ⟨G.distinctVertices.idxOf v.val,
    List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr v.property)⟩
  left_inv i := by
    apply Fin.ext
    exact List.Nodup.idxOf_getElem (List.nodup_dedup G.vertices) i.val i.isLt
  right_inv v := by
    apply Subtype.ext
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.mem_dedup.mpr v.property))

end FinGraph

private def delimBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: delimBits bs

private theorem delimBits_append_inj {x₁ x₂ y₁ y₂ : List Bool}
    (h : delimBits x₁ ++ y₁ = delimBits x₂ ++ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  induction x₁ generalizing x₂ with
  | nil =>
    cases x₂ with
    | nil => exact ⟨rfl, by simpa [delimBits] using h⟩
    | cons b bs => simp [delimBits] at h
  | cons b₁ bs₁ ih =>
    cases x₂ with
    | nil => simp [delimBits] at h
    | cons b₂ bs₂ =>
      simp only [delimBits, List.cons_append, List.cons.injEq] at h
      obtain ⟨_, rfl, hrest⟩ := h
      obtain ⟨rfl, rfl⟩ := ih hrest
      exact ⟨rfl, rfl⟩

private def encPairBits (x y : List Bool) : List Bool :=
  delimBits x ++ y

private theorem encPairBits_inj {x₁ x₂ y₁ y₂ : List Bool}
    (h : encPairBits x₁ y₁ = encPairBits x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
  delimBits_append_inj h

private def encNatBits (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

private theorem encNatBits_inj : Function.Injective encNatBits := by
  intro m n h
  have hl := congrArg List.length h
  simpa [encNatBits] using hl

private def encListBits {α : Type} (e : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: delimBits (e a) ++ encListBits e as

private theorem encListBits_inj {α : Type} {e : α → List Bool} (he : Function.Injective e) :
    Function.Injective (encListBits e) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp [encListBits] at h
  | cons a₁ as₁ ih =>
    cases l₂ with
    | nil => simp [encListBits] at h
    | cons a₂ as₂ =>
      simp only [encListBits, List.cons_append, List.cons.injEq] at h
      obtain ⟨_, hrest⟩ := h
      obtain ⟨ha, has⟩ := delimBits_append_inj hrest
      rw [he ha, ih has]

/-- Binary encoding of `Option W` from a binary encoding of `W`. -/
def encOption {W : Type} (encW : W ↪ List Bool) : Option W ↪ List Bool where
  toFun
    | none => [false]
    | some w => true :: encW w
  inj' a b h := by
    cases a <;> cases b
    · rfl
    · simp at h
    · simp at h
    · simp only [List.cons.injEq, true_and, EmbeddingLike.apply_eq_iff_eq] at h
      exact congrArg some h

/-- Binary encoding of `List α` from a binary encoding of `α`. -/
def encList {α : Type} (e : α ↪ List Bool) : List α ↪ List Bool where
  toFun := encListBits e
  inj' := encListBits_inj e.injective

/-- Binary encoding of `FinGraph`. -/
def encGraph : FinGraph ↪ List Bool where
  toFun G :=
    encPairBits
      (encListBits encNatBits G.vertices)
      (encListBits (fun p : ℕ × ℕ => encPairBits (encNatBits p.1) (encNatBits p.2)) G.edges)
  inj' G₁ G₂ h := by
    obtain ⟨hv, he⟩ := encPairBits_inj h
    have hv' : G₁.vertices = G₂.vertices := encListBits_inj encNatBits_inj hv
    have hpair_inj : Function.Injective
        (fun p : ℕ × ℕ => encPairBits (encNatBits p.1) (encNatBits p.2)) := by
      intro p₁ p₂ hp
      obtain ⟨h1, h2⟩ := encPairBits_inj hp
      exact Prod.ext (encNatBits_inj h1) (encNatBits_inj h2)
    have he' : G₁.edges = G₂.edges := encListBits_inj hpair_inj he
    exact FinGraph.ext hv' he'

private theorem computableInPolyTime_of_encoding_eq {α β Γ : Type} [Finite Γ]
    {ea : α → List Γ} {eb : β → List Γ} {f : α → β} (h : ∀ a, eb (f a) = ea a) :
    ComputableInPolyTime ea eb f := by
  rw [computableInPolyTime_iff]
  obtain ⟨M⟩ := computableInPolyTime_iff.mp (computableInPolyTime_id ea)
  exact ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
           time := M.time
           outputsFun := fun a => by simpa [h a] using M.outputsFun a }⟩

/-- An undirected graph on vertex type `V` that allows self-loops: a symmetric set of ordered
vertex pairs `edgePairs : Set (V × V)`, where `(v, v) ∈ edgePairs` represents a self-loop at `v`. -/
@[ext]
structure LoopedGraph (V : Type*) where
  /-- Symmetric set of adjacent vertex pairs; `(v, v) ∈ edgePairs` represents a self-loop at `v`. -/
  edgePairs : Set (V × V)
  /-- Symmetry of adjacency. -/
  symm : ∀ ⦃u v : V⦄, (u, v) ∈ edgePairs → (v, u) ∈ edgePairs

namespace LoopedGraph

variable {U V W : Type*}

/-- Adjacency relation on `H : LoopedGraph V`; `H.Adj v v` holds iff `v` carries a self-loop. -/
@[expose] def Adj (H : LoopedGraph V) (u v : V) : Prop :=
  (u, v) ∈ H.edgePairs

/-- Constructor adjacency characterization for `LoopedGraph.mk`. -/
@[simp]
theorem adj_mk (E : Set (V × V)) (hsym : ∀ ⦃u v : V⦄, (u, v) ∈ E → (v, u) ∈ E) (u v : V) :
    (LoopedGraph.mk E hsym).Adj u v ↔ (u, v) ∈ E :=
  Iff.rfl

@[symm]
theorem adj_symm (H : LoopedGraph V) {u v : V} (h : H.Adj u v) : H.Adj v u :=
  H.symm h

theorem adj_comm (H : LoopedGraph V) (u v : V) : H.Adj u v ↔ H.Adj v u :=
  ⟨fun h => H.symm h, fun h => H.symm h⟩

/-- View a Mathlib `SimpleGraph V` as a loopless `LoopedGraph V`. -/
@[expose] def ofSimpleGraph (G : SimpleGraph V) : LoopedGraph V where
  edgePairs := {p | G.Adj p.1 p.2}
  symm _ _ h := h.symm

@[simp]
theorem ofSimpleGraph_adj (G : SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).Adj u v ↔ G.Adj u v := Iff.rfl

/-- The underlying loopless `SimpleGraph V` obtained by erasing all self-loops of `H`. -/
@[expose] def toSimpleGraph (H : LoopedGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ H.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, H.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem toSimpleGraph_adj (H : LoopedGraph V) (u v : V) :
    H.toSimpleGraph.Adj u v ↔ u ≠ v ∧ H.Adj u v := Iff.rfl

instance instDecidableRelToSimpleGraphAdj (H : LoopedGraph V) [DecidableEq V]
    [DecidableRel H.Adj] : DecidableRel H.toSimpleGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ H.Adj u v))

/-- Vertex `v` carries a self-loop in `H`. -/
@[expose] def HasLoop (H : LoopedGraph V) (v : V) : Prop :=
  H.Adj v v

/-- `H` has no self-loops. -/
@[expose] def IsLoopless (H : LoopedGraph V) : Prop :=
  ∀ v, ¬ H.HasLoop v

theorem isLoopless_ofSimpleGraph (G : SimpleGraph V) : (ofSimpleGraph G).IsLoopless :=
  fun v => G.loopless.irrefl v

/-- An adjacency-preserving homomorphism `G → H` between looped graphs. -/
@[ext]
structure Hom (G : LoopedGraph U) (H : LoopedGraph V) where
  /-- Underlying vertex map. -/
  toFun : U → V
  /-- Adjacency preservation (including loops when present in `G`). -/
  map_adj' : ∀ {u v : U}, G.Adj u v → H.Adj (toFun u) (toFun v)

instance instFunLikeHom (G : LoopedGraph U) (H : LoopedGraph V) :
    FunLike (Hom G H) U V where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem Hom.coe_mk {G : LoopedGraph U} {H : LoopedGraph V} (f : U → V)
    (hf : ∀ {u v : U}, G.Adj u v → H.Adj (f u) (f v)) :
    ⇑(Hom.mk f hf) = f := rfl

@[simp]
theorem Hom.toFun_eq_coe {G : LoopedGraph U} {H : LoopedGraph V} (φ : Hom G H) :
    φ.toFun = ⇑φ := rfl

theorem Hom.map_adj {G : LoopedGraph U} {H : LoopedGraph V} (f : Hom G H) {u v : U}
    (h : G.Adj u v) : H.Adj (f u) (f v) :=
  f.map_adj' h

/-- Equivalence between `Hom G H` and `{f : U → V // ∀ u v, G.Adj u v → H.Adj (f u) (f v)}`. -/
def homEquivSubtype (G : LoopedGraph U) (H : LoopedGraph V) :
    Hom G H ≃ {f : U → V // ∀ u v, G.Adj u v → H.Adj (f u) (f v)} where
  toFun φ := ⟨φ.toFun, fun _ _ h => φ.map_adj h⟩
  invFun φ := ⟨φ.val, fun h => φ.property _ _ h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Isomorphism between looped graphs `G` and `H`. -/
structure Iso (G : LoopedGraph U) (H : LoopedGraph V) extends U ≃ V where
  /-- Bidirectional preservation of adjacency (including self-loops). -/
  map_adj_iff : ∀ {u v : U}, H.Adj (toEquiv u) (toEquiv v) ↔ G.Adj u v

namespace Iso

/-- Identity isomorphism of a looped graph `G`. -/
def refl (G : LoopedGraph U) : Iso G G :=
  { Equiv.refl U with map_adj_iff := Iff.rfl }

/-- Inverse of a looped-graph isomorphism `e : Iso G H`. -/
def symm {G : LoopedGraph U} {H : LoopedGraph V} (e : Iso G H) : Iso H G :=
  { e.toEquiv.symm with
    map_adj_iff := fun {u v} => by
      have h := e.map_adj_iff (u := e.toEquiv.symm u) (v := e.toEquiv.symm v)
      simpa using h.symm }

/-- Composition of looped-graph isomorphisms `e₁ : Iso G H` and `e₂ : Iso H K`. -/
def trans {G : LoopedGraph U} {H : LoopedGraph V} {K : LoopedGraph W}
    (e₁ : Iso G H) (e₂ : Iso H K) : Iso G K :=
  { e₁.toEquiv.trans e₂.toEquiv with
    map_adj_iff := (e₂.map_adj_iff).trans e₁.map_adj_iff }

/-- Post-composition with a target isomorphism bijects homomorphism sets. -/
def homCongrRight (G : LoopedGraph U) {H : LoopedGraph V} {K : LoopedGraph W}
    (e : Iso H K) : Hom G H ≃ Hom G K where
  toFun φ := ⟨e.toEquiv ∘ φ, fun h => e.map_adj_iff.2 (φ.map_adj h)⟩
  invFun ψ := ⟨e.toEquiv.symm ∘ ψ, fun h => (e.symm.map_adj_iff).2 (ψ.map_adj h)⟩
  left_inv φ := by ext u; exact e.toEquiv.symm_apply_apply (φ u)
  right_inv ψ := by ext u; exact e.toEquiv.apply_symm_apply (ψ u)

end Iso

/-! ### Structural Graph Classes of Focke, Goldberg, and Živný (2021) -/

/-- `H` is **connected** if its underlying simple graph `H.toSimpleGraph` is connected (in
particular, its vertex type is nonempty). -/
@[expose] def IsConnected (H : LoopedGraph V) : Prop :=
  H.toSimpleGraph.Connected

/-- `H` is **square-free** if its underlying simple graph contains no 4-cycle $C_4$ as a subgraph
(no four pairwise distinct vertices $v_0, v_1, v_2, v_3$ with edges
$v_0 v_1, v_1 v_2, v_2 v_3, v_3 v_0$). -/
@[expose] def IsSquareFree (H : LoopedGraph V) : Prop :=
  ¬ ∃ v₀ v₁ v₂ v₃ : V,
    v₀ ≠ v₁ ∧ v₁ ≠ v₂ ∧ v₂ ≠ v₃ ∧ v₃ ≠ v₀ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₃ ∧
    H.toSimpleGraph.Adj v₀ v₁ ∧ H.toSimpleGraph.Adj v₁ v₂ ∧
    H.toSimpleGraph.Adj v₂ v₃ ∧ H.toSimpleGraph.Adj v₃ v₀

/-- `H` is a **reflexive clique** if every pair of vertices (including `u = v`) is adjacent. -/
@[expose] def IsReflexiveClique (H : LoopedGraph V) : Prop :=
  ∀ u v : V, H.Adj u v

/-- `H` is an **irreflexive complete bipartite graph** if it is loopless and its vertex set
partitions into two disjoint parts `A, B` with edges precisely between `A` and `B`. -/
@[expose] def IsIrreflexiveCompleteBipartite (H : LoopedGraph V) : Prop :=
  H.IsLoopless ∧ ∃ A B : Set V, Disjoint A B ∧ A ∪ B = Set.univ ∧
    ∀ u v : V, H.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- `H` is an **irreflexive caterpillar** if it is a loopless tree (`toSimpleGraph.IsTree`) whose
vertices are all within distance `1` of a duplicate-free spine walk `p`. -/
@[expose] def IsIrreflexiveCaterpillar (H : LoopedGraph V) : Prop :=
  H.IsLoopless ∧ H.toSimpleGraph.IsTree ∧
    ∃ p : List V, p.Nodup ∧ p.IsChain H.toSimpleGraph.Adj ∧
      ∀ v : V, v ∈ p ∨ ∃ u ∈ p, H.toSimpleGraph.Adj v u

/-- `H` possesses the **$\mathcal{H}_{\mathrm{BIS}}$ looped clique-chain skeleton** of Focke,
Goldberg, and Živný (2021, Definition 10): there exist a positive integer `m`, injective looped
pivot vertices `p : Fin (m + 2) → V`, and reflexive cliques `K : Fin (m + 1) → Set V` such that
`p i, p (i + 1) ∈ K i`, consecutive cliques intersect solely at `{p (i + 1)}`, non-consecutive
cliques are disjoint, every looped vertex lies in some `K i`, and every edge of `H` between two
looped vertices lies inside a single clique `K k`. Every graph in $\mathcal{H}_{\mathrm{BIS}}$
satisfies this condition. -/
@[expose] def HasBISLoopedSkeleton (H : LoopedGraph V) : Prop :=
  ∃ (m : ℕ) (p : Fin (m + 2) → V) (K : Fin (m + 1) → Set V),
    0 < m ∧
    Function.Injective p ∧
    (∀ i : Fin (m + 2), H.HasLoop (p i)) ∧
    (∀ i : Fin (m + 1), ∀ u ∈ K i, ∀ v ∈ K i, H.Adj u v) ∧
    (∀ i : Fin (m + 1), p ⟨i.val, by omega⟩ ∈ K i ∧ p ⟨i.val + 1, by omega⟩ ∈ K i) ∧
    (∀ i : Fin m, K ⟨i.val, by omega⟩ ∩ K ⟨i.val + 1, by omega⟩ = {p ⟨i.val + 1, by omega⟩}) ∧
    (∀ i j : Fin (m + 1), i.val + 1 < j.val → Disjoint (K i) (K j)) ∧
    (∀ w : V, H.HasLoop w → ∃ i : Fin (m + 1), w ∈ K i) ∧
    (∀ u v : V, H.HasLoop u → H.HasLoop v → H.Adj u v →
      ∃ k : Fin (m + 1), u ∈ K k ∧ v ∈ K k)

/-! ### Counting Homomorphisms `#Hom(H)` -/

/-- **`#Hom(H)`**: the number of graph homomorphisms from the simple graph `G.induced` (on the
declared vertices of `G`) to the fixed looped target graph `H`. -/
@[expose] noncomputable def homCount (H : LoopedGraph W) (G : FinGraph) : ℕ :=
  Nat.card (Hom (ofSimpleGraph G.induced) H)

theorem Iso.homCount_eq {H₁ : LoopedGraph V} {H₂ : LoopedGraph W} (e : Iso H₁ H₂) (G : FinGraph) :
    homCount H₁ G = homCount H₂ G :=
  Nat.card_congr (e.homCongrRight (ofSimpleGraph G.induced))

/-- Explicit finite-coloring formula for `homCount H G` over `Fin G.distinctVertices.length → W`. -/
theorem homCount_eq_card_filter [Fintype W] (H : LoopedGraph W)
    [DecidableRel H.Adj] (G : FinGraph) :
    homCount H G =
      (Finset.univ.filter fun c : Fin G.distinctVertices.length → W =>
        ∀ i j : Fin G.distinctVertices.length,
          G.induced.Adj (G.vertexEquiv i) (G.vertexEquiv j) → H.Adj (c i) (c j)).card := by
  unfold homCount
  let Pred (c : Fin G.distinctVertices.length → W) : Prop :=
    ∀ i j : Fin G.distinctVertices.length,
      G.induced.Adj (G.vertexEquiv i) (G.vertexEquiv j) → H.Adj (c i) (c j)
  have hequiv : Hom (ofSimpleGraph G.induced) H ≃ {c : Fin G.distinctVertices.length →
    W // Pred c} :=
    { toFun := fun φ => ⟨fun i => φ (G.vertexEquiv i), fun i j hadj => φ.map_adj hadj⟩
      invFun := fun ⟨c, hc⟩ =>
        ⟨fun v => c (G.vertexEquiv.symm v), fun {u v} hadj => by
          have hadj' : G.induced.Adj (G.vertexEquiv (G.vertexEquiv.symm u))
              (G.vertexEquiv (G.vertexEquiv.symm v)) := by
            simpa using hadj
          exact hc _ _ hadj'⟩
      left_inv := fun φ => by ext v; simp
      right_inv := fun ⟨c, _⟩ => by ext i; simp }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]

end LoopedGraph

/-! ### Pinned Graphs and Retraction Counting `#Ret(H)` -/

/-- An instance `(G, S)` of the **retraction / singleton-or-full list homomorphism counting
problem `#Ret(H)`** for a target vertex type `W`: an undirected loopless graph `G` together with an
optional pinned color `pins[i] : Option W` for each position `i` of `G.distinctVertices` (`none`
denoting the full list `S_v = W` and `some c` denoting the singleton list `S_v = {c}`). -/
@[ext]
structure PinnedGraph (W : Type*) where
  /-- Underlying finite undirected simple graph. -/
  graph : FinGraph
  /-- Optional pinned color at each position of `graph.distinctVertices` (`none` = unpinned). -/
  pins : List (Option W)
  deriving DecidableEq

/-- Lookup the optional pin of the `i`-th distinct declared vertex of `I.graph`. -/
@[expose] def PinnedGraph.pinAt {W : Type*} (I : PinnedGraph W)
    (i : Fin I.graph.distinctVertices.length) : Option W :=
  I.pins.getD i.val none

/-- `I.pinAt i` agrees with `I.pins.getD i.val none`. -/
theorem PinnedGraph.pinAt_eq_getD {W : Type*} (I : PinnedGraph W)
    (i : Fin I.graph.distinctVertices.length) :
    I.pinAt i = I.pins.getD i.val none :=
  rfl

/-- `I.pinAt i` agrees with `(I.pins.drop i.val).headD none`. -/
theorem PinnedGraph.pinAt_eq_headD_drop {W : Type*} (I : PinnedGraph W)
    (i : Fin I.graph.distinctVertices.length) :
    I.pinAt i = (I.pins.drop i.val).headD none := by
  simp [PinnedGraph.pinAt, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

private theorem encodeProdList_inj {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (hea : Function.Injective ea) (heb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  intro p₁ p₂ h
  have h1 : (encodeProdList ea eb p₁).filterMap (Sum.elim some (fun _ => none)) =
      (encodeProdList ea eb p₂).filterMap (Sum.elim some (fun _ => none)) :=
    congrArg (List.filterMap (Sum.elim some (fun _ => none))) h
  have h2 : (encodeProdList ea eb p₁).filterMap (Sum.elim (fun _ => none) some) =
      (encodeProdList ea eb p₂).filterMap (Sum.elim (fun _ => none) some) :=
    congrArg (List.filterMap (Sum.elim (fun _ => none) some)) h
  simp only [encodeProdList_def, List.filterMap_append, List.filterMap_map] at h1 h2
  have hfst : ea p₁.1 = ea p₂.1 := by simpa [Function.comp_def] using h1
  have hsnd : eb p₁.2 = eb p₂.2 := by simpa [Function.comp_def] using h2
  exact Prod.ext (hea hfst) (heb hsnd)

/-- Encoding of `PinnedGraph W` given a finite binary encoding `encW : W ↪ List Bool`. -/
def encPinnedGraph {W : Type} (encW : W ↪ List Bool) :
    PinnedGraph W ↪ List (Bool ⊕ Bool) where
  toFun I := encodeProdList encGraph (encList (encOption encW)) (I.graph, I.pins)
  inj' I₁ I₂ h := by
    have hp := encodeProdList_inj encGraph.injective (encList (encOption encW)).injective h
    exact PinnedGraph.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

@[simp]
theorem encPinnedGraph_apply {W : Type} (encW : W ↪ List Bool) (I : PinnedGraph W) :
    encPinnedGraph encW I = encodeProdList encGraph (encList (encOption encW)) (I.graph, I.pins) :=
  by rfl

theorem computableInPolyTime_pinnedGraph_graph {W : Type} (encW : W ↪ List Bool) :
    ComputableInPolyTime (encPinnedGraph encW) encGraph PinnedGraph.graph :=
  (computableInPolyTime_of_encoding_eq
    (f := fun I : PinnedGraph W => (I.graph, I.pins)) fun _ => rfl).comp
    (computableInPolyTime_fst encGraph (encList (encOption encW)))

theorem computableInPolyTime_pinnedGraph_pins {W : Type} (encW : W ↪ List Bool) :
    ComputableInPolyTime (encPinnedGraph encW) (encList (encOption encW)) PinnedGraph.pins :=
  (computableInPolyTime_of_encoding_eq
    (f := fun I : PinnedGraph W => (I.graph, I.pins)) fun _ => rfl).comp
    (computableInPolyTime_snd encGraph (encList (encOption encW)))

theorem computableInPolyTime_pinnedGraph_mk {W : Type} (encW : W ↪ List Bool) :
    ComputableInPolyTime (encodeProdList encGraph (encList (encOption encW))) (encPinnedGraph encW)
      (fun p : FinGraph × List (Option W) => PinnedGraph.mk p.1 p.2) :=
  computableInPolyTime_of_encoding_eq fun _ => rfl

namespace LoopedGraph

/-- A vertex map `σ : {v // v ∈ I.graph.vertices} → W` is a **retraction** (list homomorphism for
singleton-or-full lists) from `I : PinnedGraph W` to `H : LoopedGraph W` if it is a graph
homomorphism `I.graph.induced → H` and respects every `some c` pin in `I`. -/
@[expose] def IsRetraction {W : Type*} (H : LoopedGraph W) (I : PinnedGraph W)
    (σ : {v // v ∈ I.graph.vertices} → W) : Prop :=
  (∀ u v, I.graph.induced.Adj u v → H.Adj (σ u) (σ v)) ∧
    ∀ (i : Fin I.graph.distinctVertices.length) (c : W),
      I.pinAt i = some c → σ (I.graph.vertexEquiv i) = c

/-- **`#Ret(H)`**: the number of retractions from `I : PinnedGraph W` to `H : LoopedGraph W`. -/
@[expose] noncomputable def retCount {W : Type*} (H : LoopedGraph W) (I : PinnedGraph W) : ℕ :=
  Nat.card {σ : {v // v ∈ I.graph.vertices} → W // H.IsRetraction I σ}

/-- Rewrites `H.retCount I` to the cardinality of any pointwise-equivalent predicate `P`. -/
theorem retCount_eq_natCard_of_iff {W : Type*} (H : LoopedGraph W) (I : PinnedGraph W)
    {P : ({v // v ∈ I.graph.vertices} → W) → Prop}
    (hP : ∀ σ, H.IsRetraction I σ ↔ P σ) :
    H.retCount I = Nat.card {σ : {v // v ∈ I.graph.vertices} → W // P σ} :=
  Nat.card_congr (Equiv.subtypeEquivRight hP)

/-- Explicit finite-coloring formula for `retCount H I` over
`Fin I.graph.distinctVertices.length → W`. -/
theorem retCount_eq_card_filter {W : Type*} [Fintype W] [DecidableEq W]
    (H : LoopedGraph W) [DecidableRel H.Adj] (I : PinnedGraph W) :
    H.retCount I =
      (Finset.univ.filter fun c : Fin I.graph.distinctVertices.length → W =>
        (∀ i j : Fin I.graph.distinctVertices.length,
          I.graph.induced.Adj (I.graph.vertexEquiv i) (I.graph.vertexEquiv j) →
            H.Adj (c i) (c j)) ∧
        (∀ (i : Fin I.graph.distinctVertices.length) (w : W),
          I.pinAt i = some w → c i = w)).card := by
  unfold retCount
  let Pred (c : Fin I.graph.distinctVertices.length → W) : Prop :=
    (∀ i j : Fin I.graph.distinctVertices.length,
      I.graph.induced.Adj (I.graph.vertexEquiv i) (I.graph.vertexEquiv j) →
        H.Adj (c i) (c j)) ∧
    (∀ (i : Fin I.graph.distinctVertices.length) (w : W),
      I.pinAt i = some w → c i = w)
  have hequiv :
      {σ : {v // v ∈ I.graph.vertices} → W // H.IsRetraction I σ} ≃
        {c : Fin I.graph.distinctVertices.length → W // Pred c} :=
    { toFun := fun ⟨σ, hadj, hpin⟩ =>
        ⟨fun i => σ (I.graph.vertexEquiv i),
          ⟨fun i j hij => hadj _ _ hij, fun i w hw => hpin i w hw⟩⟩
      invFun := fun ⟨c, hcadj, hcpin⟩ =>
        ⟨fun v => c (I.graph.vertexEquiv.symm v),
          ⟨fun u v huv => by
            have huv' : I.graph.induced.Adj
                (I.graph.vertexEquiv (I.graph.vertexEquiv.symm u))
                (I.graph.vertexEquiv (I.graph.vertexEquiv.symm v)) := by
              simpa using huv
            exact hcadj _ _ huv',
           fun i w hw => by simpa using hcpin i w hw⟩⟩
      left_inv := fun ⟨σ, _⟩ => by ext v; simp
      right_inv := fun ⟨c, _⟩ => by ext i; simp }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- An unpinned `PinnedGraph` (`pins = []`) has the exact same retraction count as `homCount`. -/
theorem retCount_of_nil_eq_homCount {W : Type*} (H : LoopedGraph W) (G : FinGraph) :
    H.retCount ⟨G, []⟩ = H.homCount G := by
  unfold retCount homCount
  refine Nat.card_congr
    { toFun := fun ⟨σ, hadj, _⟩ => ⟨σ, fun h => hadj _ _ h⟩
      invFun := fun φ => ⟨φ, ⟨fun _ _ h => φ.map_adj h, fun i c hc => by
        simp [PinnedGraph.pinAt] at hc⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end LoopedGraph

private def twoVertexLoopedPath : LoopedGraph Bool where
  edgePairs := {p | (p.1 || p.2) = true}
  symm a b := by cases a <;> cases b <;> simp

private local instance instDecidableRelTwoVertexLoopedPathAdj :
    DecidableRel twoVertexLoopedPath.Adj :=
  fun a b => Bool.decEq (a || b) true

-- Non-vacuity check: on the 2-vertex looped path with one looped and one unlooped vertex,
-- unpinned and pinned retraction counts differ (`3` vs `1` on an edge).
example :
    twoVertexLoopedPath.retCount ⟨⟨[0, 1], [(0, 1)]⟩, []⟩ = 3 ∧
      twoVertexLoopedPath.retCount ⟨⟨[0, 1], [(0, 1)]⟩, [some false, none]⟩ = 1 := by
  constructor <;>
  · rw [LoopedGraph.retCount_eq_card_filter]
    decide

end PaperLib
