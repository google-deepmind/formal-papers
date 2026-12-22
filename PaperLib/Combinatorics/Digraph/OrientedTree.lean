module

public import PaperLib.Combinatorics.Digraph.Ends
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Oriented Trees, Arborescences, Stars, and Combs in Digraphs

This module develops oriented trees, out- and in-arborescences, directed leaf sets, stars,
subdivided infinite stars, out- and in-combs, and basic tree/arborescence surgery on `Digraph V`
for arbitrary universe-polymorphic vertex types, building on
`PaperLib.Combinatorics.Digraph.Ends` and `Mathlib.Combinatorics.SimpleGraph.Acyclic`:

1. **Asymmetry, inclusive underlying simple graph, oriented trees, and arborescences**:
   `Subgraph.IsAsymmetric`, `Subgraph.underlyingGraph`, `Subgraph.underlyingGraphReverseIso`,
   `Subgraph.IsOrientedTree`, `Subgraph.IsOutArborescence`, `Subgraph.IsInArborescence`,
   `Subgraph.outLeaves`, and `Subgraph.inLeaves`, together with converse duality laws.
2. **Stars, subdivided infinite stars, and combs**:
   `Subgraph.IsOutStar`, `Subgraph.IsInStar`, `Subgraph.IsSubdividedInfiniteOutStar`,
   `Subgraph.IsSubdividedInfiniteInStar`, `Subgraph.IsOutComb`, and `Subgraph.IsInComb`, with
   arc-reversal equivalences.
3. **Structural properties of out-arborescences and dipath surgery**:
   Acyclicity under single-vertex amalgamation, absence of directed cycles, uniqueness of incoming
   arcs and dipath lengths in out-arborescences, and subdigraph extraction lemmas.

## Main declarations

- `Digraph.Subgraph.IsAsymmetric`, `Digraph.Subgraph.underlyingGraph`,
  `Digraph.Subgraph.IsOrientedTree`, `Digraph.Subgraph.IsOutArborescence`,
  `Digraph.Subgraph.IsInArborescence`, `Digraph.Subgraph.outLeaves`,
  `Digraph.Subgraph.inLeaves`
- `Digraph.Subgraph.IsOutStar`, `Digraph.Subgraph.IsInStar`,
  `Digraph.Subgraph.IsSubdividedInfiniteOutStar`,
  `Digraph.Subgraph.IsSubdividedInfiniteInStar`, `Digraph.Subgraph.IsOutComb`,
  `Digraph.Subgraph.IsInComb`
- `Digraph.Subgraph.IsOutArborescence.not_transGen_self`,
  `Digraph.Subgraph.IsOutArborescence.inNeighborSet_root_eq_empty`,
  `Digraph.Subgraph.IsOutArborescence.eq_of_adj_of_adj`,
  `Digraph.Subgraph.IsOutArborescence.not_reflTransGen_and_of_adj_ne`,
  `Digraph.Subgraph.IsOutArborescence.of_le_of_forall_reachable`,
  `Digraph.Subgraph.IsOutArborescence.sup_dipath`,
  `Digraph.Subgraph.IsOutComb.of_ray_and_teeth`

## References

* Matthias Hamann, Karl Heuer, *An End Degree for Digraphs*, arXiv:2412.01514 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation Set

namespace Digraph

/-! ### 1. Oriented Trees, Arborescences, Leaves, Stars, and Combs -/

namespace Subgraph

section Definitions
variable {V : Type*} {D : Digraph V}

/-- A subdigraph `T` is asymmetric if it contains no pair of antiparallel arcs. -/
def IsAsymmetric (T : Subgraph D) : Prop := ∀ ⦃u v⦄, T.Adj u v → ¬T.Adj v u

/-- Definitional unfolding of `Subgraph.IsAsymmetric`. -/
lemma isAsymmetric_def (T : Subgraph D) :
    T.IsAsymmetric ↔ ∀ ⦃u v⦄, T.Adj u v → ¬T.Adj v u := .rfl

/-- Arc reversal preserves and reflects asymmetry of subdigraphs. -/
@[simp] theorem isAsymmetric_reverse_iff (T : Subgraph D) :
    T.reverse.IsAsymmetric ↔ T.IsAsymmetric :=
  ⟨fun h _ _ huv hvu ↦ h hvu huv, fun h _ _ huv hvu ↦ h hvu huv⟩

/-- An asymmetric subdigraph has no self-loops. -/
theorem IsAsymmetric.not_adj_self {T : Subgraph D} (h : T.IsAsymmetric) (v : V) :
    ¬T.Adj v v := fun hv ↦ h hv hv

/-- Endpoints of an arc in an asymmetric subdigraph are distinct. -/
theorem IsAsymmetric.ne_of_adj {T : Subgraph D} (h : T.IsAsymmetric) {u v : V}
    (huv : T.Adj u v) : u ≠ v := fun heq ↦ h.not_adj_self u (heq ▸ huv)

/-- Asymmetry is downward closed under subdigraph inclusion. -/
theorem IsAsymmetric.anti {T₁ T₂ : Subgraph D} (hle : T₁ ≤ T₂) (h : T₂.IsAsymmetric) :
    T₁.IsAsymmetric := fun _ _ huv hvu ↦ h (hle.2 huv) (hle.2 hvu)

/-- The inclusive underlying simple graph of a subdigraph `T` on its vertex subtype `T.verts`. -/
def underlyingGraph (T : Subgraph D) : SimpleGraph T.verts where
  Adj u v := u ≠ v ∧ (T.Adj u.val v.val ∨ T.Adj v.val u.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `Subgraph.underlyingGraph`. -/
lemma underlyingGraph_def (T : Subgraph D) :
    T.underlyingGraph =
      ⟨fun u v ↦ u ≠ v ∧ (T.Adj u.val v.val ∨ T.Adj v.val u.val),
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩, ⟨fun _ h ↦ h.1 rfl⟩⟩ := rfl

/-- Adjacency in `T.underlyingGraph` forgets arc orientation between distinct vertices. -/
@[simp, grind =] theorem underlyingGraph_adj (T : Subgraph D) (u v : T.verts) :
    T.underlyingGraph.Adj u v ↔ u ≠ v ∧ (T.Adj u.val v.val ∨ T.Adj v.val u.val) := .rfl

/-- Arc reversal induces a canonical simple-graph isomorphism on `underlyingGraph`. -/
def underlyingGraphReverseIso (T : Subgraph D) :
    T.reverse.underlyingGraph ≃g T.underlyingGraph :=
  ⟨Equiv.refl T.verts,
    ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h.symm⟩, fun ⟨hne, h⟩ ↦ ⟨hne, h.symm⟩⟩⟩

/-- Arc reversal preserves and reflects acyclicity of `underlyingGraph`. -/
@[simp] theorem isAcyclic_underlyingGraph_reverse_iff (T : Subgraph D) :
    T.reverse.underlyingGraph.IsAcyclic ↔ T.underlyingGraph.IsAcyclic :=
  T.underlyingGraphReverseIso.isAcyclic_iff

/-- Arc reversal preserves and reflects the tree property of `underlyingGraph`. -/
@[simp] theorem isTree_underlyingGraph_reverse_iff (T : Subgraph D) :
    T.reverse.underlyingGraph.IsTree ↔ T.underlyingGraph.IsTree := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Nonempty T.verts := h.connected.nonempty
    exact ⟨⟨fun u v ↦ (h.connected.preconnected
        (T.underlyingGraphReverseIso.symm u) (T.underlyingGraphReverseIso.symm v)).elim fun w ↦
      ⟨w.map T.underlyingGraphReverseIso.toHom⟩⟩,
      T.underlyingGraphReverseIso.isAcyclic_iff.mp h.isAcyclic⟩
  · have : Nonempty T.reverse.verts := h.connected.nonempty
    exact ⟨⟨fun u v ↦ (h.connected.preconnected
        (T.underlyingGraphReverseIso u) (T.underlyingGraphReverseIso v)).elim fun w ↦
      ⟨w.map T.underlyingGraphReverseIso.symm.toHom⟩⟩,
      T.underlyingGraphReverseIso.isAcyclic_iff.mpr h.isAcyclic⟩

/-- A subdigraph `T` is an oriented tree if it is asymmetric, has nonempty vertex set, and has a
tree as its underlying simple graph. -/
def IsOrientedTree (T : Subgraph D) : Prop :=
  T.IsAsymmetric ∧ T.verts.Nonempty ∧ T.underlyingGraph.IsTree

/-- Definitional unfolding of `Subgraph.IsOrientedTree`. -/
lemma isOrientedTree_def (T : Subgraph D) :
    T.IsOrientedTree ↔ T.IsAsymmetric ∧ T.verts.Nonempty ∧ T.underlyingGraph.IsTree := .rfl

/-- Arc reversal preserves and reflects oriented trees. -/
@[simp] theorem isOrientedTree_reverse_iff (T : Subgraph D) :
    T.reverse.IsOrientedTree ↔ T.IsOrientedTree :=
  and_congr (isAsymmetric_reverse_iff T)
    (and_congr Iff.rfl (isTree_underlyingGraph_reverse_iff T))

/-- A subdigraph `T` is an out-arborescence rooted at `r` if it is an oriented tree containing `r`
from which every vertex of `T` is reachable by a directed walk in `T`. -/
def IsOutArborescence (T : Subgraph D) (r : V) : Prop :=
  T.IsOrientedTree ∧ r ∈ T.verts ∧ ∀ y ∈ T.verts, ReflTransGen T.Adj r y

/-- Definitional unfolding of `Subgraph.IsOutArborescence`. -/
lemma isOutArborescence_def (T : Subgraph D) (r : V) :
    T.IsOutArborescence r ↔
      T.IsOrientedTree ∧ r ∈ T.verts ∧ ∀ y ∈ T.verts, ReflTransGen T.Adj r y := .rfl

/-- A subdigraph `T` is an in-arborescence rooted at `r` if `T.reverse` is an out-arborescence
rooted at `r`. -/
def IsInArborescence (T : Subgraph D) (r : V) : Prop := T.reverse.IsOutArborescence r

/-- Definitional unfolding of `Subgraph.IsInArborescence`. -/
lemma isInArborescence_def (T : Subgraph D) (r : V) :
    T.IsInArborescence r ↔ T.reverse.IsOutArborescence r := .rfl

/-- Arc reversal exchanges out-arborescences and in-arborescences. -/
@[simp] theorem isOutArborescence_reverse_iff (T : Subgraph D) (r : V) :
    T.reverse.IsOutArborescence r ↔ T.IsInArborescence r := .rfl

/-- Arc reversal exchanges in-arborescences and out-arborescences. -/
@[simp] theorem isInArborescence_reverse_iff (T : Subgraph D) (r : V) :
    T.reverse.IsInArborescence r ↔ T.IsOutArborescence r := .rfl

/-- The set of out-leaves (sinks) of `T`: vertices of `T` with no out-neighbors in `T`. -/
def outLeaves (T : Subgraph D) : Set V := {v ∈ T.verts | T.outNeighborSet v = ∅}

/-- Definitional unfolding of `Subgraph.outLeaves`. -/
lemma outLeaves_def (T : Subgraph D) : T.outLeaves = {v ∈ T.verts | T.outNeighborSet v = ∅} := rfl

/-- The set of in-leaves (sources) of `T`: vertices of `T` with no in-neighbors in `T`. -/
def inLeaves (T : Subgraph D) : Set V := {v ∈ T.verts | T.inNeighborSet v = ∅}

/-- Definitional unfolding of `Subgraph.inLeaves`. -/
lemma inLeaves_def (T : Subgraph D) : T.inLeaves = {v ∈ T.verts | T.inNeighborSet v = ∅} := rfl

/-- Arc reversal exchanges `outLeaves` and `inLeaves`. -/
@[simp] theorem outLeaves_reverse (T : Subgraph D) : T.reverse.outLeaves = T.inLeaves := rfl

/-- Arc reversal exchanges `inLeaves` and `outLeaves`. -/
@[simp] theorem inLeaves_reverse (T : Subgraph D) : T.reverse.inLeaves = T.outLeaves := rfl

/-- A subdigraph `S` is an out-star with center `c` if it is an out-arborescence rooted at `c`
whose arcs are precisely `(c, v)` for `v ∈ S.verts \ {c}`. -/
def IsOutStar (S : Subgraph D) (c : V) : Prop :=
  S.IsOutArborescence c ∧ ∀ u v, S.Adj u v ↔ u = c ∧ v ∈ S.verts \ {c}

/-- Definitional unfolding of `Subgraph.IsOutStar`. -/
lemma isOutStar_def (S : Subgraph D) (c : V) :
    S.IsOutStar c ↔ S.IsOutArborescence c ∧ ∀ u v, S.Adj u v ↔ u = c ∧ v ∈ S.verts \ {c} := .rfl

/-- A subdigraph `S` is an in-star with center `c` if `S.reverse` is an out-star with center `c`. -/
def IsInStar (S : Subgraph D) (c : V) : Prop := S.reverse.IsOutStar c

/-- Definitional unfolding of `Subgraph.IsInStar`. -/
lemma isInStar_def (S : Subgraph D) (c : V) : S.IsInStar c ↔ S.reverse.IsOutStar c := .rfl

/-- Arc reversal exchanges out-stars and in-stars. -/
@[simp] theorem isOutStar_reverse_iff (S : Subgraph D) (c : V) :
    S.reverse.IsOutStar c ↔ S.IsInStar c := .rfl

/-- Arc reversal exchanges in-stars and out-stars. -/
@[simp] theorem isInStar_reverse_iff (S : Subgraph D) (c : V) :
    S.reverse.IsInStar c ↔ S.IsOutStar c := .rfl

/-- A subdigraph `S` is a subdivided infinite out-star with center `c` and infinite leaf set `L`
(`c ∉ L`) if `S` is the union of `{c}`--`{ℓ}` dipaths (`ℓ ∈ L`) pairwise intersecting only at `c`.
-/
def IsSubdividedInfiniteOutStar (S : Subgraph D) (c : V) (L : Set V) : Prop :=
  L.Infinite ∧ c ∉ L ∧ ∃ P : L → Subgraph D,
    S = ⨆ ℓ : L, P ℓ ∧
    (∀ ℓ : L, (P ℓ).IsABDipath {c} {ℓ.val}) ∧
    Pairwise fun ℓ₁ ℓ₂ ↦ (P ℓ₁).verts ∩ (P ℓ₂).verts = {c}

/-- Definitional unfolding of `Subgraph.IsSubdividedInfiniteOutStar`. -/
lemma isSubdividedInfiniteOutStar_def (S : Subgraph D) (c : V) (L : Set V) :
    S.IsSubdividedInfiniteOutStar c L ↔
      L.Infinite ∧ c ∉ L ∧ ∃ P : L → Subgraph D,
        S = ⨆ ℓ : L, P ℓ ∧
        (∀ ℓ : L, (P ℓ).IsABDipath {c} {ℓ.val}) ∧
        Pairwise fun ℓ₁ ℓ₂ ↦ (P ℓ₁).verts ∩ (P ℓ₂).verts = {c} := .rfl

/-- A subdigraph `S` is a subdivided infinite in-star with center `c` and leaf set `L` if
`S.reverse` is a subdivided infinite out-star with center `c` and leaf set `L`. -/
def IsSubdividedInfiniteInStar (S : Subgraph D) (c : V) (L : Set V) : Prop :=
  S.reverse.IsSubdividedInfiniteOutStar c L

/-- Definitional unfolding of `Subgraph.IsSubdividedInfiniteInStar`. -/
lemma isSubdividedInfiniteInStar_def (S : Subgraph D) (c : V) (L : Set V) :
    S.IsSubdividedInfiniteInStar c L ↔ S.reverse.IsSubdividedInfiniteOutStar c L := .rfl

/-- Arc reversal exchanges subdivided infinite out-stars and subdivided infinite in-stars. -/
@[simp] theorem isSubdividedInfiniteOutStar_reverse_iff (S : Subgraph D) (c : V) (L : Set V) :
    S.reverse.IsSubdividedInfiniteOutStar c L ↔ S.IsSubdividedInfiniteInStar c L := .rfl

/-- Arc reversal exchanges subdivided infinite in-stars and subdivided infinite out-stars. -/
@[simp] theorem isSubdividedInfiniteInStar_reverse_iff (S : Subgraph D) (c : V) (L : Set V) :
    S.reverse.IsSubdividedInfiniteInStar c L ↔ S.IsSubdividedInfiniteOutStar c L := .rfl

/-- A subdigraph `C` is an out-comb rooted at `x` with infinite tooth set `T` if `C` is an
out-arborescence rooted at `x` decomposing as a spine ray `R` starting at `x` together with
pairwise vertex-disjoint `R.verts`--`{t}` dipaths (`t ∈ T`). -/
def IsOutComb (C : Subgraph D) (x : V) (T : Set V) : Prop :=
  C.IsOutArborescence x ∧ T.Infinite ∧ ∃ (R : Subgraph D) (P : T → Subgraph D),
    R ≤ C ∧ R.IsRay ∧ x ∈ R.verts ∧ R.inNeighborSet x = ∅ ∧
    C = R ⊔ ⨆ t : T, P t ∧
    (∀ t : T, (P t).IsABDipath R.verts {t.val}) ∧
    Pairwise fun t₁ t₂ ↦ Disjoint (P t₁).verts (P t₂).verts

/-- Definitional unfolding of `Subgraph.IsOutComb`. -/
lemma isOutComb_def (C : Subgraph D) (x : V) (T : Set V) :
    C.IsOutComb x T ↔
      C.IsOutArborescence x ∧ T.Infinite ∧ ∃ (R : Subgraph D) (P : T → Subgraph D),
        R ≤ C ∧ R.IsRay ∧ x ∈ R.verts ∧ R.inNeighborSet x = ∅ ∧
        C = R ⊔ ⨆ t : T, P t ∧
        (∀ t : T, (P t).IsABDipath R.verts {t.val}) ∧
        Pairwise fun t₁ t₂ ↦ Disjoint (P t₁).verts (P t₂).verts := .rfl

/-- A subdigraph `C` is an in-comb rooted at `x` with tooth set `T` if `C.reverse` is an out-comb
rooted at `x` with tooth set `T`. -/
def IsInComb (C : Subgraph D) (x : V) (T : Set V) : Prop := C.reverse.IsOutComb x T

/-- Definitional unfolding of `Subgraph.IsInComb`. -/
lemma isInComb_def (C : Subgraph D) (x : V) (T : Set V) :
    C.IsInComb x T ↔ C.reverse.IsOutComb x T := .rfl

/-- Arc reversal exchanges out-combs and in-combs. -/
@[simp] theorem isOutComb_reverse_iff (C : Subgraph D) (x : V) (T : Set V) :
    C.reverse.IsOutComb x T ↔ C.IsInComb x T := .rfl

/-- Arc reversal exchanges in-combs and out-combs. -/
@[simp] theorem isInComb_reverse_iff (C : Subgraph D) (x : V) (T : Set V) :
    C.reverse.IsInComb x T ↔ C.IsOutComb x T := .rfl

end Definitions

/-! ### 2. Structural Properties of Out-Arborescences and Dipath Surgery -/

section TreeSurgery
variable {V : Type*} {D : Digraph V}

private lemma reflTransGen_mono {r p : V → V → Prop} (h : ∀ ⦃a b⦄, r a b → p a b)
    {a b : V} (hab : ReflTransGen r a b) : ReflTransGen p a b := by
  induction hab with | refl => exact .refl | tail _ hbc ih => exact ih.tail (h hbc)

private lemma reflTransGen_trans_right {r : V → V → Prop} {a b c : V}
    (hab : ReflTransGen r a b) (hbc : r b c) : TransGen r a c := by
  induction hab generalizing c with
  | refl => exact .single hbc
  | tail _ hxy ih => exact Relation.TransGen.tail (ih hxy) hbc

private lemma transGen_of_step_reflTransGen {r : V → V → Prop} {a b c : V}
    (hab : r a b) (hbc : ReflTransGen r b c) : TransGen r a c := by
  induction hbc with
  | refl => exact .single hab
  | tail _ hcd ih => exact Relation.TransGen.tail ih hcd

/-- An asymmetric subdigraph in which every vertex is reachable from `r` has connected underlying
simple graph. -/
theorem IsAsymmetric.connected_underlyingGraph_of_reachable {H : Subgraph D}
    (hasym : H.IsAsymmetric) {r : V} (hr : r ∈ H.verts)
    (hreach : ∀ y ∈ H.verts, ReflTransGen H.Adj r y) :
    H.underlyingGraph.Connected := by
  have : Nonempty H.verts := ⟨⟨r, hr⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hw : ∀ y ∈ H.verts, ∀ hy : y ∈ H.verts,
      H.underlyingGraph.Reachable ⟨r, hr⟩ ⟨y, hy⟩ := by
    intro y hy hy'; have hxy := hreach y hy; induction hxy with
    | refl => exact .refl _
    | @tail a b _ hadj ih =>
      have ha : a ∈ H.verts := (H.adj_verts hadj).1
      exact (ih ha ha).trans (SimpleGraph.Adj.reachable
        ⟨fun h ↦ hasym.ne_of_adj hadj (congrArg Subtype.val h), Or.inl hadj⟩)
  exact (hw u.val u.property u.property).symm.trans (hw v.val v.property v.property)

private lemma arrowWalk_length_vertices {V' : Type*} {Q' : V' → V' → Type*} {a b : V'}
    (w : TauCeti.ArrowWalk Q' a b) : w.vertices.length = w.length + 1 := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons,
    List.length_map, TauCeti.ArrowWalk.length_arrows]

private def arrowWalkToSubParamDipath {H : Subgraph D} {a b : V}
    (w : TauCeti.ArrowWalk H.spanningCoe.AdjHom a b) (hw : w.IsPath) : ParamDipath D where
  len := w.length
  toFun i := w.vertices[i.val]'(by rw [arrowWalk_length_vertices]; exact i.isLt)
  injective' i j hij := by
    rw [TauCeti.ArrowWalk.isPath_def] at hw
    exact Fin.ext ((List.Nodup.getElem_inj_iff hw).mp hij)
  adj' i := H.adj_sub ((List.isChain_iff_getElem.mp
      (@Quiver.Path.isChain_vertices V ⟨H.spanningCoe.AdjHom⟩ _ _ w)) i.val
    (by rw [arrowWalk_length_vertices]; exact Nat.succ_lt_succ i.isLt)).some.down

private lemma arrowWalkToSubParamDipath_start {H : Subgraph D} {a b : V}
    (w : TauCeti.ArrowWalk H.spanningCoe.AdjHom a b) (hw : w.IsPath) :
    (arrowWalkToSubParamDipath w hw).startVertex = a := by
  have hhead := @Quiver.Path.vertices_head? V ⟨H.spanningCoe.AdjHom⟩ a b w
  have hne : w.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨H.spanningCoe.AdjHom⟩ a b w
  rw [List.head?_eq_some_head hne, Option.some_inj, List.head_eq_getElem] at hhead; exact hhead

private lemma arrowWalkToSubParamDipath_end {H : Subgraph D} {a b : V}
    (w : TauCeti.ArrowWalk H.spanningCoe.AdjHom a b) (hw : w.IsPath) :
    (arrowWalkToSubParamDipath w hw).endVertex = b := by
  have hne : w.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨H.spanningCoe.AdjHom⟩ a b w
  have hlast := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans w.vertices_getLast?)
  rw [List.getLast_eq_getElem] at hlast
  have hlen : w.vertices.length - 1 = w.length := by rw [arrowWalk_length_vertices]; omega
  change (arrowWalkToSubParamDipath w hw).toFun (Fin.last _) = b
  simp only [arrowWalkToSubParamDipath, Fin.val_last, ← hlen]; exact hlast

private lemma arrowWalkToSubParamDipath_le {H : Subgraph D} {a b : V} (ha : a ∈ H.verts)
    (w : TauCeti.ArrowWalk H.spanningCoe.AdjHom a b) (hw : w.IsPath) :
    (arrowWalkToSubParamDipath w hw).toSubgraph ≤ H := by
  have hch :=
    List.isChain_iff_getElem.mp (@Quiver.Path.isChain_vertices V ⟨H.spanningCoe.AdjHom⟩ _ _ w)
  have hadj : ∀ i : Fin w.length, H.Adj
      (w.vertices[i.val]'(by rw [arrowWalk_length_vertices]; omega))
      (w.vertices[i.val + 1]'(by rw [arrowWalk_length_vertices]; omega)) := fun i ↦
    (hch i.val (by rw [arrowWalk_length_vertices]; omega)).some.down
  refine ⟨?_, fun _ _ ⟨i, hu, hv⟩ ↦ by dsimp only at hu hv; exact hu ▸ hv ▸ hadj i⟩
  rintro v ⟨i, hi⟩; rw [← hi]; rcases i with ⟨_ | k, hk⟩
  · have h0 : (arrowWalkToSubParamDipath w hw).toFun 0 = a := arrowWalkToSubParamDipath_start w hw
    simpa [arrowWalkToSubParamDipath] using h0 ▸ ha
  · have hk' : k < w.length := by dsimp [arrowWalkToSubParamDipath] at hk; omega
    exact (H.adj_verts (hadj ⟨k, hk'⟩)).2

/-- Any reflexive-transitive directed reachability relation inside a subdigraph `H` is realized by
a parameterized dipath contained in `H`. -/
theorem exists_paramDipath_of_reflTransGen {H : Subgraph D} {a b : V} (ha : a ∈ H.verts)
    (h : ReflTransGen H.Adj a b) :
    ∃ p : ParamDipath D, p.toSubgraph ≤ H ∧ p.startVertex = a ∧ p.endVertex = b := by
  obtain ⟨w⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr
    (show ReflTransGen H.spanningCoe.Adj a b from h)
  obtain ⟨a', ha', b', hb', q, hq, -⟩ :=
    TauCeti.ArrowWalk.exists_isPath_interior_notMem w (mem_singleton a) (mem_singleton b)
  rw [mem_singleton_iff] at ha' hb'; subst ha' hb'
  exact ⟨arrowWalkToSubParamDipath q hq, arrowWalkToSubParamDipath_le ha q hq,
    arrowWalkToSubParamDipath_start q hq, arrowWalkToSubParamDipath_end q hq⟩

private def natLineGraph : SimpleGraph ℕ where
  Adj m n := m + 1 = n ∨ n + 1 = m
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private lemma natLineGraph_isAcyclic : natLineGraph.IsAcyclic := by
  refine SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_
  have hbridge : ∀ k : ℕ, natLineGraph.IsBridge s(k, k + 1) := by
    intro k
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    rcases hreach with ⟨w⟩
    have hle : ∀ {x y : ℕ}, (natLineGraph.deleteEdges {s(k, k + 1)}).Walk x y → x ≤ k → y ≤ k := by
      intro x y p hx; induction p with | nil => exact hx | @cons u v z hstep _ ih =>
        rw [SimpleGraph.deleteEdges_adj, mem_singleton_iff] at hstep
        rcases hstep.1 with rfl | hvu
        · have huk : u ≠ k := fun h ↦ hstep.2 (by subst h; rfl); exact ih (by omega)
        · exact ih (by omega)
    have := hle w le_rfl; omega
  rcases hab with rfl | rfl
  · exact hbridge a
  · rw [Sym2.eq_swap]; exact hbridge b

private lemma paramDipath_isAsymmetric (p : ParamDipath D) : p.toSubgraph.IsAsymmetric := by
  rintro u v ⟨i, rfl, rfl⟩ ⟨j, hj1, hj2⟩
  have h1 := congrArg Fin.val (p.injective' hj1); have h2 := congrArg Fin.val (p.injective' hj2)
  dsimp at *; omega

private lemma paramDipath_reflTransGen (p : ParamDipath D) {a b : Fin (p.len + 1)} (hab : a ≤ b) :
    ReflTransGen p.toSubgraph.Adj (p.toFun a) (p.toFun b) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a.val ≤ b.val from hab)
  induction d generalizing b with
  | zero => have heq : a = b := Fin.ext (by omega); subst heq; exact .refl
  | succ d ih =>
    let prev : Fin (p.len + 1) := ⟨a.val + d, by omega⟩
    have hstep : p.toSubgraph.Adj (p.toFun prev) (p.toFun b) :=
      ⟨⟨a.val + d, by omega⟩, rfl, congrArg p.toFun (Fin.ext (by dsimp; omega))⟩
    exact (ih (b := prev) (by change a.val ≤ a.val + d; omega) rfl).tail hstep

/-- Every parameterized dipath defines an out-arborescence rooted at its start vertex. -/
theorem paramDipath_isOutArborescence (p : ParamDipath D) :
    p.toSubgraph.IsOutArborescence p.startVertex := by
  classical
  have hasym := paramDipath_isAsymmetric p
  have hreach : ∀ y ∈ p.toSubgraph.verts, ReflTransGen p.toSubgraph.Adj p.startVertex y := by
    rintro _ ⟨i, rfl⟩; exact paramDipath_reflTransGen p (Fin.zero_le i)
  let idxOf (v : p.toSubgraph.verts) : Fin (p.len + 1) := Classical.choose v.property
  have hidxOf : ∀ v : p.toSubgraph.verts, p.toFun (idxOf v) = v.val :=
    fun v ↦ Classical.choose_spec v.property
  let f : p.toSubgraph.verts ↪ ℕ :=
    ⟨fun v ↦ (idxOf v).val, fun u v huv ↦ Subtype.ext ((hidxOf u).symm.trans
      ((congrArg p.toFun (Fin.ext huv)).trans (hidxOf v)))⟩
  let emb : p.toSubgraph.underlyingGraph ↪g natLineGraph :=
    RelEmbedding.mk f (by
      intro u v
      change ((idxOf u).val + 1 = (idxOf v).val ∨ (idxOf v).val + 1 = (idxOf u).val) ↔
        u ≠ v ∧ (p.toSubgraph.Adj u.val v.val ∨ p.toSubgraph.Adj v.val u.val)
      refine ⟨fun h ↦ ⟨fun heq ↦ natLineGraph.loopless.irrefl _ (heq ▸ h), ?_⟩, ?_⟩
      · rcases h with h1 | h2
        · refine Or.inl ⟨⟨(idxOf u).val, by have := (idxOf v).isLt; omega⟩, hidxOf u, ?_⟩
          convert hidxOf v using 2; exact Fin.ext h1
        · refine Or.inr ⟨⟨(idxOf v).val, by have := (idxOf u).isLt; omega⟩, hidxOf v, ?_⟩
          convert hidxOf u using 2; exact Fin.ext h2
      · rintro ⟨_, ⟨i, hi1, hi2⟩ | ⟨i, hi1, hi2⟩⟩
        · left; rw [← congrArg Fin.val (p.injective' (hi1.trans (hidxOf u).symm)),
            ← congrArg Fin.val (p.injective' (hi2.trans (hidxOf v).symm))]; rfl
        · right; rw [← congrArg Fin.val (p.injective' (hi1.trans (hidxOf v).symm)),
            ← congrArg Fin.val (p.injective' (hi2.trans (hidxOf u).symm))]; rfl)
  exact ⟨⟨hasym, ⟨p.startVertex, ⟨0, rfl⟩⟩,
    ⟨hasym.connected_underlyingGraph_of_reachable ⟨0, rfl⟩ hreach,
      natLineGraph_isAcyclic.embedding emb⟩⟩, ⟨0, rfl⟩, hreach⟩

private lemma isBridge_sup_of_left_adj {H₁ H₂ : Subgraph D} {c : V}
    (hinter : H₁.verts ∩ H₂.verts = {c}) (h1 : H₁.underlyingGraph.IsAcyclic)
    {u v : (H₁ ⊔ H₂).verts} (_hadj : (H₁ ⊔ H₂).underlyingGraph.Adj u v)
    (hu1 : u.val ∈ H₁.verts) (hv1 : v.val ∈ H₁.verts)
    (hadj1 : H₁.underlyingGraph.Adj ⟨u.val, hu1⟩ ⟨v.val, hv1⟩) :
    (H₁ ⊔ H₂).underlyingGraph.IsBridge s(u, v) := by
  classical
  have hc1 : c ∈ H₁.verts := ((Set.ext_iff.mp hinter c).mpr (mem_singleton c)).1
  have hmem_eq : ∀ {z : V}, z ∈ H₁.verts → z ∈ H₂.verts → z = c := fun {z} hz1 hz2 ↦
    mem_singleton_iff.mp ((Set.ext_iff.mp hinter z).mp ⟨hz1, hz2⟩)
  let π₁ : (H₁ ⊔ H₂).verts → H₁.verts := fun z ↦
    if hz : z.val ∈ H₁.verts then ⟨z.val, hz⟩ else ⟨c, hc1⟩
  have hπ₁_H₁ : ∀ (z : (H₁ ⊔ H₂).verts) (hz : z.val ∈ H₁.verts), π₁ z = ⟨z.val, hz⟩ := by
    intro z hz; dsimp only [π₁]; split_ifs; rfl
  have hπ₁_H₂ : ∀ z : (H₁ ⊔ H₂).verts, z.val ∈ H₂.verts → π₁ z = ⟨c, hc1⟩ := by
    intro z hz2; dsimp [π₁]; split_ifs with hz1
    · exact Subtype.ext (hmem_eq hz1 hz2)
    · rfl
  rw [SimpleGraph.isBridge_iff]
  intro hreach
  rcases hreach with ⟨w⟩
  have hwalk1 : ∀ {a b : (H₁ ⊔ H₂).verts},
      ((H₁ ⊔ H₂).underlyingGraph.deleteEdges {s(u, v)}).Walk a b →
      (H₁.underlyingGraph.deleteEdges {s(⟨u.val, hu1⟩, ⟨v.val, hv1⟩)}).Walk (π₁ a) (π₁ b) := by
    intro a b w; induction w with | nil => exact .nil | @cons a b' z' hstep _ ih =>
      rw [SimpleGraph.deleteEdges_adj, mem_singleton_iff] at hstep
      have hstep_map : ∀ (ha1 : a.val ∈ H₁.verts) (hb1 : b'.val ∈ H₁.verts),
          H₁.underlyingGraph.Adj ⟨a.val, ha1⟩ ⟨b'.val, hb1⟩ →
          (H₁.underlyingGraph.deleteEdges {s(⟨u.val, hu1⟩, ⟨v.val, hv1⟩)}).Walk (π₁ a) (π₁ b') := by
        intro ha1 hb1 hadj_ab; rw [hπ₁_H₁ a ha1, hπ₁_H₁ b' hb1]
        refine SimpleGraph.Walk.cons ?_ .nil
        rw [SimpleGraph.deleteEdges_adj, mem_singleton_iff]
        refine ⟨hadj_ab, fun hsym ↦ hstep.2 ?_⟩
        rcases Sym2.eq_iff.mp hsym with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have ha_eq : a = u := Subtype.ext (congrArg (Subtype.val : H₁.verts → V) h1')
          have hb_eq : b' = v := Subtype.ext (congrArg (Subtype.val : H₁.verts → V) h2')
          rw [ha_eq, hb_eq]
        · have ha_eq : a = v := Subtype.ext (congrArg (Subtype.val : H₁.verts → V) h1')
          have hb_eq : b' = u := Subtype.ext (congrArg (Subtype.val : H₁.verts → V) h2')
          rw [ha_eq, hb_eq, Sym2.eq_swap]
      have hstep_ne : Nonempty
          ((H₁.underlyingGraph.deleteEdges {s(⟨u.val, hu1⟩, ⟨v.val, hv1⟩)}).Walk
            (π₁ a) (π₁ b')) := by
        rcases hstep.1.2 with (hab1 | hab2) | (hba1 | hba2)
        · exact ⟨hstep_map (H₁.adj_verts hab1).1 (H₁.adj_verts hab1).2
            ⟨fun h ↦ hstep.1.1 (Subtype.ext (congrArg (Subtype.val : H₁.verts → V) h)),
              Or.inl hab1⟩⟩
        · rw [hπ₁_H₂ a (H₂.adj_verts hab2).1, hπ₁_H₂ b' (H₂.adj_verts hab2).2]; exact ⟨.nil⟩
        · exact ⟨hstep_map (H₁.adj_verts hba1).2 (H₁.adj_verts hba1).1
            ⟨fun h ↦ hstep.1.1 (Subtype.ext (congrArg (Subtype.val : H₁.verts → V) h)),
              Or.inr hba1⟩⟩
        · rw [hπ₁_H₂ a (H₂.adj_verts hba2).2, hπ₁_H₂ b' (H₂.adj_verts hba2).1]; exact ⟨.nil⟩
      exact (Classical.choice hstep_ne).append ih
  have w1 := hwalk1 w; rw [hπ₁_H₁ u hu1, hπ₁_H₁ v hv1] at w1
  exact (SimpleGraph.isBridge_iff.mp
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h1 hadj1)) (Nonempty.intro w1)

/-- Amalgamating two subdigraphs with acyclic underlying graphs along a single shared vertex
preserves acyclicity of the underlying simple graph. -/
theorem isAcyclic_underlyingGraph_sup_of_inter_eq_singleton
    {H₁ H₂ : Subgraph D} {c : V} (hinter : H₁.verts ∩ H₂.verts = {c})
    (h1 : H₁.underlyingGraph.IsAcyclic) (h2 : H₂.underlyingGraph.IsAcyclic) :
    (H₁ ⊔ H₂).underlyingGraph.IsAcyclic := by
  refine SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun u v hadj ↦ ?_
  have hleft : ∀ (hu1 : u.val ∈ H₁.verts) (hv1 : v.val ∈ H₁.verts),
      H₁.Adj u.val v.val ∨ H₁.Adj v.val u.val → (H₁ ⊔ H₂).underlyingGraph.IsBridge s(u, v) :=
    fun hu1 hv1 h ↦ isBridge_sup_of_left_adj hinter h1 hadj hu1 hv1
      ⟨fun heq ↦ hadj.1 (Subtype.ext (congrArg (Subtype.val : H₁.verts → V) heq)), h⟩
  have hright : ∀ (hu2 : u.val ∈ H₂.verts) (hv2 : v.val ∈ H₂.verts),
      H₂.Adj u.val v.val ∨ H₂.Adj v.val u.val → (H₁ ⊔ H₂).underlyingGraph.IsBridge s(u, v) := by
    intro hu2 hv2 h
    let u' : (H₂ ⊔ H₁).verts := ⟨u.val, Or.symm u.property⟩
    let v' : (H₂ ⊔ H₁).verts := ⟨v.val, Or.symm v.property⟩
    have hadj' : (H₂ ⊔ H₁).underlyingGraph.Adj u' v' :=
      ⟨fun heq ↦ hadj.1 (Subtype.ext (congrArg (Subtype.val : (H₂ ⊔ H₁).verts → V) heq)), by
        rcases hadj.2 with (h1' | h2') | (h1' | h2')
        · exact Or.inl (Or.inr h1')
        · exact Or.inl (Or.inl h2')
        · exact Or.inr (Or.inr h1')
        · exact Or.inr (Or.inl h2')⟩
    have hb := isBridge_sup_of_left_adj (inter_comm H₁.verts H₂.verts ▸ hinter) h2 hadj' hu2 hv2
      ⟨fun heq ↦ hadj.1 (Subtype.ext (congrArg (Subtype.val : H₂.verts → V) heq)), h⟩
    let e : (H₁ ⊔ H₂).verts ≃ (H₂ ⊔ H₁).verts :=
      ⟨fun z ↦ ⟨z.val, Or.symm z.property⟩, fun z ↦ ⟨z.val, Or.symm z.property⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    let iso : ((H₁ ⊔ H₂).underlyingGraph.deleteEdges {s(u, v)}) ≃g
        ((H₂ ⊔ H₁).underlyingGraph.deleteEdges {s(u', v')}) :=
      RelIso.mk e (by
        intro a b
        simp only [SimpleGraph.deleteEdges_adj, mem_singleton_iff, underlyingGraph_adj,
          Sym2.eq_iff]
        constructor
        · rintro ⟨⟨hne, hadj_ab⟩, hnot_e⟩
          refine ⟨⟨fun heq ↦ hne (Subtype.ext
              (congrArg (Subtype.val : (H₁ ⊔ H₂).verts → V) heq)), ?_⟩, fun heq ↦ hnot_e ?_⟩
          · rcases hadj_ab with (h1' | h2') | (h1' | h2')
            · exact Or.inl (Or.inr h1')
            · exact Or.inl (Or.inl h2')
            · exact Or.inr (Or.inr h1')
            · exact Or.inr (Or.inl h2')
          · rcases heq with ⟨ha, hb_eq⟩ | ⟨ha, hb_eq⟩
            · exact Or.inl ⟨Subtype.ext (congrArg (Subtype.val : (H₁ ⊔ H₂).verts → V) ha),
                Subtype.ext (congrArg (Subtype.val : (H₁ ⊔ H₂).verts → V) hb_eq)⟩
            · exact Or.inr ⟨Subtype.ext (congrArg (Subtype.val : (H₁ ⊔ H₂).verts → V) ha),
                Subtype.ext (congrArg (Subtype.val : (H₁ ⊔ H₂).verts → V) hb_eq)⟩
        · rintro ⟨⟨hne, hadj_ab⟩, hnot_e⟩
          refine ⟨⟨fun heq ↦ hne (Subtype.ext
              (congrArg (Subtype.val : (H₂ ⊔ H₁).verts → V) heq)), ?_⟩, fun heq ↦ hnot_e ?_⟩
          · rcases hadj_ab with (h1' | h2') | (h1' | h2')
            · exact Or.inl (Or.inr h1')
            · exact Or.inl (Or.inl h2')
            · exact Or.inr (Or.inr h1')
            · exact Or.inr (Or.inl h2')
          · rcases heq with ⟨ha, hb_eq⟩ | ⟨ha, hb_eq⟩
            · exact Or.inl ⟨Subtype.ext (congrArg (Subtype.val : (H₂ ⊔ H₁).verts → V) ha),
                Subtype.ext (congrArg (Subtype.val : (H₂ ⊔ H₁).verts → V) hb_eq)⟩
            · exact Or.inr ⟨Subtype.ext (congrArg (Subtype.val : (H₂ ⊔ H₁).verts → V) ha),
                Subtype.ext (congrArg (Subtype.val : (H₂ ⊔ H₁).verts → V) hb_eq)⟩)
    rw [SimpleGraph.isBridge_iff] at hb ⊢
    intro hreach
    rcases hreach with ⟨w⟩
    exact hb (Nonempty.intro (w.map iso.toHom))
  rcases hadj.2 with (huv1 | huv2) | (hvu1 | hvu2)
  · exact hleft (H₁.adj_verts huv1).1 (H₁.adj_verts huv1).2 (Or.inl huv1)
  · exact hright (H₂.adj_verts huv2).1 (H₂.adj_verts huv2).2 (Or.inl huv2)
  · exact hleft (H₁.adj_verts hvu1).2 (H₁.adj_verts hvu1).1 (Or.inr hvu1)
  · exact hright (H₂.adj_verts hvu2).2 (H₂.adj_verts hvu2).1 (Or.inr hvu2)

/-- Joining a parameterized dipath starting at a vertex `c` of an out-arborescence `T` and meeting
`T` only at `c` produces an out-arborescence with the same root. -/
theorem IsOutArborescence.sup_dipath {T : Subgraph D} {x c : V}
    (hT : T.IsOutArborescence x) (p : ParamDipath D) (hpc : p.startVertex = c)
    (hinter : p.toSubgraph.verts ∩ T.verts = {c}) :
    (T ⊔ p.toSubgraph).IsOutArborescence x := by
  let Q := p.toSubgraph; have hQ := hpc ▸ paramDipath_isOutArborescence p
  have hcT : c ∈ T.verts := ((Set.ext_iff.mp hinter c).mpr (mem_singleton c)).2
  have hasym : (T ⊔ Q).IsAsymmetric := by
    rintro u v (huvT | huvQ) (hvuT | hvuQ)
    · exact hT.1.1 huvT hvuT
    · have hu : u = c := mem_singleton_iff.mp ((Set.ext_iff.mp hinter u).mp
        ⟨(Q.adj_verts hvuQ).2, (T.adj_verts huvT).1⟩)
      have hv : v = c := mem_singleton_iff.mp ((Set.ext_iff.mp hinter v).mp
        ⟨(Q.adj_verts hvuQ).1, (T.adj_verts huvT).2⟩)
      subst hu; subst hv; exact hT.1.1.not_adj_self _ huvT
    · have hu : u = c := mem_singleton_iff.mp ((Set.ext_iff.mp hinter u).mp
        ⟨(Q.adj_verts huvQ).1, (T.adj_verts hvuT).2⟩)
      have hv : v = c := mem_singleton_iff.mp ((Set.ext_iff.mp hinter v).mp
        ⟨(Q.adj_verts huvQ).2, (T.adj_verts hvuT).1⟩)
      subst hu; subst hv; exact hT.1.1.not_adj_self _ hvuT
    · exact hQ.1.1 huvQ hvuQ
  have hreach : ∀ y ∈ (T ⊔ Q).verts, ReflTransGen (T ⊔ Q).Adj x y := by
    rintro y (hyT | hyQ)
    · exact reflTransGen_mono (fun _ _ h ↦ Or.inl h) (hT.2.2 y hyT)
    · exact (reflTransGen_mono (fun _ _ h ↦ Or.inl h) (hT.2.2 c hcT)).trans
        (reflTransGen_mono (fun _ _ h ↦ Or.inr h) (hQ.2.2 y hyQ))
  exact ⟨⟨hasym, ⟨x, Or.inl hT.2.1⟩,
    ⟨hasym.connected_underlyingGraph_of_reachable (Or.inl hT.2.1) hreach,
      isAcyclic_underlyingGraph_sup_of_inter_eq_singleton (inter_comm Q.verts T.verts ▸ hinter)
        hT.1.2.2.isAcyclic hQ.1.2.2.isAcyclic⟩⟩, Or.inl hT.2.1, hreach⟩

private def paramDipathPrefixWalk {T : Subgraph D} (p : ParamDipath D)
    (hp : p.toSubgraph ≤ T) (m : ℕ) (hm : m ≤ p.len) :
    T.underlyingGraph.Walk ⟨p.toFun 0, hp.1 ⟨0, rfl⟩⟩
      ⟨p.toFun ⟨m, Nat.lt_succ_of_le hm⟩, hp.1 ⟨⟨m, Nat.lt_succ_of_le hm⟩, rfl⟩⟩ :=
  Nat.rec (motive := fun k ↦ ∀ hk : k ≤ p.len,
    T.underlyingGraph.Walk ⟨p.toFun 0, hp.1 ⟨0, rfl⟩⟩
      ⟨p.toFun ⟨k, Nat.lt_succ_of_le hk⟩, hp.1 ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩⟩)
    (fun _ ↦ .nil)
    (fun k ih hk ↦ (ih (Nat.le_of_succ_le hk)).concat
      ⟨fun h ↦ p.injective'.ne
        (show (⟨k, by omega⟩ : Fin (p.len + 1)) ≠ ⟨k + 1, by omega⟩ from
          fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega)
        (congrArg Subtype.val h), Or.inl (hp.2 ⟨⟨k, hk⟩, rfl, rfl⟩)⟩)
    m hm

private lemma paramDipathPrefixWalk_length {T : Subgraph D} (p : ParamDipath D)
    (hp : p.toSubgraph ≤ T) (m : ℕ) (hm : m ≤ p.len) :
    (paramDipathPrefixWalk p hp m hm).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (SimpleGraph.Walk.length_concat _ _).trans
      (congrArg (· + 1) (ih (Nat.le_of_succ_le hm)))

private lemma walk_support_concat {V' : Type*} {G : SimpleGraph V'} {u v w : V'}
    (p : G.Walk u v) (h : G.Adj v w) : (p.concat h).support = p.support ++ [w] :=
  SimpleGraph.Walk.support_concat p h

private lemma paramDipathPrefixWalk_mem_verts {T : Subgraph D} (p : ParamDipath D)
    (hp : p.toSubgraph ≤ T) (m : ℕ) (hm : m ≤ p.len) {z : T.verts} :
    z ∈ (paramDipathPrefixWalk p hp m hm).support → z.val ∈ p.toSubgraph.verts := by
  induction m with
  | zero =>
    intro hz
    change z ∈ SimpleGraph.Walk.nil.support at hz
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz; exact ⟨0, rfl⟩
  | succ m ih =>
    intro hz
    have hsupp_eq :
        ((paramDipathPrefixWalk p hp m (Nat.le_of_succ_le hm)).concat
          ⟨fun h ↦ p.injective'.ne
            (show (⟨m, by omega⟩ : Fin (p.len + 1)) ≠ ⟨m + 1, by omega⟩ from
              fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega)
            (congrArg Subtype.val h), Or.inl (hp.2 ⟨⟨m, hm⟩, rfl, rfl⟩)⟩).support =
        (paramDipathPrefixWalk p hp m (Nat.le_of_succ_le hm)).support ++
          [⟨p.toFun ⟨m + 1, Nat.lt_succ_of_le hm⟩,
            hp.1 ⟨⟨m + 1, Nat.lt_succ_of_le hm⟩, rfl⟩⟩] :=
      SimpleGraph.Walk.support_concat _ _
    change z ∈ ((paramDipathPrefixWalk p hp m (Nat.le_of_succ_le hm)).concat _).support at hz
    rw [hsupp_eq, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact ih (Nat.le_of_succ_le hm) hz
    · exact ⟨⟨m + 1, Nat.lt_succ_of_le hm⟩, rfl⟩

private def paramDipathToUnderlyingWalk {T : Subgraph D} (p : ParamDipath D)
    (hp : p.toSubgraph ≤ T) :
    T.underlyingGraph.Walk ⟨p.startVertex, hp.1 ⟨0, rfl⟩⟩
      ⟨p.endVertex, hp.1 ⟨Fin.last p.len, rfl⟩⟩ :=
  paramDipathPrefixWalk p hp p.len le_rfl

private lemma paramDipathToUnderlyingWalk_isPath {T : Subgraph D} (p : ParamDipath D)
    (hp : p.toSubgraph ≤ T) : (paramDipathToUnderlyingWalk p hp).IsPath := by
  have haux : ∀ (m : ℕ) (hm : m ≤ p.len),
      (paramDipathPrefixWalk p hp m hm).IsPath ∧
      ∀ z ∈ (paramDipathPrefixWalk p hp m hm).support,
        ∃ j : Fin (p.len + 1), j.val ≤ m ∧ p.toFun j = z.val := by
    intro m hm; induction m with
    | zero =>
      refine ⟨SimpleGraph.Walk.IsPath.nil, fun z hz ↦ ?_⟩
      change z ∈ SimpleGraph.Walk.nil.support at hz
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz; exact ⟨0, le_rfl, rfl⟩
    | succ m ih =>
      obtain ⟨hpath, hsupp⟩ := ih (Nat.le_of_succ_le hm)
      have hnot : ⟨p.toFun ⟨m + 1, Nat.lt_succ_of_le hm⟩,
          hp.1 ⟨⟨m + 1, Nat.lt_succ_of_le hm⟩, rfl⟩⟩ ∉
          (paramDipathPrefixWalk p hp m (Nat.le_of_succ_le hm)).support := by
        intro hmem; obtain ⟨j, hjle, hj⟩ := hsupp _ hmem
        have := congrArg Fin.val (p.injective' hj); dsimp at this; omega
      refine ⟨hpath.concat hnot _, fun z hz ↦ ?_⟩
      have hsupp_eq :
          ((paramDipathPrefixWalk p hp m (Nat.le_of_succ_le hm)).concat
            ⟨fun h ↦ p.injective'.ne
              (show (⟨m, by omega⟩ : Fin (p.len + 1)) ≠ ⟨m + 1, by omega⟩ from
                fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega)
              (congrArg Subtype.val h), Or.inl (hp.2 ⟨⟨m, hm⟩, rfl, rfl⟩)⟩).support =
          (paramDipathPrefixWalk p hp m (Nat.le_of_succ_le hm)).support ++
            [⟨p.toFun ⟨m + 1, Nat.lt_succ_of_le hm⟩,
              hp.1 ⟨⟨m + 1, Nat.lt_succ_of_le hm⟩, rfl⟩⟩] :=
        SimpleGraph.Walk.support_concat _ _
      change z ∈ ((paramDipathPrefixWalk p hp m (Nat.le_of_succ_le hm)).concat _).support at hz
      rw [hsupp_eq, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · obtain ⟨j, hjle, hj⟩ := hsupp z hz; exact ⟨j, by omega, hj⟩
      · exact ⟨⟨m + 1, Nat.lt_succ_of_le hm⟩, le_rfl, rfl⟩
  exact (haux p.len le_rfl).1

/-- An out-arborescence has no directed cycles (`¬TransGen T.Adj z z`). -/
theorem IsOutArborescence.not_transGen_self {T : Subgraph D} {x : V}
    (hT : T.IsOutArborescence x) (z : V) : ¬TransGen T.Adj z z := by
  intro hzz
  rcases TransGen.head'_iff.mp hzz with ⟨w, hzw, hwz⟩
  obtain ⟨p, hpT, hp_start, hp_end⟩ := exists_paramDipath_of_reflTransGen (T.adj_verts hzw).2 hwz
  rcases len_eq : p.len with _ | m
  · have hwz_eq : w = z := by
      rw [← hp_start, ← hp_end]
      change p.toFun 0 = p.toFun (Fin.last p.len)
      exact congrArg p.toFun (Fin.ext (by simp [len_eq]))
    exact hT.1.1.not_adj_self z (hwz_eq ▸ hzw)
  · have hwT : w ∈ T.verts := (T.adj_verts hzw).2; have hzT : z ∈ T.verts := (T.adj_verts hzw).1
    let q1 := paramDipathToUnderlyingWalk p hpT
    let q1' : T.underlyingGraph.Walk ⟨w, hwT⟩ ⟨z, hzT⟩ :=
      q1.copy (Subtype.ext hp_start) (Subtype.ext hp_end)
    have hq1'_path : q1'.IsPath := by simpa [q1'] using paramDipathToUnderlyingWalk_isPath p hpT
    have heq := Subtype.mk.inj
      (hT.1.2.2.isAcyclic.subsingleton_path ⟨w, hwT⟩ ⟨z, hzT⟩ |>.elim ⟨q1', hq1'_path⟩
        (.singleton ⟨fun h ↦ hT.1.1.ne_of_adj hzw (congrArg Subtype.val h).symm, Or.inr hzw⟩))
    have hlen_eq : q1'.length = 1 := by rw [heq]; rfl
    have hp_len : p.len = 1 := by
      have h1 : q1'.length = p.len :=
        (SimpleGraph.Walk.length_copy _ _ _).trans (paramDipathPrefixWalk_length p hpT p.len le_rfl)
      omega
    have hadj_wz' : T.Adj w z := by
      rw [← hp_start, ← hp_end]
      change T.Adj (p.toFun 0) (p.toFun (Fin.last p.len))
      exact hpT.2 ⟨⟨0, by omega⟩, rfl,
        congrArg p.toFun (Fin.ext (by simp [hp_len]))⟩
    exact hT.1.1 hzw hadj_wz'

/-- The root of an out-arborescence has no incoming arcs in the arborescence. -/
theorem IsOutArborescence.inNeighborSet_root_eq_empty {T : Subgraph D} {x : V}
    (hT : T.IsOutArborescence x) : T.inNeighborSet x = ∅ := by
  ext u; rw [Subgraph.inNeighborSet_def]
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hux
  exact hT.not_transGen_self x
    (reflTransGen_trans_right (hT.2.2 u (T.adj_verts hux).1) hux)

/-- Every vertex in an out-arborescence has at most one in-neighbor in the arborescence. -/
theorem IsOutArborescence.eq_of_adj_of_adj {T : Subgraph D} {x p₁ p₂ y : V}
    (hT : T.IsOutArborescence x) (hp₁ : T.Adj p₁ y) (hp₂ : T.Adj p₂ y) : p₁ = p₂ := by
  obtain ⟨q₁, hq₁T, hq₁_s, hq₁_e⟩ :=
    exists_paramDipath_of_reflTransGen hT.2.1 (hT.2.2 p₁ (T.adj_verts hp₁).1)
  obtain ⟨q₂, hq₂T, hq₂_s, hq₂_e⟩ :=
    exists_paramDipath_of_reflTransGen hT.2.1 (hT.2.2 p₂ (T.adj_verts hp₂).1)
  have hy_not1 :
      (⟨y, (T.adj_verts hp₁).2⟩ : T.verts) ∉ (paramDipathToUnderlyingWalk q₁ hq₁T).support := by
    intro hy_mem; rcases paramDipathPrefixWalk_mem_verts q₁ hq₁T q₁.len le_rfl hy_mem with ⟨i, rfl⟩
    exact hT.not_transGen_self (q₁.toFun i) (reflTransGen_trans_right
      (hq₁_e ▸ reflTransGen_mono (fun _ _ h ↦ hq₁T.2 h)
        (paramDipath_reflTransGen q₁ (Fin.le_last i))) hp₁)
  have hy_not2 :
      (⟨y, (T.adj_verts hp₂).2⟩ : T.verts) ∉ (paramDipathToUnderlyingWalk q₂ hq₂T).support := by
    intro hy_mem; rcases paramDipathPrefixWalk_mem_verts q₂ hq₂T q₂.len le_rfl hy_mem with ⟨i, rfl⟩
    exact hT.not_transGen_self (q₂.toFun i) (reflTransGen_trans_right
      (hq₂_e ▸ reflTransGen_mono (fun _ _ h ↦ hq₂T.2 h)
        (paramDipath_reflTransGen q₂ (Fin.le_last i))) hp₂)
  let w₁ : T.underlyingGraph.Walk ⟨x, hT.2.1⟩ ⟨p₁, (T.adj_verts hp₁).1⟩ :=
    (paramDipathToUnderlyingWalk q₁ hq₁T).copy (Subtype.ext hq₁_s) (Subtype.ext hq₁_e)
  let w₂ : T.underlyingGraph.Walk ⟨x, hT.2.1⟩ ⟨p₂, (T.adj_verts hp₂).1⟩ :=
    (paramDipathToUnderlyingWalk q₂ hq₂T).copy (Subtype.ext hq₂_s) (Subtype.ext hq₂_e)
  have hadj₁ : T.underlyingGraph.Adj ⟨p₁, (T.adj_verts hp₁).1⟩ ⟨y, (T.adj_verts hp₁).2⟩ :=
    ⟨fun h ↦ hT.1.1.ne_of_adj hp₁ (congrArg Subtype.val h), Or.inl hp₁⟩
  have hadj₂ : T.underlyingGraph.Adj ⟨p₂, (T.adj_verts hp₂).1⟩ ⟨y, (T.adj_verts hp₂).2⟩ :=
    ⟨fun h ↦ hT.1.1.ne_of_adj hp₂ (congrArg Subtype.val h), Or.inl hp₂⟩
  have hq1_path : w₁.IsPath := by simpa [w₁] using paramDipathToUnderlyingWalk_isPath q₁ hq₁T
  have hq2_path : w₂.IsPath := by simpa [w₂] using paramDipathToUnderlyingWalk_isPath q₂ hq₂T
  have hp1_cat : (w₁.concat hadj₁).IsPath := hq1_path.concat (by simpa [w₁] using hy_not1) hadj₁
  have hp2_cat : (w₂.concat hadj₂).IsPath := hq2_path.concat (by simpa [w₂] using hy_not2) hadj₂
  have hconcat_eq : w₁.concat hadj₁ = w₂.concat hadj₂ :=
    Subtype.mk.inj (hT.1.2.2.isAcyclic.subsingleton_path ⟨x, hT.2.1⟩ ⟨y, (T.adj_verts hp₁).2⟩
      |>.elim ⟨_, hp1_cat⟩ ⟨_, hp2_cat⟩)
  have hpen := congrArg SimpleGraph.Walk.penultimate hconcat_eq
  simp only [SimpleGraph.Walk.penultimate_concat] at hpen; exact congrArg Subtype.val hpen

/-- Distinct children `w₁ ≠ w₂` of a node `c` in an out-arborescence `T` have disjoint reachable
subtrees. -/
theorem IsOutArborescence.not_reflTransGen_and_of_adj_ne {T : Subgraph D} {x c w₁ w₂ : V}
    (hT : T.IsOutArborescence x) (hw₁ : T.Adj c w₁) (hw₂ : T.Adj c w₂) (hne : w₁ ≠ w₂) :
    ∀ z, ¬(ReflTransGen T.Adj w₁ z ∧ ReflTransGen T.Adj w₂ z) := by
  intro z ⟨h1, h2⟩; induction h1 generalizing w₂ with
  | refl =>
    rcases h2 with _ | @⟨p, _, hw₂p, hpw₁⟩
    · exact hne rfl
    · have hpc : p = c := hT.eq_of_adj_of_adj hpw₁ hw₁
      rw [hpc] at hw₂p
      exact hT.not_transGen_self c (transGen_of_step_reflTransGen hw₂ hw₂p)
  | @tail p z' h1p hpz' ih =>
    rcases h2 with _ | @⟨p', _, hw₂p', hp'z'⟩
    · have hpc : p = c := hT.eq_of_adj_of_adj hpz' hw₂
      rw [hpc] at h1p
      exact hT.not_transGen_self c (transGen_of_step_reflTransGen hw₁ h1p)
    · have hpp' : p = p' := hT.eq_of_adj_of_adj hpz' hp'z'
      subst hpp'; exact ih hw₂ hne hw₂p'

/-- Any subdigraph `C ≤ T` of an out-arborescence `T` in which every vertex of `C` is reachable
from `x` is itself an out-arborescence rooted at `x`. -/
theorem IsOutArborescence.of_le_of_forall_reachable {T C : Subgraph D} {x : V}
    (hT : T.IsOutArborescence x) (hCT : C ≤ T) (hxC : x ∈ C.verts)
    (hreach : ∀ y ∈ C.verts, ReflTransGen C.Adj x y) : C.IsOutArborescence x := by
  have hasym : C.IsAsymmetric := hT.1.1.anti hCT
  let hom : C.underlyingGraph →g T.underlyingGraph :=
    ⟨fun v ↦ ⟨v.val, hCT.1 v.property⟩, fun h ↦
      ⟨fun heq ↦ h.1 (Subtype.ext (congrArg (Subtype.val : T.verts → V) heq)),
        h.2.elim (fun h1 ↦ Or.inl (hCT.2 h1)) (fun h2 ↦ Or.inr (hCT.2 h2))⟩⟩
  have hinj : Function.Injective hom := fun a b h ↦
    Subtype.ext (congrArg (Subtype.val : T.verts → V) h)
  exact ⟨⟨hasym, ⟨x, hxC⟩,
    ⟨hasym.connected_underlyingGraph_of_reachable hxC hreach,
      hT.1.2.2.isAcyclic.comap hom hinj⟩⟩, hxC, hreach⟩

/-- Two parameterized dipaths inside an out-arborescence with the same endpoints have equal
length. -/
theorem IsOutArborescence.dipath_unique_len {T : Subgraph D} {x y z : V}
    (hT : T.IsOutArborescence x) {p₁ p₂ : ParamDipath D}
    (hp₁T : p₁.toSubgraph ≤ T) (hp₁s : p₁.startVertex = y) (hp₁e : p₁.endVertex = z)
    (hp₂T : p₂.toSubgraph ≤ T) (hp₂s : p₂.startVertex = y) (hp₂e : p₂.endVertex = z) :
    p₁.len = p₂.len := by
  have hyT : y ∈ T.verts := hp₁s ▸ hp₁T.1 ⟨0, rfl⟩
  have hzT : z ∈ T.verts := hp₁e ▸ hp₁T.1 ⟨Fin.last p₁.len, rfl⟩
  let w₁ : T.underlyingGraph.Walk ⟨y, hyT⟩ ⟨z, hzT⟩ :=
    (paramDipathToUnderlyingWalk p₁ hp₁T).copy (Subtype.ext hp₁s) (Subtype.ext hp₁e)
  let w₂ : T.underlyingGraph.Walk ⟨y, hyT⟩ ⟨z, hzT⟩ :=
    (paramDipathToUnderlyingWalk p₂ hp₂T).copy (Subtype.ext hp₂s) (Subtype.ext hp₂e)
  have hw_eq : w₁ = w₂ := Subtype.mk.inj
    (hT.1.2.2.isAcyclic.subsingleton_path ⟨y, hyT⟩ ⟨z, hzT⟩ |>.elim
      ⟨w₁, by simpa [w₁] using paramDipathToUnderlyingWalk_isPath p₁ hp₁T⟩
      ⟨w₂, by simpa [w₂] using paramDipathToUnderlyingWalk_isPath p₂ hp₂T⟩)
  have h1 := congrArg SimpleGraph.Walk.length hw_eq
  rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_copy] at h1
  have h2 := paramDipathPrefixWalk_length p₁ hp₁T p₁.len le_rfl
  have h3 := paramDipathPrefixWalk_length p₂ hp₂T p₂.len le_rfl
  exact (h2.symm.trans h1).trans h3

/-- Assembling a spine ray `r` starting at `x` inside an out-arborescence `T` with pairwise
vertex-disjoint `r.toSubgraph.verts`--`{t}` dipaths inside `T` yields an out-comb. -/
theorem IsOutComb.of_ray_and_teeth {T : Subgraph D} {x : V}
    (hT : T.IsOutArborescence x) (r : ParamRay D) (hr0 : r 0 = x) (hrT : r.toSubgraph ≤ T)
    (T_teeth : Set V) (hT_inf : T_teeth.Infinite) (P : T_teeth → Subgraph D)
    (hP_T : ∀ t : T_teeth, P t ≤ T)
    (hP_ab : ∀ t : T_teeth, (P t).IsABDipath r.toSubgraph.verts {t.val})
    (hP_disj : Pairwise fun t₁ t₂ ↦ Disjoint (P t₁).verts (P t₂).verts) :
    (r.toSubgraph ⊔ ⨆ t : T_teeth, P t).IsOutComb x T_teeth := by
  let R := r.toSubgraph; let C := R ⊔ ⨆ t : T_teeth, P t
  have hCT : C ≤ T := sup_le hrT (iSup_le hP_T)
  have hxR : x ∈ R.verts := ⟨0, hr0⟩; have hxC : x ∈ C.verts := Or.inl hxR
  have hray_reach : ∀ n : ℕ, ReflTransGen r.toSubgraph.Adj (r 0) (r n) := by
    intro n; induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail ⟨n, rfl, rfl⟩
  have hreach_C : ∀ y ∈ C.verts, ReflTransGen C.Adj x y := by
    rintro y (hyR | hyP)
    · rcases hyR with ⟨n, rfl⟩
      exact reflTransGen_mono (fun _ _ h ↦ (le_sup_left : R ≤ C).2 h) (hr0 ▸ hray_reach n)
    · rcases mem_iUnion₂.mp hyP with ⟨_, ⟨t, rfl⟩, hyt⟩
      dsimp only at hyt
      rcases hP_ab t with ⟨p, hpeq, hps, -, -⟩; rcases hps with ⟨n, hn⟩
      have hx_start : ReflTransGen C.Adj x p.startVertex := by
        rw [← hn]; exact reflTransGen_mono (fun _ _ h ↦ (le_sup_left : R ≤ C).2 h)
          (hr0 ▸ hray_reach n)
      rw [← hpeq] at hyt; rcases hyt with ⟨i, rfl⟩
      have hP_le : P t ≤ C := (le_iSup P t).trans le_sup_right
      exact hx_start.trans (reflTransGen_mono (fun _ _ h ↦ hP_le.2 (hpeq ▸ h))
        (paramDipath_reflTransGen p (Fin.zero_le i)))
  have hinR : R.inNeighborSet x = ∅ := by
    ext u; rw [Subgraph.inNeighborSet_def]
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hux
    have huxT : u ∈ T.inNeighborSet x := hrT.2 hux
    rw [hT.inNeighborSet_root_eq_empty] at huxT; exact huxT
  exact ⟨hT.of_le_of_forall_reachable hCT hxC hreach_C,
    hT_inf, R, P, le_sup_left, r.isRay_toSubgraph, hxR, hinR, rfl, hP_ab, hP_disj⟩

end TreeSurgery

end Subgraph

end Digraph
