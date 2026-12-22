module

public import PaperLib.Combinatorics.MixedGraph.Defs
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Mixed-Graph Morphisms, Subgraph Containment, Isomorphisms, and Orientation Forgetting

This module develops the morphism hierarchy, weak subgraph containment preorder, isomorphism
bridges, finite-carrier instances, and orientation-forgetting characterizations for mixed graphs
(`MixedGraph V` from `PaperLib.Combinatorics.MixedGraph.Basic`), building on
`PaperLib.Combinatorics.MixedGraph.Defs` and `Mathlib.Combinatorics.SimpleGraph.Copy`:

1. **Morphisms, subgraph containment, freeness, isomorphism bridges, and finite carriers**:
   weak homomorphisms (`MixedGraph.IsWeakHom`, `MixedGraph.WeakHom`), injective subgraph embeddings
   (`MixedGraph.Copy`), subgraph containment `F ⊑ₘ G` (`MixedGraph.IsContained`) and `F`-freeness
   (`MixedGraph.Free`), containment/invariant bridges for `MixedGraph.Iso` (`F ≃ₘ G`), and
   finite-carrier instances `Finite (MixedGraph V)` and `Fintype (MixedGraph V)` via
   `MixedGraph.toProdEmbedding`.
2. **Functoriality and deletion / orientation-forgetting equivalence**:
   projection to `SimpleGraph.Copy` on underlying simple graphs
   (`MixedGraph.IsContained.underlyingGraph`), chromatic monotonicity
   (`MixedGraph.IsContained.chromaticNumber_le`), unoriented containment bridges
   (`MixedGraph.ofSimpleGraph_underlyingGraph_isContained`,
   `MixedGraph.ofSimpleGraph_isContained_iff_underlyingGraph`,
   `MixedGraph.ofSimpleGraph_isContained_iff`), exact decomposition via induced restriction, edge
   deletion, and orientation forgetting (`MixedGraph.isWeakHom_id_iff_exists_decomposition`,
   `MixedGraph.isContained_iff_exists_iso_induce_delete_forget`), reversal invariance, and
   nontriviality witnesses (`MixedGraph.exists_nontrivial_isContained_and_free`).

## Main declarations

- `MixedGraph.IsWeakHom`, `MixedGraph.WeakHom`, `MixedGraph.Copy`, `MixedGraph.IsContained`,
  `MixedGraph.Free`, `MixedGraph.toProdEmbedding`
- `MixedGraph.IsContained.underlyingGraph`, `MixedGraph.IsContained.chromaticNumber_le`,
  `MixedGraph.ofSimpleGraph_underlyingGraph_isContained`,
  `MixedGraph.ofSimpleGraph_isContained_iff_underlyingGraph`,
  `MixedGraph.isWeakHom_id_iff_exists_decomposition`,
  `MixedGraph.isContained_iff_exists_iso_induce_delete_forget`,
  `MixedGraph.isContained_reverse_iff`, `MixedGraph.free_reverse_iff`,
  `MixedGraph.exists_nontrivial_isContained_and_free`

## References

* Nitya Mani, Edward Yu, *Tur\'an Problems for Mixed Graphs*, arXiv:2210.12888 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped SimpleGraph

namespace MixedGraph

section WeakHom
variable {U V W : Type*}

/-- A map `f : U → V` is a weak homomorphism from `F` to `G` if it maps every digon of `F` to an
adjacent pair in `G` and every oriented arc of `F` to an oriented arc of `G` with matching
orientation. -/
@[expose] def IsWeakHom (F : MixedGraph U) (G : MixedGraph V) (f : U → V) : Prop :=
  (∀ ⦃u u'⦄, F.digon.Adj u u' → G.Adj (f u) (f u')) ∧
    (∀ ⦃u u'⦄, F.arc u u' → G.arc (f u) (f u'))

lemma isWeakHom_def (F : MixedGraph U) (G : MixedGraph V) (f : U → V) :
    F.IsWeakHom G f =
      ((∀ ⦃u u'⦄, F.digon.Adj u u' → G.Adj (f u) (f u')) ∧
        (∀ ⦃u u'⦄, F.arc u u' → G.arc (f u) (f u'))) := rfl

@[grind =] theorem isWeakHom_iff {F : MixedGraph U} {G : MixedGraph V} {f : U → V} :
    F.IsWeakHom G f ↔
      (∀ ⦃u u'⦄, F.digon.Adj u u' → G.Adj (f u) (f u')) ∧
        (∀ ⦃u u'⦄, F.arc u u' → G.arc (f u) (f u')) := .rfl

section IsWeakHomAPI
variable {F : MixedGraph U} {G : MixedGraph V} {H : MixedGraph W} {f : U → V}

/-- A weak homomorphism sends digons of `F` to adjacent pairs in `G`. -/
theorem IsWeakHom.map_digon (hf : F.IsWeakHom G f) {u u' : U} (h : F.digon.Adj u u') :
    G.Adj (f u) (f u') := hf.1 h

/-- A weak homomorphism preserves oriented arcs with their orientation. -/
theorem IsWeakHom.map_arc (hf : F.IsWeakHom G f) {u u' : U} (h : F.arc u u') :
    G.arc (f u) (f u') := hf.2 h

/-- Every weak homomorphism preserves mixed-graph adjacency `MixedGraph.Adj`. -/
theorem IsWeakHom.map_adj (hf : F.IsWeakHom G f) {u u' : U} (h : F.Adj u u') :
    G.Adj (f u) (f u') := by
  rcases (F.adj_iff u u').mp h with hd | ha | ha'
  exacts [hf.map_digon hd, .of_arc (hf.map_arc ha), .of_arc_symm (hf.map_arc ha')]

/-- A weak homomorphism maps head vertices of `F` to head vertices of `G`. -/
theorem IsWeakHom.map_isHead (hf : F.IsWeakHom G f) {v : U} (hv : F.IsHead v) : G.IsHead (f v) :=
  let ⟨_, huv⟩ := F.isHead_iff.mp hv; .of_arc (hf.map_arc huv)

/-- A weak homomorphism maps tail vertices of `F` to tail vertices of `G`. -/
theorem IsWeakHom.map_isTail (hf : F.IsWeakHom G f) {u : U} (hu : F.IsTail u) : G.IsTail (f u) :=
  let ⟨_, huw⟩ := F.isTail_iff.mp hu; .of_arc (hf.map_arc huw)

/-- Weak homomorphisms are closed under composition of vertex maps. -/
theorem IsWeakHom.comp {g : V → W} (hg : G.IsWeakHom H g) (hf : F.IsWeakHom G f) :
    F.IsWeakHom H (g ∘ f) :=
  ⟨fun _ _ h ↦ hg.map_adj (hf.map_digon h), fun _ _ h ↦ hg.map_arc (hf.map_arc h)⟩

/-- Reversing all arcs in both `F` and `G` preserves `IsWeakHom` for the same vertex map `f`. -/
theorem IsWeakHom.reverse (hf : F.IsWeakHom G f) : F.reverse.IsWeakHom G.reverse f :=
  ⟨fun _ _ h ↦ (G.adj_reverse _ _).mpr (hf.map_digon h), fun _ _ h ↦ hf.map_arc h⟩

@[simp] theorem isWeakHom_reverse_iff : F.reverse.IsWeakHom G.reverse f ↔ F.IsWeakHom G f :=
  ⟨fun h ↦ h.reverse, IsWeakHom.reverse⟩

/-- Every weak homomorphism `F.IsWeakHom G f` induces `F.underlyingGraph →g G.underlyingGraph`. -/
@[expose] def IsWeakHom.toSimpleGraphHom (hf : F.IsWeakHom G f) :
    F.underlyingGraph →g G.underlyingGraph where
  toFun := f
  map_rel' h :=
    (G.adj_iff_underlyingGraph_adj _ _).mp
      (hf.map_adj ((F.adj_iff_underlyingGraph_adj _ _).mpr h))

@[simp] theorem IsWeakHom.toSimpleGraphHom_apply (hf : F.IsWeakHom G f) (u : U) :
    hf.toSimpleGraphHom u = f u := rfl

/-- A weak homomorphism from `F` to `G` implies `F.chromaticNumber ≤ G.chromaticNumber`. -/
theorem IsWeakHom.chromaticNumber_le (hf : F.IsWeakHom G f) :
    F.chromaticNumber ≤ G.chromaticNumber := by
  rw [chromaticNumber_def, chromaticNumber_def]
  exact SimpleGraph.chromaticNumber_mono_of_hom hf.toSimpleGraphHom

end IsWeakHomAPI

/-- The identity map on `U` is a weak homomorphism from `F` to `F`. -/
theorem IsWeakHom.id (F : MixedGraph U) : F.IsWeakHom F _root_.id :=
  ⟨fun _ _ h ↦ .of_digon h, fun _ _ h ↦ h⟩

/-- Bundled weak homomorphism from a mixed graph `F` to a mixed graph `G`. -/
structure WeakHom (F : MixedGraph U) (G : MixedGraph V) where
  /-- The underlying vertex map of a bundled weak homomorphism. -/
  toFun : U → V
  /-- Digons of `F` map to adjacent pairs in `G`. -/
  map_digon' : ∀ ⦃u u' : U⦄, F.digon.Adj u u' → G.Adj (toFun u) (toFun u')
  /-- Oriented arcs of `F` map to oriented arcs of `G` with matching orientation. -/
  map_arc' : ∀ ⦃u u' : U⦄, F.arc u u' → G.arc (toFun u) (toFun u')

/-- Bundle an unbundled `IsWeakHom` proof as a `WeakHom`. -/
@[expose] def IsWeakHom.toWeakHom {F : MixedGraph U} {G : MixedGraph V} {f : U → V}
    (hf : F.IsWeakHom G f) : F.WeakHom G := ⟨f, hf.1, hf.2⟩

namespace WeakHom
section API
variable {F : MixedGraph U} {G : MixedGraph V} {H : MixedGraph W}

/-- Coercion of a bundled weak homomorphism to a function on vertices via `FunLike`. -/
@[macro_inline] instance instFunLike : FunLike (F.WeakHom G) U V where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : F.WeakHom G} (h : ∀ u, f u = g u) : f = g := DFunLike.ext _ _ h

@[simp] theorem coe_mk (f : U → V) (hd) (ha) : ⇑(WeakHom.mk f hd ha : F.WeakHom G) = f := rfl

/-- Every bundled `WeakHom` satisfies `MixedGraph.IsWeakHom`. -/
theorem isWeakHom (f : F.WeakHom G) : F.IsWeakHom G f := ⟨f.map_digon', f.map_arc'⟩

/-- A bundled weak homomorphism maps digons of `F` to adjacent pairs in `G`. -/
theorem map_digon (f : F.WeakHom G) {u u' : U} (h : F.digon.Adj u u') : G.Adj (f u) (f u') :=
  f.map_digon' h

/-- A bundled weak homomorphism preserves oriented arcs. -/
theorem map_arc (f : F.WeakHom G) {u u' : U} (h : F.arc u u') : G.arc (f u) (f u') :=
  f.map_arc' h

/-- A bundled weak homomorphism preserves mixed-graph adjacency. -/
theorem map_adj (f : F.WeakHom G) {u u' : U} (h : F.Adj u u') : G.Adj (f u) (f u') :=
  f.isWeakHom.map_adj h

/-- Composition of bundled weak homomorphisms. -/
@[expose] def comp (g : G.WeakHom H) (f : F.WeakHom G) : F.WeakHom H :=
  (g.isWeakHom.comp f.isWeakHom).toWeakHom

@[simp] theorem comp_apply (g : G.WeakHom H) (f : F.WeakHom G) (u : U) : g.comp f u = g (f u) := rfl

/-- Simultaneous arc reversal on a bundled weak homomorphism. -/
@[expose] def reverse (f : F.WeakHom G) : F.reverse.WeakHom G.reverse :=
  f.isWeakHom.reverse.toWeakHom

@[simp] theorem reverse_apply (f : F.WeakHom G) (u : U) : f.reverse u = f u := rfl

/-- The induced simple-graph homomorphism `F.underlyingGraph →g G.underlyingGraph` of a
`WeakHom`. -/
@[expose] def toSimpleGraphHom (f : F.WeakHom G) : F.underlyingGraph →g G.underlyingGraph :=
  f.isWeakHom.toSimpleGraphHom

@[simp] theorem toSimpleGraphHom_apply (f : F.WeakHom G) (u : U) :
    f.toSimpleGraphHom u = f u := rfl

end API

/-- The identity weak homomorphism on a mixed graph `F`. -/
@[expose] def id (F : MixedGraph U) : F.WeakHom F := (IsWeakHom.id F).toWeakHom

@[simp] theorem id_apply (F : MixedGraph U) (u : U) : id F u = u := rfl

end WeakHom

@[simp] theorem IsWeakHom.coe_toWeakHom {F : MixedGraph U} {G : MixedGraph V} {f : U → V}
    (hf : F.IsWeakHom G f) : ⇑hf.toWeakHom = f := rfl

end WeakHom

section CopyAndContainment
variable {U V W X : Type*}

/-- A subgraph embedding (copy) of a pattern mixed graph `F` into a host mixed graph `G`, bundled
as an injective weak homomorphism `F.WeakHom G`. -/
structure Copy (F : MixedGraph U) (G : MixedGraph V) where
  /-- The underlying weak homomorphism of a copy. -/
  toWeakHom : F.WeakHom G
  /-- Injectivity of the underlying vertex map. -/
  injective' : Injective toWeakHom

namespace Copy
section API
variable {F : MixedGraph U} {G : MixedGraph V} {H : MixedGraph W}

/-- Coercion of a mixed-graph copy to a function on vertices via `FunLike`. -/
@[macro_inline] instance instFunLike : FunLike (F.Copy G) U V where
  coe f := f.toWeakHom
  coe_injective f g h := by obtain ⟨f', _⟩ := f; obtain ⟨g', _⟩ := g; congr; exact DFunLike.ext' h

/-- Every mixed-graph copy is injective on vertices. -/
theorem injective (f : F.Copy G) : Injective f := f.injective'

@[ext] theorem ext {f g : F.Copy G} (h : ∀ u, f u = g u) : f = g := DFunLike.ext _ _ h

@[simp] theorem coe_toWeakHom (f : F.Copy G) : ⇑f.toWeakHom = f := rfl

@[simp] theorem coe_mk (f : F.WeakHom G) (hf : Injective f) : ⇑(Copy.mk f hf) = f := rfl

/-- Every mixed-graph copy satisfies `MixedGraph.IsWeakHom`. -/
theorem isWeakHom (f : F.Copy G) : F.IsWeakHom G f := f.toWeakHom.isWeakHom

/-- A mixed-graph copy maps digons of `F` to adjacent pairs in `G`. -/
theorem map_digon (f : F.Copy G) {u u' : U} (h : F.digon.Adj u u') : G.Adj (f u) (f u') :=
  f.toWeakHom.map_digon h

/-- A mixed-graph copy preserves oriented arcs. -/
theorem map_arc (f : F.Copy G) {u u' : U} (h : F.arc u u') : G.arc (f u) (f u') :=
  f.toWeakHom.map_arc h

/-- A mixed-graph copy preserves mixed-graph adjacency. -/
theorem map_adj (f : F.Copy G) {u u' : U} (h : F.Adj u u') : G.Adj (f u) (f u') :=
  f.toWeakHom.map_adj h

/-- The underlying vertex embedding `U ↪ V` of a mixed-graph copy. -/
@[expose] def toEmbedding (f : F.Copy G) : U ↪ V := ⟨f, f.injective⟩

@[simp] theorem toEmbedding_apply (f : F.Copy G) (u : U) : f.toEmbedding u = f u := rfl

/-- Composition of mixed-graph copies. -/
@[expose] def comp (g : G.Copy H) (f : F.Copy G) : F.Copy H :=
  ⟨g.toWeakHom.comp f.toWeakHom, g.injective.comp f.injective⟩

@[simp] theorem comp_apply (g : G.Copy H) (f : F.Copy G) (u : U) : g.comp f u = g (f u) := rfl

/-- Simultaneous arc reversal maps a copy `F.Copy G` to `F.reverse.Copy G.reverse`. -/
@[expose] def reverse (f : F.Copy G) : F.reverse.Copy G.reverse :=
  ⟨f.toWeakHom.reverse, f.injective⟩

@[simp] theorem reverse_apply (f : F.Copy G) (u : U) : f.reverse u = f u := rfl

/-- Forgetting orientations sends `F.Copy G` to
`SimpleGraph.Copy F.underlyingGraph G.underlyingGraph`. -/
@[expose] def toSimpleGraphCopy (f : F.Copy G) :
    SimpleGraph.Copy F.underlyingGraph G.underlyingGraph :=
  ⟨f.toWeakHom.toSimpleGraphHom, f.injective⟩

@[simp] theorem toSimpleGraphCopy_apply (f : F.Copy G) (u : U) : f.toSimpleGraphCopy u = f u := rfl

/-- A mixed-graph copy implies `Fintype.card U ≤ Fintype.card V` on finite vertex types. -/
theorem card_le [Fintype U] [Fintype V] (f : F.Copy G) : Fintype.card U ≤ Fintype.card V :=
  Fintype.card_le_of_injective f f.injective

/-- A mixed-graph copy cannot decrease total edge count on finite vertex types. -/
theorem edgeCount_le [Fintype U] [Fintype V] (f : F.Copy G)
    [DecidableRel F.digon.Adj] [DecidableRel F.arc]
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] : F.edgeCount ≤ G.edgeCount := by
  rw [edgeCount_def, edgeCount_def, SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
  exact Fintype.card_le_of_embedding f.toSimpleGraphCopy.mapEdgeSet

/-- A mixed-graph copy cannot decrease oriented arc count on finite vertex types. -/
theorem arcCount_le [Fintype U] [Fintype V] (f : F.Copy G)
    [DecidableRel F.arc] [DecidableRel G.arc] : F.arcCount ≤ G.arcCount := by
  rw [arcCount_def, arcCount_def]
  refine Finset.card_le_card_of_injOn (fun p ↦ (f p.1, f p.2)) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, mem_arcFinset] at hp ⊢
    exact f.map_arc hp
  · intro p _ q _ h
    exact Prod.ext (f.injective (Prod.mk.inj h).1) (f.injective (Prod.mk.inj h).2)

end API

/-- The identity copy of a mixed graph into itself. -/
@[refl, expose] def id (F : MixedGraph U) : F.Copy F := ⟨.id F, injective_id⟩

@[simp] theorem id_apply (F : MixedGraph U) (u : U) : id F u = u := rfl

/-- Canonical copy of an induced mixed subgraph `G.induce S` inside `G`. -/
@[expose] def induce (G : MixedGraph V) (S : Set V) : (G.induce S).Copy G where
  toWeakHom := ⟨Subtype.val, fun _ _ h ↦ .of_digon h, fun _ _ h ↦ (G.induce_arc S _ _).mp h⟩
  injective' := Subtype.val_injective

@[simp] theorem induce_apply (G : MixedGraph V) (S : Set V) (x : S) : induce G S x = x.val := rfl

end Copy

/-- Weak subgraph containment `F ⊑ₘ G`: `G` contains a copy of `F` (`Nonempty (F.Copy G)`). -/
@[expose] def IsContained (F : MixedGraph U) (G : MixedGraph V) : Prop := Nonempty (F.Copy G)
/-- Scoped notation `F ⊑ₘ G` for mixed-graph subgraph containment `MixedGraph.IsContained F G`. -/
scoped infixl:50 " ⊑ₘ " => MixedGraph.IsContained
lemma isContained_def (F : MixedGraph U) (G : MixedGraph V) : (F ⊑ₘ G) = Nonempty (F.Copy G) := rfl

@[grind =] theorem isContained_iff {F : MixedGraph U} {G : MixedGraph V} :
    F ⊑ₘ G ↔ Nonempty (F.Copy G) := .rfl

/-- `F ⊑ₘ G` holds if and only if there exists an injective weak homomorphism from `F` to `G`. -/
theorem isContained_iff_exists_injective {F : MixedGraph U} {G : MixedGraph V} :
    F ⊑ₘ G ↔ ∃ f : U → V, Injective f ∧ F.IsWeakHom G f :=
  ⟨fun ⟨f⟩ ↦ ⟨f, f.injective, f.isWeakHom⟩, fun ⟨_, hinj, hf⟩ ↦ ⟨⟨hf.toWeakHom, hinj⟩⟩⟩

/-- Every copy `f : F.Copy G` witnesses `F ⊑ₘ G`. -/
protected theorem Copy.isContained {F : MixedGraph U} {G : MixedGraph V} (f : F.Copy G) : F ⊑ₘ G :=
  ⟨f⟩

/-- Every mixed graph contains itself. -/
@[refl] protected theorem IsContained.refl (F : MixedGraph U) : F ⊑ₘ F := ⟨.id F⟩

protected theorem IsContained.rfl {F : MixedGraph U} : F ⊑ₘ F := .refl F

/-- Mixed-graph subgraph containment is transitive. -/
protected theorem IsContained.trans {F : MixedGraph U} {G : MixedGraph V} {H : MixedGraph W} :
    F ⊑ₘ G → G ⊑ₘ H → F ⊑ₘ H := fun ⟨f⟩ ⟨g⟩ ↦ ⟨g.comp f⟩

/-- `MixedGraph.IsContained` is a preorder on `MixedGraph U`. -/
instance instIsPreorderIsContained : IsPreorder (MixedGraph U) IsContained where
  refl := .refl; trans _ _ _ := .trans

/-- Heterogeneous transitivity of `MixedGraph.IsContained` across distinct vertex types. -/
instance instTransIsContained :
    Trans (α := MixedGraph U) (β := MixedGraph V) (γ := MixedGraph W)
      IsContained IsContained IsContained where
  trans := .trans

/-- A mixed graph on an empty vertex type is contained in every mixed graph. -/
@[simp] theorem IsContained.of_isEmpty [IsEmpty U] {F : MixedGraph U} {G : MixedGraph V} :
    F ⊑ₘ G :=
  ⟨⟨⟨isEmptyElim, fun {u} ↦ isEmptyElim u, fun {u} ↦ isEmptyElim u⟩, isEmptyElim⟩⟩

/-- Every induced mixed subgraph `G.induce S` is contained in `G`. -/
theorem induce_isContained (G : MixedGraph V) (S : Set V) : G.induce S ⊑ₘ G := ⟨.induce G S⟩

/-- Subgraph containment implies `Fintype.card U ≤ Fintype.card V` on finite vertex types. -/
theorem IsContained.card_le [Fintype U] [Fintype V] {F : MixedGraph U} {G : MixedGraph V}
    (h : F ⊑ₘ G) : Fintype.card U ≤ Fintype.card V := h.elim fun f ↦ f.card_le

/-- Subgraph containment implies `F.edgeCount ≤ G.edgeCount` on finite vertex types. -/
theorem IsContained.edgeCount_le [Fintype U] [Fintype V] {F : MixedGraph U} {G : MixedGraph V}
    [DecidableRel F.digon.Adj] [DecidableRel F.arc]
    [DecidableRel G.digon.Adj] [DecidableRel G.arc]
    (h : F ⊑ₘ G) : F.edgeCount ≤ G.edgeCount := h.elim fun f ↦ f.edgeCount_le

/-- Subgraph containment implies `F.arcCount ≤ G.arcCount` on finite vertex types. -/
theorem IsContained.arcCount_le [Fintype U] [Fintype V] {F : MixedGraph U} {G : MixedGraph V}
    [DecidableRel F.arc] [DecidableRel G.arc]
    (h : F ⊑ₘ G) : F.arcCount ≤ G.arcCount := h.elim fun f ↦ f.arcCount_le

/-- `F.Free G` means that `G` is `F`-free, i.e., `G` does not contain a copy of `F` (`¬ F ⊑ₘ G`). -/
@[expose] def Free (F : MixedGraph U) (G : MixedGraph V) : Prop := ¬ (F ⊑ₘ G)

lemma free_def (F : MixedGraph U) (G : MixedGraph V) : F.Free G = ¬ (F ⊑ₘ G) := rfl

@[grind =] theorem free_iff {F : MixedGraph U} {G : MixedGraph V} : F.Free G ↔ ¬ (F ⊑ₘ G) := .rfl

@[simp] theorem not_free {F : MixedGraph U} {G : MixedGraph V} : ¬ F.Free G ↔ F ⊑ₘ G := not_not

/-- `F`-freeness is antitone in the host mixed graph with respect to subgraph containment. -/
theorem Free.anti {F : MixedGraph U} {G₁ : MixedGraph V} {G₂ : MixedGraph W}
    (h : F.Free G₂) (hsub : G₁ ⊑ₘ G₂) : F.Free G₁ := fun hFG₁ ↦ h (hFG₁.trans hsub)

/-- `F`-freeness is upward closed in the forbidden pattern `F` with respect to containment. -/
theorem Free.mono_left {F₁ : MixedGraph U} {F₂ : MixedGraph V} {G : MixedGraph W}
    (hsub : F₁ ⊑ₘ F₂) (h : F₁.Free G) : F₂.Free G := fun hF₂G ↦ h (hsub.trans hF₂G)

end CopyAndContainment

section IsoBridgesAndFintype
variable {U V W X : Type*}

/-- Scoped notation `F ≃ₘ G` for mixed-graph isomorphism `MixedGraph.Iso F G`. -/
scoped infixl:50 " ≃ₘ " => MixedGraph.Iso

namespace Iso
variable {F : MixedGraph U} {G : MixedGraph V}

/-- A mixed-graph isomorphism preserves and reflects mixed-graph adjacency. -/
@[simp] theorem map_adj_iff (e : F ≃ₘ G) {u u' : U} : G.Adj (e u) (e u') ↔ F.Adj u u' := by
  simp [adj_iff]

/-- View a mixed-graph isomorphism as a bundled weak homomorphism. -/
@[expose] def toWeakHom (e : F ≃ₘ G) : F.WeakHom G :=
  ⟨e, fun _ _ h ↦ .of_digon (e.map_digon_iff.mpr h), fun _ _ h ↦ e.map_arc_iff.mpr h⟩

@[simp] theorem coe_toWeakHom (e : F ≃ₘ G) : ⇑e.toWeakHom = e := rfl

/-- View a mixed-graph isomorphism as a subgraph embedding `F.Copy G`. -/
@[expose] def toCopy (e : F ≃ₘ G) : F.Copy G := ⟨e.toWeakHom, EquivLike.injective e⟩

@[simp] theorem coe_toCopy (e : F ≃ₘ G) : ⇑e.toCopy = e := rfl

@[simp] theorem symm_toCopy_comp_toCopy (e : F ≃ₘ G) : e.symm.toCopy.comp e.toCopy = .id F := by
  ext u; simp

@[simp] theorem toCopy_comp_symm_toCopy (e : F ≃ₘ G) : e.toCopy.comp e.symm.toCopy = .id G := by
  ext v; simp

/-- Every mixed-graph isomorphism `F ≃ₘ G` witnesses `F ⊑ₘ G`. -/
theorem isContained (e : F ≃ₘ G) : F ⊑ₘ G := ⟨e.toCopy⟩

/-- Every mixed-graph isomorphism `F ≃ₘ G` witnesses `G ⊑ₘ F`. -/
theorem isContained_symm (e : F ≃ₘ G) : G ⊑ₘ F := e.symm.isContained

/-- Mixed-graph isomorphisms preserve and reflect `MixedGraph.IsHead`. -/
@[simp] theorem isHead_iff (e : F ≃ₘ G) (u : U) : G.IsHead (e u) ↔ F.IsHead u :=
  ⟨fun hv ↦ by simpa using e.symm.toWeakHom.isWeakHom.map_isHead hv,
    e.toWeakHom.isWeakHom.map_isHead⟩

/-- Mixed-graph isomorphisms preserve and reflect `MixedGraph.IsTail`. -/
@[simp] theorem isTail_iff (e : F ≃ₘ G) (u : U) : G.IsTail (e u) ↔ F.IsTail u :=
  ⟨fun hv ↦ by simpa using e.symm.toWeakHom.isWeakHom.map_isTail hv,
    e.toWeakHom.isWeakHom.map_isTail⟩

/-- Mixed-graph isomorphisms preserve the chromatic number. -/
theorem chromaticNumber_eq (e : F ≃ₘ G) : F.chromaticNumber = G.chromaticNumber :=
  le_antisymm e.toWeakHom.isWeakHom.chromaticNumber_le e.symm.toWeakHom.isWeakHom.chromaticNumber_le

/-- Mixed-graph isomorphisms preserve vertex digon degrees on finite vertex types. -/
theorem digonDegree_eq [Fintype U] [Fintype V] (e : F ≃ₘ G)
    [DecidableRel F.digon.Adj] [DecidableRel G.digon.Adj] (u : U) :
    G.digonDegree (e u) = F.digonDegree u :=
  e.toDigonIso.degree_eq u

/-- Mixed-graph isomorphisms preserve vertex outgoing arc degrees on finite vertex types. -/
theorem outArcDegree_eq [Fintype U] [Fintype V] (e : F ≃ₘ G)
    [DecidableRel F.arc] [DecidableRel G.arc] (u : U) :
    G.outArcDegree (e u) = F.outArcDegree u := by
  rw [outArcDegree_def, outArcDegree_def]
  refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rwa [← e.map_arc_iff, e.apply_symm_apply]
  · intro w₁ _ w₂ _ h
    exact e.toEquiv.symm.injective h
  · intro u' hu'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu' ⊢
    exact ⟨e u', e.map_arc_iff.mpr hu', e.symm_apply_apply u'⟩

/-- Mixed-graph isomorphisms preserve vertex incoming arc degrees on finite vertex types. -/
theorem inArcDegree_eq [Fintype U] [Fintype V] (e : F ≃ₘ G)
    [DecidableRel F.arc] [DecidableRel G.arc] (u : U) :
    G.inArcDegree (e u) = F.inArcDegree u := by
  rw [inArcDegree_def, inArcDegree_def]
  refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rwa [← e.map_arc_iff, e.apply_symm_apply]
  · intro w₁ _ w₂ _ h
    exact e.toEquiv.symm.injective h
  · intro u' hu'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu' ⊢
    exact ⟨e u', e.map_arc_iff.mpr hu', e.symm_apply_apply u'⟩

/-- Mixed-graph isomorphisms preserve digon counts on finite vertex types. -/
theorem digonCount_eq [Fintype U] [Fintype V] (e : F ≃ₘ G)
    [DecidableRel F.digon.Adj] [DecidableRel G.digon.Adj] :
    F.digonCount = G.digonCount := by
  have hsum : ∑ u, F.digonDegree u = ∑ v, G.digonDegree v := by
    rw [← e.toEquiv.sum_comp (fun v ↦ G.digonDegree v)]
    exact Finset.sum_congr rfl fun u _ ↦ (e.digonDegree_eq u).symm
  have hF := F.sum_digonDegree_eq_two_mul_digonCount
  have hG := G.sum_digonDegree_eq_two_mul_digonCount
  omega

/-- Mixed-graph isomorphisms preserve oriented arc counts on finite vertex types. -/
theorem arcCount_eq [Fintype U] [Fintype V] (e : F ≃ₘ G)
    [DecidableRel F.arc] [DecidableRel G.arc] :
    F.arcCount = G.arcCount := by
  have hsum : ∑ u, F.outArcDegree u = ∑ v, G.outArcDegree v := by
    rw [← e.toEquiv.sum_comp (fun v ↦ G.outArcDegree v)]
    exact Finset.sum_congr rfl fun u _ ↦ (e.outArcDegree_eq u).symm
  rw [← F.sum_outArcDegree_eq_arcCount, ← G.sum_outArcDegree_eq_arcCount]
  exact hsum

/-- Mixed-graph isomorphisms preserve total edge counts on finite vertex types. -/
theorem edgeCount_eq [Fintype U] [Fintype V] (e : F ≃ₘ G)
    [DecidableRel F.digon.Adj] [DecidableRel F.arc]
    [DecidableRel G.digon.Adj] [DecidableRel G.arc] :
    F.edgeCount = G.edgeCount := by
  rw [← F.digonCount_add_arcCount_eq_edgeCount, ← G.digonCount_add_arcCount_eq_edgeCount,
    e.digonCount_eq, e.arcCount_eq]

end Iso

/-- Subgraph containment is invariant under isomorphism in both pattern and host arguments. -/
theorem isContained_congr {F₁ : MixedGraph U} {F₂ : MixedGraph V} {G₁ : MixedGraph W}
    {G₂ : MixedGraph X} (eF : F₁ ≃ₘ F₂) (eG : G₁ ≃ₘ G₂) : F₁ ⊑ₘ G₁ ↔ F₂ ⊑ₘ G₂ :=
  ⟨fun h ↦ eF.isContained_symm.trans (h.trans eG.isContained),
    fun h ↦ eF.isContained.trans (h.trans eG.isContained_symm)⟩

/-- Subgraph containment is invariant under isomorphism of the pattern mixed graph. -/
theorem isContained_congr_left {F₁ : MixedGraph U} {F₂ : MixedGraph V} {G : MixedGraph W}
    (eF : F₁ ≃ₘ F₂) : F₁ ⊑ₘ G ↔ F₂ ⊑ₘ G := isContained_congr eF (.refl G)

/-- Subgraph containment is invariant under isomorphism of the host mixed graph. -/
theorem isContained_congr_right {F : MixedGraph U} {G₁ : MixedGraph V} {G₂ : MixedGraph W}
    (eG : G₁ ≃ₘ G₂) : F ⊑ₘ G₁ ↔ F ⊑ₘ G₂ := isContained_congr (.refl F) eG

/-- `F`-freeness is invariant under isomorphism in both pattern and host arguments. -/
theorem free_congr {F₁ : MixedGraph U} {F₂ : MixedGraph V} {G₁ : MixedGraph W}
    {G₂ : MixedGraph X} (eF : F₁ ≃ₘ F₂) (eG : G₁ ≃ₘ G₂) : F₁.Free G₁ ↔ F₂.Free G₂ :=
  (isContained_congr eF eG).not

/-- `F`-freeness is invariant under isomorphism of the forbidden pattern mixed graph. -/
theorem free_congr_left {F₁ : MixedGraph U} {F₂ : MixedGraph V} {G : MixedGraph W}
    (eF : F₁ ≃ₘ F₂) : F₁.Free G ↔ F₂.Free G := free_congr eF (.refl G)

/-- `F`-freeness is invariant under isomorphism of the host mixed graph. -/
theorem free_congr_right {F : MixedGraph U} {G₁ : MixedGraph V} {G₂ : MixedGraph W}
    (eG : G₁ ≃ₘ G₂) : F.Free G₁ ↔ F.Free G₂ := free_congr (.refl F) eG

/-- Canonical embedding of `MixedGraph V` into `SimpleGraph V × (V → V → Prop)`. -/
@[expose] def toProdEmbedding (V : Type*) : MixedGraph V ↪ SimpleGraph V × (V → V → Prop) where
  toFun X := (X.digon, X.arc)
  inj' _ _ h := MixedGraph.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

@[simp] theorem toProdEmbedding_apply (X : MixedGraph V) :
    toProdEmbedding V X = (X.digon, X.arc) := rfl

/-- There are finitely many mixed graphs on any finite vertex type `V`. -/
instance instFinite [Finite V] : Finite (MixedGraph V) := by
  classical
  cases nonempty_fintype V
  exact Finite.of_injective (toProdEmbedding V) (toProdEmbedding V).injective

/-- Classical `Fintype` structure on `MixedGraph V` for any `[Fintype V]`. -/
noncomputable instance instFintype [Fintype V] : Fintype (MixedGraph V) := by
  classical exact Fintype.ofInjective (toProdEmbedding V) (toProdEmbedding V).injective

end IsoBridgesAndFintype

section ContainmentProperties
variable {U V W : Type*}

/-- Subgraph containment `F ⊑ₘ G` induces simple-graph containment
`F.underlyingGraph ⊑ G.underlyingGraph`. -/
theorem IsContained.underlyingGraph {F : MixedGraph U} {G : MixedGraph V} (h : F ⊑ₘ G) :
    F.underlyingGraph ⊑ G.underlyingGraph := h.elim fun f ↦ ⟨f.toSimpleGraphCopy⟩

/-- Subgraph containment is monotone with respect to chromatic number. -/
theorem IsContained.chromaticNumber_le {F : MixedGraph U} {G : MixedGraph V} (h : F ⊑ₘ G) :
    F.chromaticNumber ≤ G.chromaticNumber := h.elim fun f ↦ f.isWeakHom.chromaticNumber_le

/-- The identity vertex map embeds `ofSimpleGraph F.underlyingGraph` into `F` by forgetting all arc
orientations of `F`. -/
@[expose] def Copy.ofSimpleGraphUnderlying (F : MixedGraph U) :
    (ofSimpleGraph F.underlyingGraph).Copy F where
  toWeakHom :=
    ⟨_root_.id, fun u u' h ↦ (F.adj_iff_underlyingGraph_adj u u').mpr h, fun _ _ h ↦ h.elim⟩
  injective' := injective_id

@[simp] theorem Copy.ofSimpleGraphUnderlying_apply (F : MixedGraph U) (u : U) :
    Copy.ofSimpleGraphUnderlying F u = u := rfl

/-- For every mixed graph `F`, `ofSimpleGraph F.underlyingGraph` is contained in `F`. -/
theorem ofSimpleGraph_underlyingGraph_isContained (F : MixedGraph U) :
    ofSimpleGraph F.underlyingGraph ⊑ₘ F := ⟨.ofSimpleGraphUnderlying F⟩

/-- `ofSimpleGraph H` is contained in `G` iff `H` is contained in `G.underlyingGraph`. -/
@[simp] theorem ofSimpleGraph_isContained_iff_underlyingGraph {H : SimpleGraph U}
    {G : MixedGraph V} :
    ofSimpleGraph H ⊑ₘ G ↔ H ⊑ G.underlyingGraph := by
  refine ⟨fun h ↦ by simpa using h.underlyingGraph, fun ⟨f⟩ ↦ ?_⟩
  exact ⟨⟨⟨f, fun _ _ hu ↦ (G.adj_iff_underlyingGraph_adj _ _).mpr (f.toHom.map_adj hu),
    fun _ _ ha ↦ ha.elim⟩, f.injective⟩⟩

/-- Containment between purely unoriented mixed graphs coincides with simple-graph containment. -/
theorem ofSimpleGraph_isContained_iff {H₁ : SimpleGraph U} {H₂ : SimpleGraph V} :
    ofSimpleGraph H₁ ⊑ₘ ofSimpleGraph H₂ ↔ H₁ ⊑ H₂ := by simp

@[simp] theorem ofSimpleGraph_free_iff_underlyingGraph {H : SimpleGraph U} {G : MixedGraph V} :
    (ofSimpleGraph H).Free G ↔ H.Free G.underlyingGraph :=
  ofSimpleGraph_isContained_iff_underlyingGraph.not

/-- Freeness between purely unoriented mixed graphs coincides with simple-graph freeness. -/
theorem ofSimpleGraph_free_ofSimpleGraph_iff {H₁ : SimpleGraph U} {H₂ : SimpleGraph V} :
    (ofSimpleGraph H₁).Free (ofSimpleGraph H₂) ↔ H₁.Free H₂ := by simp

/-- **Deletion and orientation-forgetting decomposition of identity weak homomorphisms**: on a
common vertex type `W`, `id` is a weak homomorphism from `H'` to `H` if and only if `H'` is
obtained from `H` by retaining digons `U₀ ≤ H.digon`, forgetting orientations of arcs
`A ≤ ⟨H.arc⟩`, retaining disjoint oriented arcs `D₀ ≤ ⟨H.arc⟩`, and deleting all remaining edges
and arcs. -/
theorem isWeakHom_id_iff_exists_decomposition {H' H : MixedGraph W} :
    H'.IsWeakHom H _root_.id ↔
      ∃ (U₀ : SimpleGraph W) (A D₀ : Digraph W),
        U₀ ≤ H.digon ∧ (∀ u v, A.Adj u v → H.arc u v) ∧ (∀ u v, D₀.Adj u v → H.arc u v) ∧
        (∀ u v, A.Adj u v → ¬ D₀.Adj u v) ∧
        H'.digon = U₀ ⊔ A.toSimpleGraphInclusive ∧ (∀ u v, H'.arc u v ↔ D₀.Adj u v) := by
  constructor
  · intro hf
    refine ⟨H'.digon ⊓ H.digon, ⟨fun u v ↦ H'.digon.Adj u v ∧ H.arc u v⟩, ⟨H'.arc⟩,
      inf_le_right, fun _ _ h ↦ h.2, fun _ _ h ↦ hf.map_arc h,
      fun _ _ hA hD ↦ H'.disjoint_digon_arc hA.1 hD, ?_, fun _ _ ↦ .rfl⟩
    ext u v
    simp only [SimpleGraph.sup_adj, SimpleGraph.inf_adj, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj]
    refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
    · rcases (H.adj_iff u v).mp (hf.map_digon huv) with hd | ha | ha'
      · exact .inl ⟨huv, hd⟩
      · exact .inr ⟨H'.digon.ne_of_adj huv, .inl ⟨huv, ha⟩⟩
      · exact .inr ⟨H'.digon.ne_of_adj huv, .inr ⟨huv.symm, ha'⟩⟩
    · rcases h with ⟨huv, _⟩ | ⟨_, ⟨huv, _⟩ | ⟨hvu, _⟩⟩
      exacts [huv, huv, hvu.symm]
  · rintro ⟨U₀, A, D₀, hU₀, hA, hD₀, _, hH'd, hH'a⟩
    refine ⟨fun u v huv ↦ ?_, fun u v harc ↦ hD₀ u v ((hH'a u v).mp harc)⟩
    rw [hH'd, SimpleGraph.sup_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv
    rcases huv with hd | ⟨_, ha | ha'⟩
    exacts [.of_digon (hU₀ hd), .of_arc (hA u v ha), .of_arc_symm (hA v u ha')]

private def mapEquiv (F : MixedGraph U) (e : U ≃ V) : MixedGraph V where
  digon := F.digon.comap e.symm
  arc x y := F.arc (e.symm x) (e.symm y)
  arc_asymm _ _ hxy hyx := F.arc_asymm hxy hyx
  disjoint_digon_arc _ _ hxy ha := F.disjoint_digon_arc hxy ha

private def isoMapEquiv (F : MixedGraph U) (e : U ≃ V) : F ≃ₘ F.mapEquiv e where
  toEquiv := e
  map_digon_iff' := by simp [mapEquiv]
  map_arc_iff' := by simp [mapEquiv]

/-- **Equivalence of subgraph containment with induced restriction, edge deletion, and orientation
forgetting**: `F ⊑ₘ G` holds if and only if `F` is isomorphic to a mixed graph `H'` on a vertex
subset `S : Set V` obtained from `G.induce S` by deleting edges and forgetting the orientations of
a subset of oriented arcs. -/
theorem isContained_iff_exists_iso_induce_delete_forget {F : MixedGraph U} {G : MixedGraph V} :
    F ⊑ₘ G ↔
      ∃ (S : Set V) (H' : MixedGraph S),
        Nonempty (F ≃ₘ H') ∧
        ∃ (U₀ : SimpleGraph S) (A D₀ : Digraph S),
          U₀ ≤ (G.induce S).digon ∧
          (∀ u v, A.Adj u v → (G.induce S).arc u v) ∧
          (∀ u v, D₀.Adj u v → (G.induce S).arc u v) ∧
          (∀ u v, A.Adj u v → ¬ D₀.Adj u v) ∧
          H'.digon = U₀ ⊔ A.toSimpleGraphInclusive ∧
          (∀ u v, H'.arc u v ↔ D₀.Adj u v) := by
  constructor
  · rintro ⟨f⟩
    let S : Set V := Set.range f
    let e : U ≃ S := Equiv.ofInjective f f.injective
    have he_val : ∀ x : S, f (e.symm x) = x.val := fun x ↦
      congrArg Subtype.val (e.apply_symm_apply x)
    let H' : MixedGraph S := F.mapEquiv e
    have hid : H'.IsWeakHom (G.induce S) _root_.id := by
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · dsimp only [id_eq]; rw [G.induce_adj S x y, ← he_val x, ← he_val y]; exact f.map_digon hxy
      · dsimp only [id_eq]; rw [G.induce_arc S x y, ← he_val x, ← he_val y]; exact f.map_arc hxy
    exact ⟨S, H', ⟨F.isoMapEquiv e⟩, isWeakHom_id_iff_exists_decomposition.mp hid⟩
  · rintro ⟨S, H', ⟨e⟩, hdecomp⟩
    have hid : H'.IsWeakHom (G.induce S) _root_.id :=
      isWeakHom_id_iff_exists_decomposition.mpr hdecomp
    exact e.isContained.trans (Copy.isContained ⟨hid.toWeakHom, injective_id⟩ |>.trans
      (induce_isContained G S))

/-- Subgraph containment is invariant under simultaneous arc reversal. -/
@[simp] theorem isContained_reverse_iff {F : MixedGraph U} {G : MixedGraph V} :
    F.reverse ⊑ₘ G.reverse ↔ F ⊑ₘ G := ⟨fun ⟨f⟩ ↦ ⟨f.reverse⟩, fun ⟨f⟩ ↦ ⟨f.reverse⟩⟩

/-- `F`-freeness is invariant under simultaneous arc reversal. -/
@[simp] theorem free_reverse_iff {F : MixedGraph U} {G : MixedGraph V} :
    F.reverse.Free G.reverse ↔ F.Free G := isContained_reverse_iff.not

/-- Nontriviality and asymmetry witness on any `[Nontrivial V]`: a single digon is contained in a
single oriented arc via orientation forgetting, while the oriented arc is free in the digon. -/
theorem exists_nontrivial_isContained_and_free [Nontrivial V] :
    ∃ G₁ G₂ : MixedGraph V, G₁ ⊑ₘ G₂ ∧ G₂.Free G₁ := by
  obtain ⟨u, v, _, _, G₂, _, _, _, _, _, _, ⟨_, ha₂⟩⟩ := exists_three_pairwise_ne (V := V)
  refine ⟨ofSimpleGraph G₂.underlyingGraph, G₂, ofSimpleGraph_underlyingGraph_isContained G₂, ?_⟩
  rintro ⟨f⟩
  exact f.map_arc ha₂

end ContainmentProperties

end MixedGraph
