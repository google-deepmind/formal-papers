module

public import PaperLib.Combinatorics.Enumerative.Fishburn.IntervalOrder
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import PaperLib.Combinatorics.WordRepresentable.Comparability
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Logic.Relation

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Relational Transitive Orientations, Implication Classes, and Fishburn Reconstruction

This module bridges relational transitive orientations
(`PaperLib.Combinatorics.IntervalGraph.IsTransitiveOrientation`) to the canonical digraph
comparability predicate (`SimpleGraph.IsComparabilityGraph`) and develops Golumbic's direct-forcing
relation (`PaperLib.Combinatorics.IntervalGraph.ForcingStep`) and implication classes
(`PaperLib.Combinatorics.IntervalGraph.ImplicationClass`), module and removal invariance for greedy
comparability orientation, Fishburn's canonical interval-order reconstruction
(`PaperLib.Combinatorics.IntervalGraph.IsIntervalOrder`,
`PaperLib.Combinatorics.IntervalGraph.fishburnLeft`,
`PaperLib.Combinatorics.IntervalGraph.fishburnRight`), and concrete witness graphs (`pathGraph n`
and `(pathGraph 4)ᶜ`).

## Main declarations

- **Relational transitive orientations & comparability bridge**:
  `PaperLib.Combinatorics.IntervalGraph.IsTransitiveOrientation`,
  `PaperLib.Combinatorics.IntervalGraph.IsTransitiveOrientation.flip`,
  `PaperLib.Combinatorics.IntervalGraph.IsTransitiveOrientation.irrefl`,
  `PaperLib.Combinatorics.IntervalGraph.isTransitiveOrientation_iff_digraph`,
  `PaperLib.Combinatorics.IntervalGraph.isComparabilityGraph_iff_exists_isTransitiveOrientation`,
  `PaperLib.Combinatorics.IntervalGraph.Iso.isComparabilityGraph_iff`.
- **Direct forcing & implication classes**: `PaperLib.Combinatorics.IntervalGraph.ForcingStep`,
  `PaperLib.Combinatorics.IntervalGraph.ForcingStep.symm`,
  `PaperLib.Combinatorics.IntervalGraph.ForcingStep.forcingAdj`,
  `PaperLib.Combinatorics.IntervalGraph.forcingAdj_iff_exists_forcingStep`,
  `PaperLib.Combinatorics.IntervalGraph.ImplicationClass`,
  `PaperLib.Combinatorics.IntervalGraph.ImplicationClass.sameEdgeClass`,
  `PaperLib.Combinatorics.IntervalGraph.implicationClass_subset_orientation`,
  `PaperLib.Combinatorics.IntervalGraph.implicationClass_trans`,
  `PaperLib.Combinatorics.IntervalGraph.remGraph`,
  `PaperLib.Combinatorics.IntervalGraph.implicationVerts`,
  `PaperLib.Combinatorics.IntervalGraph.implicationClass_module`,
  `PaperLib.Combinatorics.IntervalGraph.not_mem_implicationVerts_of_remGraph_adj`,
  `PaperLib.Combinatorics.IntervalGraph.isComparabilityGraph_remGraph`,
  `PaperLib.Combinatorics.IntervalGraph.isTransitiveOrientation_union_implicationClass`.
- **Interval orders & Fishburn reconstruction**:
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalOrder`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalOrder_lt_iff_isTwoPlusTwoFree`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalOrder_lt_iff_order_isIntervalOrder`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalOrder_iff_toPartialOrder_isTwoPlusTwoFree`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalOrder_iff_toPartialOrder_order_isIntervalOrder`,
  `PaperLib.Combinatorics.IntervalGraph.nonempty_cycleGraph_four_embedding_iff`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalOrder_of_compl_isTransitiveOrientation_of_not_c4`,
  `PaperLib.Combinatorics.IntervalGraph.fishburnLeft`,
  `PaperLib.Combinatorics.IntervalGraph.fishburnLeft_eq_card`,
  `PaperLib.Combinatorics.IntervalGraph.fishburnRight`,
  `PaperLib.Combinatorics.IntervalGraph.fishburn_lt_right`,
  `PaperLib.Combinatorics.IntervalGraph.fishburn_adj_iff`.
- **Concrete witnesses**: `PaperLib.Combinatorics.IntervalGraph.isComparabilityGraph_pathGraph`,
  `PaperLib.Combinatorics.IntervalGraph.isComparabilityGraph_compl_pathGraph_four`,
  `PaperLib.Combinatorics.IntervalGraph.not_nonempty_cycleGraph_four_embedding_pathGraph_four`.

## References

* Rain Jiang, Kai Jiang, Minghui Jiang, *Partitioning an interval graph into subgraphs with
  small claws*, arXiv:2109.11498 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.IntervalGraph

open SimpleGraph

/-! ### Section 1: Transitive Orientations and Comparability Graphs -/

section TransitiveOrientations

variable {V W : Type*}

/-- A relation `F : V → V → Prop` is a **transitive orientation** of a simple graph `G` if it is
asymmetric, transitive, and `G.Adj u v ↔ F u v ∨ F v u`. -/
@[expose]
def IsTransitiveOrientation (G : SimpleGraph V) (F : V → V → Prop) : Prop :=
  (∀ u v, F u v → ¬ F v u) ∧
    (∀ u v w, F u v → F v w → F u w) ∧
    (∀ u v, G.Adj u v ↔ F u v ∨ F v u)

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.IsTransitiveOrientation`. -/
lemma isTransitiveOrientation_def (G : SimpleGraph V) (F : V → V → Prop) :
    IsTransitiveOrientation G F =
      ((∀ u v, F u v → ¬ F v u) ∧
        (∀ u v w, F u v → F v w → F u w) ∧
        (∀ u v, G.Adj u v ↔ F u v ∨ F v u)) := rfl

/-- Logical characterization of `PaperLib.Combinatorics.IntervalGraph.IsTransitiveOrientation`. -/
lemma isTransitiveOrientation_iff {G : SimpleGraph V} {F : V → V → Prop} :
    IsTransitiveOrientation G F ↔
      (∀ u v, F u v → ¬ F v u) ∧
        (∀ u v w, F u v → F v w → F u w) ∧
        (∀ u v, G.Adj u v ↔ F u v ∨ F v u) := Iff.rfl

/-- Asymmetry of a transitive orientation. -/
lemma IsTransitiveOrientation.asym {G : SimpleGraph V} {F : V → V → Prop}
    (hF : IsTransitiveOrientation G F) {u v : V} (h : F u v) : ¬ F v u :=
  hF.1 u v h

/-- Transitivity of a transitive orientation. -/
lemma IsTransitiveOrientation.trans {G : SimpleGraph V} {F : V → V → Prop}
    (hF : IsTransitiveOrientation G F) {u v w : V} (huv : F u v) (hvw : F v w) : F u w :=
  hF.2.1 u v w huv hvw

/-- Adjacency characterization of a transitive orientation. -/
lemma IsTransitiveOrientation.adj_iff {G : SimpleGraph V} {F : V → V → Prop}
    (hF : IsTransitiveOrientation G F) (u v : V) : G.Adj u v ↔ F u v ∨ F v u :=
  hF.2.2 u v

/-- Irreflexivity of any transitive orientation `F`. -/
theorem IsTransitiveOrientation.irrefl {G : SimpleGraph V} {F : V → V → Prop}
    (hF : IsTransitiveOrientation G F) (u : V) : ¬ F u u :=
  fun h ↦ hF.1 u u h h

/-- Every directed arc of a transitive orientation `F` of `G` is an edge of `G`. -/
lemma IsTransitiveOrientation.adj_of_rel {G : SimpleGraph V} {F : V → V → Prop}
    (hF : IsTransitiveOrientation G F) {u v : V} (h : F u v) : G.Adj u v :=
  (hF.2.2 u v).mpr (Or.inl h)

/-- Endpoints of any directed arc in a transitive orientation are distinct. -/
lemma IsTransitiveOrientation.ne_of_rel {G : SimpleGraph V} {F : V → V → Prop}
    (hF : IsTransitiveOrientation G F) {u v : V} (h : F u v) : u ≠ v :=
  G.ne_of_adj (hF.adj_of_rel h)

/-- Reversing all arcs of a transitive orientation `F` yields another transitive orientation of
`G`. -/
theorem IsTransitiveOrientation.flip {G : SimpleGraph V} {F : V → V → Prop}
    (hF : IsTransitiveOrientation G F) : IsTransitiveOrientation G (fun u v ↦ F v u) :=
  ⟨fun u v h h' ↦ hF.1 v u h h',
   fun u v w huv hvw ↦ hF.2.1 w v u hvw huv,
   fun u v ↦ (hF.2.2 u v).trans or_comm⟩

/-- Pulling back a transitive orientation along an induced graph embedding `f : G ↪g H`. -/
theorem IsTransitiveOrientation.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    {F : W → W → Prop} (hF : IsTransitiveOrientation H F) (f : G ↪g H) :
    IsTransitiveOrientation G (fun u v ↦ F (f u) (f v)) :=
  ⟨fun u v h ↦ hF.1 (f u) (f v) h,
   fun u v w huv hvw ↦ hF.2.1 (f u) (f v) (f w) huv hvw,
   fun u v ↦ f.map_adj_iff.symm.trans (hF.2.2 (f u) (f v))⟩

/-- The empty relation is a transitive orientation of the edgeless graph `⊥`. -/
theorem bot_isTransitiveOrientation (V : Type*) :
    IsTransitiveOrientation (⊥ : SimpleGraph V) (fun _ _ ↦ False) :=
  ⟨fun _ _ h ↦ False.elim h, fun _ _ _ h ↦ h.elim, fun _ _ ↦ by simp⟩

/-- Equivalence between `PaperLib.Combinatorics.IntervalGraph.IsTransitiveOrientation` on
`F : V → V → Prop` and `Digraph.IsTransitiveOrientationOf` on `⟨F⟩ : Digraph V`. -/
theorem isTransitiveOrientation_iff_digraph {G : SimpleGraph V} {F : V → V → Prop} :
    IsTransitiveOrientation G F ↔ (⟨F⟩ : Digraph V).IsTransitiveOrientationOf G := by
  constructor
  · intro hF
    refine ⟨⟨fun u v h1 h2 ↦ hF.asym h1 h2, ?_⟩, fun a b c hab hbc ↦ hF.trans hab hbc⟩
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, hF.adj_iff u v]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim hF.ne_of_rel fun hvu ↦ (hF.ne_of_rel hvu).symm, h⟩⟩
  · intro hD
    refine ⟨fun u v h1 h2 ↦ hD.isOriented h1 h2, fun u v w h1 h2 ↦ hD.isTransitive h1 h2,
      fun u v ↦ ⟨fun h ↦ hD.adj_or_adj_of_adj h,
        fun h ↦ h.elim hD.adj_of_adj fun hvu ↦ (hD.adj_of_adj hvu).symm⟩⟩

/-- Relational characterization of `SimpleGraph.IsComparabilityGraph`: `G` is a comparability graph
if and only if it admits a transitive orientation `F : V → V → Prop`. -/
theorem isComparabilityGraph_iff_exists_isTransitiveOrientation {G : SimpleGraph V} :
    G.IsComparabilityGraph ↔ ∃ F, IsTransitiveOrientation G F := by
  rw [isComparabilityGraph_iff]
  exact ⟨fun ⟨D, hD⟩ ↦ ⟨D.Adj, isTransitiveOrientation_iff_digraph.mpr hD⟩,
    fun ⟨F, hF⟩ ↦ ⟨⟨F⟩, isTransitiveOrientation_iff_digraph.mp hF⟩⟩

/-- Being a comparability graph is hereditary under induced graph embeddings. -/
theorem IsComparabilityGraph.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.IsComparabilityGraph) (f : G ↪g H) : G.IsComparabilityGraph := by
  obtain ⟨F, hF⟩ := isComparabilityGraph_iff_exists_isTransitiveOrientation.mp hH
  exact isComparabilityGraph_iff_exists_isTransitiveOrientation.mpr
    ⟨fun u v ↦ F (f u) (f v), hF.of_embedding f⟩

/-- Induced subgraphs of comparability graphs are comparability graphs. -/
theorem IsComparabilityGraph.induce {G : SimpleGraph V} (hG : G.IsComparabilityGraph) (s : Set V) :
    (G.induce s).IsComparabilityGraph :=
  IsComparabilityGraph.of_embedding hG (Embedding.induce s)

/-- Graph isomorphisms preserve comparability graphs. -/
theorem Iso.isComparabilityGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsComparabilityGraph ↔ H.IsComparabilityGraph :=
  ⟨fun h ↦ IsComparabilityGraph.of_embedding h e.symm.toEmbedding,
    fun h ↦ IsComparabilityGraph.of_embedding h e.toEmbedding⟩

/-- Every edgeless graph `⊥` is a comparability graph. -/
theorem isComparabilityGraph_bot (V : Type*) : (⊥ : SimpleGraph V).IsComparabilityGraph :=
  isComparabilityGraph_iff_exists_isTransitiveOrientation.mpr ⟨_, bot_isTransitiveOrientation V⟩

end TransitiveOrientations

/-! ### Section 2: Direct Forcing and Implication Classes (Golumbic's Theorem) -/

section ImplicationClasses

variable {V : Type*}

/-- Golumbic's **direct forcing relation** `ForcingStep H p q` on ordered vertex pairs: both
`p` and `q` are edges of `H`, and they share either their tail (with non-adjacent heads) or their
head (with non-adjacent tails). -/
@[expose]
def ForcingStep (H : SimpleGraph V) (p q : V × V) : Prop :=
  H.Adj p.1 p.2 ∧ H.Adj q.1 q.2 ∧
    ((p.1 = q.1 ∧ ¬ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ ¬ H.Adj p.1 q.1))

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.ForcingStep`. -/
lemma forcingStep_def (H : SimpleGraph V) (p q : V × V) :
    ForcingStep H p q = (H.Adj p.1 p.2 ∧ H.Adj q.1 q.2 ∧
      ((p.1 = q.1 ∧ ¬ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ ¬ H.Adj p.1 q.1))) := rfl

@[grind =]
lemma forcingStep_iff {H : SimpleGraph V} {p q : V × V} :
    ForcingStep H p q ↔ H.Adj p.1 p.2 ∧ H.Adj q.1 q.2 ∧
      ((p.1 = q.1 ∧ ¬ H.Adj p.2 q.2) ∨ (p.2 = q.2 ∧ ¬ H.Adj p.1 q.1)) := Iff.rfl

/-- `ForcingStep H` is symmetric. -/
theorem ForcingStep.symm {H : SimpleGraph V} {p q : V × V} (h : ForcingStep H p q) :
    ForcingStep H q p := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with ⟨heq, hna⟩ | ⟨heq, hna⟩
  · exact Or.inl ⟨heq.symm, fun hadj ↦ hna hadj.symm⟩
  · exact Or.inr ⟨heq.symm, fun hadj ↦ hna hadj.symm⟩

/-- `ForcingStep H` is invariant under simultaneous reversal of both ordered pairs. -/
theorem ForcingStep.swap {H : SimpleGraph V} {p q : V × V} (h : ForcingStep H p q) :
    ForcingStep H (p.2, p.1) (q.2, q.1) := by
  refine ⟨h.1.symm, h.2.1.symm, ?_⟩
  rcases h.2.2 with ⟨heq, hna⟩ | ⟨heq, hna⟩
  · exact Or.inr ⟨heq, hna⟩
  · exact Or.inl ⟨heq, hna⟩

/-- The **implication class** of an ordered pair `e : V × V` in `H`, defined as the
reflexive-transitive closure of `ForcingStep H` from `e`. -/
@[expose]
def ImplicationClass (H : SimpleGraph V) (e : V × V) : Set (V × V) :=
  {q | Relation.ReflTransGen (ForcingStep H) e q}

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.ImplicationClass`. -/
lemma implicationClass_def (H : SimpleGraph V) (e : V × V) :
    ImplicationClass H e = {q | Relation.ReflTransGen (ForcingStep H) e q} := rfl

@[simp, grind =]
lemma mem_implicationClass_iff {H : SimpleGraph V} {e q : V × V} :
    q ∈ ImplicationClass H e ↔ Relation.ReflTransGen (ForcingStep H) e q := Iff.rfl

/-- Every pair `e` belongs to its own implication class `ImplicationClass H e`. -/
lemma implicationClass_self (H : SimpleGraph V) (e : V × V) : e ∈ ImplicationClass H e :=
  Relation.ReflTransGen.refl

/-- Symmetry of membership in implication classes (`q ∈ ImplicationClass H p → p ∈ ... q`). -/
lemma mem_implicationClass_symm {H : SimpleGraph V} {p q : V × V}
    (h : q ∈ ImplicationClass H p) : p ∈ ImplicationClass H q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- Transitivity of implication-class reachability. -/
lemma mem_implicationClass_trans {H : SimpleGraph V} {p q r : V × V}
    (hpq : q ∈ ImplicationClass H p) (hqr : r ∈ ImplicationClass H q) :
    r ∈ ImplicationClass H p :=
  Relation.ReflTransGen.trans hpq hqr

/-- Every pair in `ImplicationClass H e` is an edge of `H` whenever `H.Adj e.1 e.2`. -/
lemma adj_of_mem_implicationClass {H : SimpleGraph V} {e q : V × V}
    (he : H.Adj e.1 e.2) (hq : q ∈ ImplicationClass H e) : H.Adj q.1 q.2 := by
  induction hq with
  | refl => exact he
  | tail _ hstep _ => exact hstep.2.1

/-- Bridge between Golumbic's ordered-pair direct forcing `ForcingStep` and Gallai's undirected
edge forcing `ForcingAdj`: if `ForcingStep H p q` holds on edges `p, q`, then `H.ForcingAdj`
relates their undirected edges `s(p.1, p.2)` and `s(q.1, q.2)`. -/
theorem ForcingStep.forcingAdj {H : SimpleGraph V} {p q : V × V} (h : ForcingStep H p q) :
    H.ForcingAdj ⟨s(p.1, p.2), h.1⟩ ⟨s(q.1, q.2), h.2.1⟩ := by
  rcases h with ⟨hp, hq, ⟨heq, hna⟩ | ⟨heq, hna⟩⟩
  · refine Or.inr ⟨p.2, p.1, q.2, hp.symm, heq ▸ hq, hna, Sym2.eq_swap, ?_⟩
    exact congrArg (s(·, q.2)) heq.symm
  · refine Or.inr ⟨p.1, p.2, q.1, hp, heq ▸ hq.symm, hna, rfl, ?_⟩
    exact (congrArg (s(q.1, ·)) heq.symm).trans Sym2.eq_swap

/-- Exact characterization of `ForcingAdj` via `ForcingStep`: two edges `e, f` of `H` are related
by `H.ForcingAdj` iff `e = f` or some ordered representatives `p` of `e` and `q` of `f` satisfy
`ForcingStep H p q`. -/
theorem forcingAdj_iff_exists_forcingStep {H : SimpleGraph V} {e f : H.edgeSet} :
    H.ForcingAdj e f ↔
      e = f ∨ ∃ p q : V × V,
        (e : Sym2 V) = s(p.1, p.2) ∧ (f : Sym2 V) = s(q.1, q.2) ∧ ForcingStep H p q := by
  constructor
  · intro h
    rcases h with rfl | ⟨a, b, c, hab, hbc, hac, he, hf⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨(b, a), (b, c), he.trans Sym2.eq_swap, hf,
        ⟨hab.symm, hbc, Or.inl ⟨rfl, hac⟩⟩⟩
  · rintro (rfl | ⟨p, q, he, hf, hpq⟩)
    · exact H.forcingAdj_refl e
    · have h' := hpq.forcingAdj
      have he' : (⟨s(p.1, p.2), hpq.1⟩ : H.edgeSet) = e := Subtype.ext he.symm
      have hf' : (⟨s(q.1, q.2), hpq.2.1⟩ : H.edgeSet) = f := Subtype.ext hf.symm
      rwa [he', hf'] at h'

/-- Bridge between ordered `ImplicationClass` and Gallai's undirected `SameEdgeClass`: every
pair `q ∈ ImplicationClass H e` projects to an edge in the same edge class as `s(e.1, e.2)`. -/
theorem ImplicationClass.sameEdgeClass {H : SimpleGraph V} {e q : V × V}
    (he : H.Adj e.1 e.2) (hq : q ∈ ImplicationClass H e) :
    H.SameEdgeClass ⟨s(e.1, e.2), he⟩ ⟨s(q.1, q.2), adj_of_mem_implicationClass he hq⟩ := by
  induction hq with
  | refl => exact H.sameEdgeClass_refl _
  | @tail p r _ hstep ih => exact sameEdgeClass_trans ih hstep.forcingAdj.sameEdgeClass

/-- **Orientation forcing**: every transitive orientation `F` of `H` containing `e` must contain
all of `ImplicationClass H e`. -/
theorem implicationClass_subset_orientation {H : SimpleGraph V} {F : V → V → Prop}
    (hF : IsTransitiveOrientation H F) {e : V × V} (he : F e.1 e.2) :
    ∀ q ∈ ImplicationClass H e, F q.1 q.2 := by
  intro q hq
  induction hq with
  | refl => exact he
  | tail _ hstep ih =>
    rcases (hF.adj_iff _ _).mp hstep.2.1 with hdir | hrev
    · exact hdir
    · exfalso
      rcases hstep.2.2 with ⟨heq, hna⟩ | ⟨heq, hna⟩
      · exact hna (hF.adj_of_rel (hF.trans (heq ▸ hrev) ih)).symm
      · exact hna (hF.adj_of_rel (hF.trans ih (heq ▸ hrev)))

/-- **Implication-class transitivity**: if `F` is a transitive orientation of `H` containing `e`,
then `B = ImplicationClass H e` is a transitive binary relation on `V`. -/
theorem implicationClass_trans {H : SimpleGraph V} {F : V → V → Prop}
    (hF : IsTransitiveOrientation H F) {e : V × V} (he : F e.1 e.2) :
    ∀ a b c : V, (a, b) ∈ ImplicationClass H e → (b, c) ∈ ImplicationClass H e →
      (a, c) ∈ ImplicationClass H e := by
  intro a b c hab hbc
  by_contra hnac
  let B := ImplicationClass H e
  have hFac : F a c := hF.trans (implicationClass_subset_orientation hF he _ hab)
    (implicationClass_subset_orientation hF he _ hbc)
  have hnca : (c, a) ∉ B := fun h ↦
    hF.asym hFac (implicationClass_subset_orientation hF he _ h)
  let Inv (p : V × V) : Prop :=
    p ∈ B ∧ H.Adj p.1 c ∧ (p.1, c) ∉ B ∧ (c, p.1) ∉ B ∧ (p.2, c) ∈ B
  have hInv0 : Inv (a, b) := ⟨hab, hF.adj_of_rel hFac, hnac, hnca, hbc⟩
  have hstep : ∀ {p q : V × V}, Inv p → ForcingStep H p q → Inv q := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ ⟨hpB, Huc, hnuc, hncu, hvc⟩ ⟨_, Huv', hcase⟩
    have hqB : (u', v') ∈ B :=
      mem_implicationClass_trans hpB (Relation.ReflTransGen.single ⟨‹_›, Huv', hcase⟩)
    rcases hcase with ⟨rfl, hnv⟩ | ⟨rfl, hnu⟩
    · have Hvc : H.Adj v c := hF.adj_of_rel (implicationClass_subset_orientation hF he _ hvc)
      have Hv'c : H.Adj v' c := by
        by_contra hnv'c
        exact hnuc (mem_implicationClass_trans hqB
          (Relation.ReflTransGen.single ⟨Huv', Huc, Or.inl ⟨rfl, hnv'c⟩⟩))
      refine ⟨hqB, Huc, hnuc, hncu, mem_implicationClass_trans hvc
        (Relation.ReflTransGen.single ⟨Hvc, Hv'c, Or.inr ⟨rfl, hnv⟩⟩)⟩
    · have Hvc : H.Adj v c := hF.adj_of_rel (implicationClass_subset_orientation hF he _ hvc)
      have Hu'c : H.Adj u' c := by
        by_contra hnu'c
        have hcv : (c, v) ∈ B := mem_implicationClass_trans hqB
          (Relation.ReflTransGen.single ⟨Huv', Hvc.symm, Or.inr ⟨rfl, hnu'c⟩⟩)
        exact hF.asym (implicationClass_subset_orientation hF he _ hvc)
          (implicationClass_subset_orientation hF he _ hcv)
      refine ⟨hqB, Hu'c, fun h ↦ hnuc (mem_implicationClass_trans h
        (Relation.ReflTransGen.single ⟨Hu'c, Huc, Or.inr ⟨rfl, fun h' ↦ hnu h'.symm⟩⟩)),
        fun h ↦ hncu (mem_implicationClass_trans h
          (Relation.ReflTransGen.single ⟨Hu'c.symm, Huc.symm, Or.inl ⟨rfl, fun h' ↦ hnu h'.symm⟩⟩)),
        hvc⟩
  have hbcPath : Relation.ReflTransGen (ForcingStep H) (a, b) (b, c) :=
    mem_implicationClass_trans (mem_implicationClass_symm hab) hbc
  have hInv_all : ∀ p : V × V, Relation.ReflTransGen (ForcingStep H) (a, b) p → Inv p := by
    intro p hp
    induction hp with
    | refl => exact hInv0
    | tail _ hs ih => exact hstep ih hs
  exact (hInv_all (b, c) hbcPath).2.2.1 hbc

/-- The graph obtained from `H` by removing all edges oriented in either direction by `B`. -/
@[expose]
def remGraph (H : SimpleGraph V) (B : Set (V × V)) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ (u, v) ∉ B ∧ (v, u) ∉ B
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ H.ne_of_adj h.1 rfl⟩

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.remGraph`. -/
lemma remGraph_def (H : SimpleGraph V) (B : Set (V × V)) :
    remGraph H B =
      { Adj := fun u v ↦ H.Adj u v ∧ (u, v) ∉ B ∧ (v, u) ∉ B
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ H.ne_of_adj h.1 rfl⟩ } := rfl

@[simp, grind =]
lemma remGraph_adj {H : SimpleGraph V} {B : Set (V × V)} {u v : V} :
    (remGraph H B).Adj u v ↔ H.Adj u v ∧ (u, v) ∉ B ∧ (v, u) ∉ B := Iff.rfl

/-- `remGraph H B` is a subgraph of `H`. -/
lemma remGraph_le (H : SimpleGraph V) (B : Set (V × V)) : remGraph H B ≤ H :=
  fun _ _ h ↦ h.1

/-- The vertex support of a pair set `B : Set (V × V)`: vertices appearing as an endpoint of some
pair in `B`. -/
@[expose]
def implicationVerts (B : Set (V × V)) : Set V :=
  {v | ∃ u, (v, u) ∈ B ∨ (u, v) ∈ B}

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.implicationVerts`. -/
lemma implicationVerts_def (B : Set (V × V)) :
    implicationVerts B = {v | ∃ u, (v, u) ∈ B ∨ (u, v) ∈ B} := rfl

@[grind =]
lemma mem_implicationVerts_iff {B : Set (V × V)} {v : V} :
    v ∈ implicationVerts B ↔ ∃ u, (v, u) ∈ B ∨ (u, v) ∈ B := Iff.rfl

/-- **Implication-class module property**: if `x ∉ implicationVerts (ImplicationClass H e)` is
adjacent in `H` to some `a ∈ implicationVerts (ImplicationClass H e)`, then `x` is adjacent in `H`
to every `b ∈ implicationVerts (ImplicationClass H e)`. -/
theorem implicationClass_module {H : SimpleGraph V} {e : V × V} (he : H.Adj e.1 e.2)
    {x a b : V} (hx : x ∉ implicationVerts (ImplicationClass H e))
    (ha : a ∈ implicationVerts (ImplicationClass H e)) (hxa : H.Adj x a)
    (hb : b ∈ implicationVerts (ImplicationClass H e)) : H.Adj x b := by
  let B := ImplicationClass H e
  have hboth : ∀ {p : V × V}, p ∈ B → H.Adj x p.1 ∨ H.Adj x p.2 →
      H.Adj x p.1 ∧ H.Adj x p.2 := by
    intro p hp hor
    have hpAdj := adj_of_mem_implicationClass he hp
    rcases hor with h1 | h2
    · refine ⟨h1, ?_⟩
      by_contra h2
      exact hx ⟨p.1, Or.inr (mem_implicationClass_trans hp
        (Relation.ReflTransGen.single ⟨hpAdj, h1.symm, Or.inl ⟨rfl, fun hadj ↦ h2 hadj.symm⟩⟩))⟩
    · refine ⟨?_, h2⟩
      by_contra h1
      exact hx ⟨p.2, Or.inl (mem_implicationClass_trans hp
        (Relation.ReflTransGen.single ⟨hpAdj, h2, Or.inr ⟨rfl, fun hadj ↦ h1 hadj.symm⟩⟩))⟩
  have hstep : ∀ {p q : V × V}, p ∈ B → ForcingStep H p q →
      (H.Adj x p.1 ∧ H.Adj x p.2) → (H.Adj x q.1 ∧ H.Adj x q.2) := by
    intro p q hp hs hpAdj
    have hqB : q ∈ B := mem_implicationClass_trans hp (Relation.ReflTransGen.single hs)
    rcases hs.2.2 with ⟨heq, _⟩ | ⟨heq, _⟩
    · exact hboth hqB (Or.inl (heq ▸ hpAdj.1))
    · exact hboth hqB (Or.inr (heq ▸ hpAdj.2))
  have hpath : ∀ {p q : V × V}, p ∈ B → Relation.ReflTransGen (ForcingStep H) p q →
      (H.Adj x p.1 ∧ H.Adj x p.2) → (H.Adj x q.1 ∧ H.Adj x q.2) := by
    intro p q hp hpq hpAdj
    induction hpq with
    | refl => exact hpAdj
    | tail _ hs ih =>
      exact hstep (mem_implicationClass_trans hp ‹_›) hs ih
  obtain ⟨u, hau | hua⟩ := ha
  · have hPpa : H.Adj x a ∧ H.Adj x u := hboth hau (Or.inl hxa)
    have hPe : H.Adj x e.1 ∧ H.Adj x e.2 := hpath hau (mem_implicationClass_symm hau) hPpa
    obtain ⟨v, hbv | hvb⟩ := hb
    · exact (hpath (implicationClass_self H e) hbv hPe).1
    · exact (hpath (implicationClass_self H e) hvb hPe).2
  · have hPpa : H.Adj x u ∧ H.Adj x a := hboth hua (Or.inr hxa)
    have hPe : H.Adj x e.1 ∧ H.Adj x e.2 := hpath hua (mem_implicationClass_symm hua) hPpa
    obtain ⟨v, hbv | hvb⟩ := hb
    · exact (hpath (implicationClass_self H e) hbv hPe).1
    · exact (hpath (implicationClass_self H e) hvb hPe).2

/-- **Common-neighbor exclusion**: if a vertex `y` is adjacent in `remGraph H B` to both endpoints
of an edge in `B = ImplicationClass H e`, then `y ∉ implicationVerts B`. -/
theorem not_mem_implicationVerts_of_remGraph_adj {H : SimpleGraph V} {e : V × V}
    {x y z : V} (hxz : (x, z) ∈ ImplicationClass H e ∨ (z, x) ∈ ImplicationClass H e)
    (hyx : (remGraph H (ImplicationClass H e)).Adj y x)
    (hyz : (remGraph H (ImplicationClass H e)).Adj y z) :
    y ∉ implicationVerts (ImplicationClass H e) := by
  let B := ImplicationClass H e
  let P (p : V × V) : Prop := (remGraph H B).Adj y p.1 ∧ (remGraph H B).Adj y p.2
  have hstep : ∀ {p q : V × V}, p ∈ B → ForcingStep H p q → P p → P q := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ hpB hs ⟨hyu, hyv⟩
    have hqB : (u', v') ∈ B := mem_implicationClass_trans hpB (Relation.ReflTransGen.single hs)
    rcases hs with ⟨_, Huv', hcase⟩
    rcases hcase with ⟨rfl, hnv⟩ | ⟨rfl, hnu⟩
    · have Hyv' : H.Adj y v' := by
        by_contra hnv'
        have hstep1 : ForcingStep H (u, v') (u, y) :=
          ⟨Huv', hyu.1.symm, Or.inl ⟨rfl, fun h ↦ hnv' h.symm⟩⟩
        exact hyu.2.2 (mem_implicationClass_trans hqB (Relation.ReflTransGen.single hstep1))
      refine ⟨hyu, Hyv', fun hy ↦ hyv.2.1 ?_, fun hy ↦ hyv.2.2 ?_⟩
      · exact mem_implicationClass_trans hy
          (Relation.ReflTransGen.single ⟨Hyv', hyv.1, Or.inl ⟨rfl, fun h ↦ hnv h.symm⟩⟩)
      · exact mem_implicationClass_trans hy
          (Relation.ReflTransGen.single ⟨Hyv'.symm, hyv.1.symm, Or.inr ⟨rfl, fun h ↦ hnv h.symm⟩⟩)
    · have Hyu' : H.Adj y u' := by
        by_contra hnu'
        have hstep1 : ForcingStep H (u', v) (y, v) :=
          ⟨Huv', hyv.1, Or.inr ⟨rfl, fun h ↦ hnu' h.symm⟩⟩
        exact hyv.2.1 (mem_implicationClass_trans hqB (Relation.ReflTransGen.single hstep1))
      refine ⟨⟨Hyu', fun hy ↦ hyu.2.1 ?_, fun hy ↦ hyu.2.2 ?_⟩, hyv⟩
      · exact mem_implicationClass_trans hy
          (Relation.ReflTransGen.single ⟨Hyu', hyu.1, Or.inl ⟨rfl, fun h ↦ hnu h.symm⟩⟩)
      · exact mem_implicationClass_trans hy
          (Relation.ReflTransGen.single ⟨Hyu'.symm, hyu.1.symm, Or.inr ⟨rfl, fun h ↦ hnu h.symm⟩⟩)
  have hpath : ∀ {p q : V × V}, p ∈ B → Relation.ReflTransGen (ForcingStep H) p q → P p → P q := by
    intro p q hp hpq hPp
    induction hpq with
    | refl => exact hPp
    | tail _ hs ih => exact hstep (mem_implicationClass_trans hp ‹_›) hs ih
  have hPe : P e := by
    rcases hxz with h | h
    · exact hpath h (mem_implicationClass_symm h) ⟨hyx, hyz⟩
    · exact hpath h (mem_implicationClass_symm h) ⟨hyz, hyx⟩
  rintro ⟨w, hyw | hwy⟩
  · exact (remGraph H B).ne_of_adj (hpath (implicationClass_self H e) hyw hPe).1 rfl
  · exact (remGraph H B).ne_of_adj (hpath (implicationClass_self H e) hwy hPe).2 rfl

/-- **Golumbic's removal theorem**: if `F` is a transitive orientation of `H` containing `e`, then
`remGraph H (ImplicationClass H e)` remains a comparability graph, witnessed by reorienting edges
between `implicationVerts (ImplicationClass H e)` and its complement to agree with `e.1`. -/
theorem isComparabilityGraph_remGraph {H : SimpleGraph V} {F : V → V → Prop}
    (hF : IsTransitiveOrientation H F) {e : V × V} (he : F e.1 e.2) :
    (remGraph H (ImplicationClass H e)).IsComparabilityGraph := by
  classical
  let B := ImplicationClass H e
  let VB := implicationVerts B
  let v₀ : V := e.1
  have hv₀ : v₀ ∈ VB := ⟨e.2, Or.inl (implicationClass_self H e)⟩
  have heAdj : H.Adj e.1 e.2 := hF.adj_of_rel he
  let F₂ (u v : V) : Prop :=
    (remGraph H B).Adj u v ∧
      if u ∈ VB then (if v ∈ VB then F u v else F v₀ v)
      else (if v ∈ VB then F u v₀ else F u v)
  have hnotB_of_notVB : ∀ {u v : V}, (u ∉ VB ∨ v ∉ VB) → (u, v) ∉ B ∧ (v, u) ∉ B := by
    intro u v hor
    rcases hor with hu | hv
    · exact ⟨fun h ↦ hu ⟨v, Or.inl h⟩, fun h ↦ hu ⟨v, Or.inr h⟩⟩
    · exact ⟨fun h ↦ hv ⟨u, Or.inr h⟩, fun h ↦ hv ⟨u, Or.inl h⟩⟩
  refine isComparabilityGraph_iff_exists_isTransitiveOrientation.mpr ⟨F₂, ?_, ?_, ?_⟩
  · rintro u v ⟨_, h1⟩ ⟨_, h2⟩
    by_cases hu : u ∈ VB <;> by_cases hv : v ∈ VB <;> simp only [hu, hv, ↓reduceIte] at h1 h2
    · exact hF.asym h1 h2
    · exact hF.asym h1 h2
    · exact hF.asym h1 h2
    · exact hF.asym h1 h2
  · rintro x y z ⟨hxy, h1⟩ ⟨hyz, h2⟩
    dsimp only [F₂] at h1 h2 ⊢
    by_cases hx : x ∈ VB <;> by_cases hy : y ∈ VB <;> by_cases hz : z ∈ VB <;>
      simp only [hx, hy, hz, ↓reduceIte] at h1 h2 ⊢
    · have hFxz : F x z := hF.trans h1 h2
      refine ⟨⟨hF.adj_of_rel hFxz, ?_, fun hzx ↦ hF.asym hFxz
        (implicationClass_subset_orientation hF he _ hzx)⟩, hFxz⟩
      intro hxz
      exact not_mem_implicationVerts_of_remGraph_adj (Or.inl hxz) hxy.symm hyz hy
    · have Hxz : H.Adj x z := (implicationClass_module heAdj hz hy hyz.1.symm hx).symm
      exact ⟨⟨Hxz, hnotB_of_notVB (Or.inr hz)⟩, h2⟩
    · exact (hF.asym h1 h2).elim
    · have hFv₀z : F v₀ z := hF.trans h1 h2
      have Hxz : H.Adj x z :=
        (implicationClass_module heAdj hz hv₀ (hF.adj_of_rel hFv₀z).symm hx).symm
      exact ⟨⟨Hxz, hnotB_of_notVB (Or.inr hz)⟩, hFv₀z⟩
    · have Hxz : H.Adj x z := implicationClass_module heAdj hx hy hxy.1 hz
      exact ⟨⟨Hxz, hnotB_of_notVB (Or.inl hx)⟩, h1⟩
    · have hFxz : F x z := hF.trans h1 h2
      exact ⟨⟨hF.adj_of_rel hFxz, hnotB_of_notVB (Or.inl hx)⟩, hFxz⟩
    · have hFxv₀ : F x v₀ := hF.trans h1 h2
      have Hxz : H.Adj x z := implicationClass_module heAdj hx hv₀ (hF.adj_of_rel hFxv₀) hz
      exact ⟨⟨Hxz, hnotB_of_notVB (Or.inl hx)⟩, hFxv₀⟩
    · have hFxz : F x z := hF.trans h1 h2
      exact ⟨⟨hF.adj_of_rel hFxz, hnotB_of_notVB (Or.inl hx)⟩, hFxz⟩
  · intro u v
    refine ⟨fun huv ↦ ?_, fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1.symm)⟩
    by_cases hu : u ∈ VB <;> by_cases hv : v ∈ VB
    · rcases (hF.adj_iff u v).mp huv.1 with hFuv | hFvu
      · exact Or.inl ⟨huv, by simp [hu, hv, hFuv]⟩
      · exact Or.inr ⟨huv.symm, by simp [hu, hv, hFvu]⟩
    · have Hv₀v : H.Adj v₀ v := (implicationClass_module heAdj hv hu huv.1.symm hv₀).symm
      rcases (hF.adj_iff v₀ v).mp Hv₀v with hFv₀v | hFvv₀
      · exact Or.inl ⟨huv, by simp [hu, hv, hFv₀v]⟩
      · exact Or.inr ⟨huv.symm, by simp [hu, hv, hFvv₀]⟩
    · have Huv₀ : H.Adj u v₀ := implicationClass_module heAdj hu hv huv.1 hv₀
      rcases (hF.adj_iff u v₀).mp Huv₀ with hFuv₀ | hFv₀u
      · exact Or.inl ⟨huv, by simp [hu, hv, hFuv₀]⟩
      · exact Or.inr ⟨huv.symm, by simp [hu, hv, hFv₀u]⟩
    · rcases (hF.adj_iff u v).mp huv.1 with hFuv | hFvu
      · exact Or.inl ⟨huv, by simp [hu, hv, hFuv]⟩
      · exact Or.inr ⟨huv.symm, by simp [hu, hv, hFvu]⟩

/-- **Greedy extension theorem**: if `F` is a transitive orientation of `H` containing `e` and
`F₂` is any transitive orientation of `remGraph H (ImplicationClass H e)`, then
`fun u v ↦ F₂ u v ∨ (u, v) ∈ ImplicationClass H e` is a transitive orientation of `H`. -/
theorem isTransitiveOrientation_union_implicationClass {H : SimpleGraph V}
    {F F₂ : V → V → Prop} (hF : IsTransitiveOrientation H F) {e : V × V} (he : F e.1 e.2)
    (hF₂ : IsTransitiveOrientation (remGraph H (ImplicationClass H e)) F₂) :
    IsTransitiveOrientation H (fun u v ↦ F₂ u v ∨ (u, v) ∈ ImplicationClass H e) := by
  let B := ImplicationClass H e
  have heAdj : H.Adj e.1 e.2 := hF.adj_of_rel he
  refine ⟨?_, ?_, ?_⟩
  · rintro u v (h2 | hB) (h2' | hB')
    · exact hF₂.asym h2 h2'
    · exact (hF₂.adj_of_rel h2).2.2 hB'
    · exact (hF₂.adj_of_rel h2').2.2 hB
    · exact hF.asym (implicationClass_subset_orientation hF he _ hB)
        (implicationClass_subset_orientation hF he _ hB')
  · rintro x y z (h2xy | hBxy) (h2yz | hByz)
    · exact Or.inl (hF₂.trans h2xy h2yz)
    · have Hxy := hF₂.adj_of_rel h2xy
      have Hyz := adj_of_mem_implicationClass heAdj hByz
      have Hxz : H.Adj x z := by
        by_contra hnxz
        exact Hxy.2.2 (mem_implicationClass_trans hByz
          (Relation.ReflTransGen.single ⟨Hyz, Hxy.1.symm, Or.inl ⟨rfl, fun h ↦ hnxz h.symm⟩⟩))
      by_cases hxzB : (x, z) ∈ B
      · exact Or.inr hxzB
      · have hzxB : (z, x) ∉ B := fun hzx ↦
          Hxy.2.2 (implicationClass_trans hF he _ _ _ hByz hzx)
        rcases (hF₂.adj_iff x z).mp ⟨Hxz, hxzB, hzxB⟩ with h2xz | h2zx
        · exact Or.inl h2xz
        · exact absurd (hF₂.trans h2zx h2xy) (fun h ↦ (hF₂.adj_of_rel h).2.2 hByz)
    · have Hyz := hF₂.adj_of_rel h2yz
      have Hxy := adj_of_mem_implicationClass heAdj hBxy
      have Hxz : H.Adj x z := by
        by_contra hnxz
        exact Hyz.2.2 (mem_implicationClass_trans hBxy
          (Relation.ReflTransGen.single ⟨Hxy, Hyz.1.symm, Or.inr ⟨rfl, hnxz⟩⟩))
      by_cases hxzB : (x, z) ∈ B
      · exact Or.inr hxzB
      · have hzxB : (z, x) ∉ B := fun hzx ↦
          Hyz.2.2 (implicationClass_trans hF he _ _ _ hzx hBxy)
        rcases (hF₂.adj_iff x z).mp ⟨Hxz, hxzB, hzxB⟩ with h2xz | h2zx
        · exact Or.inl h2xz
        · exact absurd (hF₂.trans h2yz h2zx) (fun h ↦ (hF₂.adj_of_rel h).2.2 hBxy)
    · exact Or.inr (implicationClass_trans hF he x y z hBxy hByz)
  · intro u v
    refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
    · by_cases huvB : (u, v) ∈ B
      · exact Or.inl (Or.inr huvB)
      · by_cases hvuB : (v, u) ∈ B
        · exact Or.inr (Or.inr hvuB)
        · rcases (hF₂.adj_iff u v).mp ⟨huv, huvB, hvuB⟩ with h2uv | h2vu
          · exact Or.inl (Or.inl h2uv)
          · exact Or.inr (Or.inl h2vu)
    · rcases h with (h2 | hB) | (h2 | hB)
      · exact (hF₂.adj_of_rel h2).1
      · exact adj_of_mem_implicationClass heAdj hB
      · exact (hF₂.adj_of_rel h2).1.symm
      · exact (adj_of_mem_implicationClass heAdj hB).symm

end ImplicationClasses

/-! ### Section 3: Interval Orders and Fishburn's Canonical Reconstruction -/

section IntervalOrdersAndFishburn

/-- A binary relation `F : V → V → Prop` is an **interval order** if it is asymmetric, transitive,
and has nested predecessor sets: for all `x, y : V`, either `{z | F z x} ⊆ {z | F z y}` or
`{z | F z y} ⊆ {z | F z x}`. -/
@[expose]
def IsIntervalOrder {V : Type*} (F : V → V → Prop) : Prop :=
  (∀ u v, F u v → ¬ F v u) ∧
    (∀ u v w, F u v → F v w → F u w) ∧
    (∀ x y, (∀ z, F z x → F z y) ∨ (∀ z, F z y → F z x))

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.IsIntervalOrder`. -/
lemma isIntervalOrder_def {V : Type*} (F : V → V → Prop) :
    IsIntervalOrder F =
      ((∀ u v, F u v → ¬ F v u) ∧
        (∀ u v w, F u v → F v w → F u w) ∧
        (∀ x y, (∀ z, F z x → F z y) ∨ (∀ z, F z y → F z x))) := rfl

@[grind =]
lemma isIntervalOrder_iff {V : Type*} {F : V → V → Prop} :
    IsIntervalOrder F ↔
      (∀ u v, F u v → ¬ F v u) ∧
        (∀ u v w, F u v → F v w → F u w) ∧
        (∀ x y, (∀ z, F z x → F z y) ∨ (∀ z, F z y → F z x)) := Iff.rfl

/-- Bridge from a `PartialOrder` to `PaperLib.Combinatorics.IntervalGraph.IsIntervalOrder`: on any
partial order `V`, `(· < ·)` satisfies `PaperLib.Combinatorics.IntervalGraph.IsIntervalOrder` if
and only if `V` is `(2 + 2)`-free (`PaperLib.Order.IsTwoPlusTwoFree`). -/
theorem isIntervalOrder_lt_iff_isTwoPlusTwoFree (V : Type*) [PartialOrder V] :
    IsIntervalOrder (V := V) (· < ·) ↔ PaperLib.Order.IsTwoPlusTwoFree V := by
  rw [isIntervalOrder_iff, PaperLib.Order.isTwoPlusTwoFree_iff_strictDownSet_chain]
  simp only [Set.subset_def, PaperLib.Order.mem_strictDownSet]
  exact ⟨fun h x y ↦ h.2.2 x y, fun h ↦ ⟨fun _ _ ↦ lt_asymm, fun _ _ _ ↦ lt_trans, h⟩⟩

/-- Bridge from `PaperLib.Combinatorics.IntervalGraph.IsIntervalOrder` on a finite partial order
`V` to Fishburn's canonical `PaperLib.Order.IsIntervalOrder V`: `(· < ·)` is a relational interval
order if and only if `V` is an interval order in the sense of `PaperLib.Order.IsIntervalOrder`. -/
theorem isIntervalOrder_lt_iff_order_isIntervalOrder (V : Type*) [Finite V] [PartialOrder V] :
    IsIntervalOrder (V := V) (· < ·) ↔ PaperLib.Order.IsIntervalOrder V :=
  (isIntervalOrder_lt_iff_isTwoPlusTwoFree V).trans
    PaperLib.Order.isIntervalOrder_iff_isTwoPlusTwoFree.symm

/-- Bridge from a transitive orientation `F` of `G` (inducing `TransitiveOrientation.toPartialOrder`
via `isTransitiveOrientation_iff_digraph`) to `PaperLib.Order.IsTwoPlusTwoFree` on that partial
order. -/
theorem isIntervalOrder_iff_toPartialOrder_isTwoPlusTwoFree {V : Type*} {G : SimpleGraph V}
    {F : V → V → Prop} (hF : IsTransitiveOrientation G F) :
    let ρ : G.TransitiveOrientation :=
      (TransitiveOrientation.equivSubtype G).symm ⟨⟨F⟩, isTransitiveOrientation_iff_digraph.mp hF⟩
    IsIntervalOrder F ↔ @PaperLib.Order.IsTwoPlusTwoFree V ρ.toPartialOrder := by
  intro ρ
  let _ : PartialOrder V := ρ.toPartialOrder
  have hlt : ∀ u v : V, u < v ↔ F u v := by
    intro u v
    rw [lt_iff_le_not_ge]
    change (u = v ∨ F u v) ∧ ¬ (v = u ∨ F v u) ↔ F u v
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left fun heq ↦ h2 (Or.inl heq.symm),
      fun huv ↦ ⟨Or.inr huv, fun h ↦ h.elim (fun heq ↦ hF.ne_of_rel huv heq.symm)
        (hF.asym huv)⟩⟩
  rw [← isIntervalOrder_lt_iff_isTwoPlusTwoFree V]
  refine ⟨fun ⟨_, _, hnest⟩ ↦ ⟨fun _ _ ↦ lt_asymm, fun _ _ _ ↦ lt_trans, fun x y ↦ ?_⟩,
    fun ⟨_, _, hnest⟩ ↦ ⟨hF.1, hF.2.1, fun x y ↦ ?_⟩⟩
  · rcases hnest x y with hxy | hyx
    · exact Or.inl fun z hz ↦ (hlt z y).mpr (hxy z ((hlt z x).mp hz))
    · exact Or.inr fun z hz ↦ (hlt z x).mpr (hyx z ((hlt z y).mp hz))
  · rcases hnest x y with hxy | hyx
    · exact Or.inl fun z hz ↦ (hlt z y).mp (hxy z ((hlt z x).mpr hz))
    · exact Or.inr fun z hz ↦ (hlt z x).mp (hyx z ((hlt z y).mpr hz))

/-- Bridge from `PaperLib.Combinatorics.IntervalGraph.IsIntervalOrder F` on a finite transitive
orientation `F` of `G` to Fishburn's canonical `PaperLib.Order.IsIntervalOrder` on
`ρ.toPartialOrder`. -/
theorem isIntervalOrder_iff_toPartialOrder_order_isIntervalOrder {V : Type*} [Finite V]
    {G : SimpleGraph V} {F : V → V → Prop} (hF : IsTransitiveOrientation G F) :
    let ρ : G.TransitiveOrientation :=
      (TransitiveOrientation.equivSubtype G).symm ⟨⟨F⟩, isTransitiveOrientation_iff_digraph.mp hF⟩
    IsIntervalOrder F ↔ @PaperLib.Order.IsIntervalOrder V ρ.toPartialOrder := by
  intro ρ
  let _ : PartialOrder V := ρ.toPartialOrder
  exact (isIntervalOrder_iff_toPartialOrder_isTwoPlusTwoFree hF).trans
    (@PaperLib.Order.isIntervalOrder_iff_isTwoPlusTwoFree V _ ρ.toPartialOrder).symm

/-- Characterization of induced `4`-cycles (`cycleGraph 4 ↪g G`) via `4`-tuples with distinct
diagonals. -/
theorem nonempty_cycleGraph_four_embedding_iff {V : Type*} (G : SimpleGraph V) :
    Nonempty (cycleGraph 4 ↪g G) ↔
      ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f 0, f 1, f 2, f 3, f.injective.ne (by decide), f.injective.ne (by decide),
      f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
      f.map_adj_iff.mpr (by decide), f.map_adj_iff.mpr (by decide),
      mt f.map_adj_iff.mp (by decide), mt f.map_adj_iff.mp (by decide)⟩
  · rintro ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda, hnac, hnbd⟩
    let f : Fin 4 → V := fun i ↦
      if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f, ↓reduceIte] at hij
      all_goals
        first
        | rfl
        | exact (G.ne_of_adj hab hij).elim
        | exact (hac hij).elim
        | exact (G.ne_of_adj hda hij.symm).elim
        | exact (G.ne_of_adj hab hij.symm).elim
        | exact (G.ne_of_adj hbc hij).elim
        | exact (hbd hij).elim
        | exact (hac hij.symm).elim
        | exact (G.ne_of_adj hbc hij.symm).elim
        | exact (G.ne_of_adj hcd hij).elim
        | exact (G.ne_of_adj hda hij).elim
        | exact (hbd hij.symm).elim
        | exact (G.ne_of_adj hcd hij.symm).elim
    refine ⟨⟨⟨f, hinj⟩, fun {i j} ↦ ?_⟩⟩
    have hc01 : (cycleGraph 4).Adj 0 1 := by decide
    have hc12 : (cycleGraph 4).Adj 1 2 := by decide
    have hc23 : (cycleGraph 4).Adj 2 3 := by decide
    have hc30 : (cycleGraph 4).Adj 3 0 := by decide
    have hn02 : ¬ (cycleGraph 4).Adj 0 2 := by decide
    have hn20 : ¬ (cycleGraph 4).Adj 2 0 := by decide
    have hn13 : ¬ (cycleGraph 4).Adj 1 3 := by decide
    have hn31 : ¬ (cycleGraph 4).Adj 3 1 := by decide
    have hnca : ¬ G.Adj c a := fun h ↦ hnac h.symm
    have hndb : ¬ G.Adj d b := fun h ↦ hnbd h.symm
    fin_cases i <;> fin_cases j <;>
      simp [f, hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm, hda, hda.symm,
        hnac, hnca, hnbd, hndb, hc01, hc01.symm, hc12, hc12.symm, hc23, hc23.symm,
        hc30, hc30.symm, hn02, hn20, hn13, hn31]

/-- **Interval-order characterization**: if `G` has no induced `4`-cycle and `F` is a transitive
orientation of `Gᶜ`, then `F` is an interval order. -/
theorem isIntervalOrder_of_compl_isTransitiveOrientation_of_not_c4 {V : Type*}
    {G : SimpleGraph V} {F : V → V → Prop}
    (hC4 : ¬ Nonempty (cycleGraph 4 ↪g G)) (hF : IsTransitiveOrientation Gᶜ F) :
    IsIntervalOrder F := by
  refine ⟨hF.1, hF.2.1, fun x y ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨a, hax, hnay⟩, ⟨c, hcy, hncx⟩⟩
  have hG_of : ∀ {u v : V}, u ≠ v → ¬ F u v → ¬ F v u → G.Adj u v := by
    intro u v hne h1 h2
    by_contra hna
    rcases (hF.adj_iff u v).mp ⟨hne, hna⟩ with h | h
    · exact h1 h
    · exact h2 h
  have Hax : ¬ G.Adj a x := (hF.adj_of_rel hax).2
  have Hcy : ¬ G.Adj c y := (hF.adj_of_rel hcy).2
  have hay_ne : a ≠ y := fun h ↦ hncx (hF.trans hcy (h ▸ hax))
  have hya : ¬ F y a := fun h ↦ hncx (hF.trans (hF.trans hcy h) hax)
  have Hay : G.Adj a y := hG_of hay_ne hnay hya
  have hcx_ne : c ≠ x := fun h ↦ hnay (hF.trans hax (h ▸ hcy))
  have hxc : ¬ F x c := fun h ↦ hnay (hF.trans (hF.trans hax h) hcy)
  have Hcx : G.Adj c x := hG_of hcx_ne hncx hxc
  have hac_ne : a ≠ c := fun h ↦ hncx (h ▸ hax)
  have hac : ¬ F a c := fun h ↦ hnay (hF.trans h hcy)
  have hca : ¬ F c a := fun h ↦ hncx (hF.trans h hax)
  have Hac : G.Adj a c := hG_of hac_ne hac hca
  have hxy_ne : x ≠ y := fun h ↦ hnay (h ▸ hax)
  have hxy : ¬ F x y := fun h ↦ hnay (hF.trans hax h)
  have hyx : ¬ F y x := fun h ↦ hncx (hF.trans hcy h)
  have Hxy : G.Adj x y := hG_of hxy_ne hxy hyx
  exact hC4 ((nonempty_cycleGraph_four_embedding_iff G).mpr
    ⟨a, y, x, c, hF.ne_of_rel hax, (hF.ne_of_rel hcy).symm,
      Hay, Hxy.symm, Hcx.symm, Hac.symm, Hax, fun h ↦ Hcy h.symm⟩)

/-- Canonical Fishburn left endpoint of `x : Fin n` relative to `F : Fin n → Fin n → Bool`: the
number of predecessors `z` with `F z x = true`. -/
@[expose]
def fishburnLeft {n : ℕ} (F : Fin n → Fin n → Bool) (x : Fin n) : ℕ :=
  ((List.range n).filter (fun z ↦ if hz : z < n then F ⟨z, hz⟩ x else false)).length

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.fishburnLeft`. -/
lemma fishburnLeft_def {n : ℕ} (F : Fin n → Fin n → Bool) (x : Fin n) :
    fishburnLeft F x =
      ((List.range n).filter (fun z ↦ if hz : z < n then F ⟨z, hz⟩ x else false)).length := rfl

/-- `fishburnLeft F x` equals the `Finset.card` of predecessors of `x`. -/
theorem fishburnLeft_eq_card {n : ℕ} (F : Fin n → Fin n → Bool) (x : Fin n) :
    fishburnLeft F x = ((Finset.univ : Finset (Fin n)).filter fun z ↦ F z x = true).card := by
  have hlen : ((List.finRange n).filter fun z ↦ F z x).length =
      ((Finset.univ : Finset (Fin n)).filter fun z ↦ F z x = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext z; simp
  rw [← hlen, fishburnLeft_def]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.isLt]

/-- Canonical Fishburn right endpoint of `x : Fin n` relative to `F : Fin n → Fin n → Bool`: the
number of `t ∈ {0, ..., n}` strictly below `fishburnLeft F y` for all successors `y` (`F x y`). -/
@[expose]
def fishburnRight {n : ℕ} (F : Fin n → Fin n → Bool) (x : Fin n) : ℕ :=
  ((List.range (n + 1)).filter (fun t ↦
    (List.range n).all (fun y ↦
      if hy : y < n then !F x ⟨y, hy⟩ || decide (t < fishburnLeft F ⟨y, hy⟩) else true))).length

/-- Definitional unfolding of `PaperLib.Combinatorics.IntervalGraph.fishburnRight`. -/
lemma fishburnRight_def {n : ℕ} (F : Fin n → Fin n → Bool) (x : Fin n) :
    fishburnRight F x =
      ((List.range (n + 1)).filter (fun t ↦
        (List.range n).all (fun y ↦
          if hy : y < n then !F x ⟨y, hy⟩ || decide (t < fishburnLeft F ⟨y, hy⟩)
          else true))).length := rfl

private lemma lt_length_filter_range_of_antitone (P : ℕ → Bool)
    (hP : ∀ {a b : ℕ}, a ≤ b → P b = true → P a = true) :
    ∀ (m t : ℕ), t < ((List.range m).filter P).length ↔ t < m ∧ P t = true := by
  intro m
  induction m with
  | zero => intro t; simp
  | succ m ih =>
    intro t
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    by_cases hPm : P m = true
    · have hall : ∀ a ∈ List.range m, P a = true := fun a ha ↦
        hP (Nat.le_of_lt (List.mem_range.mp ha)) hPm
      simp only [hPm, ↓reduceIte, List.filter_eq_self.mpr hall, List.length_range,
        List.length_singleton]
      exact ⟨fun ht ↦ ⟨ht, hP (Nat.le_of_lt_succ ht) hPm⟩, fun h ↦ h.1⟩
    · rw [Bool.not_eq_true] at hPm
      simp only [hPm, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero, ih t]
      refine ⟨fun ⟨ht, hPt⟩ ↦ ⟨Nat.lt_succ_of_lt ht, hPt⟩, fun ⟨ht, hPt⟩ ↦ ⟨?_, hPt⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
      · exact h
      · exact absurd (hPm.symm.trans hPt) Bool.false_ne_true

private lemma fishburnLeft_lt_n {n : ℕ} {F : Fin n → Fin n → Bool}
    (hIrrefl : ∀ u : Fin n, F u u = false) (x : Fin n) : fishburnLeft F x < n := by
  rw [fishburnLeft_eq_card]
  have hsub : (Finset.univ : Finset (Fin n)).filter (fun z ↦ F z x = true) ⊂ Finset.univ := by
    refine Finset.ssubset_univ_iff.mpr fun h ↦ ?_
    have hx : x ∈ (Finset.univ : Finset (Fin n)).filter (fun z ↦ F z x = true) := by simp [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Bool.false_ne_true ((hIrrefl x).symm.trans hx)
  simpa using Finset.card_lt_card hsub

private lemma lt_fishburnRight_iff {n : ℕ} (F : Fin n → Fin n → Bool) (x : Fin n) (t : ℕ) :
    t < fishburnRight F x ↔
      t ≤ n ∧ ∀ y : Fin n, F x y = true → t < fishburnLeft F y := by
  let P : ℕ → Bool := fun t ↦ (List.range n).all (fun y ↦
    if hy : y < n then !F x ⟨y, hy⟩ || decide (t < fishburnLeft F ⟨y, hy⟩) else true)
  have hP : ∀ {a b : ℕ}, a ≤ b → P b = true → P a = true := by
    intro a b hab hb
    simp only [P, List.all_eq_true, List.mem_range] at hb ⊢
    intro y hy
    have hby := hb y hy
    simp only [hy, ↓reduceDIte, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hby ⊢
    rcases hby with hF | hlt
    · exact Or.inl hF
    · exact Or.inr (lt_of_le_of_lt hab hlt)
  rw [fishburnRight_def, lt_length_filter_range_of_antitone P hP (n + 1) t, Nat.lt_succ_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [P, List.all_eq_true, List.mem_range]
  constructor
  · intro h y hxy
    have hy := h y.val y.isLt
    simp only [y.isLt, ↓reduceDIte, Fin.eta, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hy
    exact hy.resolve_left (fun hf ↦ Bool.false_ne_true (hf.symm.trans hxy))
  · intro h y hy
    simp only [hy, ↓reduceDIte, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    by_cases hxy : F x ⟨y, hy⟩ = true
    · exact Or.inr (h ⟨y, hy⟩ hxy)
    · exact Or.inl (Bool.eq_false_iff.mpr hxy)

/-- **Interval non-emptiness and upper bound**: for any finite interval order `F`, every vertex
`x` satisfies `fishburnLeft F x < fishburnRight F x` and `fishburnRight F x ≤ n + 1`. -/
theorem fishburn_lt_right {n : ℕ} {F : Fin n → Fin n → Bool}
    (hIO : IsIntervalOrder (fun u v ↦ F u v = true)) (x : Fin n) :
    fishburnLeft F x < fishburnRight F x ∧ fishburnRight F x ≤ n + 1 := by
  have hirr : ∀ u : Fin n, F u u = false := fun u ↦
    Bool.eq_false_iff.mpr fun h ↦ hIO.1 u u h h
  refine ⟨(lt_fishburnRight_iff F x (fishburnLeft F x)).mpr ⟨(fishburnLeft_lt_n hirr x).le,
      fun y hxy ↦ ?_⟩, ?_⟩
  · rw [fishburnLeft_eq_card, fishburnLeft_eq_card]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hIO.2.1 z x y hz hxy
    · intro heq
      have hx : x ∈ (Finset.univ : Finset (Fin n)).filter (fun z ↦ F z y = true) := by
        simp [hxy]
      rw [← heq] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hIO.1 x x hx hx
  · rw [fishburnRight_def]
    exact (List.length_filter_le _ _).trans (by simp)

/-- **Fishburn's interval reconstruction theorem**: if `F` is an interval order forming a
transitive orientation of `Gᶜ`, then `{[fishburnLeft F x, fishburnRight F x)}` is an exact
interval representation of `G`. -/
theorem fishburn_adj_iff {n : ℕ} {G : SimpleGraph (Fin n)} {F : Fin n → Fin n → Bool}
    (hIO : IsIntervalOrder (fun u v ↦ F u v = true))
    (hF : IsTransitiveOrientation Gᶜ (fun u v ↦ F u v = true)) (x y : Fin n) :
    G.Adj x y ↔
      x ≠ y ∧ fishburnLeft F x < fishburnRight F y ∧
        fishburnLeft F y < fishburnRight F x := by
  have hirr : ∀ u : Fin n, F u u = false := fun u ↦
    Bool.eq_false_iff.mpr fun h ↦ hIO.1 u u h h
  have hfalse_iff : ∀ a b : Fin n, F a b = false ↔ fishburnLeft F b < fishburnRight F a := by
    intro a b
    rw [lt_fishburnRight_iff]
    constructor
    · intro hab
      refine ⟨(fishburnLeft_lt_n hirr b).le, fun w haw ↦ ?_⟩
      have hsub : ∀ z : Fin n, F z b = true → F z w = true := by
        rcases hIO.2.2 b w with h | h
        · exact h
        · exfalso; exact Bool.false_ne_true (hab.symm.trans (h a haw))
      rw [fishburnLeft_eq_card, fishburnLeft_eq_card]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hsub z hz
      · intro heq
        have ha : a ∈ (Finset.univ : Finset (Fin n)).filter (fun z ↦ F z w = true) := by
          simp [haw]
        rw [← heq] at ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact Bool.false_ne_true (hab.symm.trans ha)
    · rintro ⟨_, h⟩
      by_contra htrue
      have hab : F a b = true := Bool.eq_true_of_not_eq_false htrue
      exact Nat.lt_irrefl _ (h b hab)
  have hG_iff : G.Adj x y ↔ x ≠ y ∧ F x y = false ∧ F y x = false := by
    constructor
    · intro hxy
      refine ⟨G.ne_of_adj hxy, ?_, ?_⟩
      · exact Bool.eq_false_iff.mpr fun h ↦ (hF.adj_of_rel h).2 hxy
      · exact Bool.eq_false_iff.mpr fun h ↦ (hF.adj_of_rel h).2 hxy.symm
    · rintro ⟨hne, h1, h2⟩
      by_contra hna
      rcases (hF.adj_iff x y).mp ⟨hne, hna⟩ with h | h
      · exact Bool.false_ne_true (h1.symm.trans h)
      · exact Bool.false_ne_true (h2.symm.trans h)
  rw [hG_iff, hfalse_iff x y, hfalse_iff y x, and_comm (a := fishburnLeft F y < fishburnRight F x)]

end IntervalOrdersAndFishburn

/-! ### Section 4: Concrete Witness Graphs -/

section ConcreteWitnesses

/-- Every finite path graph `pathGraph n` is a comparability graph. -/
theorem isComparabilityGraph_pathGraph (n : ℕ) : (pathGraph n).IsComparabilityGraph :=
  (IsBipartite.pathGraph n).isComparabilityGraph

/-- Concrete complement-comparability witness: `(pathGraph 4)ᶜ` is isomorphic to `pathGraph 4`,
hence is a comparability graph. -/
theorem isComparabilityGraph_compl_pathGraph_four : (pathGraph 4)ᶜ.IsComparabilityGraph := by
  let f : Fin 4 → Fin 4 | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1
  let g : Fin 4 → Fin 4 | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2
  have e : pathGraph 4 ≃g (pathGraph 4)ᶜ :=
    { toFun := f
      invFun := g
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := by
        intro i j
        fin_cases i <;> fin_cases j <;> decide }
  exact (Iso.isComparabilityGraph_iff e).mp isComparabilityGraph_pathGraph_four

/-- Concrete `C_4`-freeness witness: `pathGraph 4` contains no induced `4`-cycle. -/
theorem not_nonempty_cycleGraph_four_embedding_pathGraph_four :
    ¬ Nonempty (cycleGraph 4 ↪g pathGraph 4) := by
  rintro ⟨f⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by simp⟩
  obtain ⟨i, hi⟩ := hbij.2 0
  have hadj1 : (pathGraph 4).Adj 0 (f (i + 1)) := hi ▸ f.map_adj_iff.mpr (by
    fin_cases i <;> decide)
  have hadj2 : (pathGraph 4).Adj 0 (f (i + 3)) := hi ▸ f.map_adj_iff.mpr (by
    fin_cases i <;> decide)
  have hne : f (i + 1) ≠ f (i + 3) := f.injective.ne (by fin_cases i <;> decide)
  have h1 : f (i + 1) = 1 := by
    have ha := pathGraph_adj.mp hadj1; omega
  have h2 : f (i + 3) = 1 := by
    have ha := pathGraph_adj.mp hadj2; omega
  exact hne (h1.trans h2.symm)

end ConcreteWitnesses

end PaperLib.Combinatorics.IntervalGraph
