module

public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.InformationTheory.ChannelCapacity.Adversarial

import Mathlib.Data.Fintype.Pi

/-!
# Adversarial Networks, Network Codes, and the Singleton Cut-Set Bound

This module develops combinatorial adversarial network coding on finite directed acyclic multigraphs
(`DirectedMultigraph V E`), building on `InformationTheory.AdversarialChannel`:

1. **Acyclic multigraphs, precedence, and forward cuts**: `DirectedMultigraph.IsAcyclic`,
   well-founded backward edge induction (`DirectedMultigraph.IsAcyclic.edgeStep_wf`), edge-set
   precedence (`DirectedMultigraph.EdgeSetPrecedes`), and vertex-partition forward cuts
   (`DirectedMultigraph.IsForwardCut`, `DirectedMultigraph.forwardCutEdges`).
2. **Adversarial networks and network codes**: `InformationTheory.AdversarialNetwork V E`,
   `InformationTheory.RestrictedAdversary E`, admissible edge error patterns
   (`RestrictedAdversary.IsAdmissible`), intermediate node operations
   (`AdversarialNetwork.NetworkCode`), deterministic/adversarial edge evaluation
   (`AdversarialNetwork.evalEdgeIn`, `AdversarialNetwork.evalEdgeOut`), and induced network
   transfer channels (`AdversarialNetwork.transferChannel`).
3. **Unambiguous outer codes, one-shot capacity, and the Singleton Cut-Set Bound**:
   `AdversarialNetwork.IsUnambiguousCode`, `AdversarialNetwork.maxCodeCard`,
   `AdversarialNetwork.oneShotCapacity`, and `AdversarialNetwork.singleton_cut_set_bound`
   proving for every terminal `T ∈ N.terminals` and every forward cut `W` separating `N.source`
   from `T`:
   `C₁(N, adv) ≤ |(∂⁺W) \ U| + max(0, |(∂⁺W) ∩ U| - 2t)`.

## Main declarations

* `DirectedMultigraph.IsAcyclic`, `DirectedMultigraph.IsAcyclic.edgeStep_wf`,
  `DirectedMultigraph.ReachesAvoiding`, `DirectedMultigraph.EdgeSetPrecedes`,
  `DirectedMultigraph.IsForwardCut`, `DirectedMultigraph.forwardCutEdges`,
  `DirectedMultigraph.IsForwardCut.edgeSetPrecedes_inEdges`
* `InformationTheory.AdversarialNetwork`, `InformationTheory.RestrictedAdversary`,
  `InformationTheory.RestrictedAdversary.IsAdmissible`
* `InformationTheory.AdversarialNetwork.NetworkCode`,
  `InformationTheory.AdversarialNetwork.evalEdgeIn`,
  `InformationTheory.AdversarialNetwork.evalEdgeOut`,
  `InformationTheory.AdversarialNetwork.transferChannel`
* `InformationTheory.AdversarialNetwork.IsUnambiguousCode`,
  `InformationTheory.AdversarialNetwork.maxCodeCard`,
  `InformationTheory.AdversarialNetwork.oneShotCapacity`,
  `InformationTheory.AdversarialNetwork.card_le_pow_forwardCut`,
  `InformationTheory.AdversarialNetwork.card_le_pow_forwardCut_pi`,
  `InformationTheory.AdversarialNetwork.singleton_cut_set_bound`

## References

* F. R. Kschischang and A. Ravagnani, "Adversarial Network Coding", IEEE Transactions on
  Information Theory, vol. 65, no. 1, pp. 198–219, 2018 (Definitions 38, 40; Theorem 67).
* A. Beemer, A. Kılıç, and A. Ravagnani, "Network decoding against restricted adversaries",
  IFAC-PapersOnLine, vol. 55, pp. 236–241, 2022 (Definitions 3, 4, 6).
* Giuseppe Cotardo, Gretchen L. Matthews, Alberto Ravagnani, Julia Shapiro, *Multishot
  Adversarial Network Decoding*, arXiv:2307.08839 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace DirectedMultigraph

section AcyclicAndCuts

variable {V E : Type*}

/-- A directed multigraph is **acyclic** (a DAG) if no vertex has a nonempty directed walk back
to itself. -/
def IsAcyclic (G : DirectedMultigraph V E) : Prop :=
  ∀ v : V, ¬ Relation.TransGen (fun x y ↦ ∃ e : E, G.src e = x ∧ G.tgt e = y) v v

/-- Definitional unfolding of `DirectedMultigraph.IsAcyclic`. -/
theorem isAcyclic_def (G : DirectedMultigraph V E) :
    G.IsAcyclic ↔
      ∀ v : V, ¬ Relation.TransGen (fun x y ↦ ∃ e : E, G.src e = x ∧ G.tgt e = y) v v := by
  rfl

/-- Characterization of acyclicity for a directed multigraph. -/
@[simp, grind =]
theorem isAcyclic_iff (G : DirectedMultigraph V E) :
    G.IsAcyclic ↔
      ∀ v : V, ¬ Relation.TransGen (fun x y ↦ ∃ e : E, G.src e = x ∧ G.tgt e = y) v v := by
  rfl

/-- Every acyclic directed multigraph is loopless. -/
theorem IsAcyclic.isLoopless {G : DirectedMultigraph V E} (hG : G.IsAcyclic) : G.IsLoopless :=
  fun e he ↦ hG (G.src e) (Relation.TransGen.single ⟨e, rfl, he.symm⟩)

private lemma transGen_edgeStep_to_vertex {G : DirectedMultigraph V E} {e₁ e₂ : E}
    (h : Relation.TransGen (fun a b : E ↦ G.tgt a = G.src b) e₁ e₂) :
    Relation.TransGen (fun x y : V ↦ ∃ e : E, G.src e = x ∧ G.tgt e = y)
      (G.tgt e₁) (G.tgt e₂) := by
  induction h with
  | single h1 => exact Relation.TransGen.single ⟨_, h1.symm, rfl⟩
  | tail _ h2 ih => exact ih.tail ⟨_, h2.symm, rfl⟩

/-- On a finite edge set, the backward edge-incidence relation `G.tgt e₁ = G.src e₂` is
well-founded whenever `G` is acyclic. -/
theorem IsAcyclic.edgeStep_wf [Finite E] {G : DirectedMultigraph V E} (hG : G.IsAcyclic) :
    WellFounded (fun e₁ e₂ : E ↦ G.tgt e₁ = G.src e₂) := by
  let r : E → E → Prop := Relation.TransGen (fun e₁ e₂ : E ↦ G.tgt e₁ = G.src e₂)
  let _ : IsTrans E r := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
  let _ : Std.Irrefl r := ⟨fun e he ↦ hG (G.tgt e) (transGen_edgeStep_to_vertex he)⟩
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  have hsub : Subrelation (fun e₁ e₂ : E ↦ G.tgt e₁ = G.src e₂) r :=
    fun h ↦ Relation.TransGen.single h
  exact Subrelation.wf hsub hwf

/-- Directed reachability from `u` to `v` using only edges outside `U : Set E`. -/
def ReachesAvoiding (G : DirectedMultigraph V E) (U : Set E) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y ↦ ∃ e : E, e ∉ U ∧ G.src e = x ∧ G.tgt e = y) u v

/-- Definitional unfolding of `DirectedMultigraph.ReachesAvoiding`. -/
theorem reachesAvoiding_def (G : DirectedMultigraph V E) (U : Set E) (u v : V) :
    G.ReachesAvoiding U u v ↔
      Relation.ReflTransGen (fun x y ↦ ∃ e : E, e ∉ U ∧ G.src e = x ∧ G.tgt e = y) u v := by
  rfl

/-- Reflexivity of `DirectedMultigraph.ReachesAvoiding`. -/
@[refl]
theorem ReachesAvoiding.refl (G : DirectedMultigraph V E) (U : Set E) (u : V) :
    G.ReachesAvoiding U u u :=
  Relation.ReflTransGen.refl

/-- Transitivity of `DirectedMultigraph.ReachesAvoiding`. -/
theorem ReachesAvoiding.trans {G : DirectedMultigraph V E} {U : Set E} {u v w : V}
    (huv : G.ReachesAvoiding U u v) (hvw : G.ReachesAvoiding U v w) :
    G.ReachesAvoiding U u w :=
  Relation.ReflTransGen.trans huv hvw

/-- An edge set `U` **precedes** `U'` from source `S` if every directed walk from `S` to an edge
`e' ∈ U'` passes through an edge of `U`. -/
def EdgeSetPrecedes (G : DirectedMultigraph V E) (S : V) (U U' : Set E) : Prop :=
  ∀ e' ∈ U', e' ∈ U ∨ ¬ G.ReachesAvoiding U S (G.src e')

/-- Definitional unfolding of `DirectedMultigraph.EdgeSetPrecedes`. -/
theorem edgeSetPrecedes_def (G : DirectedMultigraph V E) (S : V) (U U' : Set E) :
    G.EdgeSetPrecedes S U U' ↔
      ∀ e' ∈ U', e' ∈ U ∨ ¬ G.ReachesAvoiding U S (G.src e') := by
  rfl

/-- Characterization of edge-set precedence. -/
@[simp, grind =]
theorem edgeSetPrecedes_iff (G : DirectedMultigraph V E) (S : V) (U U' : Set E) :
    G.EdgeSetPrecedes S U U' ↔
      ∀ e' ∈ U', e' ∈ U ∨ ¬ G.ReachesAvoiding U S (G.src e') := by
  rfl

/-- A vertex set `W : Finset V` defines a **forward edge-cut** separating `S` from `T` if
`S ∈ W`, `T ∉ W`, and no edge enters `W` from `Wᶜ`. -/
def IsForwardCut (G : DirectedMultigraph V E) (S T : V) (W : Finset V) : Prop :=
  S ∈ W ∧ T ∉ W ∧ ∀ e : E, G.tgt e ∈ W → G.src e ∈ W

/-- Definitional unfolding of `DirectedMultigraph.IsForwardCut`. -/
theorem isForwardCut_def (G : DirectedMultigraph V E) (S T : V) (W : Finset V) :
    G.IsForwardCut S T W ↔ S ∈ W ∧ T ∉ W ∧ ∀ e : E, G.tgt e ∈ W → G.src e ∈ W := by
  rfl

/-- Characterization of forward vertex cuts. -/
@[simp, grind =]
theorem isForwardCut_iff (G : DirectedMultigraph V E) (S T : V) (W : Finset V) :
    G.IsForwardCut S T W ↔ S ∈ W ∧ T ∉ W ∧ ∀ e : E, G.tgt e ∈ W → G.src e ∈ W := by
  rfl

/-- The forward cut edge set `∂⁺W` consisting of edges crossing from `W` to `Wᶜ`. -/
def forwardCutEdges [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (W : Finset V) :
    Finset E :=
  Finset.univ.filter fun e : E ↦ G.src e ∈ W ∧ G.tgt e ∉ W

/-- Definitional unfolding of `DirectedMultigraph.forwardCutEdges`. -/
theorem forwardCutEdges_def [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (W : Finset V) :
    G.forwardCutEdges W = Finset.univ.filter fun e : E ↦ G.src e ∈ W ∧ G.tgt e ∉ W := by
  rfl

/-- Membership characterization for `DirectedMultigraph.forwardCutEdges`. -/
@[simp, grind =]
theorem mem_forwardCutEdges [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (W : Finset V) (e : E) :
    e ∈ G.forwardCutEdges W ↔ G.src e ∈ W ∧ G.tgt e ∉ W := by
  simp [forwardCutEdges]

/-- Every forward cut `∂⁺W` separating `S` from `T` precedes any subset of edges entering `T`. -/
theorem IsForwardCut.edgeSetPrecedes_inEdges [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} {S T : V} {W : Finset V}
    (hW : G.IsForwardCut S T W) {U' : Set E} (hU' : U' ⊆ (G.inEdges T : Set E)) :
    G.EdgeSetPrecedes S (G.forwardCutEdges W : Set E) U' := by
  intro e' he'
  have htgt : G.tgt e' = T := (G.mem_inEdges T e').mp (Finset.mem_coe.mp (hU' he'))
  by_cases hsrc : G.src e' ∈ W
  · left
    exact Finset.mem_coe.mpr ((G.mem_forwardCutEdges W e').mpr ⟨hsrc, htgt.symm ▸ hW.2.1⟩)
  · right
    intro hreach
    have hstay : ∀ {v : V}, G.ReachesAvoiding (G.forwardCutEdges W : Set E) S v → v ∈ W := by
      intro v hv
      induction hv with
      | refl => exact hW.1
      | @tail x y _ hxy ih =>
        rcases hxy with ⟨e, he, hsx, hty⟩
        rw [← hty]
        by_contra hyW
        exact he (Finset.mem_coe.mpr ((G.mem_forwardCutEdges W e).mpr ⟨hsx.symm ▸ ih, hyW⟩))
    exact hsrc (hstay hreach)

end AcyclicAndCuts

end DirectedMultigraph

namespace InformationTheory

section NetworkStructures

/-- A **network** `N = (graph, source, terminals)` on vertices `V` and edges `E`. -/
@[ext]
structure AdversarialNetwork (V E : Type*) where
  /-- Underlying directed multigraph of the network. -/
  graph : DirectedMultigraph V E
  /-- Distinguished source vertex. -/
  source : V
  /-- Nonempty finset of terminal vertices in applications. -/
  terminals : Finset V

/-- An **adversary model** specifying the vulnerable edge subset `vulnerable` and maximum number of
corruptible edges `budget`. -/
@[ext]
structure RestrictedAdversary (E : Type*) where
  /-- Subset of edges that the adversary may corrupt. -/
  vulnerable : Finset E
  /-- Maximum number of edges the adversary may simultaneously corrupt. -/
  budget : ℕ

namespace RestrictedAdversary

/-- An edge-corruption map `err : E → Option A` is **admissible** for `adv` if every corrupted
edge lies in `adv.vulnerable` and at most `adv.budget` edges are corrupted. -/
def IsAdmissible {E A : Type*} (adv : RestrictedAdversary E) (err : E → Option A) : Prop :=
  (∀ e, (err e).isSome → e ∈ adv.vulnerable) ∧ {e | (err e).isSome}.ncard ≤ adv.budget

/-- Definitional unfolding of `RestrictedAdversary.IsAdmissible`. -/
theorem isAdmissible_def {E A : Type*} (adv : RestrictedAdversary E) (err : E → Option A) :
    adv.IsAdmissible err ↔
      (∀ e, (err e).isSome → e ∈ adv.vulnerable) ∧ {e | (err e).isSome}.ncard ≤ adv.budget := by
  rfl

/-- Characterization of admissible adversarial error patterns. -/
@[simp, grind =]
theorem isAdmissible_iff {E A : Type*} (adv : RestrictedAdversary E) (err : E → Option A) :
    adv.IsAdmissible err ↔
      (∀ e, (err e).isSome → e ∈ adv.vulnerable) ∧ {e | (err e).isSome}.ncard ≤ adv.budget := by
  rfl

/-- The zero-error pattern (`fun _ ↦ none`) is always admissible. -/
theorem isAdmissible_none {E A : Type*} (adv : RestrictedAdversary E) :
    adv.IsAdmissible (fun _ : E ↦ (none : Option A)) := by
  simp [isAdmissible_iff]

/-- Finite filter characterization of admissibility when `[Fintype E]`. -/
theorem isAdmissible_iff_filter {E A : Type*} [Fintype E]
    (adv : RestrictedAdversary E) (err : E → Option A) :
    adv.IsAdmissible err ↔
      (Finset.univ.filter fun e : E ↦ (err e).isSome) ⊆ adv.vulnerable ∧
        (Finset.univ.filter fun e : E ↦ (err e).isSome).card ≤ adv.budget := by
  rw [isAdmissible_iff, Finset.subset_iff]
  have heq :
      {e : E | (err e).isSome} = ((Finset.univ.filter fun e : E ↦ (err e).isSome) : Set E) := by
    ext e
    simp
  rw [heq, Set.ncard_coe_finset]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end RestrictedAdversary

end NetworkStructures

namespace AdversarialNetwork

section ChannelEvaluation

variable {V E : Type*}

/-- A **network code** over alphabet `A` assigns to each intermediate vertex
`v ∉ {N.source} ∪ N.terminals` a local encoding map from incoming edge symbols to outgoing edge
symbols. -/
abbrev NetworkCode [Fintype E] [DecidableEq V] (N : AdversarialNetwork V E) (A : Type*) : Type _ :=
  ∀ v : V, v ≠ N.source → v ∉ N.terminals → (N.graph.inEdges v → A) → (N.graph.outEdges v → A)

/-- Symbol **entering** edge `e` when `x : U → A` enters `U`, vertices compute according to
network code `F`, and adversary errors `err : E → Option A` modify exiting symbols on edges. -/
noncomputable def evalEdgeIn [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (U : Finset E) (x : U → A) (err : E → Option A) (e : E) : A :=
  hacyc.edgeStep_wf.fix (fun e rec ↦
    if he : e ∈ U then x ⟨e, he⟩
    else
      let v := N.graph.src e
      if hv : v ≠ N.source ∧ v ∉ N.terminals then
        F v hv.1 hv.2 (fun e' ↦
          let ht : N.graph.tgt e'.val = N.graph.src e :=
            (N.graph.mem_inEdges v e'.val).mp e'.property
          match err e'.val with
          | some a => a
          | none => rec e'.val ht) ⟨e, (N.graph.mem_outEdges v e).mpr rfl⟩
      else Classical.arbitrary A) e

/-- Symbol **exiting** edge `e` after applying adversarial error `err e` to the entering symbol
`evalEdgeIn`. -/
noncomputable def evalEdgeOut [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (U : Finset E) (x : U → A) (err : E → Option A) (e : E) : A :=
  match err e with
  | some a => a
  | none => N.evalEdgeIn A hacyc F U x err e

/-- Unfolding of `evalEdgeOut` in terms of `err e` and `evalEdgeIn`. -/
theorem evalEdgeOut_eq [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (U : Finset E) (x : U → A) (err : E → Option A) (e : E) :
    N.evalEdgeOut A hacyc F U x err e =
      match err e with
      | some a => a
      | none => N.evalEdgeIn A hacyc F U x err e := by
  rfl

/-- Uncorrupted edge output equals entering edge value. -/
@[simp]
theorem evalEdgeOut_none [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (U : Finset E) (x : U → A) (err : E → Option A) {e : E} (herr : err e = none) :
    N.evalEdgeOut A hacyc F U x err e = N.evalEdgeIn A hacyc F U x err e := by
  simp [evalEdgeOut, herr]

/-- Corrupted edge output equals the injected symbol. -/
@[simp]
theorem evalEdgeOut_some [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (U : Finset E) (x : U → A) (err : E → Option A) {e : E} {a : A} (herr : err e = some a) :
    N.evalEdgeOut A hacyc F U x err e = a := by
  simp [evalEdgeOut, herr]

/-- Evaluation of `evalEdgeIn` on an edge in the input cut `U`. -/
@[simp]
theorem evalEdgeIn_mem [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (U : Finset E) (x : U → A) (err : E → Option A) {e : E} (he : e ∈ U) :
    N.evalEdgeIn A hacyc F U x err e = x ⟨e, he⟩ := by
  rw [evalEdgeIn, WellFounded.fix_eq]
  simp only [he, ↓reduceDIte]

/-- Evaluation of `evalEdgeIn` on an edge `e ∉ U` whose source is an intermediate vertex. -/
theorem evalEdgeIn_intermediate [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (U : Finset E) (x : U → A) (err : E → Option A) {e : E}
    (he : e ∉ U) (hsrc : N.graph.src e ≠ N.source) (hterm : N.graph.src e ∉ N.terminals) :
    N.evalEdgeIn A hacyc F U x err e =
      F (N.graph.src e) hsrc hterm
        (fun e' ↦ N.evalEdgeOut A hacyc F U x err e'.val)
        ⟨e, (N.graph.mem_outEdges (N.graph.src e) e).mpr rfl⟩ := by
  rw [evalEdgeIn, WellFounded.fix_eq]
  simp only [he, ↓reduceDIte]
  split_ifs with hv
  · rfl
  · exact False.elim (hv ⟨hsrc, hterm⟩)

/-- Evaluation of `evalEdgeIn` on an edge `e ∉ U` whose source is not an intermediate vertex
(either `N.graph.src e = N.source` or `N.graph.src e ∈ N.terminals`) defaults to
`Classical.arbitrary A`. -/
theorem evalEdgeIn_nonintermediate [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (U : Finset E) (x : U → A) (err : E → Option A) {e : E}
    (he : e ∉ U) (hv : ¬ (N.graph.src e ≠ N.source ∧ N.graph.src e ∉ N.terminals)) :
    N.evalEdgeIn A hacyc F U x err e = Classical.arbitrary A := by
  rw [evalEdgeIn, WellFounded.fix_eq]
  simp only [he, hv, ↓reduceDIte]

/-- The **network transfer channel** `Ω[N, adv, F, U → U']` mapping vectors entering `U` to the
set of possible vectors exiting `U'` under all admissible error patterns of `adv`. -/
noncomputable def transferChannel [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A) (U U' : Finset E) :
    AdversarialChannel (U → A) (U' → A) :=
  fun x ↦ {y | ∃ err : E → Option A, adv.IsAdmissible err ∧
    y = fun e' : U' ↦ N.evalEdgeOut A hacyc F U x err e'.val}

/-- Definitional unfolding of `AdversarialNetwork.transferChannel`. -/
theorem transferChannel_def [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A) (U U' : Finset E) :
    N.transferChannel adv A hacyc F U U' =
      fun x ↦ {y | ∃ err : E → Option A, adv.IsAdmissible err ∧
        y = fun e' : U' ↦ N.evalEdgeOut A hacyc F U x err e'.val} := by
  rfl

/-- Membership characterization for `AdversarialNetwork.transferChannel`. -/
@[simp, grind =]
theorem mem_transferChannel_iff [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A) (U U' : Finset E)
    (x : U → A) (y : U' → A) :
    y ∈ N.transferChannel adv A hacyc F U U' x ↔
      ∃ err : E → Option A, adv.IsAdmissible err ∧
        y = fun e' : U' ↦ N.evalEdgeOut A hacyc F U x err e'.val := by
  rfl

/-- Every network transfer channel is proper. -/
theorem isProper_transferChannel [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A) (U U' : Finset E) :
    (N.transferChannel adv A hacyc F U U').IsProper := by
  rw [AdversarialChannel.isProper_iff]
  intro x
  exact ⟨fun e' ↦ N.evalEdgeOut A hacyc F U x (fun _ ↦ none) e'.val,
    ⟨fun _ ↦ none, adv.isAdmissible_none, rfl⟩⟩

end ChannelEvaluation

section OuterCodesAndCutSetBound

variable {V E : Type*}

/-- An outer code `C ⊆ (outEdges S → A)` is **unambiguous** for `(N, adv, F)` if every terminal
`T ∈ N.terminals` receives pairwise disjoint output sets from distinct codewords in `C`. -/
def IsUnambiguousCode [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (C : Set (N.graph.outEdges N.source → A)) : Prop :=
  ∀ T ∈ N.terminals,
    (N.transferChannel adv A hacyc F (N.graph.outEdges N.source)
      (N.graph.inEdges T)).IsUnambiguous C

/-- Definitional unfolding of `AdversarialNetwork.IsUnambiguousCode`. -/
theorem isUnambiguousCode_def [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (C : Set (N.graph.outEdges N.source → A)) :
    N.IsUnambiguousCode adv A hacyc F C ↔
      ∀ T ∈ N.terminals,
        (N.transferChannel adv A hacyc F (N.graph.outEdges N.source)
          (N.graph.inEdges T)).IsUnambiguous C := by
  rfl

/-- Characterization of unambiguous outer codes over all terminals. -/
@[simp, grind =]
theorem isUnambiguousCode_iff [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (C : Set (N.graph.outEdges N.source → A)) :
    N.IsUnambiguousCode adv A hacyc F C ↔
      ∀ T ∈ N.terminals,
        (N.transferChannel adv A hacyc F (N.graph.outEdges N.source)
          (N.graph.inEdges T)).IsUnambiguous C := by
  rfl

/-- Maximum cardinality of a nonempty finite unambiguous outer code over all network codes `F` for
`(N, adv)` over alphabet `A`. -/
noncomputable def maxCodeCard [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) : ℕ :=
  sSup {n : ℕ | ∃ (F : N.NetworkCode A),
    ∃ C ∈ (Finset.univ : Finset (N.graph.outEdges N.source → A)).powerset,
      C.Nonempty ∧ C.card = n ∧ N.IsUnambiguousCode adv A hacyc F (C : Set _)}

/-- Definitional unfolding of `AdversarialNetwork.maxCodeCard`. -/
theorem maxCodeCard_def [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) :
    N.maxCodeCard adv A hacyc =
      sSup {n : ℕ | ∃ (F : N.NetworkCode A),
        ∃ C ∈ (Finset.univ : Finset (N.graph.outEdges N.source → A)).powerset,
          C.Nonempty ∧ C.card = n ∧ N.IsUnambiguousCode adv A hacyc F (C : Set _)} := by
  rfl

private lemma bddAbove_network_maxCodeCard [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) :
    BddAbove {n : ℕ | ∃ (F : N.NetworkCode A),
      ∃ C ∈ (Finset.univ : Finset (N.graph.outEdges N.source → A)).powerset,
        C.Nonempty ∧ C.card = n ∧ N.IsUnambiguousCode adv A hacyc F (C : Set _)} := by
  refine ⟨Fintype.card (N.graph.outEdges N.source → A), ?_⟩
  rintro n ⟨_, C, _, -, rfl, -⟩
  exact Finset.card_le_univ C

private lemma nonempty_networkCode [Fintype E] [DecidableEq V]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A] :
    Nonempty (N.NetworkCode A) :=
  ⟨fun _ _ _ _ _ ↦ Classical.arbitrary A⟩

/-- Every nonempty finite unambiguous code has cardinality at most `N.maxCodeCard adv A hacyc`. -/
theorem card_le_maxCodeCard [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic)
    (F : N.NetworkCode A) {C : Finset (N.graph.outEdges N.source → A)}
    (hne : C.Nonempty) (hC : N.IsUnambiguousCode adv A hacyc F (C : Set _)) :
    C.card ≤ N.maxCodeCard adv A hacyc :=
  le_csSup (bddAbove_network_maxCodeCard N adv A hacyc)
    ⟨F, C, Finset.mem_powerset.mpr (Finset.subset_univ C), hne, rfl, hC⟩

/-- There exist a network code `F` and nonempty unambiguous code `C` attaining
`N.maxCodeCard adv A hacyc`. -/
theorem exists_isUnambiguousCode_card_eq_maxCodeCard [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) :
    ∃ (F : N.NetworkCode A) (C : Finset (N.graph.outEdges N.source → A)),
      C.Nonempty ∧ C.card = N.maxCodeCard adv A hacyc ∧
        N.IsUnambiguousCode adv A hacyc F (C : Set _) := by
  obtain ⟨F₀⟩ := nonempty_networkCode N A
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (N.graph.outEdges N.source → A))
  have hne : {n : ℕ | ∃ (F : N.NetworkCode A),
      ∃ C ∈ (Finset.univ : Finset (N.graph.outEdges N.source → A)).powerset,
        C.Nonempty ∧ C.card = n ∧ N.IsUnambiguousCode adv A hacyc F (C : Set _)}.Nonempty :=
    ⟨1, F₀, {x₀}, Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.singleton_nonempty x₀,
      Finset.card_singleton x₀, fun _ _ ↦ by simp⟩
  obtain ⟨F, C, _, hCne, hcard, hC⟩ := Nat.sSup_mem hne (bddAbove_network_maxCodeCard N adv A hacyc)
  exact ⟨F, C, hCne, hcard, hC⟩

/-- On any network with nonempty alphabet, `1 ≤ N.maxCodeCard adv A hacyc`. -/
theorem one_le_maxCodeCard [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) :
    1 ≤ N.maxCodeCard adv A hacyc := by
  obtain ⟨F₀⟩ := nonempty_networkCode N A
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (N.graph.outEdges N.source → A))
  simpa using card_le_maxCodeCard N adv A hacyc F₀ (Finset.singleton_nonempty x₀)
    fun _ _ ↦ by simp

/-- Upper-bound characterization of `N.maxCodeCard adv A hacyc`. -/
theorem maxCodeCard_le_iff [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (M : ℕ) :
    N.maxCodeCard adv A hacyc ≤ M ↔
      ∀ (F : N.NetworkCode A) (C : Finset (N.graph.outEdges N.source → A)),
        C.Nonempty → N.IsUnambiguousCode adv A hacyc F (C : Set _) → C.card ≤ M := by
  refine ⟨fun h F C hne hC ↦ (card_le_maxCodeCard N adv A hacyc F hne hC).trans h, fun h ↦ ?_⟩
  obtain ⟨F, C, hne, hcard, hC⟩ := exists_isUnambiguousCode_card_eq_maxCodeCard N adv A hacyc
  exact hcard ▸ h F C hne hC

/-- The **one-shot capacity** `C₁(N, adv) = log_{|A|}(N.maxCodeCard adv A hacyc)` of an
adversarial network over alphabet `A`. Meaningful for `2 ≤ Fintype.card A`. -/
noncomputable def oneShotCapacity [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) : ℝ :=
  Real.logb (Fintype.card A) (N.maxCodeCard adv A hacyc)

/-- Definitional unfolding of `AdversarialNetwork.oneShotCapacity`. -/
theorem oneShotCapacity_def [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) :
    N.oneShotCapacity adv A hacyc = Real.logb (Fintype.card A) (N.maxCodeCard adv A hacyc) := by
  rfl

/-- Nonnegativity of the one-shot capacity of an adversarial network when `2 ≤ Fintype.card A`. -/
theorem oneShotCapacity_nonneg [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (hA : 2 ≤ Fintype.card A) :
    0 ≤ N.oneShotCapacity adv A hacyc := by
  rw [oneShotCapacity_def]
  have h1q : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  have h1m : (1 : ℝ) ≤ N.maxCodeCard adv A hacyc := by
    exact_mod_cast one_le_maxCodeCard N adv A hacyc
  exact Real.logb_nonneg h1q h1m

/-- Every nonempty unambiguous code has log-cardinality at most `oneShotCapacity`. -/
theorem logb_card_le_oneShotCapacity [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (hA : 2 ≤ Fintype.card A)
    (F : N.NetworkCode A) {C : Finset (N.graph.outEdges N.source → A)}
    (hne : C.Nonempty) (hC : N.IsUnambiguousCode adv A hacyc F (C : Set _)) :
    Real.logb (Fintype.card A) C.card ≤ N.oneShotCapacity adv A hacyc := by
  rw [oneShotCapacity_def]
  have h1q : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  have hc_pos : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hle : (C.card : ℝ) ≤ N.maxCodeCard adv A hacyc := by
    exact_mod_cast card_le_maxCodeCard N adv A hacyc F hne hC
  exact Real.logb_le_logb_of_le h1q hc_pos hle

private noncomputable def decodeFromCut [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (W : Finset V) (w : N.graph.forwardCutEdges W → A) (e : E) : A :=
  hacyc.edgeStep_wf.fix (fun e rec ↦
    if he : e ∈ N.graph.forwardCutEdges W then w ⟨e, he⟩
    else
      let v := N.graph.src e
      if hv : v ≠ N.source ∧ v ∉ N.terminals then
        F v hv.1 hv.2 (fun e' ↦
          rec e'.val ((N.graph.mem_inEdges v e'.val).mp e'.property))
          ⟨e, (N.graph.mem_outEdges v e).mpr rfl⟩
      else Classical.arbitrary A) e

private lemma decodeFromCut_mem [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (W : Finset V) (w : N.graph.forwardCutEdges W → A) {e : E}
    (he : e ∈ N.graph.forwardCutEdges W) :
    decodeFromCut N A hacyc F W w e = w ⟨e, he⟩ := by
  rw [decodeFromCut, WellFounded.fix_eq]
  simp only [he, ↓reduceDIte]

private lemma decodeFromCut_intermediate [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (W : Finset V) (w : N.graph.forwardCutEdges W → A) {e : E}
    (he : e ∉ N.graph.forwardCutEdges W)
    (hsrc : N.graph.src e ≠ N.source) (hterm : N.graph.src e ∉ N.terminals) :
    decodeFromCut N A hacyc F W w e =
      F (N.graph.src e) hsrc hterm
        (fun e' ↦ decodeFromCut N A hacyc F W w e'.val)
        ⟨e, (N.graph.mem_outEdges (N.graph.src e) e).mpr rfl⟩ := by
  rw [decodeFromCut, WellFounded.fix_eq]
  simp only [he, ↓reduceDIte]
  split_ifs with hv
  · rfl
  · exact False.elim (hv ⟨hsrc, hterm⟩)

private lemma decodeFromCut_nonintermediate [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A)
    (W : Finset V) (w : N.graph.forwardCutEdges W → A) {e : E}
    (he : e ∉ N.graph.forwardCutEdges W)
    (hv : ¬ (N.graph.src e ≠ N.source ∧ N.graph.src e ∉ N.terminals)) :
    decodeFromCut N A hacyc F W w e = Classical.arbitrary A := by
  rw [decodeFromCut, WellFounded.fix_eq]
  simp only [he, hv, ↓reduceDIte]

private lemma evalEdgeOut_eq_noErr_of_tgt_mem [Fintype E] [DecidableEq V] [DecidableEq E]
    {N : AdversarialNetwork V E} {A : Type*} [Nonempty A]
    {hacyc : N.graph.IsAcyclic} {F : N.NetworkCode A}
    {S T : V} {W : Finset V} (hW : N.graph.IsForwardCut S T W)
    {x : N.graph.outEdges N.source → A} {err : E → Option A}
    (herr : ∀ e : E, N.graph.tgt e ∈ W → err e = none) :
    ∀ e : E, N.graph.tgt e ∈ W →
      N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x err e =
        N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x (fun _ ↦ none) e := by
  intro e
  induction e using hacyc.edgeStep_wf.induction with
  | h e ih =>
    intro heW
    rw [N.evalEdgeOut_none A hacyc F _ x err (herr e heW),
      N.evalEdgeOut_none A hacyc F _ x (fun _ ↦ none) rfl]
    by_cases heU : e ∈ N.graph.outEdges N.source
    · rw [N.evalEdgeIn_mem A hacyc F _ x err heU,
        N.evalEdgeIn_mem A hacyc F _ x (fun _ ↦ none) heU]
    · by_cases hv : N.graph.src e ≠ N.source ∧ N.graph.src e ∉ N.terminals
      · rw [N.evalEdgeIn_intermediate A hacyc F _ x err heU hv.1 hv.2,
          N.evalEdgeIn_intermediate A hacyc F _ x (fun _ ↦ none) heU hv.1 hv.2]
        refine congrArg (fun g ↦ F (N.graph.src e) hv.1 hv.2 g
          ⟨e, (N.graph.mem_outEdges (N.graph.src e) e).mpr rfl⟩) (funext fun e' ↦ ?_)
        have hstep : N.graph.tgt e'.val = N.graph.src e :=
          (N.graph.mem_inEdges (N.graph.src e) e'.val).mp e'.property
        have he'W : N.graph.tgt e'.val ∈ W := by
          rw [hstep]
          exact hW.2.2 e heW
        exact ih e'.val hstep he'W
      · rw [N.evalEdgeIn_nonintermediate A hacyc F _ x err heU hv,
          N.evalEdgeIn_nonintermediate A hacyc F _ x (fun _ ↦ none) heU hv]

private lemma evalEdgeIn_eq_noErr_of_mem_forwardCut [Fintype E] [DecidableEq V] [DecidableEq E]
    {N : AdversarialNetwork V E} {A : Type*} [Nonempty A]
    {hacyc : N.graph.IsAcyclic} {F : N.NetworkCode A}
    {S T : V} {W : Finset V} (hW : N.graph.IsForwardCut S T W)
    {x : N.graph.outEdges N.source → A} {err : E → Option A}
    (herr : ∀ e : E, N.graph.tgt e ∈ W → err e = none)
    {e : E} (he : e ∈ N.graph.forwardCutEdges W) :
    N.evalEdgeIn A hacyc F (N.graph.outEdges N.source) x err e =
      N.evalEdgeIn A hacyc F (N.graph.outEdges N.source) x (fun _ ↦ none) e := by
  by_cases heU : e ∈ N.graph.outEdges N.source
  · rw [N.evalEdgeIn_mem A hacyc F _ x err heU,
      N.evalEdgeIn_mem A hacyc F _ x (fun _ ↦ none) heU]
  · by_cases hv : N.graph.src e ≠ N.source ∧ N.graph.src e ∉ N.terminals
    · rw [N.evalEdgeIn_intermediate A hacyc F _ x err heU hv.1 hv.2,
        N.evalEdgeIn_intermediate A hacyc F _ x (fun _ ↦ none) heU hv.1 hv.2]
      refine congrArg (fun g ↦ F (N.graph.src e) hv.1 hv.2 g
        ⟨e, (N.graph.mem_outEdges (N.graph.src e) e).mpr rfl⟩) (funext fun e' ↦ ?_)
      have hsrcW : N.graph.src e ∈ W := ((N.graph.mem_forwardCutEdges W e).mp he).1
      have hstep : N.graph.tgt e'.val = N.graph.src e :=
        (N.graph.mem_inEdges (N.graph.src e) e'.val).mp e'.property
      have he'W : N.graph.tgt e'.val ∈ W := by
        rw [hstep]
        exact hsrcW
      exact evalEdgeOut_eq_noErr_of_tgt_mem hW herr e'.val he'W
    · rw [N.evalEdgeIn_nonintermediate A hacyc F _ x err heU hv,
        N.evalEdgeIn_nonintermediate A hacyc F _ x (fun _ ↦ none) heU hv]

private lemma evalEdgeOut_eq_decodeFromCut [Fintype E] [DecidableEq V] [DecidableEq E]
    {N : AdversarialNetwork V E} {A : Type*} [Nonempty A]
    {hacyc : N.graph.IsAcyclic} {F : N.NetworkCode A}
    {T : V} {W : Finset V} (hW : N.graph.IsForwardCut N.source T W)
    {x : N.graph.outEdges N.source → A} {err : E → Option A}
    (herr : ∀ e : E, e ∉ N.graph.forwardCutEdges W → err e = none) :
    ∀ e : E, N.graph.tgt e ∉ W →
      N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x err e =
        decodeFromCut N A hacyc F W
          (fun e₀ ↦ N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x err e₀.val) e := by
  intro e
  induction e using hacyc.edgeStep_wf.induction with
  | h e ih =>
    intro heW
    by_cases heC : e ∈ N.graph.forwardCutEdges W
    · rw [decodeFromCut_mem _ _ _ _ _ _ heC]
    · have hsrcW : N.graph.src e ∉ W := fun h ↦
        heC ((N.graph.mem_forwardCutEdges W e).mpr ⟨h, heW⟩)
      have hsrcS : N.graph.src e ≠ N.source := fun h ↦ hsrcW (h ▸ hW.1)
      have heU : e ∉ N.graph.outEdges N.source := fun h ↦
        hsrcS ((N.graph.mem_outEdges N.source e).mp h)
      rw [N.evalEdgeOut_none A hacyc F _ x err (herr e heC)]
      by_cases hterm : N.graph.src e ∉ N.terminals
      · rw [N.evalEdgeIn_intermediate A hacyc F _ x err heU hsrcS hterm,
          decodeFromCut_intermediate _ _ _ _ _ _ heC hsrcS hterm]
        refine congrArg (fun g ↦ F (N.graph.src e) hsrcS hterm g
          ⟨e, (N.graph.mem_outEdges (N.graph.src e) e).mpr rfl⟩) (funext fun e' ↦ ?_)
        have hstep : N.graph.tgt e'.val = N.graph.src e :=
          (N.graph.mem_inEdges (N.graph.src e) e'.val).mp e'.property
        have he'W : N.graph.tgt e'.val ∉ W := by
          rw [hstep]
          exact hsrcW
        exact ih e'.val hstep he'W
      · have hnot : ¬ (N.graph.src e ≠ N.source ∧ N.graph.src e ∉ N.terminals) :=
          fun h ↦ hterm h.2
        rw [N.evalEdgeIn_nonintermediate A hacyc F _ x err heU hnot,
          decodeFromCut_nonintermediate _ _ _ _ _ _ heC hnot]

private def cutAdversaryChannel [Fintype E] [DecidableEq V]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*) (W : Finset V) :
    AdversarialChannel (N.graph.forwardCutEdges W → A) (N.graph.forwardCutEdges W → A) :=
  fun v ↦ {w | (∀ e₀, w e₀ ≠ v e₀ → e₀.val ∈ adv.vulnerable) ∧
    {e₀ : N.graph.forwardCutEdges W | w e₀ ≠ v e₀}.ncard ≤ adv.budget}

private noncomputable def cutCleanOutput [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (A : Type*) [Nonempty A]
    (hacyc : N.graph.IsAcyclic) (F : N.NetworkCode A) (W : Finset V)
    (x : N.graph.outEdges N.source → A) : N.graph.forwardCutEdges W → A :=
  fun e₀ ↦ N.evalEdgeIn A hacyc F (N.graph.outEdges N.source) x (fun _ ↦ none) e₀.val

private lemma cutAdversaryChannel_bridge [Fintype E] [DecidableEq V] [DecidableEq E]
    {N : AdversarialNetwork V E} {adv : RestrictedAdversary E} {A : Type*} [Nonempty A]
    {hacyc : N.graph.IsAcyclic} {F : N.NetworkCode A} {T : V}
    {W : Finset V} (hW : N.graph.IsForwardCut N.source T W)
    {x : N.graph.outEdges N.source → A} {w : N.graph.forwardCutEdges W → A}
    (hw : w ∈ cutAdversaryChannel N adv A W (cutCleanOutput N A hacyc F W x)) :
    (fun e' : N.graph.inEdges T ↦ decodeFromCut N A hacyc F W w e'.val) ∈
      N.transferChannel adv A hacyc F (N.graph.outEdges N.source) (N.graph.inEdges T) x := by
  classical
  let E' := N.graph.forwardCutEdges W
  let err : E → Option A := fun e ↦
    if he : e ∈ E' then
      if w ⟨e, he⟩ = cutCleanOutput N A hacyc F W x ⟨e, he⟩ then none
      else some (w ⟨e, he⟩)
    else none
  have herr_supp : ∀ e : E, e ∉ E' → err e = none := fun e he ↦ by simp [err, he]
  have herr_tgt : ∀ e : E, N.graph.tgt e ∈ W → err e = none := fun e heW ↦
    herr_supp e fun heC ↦ ((N.graph.mem_forwardCutEdges W e).mp heC).2 heW
  have herr_adm : adv.IsAdmissible err := by
    rw [RestrictedAdversary.isAdmissible_iff]
    refine ⟨fun e he ↦ ?_, ?_⟩
    · by_cases heC : e ∈ E'
      · simp only [err, heC, ↓reduceDIte] at he
        by_cases heq : w ⟨e, heC⟩ = cutCleanOutput N A hacyc F W x ⟨e, heC⟩
        · simp [heq] at he
        · exact hw.1 ⟨e, heC⟩ heq
      · simp [err, heC] at he
    · have hsub : {e : E | (err e).isSome} ⊆
          Subtype.val '' {e₀ : E' | w e₀ ≠ cutCleanOutput N A hacyc F W x e₀} := by
        intro e he
        have heC : e ∈ E' := by
          by_contra hnot
          simp [err, hnot] at he
        refine ⟨⟨e, heC⟩, ?_, rfl⟩
        intro heq
        simp [err, heC, heq] at he
      exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (Set.ncard_image_le (Set.toFinite _))).trans hw.2
  have hout_w : (fun e₀ : E' ↦
      N.evalEdgeOut A hacyc F (N.graph.outEdges N.source) x err e₀.val) = w := by
    ext e₀
    by_cases heq : w e₀ = cutCleanOutput N A hacyc F W x e₀
    · have herr0 : err e₀.val = none := by simp [err, e₀.property, heq]
      rw [N.evalEdgeOut_none A hacyc F _ x err herr0,
        evalEdgeIn_eq_noErr_of_mem_forwardCut hW herr_tgt e₀.property]
      exact heq.symm
    · have herr1 : err e₀.val = some (w e₀) := by simp [err, e₀.property, heq]
      exact N.evalEdgeOut_some A hacyc F _ x err herr1
  refine ⟨err, herr_adm, ?_⟩
  ext e'
  have he'W : N.graph.tgt e'.val ∉ W := by
    have ht : N.graph.tgt e'.val = T := (N.graph.mem_inEdges T e'.val).mp e'.property
    exact ht.symm ▸ hW.2.1
  rw [evalEdgeOut_eq_decodeFromCut hW herr_supp e'.val he'W, hout_w]

private lemma isUnambiguous_cutCleanOutput [Fintype E] [DecidableEq V] [DecidableEq E]
    {N : AdversarialNetwork V E} {adv : RestrictedAdversary E} {A : Type*} [Nonempty A]
    {hacyc : N.graph.IsAcyclic} {F : N.NetworkCode A} {T : V} (hT : T ∈ N.terminals)
    {W : Finset V} (hW : N.graph.IsForwardCut N.source T W)
    {C : Finset (N.graph.outEdges N.source → A)}
    (hC : N.IsUnambiguousCode adv A hacyc F (C : Set _)) :
    Set.InjOn (cutCleanOutput N A hacyc F W) (C : Set _) ∧
      (cutAdversaryChannel N adv A W).IsUnambiguous
        ((cutCleanOutput N A hacyc F W) '' (C : Set _)) := by
  classical
  have hdisj : ∀ x ∈ C, ∀ y ∈ C, x ≠ y →
      Disjoint (cutAdversaryChannel N adv A W (cutCleanOutput N A hacyc F W x))
        (cutAdversaryChannel N adv A W (cutCleanOutput N A hacyc F W y)) := by
    intro x hx y hy hxy
    rw [Set.disjoint_left]
    intro w hwx hwy
    have hx' := cutAdversaryChannel_bridge hW hwx
    have hy' := cutAdversaryChannel_bridge hW hwy
    have hdisjT := (AdversarialChannel.isUnambiguous_def _ _).mp (hC T hT) hx hy hxy
    exact Set.disjoint_left.mp hdisjT hx' hy'
  refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
  · by_contra hne
    have hself : cutCleanOutput N A hacyc F W x ∈
        cutAdversaryChannel N adv A W (cutCleanOutput N A hacyc F W x) :=
      ⟨fun _ h ↦ (h rfl).elim, by simp⟩
    have hself2 : cutCleanOutput N A hacyc F W x ∈
        cutAdversaryChannel N adv A W (cutCleanOutput N A hacyc F W y) := by
      rw [hxy]
      exact ⟨fun _ h ↦ (h rfl).elim, by simp⟩
    exact Set.disjoint_left.mp (hdisj x hx y hy hne) hself hself2
  · rw [AdversarialChannel.isUnambiguous_iff]
    rintro u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩ huv
    exact hdisj x hx y hy fun hxy ↦ huv (congrArg (cutCleanOutput N A hacyc F W) hxy)

private lemma mem_cutAdversaryChannel_of_agree [Fintype E] [DecidableEq V] [DecidableEq E]
    (A : Type*) [DecidableEq A] {N : AdversarialNetwork V E} {adv : RestrictedAdversary E}
    {W : Finset V} {K_drop : Finset E} (hKsub : K_drop ⊆ N.graph.forwardCutEdges W ∩ adv.vulnerable)
    {v w : N.graph.forwardCutEdges W → A} {d : K_drop → A}
    (hagree : ∀ e : N.graph.forwardCutEdges W, e.val ∉ K_drop → w e = v e)
    (hw_drop : ∀ e : N.graph.forwardCutEdges W, (he : e.val ∈ K_drop) → w e = d ⟨e.val, he⟩)
    (hd : hammingDist (fun e : K_drop ↦ v ⟨e.val,
        (hKsub.trans Finset.inter_subset_left) e.property⟩) d ≤
      adv.budget) :
    w ∈ cutAdversaryChannel N adv A W v := by
  classical
  refine ⟨fun e he ↦ ?_, ?_⟩
  · have hedrop : e.val ∈ K_drop := by
      by_contra hnot
      exact he (hagree e hnot)
    exact (Finset.mem_inter.mp (hKsub hedrop)).2
  · let ι : K_drop → N.graph.forwardCutEdges W :=
      fun e ↦ ⟨e.val, (hKsub.trans Finset.inter_subset_left) e.property⟩
    let d₀ : K_drop → A := fun e ↦ v (ι e)
    have hdist_ncard : {e : K_drop | d₀ e ≠ d e}.ncard ≤ adv.budget := by
      have hset : {e : K_drop | d₀ e ≠ d e} =
          ((Finset.univ.filter fun e : K_drop ↦ d₀ e ≠ d e) : Set K_drop) := by
        ext e
        simp
      rw [hset, Set.ncard_coe_finset]
      exact hd
    have hsub : {e : N.graph.forwardCutEdges W | w e ≠ v e} ⊆
        ι '' {e : K_drop | d₀ e ≠ d e} := by
      intro e he
      have hedrop : e.val ∈ K_drop := by
        by_contra hnot
        exact he (hagree e hnot)
      refine ⟨⟨e.val, hedrop⟩, ?_, Subtype.ext rfl⟩
      change d₀ ⟨e.val, hedrop⟩ ≠ d ⟨e.val, hedrop⟩
      rw [← hw_drop e hedrop]
      exact Ne.symm he
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (Set.ncard_image_le (Set.toFinite _))).trans hdist_ncard

private lemma exists_mem_cutAdversaryChannel_inter [Fintype E] [DecidableEq V] [DecidableEq E]
    (A : Type*) {N : AdversarialNetwork V E} {adv : RestrictedAdversary E}
    {W : Finset V} {K_drop : Finset E}
    (hKsub : K_drop ⊆ N.graph.forwardCutEdges W ∩ adv.vulnerable)
    (hKcard : K_drop.card ≤ 2 * adv.budget)
    {v₁ v₂ : N.graph.forwardCutEdges W → A}
    (hagree : ∀ e : N.graph.forwardCutEdges W, e.val ∉ K_drop → v₁ e = v₂ e) :
    ∃ w : N.graph.forwardCutEdges W → A,
      w ∈ cutAdversaryChannel N adv A W v₁ ∧ w ∈ cutAdversaryChannel N adv A W v₂ := by
  classical
  let d₁ : K_drop → A := fun e ↦ v₁ ⟨e.val, (hKsub.trans Finset.inter_subset_left) e.property⟩
  let d₂ : K_drop → A := fun e ↦ v₂ ⟨e.val, (hKsub.trans Finset.inter_subset_left) e.property⟩
  have hdist_le : hammingDist d₁ d₂ ≤ 2 * adv.budget := by
    have hcard : hammingDist d₁ d₂ ≤ Fintype.card K_drop := hammingDist_le_card_fintype
    rw [Fintype.card_coe] at hcard
    exact hcard.trans hKcard
  have hnot_disj : ¬ Disjoint (AdversarialChannel.hammingBall K_drop A adv.budget d₁)
      (AdversarialChannel.hammingBall K_drop A adv.budget d₂) := by
    rw [AdversarialChannel.disjoint_hammingBall_iff]
    omega
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨d, hd₁, hd₂⟩ := hnot_disj
  simp only [AdversarialChannel.mem_hammingBall] at hd₁ hd₂
  let w : N.graph.forwardCutEdges W → A :=
    fun e ↦ if he : e.val ∈ K_drop then d ⟨e.val, he⟩ else v₁ e
  have hw_agree1 : ∀ e, e.val ∉ K_drop → w e = v₁ e := fun e he ↦ by simp [w, he]
  have hw_agree2 : ∀ e, e.val ∉ K_drop → w e = v₂ e := fun e he ↦
    (hw_agree1 e he).trans (hagree e he)
  have hw_drop : ∀ e, (he : e.val ∈ K_drop) → w e = d ⟨e.val, he⟩ := fun e he ↦ by simp [w, he]
  exact ⟨w, mem_cutAdversaryChannel_of_agree A hKsub hw_agree1 hw_drop hd₁,
    mem_cutAdversaryChannel_of_agree A hKsub hw_agree2 hw_drop hd₂⟩

/-- **Singleton Cut-Set Bound (cardinality form)** (Kschischang–Ravagnani 2018, Theorem 67):
for every terminal `T ∈ N.terminals`, every forward cut `W` separating `N.source` from `T`, and
every nonempty unambiguous code `C` for `(N, adv, F)` over a finite nonempty alphabet `A`,
`C.card ≤ (Fintype.card A) ^ (|(∂⁺W) \ U| + (|(∂⁺W) ∩ U| - 2 * t))`. -/
theorem card_le_pow_forwardCut [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic)
    {T : V} (hT : T ∈ N.terminals) {W : Finset V} (hW : N.graph.IsForwardCut N.source T W)
    {F : N.NetworkCode A} {C : Finset (N.graph.outEdges N.source → A)}
    (hC : N.IsUnambiguousCode adv A hacyc F (C : Set _)) :
    C.card ≤ (Fintype.card A) ^
      (((N.graph.forwardCutEdges W \ adv.vulnerable).card) +
        ((N.graph.forwardCutEdges W ∩ adv.vulnerable).card - 2 * adv.budget)) := by
  classical
  let E' := N.graph.forwardCutEdges W
  let U_cut := E' ∩ adv.vulnerable
  obtain ⟨K_drop, hKsub, hKcard⟩ :
      ∃ K_drop : Finset E, K_drop ⊆ U_cut ∧ K_drop.card = min U_cut.card (2 * adv.budget) :=
    Finset.exists_subset_card_eq (min_le_left _ _)
  let K_keep : Finset E := E' \ K_drop
  have hkeep_card : K_keep.card =
      (E' \ adv.vulnerable).card + (U_cut.card - 2 * adv.budget) := by
    have hKsubE' : K_drop ⊆ E' := hKsub.trans Finset.inter_subset_left
    have hpart : (E' \ adv.vulnerable).card + U_cut.card = E'.card := by
      simp [U_cut]
    rw [Finset.card_sdiff_of_subset hKsubE', hKcard]
    omega
  obtain ⟨hinj, hunamb⟩ := isUnambiguous_cutCleanOutput hT hW hC
  let proj : (E' → A) → (K_keep → A) := fun v e ↦ v ⟨e.val, (Finset.mem_sdiff.mp e.property).1⟩
  have hproj_inj : Set.InjOn proj ((cutCleanOutput N A hacyc F W) '' (C : Set _)) := by
    intro v₁ hv₁ v₂ hv₂ hpeq
    by_contra hne
    have hdisj := (AdversarialChannel.isUnambiguous_def _ _).mp hunamb hv₁ hv₂ hne
    obtain ⟨w, hw₁, hw₂⟩ := exists_mem_cutAdversaryChannel_inter A
      hKsub (hKcard ▸ min_le_right _ _)
      (fun e he ↦ congrFun hpeq ⟨e.val, Finset.mem_sdiff.mpr ⟨e.property, he⟩⟩)
    exact Set.disjoint_left.mp hdisj hw₁ hw₂
  have hcomp_inj : Set.InjOn (proj ∘ cutCleanOutput N A hacyc F W) (C : Set _) :=
    hproj_inj.comp hinj (Set.mapsTo_image _ _)
  have hcard_le : C.card ≤ Fintype.card (K_keep → A) := by
    rw [← Finset.card_univ (α := K_keep → A)]
    exact Finset.card_le_card_of_injOn (proj ∘ cutCleanOutput N A hacyc F W)
      (fun _ _ ↦ Finset.mem_univ _) hcomp_inj
  rw [Fintype.card_fun, Fintype.card_coe, hkeep_card] at hcard_le
  exact hcard_le

/-- **Multi-round Singleton Cut-Set Bound**: if `C` is an unambiguous `i`-round outer code for
`AdversarialChannel.pi (fun r ↦ N.transferChannel adv A hacyc (F r) (outEdges S) (inEdges T))`
under a family of per-round network codes `F : Fin i → N.NetworkCode A`, then for every forward cut
`W` separating `N.source` from `T`,
`C.card ≤ ((Fintype.card A) ^ (|(∂⁺W) \ U| + (|(∂⁺W) ∩ U| - 2 * t))) ^ i`. -/
theorem card_le_pow_forwardCut_pi [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic)
    {T : V} {W : Finset V} (hW : N.graph.IsForwardCut N.source T W)
    {i : ℕ} (F : Fin i → N.NetworkCode A)
    {C : Finset (Fin i → N.graph.outEdges N.source → A)}
    (hC : (AdversarialChannel.pi fun r ↦ N.transferChannel adv A hacyc (F r)
        (N.graph.outEdges N.source) (N.graph.inEdges T)).IsUnambiguous
      (C : Set _)) :
    C.card ≤ ((Fintype.card A) ^
      (((N.graph.forwardCutEdges W \ adv.vulnerable).card) +
        ((N.graph.forwardCutEdges W ∩ adv.vulnerable).card - 2 * adv.budget))) ^ i := by
  classical
  let E' := N.graph.forwardCutEdges W
  let U_cut := E' ∩ adv.vulnerable
  obtain ⟨K_drop, hKsub, hKcard⟩ :
      ∃ K_drop : Finset E, K_drop ⊆ U_cut ∧ K_drop.card = min U_cut.card (2 * adv.budget) :=
    Finset.exists_subset_card_eq (min_le_left _ _)
  let K_keep : Finset E := E' \ K_drop
  have hkeep_card : K_keep.card =
      (E' \ adv.vulnerable).card + (U_cut.card - 2 * adv.budget) := by
    have hKsubE' : K_drop ⊆ E' := hKsub.trans Finset.inter_subset_left
    have hpart : (E' \ adv.vulnerable).card + U_cut.card = E'.card := by
      simp [U_cut]
    rw [Finset.card_sdiff_of_subset hKsubE', hKcard]
    omega
  let proj : (Fin i → N.graph.outEdges N.source → A) → (Fin i → K_keep → A) :=
    fun x r e ↦ cutCleanOutput N A hacyc (F r) W (x r) ⟨e.val, (Finset.mem_sdiff.mp e.property).1⟩
  have hproj_inj : Set.InjOn proj (C : Set _) := by
    intro x hx y hy hpeq
    by_contra hne
    have hdisj := (AdversarialChannel.isUnambiguous_def _ _).mp hC hx hy hne
    have hpair : ∀ r : Fin i, ∃ w : E' → A,
        w ∈ cutAdversaryChannel N adv A W (cutCleanOutput N A hacyc (F r) W (x r)) ∧
          w ∈ cutAdversaryChannel N adv A W (cutCleanOutput N A hacyc (F r) W (y r)) := by
      intro r
      exact exists_mem_cutAdversaryChannel_inter A hKsub (hKcard ▸ min_le_right _ _)
        fun e he ↦ congrFun (congrFun hpeq r) ⟨e.val, Finset.mem_sdiff.mpr ⟨e.property, he⟩⟩
    choose w hw1 hw2 using hpair
    let z : Fin i → N.graph.inEdges T → A :=
      fun r e' ↦ decodeFromCut N A hacyc (F r) W (w r) e'.val
    have hzx : z ∈ (AdversarialChannel.pi fun r ↦ N.transferChannel adv A hacyc (F r)
        (N.graph.outEdges N.source) (N.graph.inEdges T)) x := by
      rw [AdversarialChannel.mem_pi_apply]
      exact fun r ↦ cutAdversaryChannel_bridge hW (hw1 r)
    have hzy : z ∈ (AdversarialChannel.pi fun r ↦ N.transferChannel adv A hacyc (F r)
        (N.graph.outEdges N.source) (N.graph.inEdges T)) y := by
      rw [AdversarialChannel.mem_pi_apply]
      exact fun r ↦ cutAdversaryChannel_bridge hW (hw2 r)
    exact Set.disjoint_left.mp hdisj hzx hzy
  have hcard_le : C.card ≤ Fintype.card (Fin i → K_keep → A) := by
    rw [← Finset.card_univ (α := Fin i → K_keep → A)]
    exact Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hproj_inj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe,
    hkeep_card] at hcard_le
  exact hcard_le

/-- **The Singleton Cut-Set Bound** (Kschischang–Ravagnani 2018, Theorem 67):
for every terminal `T ∈ N.terminals`, every forward cut `W` separating `N.source` from `T`, and
every finite alphabet `A` with `2 ≤ Fintype.card A`, the one-shot capacity satisfies
`N.oneShotCapacity adv A hacyc ≤ |(∂⁺W) \ U| + max 0 (|(∂⁺W) ∩ U| - 2 * t)`. -/
theorem singleton_cut_set_bound [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : AdversarialNetwork V E) (adv : RestrictedAdversary E) (A : Type*)
    [Fintype A] [Nonempty A] (hacyc : N.graph.IsAcyclic) (hA : 2 ≤ Fintype.card A)
    {T : V} (hT : T ∈ N.terminals) {W : Finset V} (hW : N.graph.IsForwardCut N.source T W) :
    N.oneShotCapacity adv A hacyc ≤
      ((N.graph.forwardCutEdges W \ adv.vulnerable).card : ℝ) +
        max (0 : ℝ) (((N.graph.forwardCutEdges W ∩ adv.vulnerable).card : ℝ) -
          2 * (adv.budget : ℝ)) := by
  obtain ⟨F, C, _, hcard, hC⟩ := exists_isUnambiguousCode_card_eq_maxCodeCard N adv A hacyc
  have hnat := card_le_pow_forwardCut N adv A hacyc hT hW hC
  rw [hcard] at hnat
  have hpos_m : (0 : ℝ) < N.maxCodeCard adv A hacyc := by
    exact_mod_cast one_le_maxCodeCard N adv A hacyc
  have hq1 : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  let exp : ℕ :=
    (N.graph.forwardCutEdges W \ adv.vulnerable).card +
      ((N.graph.forwardCutEdges W ∩ adv.vulnerable).card - 2 * adv.budget)
  have hpow : (N.maxCodeCard adv A hacyc : ℝ) ≤ (Fintype.card A : ℝ) ^ exp := by
    exact_mod_cast hnat
  have hlog : N.oneShotCapacity adv A hacyc ≤ (exp : ℝ) := by
    rw [oneShotCapacity_def]
    calc Real.logb (Fintype.card A) (N.maxCodeCard adv A hacyc)
        ≤ Real.logb (Fintype.card A) ((Fintype.card A : ℝ) ^ exp) :=
          Real.logb_le_logb_of_le hq1 hpos_m hpow
      _ = exp := by
          rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one]
  refine hlog.trans ?_
  have hsub : ((N.graph.forwardCutEdges W ∩ adv.vulnerable).card - 2 * adv.budget : ℕ) ≤
      max (0 : ℝ) (((N.graph.forwardCutEdges W ∩ adv.vulnerable).card : ℝ) -
        2 * (adv.budget : ℝ)) := by
    by_cases hle : 2 * adv.budget ≤ (N.graph.forwardCutEdges W ∩ adv.vulnerable).card
    · rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
      exact le_max_right _ _
    · have h0 : (N.graph.forwardCutEdges W ∩ adv.vulnerable).card - 2 * adv.budget = 0 := by
        omega
      rw [h0, Nat.cast_zero]
      exact le_max_left _ _
  push_cast [exp]
  linarith

end OuterCodesAndCutSetBound

end AdversarialNetwork

end InformationTheory
