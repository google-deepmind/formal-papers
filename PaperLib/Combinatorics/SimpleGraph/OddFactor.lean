module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.FinCases

/-!
# Spanning Odd-Degree Subgraphs and Component-Parity Characterization

This module defines spanning odd-degree subgraphs (often called *odd factors*) of a simple graph
`G : SimpleGraph V` and proves the classical parity theorem under standard Lean axioms: a finite
simple graph admits a spanning subgraph in which every vertex has odd degree if and only if every
connected component of `G` has even cardinality.

## Main definitions

- `PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph`: existence of a spanning subgraph `H` of `G`
  in which every vertex has a finite neighbor set of odd cardinality.
- `PaperLib.SimpleGraph.instDecidableHasOddDegreeSpanningSubgraph`: decidability on finite simple
  graphs with decidable adjacency via connected-component parity.

## Main results

- `PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph.mono`: monotonicity under spanning graph
  inclusion `G₁ ≤ G₂`.
- `PaperLib.SimpleGraph.HasOddDegreeSpanningSubgraph.iso_iff`: invariance under graph isomorphism
  `G ≃g H`.
- `PaperLib.SimpleGraph.hasOddDegreeSpanningSubgraph_iff_even_connectedComponent_card`: a finite
  simple graph admits a spanning odd-degree subgraph iff every connected component has even
  cardinality.
- `PaperLib.SimpleGraph.hasOddDegreeSpanningSubgraph_iff_even_card_filter_connectedComponent`:
  filtered-finset formulation of the connected-component parity characterization.

## References

- László Lovász and Michael D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  ISBN 978-0-8218-4759-6.
- László Babai, Anna Gál, and Avi Wigderson, *Superpolynomial lower bounds for monotone span
  programs*, Combinatorica **19** (1999), no. 3, 301–319, `doi:10.1007/s004930050058`.
* Bruno Cavalar, Mika Göös, Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov, *Monotone
  Circuit Complexity of Matching*, arXiv:2507.16105 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace SimpleGraph

/-- A simple graph `G` admits a *spanning odd-degree subgraph* (an *odd factor*) if there exists a
spanning subgraph `H` of `G` in which every vertex has finite odd degree. -/
def HasOddDegreeSpanningSubgraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : G.Subgraph, H.IsSpanning ∧
    ∀ v : V, (H.neighborSet v).Finite ∧ Odd (H.neighborSet v).ncard

/-- Characterization of `HasOddDegreeSpanningSubgraph`. -/
theorem hasOddDegreeSpanningSubgraph_iff {V : Type*} {G : SimpleGraph V} :
    HasOddDegreeSpanningSubgraph G ↔ ∃ H : G.Subgraph, H.IsSpanning ∧
      ∀ v : V, (H.neighborSet v).Finite ∧ Odd (H.neighborSet v).ncard :=
  Iff.rfl

private lemma subgraph_deg_eq {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) (v : V)
    [Fintype (H.neighborSet v)] : H.degree v = (H.neighborSet v).ncard := by
  rw [← _root_.SimpleGraph.Subgraph.finset_card_neighborSet_eq_degree,
    ← Set.ncard_eq_toFinset_card']

/-- Equivalence between finite odd `ncard` neighbor sets and odd subgraph degree under explicit
`Fintype` neighbor-set instances. -/
theorem hasOddDegree_iff_degree {V : Type*} {G : SimpleGraph V} (H : G.Subgraph)
    [∀ v, Fintype (H.neighborSet v)] :
    (∀ v : V, (H.neighborSet v).Finite ∧ Odd (H.neighborSet v).ncard) ↔
      ∀ v : V, Odd (H.degree v) :=
  ⟨fun h v ↦ by rw [subgraph_deg_eq]; exact (h v).2,
   fun h v ↦ ⟨(H.neighborSet v).toFinite, by rw [← subgraph_deg_eq]; exact h v⟩⟩

/-- Constructing `HasOddDegreeSpanningSubgraph` from a spanning subgraph with `Fintype` neighbor
sets and odd `H.degree v` at every vertex. -/
theorem hasOddDegreeSpanningSubgraph_of_degree {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} [∀ v, Fintype (H.neighborSet v)] (hspan : H.IsSpanning)
    (hodd : ∀ v : V, Odd (H.degree v)) : HasOddDegreeSpanningSubgraph G :=
  ⟨H, hspan, (hasOddDegree_iff_degree H).mpr hodd⟩

/-- Degree-based characterization of `HasOddDegreeSpanningSubgraph`. -/
theorem hasOddDegreeSpanningSubgraph_iff_degree {V : Type*} (G : SimpleGraph V) :
    HasOddDegreeSpanningSubgraph G ↔ ∃ H : G.Subgraph, H.IsSpanning ∧
      ∀ v : V, ∃ _ : Fintype (H.neighborSet v), Odd (H.degree v) := by
  refine ⟨fun ⟨H, hs, hd⟩ ↦ ⟨H, hs, fun v ↦ ?_⟩, fun ⟨H, hs, hd⟩ ↦ ⟨H, hs, fun v ↦ ?_⟩⟩
  · let _ : Finite (H.neighborSet v) := (hd v).1.to_subtype
    let _ := Fintype.ofFinite (H.neighborSet v)
    exact ⟨inferInstance, by rw [subgraph_deg_eq]; exact (hd v).2⟩
  · obtain ⟨_, hodd⟩ := hd v
    exact ⟨(H.neighborSet v).toFinite, by rw [← subgraph_deg_eq]; exact hodd⟩

/-- Monotonicity of `HasOddDegreeSpanningSubgraph` under spanning graph inclusion `G₁ ≤ G₂`. -/
theorem HasOddDegreeSpanningSubgraph.mono {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (hG : HasOddDegreeSpanningSubgraph G₁) : HasOddDegreeSpanningSubgraph G₂ := by
  obtain ⟨H, hspan, hdeg⟩ := hG
  exact ⟨⟨H.verts, H.Adj, fun hadj ↦ h (H.adj_sub hadj), H.edge_vert, H.symm⟩, hspan, hdeg⟩

private lemma hasOddDegreeSpanningSubgraph_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hG : HasOddDegreeSpanningSubgraph G) :
    HasOddDegreeSpanningSubgraph H := by
  obtain ⟨K, _, hdeg⟩ := hG
  let K' : H.Subgraph :=
    { verts := Set.univ,
      Adj := fun x y ↦ K.Adj (e.symm x) (e.symm y),
      adj_sub := fun hadj ↦ e.symm.map_rel_iff.mp (K.adj_sub hadj),
      edge_vert := fun _ ↦ Set.mem_univ _,
      symm := ⟨fun _ _ hadj ↦ K.adj_symm hadj⟩ }
  refine ⟨K', fun _ ↦ Set.mem_univ _, fun w ↦ ?_⟩
  rw [show K'.neighborSet w = e '' K.neighborSet (e.symm w) from by
    ext x
    simp only [_root_.SimpleGraph.Subgraph.mem_neighborSet, Set.mem_image, K']
    exact ⟨fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy⟩]
  exact ⟨(hdeg (e.symm w)).1.image e, by
    rw [Set.ncard_image_of_injective _ e.injective]
    exact (hdeg (e.symm w)).2⟩

/-- Invariance of `HasOddDegreeSpanningSubgraph` under graph isomorphism `G ≃g H`. -/
theorem HasOddDegreeSpanningSubgraph.iso_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    HasOddDegreeSpanningSubgraph G ↔ HasOddDegreeSpanningSubgraph H :=
  ⟨hasOddDegreeSpanningSubgraph_of_iso e, hasOddDegreeSpanningSubgraph_of_iso e.symm⟩

section ComponentParity

private def incCount {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (v : V) : ℕ :=
  (E.filter (v ∈ ·)).card

private lemma incCount_empty {V : Type*} [DecidableEq V] (v : V) :
    incCount (∅ : Finset (Sym2 V)) v = 0 := by simp [incCount]

private lemma odd_incCount_symmDiff_singleton {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) {e : Sym2 V} (v : V) (hv : v ∈ e) :
    Odd (incCount (symmDiff E {e}) v) ↔ ¬ Odd (incCount E v) := by
  classical
  have hfilt : (symmDiff E {e}).filter (v ∈ ·) = symmDiff (E.filter (v ∈ ·)) {e} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
    exact ⟨fun ⟨h, hxv⟩ ↦ h.imp (fun hx ↦ ⟨⟨hx.1, hxv⟩, hx.2⟩)
        (fun hx ↦ ⟨hx.1, fun hm ↦ hx.2 hm.1⟩),
      fun h ↦ h.elim (fun ⟨⟨hx, hxv⟩, hne⟩ ↦ ⟨Or.inl ⟨hx, hne⟩, hxv⟩)
        (fun ⟨hx, hm⟩ ↦ ⟨Or.inr ⟨hx, fun hE ↦ hm ⟨hE, hx ▸ hv⟩⟩, hx ▸ hv⟩)⟩
  simp only [incCount, hfilt]
  by_cases he : e ∈ E.filter (v ∈ ·)
  · rw [show symmDiff (E.filter (v ∈ ·)) {e} = (E.filter (v ∈ ·)).erase e from by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        exact ⟨fun h ↦ h.elim (fun hx ↦ ⟨hx.2, hx.1⟩) (fun hx ↦ (hx.2 (hx.1 ▸ he)).elim),
          fun ⟨hne, hx⟩ ↦ Or.inl ⟨hx, hne⟩⟩,
      ← Finset.card_erase_add_one he, Nat.odd_add_one, not_not]
  · rw [show symmDiff (E.filter (v ∈ ·)) {e} = insert e (E.filter (v ∈ ·)) from by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inr hx.1) (fun hx ↦ Or.inl hx.1),
          fun h ↦ h.elim (fun hx ↦ Or.inr ⟨hx, hx ▸ he⟩)
            (fun hx ↦ Or.inl ⟨hx, fun h' ↦ he (h' ▸ hx)⟩)⟩,
      Finset.card_insert_of_notMem he, Nat.odd_add_one]

private lemma incCount_symmDiff_singleton_of_notMem {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) {e : Sym2 V} (v : V) (hv : v ∉ e) :
    incCount (symmDiff E {e}) v = incCount E v := by
  rw [incCount, incCount, show (symmDiff E {e}).filter (v ∈ ·) = E.filter (v ∈ ·) from by
    ext x
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
    exact ⟨fun ⟨h, hxv⟩ ↦ ⟨h.elim And.left fun ⟨hx, _⟩ ↦ (hv (hx ▸ hxv)).elim, hxv⟩,
      fun ⟨hx, hxv⟩ ↦ ⟨Or.inl ⟨hx, fun hxe ↦ hv (hxe ▸ hxv)⟩, hxv⟩⟩]

private lemma parity_symmDiff_singleton {V : Type*} [DecidableEq V] (E : Finset (Sym2 V))
    {a b : V} (hab : a ≠ b) (v : V) :
    decide (Odd (incCount (symmDiff E {s(a, b)}) v)) =
      xor (decide (Odd (incCount E v))) (xor (decide (v = a)) (decide (v = b))) := by
  by_cases hva : v = a
  · subst hva
    have ho := odd_incCount_symmDiff_singleton E v (Sym2.mem_mk_left v b)
    by_cases h : Odd (incCount E v) <;> simp [ho, h, hab]
  · by_cases hvb : v = b
    · subst hvb
      have ho := odd_incCount_symmDiff_singleton E v (Sym2.mem_mk_right a v)
      by_cases h : Odd (incCount E v) <;> simp [ho, h, hva]
    · have hvnot : v ∉ s(a, b) := by simp [Sym2.mem_iff, hva, hvb]
      simp [incCount_symmDiff_singleton_of_notMem E v hvnot, hva, hvb]

private def toggleWalkEdges {V : Type*} [DecidableEq V] (E : Finset (Sym2 V))
    (es : List (Sym2 V)) : Finset (Sym2 V) :=
  es.foldr (fun e S ↦ symmDiff S {e}) E

private lemma toggleWalkEdges_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset)
    {a b : V} (w : G.Walk a b) : toggleWalkEdges E w.edges ⊆ G.edgeFinset := by
  induction w with
  | nil => simpa [toggleWalkEdges] using hE
  | cons hadj _ ih =>
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ih h1
    · rw [Finset.mem_singleton] at h1
      subst h1
      exact G.mem_edgeFinset.mpr hadj

private lemma parity_toggleWalkEdges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (E : Finset (Sym2 V)) {a b : V} (w : G.Walk a b) (v : V) :
    decide (Odd (incCount (toggleWalkEdges E w.edges) v)) =
      xor (decide (Odd (incCount E v))) (xor (decide (v = a)) (decide (v = b))) := by
  induction w with
  | nil =>
    rw [_root_.SimpleGraph.Walk.edges_nil, show toggleWalkEdges E [] = E from rfl]
    simp
  | cons hadj w' ih =>
    rename_i u x y
    change decide (Odd (incCount (symmDiff (toggleWalkEdges E w'.edges) {s(u, x)}) v)) = _
    rw [parity_symmDiff_singleton _ hadj.ne v, ih]
    cases decide (Odd (incCount E v)) <;> cases decide (v = u) <;> cases decide (v = x) <;>
      cases decide (v = y) <;> rfl

private lemma even_incCount_toggleWalkEdges_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (E : Finset (Sym2 V)) {a b : V} (hab : a ≠ b) (w : G.Walk a b) (v : V) :
    Even (incCount (toggleWalkEdges E w.edges) v) ↔
      if v = a ∨ v = b then ¬ Even (incCount E v) else Even (incCount E v) := by
  have hp : Odd (incCount (toggleWalkEdges E w.edges) v) ↔
      (xor (decide (Odd (incCount E v))) (xor (decide (v = a)) (decide (v = b))) = true) := by
    rw [← decide_eq_true_iff (p := Odd (incCount (toggleWalkEdges E w.edges) v)),
      parity_toggleWalkEdges]
  simp only [← Nat.not_odd_iff_even, hp]
  by_cases hva : v = a
  · subst hva; simp [hab]
  · by_cases hvb : v = b
    · subst hvb; simp [hab.symm]
    · simp [hva, hvb]

private def spanningSubgraphOfEdges {V : Type*} (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ G.edgeSet) : G.Subgraph where
  verts := Set.univ
  Adj u v := s(u, v) ∈ E
  adj_sub h := hE _ h
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

private lemma ncard_neighborSet_spanningSubgraphOfEdges {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, e ∈ G.edgeSet) (v : V) :
    ((spanningSubgraphOfEdges G E hE).neighborSet v).ncard = incCount E v := by
  let _ := Fintype.ofFinite V
  rw [show (spanningSubgraphOfEdges G E hE).neighborSet v =
      ↑(Finset.univ.filter fun w : V ↦ s(v, w) ∈ E) from by
        ext w; simp [spanningSubgraphOfEdges], Set.ncard_coe_finset, incCount]
  refine Finset.card_bij (fun w _ ↦ s(v, w)) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.congr_right.mp h) (fun e he ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_filter.mpr ⟨hw, Sym2.mem_mk_left v w⟩
  · rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
    exact ⟨Sym2.Mem.other hve, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [Sym2.other_spec hve] using heE⟩, Sym2.other_spec hve⟩

private lemma even_card_component_of_hasOddDegreeSpanningSubgraph {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : HasOddDegreeSpanningSubgraph G) (C : G.ConnectedComponent) :
    Even (Nat.card C.supp) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨H, _, hdeg⟩ := hG
  let HC : SimpleGraph C.supp := (H.induce C.supp).coe
  have hdegHC : ∀ u : C.supp, Odd (HC.degree u) := by
    intro u
    have himg : Subtype.val '' HC.neighborSet u = H.neighborSet u.val := by
      ext v
      simp only [HC, Set.mem_image, _root_.SimpleGraph.Subgraph.mem_neighborSet, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h.2.2, fun hv ↦
        ⟨C.mem_supp_of_adj_mem_supp u.property (H.adj_sub hv), u.property,
          C.mem_supp_of_adj_mem_supp u.property (H.adj_sub hv), hv⟩⟩
    rw [show HC.degree u = (H.neighborSet u.val).ncard by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
        _root_.SimpleGraph.ncard_neighborSet]]
    exact (hdeg u.val).2
  have hev := HC.even_card_odd_degree_vertices
  rwa [show Finset.univ.filter (fun u : C.supp ↦ Odd (HC.degree u)) = Finset.univ from by
    ext u; simp [hdegHC u], Finset.card_univ, ← Nat.card_eq_fintype_card] at hev

private lemma exists_odd_edgeFinset_of_even_components {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcomp : ∀ C : G.ConnectedComponent, Even (Nat.card C.supp)) :
    ∃ E : Finset (Sym2 V), E ⊆ G.edgeFinset ∧ ∀ v : V, Odd (incCount E v) := by
  classical
  have hstep : ∀ (n : ℕ) (E : Finset (Sym2 V)),
      (Finset.univ.filter fun v : V ↦ Even (incCount E v)).card = n → E ⊆ G.edgeFinset →
      (∀ C : G.ConnectedComponent, Even (Finset.univ.filter fun v : V ↦
        G.connectedComponentMk v = C ∧ Even (incCount E v)).card) →
      ∃ E' : Finset (Sym2 V), E' ⊆ G.edgeFinset ∧ ∀ v : V, Odd (incCount E' v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E hcard hsub hevC
      by_cases hn : n = 0
      · subst hn
        refine ⟨E, hsub, fun v ↦ Nat.not_even_iff_odd.mp fun hv ↦ ?_⟩
        have hpos : 0 < (Finset.univ.filter fun v : V ↦ Even (incCount E v)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
        omega
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (hcard ▸ Nat.pos_of_ne_zero hn)
        have ha_even : Even (incCount E a) := (Finset.mem_filter.mp ha).2
        let C := G.connectedComponentMk a
        let S_C := Finset.univ.filter fun v : V ↦
          G.connectedComponentMk v = C ∧ Even (incCount E v)
        have haSC : a ∈ S_C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ha_even⟩
        obtain ⟨k, hk⟩ := hevC C
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
          have hpos : 0 < S_C.card := Finset.card_pos.mpr ⟨a, haSC⟩
          have hk' : S_C.card = k + k := hk
          rw [Finset.card_erase_of_mem haSC]
          omega : 0 < (S_C.erase a).card)
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        have hbSC := Finset.mem_filter.mp (Finset.mem_erase.mp hb).2
        have hb_even : Even (incCount E b) := hbSC.2.2
        obtain ⟨w⟩ : G.Reachable a b :=
          _root_.SimpleGraph.ConnectedComponent.exact hbSC.2.1.symm
        let E₁ := toggleWalkEdges E w.edges
        have hflip : ∀ v : V, Even (incCount E₁ v) ↔
            if v = a ∨ v = b then ¬ Even (incCount E v) else Even (incCount E v) :=
          fun v ↦ even_incCount_toggleWalkEdges_iff E hba.symm w v
        have hupd : ∀ (Q : V → Prop) [DecidablePred Q], Q a → Q b →
            (Finset.univ.filter fun v : V ↦ Q v ∧ Even (incCount E₁ v)) =
            ((Finset.univ.filter fun v : V ↦ Q v ∧ Even (incCount E v)).erase a).erase b := by
          intro Q _ hQa hQb
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hflip v]
          by_cases hva : v = a <;> by_cases hvb : v = b
          · exact (hba (hvb.symm.trans hva)).elim
          · subst hva; simp [hQa, ha_even]
          · subst hvb; simp [hQb, hb_even, hba]
          · simp [hva, hvb]
        let S := Finset.univ.filter fun v : V ↦ Even (incCount E v)
        have hS₁ : (Finset.univ.filter fun v : V ↦ Even (incCount E₁ v)) = (S.erase a).erase b := by
          simpa only [true_and] using hupd (fun _ ↦ True) trivial trivial
        have hcard₁ : (Finset.univ.filter fun v : V ↦ Even (incCount E₁ v)).card < n := by
          have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_even⟩
          rw [← hcard, hS₁]
          exact Finset.card_erase_le.trans_lt (Finset.card_erase_lt_of_mem haS)
        refine ih _ hcard₁ E₁ rfl (toggleWalkEdges_subset hsub w) fun C' ↦ ?_
        by_cases hC' : C' = C
        · rw [hC', hupd (fun v ↦ G.connectedComponentMk v = C) rfl hbSC.2.1]
          change Even ((S_C.erase a).erase b).card
          rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem haSC]
          have hk' : S_C.card = k + k := hk
          exact ⟨k - 1, by omega⟩
        · convert hevC C' using 2
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hflip v]
          by_cases hva : v = a
          · subst hva
            simp [show G.connectedComponentMk v ≠ C' from fun h ↦ hC' h.symm]
          · by_cases hvb : v = b
            · subst hvb
              simp [show G.connectedComponentMk v ≠ C' from fun h ↦ hC' (hbSC.2.1 ▸ h.symm)]
            · simp [hva, hvb]
  refine hstep (Finset.univ.filter fun v : V ↦ Even (incCount (∅ : Finset (Sym2 V)) v)).card
    ∅ rfl (Finset.empty_subset _) fun C ↦ ?_
  convert hcomp C using 1
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
    (Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = C) (fun v ↦ by simp)]
  congr 1
  ext v
  simp [incCount_empty]

/-- **Connected-component parity theorem**: a finite simple graph admits a spanning odd-degree
subgraph if and only if every connected component has even cardinality. -/
theorem hasOddDegreeSpanningSubgraph_iff_even_connectedComponent_card {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    HasOddDegreeSpanningSubgraph G ↔ ∀ C : G.ConnectedComponent, Even (Nat.card C.supp) := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨even_card_component_of_hasOddDegreeSpanningSubgraph G, fun hcomp ↦ ?_⟩
  obtain ⟨E, hsub, hodd⟩ := exists_odd_edgeFinset_of_even_components G hcomp
  have hE : ∀ e ∈ E, e ∈ G.edgeSet := fun e he ↦ G.mem_edgeFinset.mp (hsub he)
  refine ⟨spanningSubgraphOfEdges G E hE, fun _ ↦ Set.mem_univ _, fun v ↦ ⟨Set.toFinite _, ?_⟩⟩
  rw [ncard_neighborSet_spanningSubgraphOfEdges]
  exact hodd v

/-- Filtered-finset variant of the connected-component parity characterization. -/
theorem hasOddDegreeSpanningSubgraph_iff_even_card_filter_connectedComponent {V : Type*}
    [Fintype V] (G : SimpleGraph V) :
    HasOddDegreeSpanningSubgraph G ↔
      ∀ C : G.ConnectedComponent,
        Even (let _ := Classical.decEq G.ConnectedComponent
          (Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = C).card) := by
  classical
  rw [hasOddDegreeSpanningSubgraph_iff_even_connectedComponent_card]
  refine forall_congr' fun C ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
    (Finset.univ.filter fun v : V ↦ G.connectedComponentMk v = C) (fun v ↦ by simp)]

/-- Decidability of `HasOddDegreeSpanningSubgraph` on finite simple graphs with decidable
equality and adjacency, via component-cardinality parity. -/
instance instDecidableHasOddDegreeSpanningSubgraph {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Decidable (HasOddDegreeSpanningSubgraph G) :=
  decidable_of_iff
    (∀ C : G.ConnectedComponent, Even (Finset.univ.filter fun v : V ↦ v ∈ C.supp).card)
    (by
      rw [hasOddDegreeSpanningSubgraph_iff_even_connectedComponent_card]
      refine forall_congr' fun C ↦ ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
        (Finset.univ.filter fun v : V ↦ v ∈ C.supp) (fun v ↦ by simp)])

end ComponentParity

section SanityCheck

private lemma k2_hasOddDegree_and_k3_not :
    HasOddDegreeSpanningSubgraph (_root_.SimpleGraph.completeGraph (Fin 2)) ∧
      ¬ HasOddDegreeSpanningSubgraph (_root_.SimpleGraph.completeGraph (Fin 3)) := by
  refine ⟨⟨⊤, fun _ ↦ Set.mem_univ _, fun v ↦ ⟨Set.toFinite _, ?_⟩⟩, ?_⟩
  · simp only [_root_.SimpleGraph.completeGraph_eq_top,
      _root_.SimpleGraph.Subgraph.neighborSet_top, _root_.SimpleGraph.neighborSet_top,
      Set.finite_singleton, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin,
      Set.ncard_singleton, Nat.add_one_sub_one, odd_one]
  · rw [hasOddDegreeSpanningSubgraph_iff_even_connectedComponent_card]
    intro h
    have hSupp : ((_root_.SimpleGraph.completeGraph (Fin 3)).connectedComponentMk 0).supp =
        Set.univ := by
      ext x
      simp only [_root_.SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true,
        _root_.SimpleGraph.ConnectedComponent.eq]
      by_cases hx : x = 0
      · subst hx; exact _root_.SimpleGraph.Reachable.refl 0
      · exact _root_.SimpleGraph.Adj.reachable
          (G := _root_.SimpleGraph.completeGraph (Fin 3)) hx
    have hEven := h ((_root_.SimpleGraph.completeGraph (Fin 3)).connectedComponentMk 0)
    rw [hSupp, Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hEven
    exact absurd hEven (by decide)

end SanityCheck

end SimpleGraph

end PaperLib
