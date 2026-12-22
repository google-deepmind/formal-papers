module

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.GraphFactor.LovaszViolator
public import TauCeti.Combinatorics.Graph.Connectivity.Component

import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic.Linarith

/-!
# Barrier Decomposition and Lovász's Sufficiency Bridge on Multigraphs

This module completes the Tutte-gadget reduction for Lovász's parity `(g, f)`-factor theorem
on finite multigraphs (allowing loops and parallel edges) under standard Lean axioms. Starting from
a reduced Tutte violator `U` of `Graph.lovaszGadgetGraph G o g f` (from `LovaszViolator`), we
construct disjoint vertex subsets `S, T : Finset V(G)` and classify every connected component of
`lovaszGadgetGraph G o g f - U` into:

* singleton independent-fiber components over `T` (contributing `∑ v ∈ T, g v` odd components),
* even-order clique components over `T` of size `f v - g v ≡ 0 [MOD 2]`,
* singleton `(S, T)` cross-dart components (contributing `G.betweenEdgeCount S' T'` odd
  components),
* size-`2` opposite-dart components inside `S`, and
* residual `W`-components in `1`-to-`1` correspondence with connected components `C` of
  `G - (S ∪ T)`, whose vertex parity matches `∑_{v ∈ C} f v + e_G(V(C), T) [MOD 2]`.

Combined with `SimpleGraph.tutte` and `Graph.degree_factorOfLovaszGadgetSubgraph_bounds_and_modEq`,
this yields `Graph.exists_isSpanningSubgraph_degree_bounds_of_lovasz` unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with concrete
parallel-edge `Graph.banana` parity-factor witnesses.

## Main declarations

* `Graph.exists_lovaszViolator_of_isTutteViolator`: extracts disjoint `S, T : Finset V(G)` with
  negative Lovász margin from any Tutte violator of `Graph.lovaszGadgetGraph G o g f` whenever
  `g ≤ f` and `g ≡ f [MOD 2]`.
* `Graph.exists_isSpanningSubgraph_degree_bounds_of_lovasz`: constructs a spanning subgraph
  `F ≤s G` satisfying `g v ≤ F.degree v.1 ≤ f v` and `F.degree v.1 ≡ f v [MOD 2]` from
  Lovász's non-negative margin condition on every finite multigraph `G` with `g ≤ f` and
  `g ≡ f [MOD 2]`.
* `Graph.banana_satisfiesLovaszGFCondition_iff`, `Graph.hasGFParityFactor_of_lovasz_banana`:
  concrete parallel-edge `Graph.banana` sufficiency and threshold witnesses.

## References

* Mateja Šajna, Andrew Wagner, *$\ell$-covering $k$-hypergraphs are quasi-eulerian*,
  arXiv:2101.11165 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph Sym2

universe u v

namespace Graph

/-! ### Private Combinatorial and Dart-Bijection Helpers -/

section Helpers

variable {α : Type u} {β : Type v}

private theorem even_ncard_of_involutive {γ : Type*} {s : Set γ} (hs : s.Finite)
    (f : γ → γ) (hf_mem : ∀ x ∈ s, f x ∈ s) (hf_inv : ∀ x ∈ s, f (f x) = x)
    (hf_ne : ∀ x ∈ s, f x ≠ x) : Even s.ncard := by
  suffices ∀ n : ℕ, ∀ t : Set γ, t.Finite → t.ncard = n →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → Even n from
    this s.ncard s hs rfl hf_mem hf_inv hf_ne
  intro n
  refine Nat.strongRecOn n fun n ih t ht hcard hmem hinv hne ↦ ?_
  rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Set.ncard_empty] at hcard; subst hcard; exact ⟨0, rfl⟩
  · let p : Set γ := {x, f x}
    have hp_sub : p ⊆ t := by rintro y (rfl | rfl); exacts [hx, hmem x hx]
    have hp_card : p.ncard = 2 := Set.ncard_pair (hne x hx).symm
    let t' : Set γ := t \ p
    have ht'_fin : t'.Finite := ht.sdiff
    have hsum : t'.ncard + 2 = n := by
      rw [← hp_card, ← Set.ncard_union_eq Set.disjoint_sdiff_left ht'_fin (Set.toFinite p),
        Set.sdiff_union_of_subset hp_sub, hcard]
    have ht'_mem : ∀ y ∈ t', f y ∈ t' := by
      refine fun y ⟨hyt, hyp⟩ ↦ ⟨hmem y hyt, ?_⟩
      rintro (hfx | hffx)
      · exact hyp (Or.inr (show y = f x by rw [← hinv y hyt, hfx]))
      · exact hyp (Or.inl (show y = x by rw [← hinv y hyt, hffx, hinv x hx]))
    obtain ⟨r, hr⟩ := ih t'.ncard (by omega) t' ht'_fin rfl ht'_mem
      (fun y hy ↦ hinv y hy.1) (fun y hy ↦ hne y hy.1)
    exact ⟨r + 1, by omega⟩

private theorem ncard_biUnion_finset {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

private theorem ncard_lovaszGadgetFiber {G : Graph α β} {g f : V(G) → ℕ}
    (hgf : ∀ v : V(G), g v ≤ f v) (v : V(G)) :
    (G.lovaszGadgetFiber g f v).ncard = f v := by
  let φ : Fin (g v) ⊕ Fin (f v - g v) → LovaszGadgetVert G g f := fun a ↦ .inl ⟨v, a⟩
  have hφ_inj : Function.Injective φ := fun _ _ h ↦
    eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
  have him : G.lovaszGadgetFiber g f v = Set.range φ := by
    ext x
    simp only [φ, mem_lovaszGadgetFiber_iff, Set.mem_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  rw [him, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm,
    Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, Fintype.card_fin]
  have hle := hgf v
  omega

private theorem ncard_lovaszGadgetDarts {G : Graph α β} [Finite E(G)] (o : G.Orientation)
    (g f : V(G) → ℕ) (v : V(G)) :
    (G.lovaszGadgetDarts o g f v).ncard = G.degree v.val := by
  let D : Set (E(G) × Bool) := {d | lovaszGadgetDartVert o d = v}
  have hD_eq : D = {d : E(G) × Bool | lovaszGadgetDartVert o d = v ∧ d.1.val ∈ E(G)} := by
    ext d; simp [D]
  have him : G.lovaszGadgetDarts o g f v =
      (fun d : E(G) × Bool ↦ (.inr d : LovaszGadgetVert G g f)) '' D := by
    ext x
    simp only [mem_lovaszGadgetDarts_iff, Set.mem_image, D, Set.mem_ofPred_eq]
    exact ⟨fun ⟨d, hx, hd⟩ ↦ ⟨d, hd, hx.symm⟩, fun ⟨d, hd, hx⟩ ↦ ⟨d, hx.symm, hd⟩⟩
  rw [him, Set.ncard_image_of_injective _ Sum.inr_injective, hD_eq,
    ncard_lovaszGadgetDartVert_eq_degree_restrict o E(G) v, G.restrict_self]

private noncomputable def betweenEdgeSetEquivDarts {G : Graph α β} (o : G.Orientation)
    {A B : Set α} (hAB : Disjoint A B) :
    {d : E(G) × Bool | (lovaszGadgetDartVert o d).val ∈ A ∧
      (lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val ∈ B} ≃ G.betweenEdgeSet A B := by
  let D := {d : E(G) × Bool | (lovaszGadgetDartVert o d).val ∈ A ∧
    (lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val ∈ B}
  let φ : D → G.betweenEdgeSet A B := fun d ↦
    ⟨d.val.1.val, (G.mem_betweenEdgeSet_iff A B d.val.1.val).mpr
      ⟨_, d.property.1, _, d.property.2, isLink_lovaszGadgetDartVert o d.val⟩⟩
  refine Equiv.ofBijective φ ⟨fun d₁ d₂ heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have he_val : d₁.val.1.val = d₂.val.1.val :=
      congrArg (Subtype.val : G.betweenEdgeSet A B → β) heq
    have he_eq : d₁.val.1 = d₂.val.1 := Subtype.ext he_val
    by_cases hb : d₁.val.2 = d₂.val.2
    · exact Subtype.ext (Prod.ext he_eq hb)
    · exfalso
      have hsymm : d₂.val = lovaszGadgetDartSymm d₁.val := by
        rcases d₁ with ⟨⟨e₁, b₁⟩, h₁⟩
        rcases d₂ with ⟨⟨e₂, b₂⟩, h₂⟩
        have he' : e₁ = e₂ := he_eq
        subst he'
        cases b₁ <;> cases b₂ <;> simp_all [lovaszGadgetDartSymm_def]
      have hA : (lovaszGadgetDartVert o (lovaszGadgetDartSymm d₁.val)).val ∈ A := by
        simpa only [← hsymm] using d₂.property.1
      exact Set.disjoint_left.mp hAB hA d₁.property.2
  · obtain ⟨x, hxA, y, hyB, hl⟩ := (G.mem_betweenEdgeSet_iff A B e).mp he
    let e' : E(G) := ⟨e, hl.edge_mem⟩
    rcases hl.eq_and_eq_or_eq_and_eq (o.isLink e') with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨⟨(e', false), ?_, ?_⟩, Subtype.ext rfl⟩
      · simpa only [lovaszGadgetDartVert_false, ← hx] using hxA
      · simpa only [lovaszGadgetDartSymm_def, Bool.not_false, lovaszGadgetDartVert_true, ← hy]
          using hyB
    · refine ⟨⟨(e', true), ?_, ?_⟩, Subtype.ext rfl⟩
      · simpa only [lovaszGadgetDartVert_true, ← hx] using hxA
      · simpa only [lovaszGadgetDartSymm_def, Bool.not_true, lovaszGadgetDartVert_false, ← hy]
          using hyB

private theorem ncard_darts_between_eq {G : Graph α β} (o : G.Orientation)
    {A B : Set α} (hAB : Disjoint A B) :
    {d : E(G) × Bool | (lovaszGadgetDartVert o d).val ∈ A ∧
      (lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val ∈ B}.ncard =
          G.betweenEdgeCount A B := by
  rw [betweenEdgeCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (betweenEdgeSetEquivDarts o hAB)

end Helpers

/-! ### Barrier Partition and Component Correspondence -/

section BarrierProof

variable {α : Type u} {β : Type v}

private structure ReducedCut {G : Graph α β} (o : G.Orientation) (g f : V(G) → ℕ) where
  S : Finset V(G)
  T : Finset V(G)
  U : Set (LovaszGadgetVert G g f)
  disj : Disjoint S T
  onS : ∀ v ∈ S, G.lovaszGadgetFiber g f v ⊆ U ∧ Disjoint U (G.lovaszGadgetDarts o g f v)
  onT : ∀ v ∈ T, ¬ G.lovaszGadgetFiber g f v ⊆ U ∧ G.lovaszGadgetDarts o g f v ⊆ U ∧
    Disjoint U (G.lovaszGadgetFiber g f v)
  onW : ∀ v : V(G), v ∉ S → v ∉ T → ¬ G.lovaszGadgetFiber g f v ⊆ U ∧
    ¬ G.lovaszGadgetDarts o g f v ⊆ U ∧ Disjoint U (G.lovaszGadgetFiber g f v) ∧
    Disjoint U (G.lovaszGadgetDarts o g f v)

private theorem ReducedCut.notMem_U_of_fiber_notS {G : Graph α β} {o : G.Orientation}
    {g f : V(G) → ℕ} (rc : ReducedCut o g f) {v : V(G)} (hvS : v ∉ rc.S)
    (a : Fin (g v) ⊕ Fin (f v - g v)) : (.inl ⟨v, a⟩ : LovaszGadgetVert G g f) ∉ rc.U := by
  by_cases hvT : v ∈ rc.T
  · exact fun hu ↦ Set.disjoint_left.mp (rc.onT v hvT).2.2 hu
      ((mem_lovaszGadgetFiber_iff G g f v _).mpr ⟨a, rfl⟩)
  · exact fun hu ↦ Set.disjoint_left.mp (rc.onW v hvS hvT).2.2.1 hu
      ((mem_lovaszGadgetFiber_iff G g f v _).mpr ⟨a, rfl⟩)

private theorem ReducedCut.notMem_U_of_dart_notT {G : Graph α β} {o : G.Orientation}
    {g f : V(G) → ℕ} (rc : ReducedCut o g f) {d : E(G) × Bool}
    (hdT : lovaszGadgetDartVert o d ∉ rc.T) : (.inr d : LovaszGadgetVert G g f) ∉ rc.U := by
  by_cases hdS : lovaszGadgetDartVert o d ∈ rc.S
  · exact fun hu ↦ Set.disjoint_left.mp (rc.onS _ hdS).2 hu
      ((mem_lovaszGadgetDarts_iff G o g f _ _).mpr ⟨d, rfl, rfl⟩)
  · exact fun hu ↦ Set.disjoint_left.mp (rc.onW _ hdS hdT).2.2.2 hu
      ((mem_lovaszGadgetDarts_iff G o g f _ _).mpr ⟨d, rfl, rfl⟩)

private theorem ReducedCut.ncard_U_eq {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {o : G.Orientation} {g f : V(G) → ℕ} (hgf : ∀ v : V(G), g v ≤ f v)
    (rc : ReducedCut o g f) :
    rc.U.ncard = (∑ v ∈ rc.S, f v) + ∑ v ∈ rc.T, G.degree v.val := by
  have hunion : rc.U = (⋃ v ∈ rc.S, G.lovaszGadgetFiber g f v) ∪
      (⋃ v ∈ rc.T, G.lovaszGadgetDarts o g f v) := by
    ext x
    constructor
    · intro hxU
      cases hx : x with
      | inl p =>
        rcases p with ⟨v, a⟩
        by_cases hvS : v ∈ rc.S
        · exact .inl (Set.mem_iUnion₂.mpr ⟨v, hvS,
            (mem_lovaszGadgetFiber_iff G g f v _).mpr ⟨a, rfl⟩⟩)
        · exact (rc.notMem_U_of_fiber_notS hvS a (hx ▸ hxU)).elim
      | inr d =>
        by_cases hdT : lovaszGadgetDartVert o d ∈ rc.T
        · exact .inr (Set.mem_iUnion₂.mpr ⟨lovaszGadgetDartVert o d, hdT,
            (mem_lovaszGadgetDarts_iff G o g f _ _).mpr ⟨d, rfl, rfl⟩⟩)
        · exact (rc.notMem_U_of_dart_notT hdT (hx ▸ hxU)).elim
    · rintro (hx | hx)
      · obtain ⟨v, hvS, hvx⟩ := Set.mem_iUnion₂.mp hx; exact (rc.onS v hvS).1 hvx
      · obtain ⟨v, hvT, hvx⟩ := Set.mem_iUnion₂.mp hx; exact (rc.onT v hvT).2.1 hvx
  have hdisj_LR : Disjoint (⋃ v ∈ rc.S, G.lovaszGadgetFiber g f v)
      (⋃ v ∈ rc.T, G.lovaszGadgetDarts o g f v) :=
    Set.disjoint_left.mpr fun _ hxL hxR ↦ by
      obtain ⟨v₁, -, h1⟩ := Set.mem_iUnion₂.mp hxL
      obtain ⟨v₂, -, h2⟩ := Set.mem_iUnion₂.mp hxR
      obtain ⟨_, h1⟩ := (mem_lovaszGadgetFiber_iff G g f v₁ _).mp h1
      obtain ⟨_, h2, _⟩ := (mem_lovaszGadgetDarts_iff G o g f v₂ _).mp h2
      rw [h1] at h2; cases h2
  have hdisj_S : (rc.S : Set V(G)).PairwiseDisjoint (G.lovaszGadgetFiber g f) :=
    fun v₁ _ v₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, rfl⟩ := (mem_lovaszGadgetFiber_iff G g f v₁ _).mp h1
      obtain ⟨_, h2⟩ := (mem_lovaszGadgetFiber_iff G g f v₂ _).mp h2
      exact hne (Sigma.mk.inj (Sum.inl.inj h2)).1
  have hdisj_T : (rc.T : Set V(G)).PairwiseDisjoint (G.lovaszGadgetDarts o g f) :=
    fun v₁ _ v₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, rfl, hd₁⟩ := (mem_lovaszGadgetDarts_iff G o g f v₁ _).mp h1
      obtain ⟨_, h2, hd₂⟩ := (mem_lovaszGadgetDarts_iff G o g f v₂ _).mp h2
      obtain rfl := Sum.inr.inj h2
      exact hne (hd₁.symm.trans hd₂)
  rw [hunion, Set.ncard_union_eq hdisj_LR
      (rc.S.finite_toSet.biUnion fun _ _ ↦ Set.toFinite _)
      (rc.T.finite_toSet.biUnion fun _ _ ↦ Set.toFinite _),
    ncard_biUnion_finset rc.S _ hdisj_S (fun _ _ ↦ Set.toFinite _),
    ncard_biUnion_finset rc.T _ hdisj_T (fun _ _ ↦ Set.toFinite _)]
  congr 1
  · exact Finset.sum_congr rfl fun v _ ↦ ncard_lovaszGadgetFiber hgf v
  · exact Finset.sum_congr rfl fun v _ ↦ ncard_lovaszGadgetDarts o g f v

private theorem ReducedCut.supp_R {G : Graph α β} {o : G.Orientation} {g f : V(G) → ℕ}
    (rc : ReducedCut o g f) {v : V(G)} (hvT : v ∈ rc.T) (i : Fin (g v)) :
    let HU := ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).coe
    let z : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts :=
      ⟨.inl ⟨v, .inl i⟩, Set.mem_univ _, rc.notMem_U_of_fiber_notS
        (Finset.disjoint_right.mp rc.disj hvT) (.inl i)⟩
    (HU.connectedComponentMk z).supp = {z} := by
  intro HU z
  ext w
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
  constructor
  · intro hw
    obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact hw.symm
    cases walk with
    | nil => rfl
    | @cons _ y _ hadj _ =>
      exfalso
      change ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).Adj z.val y.val at hadj
      rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj] at hadj
      cases hy : y.val with
      | inl q =>
        have h' := (lovaszGadgetGraph_adj_inl_inl G o g f ⟨v, .inl i⟩ q).mp (hy ▸ hadj.2.2.2.2)
        simp at h'
      | inr d =>
        have hd : lovaszGadgetDartVert o d = v :=
          (lovaszGadgetGraph_adj_inl_inr G o g f ⟨v, .inl i⟩ d).mp (hy ▸ hadj.2.2.2.2)
        exact y.property.2 (hy ▸ (rc.onT v hvT).2.1
          ((mem_lovaszGadgetDarts_iff G o g f v _).mpr ⟨d, rfl, hd⟩))
  · rintro rfl; rfl

private theorem ReducedCut.even_supp_P {G : Graph α β} {o : G.Orientation} {g f : V(G) → ℕ}
    (hgf : ∀ v : V(G), g v ≤ f v) (hpar : ∀ v : V(G), g v ≡ f v [MOD 2])
    (rc : ReducedCut o g f) {v : V(G)} (hvT : v ∈ rc.T) (j : Fin (f v - g v)) :
    let HU := ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).coe
    let z : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts :=
      ⟨.inl ⟨v, .inr j⟩, Set.mem_univ _, rc.notMem_U_of_fiber_notS
        (Finset.disjoint_right.mp rc.disj hvT) (.inr j)⟩
    Even (HU.connectedComponentMk z).supp.ncard := by
  intro HU z
  let P_set : Set ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts :=
    {w | ∃ k : Fin (f v - g v), w.val = .inl ⟨v, .inr k⟩}
  have hsupp_eq : (HU.connectedComponentMk z).supp = P_set := by
    ext w
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    constructor
    · intro hw
      obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact hw.symm
      suffices ∀ {a b : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts},
          HU.Walk a b → a ∈ P_set → b ∈ P_set from this walk ⟨j, rfl⟩
      intro a b walk ha
      induction walk with
      | nil => exact ha
      | @cons a b c hadj _ ih =>
        apply ih
        obtain ⟨k, hka⟩ := ha
        change ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).Adj a.val b.val at hadj
        rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj] at hadj
        cases hb : b.val with
        | inl q =>
          have h' := (lovaszGadgetGraph_adj_inl_inl G o g f ⟨v, .inr k⟩ q).mp
            (hka ▸ hb ▸ hadj.2.2.2.2)
          rcases q with ⟨vq, aq⟩
          have hvq : vq = v := h'.1.symm
          subst hvq
          rcases aq with iq | kq
          · simp at h'
          · exact ⟨kq, hb⟩
        | inr d =>
          have hd : lovaszGadgetDartVert o d = v :=
            (lovaszGadgetGraph_adj_inl_inr G o g f ⟨v, .inr k⟩ d).mp (hka ▸ hb ▸ hadj.2.2.2.2)
          exact (b.property.2 (hb ▸ (rc.onT v hvT).2.1
            ((mem_lovaszGadgetDarts_iff G o g f v _).mpr ⟨d, rfl, hd⟩))).elim
    · rintro ⟨k, hk⟩
      by_cases hkj : k = j
      · subst hkj; exact congrArg HU.connectedComponentMk (Subtype.ext hk)
      · have hadj : HU.Adj w z := by
          change ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).Adj w.val z.val
          rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
          refine ⟨trivial, w.property.2, trivial, z.property.2, ?_⟩
          rw [hk]
          exact ⟨rfl, fun h ↦ hkj (Sum.inr.inj (eq_of_heq (Sigma.mk.inj h).2)), rfl, rfl⟩
        exact SimpleGraph.ConnectedComponent.sound hadj.reachable
  let φ : Fin (f v - g v) → ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts :=
    fun k ↦ ⟨.inl ⟨v, .inr k⟩, Set.mem_univ _, rc.notMem_U_of_fiber_notS
      (Finset.disjoint_right.mp rc.disj hvT) (.inr k)⟩
  have hφ_inj : Function.Injective φ := fun _ _ h ↦
    Sum.inr.inj (eq_of_heq (Sigma.mk.inj (Sum.inl.inj (congrArg Subtype.val h))).2)
  have hP_eq : P_set = Set.range φ := by
    ext w
    simp only [P_set, Set.mem_ofPred_eq, Set.mem_range, φ]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk.symm⟩⟩
  have hcard : (HU.connectedComponentMk z).supp.ncard = f v - g v := by
    rw [hsupp_eq, hP_eq, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard, Nat.even_iff]
  have hle := hgf v; have hp : g v % 2 = f v % 2 := hpar v; omega

private theorem ReducedCut.supp_ST {G : Graph α β} {o : G.Orientation} {g f : V(G) → ℕ}
    (rc : ReducedCut o g f) {d : E(G) × Bool} (hdS : lovaszGadgetDartVert o d ∈ rc.S)
    (hdT : lovaszGadgetDartVert o (lovaszGadgetDartSymm d) ∈ rc.T) :
    let HU := ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).coe
    let z : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts :=
      ⟨.inr d, Set.mem_univ _, rc.notMem_U_of_dart_notT (Finset.disjoint_left.mp rc.disj hdS)⟩
    (HU.connectedComponentMk z).supp = {z} := by
  intro HU z
  ext w
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
  constructor
  · intro hw
    obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact hw.symm
    cases walk with
    | nil => rfl
    | @cons _ y _ hadj _ =>
      exfalso
      change ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).Adj z.val y.val at hadj
      rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj] at hadj
      cases hy : y.val with
      | inl p =>
        rcases p with ⟨vp, ap⟩
        have hp : vp = lovaszGadgetDartVert o d :=
          ((lovaszGadgetGraph_adj_inr_inl G o g f d ⟨vp, ap⟩).mp (hy ▸ hadj.2.2.2.2)).symm
        subst hp
        exact y.property.2 (hy ▸ (rc.onS _ hdS).1
            ((mem_lovaszGadgetFiber_iff G g f _ _).mpr ⟨ap, rfl⟩))
      | inr d₂ =>
        have hd₂ : d₂ = lovaszGadgetDartSymm d :=
          (lovaszGadgetGraph_adj_inr_inr G o g f d d₂).mp (hy ▸ hadj.2.2.2.2)
        exact y.property.2 (hy ▸ (rc.onT _ hdT).2.1
          ((mem_lovaszGadgetDarts_iff G o g f _ _).mpr ⟨d₂, rfl, hd₂ ▸ rfl⟩))
  · rintro rfl; rfl

private theorem ReducedCut.even_supp_SS {G : Graph α β} {o : G.Orientation} {g f : V(G) → ℕ}
    (rc : ReducedCut o g f) {d : E(G) × Bool} (hdS : lovaszGadgetDartVert o d ∈ rc.S)
    (hdS' : lovaszGadgetDartVert o (lovaszGadgetDartSymm d) ∈ rc.S) :
    let HU := ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).coe
    let z : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts :=
      ⟨.inr d, Set.mem_univ _, rc.notMem_U_of_dart_notT (Finset.disjoint_left.mp rc.disj hdS)⟩
    Even (HU.connectedComponentMk z).supp.ncard := by
  intro HU z
  let z' : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts :=
    ⟨.inr (lovaszGadgetDartSymm d), Set.mem_univ _,
      rc.notMem_U_of_dart_notT (Finset.disjoint_left.mp rc.disj hdS')⟩
  have hsupp : (HU.connectedComponentMk z).supp = {z, z'} := by
    ext w
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hw
      obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.exact hw.symm
      suffices ∀ {a b : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts},
          HU.Walk a b → (a = z ∨ a = z') → (b = z ∨ b = z') from this walk (.inl rfl)
      intro a b walk ha
      induction walk with
      | nil => exact ha
      | @cons a b c hadj _ ih =>
        apply ih
        change ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).Adj a.val b.val at hadj
        rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj] at hadj
        rcases ha with rfl | rfl
        · cases hb : b.val with
          | inl p =>
            rcases p with ⟨vp, ap⟩
            have hp : vp = lovaszGadgetDartVert o d :=
              ((lovaszGadgetGraph_adj_inr_inl G o g f d ⟨vp, ap⟩).mp (hb ▸ hadj.2.2.2.2)).symm
            subst hp
            exact (b.property.2 (hb ▸ (rc.onS _ hdS).1
              ((mem_lovaszGadgetFiber_iff G g f _ _).mpr ⟨ap, rfl⟩))).elim
          | inr d₂ =>
            have hd₂ : d₂ = lovaszGadgetDartSymm d :=
              (lovaszGadgetGraph_adj_inr_inr G o g f d d₂).mp (hb ▸ hadj.2.2.2.2)
            exact .inr (Subtype.ext (hb.trans (congrArg Sum.inr hd₂)))
        · cases hb : b.val with
          | inl p =>
            rcases p with ⟨vp, ap⟩
            have hp : vp = lovaszGadgetDartVert o (lovaszGadgetDartSymm d) :=
              ((lovaszGadgetGraph_adj_inr_inl G o g f (lovaszGadgetDartSymm d) ⟨vp, ap⟩).mp
                (hb ▸ hadj.2.2.2.2)).symm
            subst hp
            exact (b.property.2 (hb ▸ (rc.onS _ hdS').1
              ((mem_lovaszGadgetFiber_iff G g f _ _).mpr ⟨ap, rfl⟩))).elim
          | inr d₂ =>
            have hd₂ : d₂ = lovaszGadgetDartSymm (lovaszGadgetDartSymm d) :=
              (lovaszGadgetGraph_adj_inr_inr G o g f (lovaszGadgetDartSymm d) d₂).mp
                (hb ▸ hadj.2.2.2.2)
            rw [lovaszGadgetDartSymm_symm] at hd₂
            exact .inl (Subtype.ext (hb.trans (congrArg Sum.inr hd₂)))
    · rintro (rfl | rfl)
      · rfl
      · have hadj : HU.Adj z' z := by
          change ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).Adj z'.val z.val
          rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
          exact ⟨trivial, z'.property.2, trivial, z.property.2, (lovaszGadgetDartSymm_symm d).symm⟩
        exact SimpleGraph.ConnectedComponent.sound hadj.reachable
  have hne : z ≠ z' := fun h ↦
    lovaszGadgetDartSymm_ne d (Sum.inr.inj (congrArg Subtype.val h)).symm
  rw [hsupp, Set.ncard_pair hne]
  exact ⟨1, rfl⟩

private lemma mem_vertexSet_deleteVerts_ST_iff {G : Graph α β} {S T : Finset V(G)} (v : V(G)) :
    v.val ∈ V(G.deleteVerts (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))) ↔
      v ∉ S ∧ v ∉ T := by
  rw [vertexSet_deleteVerts]
  simp only [Set.mem_sdiff, v.property, true_and, Set.mem_union, Set.mem_image, Finset.mem_coe,
    Subtype.val_injective.eq_iff, exists_eq_right, not_or]

private noncomputable def inWZone {G : Graph α β} (o : G.Orientation) {g f : V(G) → ℕ}
    (S T : Finset V(G)) (z : LovaszGadgetVert G g f) :
    Option V(G.deleteVerts (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))) := by
  classical
  exact match z with
  | .inl ⟨v, _⟩ =>
    if h : v ∉ S ∧ v ∉ T then
      some ⟨v.val, (mem_vertexSet_deleteVerts_ST_iff v).mpr h⟩
    else none
  | .inr d =>
    let v₁ := lovaszGadgetDartVert o d
    let v₂ := lovaszGadgetDartVert o (lovaszGadgetDartSymm d)
    if h₁ : v₁ ∉ S ∧ v₁ ∉ T then
      some ⟨v₁.val, (mem_vertexSet_deleteVerts_ST_iff v₁).mpr h₁⟩
    else if h₂ : v₂ ∉ S ∧ v₂ ∉ T then
      some ⟨v₂.val, (mem_vertexSet_deleteVerts_ST_iff v₂).mpr h₂⟩
    else none

private lemma inWZone_eq_some_iff_mem_V {G : Graph α β} {o : G.Orientation} {g f : V(G) → ℕ}
    {S T : Finset V(G)} {z : LovaszGadgetVert G g f}
    {w : V(G.deleteVerts (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G))))}
    (h : inWZone o S T z = some w) :
    match z with
    | .inl ⟨v, _⟩ => v ∉ S ∧ v ∉ T ∧ v.val = w.val
    | .inr d => (lovaszGadgetDartVert o d ∉ S ∧ lovaszGadgetDartVert o d ∉ T ∧
          (lovaszGadgetDartVert o d).val = w.val) ∨
        (¬ (lovaszGadgetDartVert o d ∉ S ∧ lovaszGadgetDartVert o d ∉ T) ∧
          lovaszGadgetDartVert o (lovaszGadgetDartSymm d) ∉ S ∧
          lovaszGadgetDartVert o (lovaszGadgetDartSymm d) ∉ T ∧
          (lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val = w.val) := by
  classical
  cases z with
  | inl p =>
    rcases p with ⟨v, a⟩
    dsimp only [inWZone] at h
    split_ifs at h with hv
    · have hw : w.val = v.val := (congrArg Subtype.val (Option.some.inj h)).symm
      exact ⟨hv.1, hv.2, hw.symm⟩
  | inr d =>
    dsimp only [inWZone] at h
    split_ifs at h with h₁ h₂
    · have hw : w.val = (lovaszGadgetDartVert o d).val :=
        (congrArg Subtype.val (Option.some.inj h)).symm
      exact .inl ⟨h₁.1, h₁.2, hw.symm⟩
    · have hw : w.val = (lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val :=
        (congrArg Subtype.val (Option.some.inj h)).symm
      exact .inr ⟨h₁, h₂.1, h₂.2, hw.symm⟩

private lemma ReducedCut.inWZone_adj {G : Graph α β} {o : G.Orientation} {g f : V(G) → ℕ}
    (rc : ReducedCut o g f)
    {z₁ z₂ : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts}
    (hadj : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).coe.Adj z₁ z₂) :
    ((inWZone o rc.S rc.T z₁.val).isSome ↔ (inWZone o rc.S rc.T z₂.val).isSome) ∧
      ∀ w₁ w₂, inWZone o rc.S rc.T z₁.val = some w₁ → inWZone o rc.S rc.T z₂.val = some w₂ →
        (G.deleteVerts
          (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G)))).Reachable
          w₁.val w₂.val := by
  classical
  change ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).Adj z₁.val z₂.val at hadj
  rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj] at hadj
  let Vdel := G.deleteVerts (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G)))
  have hrefl_of_eq : ∀ {a b : LovaszGadgetVert G g f} (x₀ : V(Vdel)),
      inWZone o rc.S rc.T a = some x₀ → inWZone o rc.S rc.T b = some x₀ →
      ((inWZone o rc.S rc.T a).isSome ↔ (inWZone o rc.S rc.T b).isSome) ∧
        ∀ w₁ w₂, inWZone o rc.S rc.T a = some w₁ → inWZone o rc.S rc.T b = some w₂ →
          Vdel.Reachable w₁.val w₂.val := by
    intro a b x₀ h1 h2
    refine ⟨by rw [h1, h2], fun w₁ w₂ hw₁ hw₂ ↦ ?_⟩
    rw [h1] at hw₁; rw [h2] at hw₂
    have hw : w₁.val = w₂.val :=
      (congrArg Subtype.val (Option.some.inj hw₁)).symm.trans
        (congrArg Subtype.val (Option.some.inj hw₂))
    change Vdel.Reachable w₁.val w₂.val; rw [hw]; exact Graph.Reachable.refl w₂.property
  have hnone_of_eq : ∀ {a b : LovaszGadgetVert G g f},
      inWZone o rc.S rc.T a = none → inWZone o rc.S rc.T b = none →
      ((inWZone o rc.S rc.T a).isSome ↔ (inWZone o rc.S rc.T b).isSome) ∧
        ∀ w₁ w₂, inWZone o rc.S rc.T a = some w₁ → inWZone o rc.S rc.T b = some w₂ →
          Vdel.Reachable w₁.val w₂.val := by
    intro a b h1 h2
    refine ⟨by rw [h1, h2], fun w₁ _ hw₁ _ ↦ by rw [h1] at hw₁; cases hw₁⟩
  have hfiber_notS : ∀ {v : V(G)} {a},
      (.inl ⟨v, a⟩ : LovaszGadgetVert G g f) ∉ rc.U → v ∉ rc.S :=
    fun {v} {a} hu hvS ↦ hu ((rc.onS v hvS).1 ((mem_lovaszGadgetFiber_iff G g f v _).mpr ⟨a, rfl⟩))
  have hdart_notT : ∀ {d : E(G) × Bool}, (.inr d : LovaszGadgetVert G g f) ∉ rc.U →
      lovaszGadgetDartVert o d ∉ rc.T :=
    fun {d} hu hdT ↦
      hu ((rc.onT _ hdT).2.1 ((mem_lovaszGadgetDarts_iff G o g f _ _).mpr ⟨d, rfl, rfl⟩))
  cases hz₁ : z₁.val with
  | inl p₁ =>
    rcases p₁ with ⟨v₁, a₁⟩
    have hv₁S : v₁ ∉ rc.S := hfiber_notS (hz₁ ▸ z₁.property.2)
    cases hz₂ : z₂.val with
    | inl p₂ =>
      rcases p₂ with ⟨v₂, a₂⟩
      have hv₂₁ : v₁ = v₂ :=
        ((lovaszGadgetGraph_adj_inl_inl G o g f ⟨v₁, a₁⟩ ⟨v₂, a₂⟩).mp
          (hz₁ ▸ hz₂ ▸ hadj.2.2.2.2)).1
      subst hv₂₁
      by_cases hv₁T : v₁ ∈ rc.T
      · exact hnone_of_eq
          (by dsimp only [inWZone]; simp [hv₁T])
          (by dsimp only [inWZone]; simp [hv₁T])
      · exact hrefl_of_eq ⟨v₁.val, (mem_vertexSet_deleteVerts_ST_iff v₁).mpr ⟨hv₁S, hv₁T⟩⟩
          (by dsimp only [inWZone]; simp [hv₁S, hv₁T])
          (by dsimp only [inWZone]; simp [hv₁S, hv₁T])
    | inr d₂ =>
      have hd₂v : lovaszGadgetDartVert o d₂ = v₁ :=
        (lovaszGadgetGraph_adj_inl_inr G o g f ⟨v₁, a₁⟩ d₂).mp (hz₁ ▸ hz₂ ▸ hadj.2.2.2.2)
      have hv₁T : v₁ ∉ rc.T := hd₂v ▸ hdart_notT (hz₂ ▸ z₂.property.2)
      exact hrefl_of_eq ⟨v₁.val, (mem_vertexSet_deleteVerts_ST_iff v₁).mpr ⟨hv₁S, hv₁T⟩⟩
        (by dsimp only [inWZone]; simp [hv₁S, hv₁T])
        (by dsimp only [inWZone]; simp [hd₂v, hv₁S, hv₁T])
  | inr d₁ =>
    have hd₁T : lovaszGadgetDartVert o d₁ ∉ rc.T := hdart_notT (hz₁ ▸ z₁.property.2)
    cases hz₂ : z₂.val with
    | inl p₂ =>
      rcases p₂ with ⟨v₂, a₂⟩
      have hd₁v : lovaszGadgetDartVert o d₁ = v₂ :=
        (lovaszGadgetGraph_adj_inr_inl G o g f d₁ ⟨v₂, a₂⟩).mp (hz₁ ▸ hz₂ ▸ hadj.2.2.2.2)
      have hv₂S : v₂ ∉ rc.S := hfiber_notS (hz₂ ▸ z₂.property.2)
      have hv₂T : v₂ ∉ rc.T := hd₁v ▸ hd₁T
      exact hrefl_of_eq ⟨v₂.val, (mem_vertexSet_deleteVerts_ST_iff v₂).mpr ⟨hv₂S, hv₂T⟩⟩
        (by dsimp only [inWZone]; simp [hd₁v, hv₂S, hv₂T])
        (by dsimp only [inWZone]; simp [hv₂S, hv₂T])
    | inr d₂ =>
      have hd₂_eq : d₂ = lovaszGadgetDartSymm d₁ :=
        (lovaszGadgetGraph_adj_inr_inr G o g f d₁ d₂).mp (hz₁ ▸ hz₂ ▸ hadj.2.2.2.2)
      subst hd₂_eq
      let v₁ := lovaszGadgetDartVert o d₁
      let v₂ := lovaszGadgetDartVert o (lovaszGadgetDartSymm d₁)
      have hv₂T : v₂ ∉ rc.T := hdart_notT (hz₂ ▸ z₂.property.2)
      by_cases hv₁S : v₁ ∈ rc.S <;> by_cases hv₂S : v₂ ∈ rc.S
      · exact hnone_of_eq
          (by dsimp only [inWZone]; simp [v₁, v₂, hv₁S, hv₂S])
          (by dsimp only [inWZone]; simp [lovaszGadgetDartSymm_symm, v₁, v₂, hv₁S, hv₂S])
      · exact hrefl_of_eq ⟨v₂.val, (mem_vertexSet_deleteVerts_ST_iff v₂).mpr ⟨hv₂S, hv₂T⟩⟩
          (by dsimp only [inWZone]; simp [v₁, v₂, hv₁S, hv₂S, hv₂T])
          (by dsimp only [inWZone]; simp [v₂, hv₂S, hv₂T])
      · exact hrefl_of_eq ⟨v₁.val, (mem_vertexSet_deleteVerts_ST_iff v₁).mpr ⟨hv₁S, hd₁T⟩⟩
          (by dsimp only [inWZone]; simp [v₁, hv₁S, hd₁T])
          (by dsimp only [inWZone]; simp [lovaszGadgetDartSymm_symm, v₁, v₂, hv₁S, hv₂S, hd₁T])
      · have h1 : inWZone o (g := g) (f := f) rc.S rc.T (.inr d₁) =
            some ⟨v₁.val, (mem_vertexSet_deleteVerts_ST_iff v₁).mpr ⟨hv₁S, hd₁T⟩⟩ := by
          dsimp only [inWZone]; simp [v₁, hv₁S, hd₁T]
        have h2 : inWZone o (g := g) (f := f) rc.S rc.T (.inr (lovaszGadgetDartSymm d₁)) =
            some ⟨v₂.val, (mem_vertexSet_deleteVerts_ST_iff v₂).mpr ⟨hv₂S, hv₂T⟩⟩ := by
          dsimp only [inWZone]; simp [v₂, hv₂S, hv₂T]
        refine ⟨by rw [h1, h2]; simp, fun w₁ w₂ hw₁ hw₂ ↦ ?_⟩
        rw [h1] at hw₁; rw [h2] at hw₂
        have hw₁' : w₁.val = v₁.val := (congrArg Subtype.val (Option.some.inj hw₁)).symm
        have hw₂' : w₂.val = v₂.val := (congrArg Subtype.val (Option.some.inj hw₂)).symm
        have hlink : Vdel.IsLink d₁.1.val w₁.val w₂.val := by
          rw [hw₁', hw₂', deleteVerts_isLink]
          refine ⟨isLink_lovaszGadgetDartVert o d₁, ?_, ?_⟩
          · rintro (⟨s, hs, hsv⟩ | ⟨t, ht, htv⟩)
            · exact hv₁S ((Subtype.ext hsv : s = v₁) ▸ hs)
            · exact hd₁T ((Subtype.ext htv : t = lovaszGadgetDartVert o d₁) ▸ ht)
          · rintro (⟨s, hs, hsv⟩ | ⟨t, ht, htv⟩)
            · exact hv₂S ((Subtype.ext hsv : s = v₂) ▸ hs)
            · exact hv₂T ((Subtype.ext htv : t = v₂) ▸ ht)
        exact hlink.reachable

private lemma ReducedCut.fiber_exists_in_W {G : Graph α β} {o : G.Orientation} {g f : V(G) → ℕ}
    (rc : ReducedCut o g f) {v : V(G)} (hvS : v ∉ rc.S) (hvT : v ∉ rc.T) :
    ∃ a : Fin (g v) ⊕ Fin (f v - g v),
      (.inl ⟨v, a⟩ : LovaszGadgetVert G g f) ∉ rc.U := by
  obtain ⟨x, hxF, hxU⟩ := Set.sdiff_nonempty.mpr (rc.onW v hvS hvT).1
  obtain ⟨a, rfl⟩ := (mem_lovaszGadgetFiber_iff G g f v x).mp hxF
  exact ⟨a, hxU⟩

private lemma ReducedCut.dart_exists_in_W {G : Graph α β} {o : G.Orientation} {g f : V(G) → ℕ}
    (rc : ReducedCut o g f) {v : V(G)} (hvS : v ∉ rc.S) (hvT : v ∉ rc.T) :
    ∃ d : E(G) × Bool, lovaszGadgetDartVert o d = v ∧
      (.inr d : LovaszGadgetVert G g f) ∉ rc.U := by
  obtain ⟨x, hxD, hxU⟩ := Set.sdiff_nonempty.mpr (rc.onW v hvS hvT).2.1
  obtain ⟨d, rfl, hd⟩ := (mem_lovaszGadgetDarts_iff G o g f v x).mp hxD
  exact ⟨d, hd, hxU⟩

private lemma ReducedCut.reachable_of_Vdel_reachable {G : Graph α β} {o : G.Orientation}
    {g f : V(G) → ℕ} (rc : ReducedCut o g f)
    {z₁ z₂ : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts}
    {w₁ w₂ : V(G.deleteVerts (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G))))}
    (hz₁ : inWZone o rc.S rc.T z₁.val = some w₁)
    (hz₂ : inWZone o rc.S rc.T z₂.val = some w₂)
    (hreach : (G.deleteVerts (Subtype.val '' (rc.S : Set V(G)) ∪
      Subtype.val '' (rc.T : Set V(G)))).Reachable w₁.val w₂.val) :
    ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).coe.Reachable z₁ z₂ := by
  let Gstar := lovaszGadgetGraph G o g f
  let HU := ((⊤ : Gstar.Subgraph).deleteVerts rc.U).coe
  let Vdel := G.deleteVerts (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G)))
  have hfiber_conn (v : V(G)) (hvS : v ∉ rc.S) (hvT : v ∉ rc.T)
      (x y : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts)
      (hx : x.val ∈ G.lovaszGadgetFiber g f v ∪ G.lovaszGadgetDarts o g f v)
      (hy : y.val ∈ G.lovaszGadgetFiber g f v ∪ G.lovaszGadgetDarts o g f v) : HU.Reachable x y :=
          by
    obtain ⟨a₀, ha₀U⟩ := rc.fiber_exists_in_W hvS hvT
    obtain ⟨d₀, hd₀v, hd₀U⟩ := rc.dart_exists_in_W hvS hvT
    let x₀ : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts := ⟨.inl ⟨v, a₀⟩, Set.mem_univ _, ha₀U⟩
    let y₀ : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts := ⟨.inr d₀, Set.mem_univ _, hd₀U⟩
    have hx₀y₀ : HU.Adj x₀ y₀ := by
      change ((⊤ : Gstar.Subgraph).deleteVerts rc.U).Adj x₀.val y₀.val
      rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
      exact ⟨trivial, ha₀U, trivial, hd₀U, hd₀v⟩
    have hto_x₀ : ∀ z : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts,
        z.val ∈ G.lovaszGadgetFiber g f v ∪ G.lovaszGadgetDarts o g f v → HU.Reachable z x₀ := by
      intro z hz
      rcases hz with hzF | hzD
      · obtain ⟨az, haz⟩ := (mem_lovaszGadgetFiber_iff G g f v z.val).mp hzF
        have hzy₀ : HU.Adj z y₀ := by
          change ((⊤ : Gstar.Subgraph).deleteVerts rc.U).Adj z.val y₀.val
          rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
          exact ⟨trivial, z.property.2, trivial, hd₀U, haz ▸ hd₀v⟩
        exact hzy₀.reachable.trans hx₀y₀.symm.reachable
      · obtain ⟨dz, hdz, hdzv⟩ := (mem_lovaszGadgetDarts_iff G o g f v z.val).mp hzD
        have hx₀z : HU.Adj x₀ z := by
          change ((⊤ : Gstar.Subgraph).deleteVerts rc.U).Adj x₀.val z.val
          rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
          exact ⟨trivial, ha₀U, trivial, z.property.2, hdz ▸ hdzv⟩
        exact hx₀z.symm.reachable
    exact (hto_x₀ x hx).trans (hto_x₀ y hy).symm
  have hto_zone : ∀ {z : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts} {w : V(Vdel)},
      inWZone o rc.S rc.T z.val = some w →
      ∃ z' : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts,
        z'.val ∈ G.lovaszGadgetFiber g f ⟨w.val, deleteVerts_le.vertexSet_mono w.property⟩ ∧
        HU.Reachable z z' := by
    intro z w hz
    let vw : V(G) := ⟨w.val, deleteVerts_le.vertexSet_mono w.property⟩
    have hvw_W := (mem_vertexSet_deleteVerts_ST_iff vw).mp w.property
    obtain ⟨a₀, ha₀U⟩ := rc.fiber_exists_in_W hvw_W.1 hvw_W.2
    let z' : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts := ⟨.inl ⟨vw, a₀⟩, Set.mem_univ _, ha₀U⟩
    refine ⟨z', (mem_lovaszGadgetFiber_iff G g f vw _).mpr ⟨a₀, rfl⟩, ?_⟩
    cases hz_case : z.val with
    | inl p =>
      have hzm := inWZone_eq_some_iff_mem_V (hz_case ▸ hz)
      rcases p with ⟨vp, ap⟩
      have hvp : vp = vw := Subtype.ext hzm.2.2
      subst hvp
      exact hfiber_conn vw hvw_W.1 hvw_W.2 z z'
        (.inl (hz_case ▸ (mem_lovaszGadgetFiber_iff G g f vw _).mpr ⟨ap, rfl⟩))
        (.inl ((mem_lovaszGadgetFiber_iff G g f vw _).mpr ⟨a₀, rfl⟩))
    | inr d =>
      have hzm := inWZone_eq_some_iff_mem_V (hz_case ▸ hz)
      rcases hzm with ⟨_, _, hdw⟩ | ⟨_, _, _, hdw⟩
      · have hdv : lovaszGadgetDartVert o d = vw := Subtype.ext hdw
        exact hfiber_conn vw hvw_W.1 hvw_W.2 z z'
          (.inr (hz_case ▸ (mem_lovaszGadgetDarts_iff G o g f vw _).mpr ⟨d, rfl, hdv⟩))
          (.inl ((mem_lovaszGadgetFiber_iff G g f vw _).mpr ⟨a₀, rfl⟩))
      · have hdv : lovaszGadgetDartVert o (lovaszGadgetDartSymm d) = vw := Subtype.ext hdw
        let zs : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts :=
          ⟨.inr (lovaszGadgetDartSymm d), Set.mem_univ _,
            rc.notMem_U_of_dart_notT (hdv ▸ hvw_W.2)⟩
        have hzzs : HU.Adj z zs := by
          change ((⊤ : Gstar.Subgraph).deleteVerts rc.U).Adj z.val zs.val
          rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
          exact ⟨trivial, z.property.2, trivial, zs.property.2, hz_case ▸ rfl⟩
        exact hzzs.reachable.trans (hfiber_conn vw hvw_W.1 hvw_W.2 zs z'
          (.inr ((mem_lovaszGadgetDarts_iff G o g f vw _).mpr ⟨lovaszGadgetDartSymm d, rfl, hdv⟩))
          (.inl ((mem_lovaszGadgetFiber_iff G g f vw _).mpr ⟨a₀, rfl⟩)))
  obtain ⟨z₁', hz₁'F, hrz₁⟩ := hto_zone hz₁
  obtain ⟨z₂', hz₂'F, hrz₂⟩ := hto_zone hz₂
  obtain ⟨-, ⟨walk⟩⟩ := Graph.reachable_def.mp hreach
  have hwalk : ∀ {x y : α} (q : Vdel.Walk x y)
      (zx : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts)
      (zy : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts)
      (hxV : x ∈ V(Vdel)) (hyV : y ∈ V(Vdel)),
      zx.val ∈ G.lovaszGadgetFiber g f ⟨x, deleteVerts_le.vertexSet_mono hxV⟩ →
      zy.val ∈ G.lovaszGadgetFiber g f ⟨y, deleteVerts_le.vertexSet_mono hyV⟩ →
      HU.Reachable zx zy := by
    intro x y q
    induction q with
    | nil =>
      intro zx zy hxV hyV hzx hzy
      dsimp only [Vdel] at hxV
      have hv_W := (mem_vertexSet_deleteVerts_ST_iff (S := rc.S) (T := rc.T)
        ⟨_, deleteVerts_le.vertexSet_mono hxV⟩).mp hxV
      exact hfiber_conn _ hv_W.1 hv_W.2 zx zy (.inl hzx) (.inl hzy)
    | @cons x u y e hlink tail ih =>
      intro zx zy hxV hyV hzx hzy
      have huV : u ∈ V(Vdel) := hlink.right_mem
      have hlinkG : G.IsLink e x u := hlink.mono deleteVerts_le
      let vx : V(G) := ⟨x, deleteVerts_le.vertexSet_mono hxV⟩
      let vu : V(G) := ⟨u, deleteVerts_le.vertexSet_mono huV⟩
      have hvx_W := (mem_vertexSet_deleteVerts_ST_iff vx).mp hxV
      have hvu_W := (mem_vertexSet_deleteVerts_ST_iff vu).mp huV
      let e' : E(G) := ⟨e, hlinkG.edge_mem⟩
      obtain ⟨dx, du, hdxv, hduv, hdu_symm⟩ :
          ∃ dx du : E(G) × Bool, lovaszGadgetDartVert o dx = vx ∧
            lovaszGadgetDartVert o du = vu ∧ du = lovaszGadgetDartSymm dx := by
        rcases hlinkG.eq_and_eq_or_eq_and_eq (o.isLink e') with ⟨hx', hu'⟩ | ⟨hx', hu'⟩
        · exact ⟨(e', false), (e', true), Subtype.ext hx'.symm, Subtype.ext hu'.symm, rfl⟩
        · exact ⟨(e', true), (e', false), Subtype.ext hx'.symm, Subtype.ext hu'.symm, rfl⟩
      let zdx : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts :=
        ⟨.inr dx, Set.mem_univ _, rc.notMem_U_of_dart_notT (hdxv ▸ hvx_W.2)⟩
      let zdu : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts :=
        ⟨.inr du, Set.mem_univ _, rc.notMem_U_of_dart_notT (hduv ▸ hvu_W.2)⟩
      obtain ⟨a_u, ha_uU⟩ := rc.fiber_exists_in_W hvu_W.1 hvu_W.2
      let zu : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts :=
        ⟨.inl ⟨vu, a_u⟩, Set.mem_univ _, ha_uU⟩
      have h1 : HU.Reachable zx zdx := hfiber_conn vx hvx_W.1 hvx_W.2 zx zdx (.inl hzx)
        (.inr ((mem_lovaszGadgetDarts_iff G o g f vx _).mpr ⟨dx, rfl, hdxv⟩))
      have h2 : HU.Adj zdx zdu := by
        change ((⊤ : Gstar.Subgraph).deleteVerts rc.U).Adj zdx.val zdu.val
        rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.top_adj]
        exact ⟨trivial, zdx.property.2, trivial, zdu.property.2, hdu_symm⟩
      have h3 : HU.Reachable zdu zu := hfiber_conn vu hvu_W.1 hvu_W.2 zdu zu
        (.inr ((mem_lovaszGadgetDarts_iff G o g f vu _).mpr ⟨du, rfl, hduv⟩))
        (.inl ((mem_lovaszGadgetFiber_iff G g f vu _).mpr ⟨a_u, rfl⟩))
      have h4 : HU.Reachable zu zy :=
        ih zu zy huV hyV ((mem_lovaszGadgetFiber_iff G g f vu _).mpr ⟨a_u, rfl⟩) hzy
      exact (h1.trans h2.reachable).trans (h3.trans h4)
  exact (hrz₁.trans (hwalk walk z₁' z₂' w₁.property w₂.property hz₁'F hz₂'F)).trans hrz₂.symm

private noncomputable def ReducedCut.liftComp {G : Graph α β} {o : G.Orientation}
    {g f : V(G) → ℕ} (rc : ReducedCut o g f)
    (C : (G.deleteVerts
      (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G)))).ConnectedComponent) :
    ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).coe.ConnectedComponent :=
  let x₀ := C.property.nonempty.some
  have hx₀C : x₀ ∈ V(C.val) := C.property.nonempty.some_mem
  have hx₀V : x₀ ∈ V(G.deleteVerts
      (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G)))) :=
    C.property.le.vertexSet_mono hx₀C
  let v₀ : V(G) := ⟨x₀, deleteVerts_le.vertexSet_mono hx₀V⟩
  have hv₀_W := (mem_vertexSet_deleteVerts_ST_iff v₀).mp hx₀V
  let a₀ := (rc.fiber_exists_in_W hv₀_W.1 hv₀_W.2).choose
  have ha₀U := (rc.fiber_exists_in_W hv₀_W.1 hv₀_W.2).choose_spec
  ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).coe.connectedComponentMk
    ⟨.inl ⟨v₀, a₀⟩, Set.mem_univ _, ha₀U⟩

private theorem ReducedCut.supp_liftComp {G : Graph α β} {o : G.Orientation} {g f : V(G) → ℕ}
    (rc : ReducedCut o g f)
    (C : (G.deleteVerts
      (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G)))).ConnectedComponent) :
    (rc.liftComp C).supp =
      {z : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts |
        ∃ w, inWZone o rc.S rc.T z.val = some w ∧ w.val ∈ V(C.val)} := by
  let Gstar := lovaszGadgetGraph G o g f
  let HU := ((⊤ : Gstar.Subgraph).deleteVerts rc.U).coe
  let Vdel := G.deleteVerts (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G)))
  let x₀ := C.property.nonempty.some
  have hx₀C : x₀ ∈ V(C.val) := C.property.nonempty.some_mem
  have hx₀V : x₀ ∈ V(Vdel) := C.property.le.vertexSet_mono hx₀C
  let v₀ : V(G) := ⟨x₀, deleteVerts_le.vertexSet_mono hx₀V⟩
  have hv₀_W := (mem_vertexSet_deleteVerts_ST_iff v₀).mp hx₀V
  let z₀ : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts :=
    ⟨.inl ⟨v₀, (rc.fiber_exists_in_W hv₀_W.1 hv₀_W.2).choose⟩, Set.mem_univ _,
      (rc.fiber_exists_in_W hv₀_W.1 hv₀_W.2).choose_spec⟩
  have hz₀_eq : inWZone o rc.S rc.T z₀.val = some ⟨x₀, hx₀V⟩ := by
    change inWZone o rc.S rc.T (.inl ⟨v₀, _⟩) = some ⟨x₀, hx₀V⟩
    dsimp only [inWZone]
    simp [hv₀_W.1, hv₀_W.2, v₀]
  ext z
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  change HU.connectedComponentMk z = HU.connectedComponentMk z₀ ↔ _
  rw [SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro hreach
    obtain ⟨q⟩ := hreach
    suffices ∀ {a b : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts} (q' : HU.Walk a b),
        (∃ w₁, inWZone o rc.S rc.T b.val = some w₁ ∧ w₁.val ∈ V(C.val)) →
        ∃ w₂, inWZone o rc.S rc.T a.val = some w₂ ∧ w₂.val ∈ V(C.val) from
      this q ⟨⟨x₀, hx₀V⟩, hz₀_eq, hx₀C⟩
    intro a b q' hb
    induction q' with
    | nil => exact hb
    | @cons a b c hadj _ ih =>
      obtain ⟨wb, hwb, hwbC⟩ := ih hb
      have hadj_z := rc.inWZone_adj hadj
      have ha_some : (inWZone o rc.S rc.T a.val).isSome := hadj_z.1.mpr (by simp [hwb])
      obtain ⟨wa, hwa⟩ := Option.isSome_iff_exists.mp ha_some
      have hreachV := hadj_z.2 wa wb hwa hwb
      refine ⟨wa, hwa, ?_⟩
      rw [C.eq_connectedComponentOf hwbC, mem_vertexSet_connectedComponentOf_iff]
      exact hreachV.symm
  · rintro ⟨w, hzw, hwC⟩
    have hreachV : Vdel.Reachable w.val x₀ :=
      ((mem_vertexSet_connectedComponentOf_iff hx₀V).mp (C.eq_connectedComponentOf hx₀C ▸ hwC)).symm
    exact rc.reachable_of_Vdel_reachable hzw hz₀_eq hreachV

private theorem ReducedCut.liftComp_inj {G : Graph α β} {o : G.Orientation} {g f : V(G) → ℕ}
    (rc : ReducedCut o g f) : Function.Injective rc.liftComp := by
  intro C₁ C₂ h
  obtain ⟨x₁, hx₁C⟩ := C₁.property.nonempty
  have hx₁V := C₁.property.le.vertexSet_mono hx₁C
  let v₁ : V(G) := ⟨x₁, deleteVerts_le.vertexSet_mono hx₁V⟩
  have hv₁_W := (mem_vertexSet_deleteVerts_ST_iff v₁).mp hx₁V
  obtain ⟨a₁, ha₁U⟩ := rc.fiber_exists_in_W hv₁_W.1 hv₁_W.2
  let z : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts :=
    ⟨.inl ⟨v₁, a₁⟩, Set.mem_univ _, ha₁U⟩
  have hz1 : z ∈ (rc.liftComp C₁).supp := by
    rw [rc.supp_liftComp C₁]
    refine ⟨⟨x₁, hx₁V⟩, ?_, hx₁C⟩
    change inWZone o rc.S rc.T (.inl ⟨v₁, a₁⟩) = some ⟨x₁, hx₁V⟩
    dsimp only [inWZone]; simp [hv₁_W.1, hv₁_W.2, v₁]
  have hz2 : z ∈ (rc.liftComp C₂).supp := by rwa [← h]
  rw [rc.supp_liftComp C₂] at hz2
  obtain ⟨w, hzw, hwC₂⟩ := hz2
  have hw_eq : w.val = x₁ := (inWZone_eq_some_iff_mem_V hzw).2.2.symm
  exact ConnectedComponent.eq_of_mem_of_mem hx₁C (hw_eq ▸ hwC₂)

private theorem ReducedCut.mem_supp_liftComp_inr {G : Graph α β} {o : G.Orientation}
    {g f : V(G) → ℕ} (rc : ReducedCut o g f)
    {C : (G.deleteVerts
      (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G)))).ConnectedComponent}
    {d : E(G) × Bool} (hdT : lovaszGadgetDartVert o d ∉ rc.T)
    (hloc : (lovaszGadgetDartVert o d).val ∈ V(C.val) ∨
      ((lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val ∈ V(C.val) ∧
        lovaszGadgetDartVert o d ∈ rc.S)) :
    (⟨.inr d, Set.mem_univ _, rc.notMem_U_of_dart_notT hdT⟩ :
      ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts rc.U).verts) ∈
      (rc.liftComp C).supp := by
  rw [rc.supp_liftComp C]
  rcases hloc with h1 | ⟨h2, hdS⟩
  · have hV : (lovaszGadgetDartVert o d).val ∈ V(G.deleteVerts
        (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G)))) :=
      C.property.le.vertexSet_mono h1
    have hW := (mem_vertexSet_deleteVerts_ST_iff _).mp hV
    refine ⟨⟨(lovaszGadgetDartVert o d).val, hV⟩, ?_, h1⟩
    dsimp only [inWZone]; simp [hW.1, hW.2]
  · have hV : (lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val ∈ V(G.deleteVerts
        (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G)))) :=
      C.property.le.vertexSet_mono h2
    have hW := (mem_vertexSet_deleteVerts_ST_iff _).mp hV
    refine ⟨⟨(lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val, hV⟩, ?_, h2⟩
    dsimp only [inWZone]; simp [hdS, hW.1, hW.2]

private theorem ReducedCut.odd_liftComp_iff {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {o : G.Orientation} {g f : V(G) → ℕ} (hgf : ∀ v : V(G), g v ≤ f v)
    (rc : ReducedCut o g f)
    (C : (G.deleteVerts
      (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G)))).ConnectedComponent) :
    Odd (rc.liftComp C).supp.ncard ↔
      Odd ((∑ v ∈ (Set.toFinite {v : V(G) | v.val ∈ V(C.val)}).toFinset, f v) +
        G.betweenEdgeCount V(C.val) (Subtype.val '' (rc.T : Set V(G)))) := by
  classical
  let Gstar := lovaszGadgetGraph G o g f
  let Vdel := G.deleteVerts (Subtype.val '' (rc.S : Set V(G)) ∪ Subtype.val '' (rc.T : Set V(G)))
  let hfinC : {v : V(G) | v.val ∈ V(C.val)}.Finite := Set.toFinite _
  let K_A : Set ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts :=
    {z | z ∈ (rc.liftComp C).supp ∧ ∃ v : V(G), v.val ∈ V(C.val) ∧
        z.val ∈ G.lovaszGadgetFiber g f v}
  let K_dart_T : Set ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts :=
    {z | z ∈ (rc.liftComp C).supp ∧ ∃ d : E(G) × Bool, z.val = .inr d ∧
      (lovaszGadgetDartVert o d).val ∈ V(C.val) ∧
      lovaszGadgetDartVert o (lovaszGadgetDartSymm d) ∈ rc.T}
  let K_dart_even : Set ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts :=
    {z | z ∈ (rc.liftComp C).supp ∧ ∃ d : E(G) × Bool, z.val = .inr d ∧
      ¬ ((lovaszGadgetDartVert o d).val ∈ V(C.val) ∧
        lovaszGadgetDartVert o (lovaszGadgetDartSymm d) ∈ rc.T)}
  have hdisj_AT : Disjoint K_A K_dart_T :=
    Set.disjoint_left.mpr fun _ ⟨_, v, _, hv⟩ ⟨_, _, hd, _⟩ ↦ by
      obtain ⟨_, h⟩ := (mem_lovaszGadgetFiber_iff G g f v _).mp hv; rw [h] at hd; cases hd
  have hdisj_AE : Disjoint K_A K_dart_even :=
    Set.disjoint_left.mpr fun _ ⟨_, v, _, hv⟩ ⟨_, _, hd, _⟩ ↦ by
      obtain ⟨_, h⟩ := (mem_lovaszGadgetFiber_iff G g f v _).mp hv; rw [h] at hd; cases hd
  have hdisj_TE : Disjoint K_dart_T K_dart_even :=
    Set.disjoint_left.mpr fun _ ⟨_, _, h₁, hc₁⟩ ⟨_, _, h₂, hc₂⟩ ↦ by
      rw [h₁] at h₂; obtain rfl := Sum.inr.inj h₂; exact hc₂ hc₁
  have hunion : (rc.liftComp C).supp = K_A ∪ (K_dart_T ∪ K_dart_even) := by
    ext z
    constructor
    · intro hz
      have hz' := hz
      rw [rc.supp_liftComp C] at hz'
      obtain ⟨w, hzw, hwC⟩ := hz'
      cases hz_case : z.val with
      | inl p =>
        have hzm := inWZone_eq_some_iff_mem_V (hz_case ▸ hzw)
        rcases p with ⟨vp, ap⟩
        exact .inl ⟨hz, vp, hzm.2.2 ▸ hwC,
          hz_case ▸ (mem_lovaszGadgetFiber_iff G g f vp _).mpr ⟨ap, rfl⟩⟩
      | inr d =>
        by_cases hcond : (lovaszGadgetDartVert o d).val ∈ V(C.val) ∧
            lovaszGadgetDartVert o (lovaszGadgetDartSymm d) ∈ rc.T
        · exact .inr (.inl ⟨hz, d, hz_case, hcond⟩)
        · exact .inr (.inr ⟨hz, d, hz_case, hcond⟩)
    · rintro (h | h | h) <;> exact h.1
  have hKA_eq : K_A = ⋃ v ∈ hfinC.toFinset,
      {z : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts | z.val ∈ G.lovaszGadgetFiber g f v} := by
    ext z
    simp only [K_A, Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, v, hvC, hvz⟩; exact ⟨v, hvC, hvz⟩
    · rintro ⟨v, hvC, hvz⟩
      have hvV : v.val ∈ V(Vdel) := C.property.le.vertexSet_mono hvC
      have hvW := (mem_vertexSet_deleteVerts_ST_iff v).mp hvV
      obtain ⟨_, ha⟩ := (mem_lovaszGadgetFiber_iff G g f v z.val).mp hvz
      have hz_supp : z ∈ (rc.liftComp C).supp := by
        rw [rc.supp_liftComp C]
        refine ⟨⟨v.val, hvV⟩, ?_, hvC⟩
        rw [ha]; dsimp only [inWZone]; simp [hvW.1, hvW.2]
      exact ⟨hz_supp, v, hvC, hvz⟩
  have hKA_disj : (hfinC.toFinset : Set V(G)).PairwiseDisjoint fun v ↦
      {z : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts | z.val ∈ G.lovaszGadgetFiber g f v} :=
    fun v₁ _ v₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, h1⟩ := (mem_lovaszGadgetFiber_iff G g f v₁ _).mp h1
      obtain ⟨_, h2⟩ := (mem_lovaszGadgetFiber_iff G g f v₂ _).mp h2
      rw [h1] at h2; exact hne (Sigma.mk.inj (Sum.inl.inj h2)).1
  have hKA_card : K_A.ncard = ∑ v ∈ hfinC.toFinset, f v := by
    rw [hKA_eq, ncard_biUnion_finset hfinC.toFinset _ hKA_disj (fun _ _ ↦ Set.toFinite _)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvV : v.val ∈ V(Vdel) := C.property.le.vertexSet_mono (hfinC.mem_toFinset.mp hv)
    have hvW := (mem_vertexSet_deleteVerts_ST_iff v).mp hvV
    have him : Subtype.val ''
        {z : ((⊤ : Gstar.Subgraph).deleteVerts rc.U).verts | z.val ∈ G.lovaszGadgetFiber g f v} =
        G.lovaszGadgetFiber g f v := by
      ext x
      refine ⟨fun ⟨_, hz, hzx⟩ ↦ hzx ▸ hz, fun hx ↦ ⟨⟨x, Set.mem_univ _, fun hu ↦
        Set.disjoint_left.mp (rc.onW v hvW.1 hvW.2).2.2.1 hu hx⟩, hx, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, him, ncard_lovaszGadgetFiber hgf v]
  let T' := Subtype.val '' (rc.T : Set V(G))
  have hCT_disj : Disjoint V(C.val) T' := Set.disjoint_left.mpr fun x hxC ⟨t, ht, htx⟩ ↦ by
    have hxV := C.property.le.vertexSet_mono hxC
    rw [vertexSet_deleteVerts] at hxV
    exact hxV.2 (.inr ⟨t, Finset.mem_coe.mpr ht, htx⟩)
  let D_CT := {d : E(G) × Bool | (lovaszGadgetDartVert o d).val ∈ V(C.val) ∧
    (lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val ∈ T'}
  let φ_CT : D_CT → K_dart_T := fun d ↦
    have hdV : (lovaszGadgetDartVert o d.val).val ∈ V(Vdel) :=
        C.property.le.vertexSet_mono d.property.1
    have hdW := (mem_vertexSet_deleteVerts_ST_iff (lovaszGadgetDartVert o d.val)).mp hdV
    have hdT : lovaszGadgetDartVert o (lovaszGadgetDartSymm d.val) ∈ rc.T := by
      obtain ⟨t, ht, hteq⟩ := d.property.2
      exact (Subtype.ext hteq : t = _) ▸ Finset.mem_coe.mp ht
    ⟨⟨.inr d.val, Set.mem_univ _, rc.notMem_U_of_dart_notT hdW.2⟩,
      rc.mem_supp_liftComp_inr hdW.2 (.inl d.property.1), d.val, rfl, d.property.1, hdT⟩
  have hφ_CT_bij : Function.Bijective φ_CT :=
    ⟨fun _ _ h ↦ Subtype.ext (Sum.inr.inj (congrArg Subtype.val (congrArg Subtype.val h))),
      fun ⟨z, _, d, hzd, hC, hT⟩ ↦ ⟨⟨d, hC, _, Finset.mem_coe.mpr hT, rfl⟩,
        Subtype.ext (Subtype.ext hzd.symm)⟩⟩
  have hKT_card : K_dart_T.ncard = G.betweenEdgeCount V(C.val) T' := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ_CT hφ_CT_bij),
      Nat.card_coe_set_eq, ncard_darts_between_eq o hCT_disj]
  let revRaw : LovaszGadgetVert G g f → LovaszGadgetVert G g f
    | .inl p => .inl p
    | .inr d => .inr (lovaszGadgetDartSymm d)
  let E_raw : Set (LovaszGadgetVert G g f) := Subtype.val '' K_dart_even
  have hE_rev : ∀ x ∈ E_raw, revRaw x ∈ E_raw := by
    rintro _ ⟨z, ⟨hz_supp, d, hzd, hnot⟩, rfl⟩
    rw [hzd]
    change .inr (lovaszGadgetDartSymm d) ∈ E_raw
    have hz_supp' := hz_supp
    rw [rc.supp_liftComp C] at hz_supp'
    obtain ⟨w, hzw, hwC⟩ := hz_supp'
    have hzm := inWZone_eq_some_iff_mem_V (hzd ▸ hzw)
    have hdT : lovaszGadgetDartVert o d ∉ rc.T := fun hmem ↦ z.property.2 (hzd ▸
      (rc.onT _ hmem).2.1 ((mem_lovaszGadgetDarts_iff G o g f _ _).mpr ⟨d, rfl, rfl⟩))
    have hmem' : ∃ hU' : (.inr (lovaszGadgetDartSymm d) : LovaszGadgetVert G g f) ∉ rc.U,
        ⟨.inr (lovaszGadgetDartSymm d), Set.mem_univ _, hU'⟩ ∈ K_dart_even := by
      rcases hzm with ⟨hdS, _, hdw⟩ | ⟨_, hd'S, hd'T, hd'w⟩
      · have hdC : (lovaszGadgetDartVert o d).val ∈ V(C.val) := hdw ▸ hwC
        have hd'T : lovaszGadgetDartVert o (lovaszGadgetDartSymm d) ∉ rc.T :=
          fun hm ↦ hnot ⟨hdC, hm⟩
        have hloc' : (lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val ∈ V(C.val) ∨
            ((lovaszGadgetDartVert o (lovaszGadgetDartSymm
                (lovaszGadgetDartSymm d))).val ∈ V(C.val) ∧
              lovaszGadgetDartVert o (lovaszGadgetDartSymm d) ∈ rc.S) := by
          by_cases hd'S : lovaszGadgetDartVert o (lovaszGadgetDartSymm d) ∈ rc.S
          · rw [lovaszGadgetDartSymm_symm]; exact .inr ⟨hdC, hd'S⟩
          · have hlink : Vdel.IsLink d.1.val (lovaszGadgetDartVert o d).val
                (lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val := by
              rw [deleteVerts_isLink]
              refine ⟨isLink_lovaszGadgetDartVert o d, ?_, ?_⟩
              · rintro (⟨s, hs, hsv⟩ | ⟨t, ht, htv⟩)
                · exact hdS ((Subtype.ext hsv : s = lovaszGadgetDartVert o d) ▸ hs)
                · exact hdT ((Subtype.ext htv : t = lovaszGadgetDartVert o d) ▸ ht)
              · rintro (⟨s, hs, hsv⟩ | ⟨t, ht, htv⟩)
                · exact hd'S ((Subtype.ext hsv : s = _) ▸ hs)
                · exact hd'T ((Subtype.ext htv : t = _) ▸ ht)
            exact .inl ((C.property.isClosedSubgraph.mem_iff_of_isLink hlink).mp hdC)
        refine ⟨rc.notMem_U_of_dart_notT hd'T, rc.mem_supp_liftComp_inr hd'T hloc',
          lovaszGadgetDartSymm d, rfl, fun ⟨h1, h2⟩ ↦ ?_⟩
        rw [lovaszGadgetDartSymm_symm] at h2
        exact hdT h2
      · have hd'C : (lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val ∈ V(C.val) := hd'w ▸ hwC
        refine ⟨rc.notMem_U_of_dart_notT hd'T, rc.mem_supp_liftComp_inr hd'T (.inl hd'C),
          lovaszGadgetDartSymm d, rfl, fun ⟨_, h2⟩ ↦ ?_⟩
        rw [lovaszGadgetDartSymm_symm] at h2
        exact hdT h2
    obtain ⟨hU', hz'⟩ := hmem'
    exact ⟨⟨.inr (lovaszGadgetDartSymm d), Set.mem_univ _, hU'⟩, hz', rfl⟩
  have hKE_even : Even K_dart_even.ncard := by
    rw [← Set.ncard_image_of_injective K_dart_even Subtype.val_injective]
    refine even_ncard_of_involutive (Set.toFinite E_raw) revRaw hE_rev ?_ ?_
    · rintro _ ⟨z, ⟨_, d, hzd, _⟩, rfl⟩; rw [hzd]; simp [revRaw, lovaszGadgetDartSymm_symm]
    · rintro _ ⟨z, ⟨_, d, hzd, _⟩, rfl⟩
      rw [hzd]; intro h; exact lovaszGadgetDartSymm_ne d (Sum.inr.inj h)
  have hsupp_card :
      (rc.liftComp C).supp.ncard = K_A.ncard + K_dart_T.ncard + K_dart_even.ncard := by
    rw [hunion, Set.ncard_union_eq (Disjoint.union_right hdisj_AT hdisj_AE)
        (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj_TE (Set.toFinite _) (Set.toFinite _), add_assoc]
  rw [hsupp_card, hKA_card, hKT_card]
  obtain ⟨r, hr⟩ := hKE_even
  change Odd (∑ v ∈ hfinC.toFinset, f v + G.betweenEdgeCount V(C.val) T' + K_dart_even.ncard) ↔
    Odd (∑ v ∈ hfinC.toFinset, f v + G.betweenEdgeCount V(C.val) T')
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - r, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + r, by omega⟩⟩

end BarrierProof

/-! ### Main Violator, Sufficiency, and Concrete Banana Theorems -/

section MainTheorems

variable {α : Type u} {β : Type v}

/-- **Lovász Barrier Violator Extraction**: if `Graph.lovaszGadgetGraph G o g f` admits a Tutte
violator (under `g ≤ f` and `g ≡ f [MOD 2]`), then there exist disjoint vertex subsets
`S, T : Finset V(G)` whose integer Lovász margin is strictly negative. -/
theorem exists_lovaszViolator_of_isTutteViolator
    {G : Graph α β} [Finite V(G)] [Finite E(G)] (o : G.Orientation)
    {g f : V(G) → ℕ} (hgf : ∀ v : V(G), g v ≤ f v) (hpar : ∀ v : V(G), g v ≡ f v [MOD 2])
    (hviol : ∃ U : Set (LovaszGadgetVert G g f), (lovaszGadgetGraph G o g f).IsTutteViolator U) :
    ∃ S T : Finset V(G), Disjoint S T ∧
      (∑ x ∈ S, (f x : ℤ)) + (∑ x ∈ T, ((G.degree x.val : ℤ) - (g x : ℤ))) -
        (G.betweenEdgeCount (Subtype.val '' (S : Set V(G))) (Subtype.val '' (T : Set V(G))) : ℤ) -
        (({C : (G.deleteVerts
            (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).ConnectedComponent |
          Odd ((∑ v ∈ (Set.toFinite {v : V(G) | v.val ∈ V(C.val)}).toFinset, f v) +
            G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))))}).ncard : ℤ) < 0 := by
  classical
  have : Fintype V(G) := Fintype.ofFinite V(G)
  obtain ⟨U, hU_viol, hpart⟩ := exists_reduced_lovaszGadget_tutteViolator o hviol
  let S : Finset V(G) := Finset.univ.filter fun v : V(G) ↦ G.lovaszGadgetFiber g f v ⊆ U
  let T : Finset V(G) := Finset.univ.filter fun v : V(G) ↦
    ¬ G.lovaszGadgetFiber g f v ⊆ U ∧ G.lovaszGadgetDarts o g f v ⊆ U
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun v hvS hvT ↦
    (Finset.mem_filter.mp hvT).2.1 (Finset.mem_filter.mp hvS).2
  let rc : ReducedCut o g f :=
    { S := S, T := T, U := U, disj := hST
      onS := fun v hvS ↦ by
        have hvsub : G.lovaszGadgetFiber g f v ⊆ U := (Finset.mem_filter.mp hvS).2
        rcases hpart v with h1 | h2 | h3
        · exact h1
        · exact (h2.1 hvsub).elim
        · exact (h3.1 hvsub).elim
      onT := fun v hvT ↦ by
        have hv := (Finset.mem_filter.mp hvT).2
        rcases hpart v with h1 | h2 | h3
        · exact (hv.1 h1.1).elim
        · exact h2
        · exact (h3.2.1 hv.2).elim
      onW := fun v hvS hvT ↦ by
        have hvS' : ¬ G.lovaszGadgetFiber g f v ⊆ U :=
          fun h ↦ hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        have hvT' : ¬ G.lovaszGadgetDarts o g f v ⊆ U :=
          fun h ↦ hvT (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS', h⟩)
        rcases hpart v with h1 | h2 | h3
        · exact (hvS' h1.1).elim
        · exact (hvT' h2.2.1).elim
        · exact h3 }
  let Gstar := lovaszGadgetGraph G o g f
  let HU := ((⊤ : Gstar.Subgraph).deleteVerts U).coe
  let S' := Subtype.val '' (S : Set V(G))
  let T' := Subtype.val '' (T : Set V(G))
  let Vdel := G.deleteVerts (S' ∪ T')
  have mem_of_S' {v : V(G)} (hv : v.val ∈ S') : v ∈ S := by
    obtain ⟨s, hs, hse⟩ := hv; exact (Subtype.ext hse : s = v) ▸ Finset.mem_coe.mp hs
  have mem_of_T' {v : V(G)} (hv : v.val ∈ T') : v ∈ T := by
    obtain ⟨t, ht, hte⟩ := hv; exact (Subtype.ext hte : t = v) ▸ Finset.mem_coe.mp ht
  let Q_odd : Set Vdel.ConnectedComponent :=
    {C | Odd ((∑ v ∈ (Set.toFinite {v : V(G) | v.val ∈ V(C.val)}).toFinset, f v) +
      G.betweenEdgeCount V(C.val) T')}
  let f_R : (Σ v : T, Fin (g v.val)) → HU.ConnectedComponent := fun ⟨⟨v, hvT⟩, i⟩ ↦
    HU.connectedComponentMk ⟨.inl ⟨v, .inl i⟩, Set.mem_univ _,
      rc.notMem_U_of_fiber_notS (Finset.disjoint_right.mp hST hvT) (.inl i)⟩
  let D_ST := {d : E(G) × Bool | (lovaszGadgetDartVert o d).val ∈ S' ∧
    (lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val ∈ T'}
  let f_ST : D_ST → HU.ConnectedComponent := fun ⟨d, hdS', _⟩ ↦
    HU.connectedComponentMk ⟨.inr d, Set.mem_univ _,
      rc.notMem_U_of_dart_notT (Finset.disjoint_left.mp hST (mem_of_S' hdS'))⟩
  let O_R : Set HU.ConnectedComponent := Set.range f_R
  let O_ST : Set HU.ConnectedComponent := Set.range f_ST
  let O_W : Set HU.ConnectedComponent := rc.liftComp '' Q_odd
  have hf_R_inj : Function.Injective f_R := by
    rintro ⟨⟨v₁, hv₁⟩, i₁⟩ ⟨⟨v₂, hv₂⟩, i₂⟩ heq
    have hmem : (⟨.inl ⟨v₁, .inl i₁⟩, Set.mem_univ _,
        rc.notMem_U_of_fiber_notS (Finset.disjoint_right.mp hST hv₁) (.inl i₁)⟩ :
          ((⊤ : Gstar.Subgraph).deleteVerts U).verts) ∈
        (f_R ⟨⟨v₂, hv₂⟩, i₂⟩).supp := by
      rw [← heq, rc.supp_R hv₁ i₁]; exact Set.mem_singleton _
    rw [rc.supp_R hv₂ i₂, Set.mem_singleton_iff] at hmem
    obtain ⟨rfl, hi⟩ := Sigma.mk.inj (Sum.inl.inj (congrArg Subtype.val hmem))
    obtain rfl : i₁ = i₂ := Sum.inl.inj (eq_of_heq hi)
    rfl
  have hf_ST_inj : Function.Injective f_ST := by
    rintro ⟨d₁, hd₁S', hd₁T'⟩ ⟨d₂, hd₂S', hd₂T'⟩ heq
    have hmem : (⟨.inr d₁, Set.mem_univ _,
        rc.notMem_U_of_dart_notT (Finset.disjoint_left.mp hST (mem_of_S' hd₁S'))⟩ :
          ((⊤ : Gstar.Subgraph).deleteVerts U).verts) ∈
        (f_ST ⟨d₂, hd₂S', hd₂T'⟩).supp := by
      rw [← heq, rc.supp_ST (mem_of_S' hd₁S') (mem_of_T' hd₁T')]; exact Set.mem_singleton _
    rw [rc.supp_ST (mem_of_S' hd₂S') (mem_of_T' hd₂T'), Set.mem_singleton_iff] at hmem
    exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val hmem))
  have hO_part : HU.oddComponents = O_R ∪ (O_ST ∪ O_W) := by
    ext K
    constructor
    · intro hK
      obtain ⟨z, hz⟩ := SimpleGraph.ConnectedComponent.nonempty_supp K
      have hKz : K = HU.connectedComponentMk z :=
        ((SimpleGraph.ConnectedComponent.mem_supp_iff K z).mp hz).symm
      cases hwz : inWZone o S T z.val with
      | some w =>
        let C := Vdel.connectedComponentOf w.val w.property
        have hz_supp : z ∈ (rc.liftComp C).supp := by
          rw [rc.supp_liftComp C]; exact ⟨w, hwz, mem_vertexSet_connectedComponentOf_self
              w.property⟩
        have hKC : K = rc.liftComp C :=
          SimpleGraph.ConnectedComponent.eq_of_common_vertex hz hz_supp
        refine .inr (.inr ⟨C, (rc.odd_liftComp_iff hgf C).mp ?_, hKC.symm⟩)
        change Odd K.supp.ncard at hK; rwa [← hKC]
      | none =>
        cases hz_case : z.val with
        | inl p =>
          rcases p with ⟨v, a⟩
          have hvS : v ∉ S := fun hvS ↦ z.property.2 (hz_case ▸ (rc.onS v hvS).1
            ((mem_lovaszGadgetFiber_iff G g f v _).mpr ⟨a, rfl⟩))
          have hvT : v ∈ T := by
            by_contra hvT
            rw [hz_case] at hwz; dsimp only [inWZone] at hwz; simp [hvS, hvT] at hwz
          rcases a with i | j
          · exact .inl ⟨⟨⟨v, hvT⟩, i⟩,
              hKz.symm ▸ congrArg HU.connectedComponentMk (Subtype.ext hz_case.symm)⟩
          · exfalso
            have hK_eq : K = HU.connectedComponentMk
                ⟨.inl ⟨v, .inr j⟩, Set.mem_univ _,
                  rc.notMem_U_of_fiber_notS (Finset.disjoint_right.mp hST hvT) (.inr j)⟩ :=
              hKz.trans (congrArg HU.connectedComponentMk (Subtype.ext hz_case))
            change Odd K.supp.ncard at hK
            rw [hK_eq] at hK
            exact (Nat.not_odd_iff_even.mpr (rc.even_supp_P hgf hpar hvT j)) hK
        | inr d =>
          have hdT : lovaszGadgetDartVert o d ∉ T := fun hdT ↦ z.property.2 (hz_case ▸
            (rc.onT _ hdT).2.1 ((mem_lovaszGadgetDarts_iff G o g f _ _).mpr ⟨d, rfl, rfl⟩))
          rw [hz_case] at hwz; dsimp only [inWZone] at hwz
          by_cases hdS : lovaszGadgetDartVert o d ∈ S <;>
            by_cases hd'T : lovaszGadgetDartVert o (lovaszGadgetDartSymm d) ∈ T
          · refine .inr (.inl ⟨⟨d, ⟨_, Finset.mem_coe.mpr hdS, rfl⟩,
                ⟨_, Finset.mem_coe.mpr hd'T, rfl⟩⟩, ?_⟩)
            rw [hKz]; exact congrArg HU.connectedComponentMk (Subtype.ext hz_case.symm)
          · exfalso
            by_cases hd'S : lovaszGadgetDartVert o (lovaszGadgetDartSymm d) ∈ S
            · have hK_eq : K = HU.connectedComponentMk
                  ⟨.inr d, Set.mem_univ _,
                    rc.notMem_U_of_dart_notT (Finset.disjoint_left.mp hST hdS)⟩ :=
                hKz.trans (congrArg HU.connectedComponentMk (Subtype.ext hz_case))
              change Odd K.supp.ncard at hK
              rw [hK_eq] at hK
              exact (Nat.not_odd_iff_even.mpr (rc.even_supp_SS hdS hd'S)) hK
            · simp [hdS, hd'S, hd'T] at hwz
          · simp [hdS, hdT] at hwz
          · simp [hdS, hdT] at hwz
    · rintro (⟨⟨⟨v, hvT⟩, i⟩, rfl⟩ | ⟨⟨d, hdS', hdT'⟩, rfl⟩ | ⟨C, hC, rfl⟩)
      · change Odd (f_R ⟨⟨v, hvT⟩, i⟩).supp.ncard
        rw [rc.supp_R hvT i, Set.ncard_singleton]; exact ⟨0, rfl⟩
      · change Odd (f_ST ⟨d, hdS', hdT'⟩).supp.ncard
        rw [rc.supp_ST (mem_of_S' hdS') (mem_of_T' hdT'), Set.ncard_singleton]; exact ⟨0, rfl⟩
      · change Odd (rc.liftComp C).supp.ncard
        exact (rc.odd_liftComp_iff hgf C).mpr hC
  have hdisj_R_ST : Disjoint O_R O_ST := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨⟨v, hvT⟩, i⟩, rfl⟩ ⟨⟨d, hdS', hdT'⟩, h2⟩
    have hmem : (⟨.inl ⟨v, .inl i⟩, Set.mem_univ _,
        rc.notMem_U_of_fiber_notS (Finset.disjoint_right.mp hST hvT) (.inl i)⟩ :
          ((⊤ : Gstar.Subgraph).deleteVerts U).verts) ∈ (f_ST ⟨d, hdS', hdT'⟩).supp := by
      rw [h2]; dsimp only [f_R]; rw [rc.supp_R hvT i]; exact Set.mem_singleton _
    rw [rc.supp_ST (mem_of_S' hdS') (mem_of_T' hdT'), Set.mem_singleton_iff] at hmem
    cases congrArg Subtype.val hmem
  have hdisj_R_W : Disjoint O_R O_W := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨⟨v, hvT⟩, i⟩, rfl⟩ ⟨C, -, h2⟩
    have hmem : (⟨.inl ⟨v, .inl i⟩, Set.mem_univ _,
        rc.notMem_U_of_fiber_notS (Finset.disjoint_right.mp hST hvT) (.inl i)⟩ :
          ((⊤ : Gstar.Subgraph).deleteVerts U).verts) ∈ (rc.liftComp C).supp := by
      rw [h2]; dsimp only [f_R]; rw [rc.supp_R hvT i]; exact Set.mem_singleton _
    rw [rc.supp_liftComp C] at hmem
    obtain ⟨w, hw, _⟩ := hmem
    change inWZone o S T (.inl ⟨v, .inl i⟩) = some w at hw
    dsimp only [inWZone] at hw; simp [hvT] at hw
  have hdisj_ST_W : Disjoint O_ST O_W := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨d, hdS', hdT'⟩, rfl⟩ ⟨C, -, h2⟩
    have hmem : (⟨.inr d, Set.mem_univ _,
        rc.notMem_U_of_dart_notT (Finset.disjoint_left.mp hST (mem_of_S' hdS'))⟩ :
          ((⊤ : Gstar.Subgraph).deleteVerts U).verts) ∈ (rc.liftComp C).supp := by
      rw [h2]; dsimp only [f_ST]
      rw [rc.supp_ST (mem_of_S' hdS') (mem_of_T' hdT')]; exact Set.mem_singleton _
    rw [rc.supp_liftComp C] at hmem
    obtain ⟨w, hw, _⟩ := hmem
    change inWZone o S T (.inr d) = some w at hw
    dsimp only [inWZone] at hw; simp [mem_of_S' hdS', mem_of_T' hdT'] at hw
  have hOR_card : O_R.ncard = ∑ v ∈ T, g v := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective f_R hf_R_inj).symm,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort T (fun v ↦ g v)
  have hOST_card : O_ST.ncard = G.betweenEdgeCount S' T' := by
    have hST' : Disjoint S' T' :=
      (Set.disjoint_image_iff Subtype.val_injective).mpr (Finset.disjoint_coe.mpr hST)
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective f_ST hf_ST_inj).symm,
      Nat.card_coe_set_eq, ncard_darts_between_eq o hST']
  have hOW_card : O_W.ncard = Q_odd.ncard := (rc.liftComp_inj.injOn).ncard_image
  have hodd_card : HU.oddComponents.ncard =
      (∑ v ∈ T, g v) + G.betweenEdgeCount S' T' + Q_odd.ncard := by
    rw [hO_part, Set.ncard_union_eq (Disjoint.union_right hdisj_R_ST hdisj_R_W)
        (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj_ST_W (Set.toFinite _) (Set.toFinite _),
      hOR_card, hOST_card, hOW_card, add_assoc]
  have hU_card := rc.ncard_U_eq hgf
  dsimp only [rc] at hU_card
  change U.ncard < HU.oddComponents.ncard at hU_viol
  refine ⟨S, T, hST, ?_⟩
  have hlt : (∑ v ∈ S, f v) + (∑ v ∈ T, G.degree v.val) <
      (∑ v ∈ T, g v) + G.betweenEdgeCount S' T' + Q_odd.ncard := by omega
  have hlt_int : ((∑ v ∈ S, f v : ℕ) : ℤ) + ((∑ v ∈ T, G.degree v.val : ℕ) : ℤ) <
      ((∑ v ∈ T, g v : ℕ) : ℤ) + (G.betweenEdgeCount S' T' : ℤ) + (Q_odd.ncard : ℤ) := by
    exact_mod_cast hlt
  have hsumT_eq : ∑ x ∈ T, ((G.degree x.val : ℤ) - (g x : ℤ)) =
      (∑ v ∈ T, (G.degree v.val : ℤ)) - (∑ v ∈ T, (g v : ℤ)) :=
    Finset.sum_sub_distrib _ _
  dsimp only [S', T', Q_odd, Vdel] at hlt_int
  push_cast at hlt_int
  linarith

/-- **Lovász's `(g, f)`-Parity Factor Sufficiency via Gadget Reduction**: on any finite multigraph
`G` with `g v ≤ f v` and `g v ≡ f v [MOD 2]` at every `v : V(G)`, if the integer Lovász margin is
nonnegative for every pair of disjoint `S, T : Finset V(G)`, then `G` admits a spanning subgraph
`F ≤s G` satisfying `g v ≤ F.degree v.1 ≤ f v` and `F.degree v.1 ≡ f v [MOD 2]` for every
`v : V(G)`. -/
theorem exists_isSpanningSubgraph_degree_bounds_of_lovasz
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {g f : V(G) → ℕ}
    (hgf : ∀ v : V(G), g v ≤ f v) (hpar : ∀ v : V(G), g v ≡ f v [MOD 2])
    (hcond : ∀ S T : Finset V(G), Disjoint S T →
      0 ≤ (∑ x ∈ S, (f x : ℤ)) + (∑ x ∈ T, ((G.degree x.val : ℤ) - (g x : ℤ))) -
        (G.betweenEdgeCount (Subtype.val '' (S : Set V(G))) (Subtype.val '' (T : Set V(G))) : ℤ) -
        (({C : (G.deleteVerts
            (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).ConnectedComponent |
          Odd ((∑ v ∈ (Set.toFinite {v : V(G) | v.val ∈ V(C.val)}).toFinset, f v) +
            G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))))}).ncard : ℤ)) :
    ∃ F : Graph α β, F ≤s G ∧
      ∀ v : V(G), g v ≤ F.degree v.val ∧ F.degree v.val ≤ f v ∧ F.degree v.val ≡ f v [MOD 2] := by
  let o := Orientation.ofEdgeEnds G
  have hnoViol : ∀ U : Set (LovaszGadgetVert G g f),
      ¬ (lovaszGadgetGraph G o g f).IsTutteViolator U := by
    intro U hU
    obtain ⟨S, T, hST, hlt⟩ := exists_lovaszViolator_of_isTutteViolator o hgf hpar ⟨U, hU⟩
    have hge := hcond S T hST
    omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hnoViol
  refine ⟨factorOfLovaszGadgetSubgraph G o g f M,
    factorOfLovaszGadgetSubgraph_isSpanningSubgraph G o g f M, ?_⟩
  exact fun v ↦ degree_factorOfLovaszGadgetSubgraph_bounds_and_modEq hgf hM v

end MainTheorems

/-! ### Concrete Parallel-Edge Banana Witnesses -/

section BananaWitnesses

/-- Lovász's `(1, 3)`-parity barrier condition on the 3-edge parallel banana `Graph.banana 0 1 univ`
(`Fin 2`, `Fin 3`): every disjoint `S, T : Finset V(G)` satisfies nonnegative integer Lovász
margin. -/
theorem banana_satisfiesLovaszGFCondition_iff :
    let G : Graph (Fin 2) (Fin 3) := Graph.banana 0 1 (Set.univ : Set (Fin 3))
    (∀ S T : Finset V(G), Disjoint S T →
      0 ≤ (∑ _ ∈ S, ((3 : ℕ) : ℤ)) + (∑ x ∈ T, ((G.degree x.val : ℤ) - ((1 : ℕ) : ℤ))) -
        (G.betweenEdgeCount (Subtype.val '' (S : Set V(G))) (Subtype.val '' (T : Set V(G))) : ℤ) -
        (({C : (G.deleteVerts
            (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).ConnectedComponent |
          Odd ((∑ _ ∈ (Set.toFinite {v : V(G) | v.val ∈ V(C.val)}).toFinset, (3 : ℕ)) +
            G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))))}).ncard : ℤ)) := by
  classical
  dsimp only
  set G : Graph (Fin 2) (Fin 3) := Graph.banana 0 1 (Set.univ : Set (Fin 3))
  have hdeg : ∀ v : V(G), G.degree v.val = 3 := fun v ↦ by
    have hv : v.val = 0 ∨ v.val = 1 := by omega
    rcases hv with hv0 | hv1
    · rw [hv0, degree_banana_left (by decide : (0 : Fin 2) ≠ 1) Set.finite_univ, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    · rw [hv1, degree_banana_right (by decide : (0 : Fin 2) ≠ 1) Set.finite_univ, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
  have hbetween_le : ∀ S T : Finset V(G),
      G.betweenEdgeCount (Subtype.val '' (S : Set V(G))) (Subtype.val '' (T : Set V(G))) ≤ 3 :=
    fun S T ↦ by
      rw [betweenEdgeCount_def]
      calc (G.betweenEdgeSet _ _).ncard
          ≤ E(G).ncard := Set.ncard_le_ncard (G.betweenEdgeSet_subset_edgeSet _ _) (Set.toFinite _)
        _ ≤ (Set.univ : Set (Fin 3)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
        _ = 3 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro S T hST
  have hVcard : Fintype.card V(G) = 2 := by
    rw [Fintype.card_of_subtype (Finset.univ : Finset (Fin 2))
      (fun x ↦ by fin_cases x <;> simp [G])]
    decide
  have hcomp_le :
      ({C : (G.deleteVerts
          (Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G)))).ConnectedComponent |
        Odd ((∑ _ ∈ (Set.toFinite {v : V(G) | v.val ∈ V(C.val)}).toFinset, (3 : ℕ)) +
          G.betweenEdgeCount V(C.val) (Subtype.val '' (T : Set V(G))))}).ncard ≤
        2 - (S.card + T.card) := by
    let U := Subtype.val '' (S : Set V(G)) ∪ Subtype.val '' (T : Set V(G))
    have hVdel_card : V(G.deleteVerts U).ncard = 2 - (S.card + T.card) := by
      have hU_sub : U ⊆ V(G) := Set.union_subset (fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.property)
        (fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.property)
      have hU_card : U.ncard = S.card + T.card := by
        have hdisj : Disjoint (Subtype.val '' (S : Set V(G))) (Subtype.val '' (T : Set V(G))) :=
          (Set.disjoint_image_iff Subtype.val_injective).mpr (Finset.disjoint_coe.mpr hST)
        rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
          Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_coe_finset, Set.ncard_coe_finset]
      have hVG_card : V(G).ncard = 2 := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hVcard]
      have hdiff := Set.ncard_sdiff_add_ncard_of_subset hU_sub (Set.toFinite V(G))
      rw [vertexSet_deleteVerts]
      omega
    calc ({C : (G.deleteVerts U).ConnectedComponent | _}).ncard
        ≤ (Set.univ : Set (G.deleteVerts U).ConnectedComponent).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = (G.deleteVerts U).componentCount := by rw [Set.ncard_univ, componentCount_def]
      _ ≤ V(G.deleteVerts U).ncard := componentCount_le_ncard_vertexSet
      _ = 2 - (S.card + T.card) := hVdel_card
  by_cases hST_empty : S = ∅ ∧ T = ∅
  · rcases hST_empty with ⟨rfl, rfl⟩
    have hconn : G.Connected := by
      rw [connected_iff_forall_reachable]
      refine ⟨⟨0, by simp [G]⟩, fun x y hx hy ↦ ?_⟩
      have hx' : x = 0 ∨ x = 1 := by simpa [G] using hx
      have hy' : y = 0 ∨ y = 1 := by simpa [G] using hy
      have hadj : G.IsLink 0 0 1 := by simp [G]
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact Graph.Reachable.refl hx
      · exact hadj.reachable
      · exact hadj.symm.reachable
      · exact Graph.Reachable.refl hx
    let U₀ : Set (Fin 2) := Subtype.val '' ((∅ : Finset V(G)) : Set V(G)) ∪
      Subtype.val '' ((∅ : Finset V(G)) : Set V(G))
    have hU0 : U₀ = ∅ := by simp [U₀]
    have hdel : (G.deleteVerts U₀).Connected := by rwa [hU0, deleteVerts_empty]
    have hodd0 : ({C : (G.deleteVerts U₀).ConnectedComponent |
        Odd ((∑ _ ∈ (Set.toFinite {v : V(G) | v.val ∈ V(C.val)}).toFinset, (3 : ℕ)) +
          G.betweenEdgeCount V(C.val) (Subtype.val '' ((∅ : Finset V(G)) : Set V(G))))}).ncard =
        0 := by
      rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      intro C hC
      let C0 : (G.deleteVerts U₀).ConnectedComponent :=
        ⟨G.deleteVerts U₀, connected_iff_isConnectedComponentOf_self.mp hdel⟩
      obtain ⟨x, hx⟩ := C.property.nonempty
      have hCC0 : C = C0 := ConnectedComponent.eq_of_mem_of_mem hx (C.property.le.vertexSet_mono hx)
      rw [hCC0] at hC
      have hVC0 : V(C0.val) = V(G) := by
        change V(G.deleteVerts U₀) = V(G); rw [hU0, deleteVerts_empty]
      have hcardC0 : (Set.toFinite {v : V(G) | v.val ∈ V(C0.val)}).toFinset.card = 2 := by
        calc (Set.toFinite {v : V(G) | v.val ∈ V(C0.val)}).toFinset.card
            = Fintype.card V(G) := by
                rw [← Fintype.card_coe]; refine Fintype.card_congr
                  ⟨fun x ↦ x.val, fun v ↦ ⟨v, (Set.toFinite _).mem_toFinset.mpr
                    (by rw [hVC0]; exact v.property)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
          _ = 2 := hVcard
      have hT0 : G.betweenEdgeCount V(C0.val)
          (Subtype.val '' ((∅ : Finset V(G)) : Set V(G))) = 0 := by simp
      simp only [Set.mem_ofPred_eq, Finset.sum_const, smul_eq_mul, hcardC0, hT0, add_zero] at hC
      exact absurd hC (by decide)
    change 0 ≤ _
    rw [show ({C : (G.deleteVerts _).ConnectedComponent | _} : Set _).ncard = 0 from hodd0]
    simp
  · have hsumS : ∑ _ ∈ S, ((3 : ℕ) : ℤ) = 3 * (S.card : ℤ) := by
      simp [Finset.sum_const, mul_comm]
    have hsumT : ∑ x ∈ T, ((G.degree x.val : ℤ) - ((1 : ℕ) : ℤ)) = 2 * (T.card : ℤ) := by
      have hterm : ∀ x ∈ T, ((G.degree x.val : ℤ) - ((1 : ℕ) : ℤ)) = 2 :=
        fun x _ ↦ by rw [hdeg x]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hbet := hbetween_le S T
    have htot : S.card + T.card ≤ 2 := by
      rw [← Finset.card_union_of_disjoint hST]; exact (Finset.card_le_univ _).trans_eq hVcard
    have hpos : 1 ≤ S.card + T.card := by
      by_contra h0
      exact hST_empty ⟨Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
    rw [hsumS, hsumT]
    by_cases hS0 : S.card = 0
    · have hbet0 : G.betweenEdgeCount (Subtype.val '' (S : Set V(G)))
          (Subtype.val '' (T : Set V(G))) = 0 := by
        rw [Finset.card_eq_zero.mp hS0, Finset.coe_empty, Set.image_empty,
          betweenEdgeCount_empty_left]
      omega
    · by_cases hT0 : T.card = 0
      · have hbet0 : G.betweenEdgeCount (Subtype.val '' (S : Set V(G)))
            (Subtype.val '' (T : Set V(G))) = 0 := by
          rw [Finset.card_eq_zero.mp hT0, Finset.coe_empty, Set.image_empty,
            betweenEdgeCount_empty_right]
        omega
      · omega

/-- Concrete existence of a spanning subgraph `F ≤s G` of `G = Graph.banana 0 1 univ` (`Fin 2`,
`Fin 3`) satisfying `1 ≤ F.degree v.1 ≤ 3` and `F.degree v.1 ≡ 3 [MOD 2]` via
`exists_isSpanningSubgraph_degree_bounds_of_lovasz`. -/
theorem hasGFParityFactor_of_lovasz_banana :
    let G : Graph (Fin 2) (Fin 3) := Graph.banana 0 1 (Set.univ : Set (Fin 3))
    ∃ F : Graph (Fin 2) (Fin 3), F ≤s G ∧
      ∀ v : V(G), 1 ≤ F.degree v.val ∧ F.degree v.val ≤ 3 ∧ F.degree v.val ≡ 3 [MOD 2] :=
  exists_isSpanningSubgraph_degree_bounds_of_lovasz
    (fun _ ↦ by decide) (fun _ ↦ by decide) banana_satisfiesLovaszGFCondition_iff

end BananaWitnesses

end Graph
