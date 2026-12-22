module

public import PaperLib.Combinatorics.GraphFactor.Multigraph
public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import TauCeti.Combinatorics.Graph.Orientation.Basic

import PaperLib.Combinatorics.Graph.Degree
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Graph.Orientation.Subgraph

/-!
# Lovász's Gadget Graph for Multigraph Parity `(g, f)`-Factors

This module constructs Lovász's reduction gadget graph `Graph.lovaszGadgetGraph` associated to
a multigraph `G : Graph α β`, an orientation `o : G.Orientation`, and vertex capacity functions
`g, f : V(G) → ℕ` (generalizing Tutte's `f`-factor reduction to parity `(g, f)`-factors on finite
multigraphs with loops and parallel edges), defines the extracted spanning subgraph
`Graph.factorOfLovaszGadgetSubgraph`, proves that every perfect matching of
`Graph.lovaszGadgetGraph` projects to a spanning subgraph satisfying `g v ≤ F.degree v.1 ≤ f v`
and `F.degree v.1 ≡ f v [MOD 2]`, and provides concrete loop-bearing multigraph witnesses on
`Graph.bouquet`.

## Main declarations

* `Graph.LovaszGadgetVert`, `Graph.lovaszGadgetDartVert`, `Graph.lovaszGadgetDartSymm`,
  `Graph.lovaszGadgetGraph`: vertex type `(Σ v : V(G), Fin (g v) ⊕ Fin (f v - g v)) ⊕ (E(G) × Bool)`
  and simple graph structure replacing each vertex `v : V(G)` by `g v` independent vertices, a
  `(f v - g v)`-clique, and `G.degree v.1` dart vertices paired across edges.
* `Graph.lovaszGadgetFiber`, `Graph.lovaszGadgetDarts`: canonical fiber `A_v` and dart set `H_v`
  at each vertex `v : V(G)`.
* `Graph.factorOfLovaszGadgetSubgraph`: spanning subgraph of `G` retaining edges whose two darts
  are not matched to each other in a subgraph `M` of `Graph.lovaszGadgetGraph`.
* `Graph.ncard_lovaszGadgetDartVert_eq_degree_restrict`,
  `Graph.degree_factorOfLovaszGadgetSubgraph_bounds_and_modEq`: exact dart-count formula for
  restricted multigraph degrees and perfect-matching-to-factor projection theorem.
* `Graph.exists_isPerfectMatching_lovaszGadgetGraph_bouquet`,
  `Graph.isTutteViolator_bouquet_lovaszGadgetGraph`: concrete positive and negative witnesses on a
  single-loop bouquet.

## References

* Mateja Šajna, Andrew Wagner, *$\ell$-covering $k$-hypergraphs are quasi-eulerian*,
  arXiv:2101.11165 (2021) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph Sym2

universe u v

namespace Graph

/-! ### Private Combinatorial Helpers -/

section Helpers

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
    have hp_sub : p ⊆ t := by
      intro y hy; rcases hy with rfl | rfl
      · exact hx
      · exact hmem x hx
    have hp_card : p.ncard = 2 := Set.ncard_pair (hne x hx).symm
    let t' : Set γ := t \ p
    have ht'_fin : t'.Finite := ht.sdiff
    have hsum : t'.ncard + 2 = n := by
      rw [← hp_card, ← Set.ncard_union_eq Set.disjoint_sdiff_left ht'_fin (Set.toFinite p),
        Set.sdiff_union_of_subset hp_sub, hcard]
    have ht'_mem : ∀ y ∈ t', f y ∈ t' := by
      intro y ⟨hyt, hyp⟩
      refine ⟨hmem y hyt, fun hfy ↦ ?_⟩
      rcases hfy with hfx | hffx
      · have hy : y = f x := by rw [← hinv y hyt, hfx]
        exact hyp (Or.inr hy)
      · have hy : y = x := by rw [← hinv y hyt, hffx, hinv x hx]
        exact hyp (Or.inl hy)
    obtain ⟨r, hr⟩ := ih t'.ncard (by omega) t' ht'_fin rfl ht'_mem
      (fun y hy ↦ hinv y hy.1) (fun y hy ↦ hne y hy.1)
    exact ⟨r + 1, by omega⟩

end Helpers

/-! ### Lovász's Gadget Graph and Factor Extraction -/

section LovaszGadget

variable {α : Type u} {β : Type v}

/-- The vertex type of Lovász's gadget graph for multigraph `G` and capacities `g, f : V(G) → ℕ`:
at each vertex `v : V(G)`, an independent set `Fin (g v)`, a clique `Fin (f v - g v)`, together
with two opposite darts `(e, false)` and `(e, true)` for every edge `e : E(G)`. -/
abbrev LovaszGadgetVert (G : Graph α β) (g f : V(G) → ℕ) : Type (max u v) :=
  (Σ v : V(G), Fin (g v) ⊕ Fin (f v - g v)) ⊕ (E(G) × Bool)

/-- The endpoint vertex in `V(G)` to which a dart `d : E(G) × Bool` is attached under an
orientation `o : G.Orientation`: `o.tail d.1` when `d.2 = false`, and `o.head d.1` when
`d.2 = true`. -/
@[expose] def lovaszGadgetDartVert {G : Graph α β} (o : G.Orientation) (d : E(G) × Bool) :
    V(G) :=
  cond d.2 (o.head d.1) (o.tail d.1)

@[simp]
theorem lovaszGadgetDartVert_false {G : Graph α β} (o : G.Orientation) (e : E(G)) :
    lovaszGadgetDartVert o (e, false) = o.tail e := rfl

@[simp]
theorem lovaszGadgetDartVert_true {G : Graph α β} (o : G.Orientation) (e : E(G)) :
    lovaszGadgetDartVert o (e, true) = o.head e := rfl

/-- The reversal involution `d ↦ (d.1, !d.2)` on gadget darts `E(G) × Bool` (fixed-point-free
even on loops). -/
@[expose] def lovaszGadgetDartSymm {G : Graph α β} (d : E(G) × Bool) : E(G) × Bool :=
  (d.1, !d.2)

theorem lovaszGadgetDartSymm_def {G : Graph α β} (d : E(G) × Bool) :
    lovaszGadgetDartSymm d = (d.1, !d.2) := rfl

@[simp]
theorem lovaszGadgetDartSymm_symm {G : Graph α β} (d : E(G) × Bool) :
    lovaszGadgetDartSymm (lovaszGadgetDartSymm d) = d := by
  cases d with
  | mk e b => cases b <;> rfl

theorem lovaszGadgetDartSymm_ne {G : Graph α β} (d : E(G) × Bool) :
    lovaszGadgetDartSymm d ≠ d := by
  cases d with
  | mk e b => cases b <;> simp [lovaszGadgetDartSymm]

theorem isLink_lovaszGadgetDartVert {G : Graph α β} (o : G.Orientation) (d : E(G) × Bool) :
    G.IsLink d.1.val (lovaszGadgetDartVert o d).val
      (lovaszGadgetDartVert o (lovaszGadgetDartSymm d)).val := by
  cases d with
  | mk e b =>
    cases b
    · exact o.isLink e
    · exact (o.isLink e).symm

/-- **Lovász's gadget graph** associated to a multigraph `G : Graph α β`, an orientation
`o : G.Orientation`, and vertex capacities `g, f : V(G) → ℕ`. Each vertex `v : V(G)` carries an
independent set `R_v` of size `g v` and a clique `P_v` of size `f v - g v`, both completely joined
to the `G.degree v.1` dart vertices at `v`, while each dart `d` is joined to its opposite
`lovaszGadgetDartSymm d`. -/
@[expose] def lovaszGadgetGraph (G : Graph α β) (o : G.Orientation) (g f : V(G) → ℕ) :
    SimpleGraph (LovaszGadgetVert G g f) where
  Adj
    | .inl p, .inl q => p.1 = q.1 ∧ p ≠ q ∧ p.2.isRight ∧ q.2.isRight
    | .inl p, .inr d => lovaszGadgetDartVert o d = p.1
    | .inr d, .inl p => lovaszGadgetDartVert o d = p.1
    | .inr d₁, .inr d₂ => d₂ = lovaszGadgetDartSymm d₁
  symm.symm := by
    rintro (p | d₁) (q | d₂) hadj
    · exact ⟨hadj.1.symm, hadj.2.1.symm, hadj.2.2.2, hadj.2.2.1⟩
    · exact hadj
    · exact hadj
    · subst hadj; exact (lovaszGadgetDartSymm_symm d₁).symm
  loopless.irrefl := by
    rintro (p | d) hadj
    · exact hadj.2.1 rfl
    · exact lovaszGadgetDartSymm_ne d hadj.symm

theorem lovaszGadgetGraph_def (G : Graph α β) (o : G.Orientation) (g f : V(G) → ℕ) :
    (lovaszGadgetGraph G o g f).Adj = fun x y ↦ match x, y with
      | .inl p, .inl q => p.1 = q.1 ∧ p ≠ q ∧ p.2.isRight ∧ q.2.isRight
      | .inl p, .inr d => lovaszGadgetDartVert o d = p.1
      | .inr d, .inl p => lovaszGadgetDartVert o d = p.1
      | .inr d₁, .inr d₂ => d₂ = lovaszGadgetDartSymm d₁ := rfl

@[simp, grind =]
theorem lovaszGadgetGraph_adj_inl_inl (G : Graph α β) (o : G.Orientation) (g f : V(G) → ℕ)
    (p q : Σ v : V(G), Fin (g v) ⊕ Fin (f v - g v)) :
    (lovaszGadgetGraph G o g f).Adj (.inl p) (.inl q) ↔
      p.1 = q.1 ∧ p ≠ q ∧ p.2.isRight ∧ q.2.isRight := Iff.rfl

@[simp, grind =]
theorem lovaszGadgetGraph_adj_inl_inr (G : Graph α β) (o : G.Orientation) (g f : V(G) → ℕ)
    (p : Σ v : V(G), Fin (g v) ⊕ Fin (f v - g v)) (d : E(G) × Bool) :
    (lovaszGadgetGraph G o g f).Adj (.inl p) (.inr d) ↔
      lovaszGadgetDartVert o d = p.1 := Iff.rfl

@[simp, grind =]
theorem lovaszGadgetGraph_adj_inr_inl (G : Graph α β) (o : G.Orientation) (g f : V(G) → ℕ)
    (d : E(G) × Bool) (p : Σ v : V(G), Fin (g v) ⊕ Fin (f v - g v)) :
    (lovaszGadgetGraph G o g f).Adj (.inr d) (.inl p) ↔
      lovaszGadgetDartVert o d = p.1 := Iff.rfl

@[simp, grind =]
theorem lovaszGadgetGraph_adj_inr_inr (G : Graph α β) (o : G.Orientation) (g f : V(G) → ℕ)
    (d₁ d₂ : E(G) × Bool) :
    (lovaszGadgetGraph G o g f).Adj (.inr d₁) (.inr d₂) ↔
      d₂ = lovaszGadgetDartSymm d₁ := Iff.rfl

/-- The non-dart fiber `A_v` of `Graph.LovaszGadgetVert` over vertex `v : V(G)`, of cardinality
`g v + (f v - g v)` (which equals `f v` when `g v ≤ f v`). -/
@[expose] def lovaszGadgetFiber (G : Graph α β) (g f : V(G) → ℕ) (v : V(G)) :
    Set (LovaszGadgetVert G g f) :=
  {x | ∃ a : Fin (g v) ⊕ Fin (f v - g v), x = .inl ⟨v, a⟩}

theorem lovaszGadgetFiber_def (G : Graph α β) (g f : V(G) → ℕ) (v : V(G)) :
    lovaszGadgetFiber G g f v = {x | ∃ a : Fin (g v) ⊕ Fin (f v - g v), x = .inl ⟨v, a⟩} := rfl

@[simp]
theorem mem_lovaszGadgetFiber_iff (G : Graph α β) (g f : V(G) → ℕ) (v : V(G))
    (x : LovaszGadgetVert G g f) :
    x ∈ lovaszGadgetFiber G g f v ↔ ∃ a : Fin (g v) ⊕ Fin (f v - g v), x = .inl ⟨v, a⟩ :=
  Iff.rfl

/-- The set `H_v` of dart vertices in `Graph.LovaszGadgetVert` attached to `v : V(G)` under `o`. -/
@[expose] def lovaszGadgetDarts (G : Graph α β) (o : G.Orientation) (g f : V(G) → ℕ) (v : V(G)) :
    Set (LovaszGadgetVert G g f) :=
  {x | ∃ d : E(G) × Bool, x = .inr d ∧ lovaszGadgetDartVert o d = v}

theorem lovaszGadgetDarts_def (G : Graph α β) (o : G.Orientation) (g f : V(G) → ℕ) (v : V(G)) :
    lovaszGadgetDarts G o g f v =
      {x | ∃ d : E(G) × Bool, x = .inr d ∧ lovaszGadgetDartVert o d = v} := rfl

@[simp]
theorem mem_lovaszGadgetDarts_iff (G : Graph α β) (o : G.Orientation) (g f : V(G) → ℕ) (v : V(G))
    (x : LovaszGadgetVert G g f) :
    x ∈ lovaszGadgetDarts G o g f v ↔
      ∃ d : E(G) × Bool, x = .inr d ∧ lovaszGadgetDartVert o d = v := Iff.rfl

/-- The spanning subgraph of `G` extracted from a subgraph `M` of `Graph.lovaszGadgetGraph`: an
edge `e ∈ E(G)` is retained if and only if its two opposite darts are not matched to each other
in `M`. -/
@[expose] def factorOfLovaszGadgetSubgraph (G : Graph α β) (o : G.Orientation) (g f : V(G) → ℕ)
    (M : (lovaszGadgetGraph G o g f).Subgraph) : Graph α β :=
  G.restrict {e : β | ∃ he : e ∈ E(G),
    ¬ M.Adj (.inr (⟨e, he⟩, false)) (.inr (⟨e, he⟩, true))}

theorem factorOfLovaszGadgetSubgraph_def (G : Graph α β) (o : G.Orientation) (g f : V(G) → ℕ)
    (M : (lovaszGadgetGraph G o g f).Subgraph) :
    factorOfLovaszGadgetSubgraph G o g f M =
      G.restrict {e : β | ∃ he : e ∈ E(G),
        ¬ M.Adj (.inr (⟨e, he⟩, false)) (.inr (⟨e, he⟩, true))} := rfl

theorem factorOfLovaszGadgetSubgraph_isSpanningSubgraph (G : Graph α β) (o : G.Orientation)
    (g f : V(G) → ℕ) (M : (lovaszGadgetGraph G o g f).Subgraph) :
    factorOfLovaszGadgetSubgraph G o g f M ≤s G :=
  ⟨restrict_le, rfl⟩

theorem mem_edgeSet_factorOfLovaszGadgetSubgraph_iff (G : Graph α β) (o : G.Orientation)
    (g f : V(G) → ℕ) (M : (lovaszGadgetGraph G o g f).Subgraph) (e : β) :
    e ∈ E(factorOfLovaszGadgetSubgraph G o g f M) ↔
      ∃ he : e ∈ E(G), ¬ M.Adj (.inr (⟨e, he⟩, false)) (.inr (⟨e, he⟩, true)) := by
  rw [factorOfLovaszGadgetSubgraph_def, edgeSet_restrict]
  exact ⟨fun ⟨he, _, hnot⟩ ↦ ⟨he, hnot⟩, fun ⟨he, hnot⟩ ↦ ⟨he, he, hnot⟩⟩

end LovaszGadget

/-! ### Perfect Matching to Parity `(g, f)`-Factor Projection -/

section MatchingToFactor

variable {α : Type u} {β : Type v}

/-- For any edge subset `E₀ : Set β` in a finite-edge multigraph `G`, the number of gadget darts
attached to `v : V(G)` whose underlying edge lies in `E₀` equals `(G.restrict E₀).degree v.1`. -/
theorem ncard_lovaszGadgetDartVert_eq_degree_restrict {G : Graph α β} [Finite E(G)]
    (o : G.Orientation) (E₀ : Set β) (v : V(G)) :
    {d : E(G) × Bool | lovaszGadgetDartVert o d = v ∧ d.1.val ∈ E₀}.ncard =
      (G.restrict E₀).degree v.val := by
  classical
  have : Fintype E(G) := Fintype.ofFinite E(G)
  let H := G.restrict E₀
  have hHG : H ≤ G := restrict_le
  have hfinH : Finite E(H) := (Set.toFinite E(G)).subset hHG.edgeSet_mono |>.to_subtype
  have : Fintype E(H) := Fintype.ofFinite E(H)
  let oH : H.Orientation := o.restrict hHG
  let vH : V(H) := ⟨v.val, v.property⟩
  have hsum : oH.indegree vH + oH.outdegree vH = H.degree v.val :=
    oH.indegree_add_outdegree_eq_degree vH
  have hind : oH.indegree vH =
      (Finset.univ.filter fun e : E(G) ↦ e.val ∈ E(H) ∧ o.head e = v).card := by
    convert o.indegree_restrict hHG vH
  have hout : oH.outdegree vH =
      (Finset.univ.filter fun e : E(G) ↦ e.val ∈ E(H) ∧ o.tail e = v).card := by
    rw [← oH.indegree_reverse, show oH.reverse = o.reverse.restrict hHG from
      o.reverse_restrict hHG]
    convert o.reverse.indegree_restrict hHG vH using 4 with e
    rw [o.reverse_head]
  let S_true : Set (E(G) × Bool) :=
    {d : E(G) × Bool | lovaszGadgetDartVert o d = v ∧ d.1.val ∈ E₀ ∧ d.2 = true}
  let S_false : Set (E(G) × Bool) :=
    {d : E(G) × Bool | lovaszGadgetDartVert o d = v ∧ d.1.val ∈ E₀ ∧ d.2 = false}
  have hdisj : Disjoint S_true S_false := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    have ht := h1.2.2; have hf := h2.2.2; rw [ht] at hf; cases hf
  have hunion : {d : E(G) × Bool | lovaszGadgetDartVert o d = v ∧ d.1.val ∈ E₀} =
      S_true ∪ S_false := by
    ext ⟨e, b⟩
    cases b <;> simp [S_true, S_false]
  have hcard_true : S_true.ncard =
      (Finset.univ.filter fun e : E(G) ↦ e.val ∈ E(H) ∧ o.head e = v).card := by
    let e_bij : S_true ≃ {e : E(G) // e.val ∈ E(H) ∧ o.head e = v} :=
      { toFun d := ⟨d.val.1, by
          refine ⟨(edgeSet_restrict G E₀).symm ▸ ⟨d.val.1.property, d.property.2.1⟩, ?_⟩
          have h1 := d.property.1
          rw [lovaszGadgetDartVert, d.property.2.2, Bool.cond_true] at h1
          exact h1⟩
        invFun e := ⟨(e.val, true), by
          refine ⟨by simpa using e.property.2, ?_, rfl⟩
          exact ((edgeSet_restrict G E₀).subset e.property.1).2⟩
        left_inv d := Subtype.ext (Prod.ext rfl d.property.2.2.symm)
        right_inv e := rfl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e_bij, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Finset.univ.filter fun e : E(G) ↦ e.val ∈ E(H) ∧ o.head e = v)
        (fun e ↦ by simp)]
  have hcard_false : S_false.ncard =
      (Finset.univ.filter fun e : E(G) ↦ e.val ∈ E(H) ∧ o.tail e = v).card := by
    let e_bij : S_false ≃ {e : E(G) // e.val ∈ E(H) ∧ o.tail e = v} :=
      { toFun d := ⟨d.val.1, by
          refine ⟨(edgeSet_restrict G E₀).symm ▸ ⟨d.val.1.property, d.property.2.1⟩, ?_⟩
          have h1 := d.property.1
          rw [lovaszGadgetDartVert, d.property.2.2, Bool.cond_false] at h1
          exact h1⟩
        invFun e := ⟨(e.val, false), by
          refine ⟨by simpa using e.property.2, ?_, rfl⟩
          exact ((edgeSet_restrict G E₀).subset e.property.1).2⟩
        left_inv d := Subtype.ext (Prod.ext rfl d.property.2.2.symm)
        right_inv e := rfl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e_bij, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Finset.univ.filter fun e : E(G) ↦ e.val ∈ E(H) ∧ o.tail e = v)
        (fun e ↦ by simp)]
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    hcard_true, hcard_false, ← hind, ← hout, hsum]

private theorem not_adj_symm_iff_mem_edgeSet {G : Graph α β} {o : G.Orientation}
    {g f : V(G) → ℕ} {M : (lovaszGadgetGraph G o g f).Subgraph} (d : E(G) × Bool) :
    ¬ M.Adj (.inr d) (.inr (lovaszGadgetDartSymm d)) ↔
      d.1.val ∈ E(factorOfLovaszGadgetSubgraph G o g f M) := by
  rw [mem_edgeSet_factorOfLovaszGadgetSubgraph_iff]
  cases hd : d with
  | mk e b =>
    cases b
    · simp only [lovaszGadgetDartSymm, Bool.not_false]
      exact ⟨fun h ↦ ⟨e.property, h⟩, fun ⟨_, h⟩ ↦ h⟩
    · simp only [lovaszGadgetDartSymm, Bool.not_true]
      exact ⟨fun h ↦ ⟨e.property, fun h' ↦ h h'.symm⟩, fun ⟨_, h⟩ h' ↦ h h'.symm⟩

/-- Every perfect matching `M` of `Graph.lovaszGadgetGraph` projects via
`Graph.factorOfLovaszGadgetSubgraph` to a spanning subgraph `F ≤s G` whose vertex degrees satisfy
`g v ≤ F.degree v.1`, `F.degree v.1 ≤ f v`, and `F.degree v.1 ≡ f v [MOD 2]` whenever
`g v ≤ f v`. -/
theorem degree_factorOfLovaszGadgetSubgraph_bounds_and_modEq {G : Graph α β} [Finite E(G)]
    {o : G.Orientation} {g f : V(G) → ℕ} (hgf : ∀ v : V(G), g v ≤ f v)
    {M : (lovaszGadgetGraph G o g f).Subgraph} (hM : M.IsPerfectMatching) (v : V(G)) :
    let F := factorOfLovaszGadgetSubgraph G o g f M
    g v ≤ F.degree v.val ∧ F.degree v.val ≤ f v ∧ F.degree v.val ≡ f v [MOD 2] := by
  classical
  intro F
  let Fiber := Fin (g v) ⊕ Fin (f v - g v)
  let A_ext : Set Fiber := {a | ∃ d : E(G) × Bool, M.Adj (.inl ⟨v, a⟩) (.inr d)}
  let A_int : Set Fiber := A_extᶜ
  let D_v : Set (E(G) × Bool) := {d | lovaszGadgetDartVert o d = v ∧ d.1.val ∈ E(F)}
  have hF_eq : G.restrict E(F) = F := by
    dsimp only [F]
    rw [factorOfLovaszGadgetSubgraph_def, edgeSet_restrict, restrict_edgeSet_inter]
  have hdeg_eq : F.degree v.val = A_ext.ncard := by
    have hD : D_v.ncard = F.degree v.val := by
      simpa only [hF_eq] using ncard_lovaszGadgetDartVert_eq_degree_restrict o E(F) v
    have h_toD : ∀ a : A_ext,
        lovaszGadgetDartVert o a.property.choose = v ∧ a.property.choose.1.val ∈ E(F) := fun a ↦ by
      have hadj : M.Adj (.inl ⟨v, a.val⟩) (.inr a.property.choose) := a.property.choose_spec
      have hv : lovaszGadgetDartVert o a.property.choose = v :=
        (lovaszGadgetGraph_adj_inl_inr G o g f ⟨v, a.val⟩ _).mp hadj.adj_sub
      have hnot : ¬ M.Adj (.inr a.property.choose) (.inr
          (lovaszGadgetDartSymm a.property.choose)) := by
        intro hsymm
        cases hM.1.eq_of_adj_right hadj hsymm.symm
      exact ⟨hv, (not_adj_symm_iff_mem_edgeSet a.property.choose).mp hnot⟩
    have h_toA : ∀ d : D_v, ∃ a : Fiber, M.Adj (.inl ⟨v, a⟩) (.inr d.val) := fun d ↦ by
      have hnot : ¬ M.Adj (.inr d.val) (.inr (lovaszGadgetDartSymm d.val)) :=
        (not_adj_symm_iff_mem_edgeSet d.val).mpr d.property.2
      obtain ⟨w, hdw, -⟩ := hM.1 (hM.2 (.inr d.val))
      rcases w with ⟨v', a⟩ | d₂
      · have hv' : v = v' :=
          d.property.1.symm.trans
              ((lovaszGadgetGraph_adj_inr_inl G o g f d.val ⟨v', a⟩).mp hdw.adj_sub)
        subst hv'; exact ⟨a, hdw.symm⟩
      · have hd₂ : d₂ = lovaszGadgetDartSymm d.val :=
          (lovaszGadgetGraph_adj_inr_inr G o g f d.val d₂).mp hdw.adj_sub
        subst hd₂; exact (hnot hdw).elim
    let e_bij : A_ext ≃ D_v :=
      { toFun a := ⟨a.property.choose, h_toD a⟩
        invFun d := ⟨(h_toA d).choose, ⟨d.val, (h_toA d).choose_spec⟩⟩
        left_inv a := by
          apply Subtype.ext
          have hadj := a.property.choose_spec
          have hchoose := (h_toA ⟨a.property.choose, h_toD a⟩).choose_spec
          exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hM.1.eq_of_adj_right hchoose hadj))).2
        right_inv d := by
          apply Subtype.ext
          let a := (h_toA d).choose
          have ha : M.Adj (.inl ⟨v, a⟩) (.inr d.val) := (h_toA d).choose_spec
          have hmem : a ∈ A_ext := ⟨d.val, ha⟩
          exact Sum.inr.inj (hM.1.eq_of_adj_left hmem.choose_spec ha) }
    rw [← hD, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e_bij.symm
  have hR_sub : ∀ i : Fin (g v), (.inl i : Fiber) ∈ A_ext := fun i ↦ by
    obtain ⟨w, hiw, -⟩ := hM.1 (hM.2 (.inl ⟨v, .inl i⟩))
    rcases w with p | d
    · have hadj := (lovaszGadgetGraph_adj_inl_inl G o g f ⟨v, .inl i⟩ p).mp hiw.adj_sub
      simp at hadj
    · exact ⟨d, hiw⟩
  have hR_le : g v ≤ A_ext.ncard := by
    let e_R : Fin (g v) → A_ext := fun i ↦ ⟨.inl i, hR_sub i⟩
    have he_inj : Function.Injective e_R := fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)
    have hcard : Nat.card (Fin (g v)) ≤ Nat.card A_ext := Nat.card_le_card_of_injective e_R he_inj
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    exact hcard
  have hA_int_partner : ∀ a ∈ A_int,
      ∃ b : Fiber, M.Adj (.inl ⟨v, a⟩) (.inl ⟨v, b⟩) ∧ b ∈ A_int ∧ b ≠ a := fun a ha ↦ by
    obtain ⟨w, haw, -⟩ := hM.1 (hM.2 (.inl ⟨v, a⟩))
    rcases w with ⟨v', b⟩ | d
    · have hadj := (lovaszGadgetGraph_adj_inl_inl G o g f ⟨v, a⟩ ⟨v', b⟩).mp haw.adj_sub
      have hv' : v' = v := hadj.1.symm
      subst hv'
      refine ⟨b, haw, fun ⟨d, hbd⟩ ↦ ?_, fun hba ↦ hadj.2.1 (by rw [hba])⟩
      cases hM.1.eq_of_adj_left hbd haw.symm
    · exact (ha ⟨d, haw⟩).elim
  let τ : Fiber → Fiber := fun a ↦ if ha : a ∈ A_int then (hA_int_partner a ha).choose else a
  have hA_int_even : Even A_int.ncard := by
    refine even_ncard_of_involutive (Set.toFinite A_int) τ ?_ ?_ ?_
    · intro a ha; simp only [τ, ha, ↓reduceDIte]; exact (hA_int_partner a ha).choose_spec.2.1
    · intro a ha
      have hspec := (hA_int_partner a ha).choose_spec
      have hb : τ a ∈ A_int := by simp only [τ, ha, ↓reduceDIte]; exact hspec.2.1
      have hspec2 := (hA_int_partner (τ a) hb).choose_spec
      simp only [τ, ha, ↓reduceDIte, hspec.2.1] at hspec2 ⊢
      exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (hM.1.eq_of_adj_left hspec2.1 hspec.1.symm))).2
    · intro a ha; simp only [τ, ha, ↓reduceDIte]; exact (hA_int_partner a ha).choose_spec.2.2
  have hsum : A_ext.ncard + A_int.ncard = f v := by
    rw [Set.ncard_add_ncard_compl A_ext, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
    have hv : g v ≤ f v := hgf v
    omega
  obtain ⟨r, hr⟩ := hA_int_even
  rw [hdeg_eq]
  refine ⟨hR_le, by omega, ?_⟩
  rw [Nat.ModEq]
  omega

end MatchingToFactor

/-! ### Concrete Multigraph Gadget Witnesses -/

section Witnesses

/-- Positive witness on a single-loop bouquet `G = Graph.bouquet (0 : Fin 1) {0}` with
`(g, f) = (0, 2)`: Lovász's gadget graph admits an explicit perfect matching `M` whose projected
spanning subgraph `F = factorOfLovaszGadgetSubgraph G o g f M` has `F.degree 0 = 2`. -/
theorem exists_isPerfectMatching_lovaszGadgetGraph_bouquet :
    let G : Graph (Fin 1) (Fin 1) := Graph.bouquet 0 ({0} : Set (Fin 1))
    let o := Orientation.ofEdgeEnds G
    ∃ M : (lovaszGadgetGraph G o (fun _ ↦ 0) (fun _ ↦ 2)).Subgraph,
      M.IsPerfectMatching ∧
      (factorOfLovaszGadgetSubgraph G o (fun _ ↦ 0) (fun _ ↦ 2) M).degree 0 = 2 := by
  dsimp only
  let G : Graph (Fin 1) (Fin 1) := Graph.bouquet 0 ({0} : Set (Fin 1))
  let o := Orientation.ofEdgeEnds G
  let g : V(G) → ℕ := fun _ ↦ 0
  let f : V(G) → ℕ := fun _ ↦ 2
  let v₀ : V(G) := ⟨0, by simp [G]⟩
  let e₀ : E(G) := ⟨0, by simp [G]⟩
  let x₀ : LovaszGadgetVert G g f := .inl ⟨v₀, .inr 0⟩
  let x₁ : LovaszGadgetVert G g f := .inl ⟨v₀, .inr 1⟩
  let y₀ : LovaszGadgetVert G g f := .inr (e₀, false)
  let y₁ : LovaszGadgetVert G g f := .inr (e₀, true)
  let rel : LovaszGadgetVert G g f → LovaszGadgetVert G g f → Prop := fun a b ↦
    (a = x₀ ∧ b = y₀) ∨ (a = y₀ ∧ b = x₀) ∨
      (a = x₁ ∧ b = y₁) ∨ (a = y₁ ∧ b = x₁)
  let M : (lovaszGadgetGraph G o g f).Subgraph :=
    { verts := Set.univ
      Adj := rel
      adj_sub := by
        rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rw [lovaszGadgetGraph_adj_inl_inr]; exact Subsingleton.elim _ _
        · rw [lovaszGadgetGraph_adj_inr_inl]; exact Subsingleton.elim _ _
        · rw [lovaszGadgetGraph_adj_inl_inr]; exact Subsingleton.elim _ _
        · rw [lovaszGadgetGraph_adj_inr_inl]; exact Subsingleton.elim _ _
      edge_vert _ := Set.mem_univ _
      symm := ⟨fun a b h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [rel]⟩ }
  let tag : LovaszGadgetVert G g f → ℕ
    | .inl ⟨_, .inr k⟩ => k.val
    | .inr (_, false) => 2
    | .inr (_, true) => 3
    | .inl ⟨_, .inl _⟩ => 4
  have hM : M.IsPerfectMatching := by
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    rintro (⟨v, a⟩ | ⟨e, b⟩)
    · have hv : v = v₀ := Subsingleton.elim _ _
      subst hv
      rcases a with i | k
      · exact i.elim0
      · have hk2 : k.val < 2 := k.isLt
        rcases (by omega : k.val = 0 ∨ k.val = 1) with hk0 | hk1
        · have hk : k = 0 := Fin.ext (by simpa [g, f] using hk0)
          subst hk
          refine ⟨y₀, Or.inl ⟨rfl, rfl⟩, ?_⟩
          rintro z (⟨-, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
          · rfl
          · have ht := congrArg tag h1; change 0 = 2 at ht; omega
          · have ht := congrArg tag h1; change 0 = 1 at ht; omega
          · have ht := congrArg tag h1; change 0 = 3 at ht; omega
        · have hk : k = 1 := Fin.ext (by simpa [g, f] using hk1)
          subst hk
          refine ⟨y₁, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
          rintro z (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, rfl⟩ | ⟨h1, -⟩)
          · have ht := congrArg tag h1; change 1 = 0 at ht; omega
          · have ht := congrArg tag h1; change 1 = 2 at ht; omega
          · rfl
          · have ht := congrArg tag h1; change 1 = 3 at ht; omega
    · have he : e = e₀ := Subsingleton.elim _ _
      subst he
      cases b
      · refine ⟨x₀, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
        rintro z (⟨h1, -⟩ | ⟨-, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
        · have ht := congrArg tag h1; change 2 = 0 at ht; omega
        · rfl
        · have ht := congrArg tag h1; change 2 = 1 at ht; omega
        · have ht := congrArg tag h1; change 2 = 3 at ht; omega
      · refine ⟨x₁, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
        rintro z (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, rfl⟩)
        · have ht := congrArg tag h1; change 3 = 0 at ht; omega
        · have ht := congrArg tag h1; change 3 = 2 at ht; omega
        · have ht := congrArg tag h1; change 3 = 1 at ht; omega
        · rfl
  refine ⟨M, hM, ?_⟩
  have hG : G.degree 0 = 2 := by
    rw [degree_bouquet 0 (Set.finite_singleton 0), Set.ncard_singleton, mul_one]
  have hnot : ¬ M.Adj (.inr (e₀, false)) (.inr (e₀, true)) := by
    rintro (⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩)
    · have ht := congrArg tag h1; change 2 = 0 at ht; omega
    · have ht := congrArg tag h2; change 3 = 0 at ht; omega
    · have ht := congrArg tag h1; change 2 = 1 at ht; omega
    · have ht := congrArg tag h2; change 3 = 1 at ht; omega
  have hE : E(factorOfLovaszGadgetSubgraph G o g f M) = E(G) := by
    ext e
    rw [mem_edgeSet_factorOfLovaszGadgetSubgraph_iff]
    refine ⟨fun ⟨he, _⟩ ↦ he, fun he ↦ ⟨he, ?_⟩⟩
    have : (⟨e, he⟩ : E(G)) = e₀ := Subsingleton.elim _ _
    rw [this]
    exact hnot
  have hEq : factorOfLovaszGadgetSubgraph G o g f M = G :=
    (Compatible.of_le_le (factorOfLovaszGadgetSubgraph_isSpanningSubgraph G o g f M).le le_rfl).ext
      (factorOfLovaszGadgetSubgraph_isSpanningSubgraph G o g f M).vertexSet_eq hE
  rw [hEq, hG]

/-- Negative witness on a single-loop bouquet `G = Graph.bouquet (0 : Fin 1) {0}` with
`g = f ≡ 3`: the dart pair `U = {.inr (e₀, false), .inr (e₀, true)}` (`U.ncard = 2`) is a Tutte
violator of `Graph.lovaszGadgetGraph` leaving `3` isolated odd components. -/
theorem isTutteViolator_bouquet_lovaszGadgetGraph :
    let G : Graph (Fin 1) (Fin 1) := Graph.bouquet 0 ({0} : Set (Fin 1))
    let o := Orientation.ofEdgeEnds G
    let e₀ : E(G) := ⟨0, by simp [G]⟩
    (lovaszGadgetGraph G o (fun _ ↦ 3) (fun _ ↦ 3)).IsTutteViolator
      {.inr (e₀, false), .inr (e₀, true)} := by
  dsimp only
  let G : Graph (Fin 1) (Fin 1) := Graph.bouquet 0 ({0} : Set (Fin 1))
  let o := Orientation.ofEdgeEnds G
  let g : V(G) → ℕ := fun _ ↦ 3
  let f : V(G) → ℕ := fun _ ↦ 3
  let v₀ : V(G) := ⟨0, by simp [G]⟩
  let e₀ : E(G) := ⟨0, by simp [G]⟩
  let U : Set (LovaszGadgetVert G g f) := {.inr (e₀, false), .inr (e₀, true)}
  have hU_card : U.ncard = 2 := Set.ncard_pair (by simp)
  let HU := ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts U).coe
  let mkV (i : Fin 3) :
      ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts U).verts :=
    ⟨.inl ⟨v₀, .inl i⟩, ⟨Set.mem_univ _, by simp [U]⟩⟩
  have hsupp_sing : ∀ i : Fin 3, (HU.connectedComponentMk (mkV i)).supp = {mkV i} := by
    intro i
    ext z
    constructor
    · intro hz
      rw [Set.mem_singleton_iff]
      have hreach : HU.Reachable (mkV i) z :=
        (SimpleGraph.ConnectedComponent.exact
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hz)).symm
      obtain ⟨walk⟩ := hreach
      cases walk with
      | nil => rfl
      | @cons _ w _ hadj _ =>
        exfalso
        have hadj' : (lovaszGadgetGraph G o g f).Adj (mkV i).val w.val := by
          change ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts U).Adj (mkV i).val w.val
            at hadj
          rw [SimpleGraph.Subgraph.deleteVerts_adj] at hadj
          exact hadj.2.2.2.2
        cases hw : w.val with
        | inl q =>
          have h0 : (mkV i).val = .inl ⟨v₀, .inl i⟩ := rfl
          rw [h0, hw, lovaszGadgetGraph_adj_inl_inl] at hadj'
          simp at hadj'
        | inr d =>
          have hd : d = (e₀, false) ∨ d = (e₀, true) := by
            cases d with
            | mk ed bd =>
              have hed : ed = e₀ := Subsingleton.elim _ _
              subst hed
              cases bd <;> simp
          rcases hd with rfl | rfl
          · exact w.property.2 (hw ▸ Or.inl rfl)
          · exact w.property.2 (hw ▸ Or.inr rfl)
    · rintro rfl
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
  let emb : Fin 3 → HU.oddComponents := fun i ↦
    ⟨HU.connectedComponentMk (mkV i), by
      change Odd (HU.connectedComponentMk (mkV i)).supp.ncard
      rw [hsupp_sing i, Set.ncard_singleton]
      exact ⟨0, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun i j h ↦ by
    have hmem : mkV i ∈ (HU.connectedComponentMk (mkV j)).supp := by
      rw [← congrArg (fun x : HU.oddComponents ↦ x.val.supp) h, hsupp_sing i]
      exact Set.mem_singleton _
    rw [hsupp_sing j, Set.mem_singleton_iff] at hmem
    let idx : ((⊤ : (lovaszGadgetGraph G o g f).Subgraph).deleteVerts U).verts → ℕ := fun z ↦
      match z.val with | .inl ⟨_, .inl k⟩ => (k : ℕ) | _ => 99
    exact Fin.ext (congrArg idx hmem)
  have hodd_ge : 3 ≤ HU.oddComponents.ncard := by
    have h1 : Nat.card (Fin 3) ≤ Nat.card HU.oddComponents :=
      Nat.card_le_card_of_injective emb hemb_inj
    simpa [Nat.card_coe_set_eq] using h1
  change U.ncard < HU.oddComponents.ncard
  omega

end Witnesses

end Graph
