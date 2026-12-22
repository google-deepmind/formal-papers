module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Vertex Orderings and Strength of Simple Graphs

This module develops bijective vertex orderings `SimpleGraph.IsVertexOrdering`, ordering strength
`SimpleGraph.orderingStrength`, and graph strength `SimpleGraph.strength` on canonical Mathlib
`SimpleGraph` carriers (following Ichishima, Muntaner-Batle, and Oshima 2018), together with
subgraph monotonicity, graph-isomorphism invariance, minimum-degree and vertex-isoperimetric
lower bounds, a $K_{2,3}$-free Cauchy--Schwarz neighborhood lower bound, and exact evaluations on
complete graphs, `pathGraph 3`, and `cycleGraph 4`.

## Main declarations

- **Vertex orderings**: `SimpleGraph.IsVertexOrdering`, `SimpleGraph.isVertexOrdering_def`,
  `SimpleGraph.isVertexOrdering_iff`, `SimpleGraph.IsVertexOrdering.one_le`,
  `SimpleGraph.IsVertexOrdering.pos`, `SimpleGraph.IsVertexOrdering.le_card`,
  `SimpleGraph.IsVertexOrdering.le_fintypeCard`, `SimpleGraph.IsVertexOrdering.injective`,
  `SimpleGraph.IsVertexOrdering.exists_eq`, `SimpleGraph.isVertexOrdering_comp_equiv_iff`,
  `SimpleGraph.isVertexOrdering_of_equiv_fin`, `SimpleGraph.IsVertexOrdering.toEquiv`,
  `SimpleGraph.exists_isVertexOrdering`, `SimpleGraph.IsVertexOrdering.card_subset_le`,
  `SimpleGraph.IsVertexOrdering.exists_mem_ge_card`.
- **Ordering strength and graph strength**: `SimpleGraph.orderingStrength`,
  `SimpleGraph.orderingStrength_def`, `SimpleGraph.orderingStrength_bot`,
  `SimpleGraph.add_le_orderingStrength`, `SimpleGraph.orderingStrength_le_iff`,
  `SimpleGraph.exists_adj_orderingStrength_eq`, `SimpleGraph.orderingStrength_eq_sup_edgeFinset`,
  `SimpleGraph.orderingStrength_mono`, `SimpleGraph.Iso.orderingStrength_comp`,
  `SimpleGraph.strength`, `SimpleGraph.strength_def`, `SimpleGraph.strength_le_orderingStrength`,
  `SimpleGraph.exists_isVertexOrdering_strength_eq`, `SimpleGraph.le_strength_iff`,
  `SimpleGraph.strength_le_iff`, `SimpleGraph.strength_bot`,
  `SimpleGraph.three_le_strength_of_ne_bot`, `SimpleGraph.strength_mono`,
  `SimpleGraph.Iso.strength_eq`.
- **Lower bounds**: `SimpleGraph.card_add_le_strength_of_le_degree`,
  `SimpleGraph.IsRegularOfDegree.card_add_degree_le_strength`,
  `SimpleGraph.le_strength_of_indep_neighbor_bound`,
  `SimpleGraph.mul_sq_le_card_biUnion_neighborFinset_of_commonNeighbors_le_two`.
- **Exact evaluations & witnesses**: `SimpleGraph.strength_top`,
  `SimpleGraph.strength_top_of_card_le_one`, `SimpleGraph.strength_cycleGraph_four`,
  `SimpleGraph.strength_pathGraph_three`, `SimpleGraph.strength_witnesses`.

## References

* Melissa A. Huggan, M. E. Messinger, Dylan Pearson, *A note on the strength of a hypercube*,
  arXiv:2507.21908 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Vertex Orderings -/

section VertexOrdering

variable {V W : Type*}

/-- A map `f : V → ℕ` on a finite vertex type `V` is a **vertex ordering** if it bijects `V` onto
`{1, 2, ..., |V|}`. -/
@[nolint unusedArguments]
def IsVertexOrdering (V : Type*) [Finite V] (f : V → ℕ) : Prop :=
  Set.BijOn f Set.univ (Set.Icc 1 (Nat.card V))

/-- Definitional expansion of `SimpleGraph.IsVertexOrdering`. -/
theorem isVertexOrdering_def (V : Type*) [Finite V] (f : V → ℕ) :
    IsVertexOrdering V f = Set.BijOn f Set.univ (Set.Icc 1 (Nat.card V)) := rfl

/-- Characterization of `SimpleGraph.IsVertexOrdering`. -/
@[simp, grind =]
theorem isVertexOrdering_iff [Finite V] {f : V → ℕ} :
    IsVertexOrdering V f ↔ Set.BijOn f Set.univ (Set.Icc 1 (Nat.card V)) := Iff.rfl

/-- Every value of a vertex ordering is at least `1`. -/
theorem IsVertexOrdering.one_le [Finite V] {f : V → ℕ} (hf : IsVertexOrdering V f) (v : V) :
    1 ≤ f v :=
  (hf.mapsTo (Set.mem_univ v)).1

/-- Every value of a vertex ordering is positive. -/
theorem IsVertexOrdering.pos [Finite V] {f : V → ℕ} (hf : IsVertexOrdering V f) (v : V) :
    0 < f v :=
  Nat.pos_of_ne_zero (by have := hf.one_le v; omega)

/-- Every value of a vertex ordering is at most `Nat.card V`. -/
theorem IsVertexOrdering.le_card [Finite V] {f : V → ℕ} (hf : IsVertexOrdering V f) (v : V) :
    f v ≤ Nat.card V :=
  (hf.mapsTo (Set.mem_univ v)).2

/-- Every value of a vertex ordering is at most `Fintype.card V`. -/
theorem IsVertexOrdering.le_fintypeCard [Fintype V] {f : V → ℕ} (hf : IsVertexOrdering V f)
    (v : V) : f v ≤ Fintype.card V := by
  simpa only [Nat.card_eq_fintype_card] using hf.le_card v

/-- A vertex ordering is injective on `V`. -/
theorem IsVertexOrdering.injective [Finite V] {f : V → ℕ} (hf : IsVertexOrdering V f) :
    Function.Injective f :=
  Set.injOn_univ.mp hf.injOn

/-- A vertex ordering gives a `Set.BijOn` bijection onto `{1, ..., Nat.card V}`. -/
theorem IsVertexOrdering.bijOn [Finite V] {f : V → ℕ} (hf : IsVertexOrdering V f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Nat.card V)) :=
  hf

/-- Every integer `k` with `1 ≤ k ≤ Nat.card V` occurs at a unique vertex under a vertex
ordering. -/
theorem IsVertexOrdering.exists_eq [Finite V] {f : V → ℕ} (hf : IsVertexOrdering V f)
    {k : ℕ} (h1 : 1 ≤ k) (hn : k ≤ Nat.card V) : ∃! v : V, f v = k := by
  obtain ⟨v, -, hv⟩ := hf.surjOn ⟨h1, hn⟩
  exact ⟨v, hv, fun w hw ↦ hf.injective (hw.trans hv.symm)⟩

/-- Transport of vertex orderings along an equivalence `e : W ≃ V`. -/
theorem isVertexOrdering_comp_equiv_iff [Finite V] [Finite W] (e : W ≃ V) (f : V → ℕ) :
    IsVertexOrdering W (f ∘ e) ↔ IsVertexOrdering V f := by
  rw [isVertexOrdering_iff, isVertexOrdering_iff, Nat.card_congr e]
  have hbij : Set.BijOn e Set.univ Set.univ := e.bijective.bijOn_univ
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp hbij⟩
  have h' := h.comp e.symm.bijective.bijOn_univ
  rwa [show (f ∘ e) ∘ e.symm = f from funext fun v ↦ congrArg f (e.apply_symm_apply v)] at h'

/-- Any equivalence `e : V ≃ Fin (Nat.card V)` induces a vertex ordering `v ↦ (e v : ℕ) + 1`. -/
theorem isVertexOrdering_of_equiv_fin [Finite V] (e : V ≃ Fin (Nat.card V)) :
    IsVertexOrdering V (fun v ↦ (e v : ℕ) + 1) := by
  refine ⟨fun v _ ↦ ⟨Nat.le_add_left 1 _, (e v).isLt⟩, ?_, fun k hk ↦ ?_⟩
  · intro u _ v _ huv
    dsimp only at huv
    exact e.injective (Fin.ext (by omega))
  · rcases hk with ⟨hk1, hkcard⟩
    refine ⟨e.symm ⟨k - 1, by omega⟩, Set.mem_univ _, ?_⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    exact Nat.sub_add_cancel hk1

/-- Any `Fintype` equivalence `e : V ≃ Fin (Fintype.card V)` induces a vertex ordering. -/
theorem isVertexOrdering_of_fintype_equiv [Fintype V] (e : V ≃ Fin (Fintype.card V)) :
    IsVertexOrdering V (fun v ↦ (e v : ℕ) + 1) := by
  have hcard : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  refine ⟨fun v _ ↦ ⟨Nat.le_add_left 1 _, lt_of_lt_of_eq (e v).isLt hcard.symm⟩, ?_, fun k hk ↦ ?_⟩
  · intro u _ v _ huv
    dsimp only at huv
    exact e.injective (Fin.ext (by omega))
  · rw [hcard] at hk
    rcases hk with ⟨hk1, hkcard⟩
    refine ⟨e.symm ⟨k - 1, by omega⟩, Set.mem_univ _, ?_⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
    exact Nat.sub_add_cancel hk1

/-- Bundled equivalence `V ≃ Fin (Nat.card V)` associated to a vertex ordering `f`. -/
noncomputable def IsVertexOrdering.toEquiv [Finite V] {f : V → ℕ}
    (hf : IsVertexOrdering V f) : V ≃ Fin (Nat.card V) where
  toFun v := ⟨f v - 1, by have := hf.one_le v; have := hf.le_card v; omega⟩
  invFun i := (hf.exists_eq (Nat.succ_le_succ (Nat.zero_le i.val)) i.isLt).choose
  left_inv v := by
    have hspec := (hf.exists_eq
      (Nat.succ_le_succ (Nat.zero_le (f v - 1)))
      (by have := hf.one_le v; have := hf.le_card v; omega)).choose_spec.1
    exact hf.injective (by rw [hspec]; exact Nat.sub_add_cancel (hf.one_le v))
  right_inv i := by
    have hspec := (hf.exists_eq (Nat.succ_le_succ (Nat.zero_le i.val)) i.isLt).choose_spec.1
    exact Fin.ext (by dsimp only; rw [hspec]; omega)

/-- Every finite type admits at least one vertex ordering. -/
theorem exists_isVertexOrdering (V : Type*) [Finite V] : ∃ f : V → ℕ, IsVertexOrdering V f :=
  let _ := Fintype.ofFinite V
  ⟨fun v ↦ (Fintype.equivFin V v : ℕ) + 1,
    isVertexOrdering_of_fintype_equiv (Fintype.equivFin V)⟩

/-- If every element of `S : Finset V` satisfies `f v ≤ k` under a vertex ordering `f`, then
`S.card ≤ k`. -/
theorem IsVertexOrdering.card_subset_le [Finite V] {f : V → ℕ} (hf : IsVertexOrdering V f)
    {S : Finset V} {k : ℕ} (hS : ∀ v ∈ S, f v ≤ k) : S.card ≤ k := by
  have himg : S.image f ⊆ Finset.Icc 1 k := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr ⟨hf.one_le v, hS v hv⟩
  have hcard := Finset.card_le_card himg
  rw [Finset.card_image_of_injective S hf.injective, Nat.card_Icc] at hcard
  omega

/-- Every nonempty `S : Finset V` contains a vertex whose label under a vertex ordering is at least
`S.card`. -/
theorem IsVertexOrdering.exists_mem_ge_card [Finite V] {f : V → ℕ} (hf : IsVertexOrdering V f)
    {S : Finset V} (hS : S.Nonempty) : ∃ v ∈ S, S.card ≤ f v := by
  by_contra hnone
  push Not at hnone
  have hle : S.card ≤ S.card - 1 := hf.card_subset_le fun v hv ↦ by
    have hlt := hnone v hv
    omega
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  omega

end VertexOrdering

/-! ### 2. Ordering Strength and Graph Strength -/

section GraphStrength

variable {V W : Type*}

/-- The **ordering strength** $\mathrm{str}_f(G)$ of a vertex labeling `f : V → ℕ` on `G`,
defined as the supremum of `f u + f v` over all adjacent pairs `G.Adj u v` (`0` if `G = ⊥`). -/
noncomputable def orderingStrength (G : SimpleGraph V) (f : V → ℕ) : ℕ :=
  sSup { k : ℕ | ∃ u v : V, G.Adj u v ∧ k = f u + f v }

/-- Definitional expansion of `SimpleGraph.orderingStrength`. -/
theorem orderingStrength_def (G : SimpleGraph V) (f : V → ℕ) :
    G.orderingStrength f = sSup { k : ℕ | ∃ u v : V, G.Adj u v ∧ k = f u + f v } := rfl

/-- On the edgeless graph `⊥`, every labeling has ordering strength `0`. -/
@[simp, grind =]
theorem orderingStrength_bot (f : V → ℕ) : (⊥ : SimpleGraph V).orderingStrength f = 0 := by
  simp [orderingStrength_def]

private lemma bddAbove_edgeSumSet [Finite V] (G : SimpleGraph V) (f : V → ℕ) :
    BddAbove { k : ℕ | ∃ u v : V, G.Adj u v ∧ k = f u + f v } := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨2 * ((Finset.univ : Finset V).sup f), fun k hk ↦ ?_⟩
  obtain ⟨u, v, _, rfl⟩ := hk
  have hu : f u ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ u)
  have hv : f v ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ v)
  omega

/-- For any edge `G.Adj u v` in a finite graph, `f u + f v ≤ G.orderingStrength f`. -/
theorem add_le_orderingStrength [Finite V] {G : SimpleGraph V} (f : V → ℕ) {u v : V}
    (hadj : G.Adj u v) : f u + f v ≤ G.orderingStrength f :=
  le_csSup (bddAbove_edgeSumSet G f) ⟨u, v, hadj, rfl⟩

/-- Upper-bound characterization of `SimpleGraph.orderingStrength` on a finite graph. -/
theorem orderingStrength_le_iff [Finite V] {G : SimpleGraph V} {f : V → ℕ} {k : ℕ} :
    G.orderingStrength f ≤ k ↔ ∀ u v : V, G.Adj u v → f u + f v ≤ k := by
  refine ⟨fun h u v hadj ↦ (add_le_orderingStrength f hadj).trans h, fun h ↦ ?_⟩
  rw [orderingStrength_def]
  exact csSup_le' fun _ ⟨u, v, hadj, hk⟩ ↦ hk ▸ h u v hadj

/-- Every nonempty-edge finite graph attains its ordering strength on some edge. -/
theorem exists_adj_orderingStrength_eq [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) (f : V → ℕ) :
    ∃ u v : V, G.Adj u v ∧ G.orderingStrength f = f u + f v := by
  have hne : { k : ℕ | ∃ u v : V, G.Adj u v ∧ k = f u + f v }.Nonempty := by
    rw [ne_eq, eq_bot_iff_forall_not_adj] at hG
    push Not at hG
    obtain ⟨u, v, huv⟩ := hG
    exact ⟨f u + f v, u, v, huv, rfl⟩
  obtain ⟨u, v, huv, heq⟩ := Nat.sSup_mem hne (bddAbove_edgeSumSet G f)
  exact ⟨u, v, huv, by rw [orderingStrength_def, heq]⟩

/-- Decidable `Finset.sup` formula for `SimpleGraph.orderingStrength` over `G.edgeFinset`. -/
theorem orderingStrength_eq_sup_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) :
    G.orderingStrength f =
      G.edgeFinset.sup (Sym2.lift ⟨fun u v ↦ f u + f v, fun _ _ ↦ Nat.add_comm _ _⟩) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [orderingStrength_le_iff]
    intro u v hadj
    have he : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
    simpa only [Sym2.lift_mk] using
      Finset.le_sup (f := Sym2.lift ⟨fun a b ↦ f a + f b, fun _ _ ↦ Nat.add_comm _ _⟩) he
  · refine Finset.sup_le fun e he ↦ ?_
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      simpa only [Sym2.lift_mk] using add_le_orderingStrength f hadj

/-- Ordering strength is monotone under spanning subgraphs. -/
theorem orderingStrength_mono [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H) (f : V → ℕ) :
    G.orderingStrength f ≤ H.orderingStrength f :=
  orderingStrength_le_iff.mpr fun _ _ hadj ↦ add_le_orderingStrength f (hGH hadj)

/-- Pulling back a vertex labeling along a graph isomorphism preserves ordering strength. -/
theorem Iso.orderingStrength_comp {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (f : W → ℕ) :
    G.orderingStrength (f ∘ φ) = H.orderingStrength f := by
  rw [orderingStrength_def, orderingStrength_def]
  congr 1
  ext k
  refine ⟨fun ⟨u, v, huv, hk⟩ ↦ ⟨φ u, φ v, φ.map_adj_iff.mpr huv, hk⟩,
    fun ⟨u, v, huv, hk⟩ ↦ ⟨φ.symm u, φ.symm v, ?_, ?_⟩⟩
  · simpa only [RelIso.map_rel_iff] using φ.symm.map_adj_iff.mpr huv
  · simpa only [Function.comp_apply, RelIso.apply_symm_apply] using hk

/-- The **strength** $\mathrm{str}(G)$ of a finite simple graph `G`: the minimum ordering strength
over all bijective vertex orderings `V → {1, ..., |V|}`. -/
noncomputable def strength (G : SimpleGraph V) [Finite V] : ℕ :=
  sInf { k : ℕ | ∃ f : V → ℕ, IsVertexOrdering V f ∧ G.orderingStrength f = k }

/-- Definitional expansion of `SimpleGraph.strength`. -/
theorem strength_def (G : SimpleGraph V) [Finite V] :
    G.strength = sInf { k : ℕ | ∃ f : V → ℕ, IsVertexOrdering V f ∧ G.orderingStrength f = k } :=
  rfl

/-- Every vertex ordering gives an upper bound on `SimpleGraph.strength`. -/
theorem strength_le_orderingStrength [Finite V] (G : SimpleGraph V) {f : V → ℕ}
    (hf : IsVertexOrdering V f) : G.strength ≤ G.orderingStrength f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- Every finite simple graph admits an optimal vertex ordering achieving `G.strength`. -/
theorem exists_isVertexOrdering_strength_eq [Finite V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsVertexOrdering V f ∧ G.orderingStrength f = G.strength := by
  obtain ⟨f₀, hf₀⟩ := exists_isVertexOrdering V
  exact Nat.sInf_mem (s := { k : ℕ | ∃ f : V → ℕ, IsVertexOrdering V f ∧ G.orderingStrength f = k })
    ⟨G.orderingStrength f₀, f₀, hf₀, rfl⟩

/-- Lower-bound characterization of `SimpleGraph.strength`. -/
theorem le_strength_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.strength ↔ ∀ f : V → ℕ, IsVertexOrdering V f → k ≤ G.orderingStrength f := by
  refine ⟨fun h f hf ↦ h.trans (G.strength_le_orderingStrength hf), fun h ↦ ?_⟩
  obtain ⟨f, hf, hfeq⟩ := G.exists_isVertexOrdering_strength_eq
  exact hfeq ▸ h f hf

/-- Upper-bound characterization of `SimpleGraph.strength`. -/
theorem strength_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.strength ≤ k ↔ ∃ f : V → ℕ, IsVertexOrdering V f ∧ G.orderingStrength f ≤ k := by
  refine ⟨fun h ↦ ?_, fun ⟨f, hf, hfk⟩ ↦ (G.strength_le_orderingStrength hf).trans hfk⟩
  obtain ⟨f, hf, hfeq⟩ := G.exists_isVertexOrdering_strength_eq
  exact ⟨f, hf, hfeq.le.trans h⟩

/-- The edgeless graph on any finite vertex set has strength `0`. -/
@[simp]
theorem strength_bot (V : Type*) [Finite V] : (⊥ : SimpleGraph V).strength = 0 := by
  obtain ⟨f, hf⟩ := exists_isVertexOrdering V
  have hle := (⊥ : SimpleGraph V).strength_le_orderingStrength hf
  rw [orderingStrength_bot] at hle
  omega

/-- Every finite graph with at least one edge has strength at least `3`. -/
theorem three_le_strength_of_ne_bot [Finite V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    3 ≤ G.strength := by
  rw [le_strength_iff]
  intro f hf
  obtain ⟨u, v, huv, heq⟩ := exists_adj_orderingStrength_eq hG f
  have hne : f u ≠ f v := fun h ↦ huv.ne (hf.injective h)
  have hu := hf.one_le u
  have hv := hf.one_le v
  omega

/-- Graph strength is monotone under spanning subgraphs. -/
theorem strength_mono [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.strength ≤ H.strength := by
  obtain ⟨f, hf, hfeq⟩ := H.exists_isVertexOrdering_strength_eq
  exact (G.strength_le_orderingStrength hf).trans ((orderingStrength_mono hGH f).trans hfeq.le)

/-- Graph strength is invariant under graph isomorphisms. -/
theorem Iso.strength_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.strength = H.strength := by
  refine le_antisymm ?_ ?_
  · obtain ⟨h, hh, hheq⟩ := H.exists_isVertexOrdering_strength_eq
    have hcomp : IsVertexOrdering V (h ∘ φ) := (isVertexOrdering_comp_equiv_iff φ.toEquiv h).mpr hh
    calc
      G.strength ≤ G.orderingStrength (h ∘ φ) := G.strength_le_orderingStrength hcomp
      _ = H.orderingStrength h := Iso.orderingStrength_comp φ h
      _ = H.strength := hheq
  · obtain ⟨g, hg, hgeq⟩ := G.exists_isVertexOrdering_strength_eq
    have hcomp : IsVertexOrdering W (g ∘ φ.symm) :=
      (isVertexOrdering_comp_equiv_iff φ.symm.toEquiv g).mpr hg
    calc
      H.strength ≤ H.orderingStrength (g ∘ φ.symm) := H.strength_le_orderingStrength hcomp
      _ = G.orderingStrength g := Iso.orderingStrength_comp φ.symm g
      _ = G.strength := hgeq

end GraphStrength

/-! ### 3. General Lower Bounds -/

section LowerBounds

/-- **Minimum-degree lower bound**: on a nonempty finite graph `G` where every vertex has degree
at least `d ≥ 1`, `Fintype.card V + d ≤ G.strength`. -/
theorem card_add_le_strength_of_le_degree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v : V, d ≤ G.degree v) : Fintype.card V + d ≤ G.strength := by
  rw [le_strength_iff]
  intro f hf
  have hcard_pos : 1 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  obtain ⟨v, hv, -⟩ := hf.exists_eq hcard_pos le_rfl
  have hS_ne : (G.neighborFinset v).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]
    exact Nat.lt_of_lt_of_le hd (hdeg v)
  obtain ⟨u, hu, hfu⟩ := hf.exists_mem_ge_card hS_ne
  have hadj : G.Adj v u := (mem_neighborFinset G v u).mp hu
  have hdeg_u : d ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact hdeg v
  have hle : f v + f u ≤ G.orderingStrength f := add_le_orderingStrength f hadj
  rw [hv, Nat.card_eq_fintype_card] at hle
  omega

/-- Specialization of `card_add_le_strength_of_le_degree` to `d`-regular graphs (`1 ≤ d`). -/
theorem IsRegularOfDegree.card_add_degree_le_strength {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    Fintype.card V + d ≤ G.strength :=
  card_add_le_strength_of_le_degree hd fun v ↦ (hreg v).ge

/-- **Vertex-isoperimetric lower bound**: if every independent set `A` of cardinality `s`
(`1 ≤ s ≤ |V|`) satisfies `m ≤ #(N(A))` with `1 ≤ m` and `m + s ≤ |V| + 2`, then
`|V| - s + 1 + m ≤ G.strength`. -/
theorem le_strength_of_indep_neighbor_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s m : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ Fintype.card V)
    (hm : 1 ≤ m) (hms : m + s ≤ Fintype.card V + 2)
    (hiso : ∀ A : Finset V, A.card = s →
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → m ≤ (A.biUnion fun v ↦ G.neighborFinset v).card) :
    Fintype.card V - s + 1 + m ≤ G.strength := by
  rw [le_strength_iff]
  intro f hf
  let A : Finset V := Finset.univ.filter fun v ↦ Fintype.card V - s + 1 ≤ f v
  have hA_card : A.card = s := by
    have himg : A.image f = Finset.Icc (Fintype.card V - s + 1) (Fintype.card V) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, A]
      refine ⟨fun ⟨v, hv, hfv⟩ ↦ hfv ▸ ⟨hv, hf.le_fintypeCard v⟩, fun ⟨hk1, hkn⟩ ↦ ?_⟩
      have hkn' : k ≤ Nat.card V := Nat.card_eq_fintype_card (α := V) ▸ hkn
      obtain ⟨v, hv, -⟩ := hf.exists_eq (by omega) hkn'
      exact ⟨v, hv ▸ hk1, hv⟩
    rw [← Finset.card_image_of_injective A hf.injective, himg, Nat.card_Icc]
    omega
  by_cases hind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v
  · have hN_ge : m ≤ (A.biUnion fun v ↦ G.neighborFinset v).card := hiso A hA_card hind
    have hN_ne : (A.biUnion fun v ↦ G.neighborFinset v).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w₀, hw₀⟩ := hN_ne
    obtain ⟨a₀, ha₀, ha₀w₀⟩ := Finset.mem_biUnion.mp hw₀
    have ha₀_lo : Fintype.card V - s + 1 ≤ f a₀ := (Finset.mem_filter.mp ha₀).2
    have hstr_lo : Fintype.card V - s + 1 ≤ G.orderingStrength f := by
      have hsum := add_le_orderingStrength f ((mem_neighborFinset G a₀ w₀).mp ha₀w₀)
      omega
    have hN_le : (A.biUnion fun v ↦ G.neighborFinset v).card ≤
        G.orderingStrength f - (Fintype.card V - s + 1) := by
      refine hf.card_subset_le fun w hw ↦ ?_
      obtain ⟨a, haA, haw⟩ := Finset.mem_biUnion.mp hw
      have ha_lo : Fintype.card V - s + 1 ≤ f a := (Finset.mem_filter.mp haA).2
      have hadj : G.Adj a w := (mem_neighborFinset G a w).mp haw
      have hsum := add_le_orderingStrength f hadj
      omega
    omega
  · push Not at hind
    obtain ⟨u, huA, v, hvA, huv⟩ := hind
    have hu_lo : Fintype.card V - s + 1 ≤ f u := (Finset.mem_filter.mp huA).2
    have hv_lo : Fintype.card V - s + 1 ≤ f v := (Finset.mem_filter.mp hvA).2
    have hne : f u ≠ f v := fun h ↦ huv.ne (hf.injective h)
    have hsum := add_le_orderingStrength f huv
    omega

/-- **Cauchy--Schwarz neighborhood lower bound for $K_{2,3}$-free regular graphs**: if `G` is
`d`-regular and every pair of distinct vertices has at most `2` common neighbors, then every
nonempty subset `A` satisfies `A.card * d ^ 2 ≤ #(N(A)) * (d + 2 * (A.card - 1))`. -/
theorem mul_sq_le_card_biUnion_neighborFinset_of_commonNeighbors_le_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d)
    (hK23 : ∀ a b : V, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 2)
    {A : Finset V} (hAne : A.Nonempty) :
    A.card * d ^ 2 ≤ (A.biUnion fun v ↦ G.neighborFinset v).card * (d + 2 * (A.card - 1)) := by
  let N : Finset V := A.biUnion fun v ↦ G.neighborFinset v
  let dA : V → ℕ := fun w ↦ (A.filter fun a ↦ G.Adj w a).card
  have hsum_deg : ∑ w ∈ N, dA w = A.card * d := by
    have hdouble :
        ∑ w ∈ N, ∑ a ∈ A, (if G.Adj w a then 1 else 0) =
          ∑ a ∈ A, ∑ w ∈ N, (if G.Adj w a then 1 else 0) :=
      Finset.sum_comm
    have hlhs : ∑ w ∈ N, dA w = ∑ w ∈ N, ∑ a ∈ A, (if G.Adj w a then 1 else 0) :=
      Finset.sum_congr rfl fun w _ ↦ by
        simp only [dA, Finset.card_filter]
    have hrhs : ∑ a ∈ A, ∑ w ∈ N, (if G.Adj w a then 1 else 0) = A.card * d := by
      calc
        ∑ a ∈ A, ∑ w ∈ N, (if G.Adj w a then 1 else 0)
          = ∑ a ∈ A, (G.neighborFinset a).card := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [← Finset.card_filter]
            congr 1
            ext w
            simp only [Finset.mem_filter, Finset.mem_biUnion, mem_neighborFinset, N]
            exact ⟨fun ⟨_, hwa⟩ ↦ hwa.symm, fun haw ↦ ⟨⟨a, ha, haw⟩, haw.symm⟩⟩
        _ = ∑ _a ∈ A, d := Finset.sum_congr rfl fun a _ ↦ hreg a
        _ = A.card * d := by rw [Finset.sum_const, smul_eq_mul]
    rw [hlhs, hdouble, hrhs]
  have hpair : ∑ w ∈ N, dA w * (dA w - 1) ≤ 2 * (A.card * (A.card - 1)) := by
    have hlhs :
        ∑ w ∈ N, dA w * (dA w - 1) =
          ∑ w ∈ N, (A.offDiag.filter fun p ↦ G.Adj w p.1 ∧ G.Adj w p.2).card := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      let S := A.filter fun a ↦ G.Adj w a
      have hoff : S.offDiag = A.offDiag.filter fun p ↦ G.Adj w p.1 ∧ G.Adj w p.2 := by
        ext ⟨a, b⟩
        simp only [Finset.mem_offDiag, Finset.mem_filter, S]
        tauto
      have hcard : S.offDiag.card = S.card * S.card - S.card := Finset.offDiag_card S
      rw [← hoff, hcard, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hswap :
        ∑ w ∈ N, (A.offDiag.filter fun p ↦ G.Adj w p.1 ∧ G.Adj w p.2).card =
          ∑ p ∈ A.offDiag, (N.filter fun w ↦ G.Adj w p.1 ∧ G.Adj w p.2).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hrhs :
        ∑ p ∈ A.offDiag, (N.filter fun w ↦ G.Adj w p.1 ∧ G.Adj w p.2).card ≤
          2 * (A.card * (A.card - 1)) := by
      calc
        ∑ p ∈ A.offDiag, (N.filter fun w ↦ G.Adj w p.1 ∧ G.Adj w p.2).card
          ≤ ∑ _p ∈ A.offDiag, 2 := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
            refine (Finset.card_le_card fun w hw ↦ ?_).trans (hK23 p.1 p.2 hne)
            obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hw
            exact Finset.mem_inter.mpr
              ⟨(mem_neighborFinset G p.1 w).mpr h1.symm, (mem_neighborFinset G p.2 w).mpr h2.symm⟩
        _ = A.offDiag.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * (A.card * (A.card - 1)) := by
          rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one, mul_comm]
    rw [hlhs, hswap]
    exact hrhs
  have hsum_sq : ∑ w ∈ N, dA w ^ 2 ≤ A.card * (d + 2 * (A.card - 1)) := by
    have hsq_eq : ∑ w ∈ N, dA w ^ 2 = ∑ w ∈ N, dA w * (dA w - 1) + ∑ w ∈ N, dA w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      cases hdw : dA w with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, sq]; ring
    rw [hsq_eq, hsum_deg]
    calc
      ∑ w ∈ N, dA w * (dA w - 1) + A.card * d
        ≤ 2 * (A.card * (A.card - 1)) + A.card * d := Nat.add_le_add_right hpair _
      _ = A.card * (d + 2 * (A.card - 1)) := by ring
  have hcs : (∑ w ∈ N, dA w) ^ 2 ≤ N.card * ∑ w ∈ N, dA w ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hsum_deg] at hcs
  have hmul : A.card * (A.card * d ^ 2) ≤ A.card * (N.card * (d + 2 * (A.card - 1))) := by
    calc
      A.card * (A.card * d ^ 2) = (A.card * d) ^ 2 := by ring
      _ ≤ N.card * ∑ w ∈ N, dA w ^ 2 := hcs
      _ ≤ N.card * (A.card * (d + 2 * (A.card - 1))) := Nat.mul_le_mul_left _ hsum_sq
      _ = A.card * (N.card * (d + 2 * (A.card - 1))) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Finset.card_pos.mpr hAne)

end LowerBounds

/-! ### 4. Exact Evaluations and Concrete Witnesses -/

section ExactAndWitnesses

/-- The complete graph on at most `1` vertex has strength `0`. -/
theorem strength_top_of_card_le_one {V : Type*} [Fintype V] (hV : Fintype.card V ≤ 1) :
    (⊤ : SimpleGraph V).strength = 0 := by
  have hbot : (⊤ : SimpleGraph V) = ⊥ := by
    rw [eq_bot_iff_forall_not_adj]
    intro u v huv
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV
    exact huv (Subsingleton.elim u v)
  rw [hbot, strength_bot]

/-- The complete graph on `n ≥ 2` vertices has strength `2 * n - 1`. -/
theorem strength_top {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).strength = 2 * Fintype.card V - 1 := by
  refine le_antisymm ?_ ?_
  · rw [strength_le_iff]
    obtain ⟨f, hf⟩ := exists_isVertexOrdering V
    refine ⟨f, hf, orderingStrength_le_iff.mpr fun u v huv ↦ ?_⟩
    have hu := hf.le_fintypeCard u
    have hv := hf.le_fintypeCard v
    have hne : f u ≠ f v := fun h ↦ huv (hf.injective h)
    omega
  · rw [le_strength_iff]
    intro f hf
    obtain ⟨u, hu, -⟩ := hf.exists_eq (by omega : 1 ≤ Fintype.card V)
      (by rw [Nat.card_eq_fintype_card])
    obtain ⟨v, hv, -⟩ := hf.exists_eq (by omega : 1 ≤ Fintype.card V - 1)
      (by rw [Nat.card_eq_fintype_card]; omega)
    have huv : (⊤ : SimpleGraph V).Adj u v := by
      rw [top_adj]
      intro h
      rw [h, hv] at hu
      omega
    have hle := add_le_orderingStrength f huv
    rw [hu, hv] at hle
    omega

/-- The `4`-cycle `cycleGraph 4` has strength `6`. -/
theorem strength_cycleGraph_four : (cycleGraph 4).strength = 6 := by
  refine le_antisymm ?_ ?_
  · let f : Fin 4 → ℕ := ![1, 4, 2, 3]
    have hf : IsVertexOrdering (Fin 4) f := by
      refine ⟨fun v _ ↦ ?_, fun u _ v _ huv ↦ ?_, fun k hk ↦ ?_⟩
      · fin_cases v <;> simp [f]
      · fin_cases u <;> fin_cases v <;> simp_all [f]
      · rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hk
        rcases hk with ⟨hk1, hk4⟩
        interval_cases k
        · exact ⟨0, Set.mem_univ _, by simp [f]⟩
        · exact ⟨2, Set.mem_univ _, by simp [f]⟩
        · exact ⟨3, Set.mem_univ _, by simp [f]⟩
        · exact ⟨1, Set.mem_univ _, by simp [f]⟩
    refine ((cycleGraph 4).strength_le_orderingStrength hf).trans (orderingStrength_le_iff.mpr ?_)
    intro u v huv
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | simp [f]
  · have hreg : (cycleGraph 4).IsRegularOfDegree 2 := by
      intro v
      fin_cases v <;> decide
    have hlb := hreg.card_add_degree_le_strength (by omega)
    simpa using hlb

/-- The `3`-vertex path `pathGraph 3` has strength `4`. -/
theorem strength_pathGraph_three : (pathGraph 3).strength = 4 := by
  refine le_antisymm ?_ ?_
  · let f : Fin 3 → ℕ := ![2, 1, 3]
    have hf : IsVertexOrdering (Fin 3) f := by
      refine ⟨fun v _ ↦ ?_, fun u _ v _ huv ↦ ?_, fun k hk ↦ ?_⟩
      · fin_cases v <;> simp [f]
      · fin_cases u <;> fin_cases v <;> simp_all [f]
      · rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hk
        rcases hk with ⟨hk1, hk3⟩
        interval_cases k
        · exact ⟨1, Set.mem_univ _, by simp [f]⟩
        · exact ⟨0, Set.mem_univ _, by simp [f]⟩
        · exact ⟨2, Set.mem_univ _, by simp [f]⟩
    refine ((pathGraph 3).strength_le_orderingStrength hf).trans (orderingStrength_le_iff.mpr ?_)
    intro u v huv
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | simp [f]
  · have hdeg : ∀ v : Fin 3, 1 ≤ (pathGraph 3).degree v := fun v ↦ by fin_cases v <;> decide
    simpa using card_add_le_strength_of_le_degree le_rfl hdeg

/-- Concrete positive, negative, and separation witnesses on `Fin 3`. -/
theorem strength_witnesses :
    IsVertexOrdering (Fin 3) ![2, 1, 3] ∧
      ¬ IsVertexOrdering (Fin 3) (fun _ : Fin 3 ↦ 1) ∧
      (⊥ : SimpleGraph (Fin 3)).strength < (pathGraph 3).strength ∧
      (pathGraph 3).strength < (⊤ : SimpleGraph (Fin 3)).strength := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun v _ ↦ ?_, fun u _ v _ huv ↦ ?_, fun k hk ↦ ?_⟩
    · fin_cases v <;> simp
    · fin_cases u <;> fin_cases v <;> simp_all
    · rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hk
      rcases hk with ⟨hk1, hk3⟩
      interval_cases k
      · exact ⟨1, Set.mem_univ _, rfl⟩
      · exact ⟨0, Set.mem_univ _, rfl⟩
      · exact ⟨2, Set.mem_univ _, rfl⟩
  · intro h
    have h01 := h.injective (a₁ := (0 : Fin 3)) (a₂ := (1 : Fin 3)) rfl
    revert h01; decide
  · rw [strength_bot, strength_pathGraph_three]; omega
  · rw [strength_pathGraph_three, strength_top (by decide)]; simp

end ExactAndWitnesses

end SimpleGraph
