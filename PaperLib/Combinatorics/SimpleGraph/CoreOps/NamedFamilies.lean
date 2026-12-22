module

public import PaperLib.Combinatorics.SimpleGraph.CoreOps.JoinNeighborhood
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Named Simple Graph Families and Concrete Extremal Graphs

This module develops five fundamental families and concrete examples of finite simple graphs
under `SimpleGraph.CoreOps`, together with their graph-join decompositions and exact structural
invariants (degrees, edge counts, connectivity, diameter, girth, bipartiteness, clique number,
independence number, chromatic number, and Hamiltonicity where applicable), adopting Mathlib's
`SimpleGraph.starGraph` for stars.

## Main definitions

* `SimpleGraph.CoreOps.starGraphIsoGraphJoin`: graph-join decomposition
  $S_r \simeq_g K_1 + \overline{K_{V \setminus \{r\}}}$ of Mathlib's `SimpleGraph.starGraph r`.
* `SimpleGraph.CoreOps.wheelGraphOn`: the wheel graph $W_n$ on `Option (Fin n)` with hub `none`
  and rim `cycleGraph n`.
* `SimpleGraph.CoreOps.diamondGraphFin4`: the diamond graph $K_4 - e$ on `Fin 4`.
* `SimpleGraph.CoreOps.hypercubeGraph`: the $d$-dimensional hypercube graph $Q_d$ on
  `Fin d → Bool`.
* `SimpleGraph.CoreOps.fin10Pair5`, `SimpleGraph.CoreOps.petersenGraphFin10`: the Petersen graph
  on `Fin 10`, constructed as the Kneser graph $K(5, 2)$ of disjoint $2$-element subsets of
  `Fin 5`.

## Main results

* Star graphs (`SimpleGraph.starGraph`): `starGraphIsoGraphJoin`, edge count `|V| - 1`, extended
  and finite girth, diameter `2` (`|V| ≥ 3`), clique number `2`, independence number `|V| - 1`,
  and chromatic number `2` (for nontrivial `V`).
* Wheel graphs: `wheelGraphOnIsoGraphJoin`, degree formulas, edge count `2 * n` ($n \ge 3$),
  connectivity, diameter `2` ($n \ge 4$), girth `3`, non-bipartiteness, clique numbers (`4` for
  $n = 3$, `3` for $n \ge 4$), independence number `n / 2` (via `indepNum_cycleGraph`), and
  chromatic number (`3` for even $n \ge 3$, `4` for odd $n \ge 3$).
* Diamond graph: `diamondGraphFin4IsoGraphJoin`, degrees `(2, 3, 3, 2)`, `5` edges, connected,
  diameter `2`, girth `3`, non-bipartite, clique number `3`, independence number `2`, chromatic
  number `3`, and Hamiltonian.
* Hypercube graphs: $d$-regularity, `2 * #E(Q_d) = d * 2 ^ d`, connectedness, bipartiteness,
  exact Hamming distance formula `dist_hypercubeGraph`, diameter `d`, girth `4` ($d \ge 2$),
  clique number `2`, independence number `2 ^ (d - 1)`, and chromatic number `2` ($d \ge 1$).
* Petersen graph: `petersenGraphFin10IsoKneser52`, $3$-regularity, `15` edges, connectedness,
  diameter `2`, girth `5`, non-bipartiteness, clique number `2`, independence number `4`,
  chromatic number `3`, and non-Hamiltonicity (`not_isHamiltonian_petersenGraphFin10`).
-/

public section

namespace SimpleGraph.CoreOps

open Finset

/-! ### Private Isomorphism, Metric, and Clique Helpers -/

section Helpers

variable {V W : Type*}

private lemma iso_chromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.chromaticNumber = H.chromaticNumber :=
  le_antisymm (chromaticNumber_mono_of_hom e.toHom) (chromaticNumber_mono_of_hom e.symm.toHom)

private lemma iso_card_edgeFinset_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    #G.edgeFinset = #H.edgeFinset := by
  classical
  refine Finset.card_bij (fun x _ ↦ Sym2.map e x)
    (fun _ hx ↦ mem_edgeFinset.mpr (e.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp hx)))
    (fun _ _ _ _ hxy ↦ Sym2.map.injective e.injective hxy)
    (fun y hy ↦ ⟨Sym2.map e.symm y,
      mem_edgeFinset.mpr (e.symm.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp hy)),
      by rw [Sym2.map_map]; simp⟩)

private lemma iso_ediam_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.ediam = H.ediam :=
  le_antisymm (ediam_le_of_edist_le fun u v ↦ (e.edist_eq u v).symm ▸ edist_le_ediam)
    (ediam_le_of_edist_le fun u v ↦ (e.symm.edist_eq u v).symm ▸ edist_le_ediam)

private lemma indepNum_bot_eq : (⊥ : SimpleGraph V).indepNum = Nat.card V := by
  rw [← cliqueNum_compl, compl_bot, cliqueNum_top]

private lemma indepNum_top_eq [Nonempty V] [Finite V] : (⊤ : SimpleGraph V).indepNum = 1 := by
  rw [← cliqueNum_compl, compl_top, cliqueNum_bot]

private lemma diam_eq_two_of_ediam_le_two_of_not_adj {G : SimpleGraph V} (hle : G.ediam ≤ 2)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : G.diam = 2 := by
  have hge : (2 : ℕ∞) ≤ G.edist u v := by
    by_contra hlt; push Not at hlt
    exact (edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one hlt)).elim hnadj hne
  simp [SimpleGraph.diam, le_antisymm hle (hge.trans edist_le_ediam)]

private lemma girth_eq_three_of_triangle {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : G.girth = 3 := by
  let w : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have hw : w.IsCycle :=
    { edges_nodup := by simp [w, hab.ne, hbc.ne, hca.ne, hab.ne.symm, hca.ne.symm]
      ne_nil := by simp [w]
      support_nodup := by simp [w, hab.ne.symm, hbc.ne, hca.ne] }
  exact le_antisymm hw.girth_le_length (three_le_girth fun hacyc ↦ hacyc w hw)

private lemma not_isBipartite_of_triangle {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : ¬ G.IsBipartite := by
  rintro ⟨col⟩
  have h1 := col.valid hab; have h2 := col.valid hbc; have h3 := col.valid hca; omega

private lemma cliqueNum_le_two_of_triangleFree {G : SimpleGraph V}
    (htf : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False) : G.cliqueNum ≤ 2 := by
  classical
  by_contra hgt; push Not at hgt
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq (by rw [hs.card_eq]; omega : 3 ≤ #s)
  obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := Finset.card_eq_three.mp ht3
  rw [ht_eq] at hts
  exact htf a b c (hs.isClique (hts (by simp)) (hts (by simp)) hab)
    (hs.isClique (hts (by simp)) (hts (by simp)) hbc)
    (hs.isClique (hts (by simp)) (hts (by simp)) hac.symm)

private lemma cycleGraph_adj_zero_one {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rw [cycleGraph_adj']; right; simp only [Fin.val_sub]
  rw [show n - 0 + 1 = n + 1 by omega, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

private def optionEquivSumUnit (α : Type*) : Option α ≃ Unit ⊕ α where
  toFun | none => Sum.inl () | some i => Sum.inr i
  invFun | Sum.inl () => none | Sum.inr i => some i
  left_inv | none => rfl | some _ => rfl
  right_inv | Sum.inl () => rfl | Sum.inr _ => rfl

end Helpers

/-! ### 1. Star Graph Invariants (`SimpleGraph.starGraph`) -/

section StarGraph

variable {V : Type*}

/-- `SimpleGraph.starGraph r` is isomorphic to the graph join
$K_1 + \overline{K_{V \setminus \{r\}}}$. -/
def starGraphIsoGraphJoin [DecidableEq V] (r : V) :
    SimpleGraph.starGraph r ≃g
      graphJoin (⊥ : SimpleGraph Unit) (⊥ : SimpleGraph {v : V // v ≠ r}) where
  toFun v := if h : v = r then Sum.inl () else Sum.inr ⟨v, h⟩
  invFun
    | Sum.inl () => r
    | Sum.inr v => v.val
  left_inv v := by by_cases h : v = r <;> simp [h]
  right_inv
    | Sum.inl () => by simp
    | Sum.inr ⟨v, hv⟩ => by simp [hv]
  map_rel_iff' := by
    intro x y
    by_cases hx : x = r
    · by_cases hy : y = r
      · simp [hx, hy]
      · simpa [hx, hy, starGraph_adj] using Ne.symm hy
    · by_cases hy : y = r <;> simp [hx, hy, starGraph_adj]

/-- The star graph `SimpleGraph.starGraph r` on a finite vertex type `V` has
`Fintype.card V - 1` edges. -/
theorem card_edgeFinset_starGraph [Fintype V] [DecidableEq V] (r : V) :
    #(SimpleGraph.starGraph r).edgeFinset = Fintype.card V - 1 := by
  rw [iso_card_edgeFinset_eq (starGraphIsoGraphJoin r), card_edgeFinset_graphJoin]
  simp [Fintype.card_subtype_compl]

/-- The extended girth of `SimpleGraph.starGraph r` is `⊤` since it is acyclic. -/
theorem egirth_starGraph (r : V) : (SimpleGraph.starGraph r).egirth = ⊤ :=
  (isAcyclic_starGraph r).egirth_eq_top

/-- The girth of `SimpleGraph.starGraph r` is `0` since it is acyclic. -/
theorem girth_starGraph (r : V) : (SimpleGraph.starGraph r).girth = 0 :=
  (isAcyclic_starGraph r).girth_eq_zero

/-- On a finite vertex type with at least `3` vertices, `SimpleGraph.starGraph r` has
diameter `2`. -/
theorem diam_starGraph [Finite V] {r : V} (h : 3 ≤ Nat.card V) :
    (SimpleGraph.starGraph r).diam = 2 := by
  classical
  have := Fintype.ofFinite V
  have hcard : 2 ≤ Fintype.card {v : V // v ≠ r} := by
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_unique, ← Nat.card_eq_fintype_card]
    omega
  have : Nontrivial {v : V // v ≠ r} := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hle : (SimpleGraph.starGraph r).ediam ≤ 2 :=
    (iso_ediam_eq (starGraphIsoGraphJoin r)).symm ▸ ediam_graphJoin_le_two _ _
  obtain ⟨u, v, huv⟩ := exists_pair_ne {v : V // v ≠ r}
  exact diam_eq_two_of_ediam_le_two_of_not_adj hle
    (u := u.val) (v := v.val) (Subtype.coe_ne_coe.mpr huv)
    (by simp [starGraph_adj, u.prop, v.prop])

/-- On a finite nontrivial vertex type, `SimpleGraph.starGraph r` has clique number `2`. -/
theorem cliqueNum_starGraph [Finite V] [Nontrivial V] (r : V) :
    (SimpleGraph.starGraph r).cliqueNum = 2 := by
  classical
  have : Nonempty {v : V // v ≠ r} := by
    obtain ⟨v, hvr⟩ := exists_ne r
    exact ⟨⟨v, hvr⟩⟩
  rw [cliqueNum_congr (starGraphIsoGraphJoin r), cliqueNum_graphJoin,
    cliqueNum_bot, cliqueNum_bot]

/-- On a finite nontrivial vertex type, `SimpleGraph.starGraph r` has independence number
`Nat.card V - 1`. -/
theorem indepNum_starGraph [Finite V] [Nontrivial V] (r : V) :
    (SimpleGraph.starGraph r).indepNum = Nat.card V - 1 := by
  classical
  have := Fintype.ofFinite V
  have hcard : Nat.card {v : V // v ≠ r} = Nat.card V - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp
  have h2 : 2 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  rw [indepNum_congr (starGraphIsoGraphJoin r), indepNum_graphJoin,
    indepNum_bot_eq, indepNum_bot_eq, hcard, Nat.card_unique]
  omega

/-- On a nontrivial vertex type, `SimpleGraph.starGraph r` has chromatic number `2`. -/
theorem chromaticNumber_starGraph [Nontrivial V] (r : V) :
    (SimpleGraph.starGraph r).chromaticNumber = 2 := by
  classical
  have : Nonempty {v : V // v ≠ r} := by
    obtain ⟨v, hvr⟩ := exists_ne r
    exact ⟨⟨v, hvr⟩⟩
  rw [iso_chromaticNumber_eq (starGraphIsoGraphJoin r), chromaticNumber_graphJoin,
    chromaticNumber_bot, chromaticNumber_bot]
  rfl

end StarGraph

/-! ### 2. Wheel Graph Family (`wheelGraphOn`) -/

section WheelGraph

/-- The wheel graph $W_n$ on `Option (Fin n)` with hub `none` adjacent to every rim vertex
`some i`, and rim edges induced by `cycleGraph n`. -/
def wheelGraphOn (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (cycleGraph n).Adj i j
  symm := ⟨by rintro (_ | i) (_ | j) h; exacts [h, trivial, trivial, h.symm]⟩
  loopless := ⟨by rintro (_ | i) h; exacts [h, (cycleGraph n).loopless.irrefl i h]⟩

/-- Decidable adjacency for `wheelGraphOn n`. -/
instance instDecidableRelWheelGraphOnAdj (n : ℕ) : DecidableRel (wheelGraphOn n).Adj
  | none, none => inferInstanceAs (Decidable False)
  | none, some _ => inferInstanceAs (Decidable True)
  | some _, none => inferInstanceAs (Decidable True)
  | some i, some j => inferInstanceAs (Decidable ((cycleGraph n).Adj i j))

/-- In `wheelGraphOn n`, the hub `none` is adjacent to every rim vertex `some i`. -/
@[simp, grind .]
theorem wheelGraphOn_adj_none_some (n : ℕ) (i : Fin n) :
    (wheelGraphOn n).Adj none (some i) := trivial

/-- In `wheelGraphOn n`, every rim vertex `some i` is adjacent to the hub `none`. -/
@[simp, grind .]
theorem wheelGraphOn_adj_some_none (n : ℕ) (i : Fin n) :
    (wheelGraphOn n).Adj (some i) none := trivial

/-- In `wheelGraphOn n`, the hub `none` is not adjacent to itself. -/
theorem not_wheelGraphOn_adj_none_none (n : ℕ) : ¬ (wheelGraphOn n).Adj none none := id

/-- Two rim vertices `some i` and `some j` are adjacent in `wheelGraphOn n` iff `i` and `j`
are adjacent in `cycleGraph n`. -/
@[simp, grind =]
theorem wheelGraphOn_adj_some_some (n : ℕ) (i j : Fin n) :
    (wheelGraphOn n).Adj (some i) (some j) ↔ (cycleGraph n).Adj i j := Iff.rfl

/-- `wheelGraphOn n` is isomorphic to the graph join $K_1 + C_n$. -/
def wheelGraphOnIsoGraphJoin (n : ℕ) :
    wheelGraphOn n ≃g graphJoin (⊥ : SimpleGraph Unit) (cycleGraph n) where
  toEquiv := optionEquivSumUnit (Fin n)
  map_rel_iff' := by rintro (_ | i) (_ | j) <;> simp [optionEquivSumUnit]

/-- The hub `none` of `wheelGraphOn n` has degree `n`. -/
theorem degree_wheelGraphOn_none (n : ℕ) : (wheelGraphOn n).degree none = n := by
  rw [← (wheelGraphOnIsoGraphJoin n).degree_eq none]
  change (graphJoin (⊥ : SimpleGraph Unit) (cycleGraph n)).degree (Sum.inl ()) = n
  rw [degree_graphJoin_inl]; simp

/-- For `n ≥ 3`, every rim vertex `some i` of `wheelGraphOn n` has degree `3`. -/
theorem degree_wheelGraphOn_some {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (wheelGraphOn n).degree (some i) = 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← (wheelGraphOnIsoGraphJoin (m + 3)).degree_eq (some i)]
  change (graphJoin (⊥ : SimpleGraph Unit) (cycleGraph (m + 3))).degree (Sum.inr i) = 3
  rw [degree_graphJoin_inr, cycleGraph_degree_three_le]; simp

private lemma card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    #(cycleGraph n).edgeFinset = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
    simp [cycleGraph_degree_three_le, mul_comm]
  omega

/-- For `n ≥ 3`, the wheel graph `wheelGraphOn n` has `2 * n` edges. -/
theorem card_edgeFinset_wheelGraphOn {n : ℕ} (hn : 3 ≤ n) :
    #(wheelGraphOn n).edgeFinset = 2 * n := by
  rw [iso_card_edgeFinset_eq (wheelGraphOnIsoGraphJoin n), card_edgeFinset_graphJoin,
    card_edgeFinset_cycleGraph hn]
  have hbot : ∀ {inst : Fintype (⊥ : SimpleGraph Unit).edgeSet},
      @Finset.card _ (@SimpleGraph.edgeFinset Unit ⊥ inst) = 0 := fun {_} ↦
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      simp [mem_edgeFinset, edgeSet_bot] at he)
  rw [hbot]; simp; omega

/-- The wheel graph `wheelGraphOn n` is connected for all `n`. -/
theorem connected_wheelGraphOn (n : ℕ) : (wheelGraphOn n).Connected :=
  Connected.of_isUniversal (v := none) fun x hne ↦ match x with
    | none => (hne rfl).elim
    | some i => wheelGraphOn_adj_none_some n i

/-- For `n ≥ 4`, the wheel graph `wheelGraphOn n` has diameter `2`. -/
theorem diam_wheelGraphOn {n : ℕ} (hn : 4 ≤ n) : (wheelGraphOn n).diam = 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hle : (wheelGraphOn n).ediam ≤ 2 :=
    (iso_ediam_eq (wheelGraphOnIsoGraphJoin n)).symm ▸ ediam_graphJoin_le_two _ _
  refine diam_eq_two_of_ediam_le_two_of_not_adj hle
    (u := some ⟨0, by omega⟩) (v := some ⟨2, by omega⟩) (by simp [Fin.ext_iff]) ?_
  rw [wheelGraphOn_adj_some_some, cycleGraph_adj']
  simp only [Fin.val_sub]
  rw [Nat.mod_eq_of_lt (by omega : n - 2 + 0 < n),
    show (n - 0 + 2) % n = 2 by
      rw [show n - 0 + 2 = n + 2 by omega, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)]
  omega

/-- For `n ≥ 3`, the wheel graph `wheelGraphOn n` has girth `3`. -/
theorem girth_wheelGraphOn {n : ℕ} (hn : 3 ≤ n) : (wheelGraphOn n).girth = 3 :=
  girth_eq_three_of_triangle (wheelGraphOn_adj_none_some n ⟨0, by omega⟩)
    ((wheelGraphOn_adj_some_some n _ _).mpr (cycleGraph_adj_zero_one hn))
    (wheelGraphOn_adj_some_none n ⟨1, by omega⟩)

/-- For `n ≥ 3`, the wheel graph `wheelGraphOn n` is not bipartite. -/
theorem not_isBipartite_wheelGraphOn {n : ℕ} (hn : 3 ≤ n) : ¬ (wheelGraphOn n).IsBipartite :=
  not_isBipartite_of_triangle (wheelGraphOn_adj_none_some n ⟨0, by omega⟩)
    ((wheelGraphOn_adj_some_some n _ _).mpr (cycleGraph_adj_zero_one hn))
    (wheelGraphOn_adj_some_none n ⟨1, by omega⟩)

/-- The wheel graph `wheelGraphOn 3` is isomorphic to $K_4$ and has clique number `4`. -/
theorem cliqueNum_wheelGraphOn_three : (wheelGraphOn 3).cliqueNum = 4 := by
  rw [cliqueNum_congr (wheelGraphOnIsoGraphJoin 3), cliqueNum_graphJoin,
    cliqueNum_bot, cycleGraph_three_eq_top, cliqueNum_top]
  simp [Nat.card_eq_fintype_card]

/-- For `n ≥ 4`, the wheel graph `wheelGraphOn n` has clique number `3`. -/
theorem cliqueNum_wheelGraphOn {n : ℕ} (hn : 4 ≤ n) : (wheelGraphOn n).cliqueNum = 3 := by
  rw [cliqueNum_congr (wheelGraphOnIsoGraphJoin n), cliqueNum_graphJoin,
    cliqueNum_bot, TauCeti.cliqueNum_cycleGraph, ite_eq_right (by omega)]

/-- For `n ≥ 3`, the cycle graph `cycleGraph n` has independence number `n / 2`. -/
theorem indepNum_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).indepNum = n / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hge : (m + 3) / 2 ≤ (cycleGraph (m + 3)).indepNum := by
    let f : Fin ((m + 3) / 2) ↪ Fin (m + 3) :=
      ⟨fun k ↦ ⟨2 * k.val, by omega⟩, fun a b hab ↦ Fin.ext (by simp at hab; omega)⟩
    have hnot1 : ∀ a b : Fin ((m + 3) / 2), a ≠ b → (f a - f b).val ≠ 1 := by
      intro a b hab h1
      have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      have hfa : (f a).val = 2 * a.val := rfl
      have hfb : (f b).val = 2 * b.val := rfl
      simp only [Fin.val_sub, hfa, hfb] at h1
      by_cases hle : b.val ≤ a.val
      · rw [show m + 3 - 2 * b.val + 2 * a.val = (m + 3) + (2 * a.val - 2 * b.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hind : (cycleGraph (m + 3)).IsIndepSet ((Finset.univ.map f : Finset _) : Set _) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
      have hab : a ≠ b := fun h ↦ hxy (congrArg f h)
      exact (cycleGraph_adj'.mp hadj).elim (hnot1 a b hab) (hnot1 b a hab.symm)
    simpa using hind.card_le_indepNum
  have hle : (cycleGraph (m + 3)).indepNum ≤ (m + 3) / 2 := by
    obtain ⟨s, hs⟩ := (cycleGraph (m + 3)).exists_isNIndepSet_indepNum
    let shift : Fin (m + 3) ↪ Fin (m + 3) := ⟨(· + 1), fun _ _ h ↦ add_right_cancel h⟩
    have hdisj : Disjoint s (s.map shift) := Finset.disjoint_left.mpr fun x hx hxm ↦ by
      rcases Finset.mem_map.mp hxm with ⟨y, hy, hyx⟩
      have hadj : (cycleGraph (m + 3)).Adj y x := by
        rw [cycleGraph_adj]; right
        have hyx' : y + 1 = x := hyx; rw [← hyx']; exact add_sub_cancel_left y 1
      exact hs.isIndepSet hy hx hadj.ne hadj
    have hle_univ : #(s ∪ s.map shift) ≤ Fintype.card (Fin (m + 3)) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Fintype.card_fin,
      hs.card_eq] at hle_univ
    omega
  exact le_antisymm hle hge

/-- For `n ≥ 3`, the wheel graph `wheelGraphOn n` has independence number `n / 2`. -/
theorem indepNum_wheelGraphOn {n : ℕ} (hn : 3 ≤ n) : (wheelGraphOn n).indepNum = n / 2 := by
  rw [indepNum_congr (wheelGraphOnIsoGraphJoin n), indepNum_graphJoin,
    indepNum_bot_eq, indepNum_cycleGraph hn]
  simp [Nat.card_eq_fintype_card]; omega

/-- For even `n ≥ 3`, the wheel graph `wheelGraphOn n` has chromatic number `3`. -/
theorem chromaticNumber_wheelGraphOn_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    (wheelGraphOn n).chromaticNumber = 3 := by
  rw [iso_chromaticNumber_eq (wheelGraphOnIsoGraphJoin n), chromaticNumber_graphJoin,
    chromaticNumber_bot, chromaticNumber_cycleGraph_of_even n (by omega) heven]; rfl

/-- For odd `n ≥ 3`, the wheel graph `wheelGraphOn n` has chromatic number `4`. -/
theorem chromaticNumber_wheelGraphOn_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (wheelGraphOn n).chromaticNumber = 4 := by
  rw [iso_chromaticNumber_eq (wheelGraphOnIsoGraphJoin n), chromaticNumber_graphJoin,
    chromaticNumber_bot, chromaticNumber_cycleGraph_of_odd n (by omega) hodd]; rfl

end WheelGraph

/-! ### 3. Diamond Graph (`diamondGraphFin4`) -/

section DiamondGraph

/-- The diamond graph $K_4 - e$ on `Fin 4`, obtained from $K_4$ by deleting the edge `{0, 3}`. -/
def diamondGraphFin4 : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ s(i, j) ≠ s(0, 3)
  symm := ⟨fun _ _ ⟨hne, hns⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidable adjacency for `diamondGraphFin4`. -/
instance instDecidableRelDiamondGraphFin4Adj : DecidableRel diamondGraphFin4.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ s(i, j) ≠ s(0, 3)))

/-- Two vertices `i` and `j` are adjacent in `diamondGraphFin4` iff `i ≠ j` and
`s(i, j) ≠ s(0, 3)`. -/
@[simp, grind =]
theorem diamondGraphFin4_adj (i j : Fin 4) :
    diamondGraphFin4.Adj i j ↔ i ≠ j ∧ s(i, j) ≠ s(0, 3) := Iff.rfl

/-- The diamond graph is isomorphic to the graph join $K_2 + \overline{K_2}$. -/
def diamondGraphFin4IsoGraphJoin :
    diamondGraphFin4 ≃g graphJoin (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) where
  toFun | ⟨0, _⟩ => Sum.inr 0 | ⟨1, _⟩ => Sum.inl 0 | ⟨2, _⟩ => Sum.inl 1 | ⟨3, _⟩ => Sum.inr 1
  invFun | Sum.inl ⟨0, _⟩ => 1 | Sum.inl ⟨1, _⟩ => 2 | Sum.inr ⟨0, _⟩ => 0 | Sum.inr ⟨1, _⟩ => 3
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  map_rel_iff' := by intro i j; fin_cases i <;> fin_cases j <;> decide

/-- Vertex `0` of `diamondGraphFin4` has degree `2`. -/
theorem degree_diamondGraphFin4_zero : diamondGraphFin4.degree 0 = 2 := by decide

/-- Vertex `1` of `diamondGraphFin4` has degree `3`. -/
theorem degree_diamondGraphFin4_one : diamondGraphFin4.degree 1 = 3 := by decide

/-- Vertex `2` of `diamondGraphFin4` has degree `3`. -/
theorem degree_diamondGraphFin4_two : diamondGraphFin4.degree 2 = 3 := by decide

/-- Vertex `3` of `diamondGraphFin4` has degree `2`. -/
theorem degree_diamondGraphFin4_three : diamondGraphFin4.degree 3 = 2 := by decide

/-- The diamond graph `diamondGraphFin4` has `5` edges. -/
theorem card_edgeFinset_diamondGraphFin4 : #diamondGraphFin4.edgeFinset = 5 := by
  rw [iso_card_edgeFinset_eq diamondGraphFin4IsoGraphJoin, card_edgeFinset_graphJoin]
  have htop : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
  rw [htop]; simp

/-- The diamond graph `diamondGraphFin4` is connected. -/
theorem connected_diamondGraphFin4 : diamondGraphFin4.Connected :=
  diamondGraphFin4IsoGraphJoin.connected_iff.mpr (connected_graphJoin _ _)

/-- The diamond graph `diamondGraphFin4` has diameter `2`. -/
theorem diam_diamondGraphFin4 : diamondGraphFin4.diam = 2 :=
  diam_eq_two_of_ediam_le_two_of_not_adj
    ((iso_ediam_eq diamondGraphFin4IsoGraphJoin).symm ▸ ediam_graphJoin_le_two _ _)
    (u := 0) (v := 3) (by decide) (by simp)

/-- The diamond graph `diamondGraphFin4` has girth `3`. -/
theorem girth_diamondGraphFin4 : diamondGraphFin4.girth = 3 :=
  girth_eq_three_of_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- The diamond graph `diamondGraphFin4` is not bipartite. -/
theorem not_isBipartite_diamondGraphFin4 : ¬ diamondGraphFin4.IsBipartite :=
  not_isBipartite_of_triangle (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- The diamond graph `diamondGraphFin4` has clique number `3`. -/
theorem cliqueNum_diamondGraphFin4 : diamondGraphFin4.cliqueNum = 3 := by
  rw [cliqueNum_congr diamondGraphFin4IsoGraphJoin, cliqueNum_graphJoin,
    cliqueNum_top, cliqueNum_bot]; simp [Nat.card_eq_fintype_card]

/-- The diamond graph `diamondGraphFin4` has independence number `2`. -/
theorem indepNum_diamondGraphFin4 : diamondGraphFin4.indepNum = 2 := by
  rw [indepNum_congr diamondGraphFin4IsoGraphJoin, indepNum_graphJoin,
    indepNum_top_eq, indepNum_bot_eq]; simp [Nat.card_eq_fintype_card]

/-- The diamond graph `diamondGraphFin4` has chromatic number `3`. -/
theorem chromaticNumber_diamondGraphFin4 : diamondGraphFin4.chromaticNumber = 3 := by
  rw [iso_chromaticNumber_eq diamondGraphFin4IsoGraphJoin, chromaticNumber_graphJoin,
    chromaticNumber_top, chromaticNumber_bot]; rfl

/-- The diamond graph `diamondGraphFin4` is Hamiltonian. -/
theorem isHamiltonian_diamondGraphFin4 : diamondGraphFin4.IsHamiltonian := by
  let w : diamondGraphFin4.Walk 0 0 :=
    Walk.cons (by decide : diamondGraphFin4.Adj 0 1)
      (Walk.cons (by decide : diamondGraphFin4.Adj 1 3)
        (Walk.cons (by decide : diamondGraphFin4.Adj 3 2)
          (Walk.cons (by decide : diamondGraphFin4.Adj 2 0) Walk.nil)))
  have hcyc : w.IsCycle :=
    { edges_nodup := by decide, ne_nil := by simp [w], support_nodup := by decide }
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, rfl⟩).isHamiltonian

end DiamondGraph

/-! ### 4. Hypercube Graph Family (`hypercubeGraph`) -/

section HypercubeGraph

/-- The $d$-dimensional hypercube graph $Q_d$ on `Fin d → Bool`, where two bitstrings are
adjacent iff they differ in exactly one coordinate (Hamming distance `1`). -/
def hypercubeGraph (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := #(Finset.univ.filter fun i ↦ x i ≠ y i) = 1
  symm := ⟨fun x y h ↦ by
    have heq : (Finset.univ.filter fun i ↦ y i ≠ x i) =
        (Finset.univ.filter fun i ↦ x i ≠ y i) := by
      ext i; simp [ne_comm]
    rwa [heq]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Decidable adjacency for `hypercubeGraph d`. -/
instance instDecidableRelHypercubeGraphAdj (d : ℕ) : DecidableRel (hypercubeGraph d).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (#(Finset.univ.filter fun i ↦ x i ≠ y i) = 1))

/-- Two vertices `x, y : Fin d → Bool` are adjacent in `hypercubeGraph d` iff their Hamming
distance is `1`. -/
@[simp, grind =]
theorem hypercubeGraph_adj (d : ℕ) (x y : Fin d → Bool) :
    (hypercubeGraph d).Adj x y ↔ #(Finset.univ.filter fun i ↦ x i ≠ y i) = 1 :=
  Iff.rfl

/-- Two vertices are adjacent in `hypercubeGraph d` iff they differ at a unique coordinate. -/
theorem hypercubeGraph_adj_iff_exists_unique (d : ℕ) (x y : Fin d → Bool) :
    (hypercubeGraph d).Adj x y ↔ ∃! i, x i ≠ y i := by
  rw [hypercubeGraph_adj, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, fun j hj ↦ ?_⟩
    · have : i ∈ Finset.univ.filter fun k ↦ x k ≠ y k := by simp [hi]
      simpa using this
    · have : j ∈ ({i} : Finset (Fin d)) := by rw [← hi]; simp [hj]
      simpa using this
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ huniq j hj, fun hj ↦ hj ▸ hi⟩

/-- Flipping a single coordinate `i` of `x` yields a neighbor of `x` in `hypercubeGraph d`. -/
theorem hypercubeGraph_adj_update (d : ℕ) (x : Fin d → Bool) (i : Fin d) :
    (hypercubeGraph d).Adj x (Function.update x i (!x i)) := by
  rw [hypercubeGraph_adj_iff_exists_unique]
  refine ⟨i, by simp, fun j hj ↦ ?_⟩
  by_contra hji
  simp [Function.update_of_ne hji] at hj

private lemma eq_update_of_hypercubeGraph_adj {d : ℕ} {x y : Fin d → Bool} {i : Fin d}
    (hi : x i ≠ y i) (huniq : ∀ j, x j ≠ y j → j = i) :
    y = Function.update x i (!x i) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self]
    cases hx : x j <;> cases hy : y j <;> simp_all
  · rw [Function.update_of_ne hji]
    by_contra hne
    exact hji (huniq j (Ne.symm hne))

private def flipBit {d : ℕ} (i : Fin d) : (Fin d → Bool) ≃ (Fin d → Bool) where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by ext j; by_cases hji : j = i <;> simp [hji]
  right_inv x := by ext j; by_cases hji : j = i <;> simp [hji]

/-- The hypercube graph `hypercubeGraph d` is `d`-regular. -/
theorem isRegularOfDegree_hypercubeGraph (d : ℕ) : (hypercubeGraph d).IsRegularOfDegree d := by
  intro x
  rw [SimpleGraph.degree]
  have hbij : #((hypercubeGraph d).neighborFinset x) = Fintype.card (Fin d) := by
    refine Finset.card_bij'
      (fun y hy ↦ ((hypercubeGraph_adj_iff_exists_unique d x y).mp
        ((mem_neighborFinset _ _ _).mp hy)).choose)
      (fun i _ ↦ Function.update x i (!x i))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i _ ↦ (mem_neighborFinset _ _ _).mpr (hypercubeGraph_adj_update d x i)) ?_ ?_
    · intro y hy
      have hspec := ((hypercubeGraph_adj_iff_exists_unique d x y).mp
        ((mem_neighborFinset _ _ _).mp hy)).choose_spec
      exact (eq_update_of_hypercubeGraph_adj hspec.1 hspec.2).symm
    · intro i _
      have hspec := ((hypercubeGraph_adj_iff_exists_unique d x (Function.update x i (!x i))).mp
        (hypercubeGraph_adj_update d x i)).choose_spec
      exact (hspec.2 i (by simp)).symm
  simpa using hbij

/-- Twice the number of edges of `hypercubeGraph d` equals `d * 2 ^ d`. -/
theorem two_mul_card_edgeFinset_hypercubeGraph (d : ℕ) :
    2 * #(hypercubeGraph d).edgeFinset = d * 2 ^ d := by
  have hsum := (hypercubeGraph d).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ x : Fin d → Bool, (hypercubeGraph d).degree x = d * 2 ^ d := by
    simp [isRegularOfDegree_hypercubeGraph d _, mul_comm]
  omega

/-- For `d ≥ 1`, the hypercube graph `hypercubeGraph d` has `d * 2 ^ (d - 1)` edges. -/
theorem card_edgeFinset_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    #(hypercubeGraph d).edgeFinset = d * 2 ^ (d - 1) := by
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd; simp [pow_succ, mul_comm]
  have h2 : 2 * #(hypercubeGraph d).edgeFinset = 2 * (d * 2 ^ (d - 1)) := by
    rw [two_mul_card_edgeFinset_hypercubeGraph, hpow]; ring
  omega

private lemma hamming_triangle {d : ℕ} (x y z : Fin d → Bool) :
    #(Finset.univ.filter fun i ↦ x i ≠ z i) ≤
      #(Finset.univ.filter fun i ↦ x i ≠ y i) + #(Finset.univ.filter fun i ↦ y i ≠ z i) :=
  (Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases hxy : x i = y i
    · exact Or.inr (hxy ▸ hi)
    · exact Or.inl hxy).trans (Finset.card_union_le _ _)

private lemma hamming_le_walk_length {d : ℕ} {x y : Fin d → Bool}
    (w : (hypercubeGraph d).Walk x y) :
    #(Finset.univ.filter fun i ↦ x i ≠ y i) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u v z huv w' ih =>
    have htri := hamming_triangle u v z
    have h1 : #(Finset.univ.filter fun i ↦ u i ≠ v i) = 1 := huv
    simp only [Walk.length_cons]; omega

private lemma edist_hypercubeGraph_le_hamming (d : ℕ) :
    ∀ k (x y : Fin d → Bool), #(Finset.univ.filter fun i ↦ x i ≠ y i) = k →
      (hypercubeGraph d).edist x y ≤ k := by
  intro k; induction k with
  | zero =>
    intro x y h0
    have hxy : x = y := funext fun i ↦ by
      by_contra hne
      have hi : i ∈ Finset.univ.filter fun j ↦ x j ≠ y j := by simp [hne]
      rw [Finset.card_eq_zero.mp h0] at hi; exact (Finset.notMem_empty i hi).elim
    simp [hxy]
  | succ k ih =>
    intro x y hk
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < #(Finset.univ.filter fun i ↦ x i ≠ y i))
    have hxi : x i ≠ y i := by simpa using hi
    let x' : Fin d → Bool := Function.update x i (!x i)
    have hfilt : (Finset.univ.filter fun j ↦ x' j ≠ y j) =
        (Finset.univ.filter fun j ↦ x j ≠ y j).erase i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, x']
      by_cases hji : j = i
      · subst hji; simp only [Function.update_self, ne_eq, not_true_eq_false, false_and,
          iff_false, not_not]; cases hx : x j <;> cases hy : y j <;> simp_all
      · simp [hji]
    have hk' : #(Finset.univ.filter fun j ↦ x' j ≠ y j) = k := by
      rw [hfilt, Finset.card_erase_of_mem hi, hk]; omega
    calc (hypercubeGraph d).edist x y
        ≤ (hypercubeGraph d).edist x x' + (hypercubeGraph d).edist x' y :=
          (hypercubeGraph d).edist_triangle
      _ ≤ 1 + (k : ℕ∞) := add_le_add
          (edist_le_one_iff_adj_or_eq.mpr (Or.inl (hypercubeGraph_adj_update d x i))) (ih x' y hk')
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; ring

private lemma edist_hypercubeGraph (d : ℕ) (x y : Fin d → Bool) :
    (hypercubeGraph d).edist x y = #(Finset.univ.filter fun i ↦ x i ≠ y i) := by
  refine le_antisymm (edist_hypercubeGraph_le_hamming d _ x y rfl) ?_
  have hne : (hypercubeGraph d).edist x y ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (edist_hypercubeGraph_le_hamming d _ x y rfl)
  obtain ⟨w, hw⟩ := (hypercubeGraph d).exists_walk_of_edist_ne_top hne
  rw [← hw]; exact_mod_cast hamming_le_walk_length w

/-- The hypercube graph `hypercubeGraph d` is connected for all `d`. -/
theorem connected_hypercubeGraph (d : ℕ) : (hypercubeGraph d).Connected :=
  Connected.mk fun x y ↦ by
    rw [← edist_ne_top_iff_reachable, edist_hypercubeGraph]; exact ENat.natCast_ne_top _

/-- The graph distance in `hypercubeGraph d` equals the Hamming distance. -/
theorem dist_hypercubeGraph (d : ℕ) (x y : Fin d → Bool) :
    (hypercubeGraph d).dist x y = #(Finset.univ.filter fun i ↦ x i ≠ y i) := by
  rw [SimpleGraph.dist, edist_hypercubeGraph, ENat.toNat_natCast]

/-- The hypercube graph `hypercubeGraph d` has diameter `d`. -/
theorem diam_hypercubeGraph (d : ℕ) : (hypercubeGraph d).diam = d := by
  have hed : (hypercubeGraph d).ediam = d := le_antisymm
    (ediam_le_of_edist_le fun x y ↦ by
      rw [edist_hypercubeGraph]
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin d))
    (by
      have hdist : (hypercubeGraph d).edist (fun _ ↦ false) (fun _ ↦ true) = d := by
        rw [edist_hypercubeGraph]; simp
      exact hdist ▸ edist_le_ediam)
  simp [SimpleGraph.diam, hed]

private lemma card_true_update_parity {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    #(Finset.univ.filter fun j ↦ Function.update x i (!x i) j = true) % 2 ≠
      #(Finset.univ.filter fun j ↦ x j = true) % 2 := by
  let S := Finset.univ.filter fun j ↦ x j = true
  let T := Finset.univ.filter fun j ↦ Function.update x i (!x i) j = true
  change #T % 2 ≠ #S % 2
  cases hx : x i
  · have hT : T = insert i S := by
      ext j; simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [hx]
      · simp [hji]
    rw [hT, Finset.card_insert_of_notMem (by simp [S, hx])]; omega
  · have hT : T = S.erase i := by
      ext j; simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp [hx]
      · simp [hji]
    have hiS : i ∈ S := by simp [S, hx]
    rw [hT, Finset.card_erase_of_mem hiS]
    have hpos : 0 < #S := Finset.card_pos.mpr ⟨i, hiS⟩; omega

/-- The hypercube graph `hypercubeGraph d` is bipartite for all `d`. -/
theorem isBipartite_hypercubeGraph (d : ℕ) : (hypercubeGraph d).IsBipartite :=
  ⟨Coloring.mk (fun x ↦ ⟨#(Finset.univ.filter fun j ↦ x j = true) % 2, Nat.mod_lt _ (by omega)⟩)
    fun {x y} hxy heq ↦ by
      obtain ⟨i, hi, huniq⟩ := (hypercubeGraph_adj_iff_exists_unique d x y).mp hxy
      rw [eq_update_of_hypercubeGraph_adj hi huniq] at heq
      exact card_true_update_parity x i (congrArg Fin.val heq).symm⟩

/-- For `d ≥ 2`, the hypercube graph `hypercubeGraph d` has girth `4`. -/
theorem girth_hypercubeGraph {d : ℕ} (hd : 2 ≤ d) : (hypercubeGraph d).girth = 4 := by
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let x₀ : Fin d → Bool := fun _ ↦ false
  let x₁ := flipBit i₀ x₀; let x₂ := flipBit i₁ x₁; let x₃ := flipBit i₁ x₀
  have h01 : (hypercubeGraph d).Adj x₀ x₁ := hypercubeGraph_adj_update d x₀ i₀
  have h12 : (hypercubeGraph d).Adj x₁ x₂ := hypercubeGraph_adj_update d x₁ i₁
  have h23 : (hypercubeGraph d).Adj x₂ x₃ := by
    have hx3 : x₃ = flipBit i₀ x₂ := funext fun j ↦ by
      by_cases hj0 : j = i₀
      · subst hj0; simp [x₃, x₂, x₁, flipBit, Function.update_of_ne hi01]
      · by_cases hj1 : j = i₁
        · subst hj1; simp [x₃, x₂, x₁, flipBit, Function.update_of_ne hj0]
        · simp [x₃, x₂, x₁, flipBit, Function.update_of_ne hj0, Function.update_of_ne hj1]
    exact hx3 ▸ hypercubeGraph_adj_update d x₂ i₀
  have h30 : (hypercubeGraph d).Adj x₃ x₀ := (hypercubeGraph_adj_update d x₀ i₁).symm
  have hx02 : x₀ ≠ x₂ := fun h ↦ by
    have := congrFun h i₁; simp [x₀, x₂, x₁, flipBit, Function.update_of_ne hi01.symm] at this
  have hx13 : x₁ ≠ x₃ := fun h ↦ by
    have := congrFun h i₀; simp [x₁, x₃, x₀, flipBit, Function.update_of_ne hi01] at this
  let w : (hypercubeGraph d).Walk x₀ x₀ :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))
  have hw : w.IsCycle :=
    { edges_nodup := by
        simp [w, h01.ne, h12.ne, h23.ne, h30.ne, hx02, hx13, h01.ne.symm, h30.ne.symm, hx02.symm]
      ne_nil := by simp [w]
      support_nodup := by simp [w, h01.ne.symm, h12.ne, h23.ne, h30.ne, hx02.symm, hx13] }
  refine le_antisymm hw.girth_le_length ?_
  obtain ⟨v, p, hp, hlen⟩ := exists_girth_eq_length.mpr fun hacyc ↦ hacyc w hw
  rw [hlen]
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hne3 : p.length ≠ 3 := fun h3eq ↦ by
    have hlast : p.getVert 3 = p.getVert 0 := by rw [← h3eq, Walk.getVert_length, Walk.getVert_zero]
    exact not_isBipartite_of_triangle (p.adj_getVert_succ (i := 0) (by omega))
      (p.adj_getVert_succ (i := 1) (by omega)) (hlast ▸ p.adj_getVert_succ (i := 2) (by omega))
      (isBipartite_hypercubeGraph d)
  omega

/-- For `d ≥ 1`, the hypercube graph `hypercubeGraph d` has clique number `2`. -/
theorem cliqueNum_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) : (hypercubeGraph d).cliqueNum = 2 :=
  le_antisymm
    (cliqueNum_le_two_of_triangleFree fun _ _ _ h1 h2 h3 ↦
      not_isBipartite_of_triangle h1 h2 h3 (isBipartite_hypercubeGraph d))
    (hypercubeGraph_adj_update d (fun _ ↦ false) ⟨0, by omega⟩).two_le_cliqueNum

/-- For `d ≥ 1`, the hypercube graph `hypercubeGraph d` has independence number `2 ^ (d - 1)`. -/
theorem indepNum_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    (hypercubeGraph d).indepNum = 2 ^ (d - 1) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let flip₀ : (Fin d → Bool) ↪ (Fin d → Bool) := (flipBit i₀).toEmbedding
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd; simp [pow_succ, mul_comm]
  have hge : 2 ^ (d - 1) ≤ (hypercubeGraph d).indepNum := by
    let evens : Finset (Fin d → Bool) :=
      Finset.univ.filter fun x ↦ #(Finset.univ.filter fun j ↦ x j = true) % 2 = 0
    have hind : (hypercubeGraph d).IsIndepSet (evens : Set (Fin d → Bool)) := by
      intro x hx y hy _ hadj
      obtain ⟨i, hi, huniq⟩ := (hypercubeGraph_adj_iff_exists_unique d x y).mp hadj
      have hx0 : #(Finset.univ.filter fun j ↦ x j = true) % 2 = 0 := by simpa [evens] using hx
      have hy0 : #(Finset.univ.filter fun j ↦ y j = true) % 2 = 0 := by simpa [evens] using hy
      rw [eq_update_of_hypercubeGraph_adj hi huniq] at hy0
      exact card_true_update_parity x i (hy0.trans hx0.symm)
    have hdisj : Disjoint evens (evens.map flip₀) := Finset.disjoint_left.mpr fun x hx hxm ↦ by
      rcases Finset.mem_map.mp hxm with ⟨y, hy, hyx⟩
      have hx0 : #(Finset.univ.filter fun j ↦ x j = true) % 2 = 0 := by simpa [evens] using hx
      have hy0 : #(Finset.univ.filter fun j ↦ y j = true) % 2 = 0 := by simpa [evens] using hy
      rw [← hyx] at hx0; exact card_true_update_parity y i₀ (hx0.trans hy0.symm)
    have hunion : evens ∪ evens.map flip₀ = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, iff_true]
      by_cases hx : #(Finset.univ.filter fun j ↦ x j = true) % 2 = 0
      · exact Or.inl (by simpa [evens] using hx)
      · refine Or.inr ⟨flipBit i₀ x, ?_, (flipBit i₀).right_inv x⟩
        have hp := card_true_update_parity x i₀
        have hpar : #(Finset.univ.filter fun j ↦ flipBit i₀ x j = true) % 2 = 0 := by
          change #(Finset.univ.filter fun j ↦ Function.update x i₀ (!x i₀) j = true) % 2 = 0
          omega
        simpa [evens] using hpar
    have hcard : 2 * #evens = 2 ^ d := by
      have hu := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ] at hu
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hu; omega
    simpa [show #evens = 2 ^ (d - 1) by omega] using hind.card_le_indepNum
  have hle : (hypercubeGraph d).indepNum ≤ 2 ^ (d - 1) := by
    obtain ⟨s, hs⟩ := (hypercubeGraph d).exists_isNIndepSet_indepNum
    have hdisj : Disjoint s (s.map flip₀) := Finset.disjoint_left.mpr fun x hx hxm ↦ by
      rcases Finset.mem_map.mp hxm with ⟨y, hy, hyx⟩
      have hadj : (hypercubeGraph d).Adj y x := hyx ▸ hypercubeGraph_adj_update d y i₀
      exact hs.isIndepSet hy hx hadj.ne hadj
    have hle_univ : #(s ∪ s.map flip₀) ≤ Fintype.card (Fin d → Bool) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hs.card_eq,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle_univ; omega
  exact le_antisymm hle hge

/-- For `d ≥ 1`, the hypercube graph `hypercubeGraph d` has chromatic number `2`. -/
theorem chromaticNumber_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    (hypercubeGraph d).chromaticNumber = 2 := by
  rw [chromaticNumber_eq_two_iff]
  refine ⟨isBipartite_hypercubeGraph d, fun hbot ↦ ?_⟩
  have hadj := hypercubeGraph_adj_update d (fun _ ↦ false) ⟨0, by omega⟩
  rwa [hbot] at hadj

end HypercubeGraph

/-! ### 5. Petersen Graph (`petersenGraphFin10`, as $K(5, 2)$) -/

section PetersenGraph

/-- Canonical lexicographic listing of the `10` two-element subsets of `Fin 5`. -/
def fin10Pair5 : Fin 10 → Finset (Fin 5)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0, 2}
  | ⟨2, _⟩ => {0, 3}
  | ⟨3, _⟩ => {0, 4}
  | ⟨4, _⟩ => {1, 2}
  | ⟨5, _⟩ => {1, 3}
  | ⟨6, _⟩ => {1, 4}
  | ⟨7, _⟩ => {2, 3}
  | ⟨8, _⟩ => {2, 4}
  | ⟨9, _⟩ => {3, 4}

/-- Every image `fin10Pair5 i` has cardinality `2`. -/
theorem fin10Pair5_card (i : Fin 10) : (fin10Pair5 i).card = 2 := by
  fin_cases i <;> decide

/-- The listing `fin10Pair5` is injective. -/
theorem fin10Pair5_injective : Function.Injective fin10Pair5 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)

/-- Every `2`-element subset of `Fin 5` appears in the listing `fin10Pair5`. -/
theorem exists_fin10Pair5_eq (s : Finset (Fin 5)) (hs : s.card = 2) :
    ∃ i : Fin 10, fin10Pair5 i = s := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  fin_cases a <;> fin_cases b <;>
    first
    | exact (hab rfl).elim
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩
    | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨8, by decide⟩
    | exact ⟨9, by decide⟩

/-- The equivalence between `Fin 10` and the `2`-element subsets of `Fin 5`. -/
noncomputable def fin10Pair5Equiv : Fin 10 ≃ {s : Finset (Fin 5) // s.card = 2} :=
  Equiv.ofBijective (fun i ↦ ⟨fin10Pair5 i, fin10Pair5_card i⟩)
    ⟨fun _ _ h ↦ fin10Pair5_injective (congrArg Subtype.val h),
      fun ⟨s, hs⟩ ↦ let ⟨i, hi⟩ := exists_fin10Pair5_eq s hs; ⟨i, Subtype.ext hi⟩⟩

/-- The Petersen graph on `Fin 10`, defined as the Kneser graph $K(5, 2)$ where two vertices
are adjacent iff their corresponding `2`-element subsets of `Fin 5` are disjoint. -/
def petersenGraphFin10 : SimpleGraph (Fin 10) where
  Adj i j := Disjoint (fin10Pair5 i) (fin10Pair5 j)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by
    have hcard := fin10Pair5_card i
    have hempty := Disjoint.eq_bot_of_self h
    simp [hempty] at hcard⟩

/-- Decidable adjacency for `petersenGraphFin10`. -/
instance instDecidableRelPetersenGraphFin10Adj : DecidableRel petersenGraphFin10.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (Disjoint (fin10Pair5 i) (fin10Pair5 j)))

/-- Two vertices `i` and `j` are adjacent in `petersenGraphFin10` iff the corresponding
`2`-element subsets `fin10Pair5 i` and `fin10Pair5 j` are disjoint. -/
@[simp, grind =]
theorem petersenGraphFin10_adj (i j : Fin 10) :
    petersenGraphFin10.Adj i j ↔ Disjoint (fin10Pair5 i) (fin10Pair5 j) :=
  Iff.rfl

/-- Explicit graph isomorphism between `petersenGraphFin10` and the Kneser graph $K(5, 2)$
on `{s : Finset (Fin 5) // s.card = 2}`. -/
noncomputable def petersenGraphFin10IsoKneser52 :
    petersenGraphFin10 ≃g
      SimpleGraph.fromRel (fun s t : {s : Finset (Fin 5) // s.card = 2} ↦
        Disjoint s.val t.val) where
  toEquiv := fin10Pair5Equiv
  map_rel_iff' := by
    intro i j
    simp only [SimpleGraph.fromRel_adj, petersenGraphFin10_adj]
    change (fin10Pair5Equiv i ≠ fin10Pair5Equiv j ∧
      (Disjoint (fin10Pair5 i) (fin10Pair5 j) ∨ Disjoint (fin10Pair5 j) (fin10Pair5 i))) ↔
      Disjoint (fin10Pair5 i) (fin10Pair5 j)
    refine ⟨fun ⟨_, h⟩ ↦ h.elim id (fun h' ↦ h'.symm), fun h ↦ ⟨fun heq ↦ ?_, Or.inl h⟩⟩
    have hij : i = j := fin10Pair5Equiv.injective heq
    subst hij
    exact petersenGraphFin10.loopless.irrefl i h

/-- The Petersen graph `petersenGraphFin10` is `3`-regular. -/
theorem isRegularOfDegree_petersenGraphFin10 : petersenGraphFin10.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- The Petersen graph `petersenGraphFin10` has `15` edges. -/
theorem card_edgeFinset_petersenGraphFin10 : #petersenGraphFin10.edgeFinset = 15 := by
  have hsum := petersenGraphFin10.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin 10, petersenGraphFin10.degree v = 30 := by
    simp [isRegularOfDegree_petersenGraphFin10 _]
  omega

private lemma edist_petersenGraphFin10_le_two (u v : Fin 10) :
    petersenGraphFin10.edist u v ≤ 2 := by
  by_cases huv : u = v
  · simp [huv]
  by_cases hadj : petersenGraphFin10.Adj u v
  · exact (edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj)).trans (by decide)
  · obtain ⟨x, hxu, hxv⟩ := Finset.not_disjoint_iff.mp hadj
    have hci : 1 ≤ #(fin10Pair5 u ∩ fin10Pair5 v) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxu, hxv⟩⟩
    have hcu : #(fin10Pair5 u ∪ fin10Pair5 v) ≤ 3 := by
      have h := Finset.card_union_add_card_inter (fin10Pair5 u) (fin10Pair5 v)
      rw [fin10Pair5_card u, fin10Pair5_card v] at h; omega
    have hcc : 2 ≤ #(Finset.univ \ (fin10Pair5 u ∪ fin10Pair5 v)) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hcc
    obtain ⟨w, hw⟩ := exists_fin10Pair5_eq C hCcard
    have huw : petersenGraphFin10.Adj u w := by
      rw [petersenGraphFin10_adj, hw, Finset.disjoint_left]
      exact fun a hau haC ↦ (Finset.mem_sdiff.mp (hCsub haC)).2 (Finset.mem_union_left _ hau)
    have hwv : petersenGraphFin10.Adj w v := by
      rw [petersenGraphFin10_adj, hw, Finset.disjoint_left]
      exact fun a haC hav ↦ (Finset.mem_sdiff.mp (hCsub haC)).2 (Finset.mem_union_right _ hav)
    calc petersenGraphFin10.edist u v
        ≤ petersenGraphFin10.edist u w + petersenGraphFin10.edist w v :=
          petersenGraphFin10.edist_triangle
      _ ≤ 1 + 1 := add_le_add (edist_le_one_iff_adj_or_eq.mpr (Or.inl huw))
          (edist_le_one_iff_adj_or_eq.mpr (Or.inl hwv))
      _ = 2 := by decide

/-- The Petersen graph `petersenGraphFin10` is connected. -/
theorem connected_petersenGraphFin10 : petersenGraphFin10.Connected :=
  Connected.mk fun u v ↦ by
    rw [← edist_ne_top_iff_reachable]
    exact ne_top_of_le_ne_top (by decide) (edist_petersenGraphFin10_le_two u v)

/-- The Petersen graph `petersenGraphFin10` has diameter `2`. -/
theorem diam_petersenGraphFin10 : petersenGraphFin10.diam = 2 :=
  diam_eq_two_of_ediam_le_two_of_not_adj
    (ediam_le_of_edist_le edist_petersenGraphFin10_le_two) (u := 0) (v := 1) (by decide) (by decide)

private lemma petersenGraphFin10_no_triangle {a b c : Fin 10}
    (hab : petersenGraphFin10.Adj a b) (hbc : petersenGraphFin10.Adj b c)
    (hca : petersenGraphFin10.Adj c a) : False := by
  have h2 : Disjoint (fin10Pair5 a ∪ fin10Pair5 b) (fin10Pair5 c) :=
    Finset.disjoint_union_left.mpr ⟨hca.symm, hbc⟩
  have hcard : #(fin10Pair5 a ∪ fin10Pair5 b ∪ fin10Pair5 c) = 6 := by
    rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint hab,
      fin10Pair5_card, fin10Pair5_card, fin10Pair5_card]
  have hle : #(fin10Pair5 a ∪ fin10Pair5 b ∪ fin10Pair5 c) ≤ 5 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
  omega

private lemma petersenGraphFin10_no_four_cycle {a b c d : Fin 10}
    (hac : a ≠ c) (hbd : b ≠ d)
    (hab : petersenGraphFin10.Adj a b) (hbc : petersenGraphFin10.Adj b c)
    (hcd : petersenGraphFin10.Adj c d) (hda : petersenGraphFin10.Adj d a) : False := by
  have hACsub : fin10Pair5 a ∪ fin10Pair5 c ⊆ Finset.univ \ fin10Pair5 b :=
    Finset.union_subset
      (fun _ hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hab hx⟩)
      (fun _ hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hbc hx⟩)
  have hcompl_card : #(Finset.univ \ fin10Pair5 b) = 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, fin10Pair5_card]
  have hAC_gt2 : 2 < #(fin10Pair5 a ∪ fin10Pair5 c) := by
    have hss : fin10Pair5 a ⊂ fin10Pair5 a ∪ fin10Pair5 c :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦
        hac (fin10Pair5_injective (Finset.eq_of_subset_of_card_le
          (Finset.subset_union_right.trans heq.symm.subset)
          (by rw [fin10Pair5_card, fin10Pair5_card])).symm)⟩
    simpa [fin10Pair5_card] using Finset.card_lt_card hss
  have hAC_eq : fin10Pair5 a ∪ fin10Pair5 c = Finset.univ \ fin10Pair5 b :=
    Finset.eq_of_subset_of_card_le hACsub (by omega)
  have hDsub : fin10Pair5 d ⊆ fin10Pair5 b := by
    intro x hx; by_contra hxb
    have hxmem : x ∈ Finset.univ \ fin10Pair5 b := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxb⟩
    rw [← hAC_eq, Finset.mem_union] at hxmem
    exact hxmem.elim (Finset.disjoint_left.mp hda hx) (Finset.disjoint_right.mp hcd hx)
  exact hbd (fin10Pair5_injective (Finset.eq_of_subset_of_card_le hDsub
    (by rw [fin10Pair5_card, fin10Pair5_card])).symm)

private def petersenFiveCycle : petersenGraphFin10.Walk 0 0 :=
  Walk.cons (by decide : petersenGraphFin10.Adj 0 7)
    (Walk.cons (by decide : petersenGraphFin10.Adj 7 3)
      (Walk.cons (by decide : petersenGraphFin10.Adj 3 4)
        (Walk.cons (by decide : petersenGraphFin10.Adj 4 9)
          (Walk.cons (by decide : petersenGraphFin10.Adj 9 0) Walk.nil))))

private lemma isCycle_petersenFiveCycle : petersenFiveCycle.IsCycle :=
  { edges_nodup := by decide, ne_nil := by simp [petersenFiveCycle], support_nodup := by decide }

/-- The Petersen graph `petersenGraphFin10` has girth `5`. -/
theorem girth_petersenGraphFin10 : petersenGraphFin10.girth = 5 := by
  refine le_antisymm isCycle_petersenFiveCycle.girth_le_length ?_
  obtain ⟨v, p, hp, hlen⟩ := exists_girth_eq_length.mpr
    fun hacyc ↦ hacyc petersenFiveCycle isCycle_petersenFiveCycle
  rw [hlen]
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hne3 : p.length ≠ 3 := fun h3eq ↦ by
    have hlast : p.getVert 3 = p.getVert 0 := by rw [← h3eq, Walk.getVert_length, Walk.getVert_zero]
    exact petersenGraphFin10_no_triangle (p.adj_getVert_succ (i := 0) (by omega))
      (p.adj_getVert_succ (i := 1) (by omega)) (hlast ▸ p.adj_getVert_succ (i := 2) (by omega))
  have hne4 : p.length ≠ 4 := fun h4eq ↦ by
    have hlast : p.getVert 4 = p.getVert 0 := by rw [← h4eq, Walk.getVert_length, Walk.getVert_zero]
    have h02 : p.getVert 0 ≠ p.getVert 2 := fun h ↦ by
      have := hp.getVert_injOn' (show 0 < p.length by omega)
        (show 2 < p.length by omega) h; omega
    have h13 : p.getVert 1 ≠ p.getVert 3 := fun h ↦ by
      have := hp.getVert_injOn' (show 1 < p.length by omega)
        (show 3 < p.length by omega) h; omega
    exact petersenGraphFin10_no_four_cycle h02 h13
      (p.adj_getVert_succ (i := 0) (by omega)) (p.adj_getVert_succ (i := 1) (by omega))
      (p.adj_getVert_succ (i := 2) (by omega)) (hlast ▸ p.adj_getVert_succ (i := 3) (by omega))
  omega

/-- The Petersen graph `petersenGraphFin10` is not bipartite. -/
theorem not_isBipartite_petersenGraphFin10 : ¬ petersenGraphFin10.IsBipartite := fun hbip ↦
  absurd ((Walk.three_le_chromaticNumber_of_odd_loop petersenFiveCycle (by decide)).trans
    (chromaticNumber_le_two_iff_isBipartite.mpr hbip)) (by decide)

/-- The Petersen graph `petersenGraphFin10` has clique number `2`. -/
theorem cliqueNum_petersenGraphFin10 : petersenGraphFin10.cliqueNum = 2 :=
  le_antisymm
    (cliqueNum_le_two_of_triangleFree fun _ _ _ ↦ petersenGraphFin10_no_triangle)
    (by decide : petersenGraphFin10.Adj 0 7).two_le_cliqueNum

private lemma card_le_four_of_mem_all {s : Finset (Fin 10)} (x : Fin 5)
    (hx : ∀ v ∈ s, x ∈ fin10Pair5 v) : #s ≤ 4 := by
  let f : Fin 10 → Finset (Fin 5) := fun v ↦ (fin10Pair5 v).erase x
  have hsub : s.image f ⊆ (Finset.univ.erase x).image (fun y : Fin 5 ↦ ({y} : Finset (Fin 5))) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨v, hv, rfl⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
      (by simp [f, Finset.card_erase_of_mem (hx v hv), fin10Pair5_card] : #(f v) = 1)
    have hyf : y ∈ (fin10Pair5 v).erase x := by change y ∈ f v; rw [hy]; simp
    exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyf).1,
      Finset.mem_univ _⟩, hy.symm⟩
  have hinj : Set.InjOn f s := fun u hu v hv huv ↦ fin10Pair5_injective <| by
    rw [← Finset.insert_erase (hx u hu), ← Finset.insert_erase (hx v hv)]
    exact congrArg (insert x) huv
  calc #s = #(s.image f) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #((Finset.univ.erase x).image (fun y : Fin 5 ↦ ({y} : Finset (Fin 5)))) :=
      Finset.card_le_card hsub
    _ ≤ #(Finset.univ.erase x) := Finset.card_image_le
    _ = 4 := by simp

private lemma fin10Pair5_eq_pair {v : Fin 10} {x y : Fin 5} (hxy : x ≠ y)
    (hx : x ∈ fin10Pair5 v) (hy : y ∈ fin10Pair5 v) : fin10Pair5 v = {x, y} :=
  (Finset.eq_of_subset_of_card_le
    (fun _ hz ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                   rcases hz with rfl | rfl <;> assumption)
    (by rw [fin10Pair5_card, Finset.card_pair hxy])).symm

/-- The Petersen graph `petersenGraphFin10` has independence number `4`. -/
theorem indepNum_petersenGraphFin10 : petersenGraphFin10.indepNum = 4 := by
  have hge : 4 ≤ petersenGraphFin10.indepNum := by
    have hind :
        petersenGraphFin10.IsIndepSet (({0, 1, 2, 3} : Finset (Fin 10)) : Set (Fin 10)) := by
      have h0 : ∀ w ∈ (({0, 1, 2, 3} : Finset (Fin 10)) : Set (Fin 10)),
          (0 : Fin 5) ∈ fin10Pair5 w := by
        intro w hw; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl | rfl | rfl <;> decide
      exact fun u hu v hv _ ↦ Finset.not_disjoint_iff.mpr ⟨0, h0 u hu, h0 v hv⟩
    simpa [show #({0, 1, 2, 3} : Finset (Fin 10)) = 4 by decide] using hind.card_le_indepNum
  have hle : petersenGraphFin10.indepNum ≤ 4 := by
    obtain ⟨s, hs⟩ := petersenGraphFin10.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    rcases s.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    obtain ⟨a, b, hab, hpair_u⟩ := Finset.card_eq_two.mp (fin10Pair5_card u)
    have hinter : ∀ v ∈ s, ∀ w ∈ s, ¬ Disjoint (fin10Pair5 v) (fin10Pair5 w) := fun v hv w hw ↦
      if hvw : v = w then hvw ▸ petersenGraphFin10.loopless.irrefl v else hs.isIndepSet hv hw hvw
    by_cases hall_a : ∀ v ∈ s, a ∈ fin10Pair5 v
    · exact card_le_four_of_mem_all a hall_a
    push Not at hall_a; obtain ⟨w, hw, haw⟩ := hall_a
    have hbw : b ∈ fin10Pair5 w := by
      obtain ⟨z, hzu, hzw⟩ := Finset.not_disjoint_iff.mp (hinter u hu w hw)
      rw [hpair_u, Finset.mem_insert, Finset.mem_singleton] at hzu
      rcases hzu with rfl | rfl
      · exact (haw hzw).elim
      · exact hzw
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_erase_of_mem hbw, fin10Pair5_card] : #((fin10Pair5 w).erase b) = 1)
    have hcb : c ≠ b := (Finset.mem_erase.mp (by rw [hc_eq]; simp)).1
    have hcw : c ∈ fin10Pair5 w := (Finset.mem_erase.mp (by rw [hc_eq]; simp)).2
    have hca : c ≠ a := fun h ↦ haw (h ▸ hcw)
    have hpair_w : fin10Pair5 w = {b, c} := by rw [← Finset.insert_erase hbw, hc_eq]
    by_cases hall_b : ∀ v ∈ s, b ∈ fin10Pair5 v
    · exact card_le_four_of_mem_all b hall_b
    push Not at hall_b; obtain ⟨t, ht, hbt⟩ := hall_b
    have hpair_t : fin10Pair5 t = {a, c} := by
      have hat : a ∈ fin10Pair5 t := by
        obtain ⟨z, hzu, hzt⟩ := Finset.not_disjoint_iff.mp (hinter u hu t ht)
        rw [hpair_u, Finset.mem_insert, Finset.mem_singleton] at hzu
        rcases hzu with rfl | rfl
        · exact hzt
        · exact (hbt hzt).elim
      have hct : c ∈ fin10Pair5 t := by
        obtain ⟨z, hzw, hzt⟩ := Finset.not_disjoint_iff.mp (hinter w hw t ht)
        rw [hpair_w, Finset.mem_insert, Finset.mem_singleton] at hzw
        rcases hzw with rfl | rfl
        · exact (hbt hzt).elim
        · exact hzt
      exact fin10Pair5_eq_pair hca.symm hat hct
    have hitPair : ∀ {v q : Fin 10} {x y : Fin 5}, v ∈ s → q ∈ s → fin10Pair5 q = {x, y} →
        x ∈ fin10Pair5 v ∨ y ∈ fin10Pair5 v := by
      intro v q x y hv hq hqxy
      obtain ⟨z, hzv, hzq⟩ := Finset.not_disjoint_iff.mp (hinter v hv q hq)
      rw [hqxy, Finset.mem_insert, Finset.mem_singleton] at hzq
      rcases hzq with rfl | rfl <;> simp [hzv]
    have hsub3 : s.image fin10Pair5 ⊆ {{a, b}, {b, c}, {a, c}} := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
      have hit_u := hitPair hv hu hpair_u
      have hit_w := hitPair hv hw hpair_w
      have hit_t := hitPair hv ht hpair_t
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hva : a ∈ fin10Pair5 v
      · by_cases hvb : b ∈ fin10Pair5 v
        · exact Or.inl (fin10Pair5_eq_pair hab hva hvb)
        · exact Or.inr (Or.inr (fin10Pair5_eq_pair hca.symm hva (hit_w.resolve_left hvb)))
      · exact Or.inr (Or.inl (fin10Pair5_eq_pair hcb.symm
          (hit_u.resolve_left hva) (hit_t.resolve_left hva)))
    calc #s = #(s.image fin10Pair5) :=
        (Finset.card_image_of_injective s fin10Pair5_injective).symm
      _ ≤ #({({a, b} : Finset (Fin 5)), {b, c}, {a, c}} : Finset (Finset (Fin 5))) :=
        Finset.card_le_card hsub3
      _ ≤ 4 := by
        have h1 := Finset.card_insert_le ({a, b} : Finset (Fin 5)) {{b, c}, {a, c}}
        have h2 := Finset.card_insert_le ({b, c} : Finset (Fin 5)) {{a, c}}
        simp only [Finset.card_singleton] at h2; omega
  exact le_antisymm hle hge

/-- The Petersen graph `petersenGraphFin10` has chromatic number `3`. -/
theorem chromaticNumber_petersenGraphFin10 : petersenGraphFin10.chromaticNumber = 3 := by
  have hcol : petersenGraphFin10.Colorable 3 :=
    ⟨Coloring.mk (fun i ↦ if i.val < 4 then (0 : Fin 3) else if i.val < 7 then 1 else 2)
      fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide⟩
  exact le_antisymm hcol.chromaticNumber_le
    (Walk.three_le_chromaticNumber_of_odd_loop petersenFiveCycle (by decide))

private lemma not_exists_chord_involution_fin10 (c : Fin 10 → Fin 10)
    (hinv : ∀ i, c (c i) = i)
    (hrange : ∀ i, c i = i + 4 ∨ c i = i + 5 ∨ c i = i + 6)
    (hno4 : ∀ i, c (i + 1) ≠ c i + 1 ∧ c (i + 1) ≠ c i - 1) : False := by
  have hinj : Function.Injective c := Function.LeftInverse.injective hinv
  have hex : ∃ a : Fin 10, c a = a + 4 := by
    by_contra hall; push Not at hall
    have hnotall5 : ∃ x : Fin 10, c x ≠ x + 5 := by
      by_contra h5; push Not at h5
      have hbad := (hno4 0).1
      rw [h5 0, show (0 : Fin 10) + 1 = 1 from rfl, h5 1] at hbad; exact hbad (by decide)
    obtain ⟨x, hx5⟩ := hnotall5
    rcases hrange x with h4 | h5 | h6
    · exact hall x h4
    · exact hx5 h5
    · refine hall (x + 6) ?_
      have hcc := hinv x; rw [h6] at hcc; rw [hcc]; fin_omega
  obtain ⟨a, ha⟩ := hex
  have ha1 : c (a + 1) = a + 6 ∨ c (a + 1) = a + 7 := by
    rcases hrange (a + 1) with h4 | h5 | h6
    · exfalso; have := (hno4 a).1; rw [ha, h4] at this; exact this (by fin_omega)
    · exact Or.inl (by rw [h5]; fin_omega)
    · exact Or.inr (by rw [h6]; fin_omega)
  rcases ha1 with h6 | h7
  · have ha2 : c (a + 2) = a + 8 := by
      rcases hrange (a + 2) with h4 | h5 | h6'
      · exfalso; have := hinj (show c (a + 2) = c (a + 1) by rw [h4, h6]; fin_omega); fin_omega
      · exfalso; have := (hno4 (a + 1)).1
        rw [show a + 1 + 1 = a + 2 by fin_omega, h5, h6] at this; exact this (by fin_omega)
      · rw [h6']; fin_omega
    rcases hrange (a + 3) with h4 | h5 | h6'
    · have := (hno4 (a + 2)).2
      rw [show a + 2 + 1 = a + 3 by fin_omega, h4, ha2] at this; exact this (by fin_omega)
    · have := hinj (show c (a + 3) = c (a + 2) by rw [h5, ha2]; fin_omega); fin_omega
    · have := (hno4 (a + 2)).1
      rw [show a + 2 + 1 = a + 3 by fin_omega, h6', ha2] at this; exact this (by fin_omega)
  · rcases hrange (a + 2) with h4 | h5 | h6'
    · have := (hno4 (a + 1)).2
      rw [show a + 1 + 1 = a + 2 by fin_omega, h4, h7] at this; exact this (by fin_omega)
    · have := hinj (show c (a + 2) = c (a + 1) by rw [h5, h7]; fin_omega); fin_omega
    · have := (hno4 (a + 1)).1
      rw [show a + 1 + 1 = a + 2 by fin_omega, h6', h7] at this; exact this (by fin_omega)

/-- The Petersen graph `petersenGraphFin10` is not Hamiltonian. -/
theorem not_isHamiltonian_petersenGraphFin10 : ¬ petersenGraphFin10.IsHamiltonian := by
  classical
  intro hham
  have h10 : cycleGraph 10 ⊑ petersenGraphFin10 := by
    have h := (isHamiltonian_iff_cycleGraph_isContained (by decide)).mp hham
    rwa [Fintype.card_fin] at h
  obtain ⟨f⟩ := h10
  let e : Fin 10 ≃ Fin 10 :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
  have hstep : ∀ i : Fin 10, petersenGraphFin10.Adj (e i) (e (i + 1)) := fun i ↦
    f.toHom.map_rel (by rw [cycleGraph_adj]; right; exact add_sub_cancel_left i 1)
  have hstep' : ∀ i : Fin 10, petersenGraphFin10.Adj (e i) (e (i - 1)) := fun i ↦ by
    simpa [sub_add_cancel] using (hstep (i - 1)).symm
  have hex_uniq : ∀ i : Fin 10,
      ∃! j : Fin 10, petersenGraphFin10.Adj (e i) (e j) ∧ j ≠ i - 1 ∧ j ≠ i + 1 := by
    intro i
    let N := petersenGraphFin10.neighborFinset (e i)
    have hN3 : #N = 3 := isRegularOfDegree_petersenGraphFin10 (e i)
    have hne_pm : e (i + 1) ≠ e (i - 1) := fun h ↦ by have := e.injective h; fin_omega
    have hcard1 : #((N.erase (e (i - 1))).erase (e (i + 1))) = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
            ⟨hne_pm, (mem_neighborFinset _ _ _).mpr (hstep i)⟩),
        Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr (hstep' i)), hN3]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨e.symm w, ?_, fun j ⟨hadj, hjm, hjp⟩ ↦ ?_⟩
    · have hwmem : w ∈ (N.erase (e (i - 1))).erase (e (i + 1)) := by simp [hw]
      rw [Finset.mem_erase, Finset.mem_erase, mem_neighborFinset] at hwmem
      exact ⟨by simpa using hwmem.2.2,
        fun h ↦ hwmem.2.1 (by simp [← h]), fun h ↦ hwmem.1 (by simp [← h])⟩
    · have hjmem : e j ∈ (N.erase (e (i - 1))).erase (e (i + 1)) := by
        rw [Finset.mem_erase, Finset.mem_erase, mem_neighborFinset]
        exact ⟨fun h ↦ hjp (e.injective h), fun h ↦ hjm (e.injective h), hadj⟩
      rw [hw, Finset.mem_singleton] at hjmem; exact e.injective (by simpa using hjmem)
  let c : Fin 10 → Fin 10 := fun i ↦ (hex_uniq i).choose
  have hc_spec : ∀ i, petersenGraphFin10.Adj (e i) (e (c i)) ∧ c i ≠ i - 1 ∧ c i ≠ i + 1 :=
    fun i ↦ (hex_uniq i).choose_spec.1
  have hc_uniq : ∀ i j, petersenGraphFin10.Adj (e i) (e j) → j ≠ i - 1 → j ≠ i + 1 → j = c i :=
    fun i j h1 h2 h3 ↦ (hex_uniq i).choose_spec.2 j ⟨h1, h2, h3⟩
  have hinv : ∀ i, c (c i) = i := fun i ↦ (hc_uniq (c i) i (hc_spec i).1.symm
    (fun h ↦ (hc_spec i).2.2 (by fin_omega)) (fun h ↦ (hc_spec i).2.1 (by fin_omega))).symm
  have hrange : ∀ i, c i = i + 4 ∨ c i = i + 5 ∨ c i = i + 6 := by
    intro i
    have hne : ∀ d ∈ ({0, 1, 2, 3, 7, 8, 9} : Finset (Fin 10)), c i - i ≠ d := by
      intro d hd hEq
      have hci : c i = i + d := eq_add_of_sub_eq' hEq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact petersenGraphFin10.loopless.irrefl (e i) (by simpa [hci] using (hc_spec i).1)
      · exact (hc_spec i).2.2 hci
      · exact petersenGraphFin10_no_triangle (hstep i) (hstep (i + 1))
          (by simpa [hci, add_assoc] using (hc_spec i).1.symm)
      · exact petersenGraphFin10_no_four_cycle
          (a := e i) (b := e (i + 1)) (c := e (i + 2)) (d := e (i + 3))
          (fun h ↦ by have := e.injective h; fin_omega)
          (fun h ↦ by have := e.injective h; fin_omega)
          (hstep i) (by simpa [add_assoc] using hstep (i + 1))
          (by simpa [add_assoc] using hstep (i + 2)) (by simpa [hci] using (hc_spec i).1.symm)
      · exact petersenGraphFin10_no_four_cycle
          (a := e (i + 7)) (b := e (i + 8)) (c := e (i + 9)) (d := e i)
          (fun h ↦ by have := e.injective h; fin_omega)
          (fun h ↦ by have := e.injective h; fin_omega)
          (by simpa [add_assoc] using hstep (i + 7)) (by simpa [add_assoc] using hstep (i + 8))
          (by simpa [add_assoc] using hstep (i + 9)) (by simpa [hci] using (hc_spec i).1)
      · exact petersenGraphFin10_no_triangle
          (by simpa [add_assoc] using hstep (i + 8)) (by simpa [add_assoc] using hstep (i + 9))
          (by simpa [hci] using (hc_spec i).1)
      · exact (hc_spec i).2.1 (by fin_omega)
    have hsplit : ∀ x : Fin 10,
        x = 4 ∨ x = 5 ∨ x = 6 ∨ x ∈ ({0, 1, 2, 3, 7, 8, 9} : Finset (Fin 10)) := by decide
    rcases hsplit (c i - i) with h4 | h5 | h6 | hbad
    · exact Or.inl (eq_add_of_sub_eq' h4)
    · exact Or.inr (Or.inl (eq_add_of_sub_eq' h5))
    · exact Or.inr (Or.inr (eq_add_of_sub_eq' h6))
    · exact (hne _ hbad rfl).elim
  have hno4 : ∀ i, c (i + 1) ≠ c i + 1 ∧ c (i + 1) ≠ c i - 1 := by
    intro i
    have hne_ic : i ≠ c i + 1 ∧ i + 1 ≠ c i ∧ i ≠ c i - 1 := by
      rcases hrange i with h | h | h <;> exact ⟨by fin_omega, by fin_omega, by fin_omega⟩
    exact ⟨fun h1 ↦ petersenGraphFin10_no_four_cycle
        (fun h ↦ hne_ic.1 (e.injective h)) (fun h ↦ hne_ic.2.1 (e.injective h))
        (hstep i) (h1 ▸ (hc_spec (i + 1)).1) (hstep (c i)).symm (hc_spec i).1.symm,
      fun h2 ↦ petersenGraphFin10_no_four_cycle
        (fun h ↦ hne_ic.2.2 (e.injective h)) (fun h ↦ hne_ic.2.1 (e.injective h))
        (hstep i) (h2 ▸ (hc_spec (i + 1)).1) (hstep' (c i)).symm (hc_spec i).1.symm⟩
  exact not_exists_chord_involution_fin10 c hinv hrange hno4

end PetersenGraph

end SimpleGraph.CoreOps
