module

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.Ring

/-!
# Distance-$k$ Extremal Numbers, Double Brooms, and the Tyomkyn–Uzzell Conjecture

This module develops distance-$k$ extremal graph theory for finite simple graphs on top of
`SimpleGraph.distGraph` (`PaperLib.Combinatorics.SimpleGraph.DistanceRegular`),
`SimpleGraph.extremalNumber`, `SimpleGraph.IsExtremal`, and `SimpleGraph.CliqueFree`, following
Bollobás–Tyomkyn (2012) and Tyomkyn–Uzzell (2013):

1. **Distance-$k$ extremal numbers and extremal graphs (`SimpleGraph.distExtremalNumber`,
   `SimpleGraph.IsDistExtremal`)**: the maximum number of edges in the distance-$k$ graph
   `G.distGraph k` of an `n`-vertex simple graph `G` such that `G.distGraph k` is `H`-free,
   recovering `SimpleGraph.extremalNumber` at `k = 1`, vanishing at `k = 0`, and enjoying full
   upper/lower-bound, congruence, monotonicity, clique-free specialization, and isomorphism
   invariance APIs.
2. **Double brooms (`SimpleGraph.doubleBroom`, `SimpleGraph.balancedDoubleBroom`)**: the tree
   $D(k; a, b)$ formed by a central path on $k - 1$ vertices with $a$ leaves attached at one end
   and $b$ leaves at the other. For every $k \ge 3$, its distance-$k$ graph is the complete
   bipartite graph $K_{a, b}$ together with $k - 1$ isolated vertices, giving a triangle-free
   distance-$k$ graph with $a b$ edges and, for `balancedDoubleBroom k n` ($n \ge k - 1$),
   $\lfloor (n - k + 1)^2 / 4 \rfloor$ edges.
3. **The Tyomkyn–Uzzell double-broom conjecture (`SimpleGraph.TyomkynUzzellDoubleBroomConjecture`)**
   and concrete sanity-check and sharpness witnesses.

## Main declarations

- `SimpleGraph.distGraph_bot`, `SimpleGraph.distExtremalNumber`,
  `SimpleGraph.distExtremalNumber_def`, `SimpleGraph.distExtremalNumber_one`,
  `SimpleGraph.distExtremalNumber_zero`, `SimpleGraph.distExtremalNumber_of_fintypeCard_eq`,
  `SimpleGraph.card_edgeFinset_distGraph_le_distExtremalNumber`,
  `SimpleGraph.distExtremalNumber_le_iff`, `SimpleGraph.lt_distExtremalNumber_iff`,
  `SimpleGraph.le_distExtremalNumber_of_exists`, `SimpleGraph.distExtremalNumber_eq_iff`,
  `SimpleGraph.IsContained.distExtremalNumber_le`, `SimpleGraph.distExtremalNumber_congr`,
  `SimpleGraph.distExtremalNumber_congr_right`, `SimpleGraph.distExtremalNumber_top_fin_le_iff`,
  `SimpleGraph.distExtremalNumber_top_fin_eq_iff`
- `SimpleGraph.IsDistExtremal`, `SimpleGraph.isDistExtremal_def`, `SimpleGraph.isDistExtremal_iff`,
  `SimpleGraph.IsDistExtremal.free`, `SimpleGraph.IsDistExtremal.card_edgeFinset_eq`,
  `SimpleGraph.IsDistExtremal.le_card_edgeFinset`, `SimpleGraph.Iso.isDistExtremal_iff`,
  `SimpleGraph.isDistExtremal_one_iff_isExtremal`
- `SimpleGraph.doubleBroom`, `SimpleGraph.doubleBroom_def`, `SimpleGraph.doubleBroom_adj`,
  `SimpleGraph.card_doubleBroom`, `SimpleGraph.distGraph_doubleBroom_adj`,
  `SimpleGraph.distGraph_three_doubleBroom_adj`, `SimpleGraph.distGraph_doubleBroom_cliqueFree`,
  `SimpleGraph.distGraph_three_doubleBroom_cliqueFree`,
  `SimpleGraph.card_edgeFinset_distGraph_doubleBroom`,
  `SimpleGraph.card_edgeFinset_distGraph_three_doubleBroom`,
  `SimpleGraph.isIsolated_distGraph_doubleBroom_iff`,
  `SimpleGraph.card_isolated_distGraph_doubleBroom`,
  `SimpleGraph.card_isolated_distGraph_three_doubleBroom`,
  `SimpleGraph.card_degree_zero_distGraph_three_doubleBroom`,
  `SimpleGraph.balancedDoubleBroom`, `SimpleGraph.balancedDoubleBroom_def`,
  `SimpleGraph.card_balancedDoubleBroom`, `SimpleGraph.distGraph_balancedDoubleBroom_cliqueFree`,
  `SimpleGraph.card_edgeFinset_distGraph_balancedDoubleBroom`,
  `SimpleGraph.card_edgeFinset_distGraph_three_balancedDoubleBroom`,
  `SimpleGraph.sq_div_four_le_distExtremalNumber_top_fin_three`
- `SimpleGraph.TyomkynUzzellDoubleBroomConjecture`,
  `SimpleGraph.tyomkynUzzellDoubleBroomConjecture_def`,
  `SimpleGraph.TyomkynUzzellDoubleBroomConjecture.apply`,
  `SimpleGraph.TyomkynUzzellDoubleBroomConjecture.distExtremalNumber_eq`,
  `SimpleGraph.distExtremalNumber_one_top_fin_three`,
  `SimpleGraph.distExtremalNumber_one_four_top_fin_three`,
  `SimpleGraph.card_edgeFinset_distGraph_three_doubleBroom_two_three`,
  `SimpleGraph.not_cliqueFree_distGraph_two_doubleBroom_three_zero`

## References

* Zhen He, Nika Salia, Casey Tompkins, Xiutao Zhu, *Turán-Type Extremal Results for Distance-$k$
  Graphs*, arXiv:2604.28060 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Distance-$k$ Extremal Numbers and Distance-Extremal Graphs -/

section DistExtremalNumber

variable {V V' W : Type*}

/-- Every distance-$k$ graph of the edgeless graph `⊥` is again `⊥`. -/
@[simp]
theorem distGraph_bot (k : ℕ) : (⊥ : SimpleGraph V).distGraph k = ⊥ := by
  ext u v
  simp only [distGraph_adj, bot_adj, iff_false, not_and]
  intro hne hed
  have hreach : (⊥ : SimpleGraph V).Reachable u v :=
    reachable_of_edist_ne_top (by rw [hed]; exact ENat.natCast_ne_top k)
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact hne rfl
  | cons hadj _ => exact hadj

/-- The distance-$k$ extremal number $\mathrm{ex}_k(n, H)$ (Bollobás–Tyomkyn 2012): the maximum
number of edges in `G.distGraph k` over all `n`-vertex simple graphs `G` whose distance-$k$ graph
is `H`-free. Defaults to `0` if no `n`-vertex graph has an `H`-free distance-$k$ graph. -/
noncomputable def distExtremalNumber (k n : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ :=
  sSup { m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel (G.distGraph k).Adj),
    H.Free (G.distGraph k) ∧ #(G.distGraph k).edgeFinset = m }

/-- Definitional expansion of `SimpleGraph.distExtremalNumber`. -/
theorem distExtremalNumber_def (k n : ℕ) (H : SimpleGraph W) :
    distExtremalNumber k n H =
      sSup { m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel (G.distGraph k).Adj),
        H.Free (G.distGraph k) ∧ #(G.distGraph k).edgeFinset = m } := rfl

private lemma bddAbove_distExtremalSet [Fintype V] (k : ℕ) (H : SimpleGraph W) :
    BddAbove { m : ℕ | ∃ (G : SimpleGraph V) (_ : DecidableRel (G.distGraph k).Adj),
      H.Free (G.distGraph k) ∧ #(G.distGraph k).edgeFinset = m } := by
  refine ⟨Fintype.card (Sym2 V), ?_⟩
  rintro m ⟨G, _, _, rfl⟩
  exact Finset.card_le_univ _

/-- Reindexing `distExtremalNumber k n H` over any finite vertex type `V` of cardinality `n`. -/
theorem distExtremalNumber_of_fintypeCard_eq {k n : ℕ} [Fintype V] {H : SimpleGraph W}
    (hc : Fintype.card V = n) :
    distExtremalNumber k n H =
      sSup { m : ℕ | ∃ (G : SimpleGraph V) (_ : DecidableRel (G.distGraph k).Adj),
        H.Free (G.distGraph k) ∧ #(G.distGraph k).edgeFinset = m } := by
  classical
  let e := Fintype.equivFinOfCardEq hc
  rw [distExtremalNumber_def]
  congr 1
  ext m
  constructor
  · rintro ⟨G, _, hfree, rfl⟩
    let iso := (Iso.map e.symm G).distGraph k
    refine ⟨G.map e.symm, inferInstance, (free_congr .refl iso).mp hfree, ?_⟩
    convert (Iso.card_edgeFinset_eq iso).symm
  · rintro ⟨G, _, hfree, rfl⟩
    let iso := (Iso.map e G).distGraph k
    refine ⟨G.map e, inferInstance, (free_congr .refl iso).mp hfree, ?_⟩
    convert (Iso.card_edgeFinset_eq iso).symm

/-- If `G.distGraph k` is `H`-free, then it has at most
`distExtremalNumber k (Fintype.card V) H` edges. -/
theorem card_edgeFinset_distGraph_le_distExtremalNumber {k : ℕ} [Fintype V]
    {G : SimpleGraph V} [DecidableRel (G.distGraph k).Adj] {H : SimpleGraph W}
    (h : H.Free (G.distGraph k)) :
    #(G.distGraph k).edgeFinset ≤ distExtremalNumber k (Fintype.card V) H := by
  rw [distExtremalNumber_of_fintypeCard_eq rfl]
  exact le_csSup (bddAbove_distExtremalSet k H) ⟨G, inferInstance, h, rfl⟩

/-- Upper-bound characterization of `distExtremalNumber k (Fintype.card V) H`. -/
theorem distExtremalNumber_le_iff {k : ℕ} [Fintype V] (H : SimpleGraph W) (m : ℕ) :
    distExtremalNumber k (Fintype.card V) H ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel (G.distGraph k).Adj],
        H.Free (G.distGraph k) → #(G.distGraph k).edgeFinset ≤ m := by
  rw [distExtremalNumber_of_fintypeCard_eq rfl]
  constructor
  · intro h G _ hfree
    exact (le_csSup (bddAbove_distExtremalSet k H) ⟨G, inferInstance, hfree, rfl⟩).trans h
  · intro h
    refine csSup_le' ?_
    rintro _ ⟨G, _, hfree, rfl⟩
    exact h hfree

/-- At distance `k = 1`, `distExtremalNumber` coincides with `SimpleGraph.extremalNumber`. -/
@[simp]
theorem distExtremalNumber_one (n : ℕ) (H : SimpleGraph W) :
    distExtremalNumber 1 n H = extremalNumber n H := by
  classical
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, distExtremalNumber_le_iff]
    intro G _ hfree
    have hfree' : H.Free G := by rwa [distGraph_one] at hfree
    have hcard : #(G.distGraph 1).edgeFinset = #G.edgeFinset := by
      congr 1; ext e; simp [distGraph_one]
    rw [hcard]
    exact card_edgeFinset_le_extremalNumber hfree'
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hfree
    have hfree' : H.Free (G.distGraph 1) := by rwa [distGraph_one]
    have hcard : #(G.distGraph 1).edgeFinset = #G.edgeFinset := by
      congr 1; ext e; simp [distGraph_one]
    rw [← hcard]
    exact card_edgeFinset_distGraph_le_distExtremalNumber hfree'

/-- At distance `k = 0`, every distance-$0$ graph is edgeless, so `distExtremalNumber 0 n H = 0`. -/
@[simp]
theorem distExtremalNumber_zero (n : ℕ) (H : SimpleGraph W) :
    distExtremalNumber 0 n H = 0 := by
  rw [distExtremalNumber_def]
  refine Nat.eq_zero_of_le_zero (csSup_le' ?_)
  rintro _ ⟨G, _, _, rfl⟩
  simp

/-- Strict lower-bound characterization of `distExtremalNumber k (Fintype.card V) H`. -/
theorem lt_distExtremalNumber_iff {k : ℕ} [Fintype V] (H : SimpleGraph W) (m : ℕ) :
    m < distExtremalNumber k (Fintype.card V) H ↔
      ∃ G : SimpleGraph V, ∃ _ : DecidableRel (G.distGraph k).Adj,
        H.Free (G.distGraph k) ∧ m < #(G.distGraph k).edgeFinset := by
  rw [distExtremalNumber_of_fintypeCard_eq rfl]
  set S : Set ℕ := { a : ℕ | ∃ (G : SimpleGraph V) (_ : DecidableRel (G.distGraph k).Adj),
    H.Free (G.distGraph k) ∧ #(G.distGraph k).edgeFinset = a }
  have hbdd : BddAbove S := bddAbove_distExtremalSet k H
  constructor
  · intro hlt
    by_cases hne : S.Nonempty
    · obtain ⟨a, ⟨G, inst, hfree, rfl⟩, ha⟩ := (lt_csSup_iff hbdd hne).mp hlt
      exact ⟨G, inst, hfree, ha⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty] at hlt
      exact (Nat.not_lt_zero m hlt).elim
  · rintro ⟨G, inst, hfree, hlt⟩
    exact hlt.trans_le (le_csSup hbdd ⟨G, inst, hfree, rfl⟩)

/-- Witnessing a lower bound `m ≤ distExtremalNumber k n H` from a single `n`-vertex graph `G`
whose distance-$k$ graph is `H`-free and has at least `m` edges. -/
theorem le_distExtremalNumber_of_exists {k n m : ℕ} [Fintype V] {H : SimpleGraph W}
    (G : SimpleGraph V) [DecidableRel (G.distGraph k).Adj] (hc : Fintype.card V = n)
    (hfree : H.Free (G.distGraph k)) (hm : m ≤ #(G.distGraph k).edgeFinset) :
    m ≤ distExtremalNumber k n H :=
  hc ▸ hm.trans (card_edgeFinset_distGraph_le_distExtremalNumber hfree)

/-- Upper- and lower-bound characterization of `distExtremalNumber k (Fintype.card V) H = m`
when `H` has at least one edge (`H ≠ ⊥`). -/
theorem distExtremalNumber_eq_iff {k m : ℕ} [Fintype V] {H : SimpleGraph W} (hH : H ≠ ⊥) :
    distExtremalNumber k (Fintype.card V) H = m ↔
      (∀ ⦃G : SimpleGraph V⦄ [DecidableRel (G.distGraph k).Adj],
        H.Free (G.distGraph k) → #(G.distGraph k).edgeFinset ≤ m) ∧
      (∃ G : SimpleGraph V, ∃ _ : DecidableRel (G.distGraph k).Adj,
        H.Free (G.distGraph k) ∧ m ≤ #(G.distGraph k).edgeFinset) := by
  classical
  refine ⟨fun heq ↦ ⟨(distExtremalNumber_le_iff H m).mp heq.le, ?_⟩, ?_⟩
  · cases m with
    | zero =>
      refine ⟨⊥, inferInstance, ?_, Nat.zero_le _⟩
      rw [distGraph_bot]; exact free_bot hH
    | succ m' =>
      have hlt : m' < distExtremalNumber k (Fintype.card V) H := heq.symm ▸ Nat.lt_succ_self m'
      obtain ⟨G, inst, hfree, hgt⟩ := (lt_distExtremalNumber_iff H m').mp hlt
      exact ⟨G, inst, hfree, hgt⟩
  · rintro ⟨hub, ⟨G, _, hfree, hlb⟩⟩
    exact le_antisymm ((distExtremalNumber_le_iff H m).mpr hub)
      (hlb.trans (card_edgeFinset_distGraph_le_distExtremalNumber hfree))

/-- Monotonicity of `distExtremalNumber` in the forbidden graph under containment `H' ⊑ H`. -/
theorem IsContained.distExtremalNumber_le {k n : ℕ} {W' : Type*} {H : SimpleGraph W}
    {H' : SimpleGraph W'} (h : H' ⊑ H) :
    distExtremalNumber k n H' ≤ distExtremalNumber k n H := by
  rw [← Fintype.card_fin n, distExtremalNumber_le_iff]
  intro G _ hfree
  exact card_edgeFinset_distGraph_le_distExtremalNumber fun hcont ↦ hfree (h.trans hcont)

/-- Congruence of `distExtremalNumber` with respect to parameter equalities and graph
isomorphism of the forbidden graph. -/
@[congr]
theorem distExtremalNumber_congr {k₁ k₂ n₁ n₂ : ℕ} {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hk : k₁ = k₂) (hn : n₁ = n₂) (e : H₁ ≃g H₂) :
    distExtremalNumber k₁ n₁ H₁ = distExtremalNumber k₂ n₂ H₂ := by
  subst hk hn
  exact le_antisymm e.isContained.distExtremalNumber_le e.isContained'.distExtremalNumber_le

/-- Isomorphism invariance of `distExtremalNumber` in the forbidden graph argument. -/
theorem distExtremalNumber_congr_right {k n : ℕ} {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    distExtremalNumber k n H₁ = distExtremalNumber k n H₂ :=
  distExtremalNumber_congr rfl rfl e

/-- Specialization of `distExtremalNumber_le_iff` to forbidding `K_r`, expressed via
`SimpleGraph.CliqueFree`. -/
theorem distExtremalNumber_top_fin_le_iff {k r m : ℕ} [Fintype V] :
    distExtremalNumber k (Fintype.card V) (⊤ : SimpleGraph (Fin r)) ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel (G.distGraph k).Adj],
        (G.distGraph k).CliqueFree r → #(G.distGraph k).edgeFinset ≤ m := by
  rw [distExtremalNumber_le_iff]
  refine forall_congr' fun G ↦ forall_congr' fun _ ↦ ?_
  rw [cliqueFree_iff_free_top_fin]

/-- Specialization of `distExtremalNumber_eq_iff` to forbidding `K_r` (`2 ≤ r`), expressed via
`SimpleGraph.CliqueFree`. -/
theorem distExtremalNumber_top_fin_eq_iff {k r m : ℕ} (hr : 2 ≤ r) [Fintype V] :
    distExtremalNumber k (Fintype.card V) (⊤ : SimpleGraph (Fin r)) = m ↔
      (∀ ⦃G : SimpleGraph V⦄ [DecidableRel (G.distGraph k).Adj],
        (G.distGraph k).CliqueFree r → #(G.distGraph k).edgeFinset ≤ m) ∧
      (∃ G : SimpleGraph V, ∃ _ : DecidableRel (G.distGraph k).Adj,
        (G.distGraph k).CliqueFree r ∧ m ≤ #(G.distGraph k).edgeFinset) := by
  have htop : (⊤ : SimpleGraph (Fin r)) ≠ ⊥ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin r)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    rw [h] at hadj
    exact hadj
  rw [distExtremalNumber_eq_iff htop]
  refine and_congr ?_ ?_
  · refine forall_congr' fun G ↦ forall_congr' fun _ ↦ ?_
    rw [cliqueFree_iff_free_top_fin]
  · refine exists_congr fun G ↦ exists_congr fun _ ↦ ?_
    rw [cliqueFree_iff_free_top_fin]

/-- A finite simple graph `G` is *distance-$k$ `H`-extremal* if `G.distGraph k` is `H`-free and
achieves `distExtremalNumber k (Fintype.card V) H` edges. -/
def IsDistExtremal [Fintype V] (G : SimpleGraph V) (k : ℕ) (H : SimpleGraph W) : Prop :=
  H.Free (G.distGraph k) ∧
    ∀ [DecidableRel (G.distGraph k).Adj],
      #(G.distGraph k).edgeFinset = distExtremalNumber k (Fintype.card V) H

/-- Definitional expansion of `SimpleGraph.IsDistExtremal`. -/
theorem isDistExtremal_def [Fintype V] (G : SimpleGraph V) (k : ℕ) (H : SimpleGraph W) :
    G.IsDistExtremal k H =
      (H.Free (G.distGraph k) ∧
        ∀ [DecidableRel (G.distGraph k).Adj],
          #(G.distGraph k).edgeFinset = distExtremalNumber k (Fintype.card V) H) := rfl

/-- Characterization of `SimpleGraph.IsDistExtremal` for any `DecidableRel` instance on
`(G.distGraph k).Adj`. -/
theorem isDistExtremal_iff [Fintype V] {G : SimpleGraph V} {k : ℕ}
    [DecidableRel (G.distGraph k).Adj] {H : SimpleGraph W} :
    G.IsDistExtremal k H ↔
      H.Free (G.distGraph k) ∧
        #(G.distGraph k).edgeFinset = distExtremalNumber k (Fintype.card V) H := by
  rw [isDistExtremal_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h, fun h _ ↦ ?_⟩
  convert h

/-- Every distance-$k$ `H`-extremal graph has an `H`-free distance-$k$ graph. -/
theorem IsDistExtremal.free [Fintype V] {G : SimpleGraph V} {k : ℕ} {H : SimpleGraph W}
    (h : G.IsDistExtremal k H) : H.Free (G.distGraph k) := h.1

/-- The distance-$k$ graph of a distance-$k$ `H`-extremal graph attains
`distExtremalNumber k (Fintype.card V) H` edges. -/
theorem IsDistExtremal.card_edgeFinset_eq [Fintype V] {G : SimpleGraph V} {k : ℕ}
    [DecidableRel (G.distGraph k).Adj] {H : SimpleGraph W} (h : G.IsDistExtremal k H) :
    #(G.distGraph k).edgeFinset = distExtremalNumber k (Fintype.card V) H :=
  h.2

/-- Maximality property of a distance-$k$ `H`-extremal graph among all graphs on `V` whose
distance-$k$ graph is `H`-free. -/
theorem IsDistExtremal.le_card_edgeFinset [Fintype V] {G G' : SimpleGraph V} {k : ℕ}
    [DecidableRel (G.distGraph k).Adj] [DecidableRel (G'.distGraph k).Adj] {H : SimpleGraph W}
    (hG : G.IsDistExtremal k H) (hG' : H.Free (G'.distGraph k)) :
    #(G'.distGraph k).edgeFinset ≤ #(G.distGraph k).edgeFinset :=
  hG.card_edgeFinset_eq ▸ card_edgeFinset_distGraph_le_distExtremalNumber hG'

/-- Graph isomorphisms preserve `SimpleGraph.IsDistExtremal`. -/
theorem Iso.isDistExtremal_iff [Fintype V] [Fintype V'] {G : SimpleGraph V}
    {G' : SimpleGraph V'} (φ : G ≃g G') {k : ℕ} {H : SimpleGraph W} :
    G.IsDistExtremal k H ↔ G'.IsDistExtremal k H := by
  classical
  rw [SimpleGraph.isDistExtremal_iff, SimpleGraph.isDistExtremal_iff, Fintype.card_congr φ.toEquiv,
    Iso.card_edgeFinset_eq (φ.distGraph k)]
  exact and_congr_left fun _ ↦ free_congr .refl (φ.distGraph k)

/-- At distance `k = 1`, `SimpleGraph.IsDistExtremal` coincides with `SimpleGraph.IsExtremal`. -/
theorem isDistExtremal_one_iff_isExtremal [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} :
    G.IsDistExtremal 1 H ↔ G.IsExtremal H.Free := by
  classical
  rw [isDistExtremal_iff, isExtremal_free_iff, distExtremalNumber_one]
  have hcard : #(G.distGraph 1).edgeFinset = #G.edgeFinset := by
    congr 1; ext e; simp [distGraph_one]
  rw [hcard, distGraph_one]

end DistExtremalNumber

/-! ### 2. Double Brooms and Balanced Double Brooms -/

section DoubleBroom

/-- The double broom $D(k; a, b)$ on vertex set `Fin (k - 1) ⊕ Fin a ⊕ Fin b`: a central path
on `k - 1` vertices (`0 — 1 — … — (k - 2)`), with `a` leaves attached to endpoint `0` and `b`
leaves attached to endpoint `k - 2` (for `k ≥ 2`). -/
def doubleBroom (k a b : ℕ) : SimpleGraph (Fin (k - 1) ⊕ Fin a ⊕ Fin b) where
  Adj u v :=
    match u, v with
    | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inl i, .inr (.inl _) => i.val = 0
    | .inr (.inl _), .inl j => j.val = 0
    | .inl i, .inr (.inr _) => i.val + 2 = k
    | .inr (.inr _), .inl j => j.val + 2 = k
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases u with
    | inl i =>
      cases v with
      | inl j => exact h.symm
      | inr w => cases w <;> exact h
    | inr w =>
      cases w <;> cases v with
      | inl j => exact h
      | inr w' => cases w' <;> exact h⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl i => simp only at h; omega
    | inr w => cases w <;> exact h⟩

/-- Definitional expansion of `SimpleGraph.doubleBroom`. -/
theorem doubleBroom_def (k a b : ℕ) :
    doubleBroom k a b =
      { Adj := fun u v ↦
          match u, v with
          | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
          | .inl i, .inr (.inl _) => i.val = 0
          | .inr (.inl _), .inl j => j.val = 0
          | .inl i, .inr (.inr _) => i.val + 2 = k
          | .inr (.inr _), .inl j => j.val + 2 = k
          | _, _ => False
        symm := (doubleBroom k a b).symm
        loopless := (doubleBroom k a b).loopless } := rfl

/-- Adjacency characterization for `SimpleGraph.doubleBroom`. -/
@[simp, grind =]
theorem doubleBroom_adj {k a b : ℕ} {u v : Fin (k - 1) ⊕ Fin a ⊕ Fin b} :
    (doubleBroom k a b).Adj u v ↔
      match u, v with
      | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
      | .inl i, .inr (.inl _) => i.val = 0
      | .inr (.inl _), .inl j => j.val = 0
      | .inl i, .inr (.inr _) => i.val + 2 = k
      | .inr (.inr _), .inl j => j.val + 2 = k
      | _, _ => False := Iff.rfl

/-- Number of vertices of the double broom `doubleBroom k a b`. -/
theorem card_doubleBroom (k a b : ℕ) :
    Fintype.card (Fin (k - 1) ⊕ Fin a ⊕ Fin b) = (k - 1) + a + b := by
  simp [add_assoc]

private def doubleBroomHeight {k a b : ℕ} : Fin (k - 1) ⊕ Fin a ⊕ Fin b → ℕ
  | .inr (.inl _) => 0
  | .inl i => i.val + 1
  | .inr (.inr _) => k

private lemma doubleBroomHeight_adj {k a b : ℕ} (hk : 3 ≤ k)
    {u v : Fin (k - 1) ⊕ Fin a ⊕ Fin b} (h : (doubleBroom k a b).Adj u v) :
    doubleBroomHeight u ≤ doubleBroomHeight v + 1 ∧
      doubleBroomHeight v ≤ doubleBroomHeight u + 1 := by
  rcases u with i | x | y <;> rcases v with j | x' | y' <;>
    simp only [doubleBroom_adj, doubleBroomHeight] at h ⊢ <;> omega

private lemma doubleBroomHeight_walk {k a b : ℕ} (hk : 3 ≤ k)
    {u v : Fin (k - 1) ⊕ Fin a ⊕ Fin b} (p : (doubleBroom k a b).Walk u v) :
    doubleBroomHeight u ≤ doubleBroomHeight v + p.length ∧
      doubleBroomHeight v ≤ doubleBroomHeight u + p.length := by
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    have hstep := doubleBroomHeight_adj hk hadj
    simp only [Walk.length_cons]
    omega

private lemma edist_doubleBroom_inl_of_add {k a b : ℕ} :
    ∀ d : ℕ, ∀ i j : Fin (k - 1), i.val + d = j.val →
      (doubleBroom k a b).edist (.inl i) (.inl j) ≤ d
  | 0, i, j, h => by
    have hij : i = j := Fin.ext (by omega)
    simp [hij]
  | d + 1, i, j, h => by
    let i' : Fin (k - 1) := ⟨i.val + 1, by omega⟩
    have hadj : (doubleBroom k a b).Adj (.inl i) (.inl i') := by simp [i']
    have h1 : (doubleBroom k a b).edist (.inl i) (.inl i') = 1 :=
      edist_eq_one_iff_adj.mpr hadj
    have ih := edist_doubleBroom_inl_of_add (a := a) (b := b) d i' j (by simp [i']; omega)
    calc (doubleBroom k a b).edist (.inl i) (.inl j)
        ≤ (doubleBroom k a b).edist (.inl i) (.inl i') +
            (doubleBroom k a b).edist (.inl i') (.inl j) := SimpleGraph.edist_triangle
      _ ≤ 1 + (d : ℕ∞) := by rw [h1]; gcongr
      _ = ((d + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

private lemma edist_doubleBroom_inl_inl_lt {k a b : ℕ} (hk : 3 ≤ k) (i j : Fin (k - 1)) :
    (doubleBroom k a b).edist (.inl i) (.inl j) < k := by
  rcases le_total i.val j.val with hij | hji
  · exact lt_of_le_of_lt (edist_doubleBroom_inl_of_add (j.val - i.val) i j (by omega))
      (Nat.cast_lt.mpr (by omega))
  · rw [edist_comm]
    exact lt_of_le_of_lt (edist_doubleBroom_inl_of_add (i.val - j.val) j i (by omega))
      (Nat.cast_lt.mpr (by omega))

private lemma edist_doubleBroom_inl_left_lt {k a b : ℕ} (hk : 3 ≤ k)
    (i : Fin (k - 1)) (x : Fin a) :
    (doubleBroom k a b).edist (.inl i) (.inr (.inl x)) < k := by
  let p0 : Fin (k - 1) := ⟨0, by omega⟩
  have h1 : (doubleBroom k a b).edist (.inl p0) (.inr (.inl x)) = 1 :=
    edist_eq_one_iff_adj.mpr (by simp [p0])
  have hpath : (doubleBroom k a b).edist (.inl i) (.inl p0) ≤ i.val := by
    rw [edist_comm]; exact edist_doubleBroom_inl_of_add i.val p0 i (by simp [p0])
  calc (doubleBroom k a b).edist (.inl i) (.inr (.inl x))
      ≤ (doubleBroom k a b).edist (.inl i) (.inl p0) +
          (doubleBroom k a b).edist (.inl p0) (.inr (.inl x)) := SimpleGraph.edist_triangle
    _ ≤ (i.val : ℕ∞) + 1 := by rw [h1]; gcongr
    _ = ((i.val + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    _ < k := Nat.cast_lt.mpr (by omega)

private lemma edist_doubleBroom_inl_right_lt {k a b : ℕ} (hk : 3 ≤ k)
    (i : Fin (k - 1)) (y : Fin b) :
    (doubleBroom k a b).edist (.inl i) (.inr (.inr y)) < k := by
  let pk : Fin (k - 1) := ⟨k - 2, by omega⟩
  have h1 : (doubleBroom k a b).edist (.inl pk) (.inr (.inr y)) = 1 :=
    edist_eq_one_iff_adj.mpr (by simp [pk]; omega)
  have hpath : (doubleBroom k a b).edist (.inl i) (.inl pk) ≤ ((k - 2 - i.val : ℕ) : ℕ∞) :=
    edist_doubleBroom_inl_of_add (k - 2 - i.val) i pk (by simp [pk]; omega)
  calc (doubleBroom k a b).edist (.inl i) (.inr (.inr y))
      ≤ (doubleBroom k a b).edist (.inl i) (.inl pk) +
          (doubleBroom k a b).edist (.inl pk) (.inr (.inr y)) := SimpleGraph.edist_triangle
    _ ≤ ((k - 2 - i.val : ℕ) : ℕ∞) + 1 := by rw [h1]; gcongr
    _ = ((k - 2 - i.val + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    _ < k := Nat.cast_lt.mpr (by omega)

private lemma edist_doubleBroom_left_right {k a b : ℕ} (hk : 3 ≤ k) (x : Fin a) (y : Fin b) :
    (doubleBroom k a b).edist (.inr (.inl x)) (.inr (.inr y)) = k := by
  let p0 : Fin (k - 1) := ⟨0, by omega⟩
  let pk : Fin (k - 1) := ⟨k - 2, by omega⟩
  have hle : (doubleBroom k a b).edist (.inr (.inl x)) (.inr (.inr y)) ≤ k := by
    have h1 : (doubleBroom k a b).edist (.inr (.inl x)) (.inl p0) = 1 :=
      edist_eq_one_iff_adj.mpr (by simp [p0])
    have h2 : (doubleBroom k a b).edist (.inl p0) (.inl pk) ≤ ((k - 2 : ℕ) : ℕ∞) :=
      edist_doubleBroom_inl_of_add (k - 2) p0 pk (by simp [p0, pk])
    have h3 : (doubleBroom k a b).edist (.inl pk) (.inr (.inr y)) = 1 :=
      edist_eq_one_iff_adj.mpr (by simp [pk]; omega)
    calc (doubleBroom k a b).edist (.inr (.inl x)) (.inr (.inr y))
        ≤ (doubleBroom k a b).edist (.inr (.inl x)) (.inl p0) +
            (doubleBroom k a b).edist (.inl p0) (.inr (.inr y)) := SimpleGraph.edist_triangle
      _ ≤ 1 + ((doubleBroom k a b).edist (.inl p0) (.inl pk) +
            (doubleBroom k a b).edist (.inl pk) (.inr (.inr y))) := by
          rw [h1]; gcongr; exact SimpleGraph.edist_triangle
      _ ≤ 1 + (((k - 2 : ℕ) : ℕ∞) + 1) := by rw [h3]; gcongr
      _ = ((1 + ((k - 2) + 1) : ℕ) : ℕ∞) := by simp
      _ = k := by congr 1; omega
  refine le_antisymm hle ?_
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨p, rfl⟩
  have hw := doubleBroomHeight_walk hk p
  simp only [doubleBroomHeight] at hw
  exact Nat.cast_le.mpr (by omega)

/-- For `3 ≤ k`, the distance-$k$ graph of `doubleBroom k a b` joins precisely the `a` left leaves
to the `b` right leaves (forming $K_{a, b}$ together with $k - 1$ isolated central vertices). -/
theorem distGraph_doubleBroom_adj {k a b : ℕ} (hk : 3 ≤ k)
    {u v : Fin (k - 1) ⊕ Fin a ⊕ Fin b} :
    ((doubleBroom k a b).distGraph k).Adj u v ↔
      match u, v with
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inr (.inl _) => True
      | _, _ => False := by
  simp only [distGraph_adj]
  rcases u with i | x | y <;> rcases v with j | x' | y'
  · simp [(edist_doubleBroom_inl_inl_lt hk i j).ne]
  · simp [(edist_doubleBroom_inl_left_lt hk i x').ne]
  · simp [(edist_doubleBroom_inl_right_lt hk i y').ne]
  · simp [edist_comm, (edist_doubleBroom_inl_left_lt hk j x).ne]
  · let p0 : Fin (k - 1) := ⟨0, by omega⟩
    have hlt : (doubleBroom k a b).edist (.inr (.inl x)) (.inr (.inl x')) < k := by
      have h1 : (doubleBroom k a b).edist (.inr (.inl x)) (.inl p0) = 1 :=
        edist_eq_one_iff_adj.mpr (by simp [p0])
      have h2 : (doubleBroom k a b).edist (.inl p0) (.inr (.inl x')) = 1 :=
        edist_eq_one_iff_adj.mpr (by simp [p0])
      calc (doubleBroom k a b).edist (.inr (.inl x)) (.inr (.inl x'))
          ≤ (doubleBroom k a b).edist (.inr (.inl x)) (.inl p0) +
              (doubleBroom k a b).edist (.inl p0) (.inr (.inl x')) := SimpleGraph.edist_triangle
        _ = 1 + 1 := by rw [h1, h2]
        _ = ((2 : ℕ) : ℕ∞) := by norm_cast
        _ < k := Nat.cast_lt.mpr (by omega)
    simp [hlt.ne]
  · simp [edist_doubleBroom_left_right hk x y']
  · simp [edist_comm, (edist_doubleBroom_inl_right_lt hk j y).ne]
  · simp [edist_comm, edist_doubleBroom_left_right hk x' y]
  · let pk : Fin (k - 1) := ⟨k - 2, by omega⟩
    have hlt : (doubleBroom k a b).edist (.inr (.inr y)) (.inr (.inr y')) < k := by
      have h1 : (doubleBroom k a b).edist (.inr (.inr y)) (.inl pk) = 1 :=
        edist_eq_one_iff_adj.mpr (by simp [pk]; omega)
      have h2 : (doubleBroom k a b).edist (.inl pk) (.inr (.inr y')) = 1 :=
        edist_eq_one_iff_adj.mpr (by simp [pk]; omega)
      calc (doubleBroom k a b).edist (.inr (.inr y)) (.inr (.inr y'))
          ≤ (doubleBroom k a b).edist (.inr (.inr y)) (.inl pk) +
              (doubleBroom k a b).edist (.inl pk) (.inr (.inr y')) := SimpleGraph.edist_triangle
        _ = 1 + 1 := by rw [h1, h2]
        _ = ((2 : ℕ) : ℕ∞) := by norm_cast
        _ < k := Nat.cast_lt.mpr (by omega)
    simp [hlt.ne]

/-- At `k = 3`, `(doubleBroom 3 a b).distGraph 3` is the complete bipartite graph between `Fin a`
and `Fin b` with the two central vertices isolated. -/
theorem distGraph_three_doubleBroom_adj {a b : ℕ} {u v : Fin 2 ⊕ Fin a ⊕ Fin b} :
    ((doubleBroom 3 a b).distGraph 3).Adj u v ↔
      match u, v with
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inr (.inl _) => True
      | _, _ => False := by
  rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;>
    exact distGraph_doubleBroom_adj (k := 3) (by omega)

/-- For `3 ≤ k`, `(doubleBroom k a b).distGraph k` is triangle-free (in fact bipartite). -/
theorem distGraph_doubleBroom_cliqueFree {k a b : ℕ} (hk : 3 ≤ k) :
    ((doubleBroom k a b).distGraph k).CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have h1 : ((doubleBroom k a b).distGraph k).Adj u v := hs.isClique (by simp) (by simp) huv
  have h2 : ((doubleBroom k a b).distGraph k).Adj u w := hs.isClique (by simp) (by simp) huw
  have h3 : ((doubleBroom k a b).distGraph k).Adj v w := hs.isClique (by simp) (by simp) hvw
  rw [distGraph_doubleBroom_adj hk] at h1 h2 h3
  rcases u with _ | _ | _ <;> rcases v with _ | _ | _ <;> rcases w with _ | _ | _ <;>
    simp at h1 h2 h3

/-- At `k = 3`, `(doubleBroom 3 a b).distGraph 3` is triangle-free. -/
theorem distGraph_three_doubleBroom_cliqueFree (a b : ℕ) :
    ((doubleBroom 3 a b).distGraph 3).CliqueFree 3 :=
  distGraph_doubleBroom_cliqueFree (by omega)

/-- For `3 ≤ k`, `(doubleBroom k a b).distGraph k` has exactly `a * b` edges. -/
theorem card_edgeFinset_distGraph_doubleBroom {k a b : ℕ} (hk : 3 ≤ k)
    [DecidableRel ((doubleBroom k a b).distGraph k).Adj] :
    #((doubleBroom k a b).distGraph k).edgeFinset = a * b := by
  have hbij : #(Finset.univ : Finset (Fin a × Fin b)) =
      #((doubleBroom k a b).distGraph k).edgeFinset := by
    refine Finset.card_bij (fun p _ ↦ s(.inr (.inl p.1), .inr (.inr p.2))) ?_ ?_ ?_
    · intro p _
      rw [mem_edgeFinset, mem_edgeSet, distGraph_doubleBroom_adj hk]
      trivial
    · intro p₁ _ p₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj (Sum.inr.inj h1)) (Sum.inr.inj (Sum.inr.inj h2))
      · cases Sum.inr.inj h1
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeFinset, mem_edgeSet, distGraph_doubleBroom_adj hk] at he
        rcases u with _ | x | y <;> rcases v with _ | x' | y'
        · exact False.elim he
        · exact False.elim he
        · exact False.elim he
        · exact False.elim he
        · exact False.elim he
        · exact ⟨(x, y'), Finset.mem_univ _, rfl⟩
        · exact False.elim he
        · exact ⟨(x', y), Finset.mem_univ _, Sym2.eq_swap⟩
        · exact False.elim he
  simpa using hbij.symm

/-- At `k = 3`, `(doubleBroom 3 a b).distGraph 3` has exactly `a * b` edges. -/
theorem card_edgeFinset_distGraph_three_doubleBroom (a b : ℕ)
    [DecidableRel ((doubleBroom 3 a b).distGraph 3).Adj] :
    #((doubleBroom 3 a b).distGraph 3).edgeFinset = a * b :=
  card_edgeFinset_distGraph_doubleBroom (by omega)

/-- For `3 ≤ k` and `1 ≤ a, b`, the isolated vertices of `(doubleBroom k a b).distGraph k` are
precisely the `k - 1` central path vertices. -/
theorem isIsolated_distGraph_doubleBroom_iff {k a b : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {v : Fin (k - 1) ⊕ Fin a ⊕ Fin b} :
    ((doubleBroom k a b).distGraph k).IsIsolated v ↔ v.isLeft := by
  rcases v with i | x | y
  · simp only [IsIsolated, Sum.isLeft_inl, iff_true]
    intro w hadj
    rw [distGraph_doubleBroom_adj hk] at hadj
    rcases w with _ | _ | _ <;> exact hadj
  · simp only [IsIsolated, Sum.isLeft_inr, Bool.false_eq_true, iff_false]
    intro hiso
    exact hiso (.inr (.inr ⟨0, by omega⟩)) ((distGraph_doubleBroom_adj hk).mpr trivial)
  · simp only [IsIsolated, Sum.isLeft_inr, Bool.false_eq_true, iff_false]
    intro hiso
    exact hiso (.inr (.inl ⟨0, by omega⟩)) ((distGraph_doubleBroom_adj hk).mpr trivial)

/-- For `3 ≤ k` and `1 ≤ a, b`, `(doubleBroom k a b).distGraph k` has exactly `k - 1` isolated
vertices. -/
theorem card_isolated_distGraph_doubleBroom {k a b : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    [DecidablePred ((doubleBroom k a b).distGraph k).IsIsolated] :
    #(Finset.univ.filter ((doubleBroom k a b).distGraph k).IsIsolated) = k - 1 := by
  have hbij : #(Finset.univ : Finset (Fin (k - 1))) =
      #(Finset.univ.filter ((doubleBroom k a b).distGraph k).IsIsolated) := by
    refine Finset.card_bij (fun i _ ↦ Sum.inl i) ?_ ?_ ?_
    · intro i _
      simp [isIsolated_distGraph_doubleBroom_iff hk ha hb]
    · intro i _ j _ h
      exact Sum.inl.inj h
    · intro v hv
      simp only [mem_filter, mem_univ, true_and,
        isIsolated_distGraph_doubleBroom_iff hk ha hb] at hv
      rcases v with i | _ | _
      · exact ⟨i, Finset.mem_univ _, rfl⟩
      · simp at hv
      · simp at hv
  simpa using hbij.symm

/-- At `k = 3` with `1 ≤ a, b`, `(doubleBroom 3 a b).distGraph 3` has exactly `2` isolated
vertices. -/
theorem card_isolated_distGraph_three_doubleBroom {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    [DecidablePred ((doubleBroom 3 a b).distGraph 3).IsIsolated] :
    #(Finset.univ.filter ((doubleBroom 3 a b).distGraph 3).IsIsolated) = 2 :=
  card_isolated_distGraph_doubleBroom (by omega) ha hb

/-- At `k = 3` with `1 ≤ a, b`, `(doubleBroom 3 a b).distGraph 3` has exactly `2` vertices of
degree `0`. -/
theorem card_degree_zero_distGraph_three_doubleBroom {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    [DecidableRel ((doubleBroom 3 a b).distGraph 3).Adj] :
    #(Finset.univ.filter fun v ↦ ((doubleBroom 3 a b).distGraph 3).degree v = 0) = 2 := by
  classical
  have hfilt : (Finset.univ.filter fun v ↦ ((doubleBroom 3 a b).distGraph 3).degree v = 0) =
      Finset.univ.filter ((doubleBroom 3 a b).distGraph 3).IsIsolated := by
    ext v
    simp [degree_eq_zero]
  rw [hfilt]
  exact card_isolated_distGraph_three_doubleBroom ha hb

/-- The balanced double broom on `n` vertices (when `k - 1 ≤ n`): `doubleBroom k a b` with
$a = \lfloor (n - (k - 1)) / 2 \rfloor$ and $b = \lceil (n - (k - 1)) / 2 \rceil$. -/
def balancedDoubleBroom (k n : ℕ) :
    SimpleGraph (Fin (k - 1) ⊕ Fin ((n - (k - 1)) / 2) ⊕ Fin ((n - (k - 1) + 1) / 2)) :=
  doubleBroom k ((n - (k - 1)) / 2) ((n - (k - 1) + 1) / 2)

/-- Definitional expansion of `SimpleGraph.balancedDoubleBroom`. -/
theorem balancedDoubleBroom_def (k n : ℕ) :
    balancedDoubleBroom k n =
      doubleBroom k ((n - (k - 1)) / 2) ((n - (k - 1) + 1) / 2) := rfl

/-- When `k - 1 ≤ n`, `balancedDoubleBroom k n` has exactly `n` vertices. -/
theorem card_balancedDoubleBroom {k n : ℕ} (hn : k - 1 ≤ n) :
    Fintype.card (Fin (k - 1) ⊕ Fin ((n - (k - 1)) / 2) ⊕ Fin ((n - (k - 1) + 1) / 2)) = n := by
  rw [card_doubleBroom]
  omega

/-- For `3 ≤ k`, `(balancedDoubleBroom k n).distGraph k` is triangle-free. -/
theorem distGraph_balancedDoubleBroom_cliqueFree {k n : ℕ} (hk : 3 ≤ k) :
    ((balancedDoubleBroom k n).distGraph k).CliqueFree 3 :=
  distGraph_doubleBroom_cliqueFree hk

private lemma half_mul_succ_half (m : ℕ) : (m / 2) * ((m + 1) / 2) = m ^ 2 / 4 := by
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h1 : 2 * q / 2 = q := by omega
    have h2 : (2 * q + 1) / 2 = q := by omega
    have h3 : (2 * q) ^ 2 = 4 * (q * q) := by ring
    rw [h1, h2, h3, Nat.mul_div_right _ (by omega)]
  · have h1 : (2 * q + 1) / 2 = q := by omega
    have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    have h3 : (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 := by ring
    rw [h1, h2, h3]
    omega

/-- For `3 ≤ k`, `(balancedDoubleBroom k n).distGraph k` has `(n - (k - 1)) ^ 2 / 4` edges. -/
theorem card_edgeFinset_distGraph_balancedDoubleBroom {k n : ℕ} (hk : 3 ≤ k)
    [inst : DecidableRel ((balancedDoubleBroom k n).distGraph k).Adj] :
    #((balancedDoubleBroom k n).distGraph k).edgeFinset = (n - (k - 1)) ^ 2 / 4 :=
  (@card_edgeFinset_distGraph_doubleBroom k ((n - (k - 1)) / 2)
    ((n - (k - 1) + 1) / 2) hk inst).trans (half_mul_succ_half (n - (k - 1)))

/-- At `k = 3`, `(balancedDoubleBroom 3 n).distGraph 3` has `(n - 2) ^ 2 / 4` edges. -/
theorem card_edgeFinset_distGraph_three_balancedDoubleBroom (n : ℕ)
    [DecidableRel ((balancedDoubleBroom 3 n).distGraph 3).Adj] :
    #((balancedDoubleBroom 3 n).distGraph 3).edgeFinset = (n - 2) ^ 2 / 4 :=
  card_edgeFinset_distGraph_balancedDoubleBroom (by omega)

/-- Unconditional double-broom lower bound for triangle-free distance-$k$ graphs: for all
`3 ≤ k` and `k - 1 ≤ n`, `(n - (k - 1)) ^ 2 / 4 ≤ distExtremalNumber k n (⊤ : SimpleGraph (Fin 3))`.
-/
theorem sq_div_four_le_distExtremalNumber_top_fin_three {k n : ℕ} (hk : 3 ≤ k) (hn : k - 1 ≤ n) :
    (n - (k - 1)) ^ 2 / 4 ≤ distExtremalNumber k n (⊤ : SimpleGraph (Fin 3)) := by
  classical
  refine le_distExtremalNumber_of_exists (balancedDoubleBroom k n) (card_balancedDoubleBroom hn) ?_
    (card_edgeFinset_distGraph_balancedDoubleBroom hk).ge
  exact cliqueFree_iff_free_top_fin.mp (distGraph_balancedDoubleBroom_cliqueFree hk)

end DoubleBroom

/-! ### 3. The Tyomkyn–Uzzell Conjecture and Concrete Witnesses -/

section TyomkynUzzell

/-- **Tyomkyn–Uzzell double-broom conjecture** (Tyomkyn–Uzzell, *J. Graph Theory*, 2013): for
every $k \ge 3$ and $n \ge k + 1$ with $(k, n) \neq (3, 8)$, every $n$-vertex simple graph $G$
whose distance-$k$ graph $G^{(k)}$ is triangle-free satisfies
$e(G^{(k)}) \le \lfloor (n - k + 1)^2 / 4 \rfloor$, and equality holds only when $G^{(k)}$ is
isomorphic to the distance-$k$ graph of the balanced double broom on $n$ vertices. -/
def TyomkynUzzellDoubleBroomConjecture : Prop :=
  ∀ k n : ℕ, 3 ≤ k → k + 1 ≤ n → (k, n) ≠ (3, 8) →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel (G.distGraph k).Adj],
      (G.distGraph k).CliqueFree 3 →
        #(G.distGraph k).edgeFinset ≤ (n - k + 1) ^ 2 / 4 ∧
          (#(G.distGraph k).edgeFinset = (n - k + 1) ^ 2 / 4 →
            Nonempty (G.distGraph k ≃g (balancedDoubleBroom k n).distGraph k))

/-- Definitional expansion of `SimpleGraph.TyomkynUzzellDoubleBroomConjecture`. -/
theorem tyomkynUzzellDoubleBroomConjecture_def :
    TyomkynUzzellDoubleBroomConjecture =
      (∀ k n : ℕ, 3 ≤ k → k + 1 ≤ n → (k, n) ≠ (3, 8) →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel (G.distGraph k).Adj],
          (G.distGraph k).CliqueFree 3 →
            #(G.distGraph k).edgeFinset ≤ (n - k + 1) ^ 2 / 4 ∧
              (#(G.distGraph k).edgeFinset = (n - k + 1) ^ 2 / 4 →
                Nonempty (G.distGraph k ≃g (balancedDoubleBroom k n).distGraph k))) := rfl

/-- Universe-polymorphic transfer of `SimpleGraph.TyomkynUzzellDoubleBroomConjecture` to any
finite vertex type `V` with any `DecidableRel (G.distGraph k).Adj` instance. -/
theorem TyomkynUzzellDoubleBroomConjecture.apply {V : Type*} [Fintype V]
    (hconj : TyomkynUzzellDoubleBroomConjecture) {k : ℕ} (hk : 3 ≤ k)
    (hn : k + 1 ≤ Fintype.card V) (hne : (k, Fintype.card V) ≠ (3, 8))
    (G : SimpleGraph V) [DecidableRel (G.distGraph k).Adj]
    (hcf : (G.distGraph k).CliqueFree 3) :
    #(G.distGraph k).edgeFinset ≤ (Fintype.card V - k + 1) ^ 2 / 4 ∧
      (#(G.distGraph k).edgeFinset = (Fintype.card V - k + 1) ^ 2 / 4 →
        Nonempty (G.distGraph k ≃g (balancedDoubleBroom k (Fintype.card V)).distGraph k)) := by
  classical
  let e := Fintype.equivFin V
  let iso := (Iso.map e G).distGraph k
  have hcf' : ((G.map e).distGraph k).CliqueFree 3 := by
    rw [cliqueFree_iff_free_top_fin] at hcf ⊢
    exact (free_congr .refl iso).mp hcf
  obtain ⟨hle, heq⟩ := hconj k (Fintype.card V) hk hn hne (G.map e) hcf'
  have hcard : #(G.distGraph k).edgeFinset = #((G.map e).distGraph k).edgeFinset := by
    convert Iso.card_edgeFinset_eq iso
  refine ⟨hcard ▸ hle, fun h ↦ ?_⟩
  obtain ⟨ψ⟩ := heq (hcard.symm.trans h)
  exact ⟨iso.trans ψ⟩

/-- Conditional exact formula for `distExtremalNumber k n (⊤ : SimpleGraph (Fin 3))` under
`SimpleGraph.TyomkynUzzellDoubleBroomConjecture`. -/
theorem TyomkynUzzellDoubleBroomConjecture.distExtremalNumber_eq
    (hconj : TyomkynUzzellDoubleBroomConjecture) {k n : ℕ} (hk : 3 ≤ k) (hn : k + 1 ≤ n)
    (hne : (k, n) ≠ (3, 8)) :
    distExtremalNumber k n (⊤ : SimpleGraph (Fin 3)) = (n - k + 1) ^ 2 / 4 := by
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, distExtremalNumber_top_fin_le_iff]
    intro G _ hcf
    simpa [Fintype.card_fin] using (hconj.apply hk (by simpa using hn)
      (by simpa using hne) G hcf).1
  · have heq : n - (k - 1) = n - k + 1 := by omega
    simpa [heq] using sq_div_four_le_distExtremalNumber_top_fin_three (n := n) hk (by omega)

/-- At distance `k = 1`, Mantel's theorem gives
`distExtremalNumber 1 n (⊤ : SimpleGraph (Fin 3)) = n ^ 2 / 4`. -/
theorem distExtremalNumber_one_top_fin_three (n : ℕ) :
    distExtremalNumber 1 n (⊤ : SimpleGraph (Fin 3)) = n ^ 2 / 4 := by
  rw [distExtremalNumber_one, extremalNumber_top, Fintype.card_fin]
  exact turanNumber_two

/-- Concrete witness: `distExtremalNumber 1 4 (⊤ : SimpleGraph (Fin 3)) = 4`. -/
theorem distExtremalNumber_one_four_top_fin_three :
    distExtremalNumber 1 4 (⊤ : SimpleGraph (Fin 3)) = 4 := by
  rw [distExtremalNumber_one_top_fin_three]
  rfl

/-- Concrete witness: the distance-$3$ graph of `doubleBroom 3 2 3` has `6` edges. -/
theorem card_edgeFinset_distGraph_three_doubleBroom_two_three
    [DecidableRel ((doubleBroom 3 2 3).distGraph 3).Adj] :
    #((doubleBroom 3 2 3).distGraph 3).edgeFinset = 6 := by
  rw [card_edgeFinset_distGraph_three_doubleBroom]

/-- Sharpness witness for `3 ≤ k`: at `k = 2`, `(doubleBroom 2 3 0).distGraph 2` contains a
triangle (the three left leaves form a `3`-clique). -/
theorem not_cliqueFree_distGraph_two_doubleBroom_three_zero :
    ¬ ((doubleBroom 2 3 0).distGraph 2).CliqueFree 3 := by
  intro hcf
  let v0 : Fin 1 ⊕ Fin 3 ⊕ Fin 0 := .inr (.inl 0)
  let v1 : Fin 1 ⊕ Fin 3 ⊕ Fin 0 := .inr (.inl 1)
  let v2 : Fin 1 ⊕ Fin 3 ⊕ Fin 0 := .inr (.inl 2)
  let s : Finset (Fin 1 ⊕ Fin 3 ⊕ Fin 0) := {v0, v1, v2}
  have hcard : #s = 3 := by decide
  have hadj_leaf : ∀ x y : Fin 3, x ≠ y →
      ((doubleBroom 2 3 0).distGraph 2).Adj (.inr (.inl x)) (.inr (.inl y)) := by
    intro x y hxy
    refine ⟨by simpa using hxy, ?_⟩
    rw [show ((2 : ℕ) : ℕ∞) = 2 from rfl, edist_eq_two_iff]
    refine ⟨by simpa using hxy, by simp, ⟨.inl 0, ?_⟩⟩
    rw [mem_commonNeighbors]
    simp
  have hclq : ((doubleBroom 2 3 0).distGraph 2).IsClique (s : Set _) := by
    intro u hu v hv huv
    simp only [s, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact hadj_leaf 0 1 (by decide)
    · exact hadj_leaf 0 2 (by decide)
    · exact hadj_leaf 1 0 (by decide)
    · exact (huv rfl).elim
    · exact hadj_leaf 1 2 (by decide)
    · exact hadj_leaf 2 0 (by decide)
    · exact hadj_leaf 2 1 (by decide)
    · exact (huv rfl).elim
  exact hcf s ⟨hclq, hcard⟩

end TyomkynUzzell

end SimpleGraph
