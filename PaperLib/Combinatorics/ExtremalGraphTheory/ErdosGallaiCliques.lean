module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Erdős–Gallai Path Theorem and Clique Bounds for Long-Cycle- and Path-Free Graphs

This module develops extremal edge and clique bounds for simple graphs forbidding long paths or
long cycles: the Erdős–Gallai path theorem, a vertex-peeling clique-counting bound for graphs
without long cycles, and the Kopylov disintegration bound for connected path-free graphs together
with its large-order asymptotic corollary.

## Main declarations

* `SimpleGraph.IsPathGraphFree`, `SimpleGraph.isPathGraphFree_def`,
  `SimpleGraph.isPathGraphFree_iff_not_exists_isPath_length_eq`,
  `SimpleGraph.IsPathGraphFree.mono`, `SimpleGraph.IsPathGraphFree.induce`,
  `SimpleGraph.IsPathGraphFree.of_le`: graphs containing no path of length `k`.
* `SimpleGraph.IsLongCycleFree`, `SimpleGraph.isLongCycleFree_def`,
  `SimpleGraph.IsLongCycleFree.mono`, `SimpleGraph.IsLongCycleFree.induce`,
  `SimpleGraph.IsLongCycleFree.of_le`, `SimpleGraph.IsPathGraphFree.isLongCycleFree`:
  graphs containing no cycle of length at least `m`.
* `SimpleGraph.cliqueFinsetOn`, `SimpleGraph.cliqueFinsetOn_def`,
  `SimpleGraph.mem_cliqueFinsetOn_iff`, `SimpleGraph.card_cliqueFinsetOn_le`,
  `SimpleGraph.cliqueFinsetOn_univ`, `SimpleGraph.card_cliqueFinsetOn_univ`,
  `SimpleGraph.card_cliqueFinset_induce_eq_card_cliqueFinsetOn`: `s`-cliques supported on a
  vertex finset `S`.
* `SimpleGraph.ConnectedComponent.mem_supp_of_mem_walk_support`,
  `SimpleGraph.card_cliqueFinset_eq_sum_connectedComponent`: connected-component additivity of
  `s`-cliques (`1 ≤ s`).
* `SimpleGraph.Walk.IsCycle.exists_isPath_from_mem_support`: cycle-to-path rotation lemma.
* `SimpleGraph.IsPathGraphFree.two_mul_card_edgeFinset_le`,
  `SimpleGraph.IsPathGraphFree.card_edgeFinset_le`: the Erdős–Gallai path theorem.
* `SimpleGraph.IsLongCycleFree.degreeOn_start_le_of_longest_isPath`,
  `SimpleGraph.IsLongCycleFree.card_cliqueFinsetOn_le`,
  `SimpleGraph.IsLongCycleFree.card_cliqueFinset_le`,
  `SimpleGraph.IsLongCycleFree.card_cliqueFinset_le_pow_mul_card_div`: vertex-peeling clique
  bounds for long-cycle-free graphs.
* `SimpleGraph.IsPathGraphFree.card_cliqueFinset_le_of_connected`,
  `SimpleGraph.luoCliqueThreshold`, `SimpleGraph.luoCliqueThreshold_def`,
  `SimpleGraph.IsPathGraphFree.card_cliqueFinset_le_of_luoCliqueThreshold_le`: Kopylov
  disintegration clique bound and large-order asymptotic corollary for connected path-free graphs.

## Source correspondence

* `subsec:egt_erdos_gallai_cliques`: module scope
* `def:egt_path_cycle_free`: `SimpleGraph.IsPathGraphFree`, `SimpleGraph.isPathGraphFree_def`,
  `SimpleGraph.isPathGraphFree_iff_not_exists_isPath_length_eq`, `SimpleGraph.IsLongCycleFree`,
  `SimpleGraph.isLongCycleFree_def`, `SimpleGraph.IsPathGraphFree.isLongCycleFree`,
  `SimpleGraph.cliqueFinsetOn`, `SimpleGraph.card_cliqueFinset_eq_sum_connectedComponent`,
  `SimpleGraph.Walk.IsCycle.exists_isPath_from_mem_support`, `SimpleGraph.luoCliqueThreshold`,
  `SimpleGraph.luoCliqueThreshold_def`
* `thm:egt_erdos_gallai_paths`: `SimpleGraph.IsPathGraphFree.two_mul_card_edgeFinset_le`,
  `SimpleGraph.IsPathGraphFree.card_edgeFinset_le`
* `thm:egt_long_cycle_free_cliques`:
  `SimpleGraph.IsLongCycleFree.degreeOn_start_le_of_longest_isPath`,
  `SimpleGraph.IsLongCycleFree.card_cliqueFinsetOn_le`,
  `SimpleGraph.IsLongCycleFree.card_cliqueFinset_le`,
  `SimpleGraph.IsLongCycleFree.card_cliqueFinset_le_pow_mul_card_div`
* `thm:egt_connected_path_free_cliques`:
  `SimpleGraph.IsPathGraphFree.card_cliqueFinset_le_of_connected`,
  `SimpleGraph.IsPathGraphFree.card_cliqueFinset_le_of_luoCliqueThreshold_le`
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Path-free and long-cycle-free graphs -/

section PathAndCycleFree

variable {V : Type*} {G H : SimpleGraph V}

/-- A simple graph `G` is `IsPathGraphFree k` if every path in `G` has length strictly less than
`k` (equivalently, `G` contains no path of length `k`). -/
def IsPathGraphFree (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → p.length < k

/-- Definitional characterization of `SimpleGraph.IsPathGraphFree`. -/
theorem isPathGraphFree_def (G : SimpleGraph V) (k : ℕ) :
    G.IsPathGraphFree k ↔ ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → p.length < k :=
  Iff.rfl

/-- A graph is `IsPathGraphFree k` if and only if it contains no path of length exactly `k`. -/
theorem isPathGraphFree_iff_not_exists_isPath_length_eq (G : SimpleGraph V) (k : ℕ) :
    G.IsPathGraphFree k ↔ ¬ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k := by
  refine ⟨fun h ⟨u, v, p, hp, hlen⟩ ↦ (hlen ▸ h p hp).false, fun h u v p hp ↦ ?_⟩
  by_contra hlt
  have hk : k ≤ p.length := Nat.le_of_not_lt hlt
  exact h ⟨u, p.getVert k, p.take k, hp.take k, by simp [hk]⟩

theorem IsPathGraphFree.mono {k k' : ℕ} (hkk' : k ≤ k') (hG : G.IsPathGraphFree k) :
    G.IsPathGraphFree k' :=
  fun _ _ p hp ↦ (hG p hp).trans_le hkk'

theorem IsPathGraphFree.induce {k : ℕ} (hG : G.IsPathGraphFree k) (s : Set V) :
    (G.induce s).IsPathGraphFree k := fun _ _ p hp ↦ by
  simpa only [Walk.length_map] using
    hG (p.map (Embedding.induce s).toHom) (hp.map Subtype.val_injective)

theorem IsPathGraphFree.of_le {k : ℕ} (hGH : G ≤ H) (hH : H.IsPathGraphFree k) :
    G.IsPathGraphFree k := fun _ _ p hp ↦ by
  simpa only [Walk.length_map] using hH (p.map (Hom.ofLE hGH)) (hp.map Function.injective_id)

/-- A simple graph `G` is `IsLongCycleFree m` if every cycle in `G` has length strictly less than
`m`. -/
def IsLongCycleFree (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.length < m

/-- Definitional characterization of `SimpleGraph.IsLongCycleFree`. -/
theorem isLongCycleFree_def (G : SimpleGraph V) (m : ℕ) :
    G.IsLongCycleFree m ↔ ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.length < m :=
  Iff.rfl

theorem IsLongCycleFree.mono {m m' : ℕ} (hmm' : m ≤ m') (hG : G.IsLongCycleFree m) :
    G.IsLongCycleFree m' :=
  fun _ c hc ↦ (hG c hc).trans_le hmm'

theorem IsLongCycleFree.induce {m : ℕ} (hG : G.IsLongCycleFree m) (s : Set V) :
    (G.induce s).IsLongCycleFree m := fun _ c hc ↦ by
  simpa only [Walk.length_map] using
    hG (c.map (Embedding.induce s).toHom) (hc.map Subtype.val_injective)

theorem IsLongCycleFree.of_le {m : ℕ} (hGH : G ≤ H) (hH : H.IsLongCycleFree m) :
    G.IsLongCycleFree m := fun _ c hc ↦ by
  simpa only [Walk.length_map] using hH (c.map (Hom.ofLE hGH)) (hc.map Function.injective_id)

/-- A graph with no path of length `m - 1` has no cycle of length at least `m`. -/
theorem IsPathGraphFree.isLongCycleFree {m : ℕ} (hG : G.IsPathGraphFree (m - 1)) :
    G.IsLongCycleFree m := by
  intro u c hc
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hlt := hG c.dropLast (Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc).1
  rw [Walk.length_dropLast] at hlt
  omega

/-- The empty graph has no path of positive length `k ≥ 1`. -/
theorem isPathGraphFree_bot {k : ℕ} (hk : 1 ≤ k) : (⊥ : SimpleGraph V).IsPathGraphFree k := by
  intro _ _ p _
  cases p with
  | nil => simp; omega
  | cons hadj _ => exact False.elim hadj

/-- The empty graph has no cycles of any length. -/
theorem isLongCycleFree_bot (m : ℕ) : (⊥ : SimpleGraph V).IsLongCycleFree m := by
  intro _ c hc
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons hadj _ => exact False.elim hadj

/-- Non-vacuity witness on `Fin 4`: the empty graph is `IsPathGraphFree 3` and
`IsLongCycleFree 4`. -/
theorem isPathGraphFree_and_isLongCycleFree_bot_fin_four :
    (⊥ : SimpleGraph (Fin 4)).IsPathGraphFree 3 ∧ (⊥ : SimpleGraph (Fin 4)).IsLongCycleFree 4 :=
  ⟨isPathGraphFree_bot (by omega), isLongCycleFree_bot 4⟩

/-- Non-vacuity witness with edges on `Fin 4`: the star centered at `0` is connected,
`IsPathGraphFree 3`, and `IsLongCycleFree 4`. -/
theorem exists_connected_isPathGraphFree_and_isLongCycleFree_fin_four :
    ∃ G : SimpleGraph (Fin 4),
      G.Connected ∧ G.IsPathGraphFree 3 ∧ G.IsLongCycleFree 4 ∧ G ≠ ⊥ := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun x y ↦ x ≠ y ∧ (x = 0 ∨ y = 0)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hreach0 : ∀ v : Fin 4, G.Reachable 0 v := fun v ↦ by
    by_cases h : v = 0
    · subst h; exact Reachable.rfl
    · exact Adj.reachable (G := G) ⟨Ne.symm h, Or.inl rfl⟩
  have hpf : G.IsPathGraphFree 3 := by
    intro _ _ p hp
    match p with
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) => simp
    | .cons h₁ (.cons h₂ (.cons h₃ q)) =>
      exfalso
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases h₁.2 with rfl | rfl
      · rcases h₂.2 with h0 | rfl
        · exact h₁.1 h0.symm
        · exact hnd.1.2.1 rfl
      · rcases h₃.2 with rfl | rfl
        · exact h₂.1 rfl
        · exact hnd.2.1.2 q.start_mem_support
  refine ⟨G, { preconnected := fun x y ↦ (hreach0 x).symm.trans (hreach0 y), nonempty := ⟨0⟩ },
    hpf, hpf.isLongCycleFree, ?_⟩
  intro hbot
  have h01 : G.Adj 0 1 := ⟨by decide, Or.inl rfl⟩
  rw [hbot] at h01
  exact h01

/-- Non-tautology witness on `Fin 4`: the complete graph contains a path of length `3`. -/
theorem not_isPathGraphFree_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).IsPathGraphFree 3 := by
  intro h
  let p : (⊤ : SimpleGraph (Fin 4)).Walk 0 3 :=
    Walk.cons (v := (1 : Fin 4)) (by decide)
      (Walk.cons (v := (2 : Fin 4)) (by decide) (Walk.cons (v := (3 : Fin 4)) (by decide) .nil))
  exact Nat.not_lt_of_ge (le_refl 3) (h p (Walk.IsPath.mk' (by decide)))

/-- Non-tautology witness on `Fin 4`: the complete graph contains a cycle of length `4`. -/
theorem not_isLongCycleFree_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).IsLongCycleFree 4 := by
  intro h
  let c : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
    Walk.cons (v := (1 : Fin 4)) (by decide)
      (Walk.cons (v := (2 : Fin 4)) (by decide)
        (Walk.cons (v := (3 : Fin 4)) (by decide) (Walk.cons (v := (0 : Fin 4)) (by decide) .nil)))
  have hc : c.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩
  exact Nat.not_lt_of_ge (le_refl 4) (h c hc)

end PathAndCycleFree

/-! ### Subset-restricted cliques, connected components, and cycle-to-path helpers -/

section CliqueOnAndComponents

variable {V : Type*}

private lemma map_subtype_subtype_eq {p : V → Prop} [DecidablePred p] {u : Finset V}
    (hu : ∀ x ∈ u, p x) :
    (u.subtype p).map (Function.Embedding.subtype p) = u := by
  ext x
  simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hu x hx, hx⟩⟩

/-- The finset of `s`-cliques of `G` contained in a vertex finset `S`. -/
def cliqueFinsetOn (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (s : ℕ) : Finset (Finset V) :=
  (S.powersetCard s).filter fun t : Finset V ↦ G.IsClique (t : Set V)

/-- Definitional expansion of `SimpleGraph.cliqueFinsetOn`. -/
theorem cliqueFinsetOn_def (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (s : ℕ) :
    G.cliqueFinsetOn S s = (S.powersetCard s).filter fun t : Finset V ↦ G.IsClique (t : Set V) :=
  rfl

@[simp, grind =]
theorem mem_cliqueFinsetOn_iff (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {S t : Finset V} {s : ℕ} :
    t ∈ G.cliqueFinsetOn S s ↔ t ⊆ S ∧ G.IsNClique s t := by
  simp only [cliqueFinsetOn, mem_filter, mem_powersetCard, isNClique_iff]
  tauto

/-- The number of `s`-cliques contained in `S` is at most `S.card.choose s`. -/
theorem card_cliqueFinsetOn_le (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (s : ℕ) :
    (G.cliqueFinsetOn S s).card ≤ S.card.choose s :=
  (card_filter_le _ _).trans_eq (card_powersetCard s S)

@[simp]
theorem cliqueFinsetOn_univ [Fintype V] (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (s : ℕ) :
    G.cliqueFinsetOn Finset.univ s = G.cliqueFinset s := by
  ext t; simp

/-- On `Finset.univ`, `cliqueFinsetOn` has the same cardinality as `cliqueFinset`. -/
theorem card_cliqueFinsetOn_univ [Fintype V] (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (s : ℕ) :
    (G.cliqueFinsetOn Finset.univ s).card = (G.cliqueFinset s).card :=
  congrArg Finset.card (cliqueFinsetOn_univ G s)

/-- The `s`-cliques of `G.induce (S : Set V)` are in bijection with `G.cliqueFinsetOn S s`. -/
theorem card_cliqueFinset_induce_eq_card_cliqueFinsetOn (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (S : Finset V) (s : ℕ) :
    ((G.induce (S : Set V)).cliqueFinset s).card = (G.cliqueFinsetOn S s).card := by
  refine card_bij (fun t _ ↦ t.map (Function.Embedding.subtype _)) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_
  · intro t ht
    rw [mem_cliqueFinset_iff, isNClique_induce_iff] at ht
    rw [mem_cliqueFinsetOn_iff]
    exact ⟨fun x hx ↦ by rcases mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property, ht⟩
  · intro u hu
    rw [mem_cliqueFinsetOn_iff] at hu
    have hmap := map_subtype_subtype_eq (p := (· ∈ (S : Set V))) (fun x hx ↦ hu.1 hx)
    exact ⟨u.subtype _, by rw [mem_cliqueFinset_iff, isNClique_induce_iff, hmap]; exact hu.2, hmap⟩

/-- Every vertex on a walk starting in a connected component `C` lies in `C.supp`. -/
theorem ConnectedComponent.mem_supp_of_mem_walk_support {G : SimpleGraph V}
    {C : G.ConnectedComponent} {u v w : V} {p : G.Walk u v}
    (hu : u ∈ C.supp) (hw : w ∈ p.support) : w ∈ C.supp := by
  rw [ConnectedComponent.mem_supp_iff] at hu ⊢
  exact (ConnectedComponent.sound (Walk.reachable_of_mem_support p.start_mem_support hw)).symm.trans
    hu

private lemma sum_card_connectedComponent_supp [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ C : G.ConnectedComponent, Fintype C.supp] :
    ∑ C : G.ConnectedComponent, Fintype.card C.supp = Fintype.card V := by
  simpa [Fintype.card_sigma] using (Fintype.card_congr G.verticesEquivSigmaConnectedComponent).symm

/-- Connected-component additivity of `s`-cliques for `1 ≤ s`. -/
theorem card_cliqueFinset_eq_sum_connectedComponent [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    [∀ C : G.ConnectedComponent, Fintype C.supp] {s : ℕ} (hs : 1 ≤ s) :
    (G.cliqueFinset s).card =
      ∑ C : G.ConnectedComponent, ((G.induce C.supp).cliqueFinset s).card := by
  classical
  rw [← Finset.card_sigma]
  refine (card_bij (fun p _ ↦ p.2.map (Function.Embedding.subtype _)) ?_ ?_ ?_).symm
  · rintro ⟨C, t⟩ hCt
    simpa only [mem_sigma, mem_univ, true_and, mem_cliqueFinset_iff, isNClique_induce_iff] using hCt
  · rintro ⟨C₁, t₁⟩ h₁ ⟨C₂, t₂⟩ h₂ heq
    simp only [mem_sigma, mem_univ, true_and, mem_cliqueFinset_iff] at h₁ h₂
    have ht₁_card : t₁.card = s := h₁.card_eq
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < t₁.card)
    have hx₂ : x.val ∈ t₂.map (Function.Embedding.subtype _) := heq ▸ mem_map.mpr ⟨x, hx, rfl⟩
    rcases mem_map.mp hx₂ with ⟨y, _, hyx⟩
    have hC : C₁ = C₂ := ConnectedComponent.eq_of_common_vertex x.property (hyx ▸ y.property)
    subst hC
    exact Sigma.ext rfl (heq_of_eq (Finset.map_injective _ heq))
  · intro u hu
    rw [mem_cliqueFinset_iff] at hu
    have hu_card : u.card = s := hu.card_eq
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < u.card)
    let C : G.ConnectedComponent := G.connectedComponentMk v
    have huC : ∀ w ∈ u, w ∈ C.supp := fun w hw ↦
      if hvw : v = w then hvw ▸ rfl else (C.mem_supp_congr_adj (hu.isClique hv hw hvw)).mp rfl
    have hmap := map_subtype_subtype_eq (p := (· ∈ C.supp)) huC
    refine ⟨⟨C, u.subtype (· ∈ C.supp)⟩, ?_, hmap⟩
    simp only [mem_sigma, mem_univ, true_and, mem_cliqueFinset_iff, isNClique_induce_iff, hmap]
    exact hu

private lemma two_pow_mul_factorial_mul_choose_le (a m : ℕ) :
    2 ^ m * m.factorial * a.choose m ≤ (2 * a) ^ m := by
  calc 2 ^ m * m.factorial * a.choose m
      = 2 ^ m * (m.factorial * a.choose m) := by ring
    _ = 2 ^ m * a.descFactorial m := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2 ^ m * a ^ m := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = (2 * a) ^ m := (Nat.mul_pow _ _ _).symm

/-- Rotating a cycle to any vertex `v` in its support and deleting the closing edge yields a path
from `v` of length `c.length - 1` with the same vertex set as `c`. -/
theorem Walk.IsCycle.exists_isPath_from_mem_support {G : SimpleGraph V} {u v : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hv : v ∈ c.support) :
    ∃ (w : V) (p : G.Walk v w), p.IsPath ∧ p.length = c.length - 1 ∧
      ∀ z, z ∈ p.support ↔ z ∈ c.support := by
  classical
  let c' : G.Walk v v := c.rotate v hv
  have hc' : c'.IsCycle := hc.rotate hv
  refine ⟨c'.penultimate, c'.dropLast,
    (Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc').1,
    by rw [Walk.length_dropLast, Walk.length_rotate], fun z ↦ ?_⟩
  rw [← Walk.mem_support_rotate_iff c v hv]
  have hsupp : c'.support = c'.dropLast.support ++ [v] := by
    rw [Walk.support_dropLast hc'.not_nil, Walk.dropLast_support_concat]
  rw [hsupp, List.mem_append, List.mem_singleton]
  exact ⟨Or.inl, fun h ↦ h.elim id (fun hz ↦ hz ▸ c'.dropLast.start_mem_support)⟩

end CliqueOnAndComponents

/-! ### Longest-path helpers -/

section LongestPathHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Existence of a longest path in `G` supported in a nonempty finset `S`. -/
private lemma exists_longest_isPath_on (G : SimpleGraph V) {S : Finset V} (hS : S.Nonempty) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ (∀ x ∈ p.support, x ∈ S) ∧
      ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → (∀ x ∈ q.support, x ∈ S) →
        q.length ≤ p.length := by
  classical
  let P : ℕ → Prop := fun l ↦
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ (∀ x ∈ p.support, x ∈ S) ∧ p.length = l
  have h0 : P 0 := by
    obtain ⟨v₀, hv₀⟩ := hS
    exact ⟨v₀, v₀, .nil, .nil, fun x hx ↦ by rw [Walk.mem_support_nil_iff.mp hx]; exact hv₀, rfl⟩
  have hle : ∀ l, P l → l ≤ S.card := by
    rintro l ⟨u, v, p, hp, hpS, rfl⟩
    have hcard : p.support.toFinset.card ≤ S.card :=
      card_le_card (fun x hx ↦ hpS x (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hcard
    omega
  obtain ⟨u, v, p, hp, hpS, hlen⟩ := Nat.findGreatest_spec (P := P) (m := 0) (Nat.zero_le _) h0
  refine ⟨u, v, p, hp, hpS, fun a b q hq hqS ↦ ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest (hle q.length ⟨a, b, q, hq, hqS, rfl⟩) ⟨a, b, q, hq, hqS, rfl⟩

/-- Every neighbor of the starting endpoint of a longest path in `S` lies on the path. -/
private lemma mem_support_of_adj_start_of_longest_isPath {S : Finset V} {u v w : V}
    {p : G.Walk u v} (hp : p.IsPath) (hpS : ∀ x ∈ p.support, x ∈ S)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → (∀ x ∈ q.support, x ∈ S) →
      q.length ≤ p.length)
    (hwS : w ∈ S) (hadj : G.Adj u w) : w ∈ p.support := by
  by_contra hw
  have hqS : ∀ x ∈ (Walk.cons hadj.symm p).support, x ∈ S := fun x hx ↦
    (List.mem_cons.mp (Walk.support_cons .. ▸ hx)).elim (fun h ↦ by subst h; exact hwS) (hpS x)
  have hlen := hmax (Walk.cons hadj.symm p) (hp.cons hw) hqS
  rw [Walk.length_cons] at hlen
  omega

/-- Every neighbor of the terminal endpoint of a longest path in `S` lies on the path. -/
private lemma mem_support_of_adj_end_of_longest_isPath {S : Finset V} {u v w : V}
    {p : G.Walk u v} (hp : p.IsPath) (hpS : ∀ x ∈ p.support, x ∈ S)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → (∀ x ∈ q.support, x ∈ S) →
      q.length ≤ p.length)
    (hwS : w ∈ S) (hadj : G.Adj v w) : w ∈ p.support := by
  simpa using mem_support_of_adj_start_of_longest_isPath hp.reverse
    (fun x hx ↦ hpS x (by simpa using hx)) (fun a b q hq hqS ↦ by simpa using hmax q hq hqS)
    hwS hadj

/-- Cross-chord dichotomy for a longest path `p` of length `L ≥ 2` in a finite graph `G`:
either `G` contains a cycle of length `L + 1` with the same vertex set as `p`, or
`G.degree u + G.degree v ≤ L`. -/
private lemma longest_isPath_cycle_or_degree_sum_le [Fintype V] [DecidableRel G.Adj] {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hL : 2 ≤ p.length)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    (∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ c.length = p.length + 1 ∧
      ∀ z, z ∈ c.support ↔ z ∈ p.support) ∨
    G.degree u + G.degree v ≤ p.length := by
  classical
  have hmaxU : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath →
      (∀ x ∈ q.support, x ∈ (univ : Finset V)) → q.length ≤ p.length := fun _ _ q hq _ ↦ hmax q hq
  let A : Finset ℕ := (range p.length).filter fun i ↦ G.Adj u (p.getVert (i + 1))
  let B : Finset ℕ := (range p.length).filter fun i ↦ G.Adj v (p.getVert i)
  have hdegU : G.degree u = A.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_bij (fun i _ ↦ p.getVert (i + 1))
      (fun i hi ↦ (mem_neighborFinset G u _).mpr (mem_filter.mp hi).2)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [mem_filter, mem_range] at hi₁ hi₂
        have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega) ?_).symm
    intro w hw
    rw [mem_neighborFinset] at hw
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp
      (mem_support_of_adj_start_of_longest_isPath hp (fun _ _ ↦ mem_univ _) hmaxU (mem_univ _) hw)
    have hj0 : j ≠ 0 := fun h0 ↦ hw.ne (by simp [h0])
    exact ⟨j - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [show j - 1 + 1 = j by omega]⟩,
      by congr 1; omega⟩
  have hdegV : G.degree v = B.card := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_bij (fun i _ ↦ p.getVert i)
      (fun i hi ↦ (mem_neighborFinset G v _).mpr (mem_filter.mp hi).2)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        simp only [mem_filter, mem_range] at hi₁ hi₂
        exact hp.getVert_injOn (by simp; omega) (by simp; omega) heq) ?_).symm
    intro w hw
    rw [mem_neighborFinset] at hw
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp
      (mem_support_of_adj_end_of_longest_isPath hp (fun _ _ ↦ mem_univ _) hmaxU (mem_univ _) hw)
    have hiL : i ≠ p.length := fun h0 ↦ hw.ne (by simp [h0])
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hw⟩, rfl⟩
  by_cases hdisj : Disjoint A B
  · right
    rw [hdegU, hdegV, ← card_union_of_disjoint hdisj]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
      (card_range p.length)
  · left
    obtain ⟨i, hiA, hiB⟩ := Finset.not_disjoint_iff.mp hdisj
    simp only [A, B, mem_filter, mem_range] at hiA hiB
    obtain ⟨hiL, hadjU⟩ := hiA
    obtain ⟨_, hadjV⟩ := hiB
    let P₁ : G.Walk u (p.getVert i) := p.take i
    let P₂ : G.Walk (p.getVert (i + 1)) v := p.drop (i + 1)
    have hP₁_len : P₁.length = i := by simp [P₁, Nat.min_eq_left hiL.le]
    have hP₁_mem : ∀ z, z ∈ P₁.support ↔ ∃ j ≤ i, p.getVert j = z := fun z ↦ by
      rw [Walk.mem_support_iff_exists_getVert]
      exact ⟨fun ⟨j, h, hj⟩ ↦
          ⟨j, hP₁_len ▸ hj, by rw [← h, Walk.take_getVert, min_eq_right (hP₁_len ▸ hj)]⟩,
        fun ⟨j, hji, h⟩ ↦ ⟨j, by rw [Walk.take_getVert, min_eq_right hji, h], hP₁_len.symm ▸ hji⟩⟩
    have hP₂_mem : ∀ z, z ∈ P₂.support ↔
        ∃ j, i + 1 ≤ j ∧ j ≤ p.length ∧ p.getVert j = z := fun z ↦ by
      rw [Walk.mem_support_iff_exists_getVert]
      exact ⟨fun ⟨j, h, hj⟩ ↦ ⟨i + 1 + j, by omega, by rw [Walk.drop_length] at hj; omega,
          by rw [← h, Walk.drop_getVert]⟩,
        fun ⟨j, hij, hjL, h⟩ ↦ ⟨j - (i + 1),
          by rw [Walk.drop_getVert, show i + 1 + (j - (i + 1)) = j by omega, h],
          by rw [Walk.drop_length]; omega⟩⟩
    have hdisjP : P₁.support.Disjoint P₂.support := fun z hz₁ hz₂ ↦ by
      obtain ⟨j₁, hj₁, rfl⟩ := (hP₁_mem z).mp hz₁
      obtain ⟨j₂, hj₂, hj₂L, heq⟩ := (hP₂_mem _).mp hz₂
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
    have hne_edge : s(u, p.getVert (i + 1)) ≠ s(v, p.getVert i) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨huv, _⟩ | ⟨hui, hvi⟩
      · have : (0 : ℕ) = p.length :=
          hp.getVert_injOn (by simp) (by simp) (by simpa using huv)
        omega
      · have h1 : (0 : ℕ) = i :=
          hp.getVert_injOn (by simp) (by simp; omega) (by simpa using hui)
        have h2 : i + 1 = p.length :=
          hp.getVert_injOn (by simp; omega) (by simp) (by simpa using hvi)
        omega
    let c : G.Walk u u := Walk.cons hadjU (P₂.append (Walk.cons hadjV P₁.reverse))
    refine ⟨u, c, (hp.take i).isCycle_cons_append_cons_reverse (hp.drop (i + 1)) hdisjP
        hadjU hadjV hne_edge, ?_, fun z ↦ ?_⟩
    · simp only [c, P₁, P₂, Walk.length_cons, Walk.length_append, Walk.length_reverse,
        Walk.take_length, Walk.drop_length, Nat.min_eq_left hiL.le]; omega
    · simp only [c, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff,
        Walk.support_reverse, List.mem_reverse]
      rw [hP₁_mem, hP₂_mem, Walk.mem_support_iff_exists_getVert]
      refine ⟨?_, fun ⟨j, hj, hjL⟩ ↦ if hji : j ≤ i then Or.inr (Or.inr (Or.inr ⟨j, hji, hj⟩))
        else Or.inr (Or.inl ⟨j, by omega, hjL, hj⟩)⟩
      rintro (rfl | ⟨j, _, hjL, rfl⟩ | rfl | ⟨j, hji, rfl⟩)
      · exact ⟨0, by simp, Nat.zero_le _⟩
      · exact ⟨j, rfl, hjL⟩
      · exact ⟨p.length, by simp, le_rfl⟩
      · exact ⟨j, rfl, by omega⟩

/-- If a connected graph `G` has a cycle `c` covering the same vertices as a longest path `p`,
then `c` visits every vertex of `G` and `Fintype.card V = p.length + 1`. -/
private lemma card_eq_length_add_one_of_longest_isPath_cycle [Fintype V] (hconn : G.Connected)
    {u v a : V} {p : G.Walk u v} {c : G.Walk a a} (hp : p.IsPath) (hc : c.IsCycle)
    (hlen : c.length = p.length + 1) (hsupp : ∀ z, z ∈ c.support ↔ z ∈ p.support)
    (hmax : ∀ ⦃x y : V⦄ (q : G.Walk x y), q.IsPath → q.length ≤ p.length) :
    Fintype.card V = p.length + 1 := by
  classical
  have hall : ∀ w : V, w ∈ p.support := by
    intro w
    by_contra hw
    have hwc : w ∉ c.support := fun h ↦ hw ((hsupp w).mp h)
    obtain ⟨W⟩ := hconn.preconnected w a
    obtain ⟨b, B, _, _, hbF, hBF, _⟩ :=
      Walk.exists_eq_append_of_exists_mem_support c.support.toFinset W
        ⟨a, W.end_mem_support, List.mem_toFinset.mpr c.start_mem_support⟩
    have hbc : b ∈ c.support := List.mem_toFinset.mp hbF
    have hBne : ¬ B.Nil := fun hnil ↦ hwc (hnil.eq ▸ hbc)
    have hadj : G.Adj B.penultimate b := B.adj_penultimate hBne
    have hxc : B.penultimate ∉ c.support := fun h ↦
      hBF _ (List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support hBne))
        hadj.ne (List.mem_toFinset.mpr h)
    obtain ⟨z, q, hq, hqlen, hqsupp⟩ := hc.exists_isPath_from_mem_support hbc
    have hle := hmax (Walk.cons hadj q) (hq.cons fun h ↦ hxc ((hqsupp _).mp h))
    rw [Walk.length_cons, hqlen, hlen] at hle
    omega
  have hcard : p.support.toFinset = Finset.univ := by ext w; simp [hall w]
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = p.support.toFinset.card := by rw [hcard]
    _ = p.support.length := List.toFinset_card_of_nodup hp.support_nodup
    _ = p.length + 1 := Walk.length_support p

/-- In a connected graph whose longest path has length `L ≤ 1`, we have `Fintype.card V ≤ L + 1`. -/
private lemma card_le_length_add_one_of_length_le_one [Fintype V] (hconn : G.Connected)
    {u v : V} {p : G.Walk u v} (hL : p.length ≤ 1)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    Fintype.card V ≤ p.length + 1 := by
  classical
  have hsub : (Finset.univ : Finset V) ⊆ p.support.toFinset := by
    intro w _
    rw [List.mem_toFinset]
    by_contra hw
    obtain ⟨q, hq⟩ := (hconn.preconnected u w).exists_isPath
    have hqlen : q.length ≤ p.length := hmax q hq
    have hwu : w ≠ u := fun h ↦ hw (h ▸ p.start_mem_support)
    cases p with
    | nil =>
      cases q with
      | nil => exact hwu rfl
      | cons _ _ => simp at hqlen
    | cons hp₁ p' =>
      cases p' with
      | cons _ _ => simp at hL
      | nil =>
        cases q with
        | nil => exact hwu rfl
        | cons hq₁ q' =>
          cases q' with
          | cons _ _ => simp at hqlen
          | nil =>
            have hne : w ≠ v := fun h ↦ hw (by simp [h])
            let r : G.Walk w v := .cons hq₁.symm (.cons hp₁ .nil)
            have hle := hmax r (Walk.IsPath.mk' (by simp [r, hq₁.ne.symm, hp₁.ne, hne]))
            simp [r] at hle
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ p.support.toFinset.card := card_le_card hsub
    _ ≤ p.support.length := List.toFinset_card_le _
    _ = p.length + 1 := Walk.length_support p

end LongestPathHelpers

/-! ### Erdős–Gallai path theorem -/

section ErdosGallaiPaths

variable {V : Type*}

/-- Splitting the edges of `G` into edges not incident to `x` and edges incident to `x`. -/
private lemma card_edgeSet_eq_induce_ne_add_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    G.edgeSet.ncard = (G.induce {y : V | y ≠ x}).edgeSet.ncard + G.degree x := by
  classical
  rw [Set.ncard_eq_toFinset_card' G.edgeSet, Set.ncard_eq_toFinset_card' _]
  change G.edgeFinset.card = (G.induce {y : V | y ≠ x}).edgeFinset.card + G.degree x
  rw [← Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (p := fun e ↦ x ∈ e), add_comm]
  congr 1
  · refine (card_bij (fun e _ ↦ e.map Subtype.val) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_).symm
    · intro e he
      rw [mem_edgeFinset] at he
      rw [mem_filter, mem_edgeFinset]
      rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨he, by simp only [Sym2.map_mk, Sym2.mem_iff, not_or]; exact ⟨ha.symm, hb.symm⟩⟩
    · intro e he
      rw [mem_filter, mem_edgeFinset] at he
      rcases e with ⟨a, b⟩
      exact ⟨s(⟨a, fun h ↦ he.2 (by simp [h])⟩, ⟨b, fun h ↦ he.2 (by simp [h])⟩),
        by simpa using he.1, rfl⟩
  · rw [← card_neighborFinset_eq_degree]
    refine (card_bij (fun y _ ↦ s(x, y))
      (fun y hy ↦ mem_filter.mpr ⟨(mem_edgeFinset.mpr ((mem_neighborFinset G x y).mp hy)), by simp⟩)
      (fun y₁ _ y₂ _ heq ↦ by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h₁, h₂⟩
        · exact h
        · exact h₂.trans h₁) ?_).symm
    intro e he
    rw [mem_filter, mem_edgeFinset] at he
    rcases e with ⟨a, b⟩
    rcases Sym2.mem_iff.mp he.2 with rfl | rfl
    · exact ⟨b, (mem_neighborFinset G x b).mpr he.1, rfl⟩
    · exact ⟨a, (mem_neighborFinset G x a).mpr he.1.symm, Sym2.eq_swap⟩

private lemma two_mul_ncard_edgeSet_le_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ},
      Fintype.card V = n → 1 ≤ k → G.IsPathGraphFree k →
      2 * G.edgeSet.ncard ≤ (k - 1) * Fintype.card V := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G k hn hk hG
    classical
    by_cases hne : Nonempty V
    · by_cases hconn : G.Connected
      · obtain ⟨u, v, p, hp, _, hmax⟩ := exists_longest_isPath_on G (Finset.univ_nonempty (α := V))
        have hmax' : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → q.length ≤ p.length :=
          fun _ _ q hq ↦ hmax q hq (fun _ _ ↦ mem_univ _)
        have hLk : p.length ≤ k - 1 := by have := hG p hp; omega
        have hcard_bound : Fintype.card V ≤ p.length + 1 →
            2 * G.edgeSet.ncard ≤ (k - 1) * Fintype.card V := by
          intro hcard
          rw [Set.ncard_eq_toFinset_card' G.edgeSet]
          change 2 * G.edgeFinset.card ≤ (k - 1) * Fintype.card V
          calc 2 * G.edgeFinset.card = ∑ w : V, G.degree w :=
                G.sum_degrees_eq_twice_card_edges.symm
            _ ≤ ∑ _w : V, (k - 1) :=
                Finset.sum_le_sum fun w _ ↦ by have := G.degree_lt_card_verts w; omega
            _ = (k - 1) * Fintype.card V := by simp [mul_comm]
        by_cases hL2 : 2 ≤ p.length
        · rcases longest_isPath_cycle_or_degree_sum_le hp hL2 hmax' with
            ⟨a, c, hc, hclen, hsupp⟩ | hdegsum
          · exact hcard_bound
              (card_eq_length_add_one_of_longest_isPath_cycle hconn hp hc hclen hsupp hmax').le
          · obtain ⟨x, hx⟩ : ∃ x : V, 2 * G.degree x ≤ k - 1 := by
              by_cases h : G.degree u ≤ G.degree v
              · exact ⟨u, by omega⟩
              · exact ⟨v, by omega⟩
            let G' := G.induce {y : V | y ≠ x}
            have hcard' : Fintype.card {y : V | y ≠ x} = Fintype.card V - 1 := by
              rw [Fintype.card_of_subtype (Finset.univ.erase x) (by simp),
                card_erase_of_mem (mem_univ x), card_univ]
            have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos
            have hih := ih _ (by omega) G' rfl hk (hG.induce _)
            have hedge := card_edgeSet_eq_induce_ne_add_degree G x
            calc 2 * G.edgeSet.ncard = 2 * G'.edgeSet.ncard + 2 * G.degree x := by rw [hedge]; ring
              _ ≤ (k - 1) * (Fintype.card V - 1) + (k - 1) := by rw [← hcard']; omega
              _ = (k - 1) * ((Fintype.card V - 1) + 1) := (Nat.mul_add_one _ _).symm
              _ = (k - 1) * Fintype.card V := by rw [Nat.sub_add_cancel hVpos]
        · exact hcard_bound (card_le_length_add_one_of_length_le_one hconn (by omega) hmax')
      · have hnotpre : ¬ G.Preconnected := fun hp ↦ hconn ⟨hp⟩
        unfold Preconnected at hnotpre
        push Not at hnotpre
        obtain ⟨x, y, hxy⟩ := hnotpre
        have hcomp_lt : ∀ C : G.ConnectedComponent, Fintype.card C.supp < n := fun C ↦ by
          obtain ⟨z, hz⟩ : ∃ z : V, z ∉ C.supp :=
            if hxC : x ∈ C.supp then ⟨y, fun hyC ↦ hxy (C.reachable_of_mem_supp hxC hyC)⟩
            else ⟨x, hxC⟩
          exact hn ▸ Fintype.card_subtype_lt hz
        have : Fintype G.ConnectedComponent := Fintype.ofFinite _
        calc 2 * G.edgeSet.ncard
            = ∑ C : G.ConnectedComponent, 2 * C.toSimpleGraph.edgeSet.ncard := by
                rw [← G.sum_connectedComponent_ncard_edgeSet, Finset.mul_sum]
          _ ≤ ∑ C : G.ConnectedComponent, (k - 1) * Fintype.card C.supp :=
                Finset.sum_le_sum fun C _ ↦ ih _ (hcomp_lt C) C.toSimpleGraph rfl hk (hG.induce _)
          _ = (k - 1) * ∑ C : G.ConnectedComponent, Fintype.card C.supp :=
                (Finset.mul_sum _ _ _).symm
          _ = (k - 1) * Fintype.card V := by rw [sum_card_connectedComponent_supp G]
    · have : IsEmpty V := not_nonempty_iff.mp hne
      have hE : G.edgeSet = ∅ := by ext e; rcases e with ⟨a, _⟩; exact isEmptyElim a
      simp [hE]

/-- **Erdős–Gallai path theorem** (integer form): every finite graph with no path of length `k`
(`1 ≤ k`) satisfies `2 * |E(G)| ≤ (k - 1) * |V(G)|`. -/
theorem IsPathGraphFree.two_mul_card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 1 ≤ k) (hG : G.IsPathGraphFree k) :
    2 * G.edgeFinset.card ≤ (k - 1) * Fintype.card V := by
  have hncard : G.edgeFinset.card = G.edgeSet.ncard := by
    classical
    rw [Set.ncard_eq_toFinset_card' G.edgeSet]
    congr 1
  rw [hncard]
  exact two_mul_ncard_edgeSet_le_aux (Fintype.card V) G rfl hk hG

/-- **Erdős–Gallai path theorem** (real form): every finite graph with no path of length `k`
(`1 ≤ k`) has at most `((k - 1) / 2) * |V(G)|` edges. -/
theorem IsPathGraphFree.card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 1 ≤ k) (hG : G.IsPathGraphFree k) :
    (G.edgeFinset.card : ℝ) ≤ ((k : ℝ) - 1) * (Fintype.card V : ℝ) / 2 := by
  have h : (2 * G.edgeFinset.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast hG.two_mul_card_edgeFinset_le hk
  rw [Nat.cast_sub hk, Nat.cast_one] at h
  linarith

end ErdosGallaiPaths

/-! ### Vertex-peeling clique bound for long-cycle-free graphs -/

section LongCycleFreeCliques

variable {V : Type*} {G : SimpleGraph V}

/-- Deleting a vertex `u` from `S` removes at most `choose (deg_S u) (s - 1)` `s`-cliques from
`G.cliqueFinsetOn S s`. -/
private lemma card_cliqueFinsetOn_le_erase_add [DecidableEq V] [DecidableRel G.Adj]
    {S : Finset V} {u : V} {s : ℕ} :
    (G.cliqueFinsetOn S s).card ≤
      (G.cliqueFinsetOn (S.erase u) s).card + (S.filter (G.Adj u)).card.choose (s - 1) := by
  rw [← Finset.card_filter_add_card_filter_not (s := G.cliqueFinsetOn S s) (p := fun t ↦ u ∈ t),
    add_comm]
  refine Nat.add_le_add (card_le_card fun t ht ↦ ?_) ?_
  · simp only [mem_filter, mem_cliqueFinsetOn_iff] at ht ⊢
    exact ⟨subset_erase.mpr ⟨ht.1.1, ht.2⟩, ht.1.2⟩
  · rw [← card_powersetCard (s - 1) (S.filter (G.Adj u))]
    refine card_le_card_of_injOn (fun t ↦ t.erase u) ?_ fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
    · intro t ht
      simp only [mem_coe, mem_filter, mem_cliqueFinsetOn_iff] at ht
      rw [mem_coe, mem_powersetCard]
      refine ⟨fun w hw ↦ ?_, by rw [card_erase_of_mem ht.2, ht.1.2.card_eq]⟩
      rw [mem_erase] at hw
      exact mem_filter.mpr ⟨ht.1.1 hw.2, ht.1.2.isClique ht.2 hw.2 hw.1.symm⟩
    · dsimp only at heq
      simp only [mem_coe, mem_filter] at ht₁ ht₂
      rw [← insert_erase ht₁.2, ← insert_erase ht₂.2, heq]

/-- In an `IsLongCycleFree m` graph (`3 ≤ m`), the starting vertex of a longest path inside `S`
has at most `m - 2` neighbors in `S`. -/
theorem IsLongCycleFree.degreeOn_start_le_of_longest_isPath [DecidableRel G.Adj]
    {m : ℕ} (hm : 3 ≤ m) (hG : G.IsLongCycleFree m) {S : Finset V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hpS : ∀ x ∈ p.support, x ∈ S)
    (hmax : ∀ ⦃a b : V⦄ (q : G.Walk a b), q.IsPath → (∀ x ∈ q.support, x ∈ S) →
      q.length ≤ p.length) :
    (S.filter (G.Adj u)).card ≤ m - 2 := by
  classical
  have hsub : S.filter (G.Adj u) ⊆ (Finset.Icc 1 (m - 2)).image p.getVert := by
    intro w hw
    rw [mem_filter] at hw
    obtain ⟨j, rfl, hjL⟩ := Walk.mem_support_iff_exists_getVert.mp
      (mem_support_of_adj_start_of_longest_isPath hp hpS hmax hw.1 hw.2)
    have hj0 : 1 ≤ j := by
      by_contra h0; exact hw.2.ne (by simp [show j = 0 by omega])
    have hjm : j ≤ m - 2 := by
      by_contra hbig
      let c : G.Walk (p.getVert j) (p.getVert j) := Walk.cons hw.2.symm (p.take j)
      have hc : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simpa [c] using hp.take j,
          by simp only [c, Walk.length_cons, Walk.take_length, Nat.min_eq_left hjL]; omega⟩
      have hlt := hG c hc
      simp only [c, Walk.length_cons, Walk.take_length, Nat.min_eq_left hjL] at hlt
      omega
    exact mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj0, hjm⟩, rfl⟩
  calc (S.filter (G.Adj u)).card
      ≤ ((Finset.Icc 1 (m - 2)).image p.getVert).card := card_le_card hsub
    _ ≤ (Finset.Icc 1 (m - 2)).card := card_image_le
    _ = m - 2 := by simp [Nat.card_Icc]

/-- **Vertex-peeling clique bound on a subset**: in an `IsLongCycleFree m` graph (`3 ≤ m`), any
finset `S` contains at most `S.card * (m - 2).choose (s - 1)` cliques of size `s` (`1 ≤ s`). -/
theorem IsLongCycleFree.card_cliqueFinsetOn_le [DecidableEq V] [DecidableRel G.Adj]
    {m s : ℕ} (hm : 3 ≤ m) (hs : 1 ≤ s) (hG : G.IsLongCycleFree m) (S : Finset V) :
    (G.cliqueFinsetOn S s).card ≤ S.card * (m - 2).choose (s - 1) := by
  induction hn : S.card using Nat.strongRecOn generalizing S with
  | ind n ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨u, v, p, hp, hpS, hmax⟩ := exists_longest_isPath_on G hS
      have huS : u ∈ S := hpS u p.start_mem_support
      have hdeg := hG.degreeOn_start_le_of_longest_isPath hm hp hpS hmax
      have herase : (S.erase u).card = S.card - 1 := card_erase_of_mem huS
      have hpos : 1 ≤ S.card := card_pos.mpr hS
      have hih := ih (S.erase u).card (by omega) (S.erase u) rfl
      calc (G.cliqueFinsetOn S s).card
          ≤ (G.cliqueFinsetOn (S.erase u) s).card + (S.filter (G.Adj u)).card.choose (s - 1) :=
            card_cliqueFinsetOn_le_erase_add
        _ ≤ (S.erase u).card * (m - 2).choose (s - 1) + (m - 2).choose (s - 1) :=
            Nat.add_le_add hih (Nat.choose_le_choose (s - 1) hdeg)
        _ = ((S.card - 1) + 1) * (m - 2).choose (s - 1) := by rw [herase]; ring
        _ = n * (m - 2).choose (s - 1) := by rw [Nat.sub_add_cancel hpos, hn]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      have hemp : G.cliqueFinsetOn ∅ s = ∅ := by
        ext t
        simp only [mem_cliqueFinsetOn_iff, subset_empty, notMem_empty, iff_false, not_and]
        rintro rfl ht; have := ht.card_eq; simp at this; omega
      simp [hemp]

/-- **Long-cycle-free vertex-peeling clique bound**: every finite `IsLongCycleFree m` graph
(`3 ≤ m`) has at most `Fintype.card V * (m - 2).choose (s - 1)` cliques of size `s` (`1 ≤ s`). -/
theorem IsLongCycleFree.card_cliqueFinset_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {m s : ℕ} (hm : 3 ≤ m) (hs : 1 ≤ s) (hG : G.IsLongCycleFree m) :
    (G.cliqueFinset s).card ≤ Fintype.card V * (m - 2).choose (s - 1) := by
  rw [← card_cliqueFinsetOn_univ, ← Finset.card_univ]
  exact hG.card_cliqueFinsetOn_le hm hs Finset.univ

/-- **Asymptotic clique bound for long-cycle-free graphs**: if `G` has no cycle of length at least
`k / 2 + 1` (`2 ≤ k`), then for every `1 ≤ r`,
`N_r(G) ≤ k ^ (r - 1) * |V| / (2 ^ (r - 1) * (r - 1)!)`. -/
theorem IsLongCycleFree.card_cliqueFinset_le_pow_mul_card_div [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hG : G.IsLongCycleFree (k / 2 + 1)) :
    ((G.cliqueFinset r).card : ℝ) ≤
      (k : ℝ) ^ (r - 1) * (Fintype.card V : ℝ) /
        ((2 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ)) := by
  let m : ℕ := max 3 (k / 2 + 1)
  have hchoose : 2 ^ (r - 1) * (r - 1).factorial * (m - 2).choose (r - 1) ≤ k ^ (r - 1) :=
    (two_pow_mul_factorial_mul_choose_le (m - 2) (r - 1)).trans (Nat.pow_le_pow_left (by omega) _)
  have hnat : 2 ^ (r - 1) * (r - 1).factorial * (G.cliqueFinset r).card ≤
      k ^ (r - 1) * Fintype.card V := by
    calc 2 ^ (r - 1) * (r - 1).factorial * (G.cliqueFinset r).card
        ≤ 2 ^ (r - 1) * (r - 1).factorial * (Fintype.card V * (m - 2).choose (r - 1)) :=
          Nat.mul_le_mul_left _
            ((hG.mono (le_max_right _ _)).card_cliqueFinset_le (le_max_left _ _) hr)
      _ = (2 ^ (r - 1) * (r - 1).factorial * (m - 2).choose (r - 1)) * Fintype.card V := by ring
      _ ≤ k ^ (r - 1) * Fintype.card V := Nat.mul_le_mul_right _ hchoose
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact_mod_cast hnat

end LongCycleFreeCliques

/-! ### Connected path-free clique bound via Kopylov disintegration -/

section ConnectedPathFreeCliques

variable {V : Type*} {G : SimpleGraph V}

/-- Every vertex of a connected component `C` of `G.induce (S : Set V)` has the same degree in
`G.induce (S : Set V) |>.induce C.supp` as in `S`. -/
private lemma degree_induce_component_eq [DecidableRel G.Adj] {S : Finset V}
    (C : (G.induce (S : Set V)).ConnectedComponent) [Fintype C.supp] (v : C.supp) :
    ((G.induce (S : Set V)).induce C.supp).degree v = (S.filter (G.Adj v.val.val)).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun w _ ↦ w.val.val)
    (fun w hw ↦ mem_filter.mpr ⟨w.val.property, (mem_neighborFinset _ v w).mp hw⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.ext heq)) ?_
  intro y hy
  rw [mem_filter] at hy
  have hyC : (⟨y, hy.1⟩ : (S : Set V)) ∈ C.supp := C.mem_supp_of_adj_mem_supp v.property hy.2
  exact ⟨⟨⟨y, hy.1⟩, hyC⟩, (mem_neighborFinset _ v _).mpr hy.2, rfl⟩

/-- Given two disjoint vertex sets `A, B` in a connected graph `G`, there is a path from `A` to `B`
whose internal vertices avoid `A ∪ B`. -/
private lemma exists_connecting_isPath (hconn : G.Connected) {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) :
    ∃ (x y : V) (Q : G.Walk x y), Q.IsPath ∧ x ∈ A ∧ y ∈ B ∧ 1 ≤ Q.length ∧
      (∀ z ∈ Q.support, z ∈ A → z = x) ∧ (∀ z ∈ Q.support, z ∈ B → z = y) := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨W, hW⟩ := (hconn.preconnected a b).exists_isPath
  obtain ⟨y, W₁, _, hW₁_eq, hyB, hW₁B, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support B W ⟨b, W.end_mem_support, hb⟩
  have hW₁ : W₁.IsPath := (hW₁_eq ▸ hW).of_append_left
  obtain ⟨x, R, _, hR_eq, hxA, hRA, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support A W₁.reverse
      ⟨a, by simp [W₁.start_mem_support], ha⟩
  let Q : G.Walk x y := R.reverse
  have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hAB hxA (h ▸ hyB)
  have hQlen : 1 ≤ Q.length := by
    cases Q with
    | nil => exact (hxy rfl).elim
    | cons _ _ => simp
  have hQR_sub : ∀ z ∈ Q.support, z ∈ W₁.support := fun z hz ↦ by
    have hzrev : z ∈ W₁.reverse.support :=
      hR_eq ▸ Walk.support_subset_support_append_left _ _ (by simpa [Q] using hz)
    simpa using hzrev
  refine ⟨x, y, Q, (hR_eq ▸ hW₁.reverse).of_append_left.reverse, hxA, hyB, hQlen,
    fun z hz hzA ↦ by_contra fun hzx ↦ hRA z (by simpa [Q] using hz) hzx hzA,
    fun z hz hzB ↦ by_contra fun hzy ↦ hW₁B z (hQR_sub z hz) hzy hzB⟩

/-- In an `IsPathGraphFree k` graph (`3 ≤ k`), every connected component `C` of `G[S]` with
minimum degree at least `(k - 1) / 2 + 1` has at most `k` vertices and is covered by a cycle in
`G` of length at least `(k - 1) / 2 + 2`. -/
private lemma exists_cycle_covering_component [DecidableRel G.Adj] {k : ℕ} (hk3 : 3 ≤ k)
    (hG : G.IsPathGraphFree k) {S : Finset V}
    (hmin : ∀ v ∈ S, (k - 1) / 2 + 1 ≤ (S.filter (G.Adj v)).card)
    (C : (G.induce (S : Set V)).ConnectedComponent) [Fintype C.supp] :
    Fintype.card C.supp ≤ k ∧
      ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ (k - 1) / 2 + 2 ≤ c.length ∧
        ∀ z, z ∈ c.support ↔ ∃ hz : z ∈ S, (⟨z, hz⟩ : (S : Set V)) ∈ C.supp := by
  classical
  let t := (k - 1) / 2
  let HC := (G.induce (S : Set V)).induce C.supp
  have hCconn : HC.Connected := C.connected_toSimpleGraph
  have hCpf : HC.IsPathGraphFree k := (hG.induce (S : Set V)).induce C.supp
  have : Nonempty C.supp := hCconn.nonempty
  obtain ⟨u, v, p, hp, _, hmax⟩ := exists_longest_isPath_on HC (Finset.univ_nonempty (α := C.supp))
  have hmax' : ∀ ⦃a b : C.supp⦄ (q : HC.Walk a b), q.IsPath → q.length ≤ p.length :=
    fun _ _ q hq ↦ hmax q hq (fun _ _ ↦ mem_univ _)
  have hdu : t + 1 ≤ HC.degree u := by
    rw [degree_induce_component_eq C u]; exact hmin u.val.val u.val.property
  have hdv : t + 1 ≤ HC.degree v := by
    rw [degree_induce_component_eq C v]; exact hmin v.val.val v.val.property
  have hL_ge : t + 1 ≤ p.length := by
    have hsub : HC.neighborFinset u ⊆ p.support.toFinset.erase u := fun w hw ↦
      mem_erase.mpr ⟨((mem_neighborFinset HC u w).mp hw).ne.symm, List.mem_toFinset.mpr
        (mem_support_of_adj_start_of_longest_isPath hp (fun _ _ ↦ mem_univ _)
          (fun _ _ q hq _ ↦ hmax' q hq) (mem_univ _) ((mem_neighborFinset HC u w).mp hw))⟩
    have h1 := card_le_card hsub
    rw [card_neighborFinset_eq_degree,
      card_erase_of_mem (List.mem_toFinset.mpr p.start_mem_support),
      List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at h1
    omega
  have hLk : p.length ≤ k - 1 := by have := hCpf p hp; omega
  rcases longest_isPath_cycle_or_degree_sum_le hp (by omega) hmax' with
    ⟨a, c, hc, hclen, hcsupp⟩ | hle
  · have hcardC : Fintype.card C.supp = p.length + 1 :=
      card_eq_length_add_one_of_longest_isPath_cycle hCconn hp hc hclen hcsupp hmax'
    let emb : HC ↪g G := (Embedding.induce C.supp).trans (Embedding.induce (S : Set V))
    have hallC : ∀ w : C.supp, w ∈ c.support := fun w ↦ by
      have hfin : c.support.toFinset = p.support.toFinset := by ext x; simp [hcsupp x]
      have hcard_eq : c.support.toFinset.card = (Finset.univ : Finset C.supp).card := by
        rw [hfin, List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support,
          Finset.card_univ, hcardC]
      have hfin_eq := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard_eq.ge
      exact List.mem_toFinset.mp (hfin_eq.symm ▸ mem_univ w)
    refine ⟨by omega, emb a, c.map emb.toHom, hc.map emb.injective,
      by rw [Walk.length_map]; omega, fun z ↦ ?_⟩
    rw [Walk.support_map, List.mem_map]
    exact ⟨fun ⟨w, _, hw⟩ ↦ hw ▸ ⟨w.val.property, w.property⟩,
      fun ⟨hzS, hzC⟩ ↦ ⟨⟨⟨z, hzS⟩, hzC⟩, hallC _, rfl⟩⟩
  · omega

/-- Kopylov core lemma: in a connected `IsPathGraphFree k` graph (`1 ≤ k`), any vertex finset `S`
whose induced subgraph has minimum degree at least `(k - 1) / 2 + 1` has cardinality at most `k`. -/
private lemma card_le_of_min_degree_gt_half [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hconn : G.Connected) (hG : G.IsPathGraphFree k) {S : Finset V}
    (hmin : ∀ v ∈ S, (k - 1) / 2 + 1 ≤ (S.filter (G.Adj v)).card) :
    S.card ≤ k := by
  classical
  by_cases hS : S.Nonempty
  · by_cases hk3 : 3 ≤ k
    · let H := G.induce (S : Set V)
      have hsubsing : Subsingleton H.ConnectedComponent := by
        refine ⟨fun C₁ C₂ ↦ by_contra fun hneC ↦ ?_⟩
        obtain ⟨_, a₁, c₁, hc₁, hlen₁, hsupp₁⟩ := exists_cycle_covering_component hk3 hG hmin C₁
        obtain ⟨_, a₂, c₂, hc₂, hlen₂, hsupp₂⟩ := exists_cycle_covering_component hk3 hG hmin C₂
        let A : Finset V := c₁.support.toFinset
        let B : Finset V := c₂.support.toFinset
        have hAB : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
          obtain ⟨_, hz₁⟩ := (hsupp₁ z).mp (List.mem_toFinset.mp hzA)
          obtain ⟨_, hz₂⟩ := (hsupp₂ z).mp (List.mem_toFinset.mp hzB)
          exact hneC (ConnectedComponent.eq_of_common_vertex hz₁ hz₂)
        obtain ⟨x, y, Q, hQ, hxA, hyB, hQlen, hQA, hQB⟩ := exists_connecting_isPath hconn
          ⟨a₁, List.mem_toFinset.mpr c₁.start_mem_support⟩
          ⟨a₂, List.mem_toFinset.mpr c₂.start_mem_support⟩ hAB
        obtain ⟨_, P₁, hP₁, hP₁len, hP₁supp⟩ :=
          hc₁.exists_isPath_from_mem_support (List.mem_toFinset.mp hxA)
        obtain ⟨_, P₂, hP₂, hP₂len, hP₂supp⟩ :=
          hc₂.exists_isPath_from_mem_support (List.mem_toFinset.mp hyB)
        have hPQ : (P₁.reverse.append Q).IsPath := Walk.isPath_append .. |>.mpr
          ⟨hP₁.reverse, hQ.tail, fun w hw₁ hwQ ↦ by
            have hwA : w ∈ A := List.mem_toFinset.mpr ((hP₁supp w).mp (by simpa using hw₁))
            exact hQ.start_notMem_tail_support (hQA w (List.mem_of_mem_tail hwQ) hwA ▸ hwQ)⟩
        have hfull : ((P₁.reverse.append Q).append P₂).IsPath := Walk.isPath_append .. |>.mpr
          ⟨hPQ, hP₂.tail, fun w hw₁ hw₂ ↦ by
            have hwB : w ∈ B := List.mem_toFinset.mpr ((hP₂supp w).mp (List.mem_of_mem_tail hw₂))
            rcases (Walk.mem_support_append_iff ..).mp hw₁ with hwP₁ | hwQ
            · exact Finset.disjoint_left.mp hAB
                (List.mem_toFinset.mpr ((hP₁supp w).mp (by simpa using hwP₁))) hwB
            · exact hP₂.start_notMem_tail_support (hQB w hwQ hwB ▸ hw₂)⟩
        have hlt := hG ((P₁.reverse.append Q).append P₂) hfull
        simp only [Walk.length_append, Walk.length_reverse] at hlt
        omega
      obtain ⟨v₀, hv₀⟩ := hS
      let C₀ : H.ConnectedComponent := H.connectedComponentMk ⟨v₀, hv₀⟩
      have : Fintype H.ConnectedComponent := Fintype.ofFinite _
      have hcardS : S.card = Fintype.card C₀.supp := by
        calc S.card = Fintype.card (S : Set V) := (Fintype.card_coe S).symm
          _ = ∑ C : H.ConnectedComponent, Fintype.card C.supp :=
              (sum_card_connectedComponent_supp H).symm
          _ = Fintype.card C₀.supp := Finset.sum_eq_single C₀
              (fun C _ hCne ↦ (hCne (Subsingleton.elim C C₀)).elim)
              (fun hnot ↦ (hnot (mem_univ C₀)).elim)
      rw [hcardS]
      exact (exists_cycle_covering_component hk3 hG hmin C₀).1
    · obtain ⟨u, huS⟩ := hS
      have hdu : 0 < (S.filter (G.Adj u)).card := by have := hmin u huS; omega
      obtain ⟨v, hv⟩ := card_pos.mp hdu
      rw [mem_filter] at hv
      have hk2 : k = 2 := by
        have := hG (Walk.cons hv.2 .nil) (Walk.IsPath.mk' (by simp [hv.2.ne]))
        simp at this; omega
      have hsub : S ⊆ {u, v} := fun w hwS ↦ by_contra fun hw ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hw
        obtain ⟨q, hq⟩ := (hconn.preconnected u w).exists_isPath
        have hqlt : q.length < 2 := hk2 ▸ hG q hq
        cases q with
        | nil => exact hw.1 rfl
        | cons hq₁ q' =>
          cases q' with
          | cons _ _ => simp at hqlt
          | nil =>
            let r : G.Walk w v := .cons hq₁.symm (.cons hv.2 .nil)
            have := hG r (Walk.IsPath.mk' (by simp [r, hq₁.ne.symm, hv.2.ne, hw.2]))
            simp [r, hk2] at this
      exact (card_le_card hsub).trans (card_le_two.trans_eq hk2.symm)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; simp [hS]

/-- Kopylov disintegration bound on any vertex subset `S` of a connected `IsPathGraphFree k`
graph (`1 ≤ k`). -/
private lemma card_cliqueFinsetOn_le_of_connected [DecidableEq V] [DecidableRel G.Adj]
    {k r : ℕ} (hk : 1 ≤ k) (hconn : G.Connected) (hG : G.IsPathGraphFree k) (S : Finset V) :
    (G.cliqueFinsetOn S r).card ≤ S.card * ((k - 1) / 2).choose (r - 1) + k.choose r := by
  induction hn : S.card using Nat.strongRecOn generalizing S with
  | ind n ih =>
    by_cases hdeg : ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ (k - 1) / 2
    · obtain ⟨u, huS, hu_deg⟩ := hdeg
      have herase : (S.erase u).card = S.card - 1 := card_erase_of_mem huS
      have hpos : 1 ≤ S.card := card_pos.mpr ⟨u, huS⟩
      have hih := ih (S.erase u).card (by omega) (S.erase u) rfl
      calc (G.cliqueFinsetOn S r).card
          ≤ (G.cliqueFinsetOn (S.erase u) r).card + (S.filter (G.Adj u)).card.choose (r - 1) :=
            card_cliqueFinsetOn_le_erase_add
        _ ≤ ((S.erase u).card * ((k - 1) / 2).choose (r - 1) + k.choose r) +
              ((k - 1) / 2).choose (r - 1) :=
            Nat.add_le_add hih (Nat.choose_le_choose (r - 1) hu_deg)
        _ = ((S.card - 1) + 1) * ((k - 1) / 2).choose (r - 1) + k.choose r := by
            rw [herase]; ring
        _ = n * ((k - 1) / 2).choose (r - 1) + k.choose r := by
            rw [Nat.sub_add_cancel hpos, hn]
    · push Not at hdeg
      have hSk : S.card ≤ k :=
        card_le_of_min_degree_gt_half hk hconn hG (fun v hv ↦ Nat.succ_le_of_lt (hdeg v hv))
      exact ((card_cliqueFinsetOn_le G S r).trans (Nat.choose_le_choose r hSk)).trans
        (Nat.le_add_left _ _)

/-- **Connected `P_k`-free clique bound** (Kopylov disintegration): every connected finite
`IsPathGraphFree k` graph (`1 ≤ k`) satisfies
`N_r(G) ≤ |V| * ((k - 1) / 2).choose (r - 1) + k.choose r` for all `r : ℕ`. -/
theorem IsPathGraphFree.card_cliqueFinset_le_of_connected [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hconn : G.Connected)
    (hG : G.IsPathGraphFree k) (r : ℕ) :
    (G.cliqueFinset r).card ≤ Fintype.card V * ((k - 1) / 2).choose (r - 1) + k.choose r := by
  rw [← card_cliqueFinsetOn_univ, ← Finset.card_univ]
  exact card_cliqueFinsetOn_le_of_connected hk hconn hG Finset.univ

/-- Vertex-count threshold `2 ^ (r - 1) * (r - 1)! * k.choose r` above which a connected
`IsPathGraphFree k` graph satisfies the asymptotic `r`-clique bound. -/
def luoCliqueThreshold (k r : ℕ) : ℕ :=
  2 ^ (r - 1) * (r - 1).factorial * k.choose r

/-- Definitional expansion of `SimpleGraph.luoCliqueThreshold`. -/
theorem luoCliqueThreshold_def (k r : ℕ) :
    luoCliqueThreshold k r = 2 ^ (r - 1) * (r - 1).factorial * k.choose r :=
  rfl

/-- **Connected `P_k`-free asymptotic clique bound**: for every connected finite
`IsPathGraphFree k` graph (`1 ≤ k`) with `luoCliqueThreshold k r ≤ |V|` (`2 ≤ r`),
`N_r(G) ≤ k ^ (r - 1) * |V| / (2 ^ (r - 1) * (r - 1)!)`. -/
theorem IsPathGraphFree.card_cliqueFinset_le_of_luoCliqueThreshold_le [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) (hconn : G.Connected)
    (hG : G.IsPathGraphFree k) (hcard : luoCliqueThreshold k r ≤ Fintype.card V) :
    ((G.cliqueFinset r).card : ℝ) ≤
      (k : ℝ) ^ (r - 1) * (Fintype.card V : ℝ) /
        ((2 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ)) := by
  have hchoose : 2 ^ (r - 1) * (r - 1).factorial * ((k - 1) / 2).choose (r - 1) ≤
      (k - 1) ^ (r - 1) :=
    (two_pow_mul_factorial_mul_choose_le ((k - 1) / 2) (r - 1)).trans
      (Nat.pow_le_pow_left (by omega) _)
  have hpow : (k - 1) ^ (r - 1) + 1 ≤ k ^ (r - 1) := Nat.pow_lt_pow_left (by omega) (by omega)
  have hnat : 2 ^ (r - 1) * (r - 1).factorial * (G.cliqueFinset r).card ≤
      k ^ (r - 1) * Fintype.card V := by
    calc 2 ^ (r - 1) * (r - 1).factorial * (G.cliqueFinset r).card
        ≤ 2 ^ (r - 1) * (r - 1).factorial *
            (Fintype.card V * ((k - 1) / 2).choose (r - 1) + k.choose r) :=
          Nat.mul_le_mul_left _ (hG.card_cliqueFinset_le_of_connected hk hconn r)
      _ = Fintype.card V * (2 ^ (r - 1) * (r - 1).factorial * ((k - 1) / 2).choose (r - 1)) +
            luoCliqueThreshold k r := by rw [luoCliqueThreshold_def]; ring
      _ ≤ Fintype.card V * (k - 1) ^ (r - 1) + Fintype.card V :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hchoose) hcard
      _ = ((k - 1) ^ (r - 1) + 1) * Fintype.card V := by ring
      _ ≤ k ^ (r - 1) * Fintype.card V := Nat.mul_le_mul_right _ hpow
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact_mod_cast hnat

end ConnectedPathFreeCliques

end SimpleGraph
