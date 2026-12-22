module

public import PaperLib.Combinatorics.SimpleGraph.PosaRotation.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Pósa Rotations: Reachability, Neighborhood Bounds, and Booster Counts

This module builds on `PaperLib.Combinatorics.SimpleGraph.PosaRotation.Basic` to establish Pósa's
rotation--extension method and quadratic lower bound on booster counts in connected non-Hamiltonian
expander graphs:

1. **Longest-path endpoint properties** (`SimpleGraph.mem_toFinset_of_adj_getLast_of_longestPath`,
   `SimpleGraph.not_adj_endpoints_of_longestPath`, `SimpleGraph.isBooster_mk_of_longestPath`):
   in a connected non-Hamiltonian graph on at least `3` vertices, no longest path can be extended
   outside its support, its endpoints are non-adjacent, and joining its endpoints produces a
   booster.
2. **Pósa reachability and the `2|R| - 1` neighborhood bound** (`SimpleGraph.PosaReachable`,
   `SimpleGraph.posaEndpointFinset`,
   `SimpleGraph.card_externalNeighborFinset_posaEndpointFinset_le`,
   `SimpleGraph.le_card_posaEndpointFinset`): inductive reachability under elementary Pósa
   rotations fixing the initial vertex, invariance of length, head, and vertex support, the
   edge-deletion endpoint property, Pósa's external neighborhood bound `#(N_G(R) \ R) ≤ 2|R| - 1`,
   and the lower bound `k + 1 ≤ |R|` under vertex expansion.
3. **Pósa's booster theorem and boundary witness** (`SimpleGraph.posa_booster_card_ge`,
   `SimpleGraph.posa_booster_card_ge_real`, `SimpleGraph.posa_booster_card_ge_of_one_le`,
   `SimpleGraph.posa_booster_card_ge_real_of_one_le`, `SimpleGraph.posa_k2_boundary_witness`):
   double-ended Pósa rotations yield at least `(k + 1)^2 / 2` boosters, with automatic `3 ≤ |V|`
   for `1 ≤ k` and a sharpness witness on `Fin 2` for `k = 0`.

## Main declarations

* `SimpleGraph.mem_toFinset_of_adj_getLast_of_longestPath`,
  `SimpleGraph.not_adj_endpoints_of_longestPath`, `SimpleGraph.isBooster_mk_of_longestPath`.
* `SimpleGraph.PosaReachable`, `SimpleGraph.PosaReachable.isPathList`,
  `SimpleGraph.PosaReachable.length_eq`, `SimpleGraph.PosaReachable.head_eq`,
  `SimpleGraph.PosaReachable.toFinset_eq`,
  `SimpleGraph.PosaReachable.exists_getLast_mem_of_mem_sdiff`.
* `SimpleGraph.posaEndpointFinset`, `SimpleGraph.mem_posaEndpointFinset`,
  `SimpleGraph.getLast_mem_posaEndpointFinset`, `SimpleGraph.posaEndpointFinset_nonempty`,
  `SimpleGraph.posaEndpointFinset_subset_toFinset`.
* `SimpleGraph.card_externalNeighborFinset_posaEndpointFinset_le`,
  `SimpleGraph.le_card_posaEndpointFinset`.
* `SimpleGraph.posa_booster_card_ge`, `SimpleGraph.posa_booster_card_ge_real`,
  `SimpleGraph.posa_booster_card_ge_of_one_le`, `SimpleGraph.posa_booster_card_ge_real_of_one_le`,
  `SimpleGraph.posa_k2_boundary_witness`.

## References

* Guorui Ma, Zhifei Yan, *Sharp threshold for Hamilton cycles in randomly perturbed sparse
  graphs*, arXiv:2605.29553 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Longest-Path Endpoint Properties -/

section LongestPathEndpoints

/-- In a finite graph, every neighbor of the last vertex of a longest path list lies in the
vertex finset of that path list. -/
theorem mem_toFinset_of_adj_getLast_of_longestPath {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {L : List V} (hL : G.IsPathList L)
    (hlen : L.length - 1 = G.longestPathLength) {y : V}
    (hadj : G.Adj (L.getLast hL.1) y) : y ∈ L.toFinset := by
  by_contra hy
  have hyL : y ∉ L := fun h ↦ hy (List.mem_toFinset.mpr h)
  have hL'_ne : L ++ [y] ≠ [] := by simp
  have hL'_nodup : (L ++ [y]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hL.2.1, List.nodup_singleton y, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    rintro rfl
    exact hyL (hb ▸ ha)
  have hL'_chain : (L ++ [y]).IsChain G.Adj := by
    refine hL.2.2.append (List.isChain_singleton y) fun a ha b hb ↦ ?_
    rw [List.getLast?_eq_some_getLast hL.1, Option.mem_some_iff] at ha
    simp only [List.head?_singleton, Option.mem_some_iff] at hb
    rwa [← ha, ← hb]
  have hL' : G.IsPathList (L ++ [y]) := ⟨hL'_ne, hL'_nodup, hL'_chain⟩
  obtain ⟨u, v, p, hp, -, hplen⟩ := hL'.exists_walk
  have hle : p.length ≤ G.longestPathLength := hp.length_le_longestPathLength
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.1
  simp only [List.length_append, List.length_singleton] at hplen
  omega

private lemma exists_adj_of_connected_of_mem_of_notMem {V : Type*}
    {G : SimpleGraph V} (hconn : G.Connected) {S : Finset V} {x₀ w : V}
    (hx₀ : x₀ ∈ S) (hw : w ∉ S) : ∃ z ∈ S, ∃ b ∉ S, G.Adj z b := by
  classical
  obtain ⟨W⟩ := hconn x₀ w
  let F : Finset V := W.support.toFinset.filter (· ∉ S)
  have hwF : w ∈ F := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr W.end_mem_support, hw⟩
  obtain ⟨b, B, W₂, hW_eq, hbF, hBF, -⟩ :=
    Walk.exists_eq_append_of_exists_mem_support F W ⟨w, W.end_mem_support, hwF⟩
  have hbS : b ∉ S := (Finset.mem_filter.mp hbF).2
  have hBnil : ¬ B.Nil := fun h ↦ hbS (h.eq ▸ hx₀)
  have hadj : G.Adj B.penultimate b := B.adj_penultimate hBnil
  have hpen_mem : B.penultimate ∈ B.support := B.getVert_mem_support (B.length - 1)
  have hpen_W : B.penultimate ∈ W.support :=
    hW_eq ▸ Walk.support_subset_support_append_left B W₂ hpen_mem
  have hzS : B.penultimate ∈ S := by
    by_contra hz
    exact hBF B.penultimate hpen_mem hadj.ne
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hpen_W, hz⟩)
  exact ⟨B.penultimate, hzS, b, hbS, hadj⟩

private lemma Walk.IsCycle.length_le_longestPathLength_of_lt_card {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) {r : V}
    {c : G.Walk r r} (hc : c.IsCycle) (hlt : c.length < Fintype.card V) :
    c.length ≤ G.longestPathLength := by
  classical
  have hcard_le : #c.support.toFinset ≤ c.length := by
    have hsub : c.support.toFinset ⊆ c.support.tail.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      rcases List.eq_or_mem_of_mem_cons (List.cons_head_tail c.support_ne_nil ▸ hx) with rfl | hx'
      · simpa using c.end_mem_tail_support hc.not_nil
      · exact hx'
    calc
      #c.support.toFinset ≤ #c.support.tail.toFinset := Finset.card_le_card hsub
      _ = c.support.tail.length := List.toFinset_card_of_nodup hc.support_nodup
      _ = c.length := by
        have hlen := c.length_support
        cases hsupp : c.support with
        | nil => exact absurd hsupp c.support_ne_nil
        | cons _ _ =>
          rw [hsupp] at hlen
          simp at hlen ⊢
          omega
  have hne_univ : c.support.toFinset ≠ Finset.univ := by
    intro h
    have hcard := congrArg Finset.card h
    rw [Finset.card_univ] at hcard
    omega
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ c.support.toFinset := by
    by_contra! h
    exact hne_univ (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨z, hz, b, hb, hadj⟩ := exists_adj_of_connected_of_mem_of_notMem
    hconn (List.mem_toFinset.mpr c.start_mem_support) hw
  have hz' : z ∈ c.support := List.mem_toFinset.mp hz
  have hb' : b ∉ c.support := fun h ↦ hb (List.mem_toFinset.mpr h)
  let c' := c.rotate z hz'
  have hc' : c'.IsCycle := hc.rotate hz'
  have hb_tail : b ∉ c'.tail.support := by
    intro h
    have h1 : b ∈ c'.support := c'.isSubwalk_rfl.tail.support_subset h
    exact hb' ((c.mem_support_rotate_iff z hz').mp h1)
  have hpath : (c'.tail.concat hadj).IsPath := hc'.isPath_tail.concat hb_tail hadj
  have hlen : (c'.tail.concat hadj).length = c.length := by
    rw [Walk.length_concat, Walk.length_tail_add_one hc'.not_nil, Walk.length_rotate]
  exact hlen ▸ hpath.length_le_longestPathLength

private lemma two_le_longestPathLength_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hconn : G.Connected) :
    2 ≤ G.longestPathLength := by
  classical
  have h1 : 1 ≤ G.longestPathLength := one_le_longestPathLength_of_connected hcard hconn
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, p, hp, hlen⟩ := G.exists_isPath_length_eq_longestPathLength
  by_cases h2 : 2 ≤ p.length
  · omega
  have hp1 : p.length = 1 := by omega
  have hcard_supp : #p.support.toFinset < Fintype.card V := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support, hp1]
    omega
  have hne_univ : p.support.toFinset ≠ Finset.univ := by
    intro h
    have h' := congrArg Finset.card h
    rw [Finset.card_univ] at h'
    omega
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ p.support.toFinset := by
    by_contra! h
    exact hne_univ (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨z, hz, b, hb, hadj⟩ := exists_adj_of_connected_of_mem_of_notMem
    hconn (List.mem_toFinset.mpr p.start_mem_support) hw
  have hz' : z ∈ p.support := List.mem_toFinset.mp hz
  have hb' : b ∉ p.support := fun h ↦ hb (List.mem_toFinset.mpr h)
  rcases p with _ | ⟨huv, _ | ⟨_, _⟩⟩
  · simp at hp1
  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz' hb'
    push Not at hb'
    rcases hz' with rfl | rfl
    · have hpath : (Walk.cons hadj.symm (Walk.cons huv Walk.nil)).IsPath := by
        rw [Walk.isPath_def]
        simp [hb'.1, hb'.2, huv.ne]
      exact (by simp : 2 = (Walk.cons hadj.symm (Walk.cons huv Walk.nil)).length) ▸
        hpath.length_le_longestPathLength
    · exact (by simp : 2 = ((Walk.cons huv Walk.nil).concat hadj).length) ▸
        (hp.concat (by simp [hb'.1, hb'.2]) hadj).length_le_longestPathLength
  · simp at hp1

/-- In a connected non-Hamiltonian graph on at least `3` vertices, the endpoints of a longest
path list are not adjacent. -/
theorem not_adj_endpoints_of_longestPath {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hconn : G.Connected)
    (hnotHam : ¬ G.IsHamiltonian) {L : List V} (hL : G.IsPathList L)
    (hlen : L.length - 1 = G.longestPathLength) :
    ¬ G.Adj (L.getLast hL.1) (L.head hL.1) := by
  intro hadj
  have h2 : 2 ≤ G.longestPathLength := two_le_longestPathLength_of_connected hcard hconn
  let p := Walk.ofSupport L hL.1 hL.2.2
  have hp : p.IsPath := Walk.IsPath.mk' (by rw [Walk.support_ofSupport]; exact hL.2.1)
  have hplen : p.length = G.longestPathLength := (Walk.length_ofSupport hL.1 hL.2.2).trans hlen
  let c := Walk.cons hadj p
  have hnot_mem : s(L.getLast hL.1, L.head hL.1) ∉ p.edges := by
    intro hmem
    have hmem' : s(L.head hL.1, L.getLast hL.1) ∈ p.edges := Sym2.eq_swap ▸ hmem
    have hp1 := hp.length_eq_one_of_mem_edges hmem'
    omega
  have hc : c.IsCycle := (Walk.cons_isCycle_iff p hadj).mpr ⟨hp, hnot_mem⟩
  have hclen : c.length = G.longestPathLength + 1 := by simp [c, hplen]
  have hcard_le : c.length ≤ Fintype.card V := by
    have htail : c.support.tail.length = c.length := by
      have h1 := c.length_support
      cases hsupp : c.support with
      | nil => exact absurd hsupp c.support_ne_nil
      | cons _ _ =>
        rw [hsupp] at h1
        simp at h1 ⊢
        omega
    exact htail ▸ hc.support_nodup.length_le_card
  have hne_card : c.length ≠ Fintype.card V := fun heq ↦
    hnotHam (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, heq⟩).isHamiltonian
  have hlt : c.length < Fintype.card V := Nat.lt_of_le_of_ne hcard_le hne_card
  have hle := hc.length_le_longestPathLength_of_lt_card hconn hlt
  omega

/-- In a connected non-Hamiltonian graph on at least `3` vertices, the unordered pair formed by
the endpoints of any longest path list is a booster. -/
theorem isBooster_mk_of_longestPath {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hconn : G.Connected)
    (hnotHam : ¬ G.IsHamiltonian) {L : List V} (hL : G.IsPathList L)
    (hlen : L.length - 1 = G.longestPathLength) :
    G.IsBooster s(L.head hL.1, L.getLast hL.1) := by
  have h2 : 2 ≤ G.longestPathLength := two_le_longestPathLength_of_connected hcard hconn
  let p := Walk.ofSupport L hL.1 hL.2.2
  have hp : p.IsPath := Walk.IsPath.mk' (by rw [Walk.support_ofSupport]; exact hL.2.1)
  have hplen : p.length = G.longestPathLength := (Walk.length_ofSupport hL.1 hL.2.2).trans hlen
  have hne : L.head hL.1 ≠ L.getLast hL.1 := by
    intro heq
    have hp' : (p.copy rfl heq.symm).IsPath := (Walk.isPath_copy p rfl heq.symm).mpr hp
    have hnil : (p.copy rfl heq.symm).Nil := Walk.isPath_iff_nil.mp hp'
    have hlen0 := hnil.length_eq_zero
    simp only [Walk.length_copy] at hlen0
    omega
  have hnot_adj : ¬ G.Adj (L.head hL.1) (L.getLast hL.1) :=
    fun h ↦ not_adj_endpoints_of_longestPath hcard hconn hnotHam hL hlen h.symm
  rw [isBooster_mk]
  refine ⟨hne, hnot_adj, ?_⟩
  let G' := G ⊔ SimpleGraph.edge (L.head hL.1) (L.getLast hL.1)
  have hGG' : G ≤ G' := le_sup_left
  have hconn' : G'.Connected := hconn.mono hGG'
  let p' := p.mapLe hGG'
  have hp' : p'.IsPath :=
    Walk.IsPath.mk' (by rw [p.support_mapLe_eq_support hGG']; exact hp.support_nodup)
  have hp'len : p'.length = G.longestPathLength := (p.length_mapLe hGG').trans hplen
  have hadj' : G'.Adj (L.getLast hL.1) (L.head hL.1) :=
    Or.inr (by simp [SimpleGraph.edge, hne.symm])
  let c' := Walk.cons hadj' p'
  have hnot_mem : s(L.getLast hL.1, L.head hL.1) ∉ p'.edges := by
    intro hmem
    have hmem' : s(L.head hL.1, L.getLast hL.1) ∈ p'.edges := Sym2.eq_swap ▸ hmem
    have hp1 := hp'.length_eq_one_of_mem_edges hmem'
    omega
  have hc' : c'.IsCycle := (Walk.cons_isCycle_iff p' hadj').mpr ⟨hp', hnot_mem⟩
  have hc'len : c'.length = G.longestPathLength + 1 := by simp [c', hp'len]
  have hcard_le : c'.length ≤ Fintype.card V := by
    have htail : c'.support.tail.length = c'.length := by
      have h1 := c'.length_support
      cases hsupp : c'.support with
      | nil => exact absurd hsupp c'.support_ne_nil
      | cons _ _ =>
        rw [hsupp] at h1
        simp at h1 ⊢
        omega
    exact htail ▸ hc'.support_nodup.length_le_card
  by_cases heq : c'.length = Fintype.card V
  · exact Or.inl (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc', heq⟩).isHamiltonian
  · have hlt : c'.length < Fintype.card V := Nat.lt_of_le_of_ne hcard_le heq
    have hle := hc'.length_le_longestPathLength_of_lt_card hconn' hlt
    exact Or.inr (by simpa [hc'len] using hle)

end LongestPathEndpoints

/-! ### 2. Pósa Reachability and Neighborhood Bound -/

section PosaReachabilityAndNeighborhood

/-- Inductive reachability relation from `L₀` by finite sequences of elementary Pósa rotation
steps preserving path-list validity, length, initial vertex, and vertex support, and losing at
most one edge incident to the new endpoint. -/
inductive PosaReachable {V : Type*} (G : SimpleGraph V) (L₀ : List V) : List V → Prop where
  | refl : PosaReachable G L₀ L₀
  | step [DecidableEq V] {L L' : List V} :
      PosaReachable G L₀ L →
      (hL : G.IsPathList L) →
      (hL' : G.IsPathList L') →
      L'.length = L.length →
      L'.head hL'.1 = L.head hL.1 →
      L'.toFinset = L.toFinset →
      (∃ z, pathListEdgeFinset L \ pathListEdgeFinset L' ⊆ {s(z, L'.getLast hL'.1)}) →
      PosaReachable G L₀ L'

/-- Every path list reachable from a valid path list `L₀` is a valid path list. -/
theorem PosaReachable.isPathList {V : Type*} {G : SimpleGraph V} {L₀ L : List V}
    (hL₀ : G.IsPathList L₀) (h : PosaReachable G L₀ L) : G.IsPathList L := by
  induction h with
  | refl => exact hL₀
  | step _ _ hL' _ _ _ _ => exact hL'

/-- Pósa reachability preserves path list length. -/
theorem PosaReachable.length_eq {V : Type*} {G : SimpleGraph V} {L₀ L : List V}
    (h : PosaReachable G L₀ L) : L.length = L₀.length := by
  induction h with
  | refl => rfl
  | step _ _ _ hlen _ _ _ ih => exact hlen.trans ih

/-- Pósa reachability preserves the initial (head) vertex. -/
theorem PosaReachable.head_eq {V : Type*} {G : SimpleGraph V} {L₀ L : List V}
    (hL₀ : G.IsPathList L₀) (h : PosaReachable G L₀ L) :
    L.head (h.isPathList hL₀).1 = L₀.head hL₀.1 := by
  induction h with
  | refl => rfl
  | step _ _ _ _ hhead _ _ ih => exact hhead.trans ih

private lemma list_toFinset_congr {V : Type*} (d₁ d₂ : DecidableEq V) (L : List V) :
    @List.toFinset V d₁ L = @List.toFinset V d₂ L := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- Pósa reachability preserves the vertex finset. -/
theorem PosaReachable.toFinset_eq {V : Type*} [dV : DecidableEq V] {G : SimpleGraph V}
    {L₀ L : List V} (h : PosaReachable G L₀ L) : L.toFinset = L₀.toFinset := by
  induction h with
  | refl => rfl
  | @step inst L₁ L₂ _ _ _ _ _ hset _ ih =>
    rw [list_toFinset_congr dV inst L₂, hset, list_toFinset_congr inst dV L₁]
    exact ih

private lemma exists_getLast_mem_of_mem_sdiff_step {V : Type*} (d₁ d₂ : DecidableEq V)
    {G : SimpleGraph V} {L₀ L₁ L₂ : List V} (hL₀ : G.IsPathList L₀)
    (h₁ : PosaReachable G L₀ L₁) (hL₁ : G.IsPathList L₁) (hL₂ : G.IsPathList L₂)
    (hlen : L₂.length = L₁.length) (hhead : L₂.head hL₂.1 = L₁.head hL₁.1)
    (hset : @List.toFinset V d₁ L₂ = @List.toFinset V d₁ L₁)
    (hedge : ∃ z, @SDiff.sdiff _ (@Finset.instSDiff _ (@Sym2.instDecidableEq _ d₁))
      (@pathListEdgeFinset V d₁ L₁) (@pathListEdgeFinset V d₁ L₂) ⊆ {s(z, L₂.getLast hL₂.1)})
    {e : Sym2 V}
    (ih : e ∈ @SDiff.sdiff _ (@Finset.instSDiff _ (@Sym2.instDecidableEq _ d₂))
      (@pathListEdgeFinset V d₂ L₀) (@pathListEdgeFinset V d₂ L₁) →
      ∃ (L'' : List V) (hL'' : PosaReachable G L₀ L''),
        L''.getLast (hL''.isPathList hL₀).1 ∈ e)
    (he : e ∈ @SDiff.sdiff _ (@Finset.instSDiff _ (@Sym2.instDecidableEq _ d₂))
      (@pathListEdgeFinset V d₂ L₀) (@pathListEdgeFinset V d₂ L₂)) :
    ∃ (L'' : List V) (hL'' : PosaReachable G L₀ L''),
      L''.getLast (hL''.isPathList hL₀).1 ∈ e := by
  cases Subsingleton.elim d₁ d₂
  rw [Finset.mem_sdiff] at he
  by_cases he1 : e ∈ @pathListEdgeFinset V d₁ L₁
  · obtain ⟨z, hz⟩ := hedge
    have he_eq : e = s(z, L₂.getLast hL₂.1) :=
      Finset.mem_singleton.mp (hz (Finset.mem_sdiff.mpr ⟨he1, he.2⟩))
    refine ⟨L₂, @PosaReachable.step V G L₀ d₁ L₁ L₂ h₁ hL₁ hL₂ hlen hhead hset ⟨z, hz⟩, ?_⟩
    rw [he_eq]
    exact Sym2.mem_mk_right z _
  · exact ih (Finset.mem_sdiff.mpr ⟨he.1, he1⟩)

/-- Every edge of `pathListEdgeFinset L₀` missing from `pathListEdgeFinset L` contains the free
endpoint of some intermediate reachable path list. -/
theorem PosaReachable.exists_getLast_mem_of_mem_sdiff {V : Type*} [dV : DecidableEq V]
    {G : SimpleGraph V} {L₀ L : List V} (hL₀ : G.IsPathList L₀)
    (h : PosaReachable G L₀ L) {e : Sym2 V}
    (he : e ∈ pathListEdgeFinset L₀ \ pathListEdgeFinset L) :
    ∃ (L'' : List V) (hL'' : PosaReachable G L₀ L''),
      L''.getLast (hL''.isPathList hL₀).1 ∈ e := by
  induction h with
  | refl => simp at he
  | @step inst L₁ L₂ h₁ hL₁ hL₂ hlen hhead hset hedge ih =>
    exact exists_getLast_mem_of_mem_sdiff_step inst dV hL₀ h₁ hL₁ hL₂ hlen hhead hset hedge ih he

/-- The finset of free endpoints of path lists reachable from `L₀` by Pósa rotations. -/
noncomputable def posaEndpointFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (L₀ : List V) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦
    ∃ (L : List V) (_ : PosaReachable G L₀ L) (hne : L ≠ []), L.getLast hne = x

/-- Membership characterization for `SimpleGraph.posaEndpointFinset`. -/
@[simp]
theorem mem_posaEndpointFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {L₀ : List V} {x : V} :
    x ∈ posaEndpointFinset G L₀ ↔
      ∃ (L : List V) (_ : PosaReachable G L₀ L) (hne : L ≠ []), L.getLast hne = x := by
  classical
  simp [posaEndpointFinset]

/-- The last vertex of any path list reachable from `L₀` belongs to `posaEndpointFinset G L₀`. -/
theorem getLast_mem_posaEndpointFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} {L₀ L : List V} (hL₀ : G.IsPathList L₀)
    (hL : PosaReachable G L₀ L) :
    L.getLast (hL.isPathList hL₀).1 ∈ posaEndpointFinset G L₀ :=
  mem_posaEndpointFinset.mpr ⟨L, hL, (hL.isPathList hL₀).1, rfl⟩

/-- When `L₀` is a valid path list, `posaEndpointFinset G L₀` is nonempty. -/
theorem posaEndpointFinset_nonempty {V : Type*} [Fintype V]
    {G : SimpleGraph V} {L₀ : List V} (hL₀ : G.IsPathList L₀) :
    (posaEndpointFinset G L₀).Nonempty :=
  ⟨L₀.getLast hL₀.1, getLast_mem_posaEndpointFinset hL₀ PosaReachable.refl⟩

/-- Every rotated endpoint in `posaEndpointFinset G L₀` belongs to `L₀.toFinset`. -/
theorem posaEndpointFinset_subset_toFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L₀ : List V) :
    posaEndpointFinset G L₀ ⊆ L₀.toFinset := by
  intro x hx
  obtain ⟨L, hL, hne, rfl⟩ := mem_posaEndpointFinset.mp hx
  rw [← hL.toFinset_eq, List.mem_toFinset]
  exact List.getLast_mem hne

private lemma getElem_triple_infix {α : Type*} (L : List α) (j : ℕ)
    (hj0 : 0 < j) (hj1 : j + 1 < L.length) :
    [L[j - 1], L[j], L[j + 1]] <:+: L := by
  let k := j - 1
  have hk1 : k + 1 = j := Nat.sub_add_cancel hj0
  have hk2 : k + 2 = j + 1 := by omega
  refine ⟨L.take k, L.drop (k + 3), ?_⟩
  have h1 : L.drop k = L[k] :: L.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
  have h2 : L.drop (k + 1) = L[k + 1] :: L.drop (k + 2) := List.drop_eq_getElem_cons (by omega)
  have h3 : L.drop (k + 2) = L[k + 2] :: L.drop (k + 3) := List.drop_eq_getElem_cons (by omega)
  have htake := List.take_append_drop k L
  rw [h1, h2, h3] at htake
  simpa [k, hk1, hk2, List.append_assoc] using htake

private lemma exists_infix_triple_of_mem_of_ne_head_of_ne_getLast {α : Type*}
    {L : List α} (hL : L ≠ []) {y : α} (hy : y ∈ L)
    (hy_head : y ≠ L.head hL) (hy_last : y ≠ L.getLast hL) :
    ∃ a b : α, [a, y, b] <:+: L := by
  obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp hy
  have hA : A ≠ [] := by
    rintro rfl
    exact hy_head rfl
  have hB : B ≠ [] := by
    rintro rfl
    apply hy_last
    symm
    rw [List.getLast_eq_iff_getLast?_eq_some]
    simp
  obtain ⟨b, B', rfl⟩ := List.exists_cons_of_ne_nil hB
  refine ⟨A.getLast hA, b, A.dropLast, B', ?_⟩
  have hAdrop : A.dropLast ++ [A.getLast hA] = A := List.dropLast_append_getLast hA
  have h_eq : (A.dropLast ++ [A.getLast hA]) ++ (y :: b :: B') = A ++ y :: b :: B' := by
    rw [hAdrop]
  simpa [List.append_assoc] using h_eq

private lemma exists_index_adj_in_pathList_of_mem_externalNeighborFinset
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hconn : G.Connected) (hnotHam : ¬ G.IsHamiltonian)
    {L₀ : List V} (hL₀ : G.IsPathList L₀) (hlen : L₀.length - 1 = G.longestPathLength)
    {y : V} (hy : y ∈ G.externalNeighborFinset (posaEndpointFinset G L₀)) :
    ∃ j : Fin L₀.length, ∃ hj0 : 0 < j.val, ∃ hj1 : j.val + 1 < L₀.length, L₀[j] = y ∧
      (L₀[j.val - 1]'(Nat.lt_trans (Nat.sub_lt hj0 Nat.one_pos) j.isLt) ∈
          posaEndpointFinset G L₀ ∨
        L₀[j.val + 1]'hj1 ∈ posaEndpointFinset G L₀) := by
  let R := posaEndpointFinset G L₀
  obtain ⟨hyR, x, hxR, hadj_xy⟩ := (G.mem_externalNeighborFinset_iff).mp hy
  obtain ⟨L, hL_reach, hne_L, hlast_L⟩ := mem_posaEndpointFinset.mp hxR
  have hL : G.IsPathList L := hL_reach.isPathList hL₀
  have hL_len : L.length - 1 = G.longestPathLength := by rw [hL_reach.length_eq, hlen]
  have hL_head : L.head hL.1 = L₀.head hL₀.1 := hL_reach.head_eq hL₀
  have hL_set : L.toFinset = L₀.toFinset := hL_reach.toFinset_eq
  have hadj_last : G.Adj (L.getLast hL.1) y := hlast_L ▸ hadj_xy
  have hy_L_fin : y ∈ L.toFinset := mem_toFinset_of_adj_getLast_of_longestPath hL hL_len hadj_last
  have hy_L : y ∈ L := List.mem_toFinset.mp hy_L_fin
  have hy_L₀ : y ∈ L₀ := List.mem_toFinset.mp (hL_set ▸ hy_L_fin)
  have hy_L₀_head : y ≠ L₀.head hL₀.1 := by
    rintro rfl
    exact not_adj_endpoints_of_longestPath hcard hconn hnotHam hL hL_len (hL_head ▸ hadj_last)
  have hy_L₀_last : y ≠ L₀.getLast hL₀.1 :=
    fun h ↦ hyR (h ▸ getLast_mem_posaEndpointFinset hL₀ PosaReachable.refl)
  obtain ⟨j_val, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hy_L₀
  have hj0 : 0 < j_val := by
    by_contra! h0
    have hj_zero : j_val = 0 := by omega
    apply hy_L₀_head
    rw [← hj_eq, List.head_eq_getElem_zero hL₀.1]
    simp [hj_zero]
  have hj1 : j_val + 1 < L₀.length := by
    by_contra! h1
    have hj_last : j_val = L₀.length - 1 := by omega
    apply hy_L₀_last
    rw [← hj_eq, List.getLast_eq_getElem hL₀.1]
    simp [hj_last]
  refine ⟨⟨j_val, hj_lt⟩, hj0, hj1, hj_eq, ?_⟩
  let u := L₀[j_val - 1]
  let w := L₀[j_val + 1]
  have h_inf : [u, y, w] <:+: L₀ := by
    simpa [u, w, hj_eq] using getElem_triple_infix L₀ j_val hj0 hj1
  obtain ⟨hu_mem, hw_mem, huw_ne, -⟩ := degree_two_in_pathListEdgeFinset hL₀ h_inf
  by_cases h1 : s(u, y) ∈ pathListEdgeFinset L
  · by_cases h2 : s(y, w) ∈ pathListEdgeFinset L
    · have hy_L_head : y ≠ L.head hL.1 := hL_head ▸ hy_L₀_head
      have hy_L_last : y ≠ L.getLast hL.1 := fun h ↦ hyR (h ▸ hlast_L ▸ hxR)
      obtain ⟨L', hL', hlen', hhead', hset', hsdiff', hinf'⟩ :=
        exists_posaRotateList_of_mem_internal hL hy_L hy_L_last hadj_last
      have hL'_reach : PosaReachable G L₀ L' :=
        PosaReachable.step hL_reach hL hL' hlen' hhead' hset' ⟨y, hsdiff'⟩
      let v' := L'.getLast hL'.1
      have hv'_R : v' ∈ R := getLast_mem_posaEndpointFinset hL₀ hL'_reach
      have hv'_edge : s(y, v') ∈ pathListEdgeFinset L :=
        mem_pathListEdgeFinset_iff.mpr ⟨y, v', hinf', rfl⟩
      obtain ⟨a, b, hab⟩ :=
        exists_infix_triple_of_mem_of_ne_head_of_ne_getLast hL.1 hy_L hy_L_head hy_L_last
      have hdeg := (degree_two_in_pathListEdgeFinset hL hab).2.2.2
      have h1' := hdeg s(u, y) h1 (Sym2.mem_mk_right u y)
      have h2' := hdeg s(y, w) h2 (Sym2.mem_mk_left y w)
      have h3' := hdeg s(y, v') hv'_edge (Sym2.mem_mk_left y v')
      have huw_edge : s(u, y) ≠ s(y, w) := by
        intro heq
        have hu_in : u ∈ s(y, w) := heq ▸ Sym2.mem_mk_left u y
        rcases Sym2.mem_iff.mp hu_in with huy | huw
        · have hinj := List.nodup_iff_injective_getElem.mp hL₀.2.1
          have hfin : (⟨j_val - 1, by omega⟩ : Fin L₀.length) = ⟨j_val, hj_lt⟩ :=
            hinj (by simpa [u] using huy.trans hj_eq.symm)
          simp only [Fin.ext_iff] at hfin
          omega
        · exact huw_ne huw
      have hv'_cases : s(y, v') = s(u, y) ∨ s(y, v') = s(y, w) := by
        rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> rcases h3' with h3' | h3'
        · exact absurd (h1'.trans h2'.symm) huw_edge
        · exact absurd (h1'.trans h2'.symm) huw_edge
        · exact Or.inl (h3'.trans h1'.symm)
        · exact Or.inr (h3'.trans h2'.symm)
        · exact Or.inr (h3'.trans h2'.symm)
        · exact Or.inl (h3'.trans h1'.symm)
        · exact absurd (h1'.trans h2'.symm) huw_edge
        · exact absurd (h1'.trans h2'.symm) huw_edge
      rcases hv'_cases with heq | heq
      · have hv'_in : v' ∈ s(u, y) := heq ▸ Sym2.mem_mk_right y v'
        rcases Sym2.mem_iff.mp hv'_in with hvu | hvy
        · exact Or.inl (by change u ∈ R; rw [← hvu]; exact hv'_R)
        · exact absurd (by change y ∈ R; rw [← hvy]; exact hv'_R) hyR
      · have hv'_in : v' ∈ s(y, w) := heq ▸ Sym2.mem_mk_right y v'
        rcases Sym2.mem_iff.mp hv'_in with hvy | hvw
        · exact absurd (by change y ∈ R; rw [← hvy]; exact hv'_R) hyR
        · exact Or.inr (by change w ∈ R; rw [← hvw]; exact hv'_R)
    · obtain ⟨L'', hL'', hz⟩ :=
        hL_reach.exists_getLast_mem_of_mem_sdiff hL₀ (Finset.mem_sdiff.mpr ⟨hw_mem, h2⟩)
      have hzR : L''.getLast (hL''.isPathList hL₀).1 ∈ R := getLast_mem_posaEndpointFinset hL₀ hL''
      rcases Sym2.mem_iff.mp hz with heq | heq
      · exact absurd (heq ▸ hzR) hyR
      · exact Or.inr (by change w ∈ R; rw [← heq]; exact hzR)
  · obtain ⟨L'', hL'', hz⟩ :=
      hL_reach.exists_getLast_mem_of_mem_sdiff hL₀ (Finset.mem_sdiff.mpr ⟨hu_mem, h1⟩)
    have hzR : L''.getLast (hL''.isPathList hL₀).1 ∈ R := getLast_mem_posaEndpointFinset hL₀ hL''
    rcases Sym2.mem_iff.mp hz with heq | heq
    · exact Or.inl (by change u ∈ R; rw [← heq]; exact hzR)
    · exact absurd (heq ▸ hzR) hyR

/-- Pósa's neighborhood bound: for any longest path list `L₀` in a connected non-Hamiltonian
graph on at least `3` vertices, the external neighborhood of `R = posaEndpointFinset G L₀`
satisfies `#(G.externalNeighborFinset R) ≤ 2 * #R - 1`. -/
theorem card_externalNeighborFinset_posaEndpointFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V)
    (hconn : G.Connected) (hnotHam : ¬ G.IsHamiltonian) {L₀ : List V}
    (hL₀ : G.IsPathList L₀) (hlen : L₀.length - 1 = G.longestPathLength) :
    #(G.externalNeighborFinset (posaEndpointFinset G L₀)) ≤ 2 * #(posaEndpointFinset G L₀) - 1 := by
  let R := posaEndpointFinset G L₀
  let n := L₀.length
  have hn_pos : 0 < n := List.length_pos_of_ne_nil hL₀.1
  have hinj_get : Function.Injective (fun i : Fin n ↦ L₀[i]) :=
    List.nodup_iff_injective_getElem.mp hL₀.2.1
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ L₀[i] ∈ R
  let S : Finset ℕ := S₀.image Fin.val
  have hS_image : S₀.image (fun i : Fin n ↦ L₀[i]) = R := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S₀]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp
        (List.mem_toFinset.mp (posaEndpointFinset_subset_toFinset G L₀ hx))
      exact ⟨⟨k, hk⟩, hx, rfl⟩
  have hS_card : #S = #R := by
    rw [Finset.card_image_of_injective S₀ Fin.val_injective,
      ← Finset.card_image_of_injective S₀ hinj_get, hS_image]
  let T₀ : Finset (Fin n) :=
    Finset.univ.filter fun j : Fin n ↦ L₀[j] ∈ G.externalNeighborFinset R
  let T : Finset ℕ := T₀.image Fin.val
  have hT_image : T₀.image (fun j : Fin n ↦ L₀[j]) = G.externalNeighborFinset R := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T₀]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hy
      obtain ⟨j, _, _, hj_eq, _⟩ :=
        exists_index_adj_in_pathList_of_mem_externalNeighborFinset
          hcard hconn hnotHam hL₀ hlen hy
      exact ⟨j, hj_eq ▸ hy, hj_eq⟩
  have hT_card : #T = #(G.externalNeighborFinset R) := by
    rw [Finset.card_image_of_injective T₀ Fin.val_injective,
      ← Finset.card_image_of_injective T₀ hinj_get, hT_image]
  have hT_sub : T ⊆ (S.filter (· < n - 1)).image (· + 1) ∪ S.image (· - 1) := by
    intro j_val hj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T, T₀] at hj
    obtain ⟨j, hj_mem, rfl⟩ := hj
    obtain ⟨j', hj'0, hj'1, hj'_eq, h_adj_R⟩ :=
      exists_index_adj_in_pathList_of_mem_externalNeighborFinset
        hcard hconn hnotHam hL₀ hlen hj_mem
    have hj_eq_j' : j = j' := hinj_get hj'_eq.symm
    subst hj_eq_j'
    rw [Finset.mem_union]
    rcases h_adj_R with h_left | h_right
    · refine Or.inl (Finset.mem_image.mpr ⟨j.val - 1, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Finset.mem_image.mpr ⟨⟨j.val - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_left⟩, rfl⟩
      · omega
      · omega
    · refine Or.inr (Finset.mem_image.mpr ⟨j.val + 1, ?_, ?_⟩)
      · exact Finset.mem_image.mpr ⟨⟨j.val + 1, hj'1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_right⟩, rfl⟩
      · omega
  have hn1_mem_S : n - 1 ∈ S := by
    refine Finset.mem_image.mpr ⟨⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    change L₀[n - 1] ∈ R
    rw [← List.getLast_eq_getElem hL₀.1]
    exact getLast_mem_posaEndpointFinset hL₀ PosaReachable.refl
  have h_ssub : S.filter (· < n - 1) ⊂ S :=
    Finset.filter_ssubset.mpr ⟨n - 1, hn1_mem_S, lt_irrefl (n - 1)⟩
  have h_filter_card : #(S.filter (· < n - 1)) ≤ #S - 1 :=
    Nat.le_sub_one_of_lt (Finset.card_lt_card h_ssub)
  have hS_pos : 1 ≤ #S := Finset.card_pos.mpr ⟨n - 1, hn1_mem_S⟩
  calc
    #(G.externalNeighborFinset R) = #T := hT_card.symm
    _ ≤ #((S.filter (· < n - 1)).image (· + 1) ∪ S.image (· - 1)) := Finset.card_le_card hT_sub
    _ ≤ #((S.filter (· < n - 1)).image (· + 1)) + #(S.image (· - 1)) := Finset.card_union_le _ _
    _ ≤ #(S.filter (· < n - 1)) + #S :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ (#S - 1) + #S := Nat.add_le_add_right h_filter_card #S
    _ = 2 * #R - 1 := by rw [hS_card]; omega

/-- Under the vertex-expansion condition `∀ X, #X ≤ k → 2 * #X ≤ #(G.externalNeighborFinset X)`,
every longest path list `L₀` in a connected non-Hamiltonian graph on at least `3` vertices has
at least `k + 1` reachable rotated endpoints. -/
theorem le_card_posaEndpointFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V)
    (hconn : G.Connected) (hnotHam : ¬ G.IsHamiltonian) {L₀ : List V}
    (hL₀ : G.IsPathList L₀) (hlen : L₀.length - 1 = G.longestPathLength) {k : ℕ}
    (hexp : ∀ X : Finset V, X.card ≤ k → 2 * X.card ≤ #(G.externalNeighborFinset X)) :
    k + 1 ≤ #(posaEndpointFinset G L₀) := by
  by_contra! hlt
  have hle : #(posaEndpointFinset G L₀) ≤ k := by omega
  have hexp_R := hexp (posaEndpointFinset G L₀) hle
  have hbound := card_externalNeighborFinset_posaEndpointFinset_le hcard hconn hnotHam hL₀ hlen
  have hpos : 1 ≤ #(posaEndpointFinset G L₀) := (posaEndpointFinset_nonempty hL₀).card_pos
  omega

end PosaReachabilityAndNeighborhood

/-! ### 3. Pósa's Booster Theorem and Boundary Witness -/

section PosaBoosterTheorem

private lemma isPathList_reverse {V : Type*} {G : SimpleGraph V} {L : List V}
    (hL : G.IsPathList L) : G.IsPathList L.reverse :=
  ⟨List.reverse_ne_nil_iff.mpr hL.1, List.nodup_reverse.mpr hL.2.1,
    List.isChain_reverse.mpr (hL.2.2.imp fun _ _ h ↦ h.symm)⟩

/-- Pósa's booster lemma (integer form): if `G` is a connected non-Hamiltonian finite simple
graph on at least `3` vertices satisfying `#(G.externalNeighborFinset X) ≥ 2 * #X` for every vertex
subset `X` of cardinality at most `k`, then `(k + 1)^2 ≤ 2 * #G.boosterFinset`. -/
theorem posa_booster_card_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V)
    (hconn : G.Connected) (hnotHam : ¬ G.IsHamiltonian) {k : ℕ}
    (hexp : ∀ X : Finset V, X.card ≤ k → 2 * X.card ≤ #(G.externalNeighborFinset X)) :
    (k + 1) ^ 2 ≤ 2 * #G.boosterFinset := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨u₀, v₀, p₀, hp₀, hlen₀⟩ := G.exists_isPath_length_eq_longestPathLength
  let L₀ := p₀.support
  have hL₀ : G.IsPathList L₀ := hp₀.isPathList_support
  have hL₀_len : L₀.length - 1 = G.longestPathLength := by
    simp [L₀, p₀.length_support, hlen₀]
  let R₁ := posaEndpointFinset G L₀
  have hR₁ : k + 1 ≤ #R₁ :=
    le_card_posaEndpointFinset hcard hconn hnotHam hL₀ hL₀_len hexp
  let R₂ : V → Finset V := fun x ↦
    if hx : x ∈ R₁ then
      posaEndpointFinset G (Classical.choose (mem_posaEndpointFinset.mp hx)).reverse
    else ∅
  have hR₂_card : ∀ x ∈ R₁, k + 1 ≤ #(R₂ x) := by
    intro x hx
    have hspec := Classical.choose_spec (mem_posaEndpointFinset.mp hx)
    have hLₓ_reach : PosaReachable G L₀ (Classical.choose (mem_posaEndpointFinset.mp hx)) :=
      Classical.choose hspec
    have hLₓ : G.IsPathList (Classical.choose (mem_posaEndpointFinset.mp hx)) :=
      hLₓ_reach.isPathList hL₀
    have hLₓ_rev : G.IsPathList (Classical.choose (mem_posaEndpointFinset.mp hx)).reverse :=
      isPathList_reverse hLₓ
    have hLₓ_rev_len :
        (Classical.choose (mem_posaEndpointFinset.mp hx)).reverse.length - 1 =
          G.longestPathLength := by
      rw [List.length_reverse, hLₓ_reach.length_eq, hL₀_len]
    simpa [R₂, hx] using
      le_card_posaEndpointFinset hcard hconn hnotHam hLₓ_rev hLₓ_rev_len hexp
  let P : Finset (Σ _ : V, V) := R₁.sigma R₂
  have hP_card : (k + 1) ^ 2 ≤ #P := by
    calc
      (k + 1) ^ 2 = (k + 1) * (k + 1) := sq (k + 1)
      _ ≤ #R₁ * (k + 1) := Nat.mul_le_mul_right (k + 1) hR₁
      _ = ∑ _x ∈ R₁, (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R₁, #(R₂ x) := Finset.sum_le_sum hR₂_card
      _ = #P := (Finset.card_sigma R₁ R₂).symm
  let f : (Σ _ : V, V) → Sym2 V := fun q ↦ s(q.1, q.2)
  have hf_mem : ∀ q ∈ P, f q ∈ G.boosterFinset := by
    intro ⟨x, y⟩ hq
    rw [Finset.mem_sigma] at hq
    rcases hq with ⟨hx, hy⟩
    have hspec_x := Classical.choose_spec (mem_posaEndpointFinset.mp hx)
    have hLₓ_reach : PosaReachable G L₀ (Classical.choose (mem_posaEndpointFinset.mp hx)) :=
      Classical.choose hspec_x
    have hLₓ_last :
        (Classical.choose (mem_posaEndpointFinset.mp hx)).getLast
          (Classical.choose (Classical.choose_spec hspec_x)) = x :=
      Classical.choose_spec (Classical.choose_spec hspec_x)
    have hLₓ : G.IsPathList (Classical.choose (mem_posaEndpointFinset.mp hx)) :=
      hLₓ_reach.isPathList hL₀
    have hLₓ_rev : G.IsPathList (Classical.choose (mem_posaEndpointFinset.mp hx)).reverse :=
      isPathList_reverse hLₓ
    have hy' : y ∈ posaEndpointFinset G
        (Classical.choose (mem_posaEndpointFinset.mp hx)).reverse := by
      simpa [R₂, hx] using hy
    obtain ⟨L_y, hL_y_reach, hne_y, hlast_y⟩ := mem_posaEndpointFinset.mp hy'
    have hL_y : G.IsPathList L_y := hL_y_reach.isPathList hLₓ_rev
    have hL_y_len : L_y.length - 1 = G.longestPathLength := by
      rw [hL_y_reach.length_eq, List.length_reverse, hLₓ_reach.length_eq, hL₀_len]
    have hL_y_head : L_y.head hL_y.1 = x := by
      rw [hL_y_reach.head_eq hLₓ_rev, List.head_reverse]
      exact hLₓ_last
    have hL_y_last : L_y.getLast hL_y.1 = y := hlast_y
    have hboost := isBooster_mk_of_longestPath hcard hconn hnotHam hL_y hL_y_len
    rw [hL_y_head, hL_y_last] at hboost
    exact (G.mem_boosterFinset).mpr hboost
  have hfiber : ∀ e ∈ G.boosterFinset, #(P.filter fun q ↦ f q = e) ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      have hsub : (P.filter fun q ↦ f q = s(a, b)) ⊆ ({⟨a, b⟩, ⟨b, a⟩} : Finset (Σ _ : V, V)) := by
        intro ⟨x, y⟩ hq
        rw [Finset.mem_filter] at hq
        have heq : s(x, y) = s(a, b) := hq.2
        rw [Sym2.eq_iff] at heq
        simp only [Finset.mem_insert, Finset.mem_singleton, Sigma.mk.inj_iff]
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, HEq.rfl⟩
        · exact Or.inr ⟨rfl, HEq.rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hP_le : #P ≤ 2 * #G.boosterFinset := by
    calc
      #P = ∑ e ∈ G.boosterFinset, #(P.filter fun q ↦ f q = e) :=
        Finset.card_eq_sum_card_fiberwise hf_mem
      _ ≤ ∑ _e ∈ G.boosterFinset, 2 := Finset.sum_le_sum hfiber
      _ = #G.boosterFinset * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * #G.boosterFinset := Nat.mul_comm _ _
  exact hP_card.trans hP_le

/-- Pósa's booster lemma (real-valued form): if `G` is a connected non-Hamiltonian finite simple
graph on at least `3` vertices satisfying `#(G.externalNeighborFinset X) ≥ 2 * #X` for every vertex
subset `X` of cardinality at most `k`, then `(k + 1)^2 / 2 ≤ #G.boosterFinset`. -/
theorem posa_booster_card_ge_real {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V)
    (hconn : G.Connected) (hnotHam : ¬ G.IsHamiltonian) {k : ℕ}
    (hexp : ∀ X : Finset V, X.card ≤ k → 2 * X.card ≤ #(G.externalNeighborFinset X)) :
    ((k + 1 : ℝ) ^ 2 / 2) ≤ (G.boosterFinset.card : ℝ) := by
  have hnat : ((k + 1 : ℕ) ^ 2 : ℝ) ≤ ((2 * #G.boosterFinset : ℕ) : ℝ) := by
    exact_mod_cast posa_booster_card_ge hcard hconn hnotHam hexp
  push_cast at hnat
  linarith

private lemma three_le_card_of_connected_of_expand {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k)
    (hexp : ∀ X : Finset V, X.card ≤ k → 2 * X.card ≤ #(G.externalNeighborFinset X)) :
    3 ≤ Fintype.card V := by
  obtain ⟨v⟩ := hconn.nonempty
  have hexp_v : 2 ≤ #(G.externalNeighborFinset {v}) := by
    simpa using hexp {v} (by simpa using hk)
  have hle := G.card_externalNeighborFinset_le {v}
  simp only [Finset.card_singleton] at hle
  omega

/-- Pósa's booster lemma for positive expansion parameter `1 ≤ k` (integer form), where `3 ≤ |V|`
follows automatically from connectedness and singleton expansion. -/
theorem posa_booster_card_ge_of_one_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hnotHam : ¬ G.IsHamiltonian) {k : ℕ} (hk : 1 ≤ k)
    (hexp : ∀ X : Finset V, X.card ≤ k → 2 * X.card ≤ #(G.externalNeighborFinset X)) :
    (k + 1) ^ 2 ≤ 2 * #G.boosterFinset :=
  posa_booster_card_ge (three_le_card_of_connected_of_expand hconn hk hexp) hconn hnotHam hexp

/-- Pósa's booster lemma for positive expansion parameter `1 ≤ k` (real-valued form), where
`3 ≤ |V|` follows automatically from connectedness and singleton expansion. -/
theorem posa_booster_card_ge_real_of_one_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hnotHam : ¬ G.IsHamiltonian) {k : ℕ} (hk : 1 ≤ k)
    (hexp : ∀ X : Finset V, X.card ≤ k → 2 * X.card ≤ #(G.externalNeighborFinset X)) :
    ((k + 1 : ℝ) ^ 2 / 2) ≤ (G.boosterFinset.card : ℝ) :=
  posa_booster_card_ge_real (three_le_card_of_connected_of_expand hconn hk hexp) hconn hnotHam hexp

/-- Boundary witness on `Fin 2` for `k = 0`: the complete graph `⊤` on `2` vertices is connected,
non-Hamiltonian, and vacuously satisfies the `k = 0` external-neighborhood expansion condition,
yet has `0 < (0 + 1)^2 / 2` boosters. -/
theorem posa_k2_boundary_witness :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      ¬ (⊤ : SimpleGraph (Fin 2)).IsHamiltonian ∧
      (∀ X : Finset (Fin 2),
        X.card ≤ 0 → 2 * X.card ≤ #((⊤ : SimpleGraph (Fin 2)).externalNeighborFinset X)) ∧
      (((⊤ : SimpleGraph (Fin 2)).boosterFinset.card : ℝ) < (0 + 1 : ℝ) ^ 2 / 2) := by
  refine ⟨SimpleGraph.connected_top,
    SimpleGraph.not_isHamiltonian_of_card_eq_two (Fintype.card_fin 2), ?_, ?_⟩
  · intro X hX
    obtain rfl := Finset.card_eq_zero.mp (Nat.le_zero.mp hX)
    simp
  · have hemp : (⊤ : SimpleGraph (Fin 2)).boosterFinset = ∅ := by
      ext e
      simp only [mem_boosterFinset, Finset.notMem_empty, iff_false]
      intro h
      induction e using Sym2.ind with
      | _ u v =>
        rw [isBooster_mk] at h
        exact h.2.1 (by simp [h.1])
    rw [hemp, Finset.card_empty]
    norm_num

end PosaBoosterTheorem

end SimpleGraph
