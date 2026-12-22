module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Order.Closure
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Hamiltonian Stability, Bondy–Chvátal Closure, and Degree Theorems

This module develops the Bondy–Chvátal closure theory for Hamiltonian simple graphs on finite
vertex types, establishes single-pair and closure-level Hamiltonicity invariance, proves the
degree criteria of Chvátal, Pósa, Ore, and Dirac (for cycles and paths), and gives five-vertex
sharpness and hierarchy separation witnesses.

## Main declarations

* `SimpleGraph.sub_two_sub_val_lt`, `SimpleGraph.val_add_one_lt_of_two_mul_eq_sub_one`:
  arithmetic `Fin n` index bounds for Chvátal's and Pósa's degree-sequence conditions.
* `SimpleGraph.isHamiltonian_sup_edge_iff_ncard`, `SimpleGraph.isHamiltonian_sup_edge_iff`:
  Bondy–Chvátal single-pair stability showing that adjoining `{u, v}` preserves Hamiltonicity on
  `3 ≤ Fintype.card V` when the endpoint degrees sum to at least `Fintype.card V`.
* `SimpleGraph.IsBondyChvatalClosed`, `SimpleGraph.bondyChvatalStep`,
  `SimpleGraph.bondyChvatalClosure`: Bondy–Chvátal closed graphs, the one-step augmentation
  operator, and the canonical closure operator on `SimpleGraph V`.
* `SimpleGraph.isBondyChvatalClosed_bondyChvatalClosure`, `SimpleGraph.bondyChvatalClosure_le_iff`,
  `SimpleGraph.bondyChvatalClosure_map_equiv`, `SimpleGraph.bondyChvatalClosure_iso_equiv`,
  `SimpleGraph.bondyChvatalClosure_bondyChvatalStep`,
  `SimpleGraph.iterate_bondyChvatalStep_eq_bondyChvatalClosure`,
  `SimpleGraph.isHamiltonian_bondyChvatalClosure_iff`,
  `SimpleGraph.isHamiltonian_of_bondyChvatalClosure_eq_top`: closure laws, isomorphism covariance,
  stabilization in `(Fintype.card V).choose 2` steps, and Hamiltonicity invariance.
* `SimpleGraph.bondyChvatalClosure_eq_top_of_chvatal`, `SimpleGraph.isHamiltonian_of_chvatal`,
  `SimpleGraph.bondyChvatalClosure_eq_top_of_posa`, `SimpleGraph.isHamiltonian_of_posa`,
  `SimpleGraph.bondyChvatalStep_eq_top_of_ore`, `SimpleGraph.bondyChvatalClosure_eq_top_of_ore`,
  `SimpleGraph.isHamiltonian_of_ore`, `SimpleGraph.isHamiltonian_of_dirac`,
  `SimpleGraph.exists_isHamiltonian_walk_of_ore`: Chvátal's, Pósa's, Ore's, and Dirac's theorems.
* `SimpleGraph.k23Graph`, `SimpleGraph.chvatalFiveGraph`: five-vertex sharpness witnesses.

## Source correspondence

* `thm:sg_bondy_chvatal_step`: `SimpleGraph.isHamiltonian_sup_edge_iff_ncard`,
  `SimpleGraph.isHamiltonian_sup_edge_iff`
* `def:sg_bondy_chvatal_closure`: `SimpleGraph.IsBondyChvatalClosed`,
  `SimpleGraph.isBondyChvatalClosed_def`, `SimpleGraph.isBondyChvatalClosed_iff`,
  `SimpleGraph.isBondyChvatalClosed_iff_degree`, `SimpleGraph.bondyChvatalStep`,
  `SimpleGraph.bondyChvatalStep_def`, `SimpleGraph.bondyChvatalStep_adj`,
  `SimpleGraph.bondyChvatalStep_adj_iff_degree`, `SimpleGraph.bondyChvatalClosure`,
  `SimpleGraph.bondyChvatalClosure_def`, `SimpleGraph.bondyChvatalClosure_apply_eq_sInf`
* `thm:sg_bondy_chvatal_closure`: `SimpleGraph.isBondyChvatalClosed_top`,
  `SimpleGraph.isBondyChvatalClosed_sInf`, `SimpleGraph.le_bondyChvatalStep`,
  `SimpleGraph.bondyChvatalStep_mono`, `SimpleGraph.bondyChvatalStep_eq_self_iff`,
  `SimpleGraph.isBondyChvatalClosed_bondyChvatalClosure`, `SimpleGraph.le_bondyChvatalClosure`,
  `SimpleGraph.bondyChvatalClosure_le_of_isBondyChvatalClosed`,
  `SimpleGraph.bondyChvatalClosure_le_iff`, `SimpleGraph.bondyChvatalClosure_mono`,
  `SimpleGraph.bondyChvatalClosure_idem`, `SimpleGraph.bondyChvatalClosure_eq_self_iff`,
  `SimpleGraph.bondyChvatalClosure_top`, `SimpleGraph.Iso.isBondyChvatalClosed_iff`,
  `SimpleGraph.isBondyChvatalClosed_comap_equiv`, `SimpleGraph.isBondyChvatalClosed_map_equiv`,
  `SimpleGraph.bondyChvatalStep_comap_equiv`, `SimpleGraph.bondyChvatalStep_map_equiv`,
  `SimpleGraph.bondyChvatalClosure_comap_equiv`, `SimpleGraph.bondyChvatalClosure_map_equiv`,
  `SimpleGraph.bondyChvatalClosureIso`, `SimpleGraph.bondyChvatalClosure_iso_equiv`,
  `SimpleGraph.bondyChvatalStep_le_bondyChvatalClosure`,
  `SimpleGraph.bondyChvatalClosure_bondyChvatalStep`,
  `SimpleGraph.iterate_bondyChvatalStep_eq_bondyChvatalClosure`,
  `SimpleGraph.isHamiltonian_bondyChvatalClosure_iff`,
  `SimpleGraph.isHamiltonian_of_bondyChvatalClosure_eq_top`
* `thm:sg_chvatal_posa_ore_dirac`: `SimpleGraph.bondyChvatalClosure_eq_top_of_chvatal`,
  `SimpleGraph.isHamiltonian_of_chvatal`, `SimpleGraph.bondyChvatalClosure_eq_top_of_posa`,
  `SimpleGraph.isHamiltonian_of_posa`, `SimpleGraph.bondyChvatalStep_eq_top_of_ore`,
  `SimpleGraph.bondyChvatalClosure_eq_top_of_ore`, `SimpleGraph.isHamiltonian_of_ore`,
  `SimpleGraph.isHamiltonian_of_dirac`, `SimpleGraph.exists_isHamiltonian_walk_of_ore`
* `rem:sg_witnesses_and_sharpness`: `SimpleGraph.k23Graph`, `SimpleGraph.k23Graph_def`,
  `SimpleGraph.k23Graph_adj`, `SimpleGraph.two_le_degree_k23Graph`,
  `SimpleGraph.exists_degree_eq_two_k23Graph`, `SimpleGraph.degree_add_degree_k23Graph_of_not_adj`,
  `SimpleGraph.not_isBondyChvatalClosed_k23Graph`, `SimpleGraph.bondyChvatalClosure_k23Graph`,
  `SimpleGraph.bondyChvatalClosure_k23Graph_ne_top`, `SimpleGraph.not_isHamiltonian_k23Graph`,
  `SimpleGraph.chvatalFiveGraph`, `SimpleGraph.chvatalFiveGraph_def`,
  `SimpleGraph.chvatalFiveGraph_adj`, `SimpleGraph.not_adj_chvatalFiveGraph_zero_one`,
  `SimpleGraph.degree_zero_add_degree_one_chvatalFiveGraph`,
  `SimpleGraph.not_dirac_chvatalFiveGraph`, `SimpleGraph.not_ore_chvatalFiveGraph`,
  `SimpleGraph.not_isBondyChvatalClosed_chvatalFiveGraph`,
  `SimpleGraph.bondyChvatalStep_chvatalFiveGraph_ne_top`,
  `SimpleGraph.iterate_two_bondyChvatalStep_chvatalFiveGraph`,
  `SimpleGraph.bondyChvatalClosure_chvatalFiveGraph`,
  `SimpleGraph.isHamiltonian_chvatalFiveGraph`,
  `SimpleGraph.exists_isBondyChvatalClosed_and_not_fin5`
-/

@[expose] public section
open Finset Function

namespace SimpleGraph

/-- For `3 ≤ n` and `k : Fin n`, the dual Chvátal index `n - 2 - k.val` lies strictly below `n`. -/
theorem sub_two_sub_val_lt {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : n - 2 - k.val < n := by omega

/-- If `2 * (k.val + 1) = n - 1` for `k : Fin n`, then `k.val + 1 < n`. -/
theorem val_add_one_lt_of_two_mul_eq_sub_one {n : ℕ} {k : Fin n} (hk : 2 * (k.val + 1) = n - 1) :
    k.val + 1 < n := by omega

private lemma edges_subset_of_notMem_edge {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : (G ⊔ edge u v).Walk x y) (he : s(u, v) ∉ p.edges) :
    ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e hep ↦ by
  have hsup := p.edges_subset_edgeSet hep
  induction e using Sym2.ind with
  | mk a b =>
    rw [mem_edgeSet, sup_adj, edge_adj] at hsup
    rcases hsup with hab | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact hab
    · exact (he hep).elim
    · rw [Sym2.eq_swap] at hep; exact (he hep).elim

section BondyChvatalStepTheorem
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma isHamiltonian_or_exists_walk_of_sup_edge {G : SimpleGraph V} {u v : V}
    (hn : 3 ≤ Fintype.card V) (hH : (G ⊔ edge u v).IsHamiltonian) :
    G.IsHamiltonian ∨ ∃ p : G.Walk u v, p.IsHamiltonian := by
  obtain ⟨a, c, hc⟩ := hH (by omega)
  by_cases he : s(u, v) ∈ c.edges
  · right
    have hv_mem : v ∈ c.support := hc.mem_support v
    let c' := c.rotate v hv_mem
    have hc' : c'.IsHamiltonianCycle := hc.rotate hv_mem
    have he' : s(v, u) ∈ c'.edges := by
      rw [Sym2.eq_swap]; exact (c.rotate_edges v hv_mem).mem_iff.mpr he
    rcases hc'.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges he' with
      hsnd | hpen
    · have hnd := hc'.isCycle.edges_nodup
      rw [← c'.cons_tail_eq hc'.not_nil, Walk.edges_cons, List.nodup_cons] at hnd
      have hnotmem : s(u, v) ∉ c'.tail.edges :=
        (by rw [← hsnd, Sym2.eq_swap] : s(u, v) = s(v, c'.snd)) ▸ hnd.1
      let p₀ : (G ⊔ edge u v).Walk u v := c'.tail.copy hsnd.symm rfl
      have htr := edges_subset_of_notMem_edge p₀ (by rwa [Walk.edges_copy])
      exact ⟨p₀.transfer G htr, (hc'.isHamiltonian_tail.copy hsnd.symm rfl).transfer htr⟩
    · have hnd := hc'.isCycle.edges_nodup
      rw [← c'.concat_dropLast (c'.adj_penultimate hc'.not_nil), Walk.edges_concat,
        List.nodup_concat] at hnd
      have hnotmem : s(u, v) ∉ c'.dropLast.edges :=
        (by rw [← hpen] : s(u, v) = s(c'.penultimate, v)) ▸ hnd.1
      let p₀ : (G ⊔ edge u v).Walk u v := c'.dropLast.reverse.copy hpen.symm rfl
      have htr := edges_subset_of_notMem_edge p₀
        (by rwa [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse])
      exact ⟨p₀.transfer G htr,
        (hc'.isHamiltonian_dropLast.reverse.copy hpen.symm rfl).transfer htr⟩
  · exact .inl ((hc.transfer (edges_subset_of_notMem_edge c he)).isHamiltonian)

private lemma isHamiltonian_of_walk_ncard_sum {G : SimpleGraph V} {u v : V}
    (hn : 3 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (p : G.Walk u v) (hp : p.IsHamiltonian) : G.IsHamiltonian := by
  classical
  have hpath : p.IsPath := hp.isPath
  have hlen : p.length = Fintype.card V - 1 := hp.length_eq
  let m := p.length
  have hm_eq : m = Fintype.card V - 1 := hlen
  let A : Finset (Fin m) := univ.filter fun i ↦ G.Adj u (p.getVert (i.val + 1))
  let B : Finset (Fin m) := univ.filter fun i ↦ G.Adj (p.getVert i.val) v
  have hcardA : (G.neighborSet u).ncard = #A := by
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun i _ ↦ p.getVert (i.val + 1))
      (fun i hi ↦ by rw [mem_neighborFinset]; exact (mem_filter.mp hi).2)
      (fun i _ j _ hij ↦ ?_) fun w hw ↦ ?_
    · have h1 : i.val + 1 ∈ {k | k ≤ p.length} := by dsimp; omega
      have h2 : j.val + 1 ∈ {k | k ≤ p.length} := by dsimp; omega
      have heq := hpath.getVert_injOn h1 h2 hij; exact Fin.ext (by omega)
    · rw [mem_neighborFinset] at hw
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
      have hk0 : k ≠ 0 := by rintro rfl; exact G.irrefl (Walk.getVert_zero p ▸ hw)
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      exact ⟨⟨k - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simpa [Nat.sub_add_cancel hk1]⟩,
        by simp [Nat.sub_add_cancel hk1]⟩
  have hcardB : (G.neighborSet v).ncard = #B := by
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun i _ ↦ p.getVert i.val)
      (fun i hi ↦ by rw [mem_neighborFinset]; exact ((mem_filter.mp hi).2).symm)
      (fun i _ j _ hij ↦ Fin.ext (hpath.getVert_injOn i.isLt.le j.isLt.le hij)) fun w hw ↦ ?_
    rw [mem_neighborFinset] at hw
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
    have hk_lt : k < m := by
      rcases hk.eq_or_lt with rfl | hlt
      · rw [Walk.getVert_length] at hw; exact (G.irrefl hw).elim
      · exact hlt
    exact ⟨⟨k, hk_lt⟩, mem_filter.mpr ⟨mem_univ _, hw.symm⟩, rfl⟩
  have hinter_pos : 0 < #(A ∩ B) := by
    have hunion : #(A ∪ B) ≤ m := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin m)
    have hsum := card_union_add_card_inter A B; omega
  obtain ⟨i, hiAB⟩ := Finset.card_pos.mp hinter_pos
  rw [mem_inter, mem_filter, mem_filter] at hiAB
  have hi_le : i.val ≤ p.length := i.isLt.le
  have hip1_le : i.val + 1 ≤ p.length := i.isLt
  have hdisj : (p.take i.val).support.Disjoint (p.drop (i.val + 1)).support := by
    have hnd := hpath.support_nodup
    rw [← List.take_append_drop (i.val + 1) p.support, List.nodup_append'] at hnd
    intro w hwP hwQ; rw [Walk.support_take] at hwP
    rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hip1_le] at hwQ
    exact hnd.2.2 hwP hwQ
  have hne_sym : s(u, p.getVert (i.val + 1)) ≠ s(v, p.getVert i.val) := fun hsym ↦ by
    rcases Sym2.eq_iff.mp hsym with ⟨huv_eq, _⟩ | ⟨hu_eq, hv_eq⟩
    · have hu0 : p.getVert 0 = p.getVert p.length := by simpa using huv_eq
      have := hpath.getVert_injOn (Nat.zero_le p.length) (Nat.le_refl p.length) hu0; omega
    · have := (hpath.getVert_eq_start_iff hi_le).mp hu_eq.symm
      have := (hpath.getVert_eq_end_iff hip1_le).mp hv_eq; omega
  let cyc : G.Walk u u := Walk.cons hiAB.1.2
    ((p.drop (i.val + 1)).append (Walk.cons hiAB.2.2.symm (p.take i.val).reverse))
  have hcyc : cyc.IsCycle :=
    (hpath.take i.val).isCycle_cons_append_cons_reverse (hpath.drop (i.val + 1)) hdisj
      hiAB.1.2 hiAB.2.2.symm hne_sym
  have hcyc_len : cyc.length = Fintype.card V := by
    simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_reverse,
      Walk.take_length, Walk.drop_length]
    have : i.val ⊓ p.length = i.val := Nat.min_eq_left hi_le; omega
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, hcyc_len⟩).isHamiltonian

/-- **Bondy–Chvátal single-pair stability** (neighborhood-cardinality form): on `3 ≤ card V`, if
`Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard`, then adjoining `{u, v}`
preserves Hamiltonicity (generalizing `u ≠ v`, since `SimpleGraph.edge u u = ⊥`). -/
theorem isHamiltonian_sup_edge_iff_ncard {G : SimpleGraph V} {u v : V} (hn : 3 ≤ Fintype.card V)
    (hdeg : Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    (G ⊔ edge u v).IsHamiltonian ↔ G.IsHamiltonian :=
  ⟨fun hH ↦ (isHamiltonian_or_exists_walk_of_sup_edge hn hH).elim id fun ⟨p, hp⟩ ↦
    isHamiltonian_of_walk_ncard_sum hn hdeg p hp, fun hG ↦ hG.mono le_sup_left⟩

/-- **Bondy–Chvátal single-pair stability**: on `3 ≤ Fintype.card V`, if
`Fintype.card V ≤ G.degree u + G.degree v`, then `G ⊔ SimpleGraph.edge u v` is Hamiltonian if and
only if `G` is Hamiltonian (generalizing `u ≠ v` since `edge u u = ⊥`). -/
theorem isHamiltonian_sup_edge_iff {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hn : 3 ≤ Fintype.card V) (hdeg : Fintype.card V ≤ G.degree u + G.degree v) :
    (G ⊔ edge u v).IsHamiltonian ↔ G.IsHamiltonian := by
  apply isHamiltonian_sup_edge_iff_ncard hn; rwa [ncard_neighborSet, ncard_neighborSet]

end BondyChvatalStepTheorem

section BondyChvatalClosure
variable {V : Type*} [Fintype V]

/-- A simple graph `G` on a finite vertex type `V` is *Bondy–Chvátal closed* if any two distinct
vertices whose neighborhood cardinalities sum to at least `Fintype.card V` are adjacent in `G`. -/
def IsBondyChvatalClosed (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard →
    G.Adj u v

/-- Definitional expansion of `SimpleGraph.IsBondyChvatalClosed`. -/
theorem isBondyChvatalClosed_def (G : SimpleGraph V) : G.IsBondyChvatalClosed = (∀ ⦃u v : V⦄,
    u ≠ v → Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard → G.Adj u v) := rfl

/-- Logical characterization of `SimpleGraph.IsBondyChvatalClosed`. -/
@[grind =]
theorem isBondyChvatalClosed_iff (G : SimpleGraph V) : G.IsBondyChvatalClosed ↔ ∀ ⦃u v : V⦄,
    u ≠ v → Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard → G.Adj u v := .rfl

/-- Characterization of `SimpleGraph.IsBondyChvatalClosed` in terms of `SimpleGraph.degree`. -/
theorem isBondyChvatalClosed_iff_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBondyChvatalClosed ↔
      ∀ ⦃u v : V⦄, u ≠ v → Fintype.card V ≤ G.degree u + G.degree v → G.Adj u v := by
  simp_rw [isBondyChvatalClosed_iff, ncard_neighborSet]

/-- The complete graph `⊤` on a finite vertex type is Bondy–Chvátal closed. -/
@[simp] theorem isBondyChvatalClosed_top : (⊤ : SimpleGraph V).IsBondyChvatalClosed :=
  fun _ _ huv _ ↦ (top_adj _ _).mpr huv

/-- Arbitrary infima of Bondy–Chvátal closed spanning graphs are Bondy–Chvátal closed. -/
theorem isBondyChvatalClosed_sInf {S : Set (SimpleGraph V)}
    (hS : ∀ H ∈ S, H.IsBondyChvatalClosed) : (sInf S).IsBondyChvatalClosed := fun u v huv hdeg ↦
  sInf_adj.mpr ⟨fun H hHS ↦ hS H hHS huv (hdeg.trans (Nat.add_le_add
    (Set.ncard_le_ncard (neighborSet_mono (sInf_le hHS) u))
    (Set.ncard_le_ncard (neighborSet_mono (sInf_le hHS) v)))), huv⟩

/-- The *one-step Bondy–Chvátal augmentation* of `G`, in which distinct vertices `u` and `v` are
adjacent iff they are adjacent in `G` or their neighborhood sizes sum to at least `card V`. -/
def bondyChvatalStep (G : SimpleGraph V) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧ (G.Adj u v ∨ Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard)
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp Adj.symm (by rw [add_comm]; exact id)⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `SimpleGraph.bondyChvatalStep`. -/
theorem bondyChvatalStep_def (G : SimpleGraph V) : G.bondyChvatalStep = SimpleGraph.mk
    (fun u v ↦ u ≠ v ∧
      (G.Adj u v ∨ Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard))
    ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Adj.symm (by rw [add_comm]; exact id)⟩⟩
    ⟨fun _ h ↦ h.1 rfl⟩ := rfl

/-- Adjacency characterization of `SimpleGraph.bondyChvatalStep`. -/
@[simp, grind =] theorem bondyChvatalStep_adj (G : SimpleGraph V) (u v : V) :
    G.bondyChvatalStep.Adj u v ↔
      u ≠ v ∧ (G.Adj u v ∨ Fintype.card V ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) :=
  Iff.rfl

/-- Adjacency in `G.bondyChvatalStep` expressed in terms of `G.degree`. -/
theorem bondyChvatalStep_adj_iff_degree (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.bondyChvatalStep.Adj u v ↔
      u ≠ v ∧ (G.Adj u v ∨ Fintype.card V ≤ G.degree u + G.degree v) := by
  rw [bondyChvatalStep_adj, ncard_neighborSet, ncard_neighborSet]

/-- Decidable adjacency on `G.bondyChvatalStep` induced by decidable equality and adjacency. -/
instance instDecidableRelBondyChvatalStep [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel G.bondyChvatalStep.Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ (G.Adj u v ∨ Fintype.card V ≤ G.degree u + G.degree v))
    (bondyChvatalStep_adj_iff_degree G u v).symm

/-- Every simple graph is a spanning subgraph of its one-step Bondy–Chvátal augmentation. -/
theorem le_bondyChvatalStep (G : SimpleGraph V) : G ≤ G.bondyChvatalStep :=
  fun _ _ hadj ↦ ⟨G.ne_of_adj hadj, .inl hadj⟩

/-- The one-step Bondy–Chvátal operator is monotone on `SimpleGraph V`. -/
@[gcongr, mono]
theorem bondyChvatalStep_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₁.bondyChvatalStep ≤ G₂.bondyChvatalStep := fun u v huv ↦ by
  rw [bondyChvatalStep_adj] at huv ⊢
  exact ⟨huv.1, huv.2.imp (fun hadj ↦ h hadj) fun hdeg ↦ hdeg.trans (Nat.add_le_add
    (Set.ncard_le_ncard (neighborSet_mono h u)) (Set.ncard_le_ncard (neighborSet_mono h v)))⟩

/-- Fixed points of `SimpleGraph.bondyChvatalStep` are precisely Bondy–Chvátal closed graphs. -/
@[simp] theorem bondyChvatalStep_eq_self_iff (G : SimpleGraph V) :
    G.bondyChvatalStep = G ↔ G.IsBondyChvatalClosed :=
  ⟨fun heq _ _ huv hdeg ↦ heq ▸ (bondyChvatalStep_adj G _ _).mpr ⟨huv, .inr hdeg⟩,
    fun hcl ↦ le_antisymm (fun _ _ h ↦ h.2.elim id (hcl h.1)) G.le_bondyChvatalStep⟩

/-- The one-step Bondy–Chvátal augmentation of the complete graph `⊤` is `⊤`. -/
@[simp] theorem bondyChvatalStep_top : (⊤ : SimpleGraph V).bondyChvatalStep = ⊤ :=
  (bondyChvatalStep_eq_self_iff ⊤).mpr isBondyChvatalClosed_top

/-- The canonical *Bondy–Chvátal closure* operator on `SimpleGraph V`, associated to the
complete-infimum-closed predicate `IsBondyChvatalClosed`. -/
noncomputable def bondyChvatalClosure : ClosureOperator (SimpleGraph V) :=
  ClosureOperator.ofCompletePred IsBondyChvatalClosed fun _ hS ↦ isBondyChvatalClosed_sInf hS

/-- Definitional expansion of `SimpleGraph.bondyChvatalClosure`. -/
theorem bondyChvatalClosure_def : (bondyChvatalClosure (V := V)) =
    ClosureOperator.ofCompletePred IsBondyChvatalClosed
      (fun _ hS ↦ isBondyChvatalClosed_sInf hS) := rfl

/-- `bondyChvatalClosure G` equals the infimum of all Bondy–Chvátal closed spanning supergraphs. -/
theorem bondyChvatalClosure_apply_eq_sInf (G : SimpleGraph V) :
    bondyChvatalClosure G = sInf {H : SimpleGraph V | G ≤ H ∧ H.IsBondyChvatalClosed} :=
  le_antisymm (le_sInf fun _ ⟨hGH, hH⟩ ↦ bondyChvatalClosure.closure_min hGH hH)
    (sInf_le ⟨bondyChvatalClosure.le_closure G, bondyChvatalClosure.isClosed_closure G⟩)

/-- For every graph `G`, `bondyChvatalClosure G` is Bondy–Chvátal closed. -/
@[simp] theorem isBondyChvatalClosed_bondyChvatalClosure (G : SimpleGraph V) :
    (bondyChvatalClosure G).IsBondyChvatalClosed := bondyChvatalClosure.isClosed_closure G

/-- Extensivity of the Bondy–Chvátal closure: `G ≤ bondyChvatalClosure G`. -/
theorem le_bondyChvatalClosure (G : SimpleGraph V) : G ≤ bondyChvatalClosure G :=
  bondyChvatalClosure.le_closure G

/-- Minimality of the Bondy–Chvátal closure among Bondy–Chvátal closed supergraphs of `G`. -/
theorem bondyChvatalClosure_le_of_isBondyChvatalClosed {G H : SimpleGraph V} (hGH : G ≤ H)
    (hH : H.IsBondyChvatalClosed) : bondyChvatalClosure G ≤ H :=
  bondyChvatalClosure.closure_min hGH hH

/-- Universal property of `bondyChvatalClosure` with respect to Bondy–Chvátal closed graphs. -/
theorem bondyChvatalClosure_le_iff {G H : SimpleGraph V} (hH : H.IsBondyChvatalClosed) :
    bondyChvatalClosure G ≤ H ↔ G ≤ H := ClosureOperator.IsClosed.closure_le_iff hH

/-- Monotonicity of `bondyChvatalClosure`. -/
@[gcongr, mono] theorem bondyChvatalClosure_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    bondyChvatalClosure G₁ ≤ bondyChvatalClosure G₂ := bondyChvatalClosure.monotone h

/-- Idempotence of `bondyChvatalClosure` (`simp` normalizes via `ClosureOperator.idempotent`). -/
theorem bondyChvatalClosure_idem (G : SimpleGraph V) :
    bondyChvatalClosure (bondyChvatalClosure G) = bondyChvatalClosure G :=
  bondyChvatalClosure.idempotent G

/-- A graph equals its Bondy–Chvátal closure if and only if it is Bondy–Chvátal closed. -/
@[simp] theorem bondyChvatalClosure_eq_self_iff (G : SimpleGraph V) :
    bondyChvatalClosure G = G ↔ G.IsBondyChvatalClosed :=
  (bondyChvatalClosure.isClosed_iff (x := G)).symm

/-- The Bondy–Chvátal closure of `⊤` is `⊤` (`ClosureOperator.closure_top` is `@[simp]`). -/
theorem bondyChvatalClosure_top : bondyChvatalClosure (⊤ : SimpleGraph V) = ⊤ :=
  bondyChvatalClosure.closure_top

/-- One step of Bondy–Chvátal augmentation stays inside the Bondy–Chvátal closure. -/
theorem bondyChvatalStep_le_bondyChvatalClosure (G : SimpleGraph V) :
    G.bondyChvatalStep ≤ bondyChvatalClosure G :=
  (bondyChvatalStep_mono (le_bondyChvatalClosure G)).trans_eq
    ((bondyChvatalStep_eq_self_iff _).mpr (isBondyChvatalClosed_bondyChvatalClosure G))

/-- Applying `bondyChvatalClosure` after `bondyChvatalStep` yields the same closure. -/
@[simp] theorem bondyChvatalClosure_bondyChvatalStep (G : SimpleGraph V) :
    bondyChvatalClosure G.bondyChvatalStep = bondyChvatalClosure G :=
  le_antisymm (bondyChvatalClosure_le_of_isBondyChvatalClosed
    (bondyChvatalStep_le_bondyChvatalClosure G) (isBondyChvatalClosed_bondyChvatalClosure G))
    (bondyChvatalClosure_mono G.le_bondyChvatalStep)

/-- Iterating `bondyChvatalStep` stays bounded above by `bondyChvatalClosure G`. -/
theorem iterate_bondyChvatalStep_le_bondyChvatalClosure (G : SimpleGraph V) (k : ℕ) :
    bondyChvatalStep^[k] G ≤ bondyChvatalClosure G := by
  induction k with
  | zero => exact le_bondyChvatalClosure G
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (bondyChvatalStep_mono ih).trans_eq
      ((bondyChvatalStep_eq_self_iff _).mpr (isBondyChvatalClosed_bondyChvatalClosure G))

/-- **Finite stabilization of Bondy–Chvátal augmentation**: iterating `bondyChvatalStep` at least
`(Fintype.card V).choose 2` times stabilizes at `bondyChvatalClosure G`. -/
theorem iterate_bondyChvatalStep_eq_bondyChvatalClosure (G : SimpleGraph V) {m : ℕ}
    (hm : (Fintype.card V).choose 2 ≤ m) :
    bondyChvatalStep^[m] G = bondyChvatalClosure G := by
  have hex : ∃ t ≤ (Fintype.card V).choose 2,
      bondyChvatalStep (bondyChvatalStep^[t] G) = bondyChvatalStep^[t] G := by
    by_contra! hne
    have hlt_step : ∀ k ≤ (Fintype.card V).choose 2,
        (bondyChvatalStep^[k] G).edgeSet.ncard <
          (bondyChvatalStep^[k + 1] G).edgeSet.ncard := fun k hk ↦ by
      rw [Function.iterate_succ_apply']
      exact Set.ncard_lt_ncard <| edgeSet_ssubset_edgeSet.mpr <|
        lt_of_le_of_ne (le_bondyChvatalStep _) (hne k hk).symm
    have hge : ∀ k ≤ (Fintype.card V).choose 2 + 1,
        k ≤ (bondyChvatalStep^[k] G).edgeSet.ncard := fun k hk ↦ by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk_le := Nat.le_of_succ_le_succ hk
        exact Nat.succ_le_of_lt ((ih (Nat.le_succ_of_le hk_le)).trans_lt (hlt_step k hk_le))
    have htop := hge ((Fintype.card V).choose 2 + 1) le_rfl
    have hub : (bondyChvatalStep^[(Fintype.card V).choose 2 + 1] G).edgeSet.ncard ≤
        (Fintype.card V).choose 2 := by
      classical
      let H := bondyChvatalStep^[(Fintype.card V).choose 2 + 1] G
      let _ : DecidableRel H.Adj := Classical.decRel H.Adj
      rw [← Set.fintypeCard_eq_ncard, card_edgeSet]; exact card_edgeFinset_le_card_choose_two
    omega
  obtain ⟨t, ht, hfix⟩ := hex
  have hstab : ∀ d : ℕ, bondyChvatalStep^[t + d] G = bondyChvatalStep^[t] G := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih => rw [← add_assoc, Function.iterate_succ_apply', ih, hfix]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (ht.trans hm); rw [hstab d]
  refine le_antisymm (iterate_bondyChvatalStep_le_bondyChvatalClosure G t)
    (bondyChvatalClosure_le_of_isBondyChvatalClosed ?_ ((bondyChvatalStep_eq_self_iff _).mp hfix))
  have hmono : Monotone fun k ↦ bondyChvatalStep^[k] G := monotone_nat_of_le_succ fun k ↦ by
    rw [Function.iterate_succ_apply']; exact le_bondyChvatalStep _
  exact hmono (Nat.zero_le t)

end BondyChvatalClosure

private lemma ncard_neighborSet_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (f v)).ncard := by
  rw [← f.image_neighborSet, Set.ncard_image_of_injective _ f.injective]

section IsomorphismCovariance
variable {V W : Type*} [Fintype V] [Fintype W]

/-- Graph isomorphisms preserve Bondy–Chvátal closedness. -/
theorem Iso.isBondyChvatalClosed_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.IsBondyChvatalClosed ↔ H.IsBondyChvatalClosed := by
  have hcard : Fintype.card V = Fintype.card W := f.card_eq
  refine ⟨fun hG u v huv hdeg ↦ ?_, fun hH u v huv hdeg ↦ ?_⟩
  · have h1 := ncard_neighborSet_iso f.symm u; have h2 := ncard_neighborSet_iso f.symm v
    simpa using f.map_adj_iff.mpr (hG (f.symm.injective.ne huv) (by omega))
  · have h1 := ncard_neighborSet_iso f u; have h2 := ncard_neighborSet_iso f v
    exact f.map_adj_iff.mp (hH (f.injective.ne huv) (by omega))

/-- Pulling back along a vertex bijection preserves Bondy–Chvátal closedness. -/
@[simp] theorem isBondyChvatalClosed_comap_equiv (e : V ≃ W) (H : SimpleGraph W) :
    (H.comap e).IsBondyChvatalClosed ↔ H.IsBondyChvatalClosed :=
  (Iso.comap e H).isBondyChvatalClosed_iff

/-- Pushing forward along a vertex bijection preserves Bondy–Chvátal closedness. -/
@[simp] theorem isBondyChvatalClosed_map_equiv (e : V ≃ W) (G : SimpleGraph V) :
    (G.map e).IsBondyChvatalClosed ↔ G.IsBondyChvatalClosed :=
  (Iso.map e G).symm.isBondyChvatalClosed_iff

/-- `bondyChvatalStep` commutes with pulling back along a bijection of vertex types. -/
theorem bondyChvatalStep_comap_equiv (e : V ≃ W) (H : SimpleGraph W) :
    (H.comap e).bondyChvatalStep = H.bondyChvatalStep.comap e := by
  let iso := Iso.comap e H; ext u v
  simp only [bondyChvatalStep_adj, comap_adj, e.injective.ne_iff, iso.card_eq]
  rw [ncard_neighborSet_iso iso u, ncard_neighborSet_iso iso v]; rfl

/-- `bondyChvatalStep` commutes with pushing forward along a bijection of vertex types. -/
theorem bondyChvatalStep_map_equiv (e : V ≃ W) (G : SimpleGraph V) :
    (G.map e.toEmbedding).bondyChvatalStep = G.bondyChvatalStep.map e.toEmbedding := by
  rw [← G.comap_symm e, ← G.bondyChvatalStep.comap_symm e]
  exact bondyChvatalStep_comap_equiv e.symm G

/-- `bondyChvatalClosure` commutes with pulling back along a bijection of vertex types. -/
theorem bondyChvatalClosure_comap_equiv (e : V ≃ W) (H : SimpleGraph W) :
    bondyChvatalClosure (H.comap e) = (bondyChvatalClosure H).comap e := by
  refine le_antisymm (bondyChvatalClosure_le_of_isBondyChvatalClosed
    (comap_monotone e.toEmbedding (le_bondyChvatalClosure H))
    ((isBondyChvatalClosed_comap_equiv e _).mpr (isBondyChvatalClosed_bondyChvatalClosure H))) ?_
  have hclosed : ((bondyChvatalClosure (H.comap e)).comap e.symm).IsBondyChvatalClosed :=
    (isBondyChvatalClosed_comap_equiv e.symm _).mpr
      (isBondyChvatalClosed_bondyChvatalClosure (H.comap e))
  have hle : H ≤ (bondyChvatalClosure (H.comap e)).comap e.symm := fun u v huv ↦ by
    simpa using le_bondyChvatalClosure (H.comap e) (by simpa using huv : (H.comap e).Adj _ _)
  intro u v huv; simpa using bondyChvatalClosure_le_of_isBondyChvatalClosed hle hclosed huv

/-- `bondyChvatalClosure` commutes with pushing forward along a bijection of vertex types. -/
theorem bondyChvatalClosure_map_equiv (e : V ≃ W) (G : SimpleGraph V) :
    bondyChvatalClosure (G.map e.toEmbedding) = (bondyChvatalClosure G).map e.toEmbedding := by
  rw [← G.comap_symm e, ← (bondyChvatalClosure G).comap_symm e]
  exact bondyChvatalClosure_comap_equiv e.symm G

/-- Any graph isomorphism `G ≃g H` lifts canonically to an isomorphism between the Bondy–Chvátal
closures `bondyChvatalClosure G` and `bondyChvatalClosure H` with the same underlying bijection. -/
noncomputable def bondyChvatalClosureIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    bondyChvatalClosure G ≃g bondyChvatalClosure H where
  __ := f.toEquiv
  map_rel_iff' {u v} := by
    have hG : G = H.comap f.toEquiv := by ext x y; exact f.map_adj_iff.symm
    conv_rhs => rw [hG, bondyChvatalClosure_comap_equiv]
    rfl

/-- Forward vertex evaluation of `SimpleGraph.bondyChvatalClosureIso`. -/
@[simp] theorem bondyChvatalClosureIso_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (v : V) : bondyChvatalClosureIso f v = f v := rfl

/-- Inverse vertex evaluation of `SimpleGraph.bondyChvatalClosureIso`. -/
@[simp] theorem bondyChvatalClosureIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (w : W) : (bondyChvatalClosureIso f).symm w = f.symm w := rfl

/-- Graph isomorphism covariance of `bondyChvatalClosure`: pushing `bondyChvatalClosure G` forward
along the underlying equivalence of `f : G ≃g H` yields `bondyChvatalClosure H`. -/
theorem bondyChvatalClosure_iso_equiv {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    (bondyChvatalClosure G).map f.toEquiv.toEmbedding = bondyChvatalClosure H := by
  rw [← bondyChvatalClosure_map_equiv]
  congr 1; ext u v; rw [← G.comap_symm f.toEquiv, comap_adj]; exact f.symm.map_adj_iff

end IsomorphismCovariance

section HamiltonicityInvariance
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Hamiltonicity invariance of the Bondy–Chvátal closure**: on `3 ≤ Fintype.card V`,
`bondyChvatalClosure G` is Hamiltonian if and only if `G` is Hamiltonian. -/
theorem isHamiltonian_bondyChvatalClosure_iff {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V) :
    (bondyChvatalClosure G).IsHamiltonian ↔ G.IsHamiltonian := by
  refine ⟨fun hcl ↦ ?_, fun hG ↦ hG.mono (le_bondyChvatalClosure G)⟩
  suffices haux : ∀ (k : ℕ) (H : SimpleGraph V),
      (bondyChvatalClosure H).edgeSet.ncard - H.edgeSet.ncard ≤ k →
      (bondyChvatalClosure H).IsHamiltonian → H.IsHamiltonian from haux _ G le_rfl hcl
  intro k; induction k with
  | zero =>
    intro H hdiff hHcl
    have hsub := edgeSet_mono (le_bondyChvatalClosure H)
    have hle_ncard := Set.ncard_le_ncard hsub
    rwa [edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le hsub (by omega))]
  | succ k ih =>
    intro H hdiff hHcl
    by_cases hclosed : H.IsBondyChvatalClosed
    · rwa [(bondyChvatalClosure_eq_self_iff H).mpr hclosed] at hHcl
    · simp only [isBondyChvatalClosed_iff, not_forall] at hclosed
      obtain ⟨u, v, huv, hdeg, hnotadj⟩ := hclosed
      let H' := H ⊔ edge u v
      have hH'_le_step : H' ≤ H.bondyChvatalStep := by
        refine sup_le H.le_bondyChvatalStep ?_
        rw [edge_le_iff]; exact .inr ((bondyChvatalStep_adj H u v).mpr ⟨huv, .inr hdeg⟩)
      have hcl_eq : bondyChvatalClosure H' = bondyChvatalClosure H := le_antisymm
        ((bondyChvatalClosure_mono hH'_le_step).trans_eq (bondyChvatalClosure_bondyChvatalStep H))
        (bondyChvatalClosure_mono le_sup_left)
      have hlt_ncard : H.edgeSet.ncard < H'.edgeSet.ncard :=
        Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr (H.lt_sup_edge u v huv hnotadj))
      have hle_cl_ncard : H'.edgeSet.ncard ≤ (bondyChvatalClosure H').edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono (le_bondyChvatalClosure H'))
      rw [hcl_eq] at hle_cl_ncard
      exact (isHamiltonian_sup_edge_iff_ncard hn hdeg).mp
        (ih H' (by rw [hcl_eq]; omega) (hcl_eq ▸ hHcl))

/-- **Bondy–Chvátal Hamiltonicity criterion**: if `3 ≤ Fintype.card V` and
`bondyChvatalClosure G = ⊤`, then `G` is Hamiltonian. -/
theorem isHamiltonian_of_bondyChvatalClosure_eq_top {G : SimpleGraph V}
    (hn : 3 ≤ Fintype.card V) (hcl : bondyChvatalClosure G = ⊤) : G.IsHamiltonian :=
  (isHamiltonian_bondyChvatalClosure_iff hn).mp (hcl ▸ isHamiltonian_top hn)

end HamiltonicityInvariance

section DegreeTheorems

private lemma sorted_degree_le_of_le {V : Type*} [Fintype V] {n : ℕ} {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (v w : Fin n ≃ V)
    (hv : Monotone fun i ↦ G.degree (v i)) (hw : Monotone fun i ↦ H.degree (w i)) (r : Fin n) :
    G.degree (v r) ≤ H.degree (w r) := by
  by_contra! hlt
  have hS := (Tuple.lt_card_le_iff_apply_le_of_monotone hw).mpr (le_refl (H.degree (w r)))
  have hT := (Tuple.lt_card_lt_iff_apply_lt_of_monotone hv).not.mpr (lt_irrefl (G.degree (v r)))
  have hle_card : #{i : Fin n | H.degree (w i) ≤ H.degree (w r)} ≤
      #{j : Fin n | G.degree (v j) < G.degree (v r)} := by
    refine Finset.card_le_card_of_injOn (fun i ↦ v.symm (w i)) (fun i hi ↦ ?_)
      fun _ _ _ _ hij ↦ w.injective (v.symm.injective hij)
    rw [mem_coe, mem_filter] at hi ⊢; refine ⟨mem_univ _, ?_⟩
    rw [v.apply_symm_apply]; exact (degree_le_of_le hGH).trans_lt (hi.2.trans_lt hlt)
  omega

private lemma eq_top_of_isBondyChvatalClosed_of_chvatal {V : Type*} [Fintype V]
    {n : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj] (hclosed : H.IsBondyChvatalClosed)
    (w : Fin n ≃ V) (hn : 3 ≤ n) (hw : Monotone fun i ↦ H.degree (w i))
    (hchv : ∀ k : Fin n, 2 * (k.val + 1) < n → H.degree (w k) ≤ k.val + 1 →
      n - (k.val + 1) ≤ H.degree (w ⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩)) : H = ⊤ := by
  classical
  have hcard : Fintype.card V = n := by rw [← Fintype.card_congr w, Fintype.card_fin]
  by_contra hne_top
  obtain ⟨a₀, b₀, hab₀, hnot₀⟩ := ne_top_iff_exists_not_adj.mp hne_top
  let P : Finset (V × V) := univ.filter fun p ↦ p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2
  obtain ⟨p, hpP, hp_max⟩ := P.exists_max_image (fun p ↦ H.degree p.1 + H.degree p.2)
    ⟨(a₀, b₀), mem_filter.mpr ⟨mem_univ _, hab₀, hnot₀⟩⟩
  obtain ⟨x, y, hx_ne_y, hx_not_y, hdeg_le_xy, hmax⟩ :
      ∃ x y : V, x ≠ y ∧ ¬ H.Adj x y ∧ H.degree x ≤ H.degree y ∧
        ∀ a b : V, a ≠ b → ¬ H.Adj a b → H.degree a + H.degree b ≤ H.degree x + H.degree y := by
    rw [mem_filter] at hpP
    rcases le_total (H.degree p.1) (H.degree p.2) with hle | hle
    · exact ⟨p.1, p.2, hpP.2.1, hpP.2.2, hle, fun a b hab hnot ↦
        hp_max (a, b) (mem_filter.mpr ⟨mem_univ _, hab, hnot⟩)⟩
    · refine ⟨p.2, p.1, hpP.2.1.symm, fun h ↦ hpP.2.2 h.symm, hle, fun a b hab hnot ↦ ?_⟩
      simpa [add_comm] using hp_max (a, b) (mem_filter.mpr ⟨mem_univ _, hab, hnot⟩)
  have hsum_lt : H.degree x + H.degree y < n := by
    by_contra! hge; apply hx_not_y (hclosed hx_ne_y ?_)
    rw [ncard_neighborSet, ncard_neighborSet, hcard]; exact hge
  let m := H.degree x
  have hm_eq : m = H.degree x := rfl
  have hm_pos : 1 ≤ m := by
    by_contra! hm0; have hdeg_x0 : H.degree x = 0 := by omega
    let k₀ : Fin n := ⟨0, by omega⟩
    have hw0_le : H.degree (w k₀) ≤ 1 := by
      have hmono : H.degree (w k₀) ≤ H.degree (w (w.symm x)) :=
        hw (Fin.mk_le_mk.mpr (Nat.zero_le _))
      rw [w.apply_symm_apply] at hmono; omega
    have hk0 := hchv k₀ (by dsimp [k₀]; omega) (by dsimp [k₀]; exact hw0_le)
    let z := w ⟨n - 2 - k₀.val, sub_two_sub_val_lt hn k₀⟩
    have hz_deg : n - 1 ≤ H.degree z := by dsimp [k₀, z] at hk0 ⊢; omega
    by_cases hzx : z = x
    · have : H.degree z = 0 := hzx ▸ hdeg_x0; omega
    · have hnot_xz : ¬ H.Adj z x := fun hadj ↦ by have := hadj.degree_pos_right; omega
      have hsub : H.neighborFinset z ⊆ (univ.erase z).erase x := fun u hu ↦ by
        rw [mem_neighborFinset] at hu; rw [mem_erase, mem_erase]
        exact ⟨fun hux ↦ hnot_xz (hux ▸ hu), (H.ne_of_adj hu).symm, mem_univ _⟩
      have hcard_z := card_neighborFinset_eq_degree H z ▸ card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hzx, mem_univ _⟩),
        card_erase_of_mem (mem_univ z), card_univ, hcard] at hcard_z
      omega
  let k : Fin n := ⟨m - 1, by omega⟩
  let Sy : Finset V := (univ.erase y) \ H.neighborFinset y
  have hSy_card : k.val + 1 ≤ #Sy := by
    have hsub_y : H.neighborFinset y ⊆ univ.erase y := fun u hu ↦ by
      rw [mem_neighborFinset] at hu; exact mem_erase.mpr ⟨(H.ne_of_adj hu).symm, mem_univ _⟩
    rw [card_sdiff_of_subset hsub_y, card_erase_of_mem (mem_univ y), card_univ, hcard,
      card_neighborFinset_eq_degree]; dsimp [k]; omega
  have hwk_le : H.degree (w k) ≤ k.val + 1 := by
    rw [← Tuple.lt_card_le_iff_apply_le_of_monotone hw]
    have hle_filt : #Sy ≤ #{i : Fin n | H.degree (w i) ≤ k.val + 1} := by
      refine Finset.card_le_card_of_injOn w.symm (fun z hz ↦ ?_) fun _ _ _ _ h ↦ w.symm.injective h
      rw [mem_coe] at hz; rw [mem_coe, mem_filter, w.apply_symm_apply]
      rw [mem_sdiff, mem_erase, mem_neighborFinset] at hz
      have := hmax z y hz.1.1 (fun h ↦ hz.2 h.symm); exact ⟨mem_univ _, by dsimp [k]; omega⟩
    dsimp [k] at hSy_card hle_filt ⊢; omega
  have hchv_k := hchv k (by dsimp [k]; omega) hwk_le
  let Sx : Finset V := univ \ H.neighborFinset x
  have hSx_card : #Sx = n - (k.val + 1) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, card_neighborFinset_eq_degree]
    dsimp [k]; omega
  let idx : Fin n := ⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩
  have hw_idx_lt : H.degree (w idx) < n - (k.val + 1) := by
    rw [← Tuple.lt_card_lt_iff_apply_lt_of_monotone hw]
    have hle_filt : #Sx ≤ #{i : Fin n | H.degree (w i) < n - (k.val + 1)} := by
      refine Finset.card_le_card_of_injOn w.symm (fun z hz ↦ ?_) fun _ _ _ _ h ↦ w.symm.injective h
      rw [mem_coe] at hz; rw [mem_coe, mem_filter, w.apply_symm_apply]
      rw [mem_sdiff, mem_neighborFinset] at hz; refine ⟨mem_univ _, ?_⟩
      by_cases hzx : z = x
      · subst hzx; dsimp [k]; omega
      · have := hmax z x hzx (fun h ↦ hz.2 h.symm); dsimp [k]; omega
    dsimp [idx, k] at hSx_card hle_filt ⊢; omega
  dsimp [idx] at hw_idx_lt; omega

section CycleClosureCriteria
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Chvátal's degree-sequence closure theorem**: if `v : Fin n ≃ V` (`3 ≤ n`) enumerates `V` in
nondecreasing `G`-degree order and `G.degree (v k) ≤ k.val + 1` implies
`n - (k.val + 1) ≤ G.degree (v ⟨n - 2 - k.val, ...⟩)` whenever `2 * (k.val + 1) < n`, then
`bondyChvatalClosure G = ⊤`. -/
theorem bondyChvatalClosure_eq_top_of_chvatal {n : ℕ} (v : Fin n ≃ V) (hn : 3 ≤ n)
    (hmono : Monotone fun i ↦ G.degree (v i))
    (hchv : ∀ k : Fin n, 2 * (k.val + 1) < n → G.degree (v k) ≤ k.val + 1 →
      n - (k.val + 1) ≤ G.degree (v ⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩)) :
    bondyChvatalClosure G = ⊤ := by
  classical
  let H := bondyChvatalClosure G
  let w : Fin n ≃ V := (Tuple.sort fun i ↦ H.degree (v i)).trans v
  have hw_mono : Monotone fun i ↦ H.degree (w i) := Tuple.monotone_sort fun i ↦ H.degree (v i)
  have hle_deg := sorted_degree_le_of_le (le_bondyChvatalClosure G) v w hmono hw_mono
  exact eq_top_of_isBondyChvatalClosed_of_chvatal (isBondyChvatalClosed_bondyChvatalClosure G)
    w hn hw_mono fun k hk hwk ↦
      (hchv k hk ((hle_deg k).trans hwk)).trans (hle_deg ⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩)

/-- **Pósa's closure theorem**: if `v : Fin n ≃ V` (`3 ≤ n`) enumerates `V` in nondecreasing
`G`-degree order such that `k.val + 2 ≤ G.degree (v k)` whenever `2 * (k.val + 1) < n - 1` and
`k.val + 2 ≤ G.degree (v ⟨k.val + 1, ...⟩)` whenever `2 * (k.val + 1) = n - 1`, then
`bondyChvatalClosure G = ⊤`. -/
theorem bondyChvatalClosure_eq_top_of_posa {n : ℕ} (v : Fin n ≃ V) (hn : 3 ≤ n)
    (hmono : Monotone fun i ↦ G.degree (v i))
    (hposa_lt : ∀ k : Fin n, 2 * (k.val + 1) < n - 1 → k.val + 2 ≤ G.degree (v k))
    (hposa_eq : ∀ (k : Fin n) (hk : 2 * (k.val + 1) = n - 1),
      k.val + 2 ≤ G.degree (v ⟨k.val + 1, val_add_one_lt_of_two_mul_eq_sub_one hk⟩)) :
    bondyChvatalClosure G = ⊤ := by
  refine bondyChvatalClosure_eq_top_of_chvatal v hn hmono fun k hk hdeg ↦ ?_
  by_cases hlt : 2 * (k.val + 1) < n - 1
  · have := hposa_lt k hlt; omega
  · have heq : 2 * (k.val + 1) = n - 1 := by omega
    have hp := hposa_eq k heq
    have hidx : (⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩ : Fin n) =
        ⟨k.val + 1, val_add_one_lt_of_two_mul_eq_sub_one heq⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]; omega

end CycleClosureCriteria

section CycleCriteria
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Chvátal's degree-sequence theorem**: under Chvátal's degree-sequence condition on `3 ≤ n`
vertices, `G` is Hamiltonian. -/
theorem isHamiltonian_of_chvatal {n : ℕ} (v : Fin n ≃ V) (hn : 3 ≤ n)
    (hmono : Monotone fun i ↦ G.degree (v i))
    (hchv : ∀ k : Fin n, 2 * (k.val + 1) < n → G.degree (v k) ≤ k.val + 1 →
      n - (k.val + 1) ≤ G.degree (v ⟨n - 2 - k.val, sub_two_sub_val_lt hn k⟩)) :
    G.IsHamiltonian :=
  isHamiltonian_of_bondyChvatalClosure_eq_top
    (by rw [← Fintype.card_congr v, Fintype.card_fin]; exact hn)
    (bondyChvatalClosure_eq_top_of_chvatal v hn hmono hchv)

/-- **Pósa's theorem**: under Pósa's degree-sequence condition on `3 ≤ n` vertices, `G` is
Hamiltonian. -/
theorem isHamiltonian_of_posa {n : ℕ} (v : Fin n ≃ V) (hn : 3 ≤ n)
    (hmono : Monotone fun i ↦ G.degree (v i))
    (hposa_lt : ∀ k : Fin n, 2 * (k.val + 1) < n - 1 → k.val + 2 ≤ G.degree (v k))
    (hposa_eq : ∀ (k : Fin n) (hk : 2 * (k.val + 1) = n - 1),
      k.val + 2 ≤ G.degree (v ⟨k.val + 1, val_add_one_lt_of_two_mul_eq_sub_one hk⟩)) :
    G.IsHamiltonian :=
  isHamiltonian_of_bondyChvatalClosure_eq_top
    (by rw [← Fintype.card_congr v, Fintype.card_fin]; exact hn)
    (bondyChvatalClosure_eq_top_of_posa v hn hmono hposa_lt hposa_eq)

end CycleCriteria

section OreAndDirac

/-- **Ore's single-step completeness theorem**: if every pair of distinct non-adjacent vertices in
`G` has degree sum at least `Fintype.card V`, then a single Bondy–Chvátal step produces `⊤`. -/
theorem bondyChvatalStep_eq_top_of_ore {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hore : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    G.bondyChvatalStep = ⊤ := by
  rw [eq_top_iff_forall_ne_adj]; intro u v huv; rw [bondyChvatalStep_adj_iff_degree]
  exact if hadj : G.Adj u v then ⟨huv, .inl hadj⟩ else ⟨huv, .inr (hore huv hadj)⟩

/-- **Ore's closure theorem**: if every pair of distinct non-adjacent vertices in `G` has degree
sum at least `Fintype.card V`, then `bondyChvatalClosure G = ⊤`. -/
theorem bondyChvatalClosure_eq_top_of_ore {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hore : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    bondyChvatalClosure G = ⊤ := by
  rw [← bondyChvatalClosure_bondyChvatalStep G, bondyChvatalStep_eq_top_of_ore hore,
    bondyChvatalClosure_top]

/-- **Ore's Hamiltonian cycle theorem**: if `3 ≤ Fintype.card V` and every pair of distinct
non-adjacent vertices has degree sum at least `Fintype.card V`, then `G` is Hamiltonian. -/
theorem isHamiltonian_of_ore {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hore : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    G.IsHamiltonian :=
  isHamiltonian_of_bondyChvatalClosure_eq_top hn (bondyChvatalClosure_eq_top_of_ore hore)

/-- **Dirac's theorem**: if `3 ≤ Fintype.card V` and `Fintype.card V ≤ 2 * G.degree v` for every
vertex `v : V`, then `G` is Hamiltonian. -/
theorem isHamiltonian_of_dirac {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) : G.IsHamiltonian :=
  isHamiltonian_of_ore hn fun u v _ _ ↦ by have := hdirac u; have := hdirac v; omega

private def apexConeGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := Option.casesOn a (Option.casesOn b False fun _ ↦ True)
    fun x ↦ Option.casesOn b True fun y ↦ G.Adj x y
  symm.symm a b := by cases a <;> cases b <;> simp [adj_comm]
  loopless.irrefl a := by cases a <;> simp

private instance instDecidableRelApexConeGraph {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (apexConeGraph G).Adj := fun a b ↦
  Option.casesOn a (Option.casesOn b (isFalse not_false) fun _ ↦ isTrue trivial)
    fun x ↦ Option.casesOn b (isTrue trivial) fun y ↦ inferInstanceAs (Decidable (G.Adj x y))

private lemma degree_apexConeGraph_some {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (apexConeGraph G).degree (some x) = G.degree x + 1 := by
  classical
  have hset : (apexConeGraph G).neighborFinset (some x) =
      insert none ((G.neighborFinset x).map ⟨Option.some, Option.some_injective V⟩) := by
    ext z; rw [mem_neighborFinset]; cases z <;> simp [apexConeGraph]
  rw [← card_neighborFinset_eq_degree, hset, card_insert_of_notMem (by simp),
    card_map, card_neighborFinset_eq_degree]

private lemma lift_apexConeGraph_walk {V : Type*} {G : SimpleGraph V} {a b : Option V}
    (w : (apexConeGraph G).Walk a b) (hw : none ∉ w.support) :
    ∃ (u v : V) (_ : a = some u) (_ : b = some v) (p : G.Walk u v),
      p.support.map Option.some = w.support := by
  induction w with
  | @nil a =>
    cases a with
    | none => exact (hw (by simp)).elim
    | some u => exact ⟨u, u, rfl, rfl, .nil, rfl⟩
  | @cons a _ _ hadj w' ih =>
    have ha_ne : a ≠ none := fun h ↦ hw (by simp [h])
    obtain ⟨u₀, v, rfl, rfl, p', hp'⟩ := ih fun h ↦ hw (by simp [h])
    cases a with
    | none => exact (ha_ne rfl).elim
    | some u =>
      have hadj' : G.Adj u u₀ := hadj
      exact ⟨u, v, rfl, rfl, .cons hadj' p', by
        rw [Walk.support_cons, Walk.support_cons, List.map_cons, hp']⟩

/-- **Ore's Hamiltonian path theorem**: if `1 ≤ Fintype.card V` and every pair of distinct
non-adjacent vertices has degree sum at least `Fintype.card V - 1`, then `G` possesses a
Hamiltonian path. -/
theorem exists_isHamiltonian_walk_of_ore {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hore : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → Fintype.card V - 1 ≤ G.degree u + G.degree v) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  rcases hn.eq_or_lt with h1 | h2
  · obtain ⟨u, -⟩ := Fintype.card_eq_one_iff.mp h1.symm
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    exact ⟨u, u, .nil, Walk.IsHamiltonian.of_subsingleton⟩
  · have hcard_opt : 3 ≤ Fintype.card (Option V) := by rw [Fintype.card_option]; omega
    have hH : (apexConeGraph G).IsHamiltonian := by
      refine isHamiltonian_of_ore hcard_opt fun a b hab hnot ↦ ?_
      cases a with
      | none => cases b with | none => exact (hab rfl).elim | some _ => exact (hnot trivial).elim
      | some x =>
        cases b with
        | none => exact (hnot trivial).elim
        | some y =>
          have hdeg_xy := hore (fun h ↦ hab (congrArg Option.some h)) hnot
          rw [Fintype.card_option, degree_apexConeGraph_some, degree_apexConeGraph_some]; omega
    have : Nontrivial (Option V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle none
    have hpath_tail := hc.isCycle.isPath_tail
    have hlen_c : c.length = Fintype.card V + 1 := by rw [hc.length_eq, Fintype.card_option]
    let q := c.tail.dropLast
    have hlen_q : q.length = Fintype.card V - 1 := by
      simp only [q, Walk.length_dropLast, Walk.length_tail, hlen_c]; omega
    have hnone_not_mem : none ∉ q.support := fun hmem ↦ by
      have h1 : ¬ c.tail.Nil := by rw [Walk.not_nil_iff_lt_length, Walk.length_tail, hlen_c]; omega
      have hnd := hpath_tail.support_nodup
      rw [← c.tail.support_dropLast_concat h1, List.nodup_append'] at hnd
      exact hnd.2.2 hmem (List.mem_singleton_self none)
    obtain ⟨u, v, _, _, p, hp_supp⟩ := lift_apexConeGraph_walk q hnone_not_mem
    have hp_path := Walk.isPath_def p |>.mpr
      (List.Nodup.of_map Option.some (hp_supp.symm ▸ hpath_tail.dropLast.support_nodup))
    have hp_len : p.length = Fintype.card V - 1 := by
      have hls := congrArg List.length hp_supp
      rw [List.length_map, Walk.length_support, Walk.length_support] at hls; omega
    exact ⟨u, v, p, Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp_path, hp_len⟩⟩

end OreAndDirac
end DegreeTheorems
section Witnesses

/-- Complete bipartite graph $K_{2, 3}$ realized on `Fin 5` with parts `{0, 1}` and `{2, 3, 4}`. -/
def k23Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)
  symm.symm _ _ h := h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)
  loopless.irrefl _ := by omega

/-- Definitional expansion of `SimpleGraph.k23Graph`. -/
theorem k23Graph_def : k23Graph = SimpleGraph.mk
    (fun u v : Fin 5 ↦ (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2))
    ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)⟩
    ⟨fun _ ↦ by omega⟩ := rfl

/-- Adjacency characterization of `SimpleGraph.k23Graph`. -/
@[simp, grind =] theorem k23Graph_adj (u v : Fin 5) :
    k23Graph.Adj u v ↔ (u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.k23Graph`. -/
instance instDecidableRelK23Graph : DecidableRel k23Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.val < 2 ∧ 2 ≤ v.val) ∨ (2 ≤ u.val ∧ v.val < 2)))

/-- Every vertex of `k23Graph` has degree at least `2`. -/
theorem two_le_degree_k23Graph : ∀ v : Fin 5, 2 ≤ k23Graph.degree v := by decide

/-- `k23Graph` attains minimum degree `2` (so `2 * δ(k23Graph) = 4 < 5`). -/
theorem exists_degree_eq_two_k23Graph : ∃ v : Fin 5, k23Graph.degree v = 2 := ⟨2, by decide⟩

/-- Distinct non-adjacent pairs in `{2, 3, 4}` of `k23Graph` have degree sum `4 < 5`. -/
theorem degree_add_degree_k23Graph_of_not_adj :
    (∀ u v : Fin 5, 2 ≤ u.val → 2 ≤ v.val → k23Graph.degree u + k23Graph.degree v = 4) ∧
      ¬ k23Graph.Adj 2 3 ∧ k23Graph.degree 2 + k23Graph.degree 3 = 4 := by decide

/-- `k23Graph` is not yet Bondy–Chvátal closed (`degree 0 + degree 1 = 6 ≥ 5`, `¬ Adj 0 1`). -/
theorem not_isBondyChvatalClosed_k23Graph : ¬ k23Graph.IsBondyChvatalClosed := by
  rw [isBondyChvatalClosed_iff_degree]
  exact fun hclosed ↦ absurd (hclosed (by decide : (0 : Fin 5) ≠ 1) (by decide)) (by decide)

private def splitK23Graph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelSplitK23Graph : DecidableRel splitK23Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 2 ∨ v.val < 2)))

private lemma bondyChvatalStep_k23Graph_eq : k23Graph.bondyChvatalStep = splitK23Graph := by
  ext u v; rw [bondyChvatalStep_adj_iff_degree]
  change _ ↔ u ≠ v ∧ (u.val < 2 ∨ v.val < 2); revert u v; decide

private lemma isBondyChvatalClosed_splitK23Graph : splitK23Graph.IsBondyChvatalClosed := by
  rw [isBondyChvatalClosed_iff_degree]; decide

/-- The Bondy–Chvátal closure of `k23Graph` equals `k23Graph ⊔ SimpleGraph.edge 0 1`. -/
theorem bondyChvatalClosure_k23Graph : bondyChvatalClosure k23Graph = k23Graph ⊔ edge 0 1 := by
  rw [← bondyChvatalClosure_bondyChvatalStep k23Graph, bondyChvatalStep_k23Graph_eq,
    (bondyChvatalClosure_eq_self_iff _).mpr isBondyChvatalClosed_splitK23Graph]
  ext u v; rw [sup_adj, k23Graph_adj, edge_adj]
  change (u ≠ v ∧ (u.val < 2 ∨ v.val < 2)) ↔ _; revert u v; decide

/-- The Bondy–Chvátal closure of `k23Graph` is strictly smaller than `⊤` (`¬ Adj 2 3`). -/
theorem bondyChvatalClosure_k23Graph_ne_top : bondyChvatalClosure k23Graph ≠ ⊤ := by
  rw [bondyChvatalClosure_k23Graph]; intro htop
  have hadj : (k23Graph ⊔ edge 0 1).Adj 2 3 := by rw [htop]; decide
  rw [sup_adj, k23Graph_adj, edge_adj] at hadj; exact absurd hadj (by decide)

/-- `k23Graph` is not Hamiltonian, witnessing the sharpness of Dirac's and Ore's degree bounds. -/
theorem not_isHamiltonian_k23Graph : ¬ k23Graph.IsHamiltonian := by
  intro hH; obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle 0
  have hlen : c.length = 5 := by simpa using hc.length_eq
  have hadj : ∀ i < 5, (c.getVert i).val < 2 ↔ 2 ≤ (c.getVert (i + 1)).val := fun i hi ↦ by
    have hstep := c.adj_getVert_succ (by omega : i < c.length)
    rw [k23Graph_adj] at hstep; omega
  have h0 : (c.getVert 0).val < 2 := by simp
  have h1 : 2 ≤ (c.getVert 1).val := (hadj 0 (by omega)).mp h0
  have h2 : (c.getVert 2).val < 2 := by by_contra! h; have := (hadj 1 (by omega)).mpr h; omega
  have h3 : 2 ≤ (c.getVert 3).val := (hadj 2 (by omega)).mp h2
  have h4 : (c.getVert 4).val < 2 := by by_contra! h; have := (hadj 3 (by omega)).mpr h; omega
  have h5 : 2 ≤ (c.getVert 5).val := (hadj 4 (by omega)).mp h4
  have h5_eq : c.getVert 5 = 0 := c.getVert_of_length_le (by omega)
  rw [h5_eq] at h5; omega

/-- Five-vertex graph with edges `{{0, 3}, {0, 4}, {1, 2}, {1, 4}, {2, 3}, {2, 4}, {3, 4}}` and
degrees `(2, 2, 3, 3, 4)`, separating Chvátal's criterion from Ore's and Dirac's criteria. -/
def chvatalFiveGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0, 3), s(0, 4), s(1, 2), s(1, 4), s(2, 3), s(2, 4), s(3, 4)}

/-- Definitional expansion of `SimpleGraph.chvatalFiveGraph`. -/
theorem chvatalFiveGraph_def : chvatalFiveGraph = SimpleGraph.fromEdgeSet
    ({s(0, 3), s(0, 4), s(1, 2), s(1, 4), s(2, 3), s(2, 4), s(3, 4)} : Set (Sym2 (Fin 5))) := rfl

/-- Adjacency characterization of `SimpleGraph.chvatalFiveGraph`. -/
@[simp, grind =] theorem chvatalFiveGraph_adj (u v : Fin 5) : chvatalFiveGraph.Adj u v ↔
    (s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 4) ∨
      s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 4) ∨ s(u, v) = s(3, 4)) ∧ u ≠ v := by
  simp [chvatalFiveGraph]

/-- Decidable adjacency instance for `SimpleGraph.chvatalFiveGraph`. -/
instance instDecidableRelChvatalFiveGraph : DecidableRel chvatalFiveGraph.Adj := fun u v ↦
  decidable_of_iff
    ((s(u, v) = s(0, 3) ∨ s(u, v) = s(0, 4) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 4) ∨
      s(u, v) = s(2, 3) ∨ s(u, v) = s(2, 4) ∨ s(u, v) = s(3, 4)) ∧ u ≠ v)
    (chvatalFiveGraph_adj u v).symm

/-- Vertices `0` and `1` are non-adjacent in `chvatalFiveGraph`. -/
theorem not_adj_chvatalFiveGraph_zero_one : ¬ chvatalFiveGraph.Adj 0 1 := by decide

/-- The non-adjacent vertices `0` and `1` in `chvatalFiveGraph` have degree sum `4 < 5`. -/
theorem degree_zero_add_degree_one_chvatalFiveGraph :
    chvatalFiveGraph.degree 0 + chvatalFiveGraph.degree 1 = 4 := by decide

/-- `chvatalFiveGraph` violates Dirac's minimum-degree hypothesis `5 ≤ 2 * G.degree v`. -/
theorem not_dirac_chvatalFiveGraph :
    ¬ ∀ v : Fin 5, Fintype.card (Fin 5) ≤ 2 * chvatalFiveGraph.degree v := by decide

/-- `chvatalFiveGraph` violates Ore's non-adjacent degree-sum hypothesis. -/
theorem not_ore_chvatalFiveGraph :
    ¬ ∀ ⦃u v : Fin 5⦄, u ≠ v → ¬ chvatalFiveGraph.Adj u v →
      Fintype.card (Fin 5) ≤ chvatalFiveGraph.degree u + chvatalFiveGraph.degree v := fun hore ↦ by
  have h := hore (by decide : (0 : Fin 5) ≠ 1) not_adj_chvatalFiveGraph_zero_one
  have hsum := degree_zero_add_degree_one_chvatalFiveGraph
  have hcard : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5; omega

/-- `chvatalFiveGraph` is not Bondy–Chvátal closed (`0` and `2` have degree sum `5`). -/
theorem not_isBondyChvatalClosed_chvatalFiveGraph : ¬ chvatalFiveGraph.IsBondyChvatalClosed := by
  rw [isBondyChvatalClosed_iff_degree]
  exact fun hclosed ↦ absurd (hclosed (by decide : (0 : Fin 5) ≠ 2) (by decide)) (by decide)

private def chvatalFiveStepOne : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s(0, 1)
  symm.symm _ _ h := ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelChvatalFiveStepOne : DecidableRel chvatalFiveStepOne.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ≠ s(0, 1)))

private lemma bondyChvatalStep_chvatalFiveGraph_eq :
    chvatalFiveGraph.bondyChvatalStep = chvatalFiveStepOne := by
  ext u v; rw [bondyChvatalStep_adj_iff_degree]
  change _ ↔ u ≠ v ∧ s(u, v) ≠ s(0, 1); revert u v; decide

private lemma bondyChvatalStep_chvatalFiveStepOne_eq_top :
    chvatalFiveStepOne.bondyChvatalStep = ⊤ := by
  rw [eq_top_iff_forall_ne_adj]; intro u v _; rw [bondyChvatalStep_adj_iff_degree]
  revert u v; decide

/-- A single Bondy–Chvátal step on `chvatalFiveGraph` does not yet reach `⊤` (`¬ Adj 0 1`). -/
theorem bondyChvatalStep_chvatalFiveGraph_ne_top : chvatalFiveGraph.bondyChvatalStep ≠ ⊤ := by
  rw [bondyChvatalStep_chvatalFiveGraph_eq]; intro htop
  have hadj : chvatalFiveStepOne.Adj 0 1 := by rw [htop]; decide
  exact hadj.2 rfl

/-- Two iterations of `bondyChvatalStep` on `chvatalFiveGraph` reach the complete graph `⊤`. -/
theorem iterate_two_bondyChvatalStep_chvatalFiveGraph :
    bondyChvatalStep^[2] chvatalFiveGraph = ⊤ := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    bondyChvatalStep_chvatalFiveGraph_eq, bondyChvatalStep_chvatalFiveStepOne_eq_top]

/-- The Bondy–Chvátal closure of `chvatalFiveGraph` is `⊤`. -/
@[simp] theorem bondyChvatalClosure_chvatalFiveGraph :
    bondyChvatalClosure chvatalFiveGraph = ⊤ := by
  have h2 := congrArg bondyChvatalClosure iterate_two_bondyChvatalStep_chvatalFiveGraph
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
    bondyChvatalClosure_bondyChvatalStep, bondyChvatalClosure_top] using h2

/-- `chvatalFiveGraph` is Hamiltonian (satisfying Chvátal's degree-sequence criterion). -/
theorem isHamiltonian_chvatalFiveGraph : chvatalFiveGraph.IsHamiltonian :=
  isHamiltonian_of_chvatal (Equiv.refl (Fin 5)) (by decide) (by decide) (by decide)

/-- Non-vacuity witness on `Fin 5`: exhibits closed non-Hamiltonian and non-closed Hamiltonian. -/
theorem exists_isBondyChvatalClosed_and_not_fin5 :
    (∃ G : SimpleGraph (Fin 5), G.IsBondyChvatalClosed ∧ ¬ G.IsHamiltonian) ∧
      (∃ G : SimpleGraph (Fin 5), ¬ G.IsBondyChvatalClosed ∧ G.IsHamiltonian) :=
  ⟨⟨bondyChvatalClosure k23Graph, isBondyChvatalClosed_bondyChvatalClosure k23Graph,
      (isHamiltonian_bondyChvatalClosure_iff (by decide)).not.mpr not_isHamiltonian_k23Graph⟩,
    ⟨chvatalFiveGraph, not_isBondyChvatalClosed_chvatalFiveGraph, isHamiltonian_chvatalFiveGraph⟩⟩

end Witnesses
end SimpleGraph
