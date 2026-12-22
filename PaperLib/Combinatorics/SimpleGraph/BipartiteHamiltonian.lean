/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Bipartite Hamiltonicity, Bondy–Chvátal Stability, and Moon–Moser Theorems

This module develops Hamiltonian cycle theory for balanced bipartite simple graphs on finite
vertex types under standard Lean axioms, proving:

1. **Bipartition balance necessity and complete bipartite Hamiltonicity**:
   every Hamiltonian graph on at least three vertices with a spanning bipartition `(X, Y)` has
   equal part sizes `X.ncard = Y.ncard ≥ 2`, and `completeBipartiteGraph A B` is Hamiltonian
   precisely when `|A| + |B| = 1` or `2 ≤ |A| = |B|`, generalizing to any finite graph that is
   complete between equal-sized spanning parts `X` and `Y` (`2 ≤ m`).
2. **Bipartite Bondy–Chvátal single-pair stability**:
   if `G` is bipartite with covering parts `X` and `Y` of equal size `m ≥ 2`, `u ∈ X`, `v ∈ Y`,
   and `m < deg_G(u) + deg_G(v)`, then `G ⊔ edge u v` is Hamiltonian if and only if `G` is
   Hamiltonian.
3. **Moon–Moser bipartite Ore and Dirac theorems (1963)**:
   every balanced bipartite simple graph on parts of size `m ≥ 2` in which every non-adjacent
   cross-pair `(u, v) ∈ X × Y` satisfies `m < deg_G(u) + deg_G(v)` (in particular, if
   `m < 2 * deg_G(v)` for every vertex `v`) is Hamiltonian.
4. **Sharpness witnesses**:
   the matching `2K₂` on `Fin 2 ⊕ Fin 2` (`PaperLib.SimpleGraph.bipartiteTwoEdgeGraph`) is
   balanced bipartite with `m = 2`, degree `1` at every vertex (`2 * deg(v) = m`), and
   non-Hamiltonian, while adjoining one cross-edge (`P₄`) witnesses sharpness of
   `m < deg(u) + deg(v)` in bipartite Bondy–Chvátal stability.

## Main definitions

* `PaperLib.SimpleGraph.bipartiteTwoEdgeGraph`: the two-edge matching `2K₂` on `Fin 2 ⊕ Fin 2`.

## Main results

* `PaperLib.SimpleGraph.IsBipartiteWith.ncard_eq_of_isHamiltonian`: a Hamiltonian graph on
  `Fintype.card V ≠ 1` vertices with spanning bipartition `(X, Y)` has `X.ncard = Y.ncard` and
  `2 ≤ X.ncard`.
* `PaperLib.SimpleGraph.isHamiltonian_completeBipartiteGraph_fin`,
  `PaperLib.SimpleGraph.isHamiltonian_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.isHamiltonian_completeBipartiteGraph_iff`,
  `PaperLib.SimpleGraph.isHamiltonian_of_isCompleteBetween`: Hamiltonicity of balanced complete
  bipartite graphs and spanning supergraphs.
* `PaperLib.SimpleGraph.isHamiltonian_sup_edge_iff_bipartite_ncard`,
  `PaperLib.SimpleGraph.isHamiltonian_sup_edge_iff_bipartite`: bipartite Bondy–Chvátal
  single-pair stability.
* `PaperLib.SimpleGraph.isHamiltonian_of_bipartite_ore_ncard`,
  `PaperLib.SimpleGraph.isHamiltonian_of_bipartite_ore`: Moon–Moser bipartite Ore theorem.
* `PaperLib.SimpleGraph.isHamiltonian_of_bipartite_dirac_ncard`,
  `PaperLib.SimpleGraph.isHamiltonian_of_bipartite_dirac`: Moon–Moser bipartite Dirac theorem.
* `PaperLib.SimpleGraph.not_isHamiltonian_bipartite_sharpness`,
  `PaperLib.SimpleGraph.not_isHamiltonian_bipartite_stability_sharpness`: sharpness witnesses on
  `Fin 2 ⊕ Fin 2`.

## References

* J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Mathematics **15** (1976),
  no. 2, 111–135, doi:10.1016/0012-365x(76)90078-9.
* R. Diestel, *Graph Theory*, 6th ed., Springer, 2025, doi:10.1007/978-3-662-70107-2.
* J. W. Moon and L. Moser, *On Hamiltonian bipartite graphs*, Israel Journal of Mathematics **1**
  (1963), no. 3, 163–165, doi:10.1007/bf02759704.
* Shamik Ghosh, *Prime Multiple Missing Graphs*, arXiv:2501.02529 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Finset Function

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

private lemma isHamiltonian_of_hom_bijective {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Bijective f) (hG : G.IsHamiltonian) : H.IsHamiltonian := fun hcard ↦ by
  obtain ⟨a, c, hc⟩ := hG (by rwa [Fintype.card_of_bijective hf])
  exact ⟨f a, c.map f, hc.map hf⟩

private lemma walk_getVert_mem_bipartite {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hB : G.IsBipartiteWith X Y) {u v : V} (p : G.Walk u v) (hu : u ∈ X) :
    ∀ t ≤ p.length, (t % 2 = 0 → p.getVert t ∈ X) ∧ (t % 2 = 1 → p.getVert t ∈ Y) := by
  intro t ht
  induction t with
  | zero => exact ⟨fun _ ↦ by simpa using hu, fun h ↦ by omega⟩
  | succ t ih =>
    obtain ⟨hEven, hOdd⟩ := ih (Nat.le_of_succ_le ht)
    have hadj : G.Adj (p.getVert t) (p.getVert (t + 1)) := p.adj_getVert_succ ht
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · exact hB.mem_of_mem_adj' (hOdd (by omega)) hadj.symm
    · exact hB.mem_of_mem_adj (hEven (by omega)) hadj

private lemma ncard_eq_of_isHamiltonianCycle_left {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Set V} (hB : G.IsBipartiteWith X Y)
    {a : V} (ha : a ∈ X) {c : G.Walk a a} (hc : c.IsHamiltonianCycle) :
    X.ncard = Y.ncard ∧ 2 ≤ X.ncard := by
  classical
  cases nonempty_fintype V
  have hcyc : c.IsCycle := hc.isCycle
  have hlen3 : 3 ≤ c.length := hcyc.three_le_length
  have hadj_last : G.Adj (c.getVert (c.length - 1)) a := by
    have hadj := c.adj_getVert_succ (by omega : c.length - 1 < c.length)
    rwa [Nat.sub_add_cancel (by omega), Walk.getVert_length] at hadj
  have hlastY : c.getVert (c.length - 1) ∈ Y := hB.mem_of_mem_adj ha hadj_last.symm
  have hparity_last : (c.length - 1) % 2 = 1 := by
    by_contra hne
    have heven : (c.length - 1) % 2 = 0 := by omega
    have hlastX : c.getVert (c.length - 1) ∈ X :=
      (walk_getVert_mem_bipartite hB c ha (c.length - 1) (Nat.sub_le _ _)).1 heven
    exact Set.disjoint_left.mp hB.disjoint hlastX hlastY
  let m : ℕ := c.length / 2
  have hm_eq : c.length = 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  have hsurj : ∀ w : V, ∃ t < c.length, c.getVert t = w := fun w ↦ by
    obtain ⟨t, htw, htle⟩ := Walk.mem_support_iff_exists_getVert.mp (hc.mem_support w)
    rcases htle.lt_or_eq with hlt | rfl
    · exact ⟨t, hlt, htw⟩
    · exact ⟨0, by omega, by simpa using htw⟩
  have hinj_vert : ∀ ⦃i j : ℕ⦄, i < c.length → j < c.length → c.getVert i = c.getVert j → i = j :=
    fun _ _ hi hj hij ↦ hcyc.getVert_injOn' hi hj hij
  have hX_fin : (Finset.univ.filter (· ∈ X) : Set V) = X := by ext w; simp
  have hY_fin : (Finset.univ.filter (· ∈ Y) : Set V) = Y := by ext w; simp
  have hX_eq : X.ncard = m := by
    rw [← hX_fin, Set.ncard_coe_finset]; symm
    refine (Finset.card_fin m).symm.trans <| Finset.card_bij (fun k _ ↦ c.getVert (2 * k.val))
      (fun k _ ↦ mem_filter.mpr ⟨mem_univ _,
        (walk_getVert_mem_bipartite hB c ha (2 * k.val) (by omega)).1 (by omega)⟩)
      (fun i _ j _ hij ↦ Fin.ext (by
        have heq := hinj_vert (by omega) (by omega) hij
        omega))
      fun w hw ↦ ?_
    rw [mem_filter] at hw
    obtain ⟨t, ht, htw⟩ := hsurj w
    have ht_even : t % 2 = 0 := by
      by_contra hne
      have ht_odd : t % 2 = 1 := by omega
      have htY := (walk_getVert_mem_bipartite hB c ha t ht.le).2 ht_odd
      exact Set.disjoint_left.mp hB.disjoint hw.2 (htw ▸ htY)
    exact ⟨⟨t / 2, by omega⟩, mem_univ _, by rw [show 2 * (t / 2) = t by omega, htw]⟩
  have hY_eq : Y.ncard = m := by
    rw [← hY_fin, Set.ncard_coe_finset]; symm
    refine (Finset.card_fin m).symm.trans <| Finset.card_bij
      (fun k _ ↦ c.getVert (2 * k.val + 1))
      (fun k _ ↦ mem_filter.mpr ⟨mem_univ _,
        (walk_getVert_mem_bipartite hB c ha (2 * k.val + 1) (by omega)).2 (by omega)⟩)
      (fun i _ j _ hij ↦ Fin.ext (by
        have heq := hinj_vert (by omega) (by omega) hij
        omega))
      fun w hw ↦ ?_
    rw [mem_filter] at hw
    obtain ⟨t, ht, htw⟩ := hsurj w
    have ht_odd : t % 2 = 1 := by
      by_contra hne
      have ht_even : t % 2 = 0 := by omega
      have htX := (walk_getVert_mem_bipartite hB c ha t ht.le).1 ht_even
      exact Set.disjoint_left.mp hB.disjoint (htw ▸ htX) hw.2
    exact ⟨⟨t / 2, by omega⟩, mem_univ _, by rw [show 2 * (t / 2) + 1 = t by omega, htw]⟩
  exact ⟨hX_eq.trans hY_eq.symm, hX_eq ▸ hm2⟩

section CompleteBipartite

/-- A Hamiltonian simple graph on `Fintype.card V ≠ 1` vertices with a spanning bipartition `(X, Y)`
must be balanced (`X.ncard = Y.ncard`) with at least `2` vertices in each part. -/
theorem IsBipartiteWith.ncard_eq_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Set V} (hB : G.IsBipartiteWith X Y) (hcover : X ∪ Y = Set.univ)
    (hcard : Fintype.card V ≠ 1) (hH : G.IsHamiltonian) :
    X.ncard = Y.ncard ∧ 2 ≤ X.ncard := by
  obtain ⟨a, c, hc⟩ := hH hcard
  have ha_mem : a ∈ X ∨ a ∈ Y := (Set.mem_union _ _ _).mp (hcover.symm ▸ Set.mem_univ a)
  rcases ha_mem with haX | haY
  · exact ncard_eq_of_isHamiltonianCycle_left hB haX hc
  · obtain ⟨heq, hle⟩ := ncard_eq_of_isHamiltonianCycle_left hB.symm haY hc
    exact ⟨heq.symm, heq ▸ hle⟩

/-- The balanced complete bipartite graph `K_{m, m}` is Hamiltonian whenever `2 ≤ m`. -/
theorem isHamiltonian_completeBipartiteGraph_fin {m : ℕ} (hm : 2 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).IsHamiltonian := by
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by
    simp only [Fintype.card_sum, Fintype.card_fin, two_mul]
  rw [isHamiltonian_iff_cycleGraph_isContained (by rw [hcard]; omega), hcard]
  let f : Fin (2 * m) → Fin m ⊕ Fin m := fun i ↦
    if i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩ else .inr ⟨i.val / 2, by omega⟩
  have hsub_par : ∀ {x y : Fin (2 * m)}, (x - y).val = 1 → x.val % 2 ≠ y.val % 2 := by
    intro x y hxy
    by_cases hle : y ≤ x
    · rw [Fin.sub_val_of_le hle] at hxy; omega
    · have hlt : x < y := lt_of_not_ge hle
      rw [Fin.coe_sub_iff_lt.mpr hlt] at hxy
      omega
  have hpar : ∀ {a b : Fin (2 * m)}, (cycleGraph (2 * m)).Adj a b → a.val % 2 ≠ b.val % 2 := by
    intro a b hab
    rw [cycleGraph_adj'] at hab
    rcases hab with h | h
    · exact hsub_par h
    · exact (hsub_par h).symm
  refine ⟨⟨f, fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · have hneq := hpar hij
    dsimp [f]
    split_ifs with hi hj
    · omega
    · simp
    · simp
    · omega
  · change f i = f j at hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
      simp only [f, hi, hj, ↓reduceIte, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
        Fin.ext_iff] at hij
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)

/-- Any complete bipartite graph `completeBipartiteGraph A B` between finite vertex types of equal
cardinality at least `2` is Hamiltonian. -/
theorem isHamiltonian_completeBipartiteGraph {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (hm : 2 ≤ Fintype.card A)
    (hcard : Fintype.card A = Fintype.card B) :
    (completeBipartiteGraph A B).IsHamiltonian := by
  let e : completeBipartiteGraph (Fin (Fintype.card A)) (Fin (Fintype.card A)) ≃g
      completeBipartiteGraph A B :=
    completeBipartiteGraphCongr (Fintype.equivFin A).symm (Fintype.equivFinOfCardEq hcard.symm).symm
  exact isHamiltonian_of_hom_bijective e.toHom e.bijective
    (isHamiltonian_completeBipartiteGraph_fin hm)

/-- A complete bipartite graph `completeBipartiteGraph A B` on finite types is Hamiltonian if and
only if either `|A| + |B| = 1` (singleton convention) or `2 ≤ |A| = |B|`. -/
theorem isHamiltonian_completeBipartiteGraph_iff {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] :
    (completeBipartiteGraph A B).IsHamiltonian ↔
      Fintype.card A + Fintype.card B = 1 ∨
        (2 ≤ Fintype.card A ∧ Fintype.card A = Fintype.card B) := by
  refine ⟨fun hH ↦ ?_, fun h ↦ ?_⟩
  · by_cases h1 : Fintype.card (A ⊕ B) = 1
    · left; simpa [Fintype.card_sum] using h1
    · right
      have hB := IsBipartiteWith.completeBipartiteGraph A B
      have hcov : Set.range (Sum.inl : A → A ⊕ B) ∪ Set.range Sum.inr = Set.univ := by
        ext x; cases x <;> simp
      obtain ⟨heq, hle⟩ := IsBipartiteWith.ncard_eq_of_isHamiltonian hB hcov h1 hH
      simp only [Set.ncard_range_of_injective Sum.inl_injective,
        Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card] at heq hle
      exact ⟨hle, heq⟩
  · rcases h with h1 | ⟨hm, heq⟩
    · exact IsHamiltonian.of_card_eq_one (by rw [Fintype.card_sum]; exact h1)
    · exact isHamiltonian_completeBipartiteGraph hm heq

/-- Any finite simple graph whose vertex set is covered by two sets `X` and `Y` of equal
cardinality `m ≥ 2` with every vertex in `X` adjacent to every vertex in `Y` is Hamiltonian. -/
theorem isHamiltonian_of_isCompleteBetween {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Set V} {m : ℕ} (hcover : X ∪ Y = Set.univ)
    (hcardX : X.ncard = m) (hcardY : Y.ncard = m) (hm : 2 ≤ m)
    (hadj : ∀ u ∈ X, ∀ v ∈ Y, G.Adj u v) : G.IsHamiltonian := by
  classical
  have hdisj : Disjoint X Y := IsCompleteBetween.disjoint (G := G) hadj
  let f : completeBipartiteGraph X Y →g G :=
    { toFun := Sum.elim Subtype.val Subtype.val
      map_rel' := by
        rintro (⟨u, hu⟩ | ⟨v, hv⟩) (⟨u', hu'⟩ | ⟨v', hv'⟩) h
        · simp at h
        · exact hadj u hu v' hv'
        · exact (hadj u' hu' v hv).symm
        · simp at h }
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (⟨u, hu⟩ | ⟨v, hv⟩) (⟨u', hu'⟩ | ⟨v', hv'⟩) heq
      · dsimp [f] at heq; exact congrArg Sum.inl (Subtype.ext heq)
      · dsimp [f] at heq; exact (Set.disjoint_left.mp hdisj hu (heq ▸ hv')).elim
      · dsimp [f] at heq; exact (Set.disjoint_left.mp hdisj hu' (heq ▸ hv)).elim
      · dsimp [f] at heq; exact congrArg Sum.inr (Subtype.ext heq)
    · intro w
      have hw : w ∈ X ∪ Y := hcover.symm ▸ Set.mem_univ w
      rcases hw with hwX | hwY
      · exact ⟨.inl ⟨w, hwX⟩, rfl⟩
      · exact ⟨.inr ⟨w, hwY⟩, rfl⟩
  have hcardX' : Fintype.card X = m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcardX]
  have hcardY' : Fintype.card Y = m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcardY]
  exact isHamiltonian_of_hom_bijective f hbij
    (isHamiltonian_completeBipartiteGraph (hcardX' ▸ hm) (hcardX'.trans hcardY'.symm))

end CompleteBipartite

section BipartiteBondyChvatal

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

private lemma isHamiltonian_or_exists_walk_of_sup_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hn : 3 ≤ Fintype.card V)
    (hH : (G ⊔ edge u v).IsHamiltonian) :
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

private lemma isHamiltonian_of_bipartite_walk_ncard_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Set V} {m : ℕ} {u v : V}
    (hB : G.IsBipartiteWith X Y) (hcover : X ∪ Y = Set.univ)
    (hcardX : X.ncard = m) (hcardY : Y.ncard = m) (hm : 2 ≤ m)
    (hu : u ∈ X) (hv : v ∈ Y)
    (hdeg : m < (G.neighborSet u).ncard + (G.neighborSet v).ncard)
    (p : G.Walk u v) (hp : p.IsHamiltonian) : G.IsHamiltonian := by
  classical
  have hcardV : Fintype.card V = 2 * m := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← hcover,
      Set.ncard_union_eq hB.disjoint, hcardX, hcardY, two_mul]
  have hpath : p.IsPath := hp.isPath
  have hlen : p.length = 2 * m - 1 := by rw [hp.length_eq, hcardV]
  let A : Finset (Fin m) := univ.filter fun k ↦ G.Adj u (p.getVert (2 * k.val + 1))
  let B : Finset (Fin m) := univ.filter fun k ↦ G.Adj (p.getVert (2 * k.val)) v
  have hcardA : (G.neighborSet u).ncard = #A := by
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun k _ ↦ p.getVert (2 * k.val + 1))
      (fun k hk ↦ by rw [mem_neighborFinset]; exact (mem_filter.mp hk).2)
      (fun i _ j _ hij ↦ ?_) fun w hw ↦ ?_
    · have heq := hpath.getVert_injOn (show 2 * i.val + 1 ≤ p.length by omega)
        (show 2 * j.val + 1 ≤ p.length by omega) hij
      exact Fin.ext (by omega)
    · rw [mem_neighborFinset] at hw
      have hwY : w ∈ Y := hB.mem_of_mem_adj hu hw
      obtain ⟨t, htw, ht⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
      have ht_odd : t % 2 = 1 := by
        by_contra hne
        have htX := (walk_getVert_mem_bipartite hB p hu t ht).1 (by omega)
        exact Set.disjoint_left.mp hB.disjoint (htw ▸ htX) hwY
      exact ⟨⟨t / 2, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
        rwa [show 2 * (t / 2) + 1 = t by omega, htw]⟩,
        by rw [show 2 * (t / 2) + 1 = t by omega, htw]⟩
  have hcardB : (G.neighborSet v).ncard = #B := by
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun k _ ↦ p.getVert (2 * k.val))
      (fun k hk ↦ by rw [mem_neighborFinset]; exact ((mem_filter.mp hk).2).symm)
      (fun i _ j _ hij ↦ ?_) fun w hw ↦ ?_
    · have heq := hpath.getVert_injOn (show 2 * i.val ≤ p.length by omega)
        (show 2 * j.val ≤ p.length by omega) hij
      exact Fin.ext (by omega)
    · rw [mem_neighborFinset] at hw
      have hwX : w ∈ X := hB.mem_of_mem_adj' hv hw.symm
      obtain ⟨t, htw, ht⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
      have ht_even : t % 2 = 0 := by
        by_contra hne
        have htY := (walk_getVert_mem_bipartite hB p hu t ht).2 (by omega)
        exact Set.disjoint_left.mp hB.disjoint hwX (htw ▸ htY)
      exact ⟨⟨t / 2, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
        rw [show 2 * (t / 2) = t by omega, htw]; exact hw.symm⟩,
        by rw [show 2 * (t / 2) = t by omega, htw]⟩
  have hinter_pos : 0 < #(A ∩ B) := by
    have hunion : #(A ∪ B) ≤ m := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin m)
    have hsum := card_union_add_card_inter A B
    omega
  obtain ⟨k, hkAB⟩ := Finset.card_pos.mp hinter_pos
  rw [mem_inter, mem_filter, mem_filter] at hkAB
  let i : ℕ := 2 * k.val
  have hi_le : i ≤ p.length := by omega
  have hip1_le : i + 1 ≤ p.length := by omega
  have hdisj : (p.take i).support.Disjoint (p.drop (i + 1)).support := by
    have hnd := hpath.support_nodup
    rw [← List.take_append_drop (i + 1) p.support, List.nodup_append'] at hnd
    intro w hwP hwQ; rw [Walk.support_take] at hwP
    rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hip1_le] at hwQ
    exact hnd.2.2 hwP hwQ
  have hne_sym : s(u, p.getVert (i + 1)) ≠ s(v, p.getVert i) := fun hsym ↦ by
    rcases Sym2.eq_iff.mp hsym with ⟨huv_eq, _⟩ | ⟨hu_eq, hv_eq⟩
    · exact Set.disjoint_left.mp hB.disjoint hu (huv_eq ▸ hv)
    · have hi0 := (hpath.getVert_eq_start_iff hi_le).mp hu_eq.symm
      have hip1 := (hpath.getVert_eq_end_iff hip1_le).mp hv_eq
      omega
  let cyc : G.Walk u u := Walk.cons hkAB.1.2
    ((p.drop (i + 1)).append (Walk.cons hkAB.2.2.symm (p.take i).reverse))
  have hcyc : cyc.IsCycle :=
    (hpath.take i).isCycle_cons_append_cons_reverse (hpath.drop (i + 1)) hdisj
      hkAB.1.2 hkAB.2.2.symm hne_sym
  have hcyc_len : cyc.length = Fintype.card V := by
    simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_reverse,
      Walk.take_length, Walk.drop_length]
    have hmin : i ⊓ p.length = i := Nat.min_eq_left hi_le
    omega
  exact (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcyc, hcyc_len⟩).isHamiltonian

section BipartiteStability
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Bipartite Bondy–Chvátal single-pair stability** (neighborhood-cardinality form): if `G` has
a balanced bipartition `(X, Y)` covering `V` with `|X| = |Y| = m ≥ 2`, `u ∈ X`, `v ∈ Y`, and
`m < (G.neighborSet u).ncard + (G.neighborSet v).ncard`, then adjoining `{u, v}` preserves
Hamiltonicity. -/
theorem isHamiltonian_sup_edge_iff_bipartite_ncard {G : SimpleGraph V}
    {X Y : Set V} {m : ℕ} {u v : V}
    (hB : G.IsBipartiteWith X Y) (hcover : X ∪ Y = Set.univ)
    (hcardX : X.ncard = m) (hcardY : Y.ncard = m) (hm : 2 ≤ m)
    (hu : u ∈ X) (hv : v ∈ Y)
    (hdeg : m < (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    (G ⊔ edge u v).IsHamiltonian ↔ G.IsHamiltonian := by
  refine ⟨fun hH ↦ ?_, fun hG ↦ hG.mono le_sup_left⟩
  by_cases hadj : G.Adj u v
  · have hle : edge u v ≤ G := fun a b hab ↦ by
      rw [edge_adj] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    rwa [sup_eq_left.mpr hle] at hH
  · have hcardV : 3 ≤ Fintype.card V := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← hcover,
        Set.ncard_union_eq hB.disjoint, hcardX, hcardY]
      omega
    rcases isHamiltonian_or_exists_walk_of_sup_edge hcardV hH with hG | ⟨p, hp⟩
    · exact hG
    · exact isHamiltonian_of_bipartite_walk_ncard_sum hB hcover hcardX hcardY hm hu hv hdeg p hp

/-- **Bipartite Bondy–Chvátal single-pair stability**: if `G` has a balanced bipartition `(X, Y)`
covering `V` with `|X| = |Y| = m ≥ 2`, `u ∈ X`, `v ∈ Y`, and `m < G.degree u + G.degree v`, then
`G ⊔ SimpleGraph.edge u v` is Hamiltonian if and only if `G` is Hamiltonian. -/
theorem isHamiltonian_sup_edge_iff_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Set V} {m : ℕ} {u v : V}
    (hB : G.IsBipartiteWith X Y) (hcover : X ∪ Y = Set.univ)
    (hcardX : X.ncard = m) (hcardY : Y.ncard = m) (hm : 2 ≤ m)
    (hu : u ∈ X) (hv : v ∈ Y) (hdeg : m < G.degree u + G.degree v) :
    (G ⊔ edge u v).IsHamiltonian ↔ G.IsHamiltonian := by
  apply isHamiltonian_sup_edge_iff_bipartite_ncard hB hcover hcardX hcardY hm hu hv
  rwa [ncard_neighborSet, ncard_neighborSet]

end BipartiteStability
end BipartiteBondyChvatal

section MoonMoser
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Moon–Moser bipartite Ore theorem** (1963, neighborhood-cardinality form): if `G` has a
balanced bipartition `(X, Y)` covering `V` with `|X| = |Y| = m ≥ 2` and every non-adjacent
cross-pair `u ∈ X`, `v ∈ Y` satisfies `m < (G.neighborSet u).ncard + (G.neighborSet v).ncard`,
then `G` is Hamiltonian. -/
theorem isHamiltonian_of_bipartite_ore_ncard {G : SimpleGraph V} {X Y : Set V} {m : ℕ}
    (hB : G.IsBipartiteWith X Y) (hcover : X ∪ Y = Set.univ)
    (hcardX : X.ncard = m) (hcardY : Y.ncard = m) (hm : 2 ≤ m)
    (hore : ∀ u ∈ X, ∀ v ∈ Y, ¬ G.Adj u v →
      m < (G.neighborSet u).ncard + (G.neighborSet v).ncard) :
    G.IsHamiltonian := by
  classical
  suffices haux : ∀ (k : ℕ) (H : SimpleGraph V),
      H.IsBipartiteWith X Y →
      (∀ u ∈ X, ∀ v ∈ Y, ¬ H.Adj u v →
        m < (H.neighborSet u).ncard + (H.neighborSet v).ncard) →
      (Fintype.card V).choose 2 - H.edgeSet.ncard = k →
      H.IsHamiltonian from haux _ G hB hore rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro H hBH horeH hdiff
    by_cases hcomp : ∀ u ∈ X, ∀ v ∈ Y, H.Adj u v
    · exact isHamiltonian_of_isCompleteBetween hcover hcardX hcardY hm hcomp
    · push Not at hcomp
      obtain ⟨u, hu, v, hv, hnot⟩ := hcomp
      have huv : u ≠ v := fun heq ↦ Set.disjoint_left.mp hBH.disjoint hu (heq ▸ hv)
      have hdeg := horeH u hu v hv hnot
      let H' := H ⊔ edge u v
      have hBH' : H'.IsBipartiteWith X Y :=
        { disjoint := hBH.disjoint
          mem_of_adj := fun a b hab ↦ by
            rw [sup_adj, edge_adj] at hab
            rcases hab with hab | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
            · exact hBH.mem_of_adj hab
            · exact .inl ⟨hu, hv⟩
            · exact .inr ⟨hv, hu⟩ }
      have horeH' : ∀ a ∈ X, ∀ b ∈ Y, ¬ H'.Adj a b →
          m < (H'.neighborSet a).ncard + (H'.neighborSet b).ncard := fun a ha b hb hnot' ↦ by
        have hnotH : ¬ H.Adj a b := fun h ↦ hnot' ((le_sup_left : H ≤ H') h)
        have hle_a : (H.neighborSet a).ncard ≤ (H'.neighborSet a).ncard :=
          Set.ncard_le_ncard (neighborSet_mono le_sup_left a)
        have hle_b : (H.neighborSet b).ncard ≤ (H'.neighborSet b).ncard :=
          Set.ncard_le_ncard (neighborSet_mono le_sup_left b)
        exact lt_of_lt_of_le (horeH a ha b hb hnotH) (Nat.add_le_add hle_a hle_b)
      have hlt : H.edgeSet.ncard < H'.edgeSet.ncard :=
        Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.mpr (H.lt_sup_edge u v huv hnot))
      have hle : H'.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
        rw [← Set.fintypeCard_eq_ncard, card_edgeSet]
        exact card_edgeFinset_le_card_choose_two
      exact (isHamiltonian_sup_edge_iff_bipartite_ncard hBH hcover hcardX hcardY hm hu hv hdeg).mp
        (ih ((Fintype.card V).choose 2 - H'.edgeSet.ncard) (by omega) H' hBH' horeH' rfl)

/-- **Moon–Moser bipartite Ore theorem** (1963): if `G` has a balanced bipartition `(X, Y)`
covering `V` with `|X| = |Y| = m ≥ 2` and `m < G.degree u + G.degree v` for every non-adjacent
cross-pair `u ∈ X`, `v ∈ Y`, then `G` is Hamiltonian. -/
theorem isHamiltonian_of_bipartite_ore {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Set V} {m : ℕ} (hB : G.IsBipartiteWith X Y) (hcover : X ∪ Y = Set.univ)
    (hcardX : X.ncard = m) (hcardY : Y.ncard = m) (hm : 2 ≤ m)
    (hore : ∀ u ∈ X, ∀ v ∈ Y, ¬ G.Adj u v → m < G.degree u + G.degree v) :
    G.IsHamiltonian := by
  apply isHamiltonian_of_bipartite_ore_ncard hB hcover hcardX hcardY hm
  intro u hu v hv hnot
  rw [ncard_neighborSet, ncard_neighborSet]
  exact hore u hu v hv hnot

/-- **Moon–Moser bipartite Dirac theorem** (1963, neighborhood-cardinality form): if `G` has a
balanced bipartition `(X, Y)` covering `V` with `|X| = |Y| = m ≥ 2` and
`m < 2 * (G.neighborSet v).ncard` for every `v : V`, then `G` is Hamiltonian. -/
theorem isHamiltonian_of_bipartite_dirac_ncard {G : SimpleGraph V} {X Y : Set V} {m : ℕ}
    (hB : G.IsBipartiteWith X Y) (hcover : X ∪ Y = Set.univ)
    (hcardX : X.ncard = m) (hcardY : Y.ncard = m) (hm : 2 ≤ m)
    (hdirac : ∀ v : V, m < 2 * (G.neighborSet v).ncard) :
    G.IsHamiltonian :=
  isHamiltonian_of_bipartite_ore_ncard hB hcover hcardX hcardY hm fun u _ v _ _ ↦ by
    have hu := hdirac u
    have hv := hdirac v
    omega

/-- **Moon–Moser bipartite Dirac theorem** (1963): if `G` has a balanced bipartition `(X, Y)`
covering `V` with `|X| = |Y| = m ≥ 2` and `m < 2 * G.degree v` for every `v : V`, then `G` is
Hamiltonian. -/
theorem isHamiltonian_of_bipartite_dirac {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Set V} {m : ℕ} (hB : G.IsBipartiteWith X Y) (hcover : X ∪ Y = Set.univ)
    (hcardX : X.ncard = m) (hcardY : Y.ncard = m) (hm : 2 ≤ m)
    (hdirac : ∀ v : V, m < 2 * G.degree v) :
    G.IsHamiltonian :=
  isHamiltonian_of_bipartite_ore hB hcover hcardX hcardY hm fun u _ v _ _ ↦ by
    have hu := hdirac u
    have hv := hdirac v
    omega

end MoonMoser

section Witnesses

/-- The two-edge matching graph on `Fin 2 ⊕ Fin 2` with edges `{inl 0, inr 0}` and
`{inl 1, inr 1}`, witnessing sharpness of the bipartite Dirac, Ore, and Bondy–Chvátal bounds. -/
@[expose] def bipartiteTwoEdgeGraph : SimpleGraph (Fin 2 ⊕ Fin 2) where
  Adj
    | .inl i, .inr j => i = j
    | .inr i, .inl j => i = j
    | _, _ => False
  symm.symm u v := by cases u <;> cases v <;> simp [eq_comm]
  loopless.irrefl u := by cases u <;> simp

/-- Definitional expansion of `PaperLib.SimpleGraph.bipartiteTwoEdgeGraph`. -/
theorem bipartiteTwoEdgeGraph_def : bipartiteTwoEdgeGraph = SimpleGraph.mk
    (fun u v : Fin 2 ⊕ Fin 2 ↦ match u, v with
      | .inl i, .inr j => i = j
      | .inr i, .inl j => i = j
      | _, _ => False)
    ⟨fun u v ↦ by cases u <;> cases v <;> simp [eq_comm]⟩
    ⟨fun u ↦ by cases u <;> simp⟩ := rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.bipartiteTwoEdgeGraph`. -/
@[simp, grind =] theorem bipartiteTwoEdgeGraph_adj (u v : Fin 2 ⊕ Fin 2) :
    bipartiteTwoEdgeGraph.Adj u v ↔ match u, v with
      | .inl i, .inr j => i = j
      | .inr i, .inl j => i = j
      | _, _ => False := Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.bipartiteTwoEdgeGraph`. -/
instance instDecidableRelBipartiteTwoEdgeGraph :
    DecidableRel bipartiteTwoEdgeGraph.Adj
  | .inl i, .inr j => inferInstanceAs (Decidable (i = j))
  | .inr i, .inl j => inferInstanceAs (Decidable (i = j))
  | .inl _, .inl _ => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

private lemma bipartiteTwoEdgeGraph_not_reachable :
    ¬ bipartiteTwoEdgeGraph.Reachable (.inl 0) (.inl 1) := by
  rintro ⟨p⟩
  let idx : Fin 2 ⊕ Fin 2 → Fin 2 := Sum.elim id id
  have hconst : ∀ {a b : Fin 2 ⊕ Fin 2}, bipartiteTwoEdgeGraph.Walk a b → idx a = idx b := by
    intro a b w
    induction w with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      have hxy_idx : idx x = idx y := by
        cases x <;> cases y <;> simp_all [idx]
      exact hxy_idx.trans ih
  have h01 := hconst p
  simp [idx] at h01

/-- **Sharpness witness for Moon–Moser's bipartite Dirac and Ore bounds**: on `Fin 2 ⊕ Fin 2`,
`bipartiteTwoEdgeGraph` is balanced bipartite with `m = 2`, every vertex has degree `1`
(`2 * deg v = m`), every non-adjacent cross-pair has degree sum `2 = m`, and the graph is
disconnected and therefore not Hamiltonian. -/
theorem not_isHamiltonian_bipartite_sharpness :
    let X : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inl
    let Y : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inr
    bipartiteTwoEdgeGraph.IsBipartiteWith X Y ∧
      X ∪ Y = Set.univ ∧ X.ncard = 2 ∧ Y.ncard = 2 ∧
      (∀ v : Fin 2 ⊕ Fin 2, bipartiteTwoEdgeGraph.degree v = 1 ∧
        2 * bipartiteTwoEdgeGraph.degree v = 2) ∧
      (∀ u ∈ X, ∀ v ∈ Y, ¬ bipartiteTwoEdgeGraph.Adj u v →
        bipartiteTwoEdgeGraph.degree u + bipartiteTwoEdgeGraph.degree v = 2) ∧
      ¬ bipartiteTwoEdgeGraph.IsHamiltonian := by
  have hdeg1 : ∀ v : Fin 2 ⊕ Fin 2, bipartiteTwoEdgeGraph.degree v = 1 := by decide
  refine ⟨⟨Set.disjoint_range_iff.mpr fun _ _ ↦ Sum.inl_ne_inr, fun u v hadj ↦ ?_⟩, ?_, ?_, ?_,
    fun v ↦ ⟨hdeg1 v, by rw [hdeg1 v]⟩, fun u _ v _ _ ↦ by rw [hdeg1 u, hdeg1 v], fun hH ↦ ?_⟩
  · cases u <;> cases v <;> simp_all
  · ext x; cases x <;> simp
  · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  · exact bipartiteTwoEdgeGraph_not_reachable (hH.connected.preconnected (.inl 0) (.inl 1))

/-- **Sharpness witness for bipartite Bondy–Chvátal stability**: adjoining `{inl 0, inr 1}` to
`bipartiteTwoEdgeGraph` yields a balanced bipartite path `P₄` (`m = 2`) that is not Hamiltonian,
in which the non-adjacent cross-pair `(inl 1, inr 0)` has degree sum `2 = m`, yet adjoining
`{inl 1, inr 0}` produces `K_{2, 2}` and restores Hamiltonicity. -/
theorem not_isHamiltonian_bipartite_stability_sharpness :
    let G' : SimpleGraph (Fin 2 ⊕ Fin 2) := bipartiteTwoEdgeGraph ⊔ edge (.inl 0) (.inr 1)
    let X : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inl
    let Y : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inr
    G'.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧ X.ncard = 2 ∧ Y.ncard = 2 ∧
      ¬ G'.IsHamiltonian ∧ G'.degree (.inl 1) + G'.degree (.inr 0) = 2 ∧
      (G' ⊔ edge (.inl 1) (.inr 0)).IsHamiltonian := by
  classical
  let G' : SimpleGraph (Fin 2 ⊕ Fin 2) := bipartiteTwoEdgeGraph ⊔ edge (.inl 0) (.inr 1)
  have hB' : G'.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    { disjoint := Set.disjoint_range_iff.mpr fun _ _ ↦ Sum.inl_ne_inr
      mem_of_adj := fun u v hadj ↦ by
        rw [sup_adj, edge_adj] at hadj
        rcases hadj with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        · cases u <;> cases v <;> simp_all
        · exact .inl ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
        · exact .inr ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩ }
  have hnotH : ¬ G'.IsHamiltonian := by
    intro hH
    obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle (.inl 1)
    have hadj_snd : G'.Adj (.inl 1) c.snd := c.adj_snd hc.isCycle.not_nil
    have hadj_pen : G'.Adj (.inl 1) c.penultimate := (c.adj_penultimate hc.isCycle.not_nil).symm
    have huniq : ∀ w : Fin 2 ⊕ Fin 2, G'.Adj (.inl 1) w → w = .inr 1 := fun w hw ↦ by
      rw [sup_adj, edge_adj] at hw
      rcases hw with h | ⟨⟨h1, _⟩ | ⟨h1, _⟩, _⟩
      · cases w <;> simp_all
      · exact absurd h1 (by decide)
      · exact absurd h1 Sum.inl_ne_inr
    exact hc.isCycle.snd_ne_penultimate
      ((huniq c.snd hadj_snd).trans (huniq c.penultimate hadj_pen).symm)
  have hdeg_sum : G'.degree (.inl 1) + G'.degree (.inr 0) = 2 := by
    have h1 : G'.neighborFinset (.inl 1) = {.inr 1} := by
      ext w; rw [mem_neighborFinset, mem_singleton, sup_adj, edge_adj]
      rcases w with i | i <;> fin_cases i <;> simp
    have h2 : G'.neighborFinset (.inr 0) = {.inl 0} := by
      ext w; rw [mem_neighborFinset, mem_singleton, sup_adj, edge_adj]
      rcases w with i | i <;> fin_cases i <;> simp
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, h1, h2,
      card_singleton, card_singleton]
  have hsupH : (G' ⊔ edge (.inl 1) (.inr 0)).IsHamiltonian := by
    have hcomp : (G' ⊔ edge (.inl 1) (.inr 0)) = completeBipartiteGraph (Fin 2) (Fin 2) := by
      ext u v; rw [sup_adj, sup_adj, edge_adj, edge_adj, completeBipartiteGraph_adj]
      rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;> simp
    rw [hcomp]
    exact isHamiltonian_completeBipartiteGraph_fin (by decide)
  refine ⟨hB', ?_, ?_, ?_, hnotH, hdeg_sum, hsupH⟩
  · ext x; cases x <;> simp
  · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]

end Witnesses
end PaperLib.SimpleGraph
