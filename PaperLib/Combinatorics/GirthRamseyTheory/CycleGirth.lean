module

public import Mathlib.Combinatorics.SimpleGraph.Girth

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Graphs, Extended Girth, Transversal Alteration, and Forest Containment

This module develops foundational cycle-girth characterizations, chromatic-independence bounds,
short-cycle edge and vertex transversal alteration lemmas, and Szekeres–Wilf minimum-degree
colorability and forest containment theorems for simple graphs.

## Main declarations

- `SimpleGraph.not_isAcyclic_cycleGraph`, `SimpleGraph.isAcyclic_cycleGraph_iff`,
  `SimpleGraph.egirth_cycleGraph_of_le_two`, `SimpleGraph.egirth_cycleGraph_of_three_le`,
  `SimpleGraph.girth_cycleGraph_of_three_le`, `SimpleGraph.card_edgeFinset_cycleGraph`,
  `SimpleGraph.le_egirth_iff_forall_free_cycleGraph`, `SimpleGraph.cliqueFree_of_lt_egirth`:
  acyclicity, extended girth, girth, and edge count of `cycleGraph n`, together with short-cycle
  freeness and clique-freeness criteria from lower bounds on `egirth`.
- `SimpleGraph.not_isAcyclic_of_three_le_chromaticNumber`,
  `SimpleGraph.egirth_eq_coe_girth_of_not_isAcyclic`,
  `SimpleGraph.le_girth_of_le_egirth_of_three_le_chromaticNumber`,
  `SimpleGraph.Colorable.natCard_le_mul_indepNum`,
  `SimpleGraph.not_colorable_of_mul_indepNum_lt_natCard`,
  `SimpleGraph.IndepSetFree.indepNum_le`, `SimpleGraph.IndepSetFree.induce`:
  non-acyclicity of graphs with chromatic number at least `3`, comparison between `egirth` and
  `girth`, color-class upper bounds on vertex cardinality via `indepNum`, and `IndepSetFree`
  monotonicity and `indepNum` bounds.
- `SimpleGraph.le_egirth_deleteEdges_of_forall_isCycle`,
  `SimpleGraph.le_egirth_induce_compl_of_forall_isCycle`,
  `SimpleGraph.le_egirth_induce_compl_of_forall_copy_cycleGraph`:
  short-cycle alteration lower bounds on the extended girth of edge-deleted subgraphs
  `G.deleteEdges S` and vertex-deleted induced subgraphs `G.induce Uᶜ`.
- `SimpleGraph.colorable_of_forall_nonempty_exists_ncard_lt`,
  `SimpleGraph.exists_nonempty_forall_ncard_ge_of_not_colorable`,
  `SimpleGraph.IsAcyclic.isContained_of_forall_ncard_neighborSet_ge`,
  `SimpleGraph.IsAcyclic.isContained_of_not_colorable`:
  Szekeres–Wilf degeneracy colorability, dense induced-subgraph extraction for non-`d`-colorable
  graphs, greedy forest embedding into minimum-degree graphs, and forest containment in graphs of
  high chromatic number.

## References

* Itai Benjamini, Elad Tzalik, *On the Number of Shortest Paths in Graphs*, arXiv:2311.10014
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### Cycle graphs, extended girth, and short-cycle exclusion -/

/-- Deleting any single vertex from the cycle graph `cycleGraph n` yields an acyclic induced
subgraph. -/
private lemma isAcyclic_induce_compl_singleton_cycleGraph {n : ℕ} (x : Fin n) :
    ((cycleGraph n).induce ({x}ᶜ : Set (Fin n))).IsAcyclic := by
  have : NeZero n := x.neZero
  refine isAcyclic_of_forall_adj_le_eq (fun v : ({x}ᶜ : Set (Fin n)) ↦ (v.val - x).val) ?_
  have key : ∀ {v u : ({x}ᶜ : Set (Fin n))},
      (cycleGraph n).Adj v.val u.val → (u.val - x).val ≤ (v.val - x).val → v.val = u.val + 1 := by
    intro v u hadj hle
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with huv | hvu
    · exfalso
      have hux : u.val ≠ x := u.property
      have hn2 : 2 ≤ n := by
        by_contra! hn1
        have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
        exact hux (hsub.elim u.val x)
      have hsub : u.val - x = (v.val - x) + 1 := by rw [huv, add_sub_right_comm]
      have hval : (u.val - x).val = ((v.val - x).val + 1) % n := by
        rw [hsub, Fin.val_add, Fin.val_one_of_two_le hn2]
      have hle_n : (v.val - x).val + 1 ≤ n := (v.val - x).isLt
      rcases eq_or_lt_of_le hle_n with heq | hlt'
      · rw [heq, Nat.mod_self] at hval
        exact sub_ne_zero.mpr hux (Fin.ext hval)
      · rw [Nat.mod_eq_of_lt hlt'] at hval
        omega
    · exact hvu
  intro v u w hvu hvw hleu hlew
  have hu := key (induce_adj.mp hvu) hleu
  have hw := key (induce_adj.mp hvw) hlew
  exact Subtype.ext (add_right_cancel (hu.symm.trans hw))

/-- The cycle graph `cycleGraph n` is not acyclic when `3 ≤ n`. -/
theorem not_isAcyclic_cycleGraph {n : ℕ} (hn : 3 ≤ n) : ¬ (cycleGraph n).IsAcyclic := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact not_isAcyclic_iff_exists_isCycle.mpr ⟨0, cycleGraph.cycle m, cycleGraph.isCycle_cycle⟩

/-- The cycle graph `cycleGraph n` is acyclic if and only if `n ≤ 2`. -/
@[simp, grind =]
theorem isAcyclic_cycleGraph_iff {n : ℕ} : (cycleGraph n).IsAcyclic ↔ n ≤ 2 :=
  ⟨fun h ↦ not_lt.mp fun hn ↦ not_isAcyclic_cycleGraph hn h,
    fun hn ↦ .of_card_le_two (by simpa using hn)⟩

/-- For `n ≤ 2`, the extended girth of `cycleGraph n` is `⊤`. -/
theorem egirth_cycleGraph_of_le_two {n : ℕ} (hn : n ≤ 2) : (cycleGraph n).egirth = ⊤ :=
  (isAcyclic_cycleGraph_iff.mpr hn).egirth_eq_top

/-- For `3 ≤ n`, the extended girth of `cycleGraph n` equals `n`. -/
theorem egirth_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).egirth = n := by
  refine le_antisymm ?_ (le_egirth.mpr fun a w hw ↦ ?_)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simpa using (cycleGraph.isCycle_cycle (n := m)).egirth_le_length
  · by_contra! hlt
    have hlt' : w.length < n := Nat.cast_lt.mp hlt
    have hmem_eq : ∀ z : Fin n, z ∈ w.support ↔ z ∈ w.support.tail := by
      cases w with
      | nil => exact False.elim (hw.not_nil Walk.Nil.nil)
      | cons hadj w' =>
        intro z
        simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
        exact ⟨fun hz ↦ hz.elim (fun hza ↦ hza ▸ w'.end_mem_support) id, Or.inr⟩
    have hcard : #w.support.tail.toFinset < #(Finset.univ : Finset (Fin n)) := by
      rw [List.toFinset_card_of_nodup hw.support_nodup, List.length_tail, w.length_support,
        Nat.add_sub_cancel, Finset.card_univ, Fintype.card_fin]
      exact hlt'
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    rw [List.mem_toFinset, ← hmem_eq] at hx
    have hsupp : ∀ z ∈ w.support, z ∈ ({x}ᶜ : Set (Fin n)) :=
      fun z hz hzx ↦ hx (hzx ▸ hz)
    have hcyc : (w.induce ({x}ᶜ : Set (Fin n)) hsupp).IsCycle :=
      Walk.IsCycle.of_map (f := (Embedding.induce ({x}ᶜ : Set (Fin n))).toHom)
        (by rwa [w.map_induce hsupp])
    exact isAcyclic_induce_compl_singleton_cycleGraph x _ hcyc

/-- For `3 ≤ n`, the girth of `cycleGraph n` equals `n`. -/
theorem girth_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).girth = n := by
  obtain ⟨a, w, hw, hgw⟩ := exists_girth_eq_length.mpr (not_isAcyclic_cycleGraph hn)
  have heg : (cycleGraph n).egirth = (cycleGraph n).girth :=
    le_antisymm (hgw ▸ hw.egirth_le_length) natCast_girth_le_egirth
  exact Nat.cast_injective (R := ℕ∞) (heg.symm.trans (egirth_cycleGraph_of_three_le hn))

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` has `n` edges. -/
theorem card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) : #(cycleGraph n).edgeFinset = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

/-- The extended girth of `G` is at least `g` if and only if `G` contains no copy of `cycleGraph m`
for every `m` with `3 ≤ m < g`. -/
theorem le_egirth_iff_forall_free_cycleGraph {V : Type*} {G : SimpleGraph V} {g : ℕ} :
    (g : ℕ∞) ≤ G.egirth ↔ ∀ m, 3 ≤ m → m < g → (cycleGraph m).Free G := by
  refine ⟨fun hg m hm hmg hc ↦ ?_, fun hfree ↦ le_egirth.mpr fun a w hw ↦ ?_⟩
  · have hle : (g : ℕ∞) ≤ m :=
      hg.trans (hc.egirth_le.trans_eq (egirth_cycleGraph_of_three_le hm))
    exact hmg.not_ge (Nat.cast_le.mp hle)
  · by_contra! hlt
    have hlt' : w.length < g := Nat.cast_lt.mp hlt
    have hm : 3 ≤ w.length := hw.three_le_length
    exact hfree w.length hm hlt' ((cycleGraph_isContained_iff hm).mpr ⟨a, w, hw, rfl⟩)

/-- Any graph `G` whose extended girth strictly exceeds `m ≥ 3` is `m`-clique-free. -/
theorem cliqueFree_of_lt_egirth {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (hg : (m : ℕ∞) < G.egirth) : G.CliqueFree m := by
  rw [cliqueFree_iff_free_top_fin]
  intro hc
  have hcm : cycleGraph m ⊑ G := hc.mono_left le_top
  have hle : G.egirth ≤ m := hcm.egirth_le.trans_eq (egirth_cycleGraph_of_three_le hm)
  exact hg.not_ge hle

/-! ### Chromatic–girth non-acyclicity and color-class independence bounds -/

/-- A graph whose chromatic number is at least `3` is not acyclic. -/
theorem not_isAcyclic_of_three_le_chromaticNumber {V : Type*} {G : SimpleGraph V}
    (h : 3 ≤ G.chromaticNumber) : ¬ G.IsAcyclic := by
  intro hG
  have hle : (3 : ℕ) ≤ 2 := Nat.cast_le.mp (h.trans hG.chromaticNumber_le_two)
  omega

/-- If `G` is not acyclic, its extended girth equals the coercion of its `ℕ`-valued girth. -/
theorem egirth_eq_coe_girth_of_not_isAcyclic {V : Type*} {G : SimpleGraph V}
    (h : ¬ G.IsAcyclic) : G.egirth = G.girth := by
  obtain ⟨a, w, hw, hgw⟩ := exists_girth_eq_length.mpr h
  exact le_antisymm (hgw ▸ hw.egirth_le_length) natCast_girth_le_egirth

/-- If `(g : ℕ∞) ≤ G.egirth` and `3 ≤ G.chromaticNumber`, then `g ≤ G.girth`. -/
theorem le_girth_of_le_egirth_of_three_le_chromaticNumber {V : Type*} {G : SimpleGraph V} {g : ℕ}
    (hg : (g : ℕ∞) ≤ G.egirth) (hχ : 3 ≤ G.chromaticNumber) : g ≤ G.girth := by
  rw [egirth_eq_coe_girth_of_not_isAcyclic (not_isAcyclic_of_three_le_chromaticNumber hχ)] at hg
  exact Nat.cast_le.mp hg

/-- Every `k`-colorable finite graph `G` on `V` satisfies `Nat.card V ≤ k * G.indepNum`. -/
theorem Colorable.natCard_le_mul_indepNum {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) : Nat.card V ≤ k * G.indepNum := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨C⟩ := hc
  have hpart : #(Finset.univ : Finset V) =
      ∑ i : Fin k, #{v ∈ (Finset.univ : Finset V) | C v = i} :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hpart]
  calc ∑ i : Fin k, #{v ∈ (Finset.univ : Finset V) | C v = i}
      ≤ ∑ _ : Fin k, G.indepNum := by
        refine Finset.sum_le_sum fun i _ ↦ IsIndepSet.card_le_indepNum ?_
        have hcoe : (({v ∈ (Finset.univ : Finset V) | C v = i} : Finset V) : Set V) =
            C.colorClass i := by
          ext v
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          rfl
        rw [hcoe]
        exact C.isIndepSet_colorClass i
    _ = k * G.indepNum := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- If `k * G.indepNum < Nat.card V` on a finite vertex type `V`, then `G` is not `k`-colorable. -/
theorem not_colorable_of_mul_indepNum_lt_natCard {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (h : k * G.indepNum < Nat.card V) : ¬ G.Colorable k :=
  fun hc ↦ h.not_ge hc.natCard_le_mul_indepNum

/-- If a finite graph `G` has no independent set of size `a ≥ 1`, then `G.indepNum ≤ a - 1`. -/
theorem IndepSetFree.indepNum_le {V : Type*} [Finite V] {G : SimpleGraph V} {a : ℕ}
    (ha : 1 ≤ a) (hG : G.IndepSetFree a) : G.indepNum ≤ a - 1 := by
  by_contra! hlt
  have ha_le : a ≤ G.indepNum := by
    rw [← Nat.sub_add_cancel ha]
    exact Nat.succ_le_of_lt hlt
  obtain ⟨s, hs⟩ := G.maximumIndepSet_exists
  have hcard : a ≤ #s := ha_le.trans_eq (G.maximumIndepSet_card_eq_indepNum s hs).symm
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hcard
  exact hG t ⟨hs.isIndepSet.mono (Finset.coe_subset.mpr hts), ht⟩

/-- Induced subgraphs inherit `IndepSetFree a`. -/
theorem IndepSetFree.induce {V : Type*} {G : SimpleGraph V} {a : ℕ}
    (hG : G.IndepSetFree a) (s : Set V) : (G.induce s).IndepSetFree a := by
  intro t ht
  refine hG (t.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
  rw [Finset.coe_map]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  exact ht.isIndepSet hx hy (Subtype.coe_ne_coe.mp hne)

/-! ### Short-cycle transversal alteration -/

/-- Deleting an edge set `S` that meets the edge list of every cycle of `G` of length `< g` yields
a subgraph of extended girth at least `g`. -/
theorem le_egirth_deleteEdges_of_forall_isCycle {V : Type*} {G : SimpleGraph V}
    {S : Set (Sym2 V)} {g : ℕ∞}
    (hS : ∀ (u : V) (w : G.Walk u u), w.IsCycle → (w.length : ℕ∞) < g → ∃ e ∈ w.edges, e ∈ S) :
    g ≤ (G.deleteEdges S).egirth := by
  refine le_egirth.mpr fun u w hw ↦ ?_
  by_contra! hlt
  have hcyc : (w.mapLe (G.deleteEdges_le S)).IsCycle := hw.mapLe (G.deleteEdges_le S)
  obtain ⟨e, he, heS⟩ := hS u (w.mapLe (G.deleteEdges_le S)) hcyc (by simpa using hlt)
  have he' : e ∈ w.edges := by simpa using he
  have hedge : e ∈ (G.deleteEdges S).edgeSet := w.edges_subset_edgeSet he'
  rw [edgeSet_deleteEdges] at hedge
  exact hedge.2 heS

/-- Deleting a vertex set `U` that meets the support of every cycle of `G` of length `< g` yields
an induced subgraph `G.induce Uᶜ` of extended girth at least `g`. -/
theorem le_egirth_induce_compl_of_forall_isCycle {V : Type*} {G : SimpleGraph V}
    {U : Set V} {g : ℕ∞}
    (hU : ∀ (u : V) (w : G.Walk u u), w.IsCycle → (w.length : ℕ∞) < g → ∃ x ∈ w.support, x ∈ U) :
    g ≤ (G.induce Uᶜ).egirth := by
  refine le_egirth.mpr fun u w hw ↦ ?_
  by_contra! hlt
  let f : G.induce Uᶜ ↪g G := Embedding.induce Uᶜ
  have hcyc : (w.map f.toHom).IsCycle := hw.map f.injective
  obtain ⟨x, hx, hxU⟩ := hU (f u) (w.map f.toHom) hcyc (by simpa using hlt)
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨z, -, rfl⟩ := hx
  exact z.property hxU

/-- Deleting a vertex set `U` that hits the image of every copy of `cycleGraph m` (`3 ≤ m < g`) in
`G` yields an induced subgraph `G.induce Uᶜ` of extended girth at least `g`. -/
theorem le_egirth_induce_compl_of_forall_copy_cycleGraph {V : Type*} {G : SimpleGraph V}
    {U : Set V} {g : ℕ}
    (hU : ∀ m, 3 ≤ m → m < g → ∀ f : Copy (cycleGraph m) G, ∃ i : Fin m, f i ∈ U) :
    (g : ℕ∞) ≤ (G.induce Uᶜ).egirth := by
  refine le_egirth_iff_forall_free_cycleGraph.mpr fun m hm hmg ⟨f₀⟩ ↦ ?_
  obtain ⟨i, hi⟩ := hU m hm hmg ((Copy.induce G Uᶜ).comp f₀)
  exact (f₀ i).property hi

/-! ### Szekeres–Wilf minimum-degree colorability and forest containment -/

/-- **Szekeres–Wilf degeneracy colorability.** On a finite vertex type `V`, if `1 ≤ d` and every
nonempty subset `S ⊆ V` contains a vertex with fewer than `d` neighbors in `S`, then `G` is
`d`-colorable. -/
theorem colorable_of_forall_nonempty_exists_ncard_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ S : Set V, S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard < d) :
    G.Colorable d := by
  classical
  suffices ∀ n (S : Set V), S.ncard = n →
      ∃ c : V → Fin d, ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w by
    obtain ⟨c, hc⟩ := this Set.univ.ncard Set.univ rfl
    exact ⟨Coloring.mk c fun {u w} hadj ↦ hc u trivial w trivial hadj⟩
  intro n
  induction n with
  | zero =>
    intro S hS0
    have hS : S = ∅ := (Set.ncard_eq_zero (s := S)).mp hS0
    refine ⟨fun _ ↦ ⟨0, hd⟩, ?_⟩
    rw [hS]
    intro u hu
    exact False.elim hu
  | succ k ih =>
    intro S hSk
    have hSne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨v, hvS, hvdeg⟩ := hdeg S hSne
    have hcard_diff : (S \ {v}).ncard = k := by
      have h1 := Set.ncard_sdiff_singleton_add_one hvS
      omega
    obtain ⟨c', hc'⟩ := ih (S \ {v}) hcard_diff
    let N : Set V := {w ∈ S \ {v} | G.Adj v w}
    have hN_sub : N ⊆ {w ∈ S | G.Adj v w} := fun w hw ↦ ⟨hw.1.1, hw.2⟩
    have himg_lt : (c' '' N).ncard < (Set.univ : Set (Fin d)).ncard := by
      calc (c' '' N).ncard
          ≤ N.ncard := Set.ncard_image_le (Set.toFinite N)
        _ ≤ {w ∈ S | G.Adj v w}.ncard := Set.ncard_le_ncard hN_sub
        _ < d := hvdeg
        _ = (Set.univ : Set (Fin d)).ncard := by simp
    obtain ⟨col, -, hcol⟩ :=
      Set.not_subset.mp fun hsub ↦ himg_lt.not_ge (Set.ncard_le_ncard hsub)
    refine ⟨Function.update c' v col, fun x hx y hy hxy ↦ ?_⟩
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hxy.ne'
      have hyN : y ∈ N := ⟨⟨hy, hyv⟩, hxy⟩
      rw [Function.update_self, Function.update_of_ne hyv]
      exact fun heq ↦ hcol ⟨y, hyN, heq.symm⟩
    · by_cases hyv : y = v
      · subst hyv
        have hxN : x ∈ N := ⟨⟨hx, hxv⟩, hxy.symm⟩
        rw [Function.update_of_ne hxv, Function.update_self]
        exact fun heq ↦ hcol ⟨x, hxN, heq⟩
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hc' x ⟨hx, hxv⟩ y ⟨hy, hyv⟩ hxy

/-- Contrapositive of Szekeres–Wilf colorability: if a finite graph `G` is not `d`-colorable for
`1 ≤ d`, then some nonempty subset `S ⊆ V` has induced minimum degree at least `d`. -/
theorem exists_nonempty_forall_ncard_ge_of_not_colorable {V : Type*} [Finite V] {G : SimpleGraph V}
    {d : ℕ} (hd : 1 ≤ d) (hnc : ¬ G.Colorable d) :
    ∃ S : Set V, S.Nonempty ∧ ∀ v ∈ S, d ≤ {w ∈ S | G.Adj v w}.ncard := by
  by_contra! h
  exact hnc (colorable_of_forall_nonempty_exists_ncard_lt hd h)

/-- **Greedy forest containment under minimum degree.** Every finite acyclic graph `T` on at most
`d + 1` vertices embeds as a subgraph into any nonempty finite graph `G` of minimum degree at
least `d`. -/
theorem IsAcyclic.isContained_of_forall_ncard_neighborSet_ge {W V : Type*} [Finite W] [Finite V]
    {T : SimpleGraph W} {G : SimpleGraph V} {d : ℕ} (hT : T.IsAcyclic)
    (hcard : Nat.card W ≤ d + 1) (hV : Nonempty V)
    (hdeg : ∀ v : V, d ≤ (G.neighborSet v).ncard) : T ⊑ G := by
  have := Fintype.ofFinite W
  classical
  let l : List W := (Finset.univ : Finset W).toList
  obtain ⟨S, hperm, hel⟩ := List.exists_perm_isOneDegenerateOrder (G := T)
    (hT.induce {i | i ∈ l})
  have hnd : S.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hlen : S.length ≤ d + 1 := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hcard
  have hmemS : ∀ w : W, w ∈ S := fun w ↦
    hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ w))
  suffices ∀ (L : List W), L.Nodup → List.IsOneDegenerateOrder T.Adj L → L.length ≤ d + 1 →
      ∃ f : W → V, Set.InjOn f {w | w ∈ L} ∧
        ∀ x ∈ L, ∀ y ∈ L, T.Adj x y → G.Adj (f x) (f y) by
    obtain ⟨f, hinj, hadj⟩ := this S hnd hel hlen
    exact ⟨⟨⟨f, fun {x y} hxy ↦ hadj x (hmemS x) y (hmemS y) hxy⟩,
      fun x y hxy ↦ hinj (hmemS x) (hmemS y) hxy⟩⟩
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ _ _
    refine ⟨fun _ ↦ hV.some, ?_, ?_⟩
    · intro x hx
      exact False.elim (List.not_mem_nil hx)
    · intro x hx
      exact False.elim (List.not_mem_nil hx)
  | append_singleton L' z ih =>
    intro hndL helL hlenL
    rw [List.nodup_append] at hndL
    obtain ⟨hnd', -, hdisj⟩ := hndL
    have hz : z ∉ L' := fun hz' ↦ hdisj z hz' z (List.mem_singleton_self z) rfl
    have hlen' : L'.length ≤ d := by
      rw [List.length_append, List.length_singleton] at hlenL
      omega
    obtain ⟨f', hinj', hadj'⟩ := ih hnd' helL.of_append_singleton (Nat.le_succ_of_le hlen')
    let img : Set V := f' '' {w | w ∈ L'}
    have hcard_L' : {w | w ∈ L'}.ncard ≤ L'.length := by
      have hcoe : ({w | w ∈ L'} : Set W) = (L'.toFinset : Set W) := by
        ext w
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
      rw [hcoe, Set.ncard_coe_finset]
      exact List.toFinset_card_le L'
    have hcard_img : img.ncard ≤ L'.length :=
      (Set.ncard_image_le (Set.toFinite _)).trans hcard_L'
    have hexists_v : ∃ v : V, v ∉ img ∧ ∀ u ∈ L', T.Adj z u → G.Adj v (f' u) := by
      by_cases hnb : ∃ u ∈ L', T.Adj z u
      · obtain ⟨u, huL', hzu⟩ := hnb
        have hfu_mem : f' u ∈ img := ⟨u, huL', rfl⟩
        have hfu_not_nb : f' u ∉ G.neighborSet (f' u) := G.loopless.irrefl (f' u)
        have hnot_sub : ¬ (G.neighborSet (f' u) ⊆ img) := by
          intro hsub
          have hsub' : G.neighborSet (f' u) ⊆ img \ {f' u} :=
            fun v hvn ↦ ⟨hsub hvn, fun hv ↦ hfu_not_nb (hv ▸ hvn)⟩
          have h1 : (img \ {f' u}).ncard + 1 = img.ncard :=
            Set.ncard_sdiff_singleton_add_one hfu_mem
          have h2 : (G.neighborSet (f' u)).ncard ≤ (img \ {f' u}).ncard :=
            Set.ncard_le_ncard hsub'
          have hd_le := hdeg (f' u)
          omega
        obtain ⟨v, hvn, hvi⟩ := Set.not_subset.mp hnot_sub
        refine ⟨v, hvi, fun x hxL' hzx ↦ ?_⟩
        have hxu : x = u := helL.last x hxL' u huL' hzx hzu
        subst hxu
        exact (G.mem_neighborSet (f' x) v).mp hvn |>.symm
      · push Not at hnb
        let v₀ : V := hV.some
        let U₀ : Set V := insert v₀ (G.neighborSet v₀)
        have hv₀_not : v₀ ∉ G.neighborSet v₀ := G.loopless.irrefl v₀
        have hU₀_card : d + 1 ≤ U₀.ncard := by
          rw [Set.ncard_insert_of_notMem hv₀_not]
          exact Nat.add_le_add_right (hdeg v₀) 1
        have himg_lt_U₀ : img.ncard < U₀.ncard := by omega
        obtain ⟨v, -, hvi⟩ :=
          Set.not_subset.mp fun hsub ↦ himg_lt_U₀.not_ge (Set.ncard_le_ncard hsub)
        exact ⟨v, hvi, fun u huL' hzu ↦ False.elim (hnb u huL' hzu)⟩
    obtain ⟨v, hv_not_img, hv_adj⟩ := hexists_v
    refine ⟨Function.update f' z v, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at hx hy
      rcases hx with hxL' | rfl <;> rcases hy with hyL' | rfl
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hxL' hz),
          Function.update_of_ne (ne_of_mem_of_not_mem hyL' hz)] at hxy
        exact hinj' hxL' hyL' hxy
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hxL' hz), Function.update_self] at hxy
        exact False.elim (hv_not_img ⟨x, hxL', hxy⟩)
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hyL' hz)] at hxy
        exact False.elim (hv_not_img ⟨y, hyL', hxy.symm⟩)
      · rfl
    · intro x hx y hy hxy
      rw [List.mem_append, List.mem_singleton] at hx hy
      rcases hx with hxL' | rfl <;> rcases hy with hyL' | rfl
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hxL' hz),
          Function.update_of_ne (ne_of_mem_of_not_mem hyL' hz)]
        exact hadj' x hxL' y hyL' hxy
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hxL' hz), Function.update_self]
        exact (hv_adj x hxL' hxy.symm).symm
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hyL' hz)]
        exact hv_adj y hyL' hxy
      · exact False.elim (T.loopless.irrefl _ hxy)

/-- **Forest containment in graphs of high chromatic number.** Every finite nonempty acyclic graph
`T` embeds as a subgraph into any finite graph `G` that is not `(Nat.card W - 1)`-colorable. -/
theorem IsAcyclic.isContained_of_not_colorable {W V : Type*} [Finite W] [Nonempty W] [Finite V]
    {T : SimpleGraph W} {G : SimpleGraph V} (hT : T.IsAcyclic)
    (hnc : ¬ G.Colorable (Nat.card W - 1)) : T ⊑ G := by
  have hW_pos : 1 ≤ Nat.card W := Nat.card_pos
  set d := Nat.card W - 1
  have hcard : Nat.card W ≤ d + 1 := by omega
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hV : Nonempty V := by
      rw [← not_isEmpty_iff, ← colorable_zero_iff]
      rwa [← hd0]
    exact hT.isContained_of_forall_ncard_neighborSet_ge hcard hV fun _ ↦ hd0.symm ▸ Nat.zero_le _
  · obtain ⟨S, hSne, hSdeg⟩ := exists_nonempty_forall_ncard_ge_of_not_colorable hd_pos hnc
    have hV' : Nonempty S := hSne.to_subtype
    have hsub : T ⊑ G.induce S := by
      refine hT.isContained_of_forall_ncard_neighborSet_ge hcard hV' fun ⟨v, hv⟩ ↦ ?_
      have himg : Subtype.val '' ((G.induce S).neighborSet ⟨v, hv⟩) = {w ∈ S | G.Adj v w} := by
        ext w
        exact ⟨fun ⟨⟨u, hu⟩, hvu, huw⟩ ↦ huw ▸ ⟨hu, hvu⟩,
          fun ⟨hwS, hvw⟩ ↦ ⟨⟨w, hwS⟩, hvw, rfl⟩⟩
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
      exact hSdeg v hv
    exact hsub.trans ⟨Copy.induce G S⟩

end SimpleGraph

end
