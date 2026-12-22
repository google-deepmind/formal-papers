/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeGirthRegular

import PaperLib.Combinatorics.ExtremalGraphTheory.RegularGirth

/-!
# Infinite Families of Edge-Girth-Regular Graphs with `λ = 1`

This module constructs infinite families of edge-girth-regular graphs with `λ = 1` for every even
degree `2 * m ≥ 4` and every girth `g ≥ 3`, following Jajcay, Kiss, and Miklavič (2018),
Theorem 4.3, via bipartite double covers and vertex splitting of Erdős–Sachs graphs.

## Main declarations

* `SimpleGraph.egirth_le_bipartiteDoubleCover`: the extended girth of a simple graph is at most
  the extended girth of its bipartite double cover.
* `SimpleGraph.exists_isEdgeGirthRegular_two_mul_one`: for every `m ≥ 2`, `g ≥ 3`, and `n₀`, there
  exists `v ≥ n₀` and a graph on `Fin v` that is `egr(v, 2 * m, g, 1)`, obtained by bipartite
  double-covering and vertex-splitting an Erdős–Sachs `(m * g)`-regular graph of girth at least
  `2 * g + 1` and replacing each right vertex by a `g`-cycle on its left neighborhood.

## References

* R. Jajcay, G. Kiss, and Š. Miklavič, *Edge-girth-regular graphs*,
  European J. Combin. **72** (2018), 70–82, Theorem 4.3.
* Robert Jajcay, Jorik Jooken, István Porupsánszki, *On vertex-girth-regular graphs:
  (Non-)existence, bounds and enumeration*, arXiv:2408.14557 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Bipartite Double Cover Girth Inequality -/

section BipartiteDoubleCoverGirth

private def NoBacktrack {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : Prop :=
  ∀ i : ℕ, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2)

private lemma exists_closed_subwalk_of_not_nodup_support {V : Type*} {G : SimpleGraph V}
    {a b : V} (q : G.Walk a b) (hnodup : ¬ q.support.Nodup) :
    ∃ (z : V) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hnodup
  | @cons x y c h r ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · exact ⟨x, .nil, .cons h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, by simp⟩
    · obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih fun hr ↦ hnodup ⟨hxr, hr⟩
      exact ⟨z, .cons h r₁, r₂, r₃, hr₂, by simp⟩

private lemma isCycle_of_noBacktrack_of_nodup_tail {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hpos : 0 < w.length) (hnb : NoBacktrack w)
    (hnodup : w.support.tail.Nodup) : w.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, ?_⟩
  · cases w with
    | nil => simp at hpos
    | cons _ q =>
      simp [Walk.tail_cons, Walk.IsPath.mk' (by simpa using hnodup)]
  · by_contra hlt
    have h12 : w.length = 1 ∨ w.length = 2 := by omega
    rcases h12 with h1 | h2
    · cases w with
      | nil => simp at h1
      | cons hadj q =>
        cases q with
        | nil => exact G.irrefl hadj
        | cons _ _ => simp at h1
    · exact hnb 0 (by omega) (by simp [← h2])

private lemma getVert_middle_append {V : Type*} {G : SimpleGraph V} {a z b : V}
    (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b) {i : ℕ} (hi : i ≤ q₂.length) :
    (q₁.append (q₂.append q₃)).getVert (q₁.length + i) = q₂.getVert i := by
  have hnot : ¬ (q₁.length + i < q₁.length) := by omega
  rw [Walk.getVert_append]
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left, Walk.getVert_append]
  rcases eq_or_lt_of_le hi with rfl | hlt
  · simp
  · simp [hlt]

private lemma exists_isCycle_le_of_noBacktrack {V : Type*} {G : SimpleGraph V} :
    ∀ n : ℕ, ∀ {u : V} (p : G.Walk u u), p.length = n → 0 < p.length → NoBacktrack p →
      ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ c.length ≤ p.length := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u p hlen hpos hnb
    by_cases hnodup : p.support.tail.Nodup
    · exact ⟨u, p, isCycle_of_noBacktrack_of_nodup_tail hpos hnb hnodup, le_rfl⟩
    · cases p with
      | nil => simp at hpos
      | @cons _ x _ h₁ q =>
        obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ :=
          exists_closed_subwalk_of_not_nodup_support q (by simpa using hnodup)
        have hlt : q₂.length < n := by
          subst hlen; simp only [Walk.length_cons, Walk.length_append]; omega
        have hnb₂ : NoBacktrack q₂ := by
          intro i hi
          have h1 : q₂.getVert i =
              (Walk.cons h₁ (q₁.append (q₂.append q₃))).getVert (q₁.length + i + 1) := by
            rw [Walk.getVert_cons_succ, getVert_middle_append q₁ q₂ q₃ (by omega)]
          have h2 : q₂.getVert (i + 2) =
              (Walk.cons h₁ (q₁.append (q₂.append q₃))).getVert ((q₁.length + i + 1) + 2) := by
            rw [show (q₁.length + i + 1) + 2 = (q₁.length + (i + 2)) + 1 by omega,
              Walk.getVert_cons_succ, getVert_middle_append q₁ q₂ q₃ hi]
          rw [h1, h2]; apply hnb (q₁.length + i + 1)
          simp only [Walk.length_cons, Walk.length_append]; omega
        obtain ⟨a, c, hc, hcle⟩ := ih q₂.length hlt q₂ rfl hq₂pos hnb₂
        refine ⟨a, c, hc, hcle.trans ?_⟩
        simp only [Walk.length_cons, Walk.length_append]; omega

/-- The extended girth of a simple graph is at most the extended girth of its bipartite double
cover. -/
theorem egirth_le_bipartiteDoubleCover {V : Type*} (G : SimpleGraph V) :
    G.egirth ≤ G.bipartiteDoubleCover.egirth := by
  rw [le_egirth]
  intro a c hc
  let π : G.bipartiteDoubleCover →g G :=
    { toFun := Sum.elim id id
      map_rel' := by rintro (u | u) (v | v) h <;> simp_all }
  let w : G.Walk (π a) (π a) := c.map π
  have hwpos : 0 < w.length := by rw [Walk.length_map]; have h3 := hc.three_le_length; omega
  have hwnb : NoBacktrack w := by
    intro i hi heq
    rw [Walk.length_map] at hi
    simp only [w, Walk.getVert_map] at heq
    have hadj1 := c.adj_getVert_succ (by omega : i < c.length)
    have hadj2 := c.adj_getVert_succ (by omega : i + 1 < c.length)
    have hceq : c.getVert i = c.getVert (i + 2) := by
      rcases h0 : c.getVert i with u | u <;> rcases h1 : c.getVert (i + 1) with v | v <;>
        rcases h2 : c.getVert (i + 2) with z | z <;>
        rw [h0, h1] at hadj1 <;> rw [h1, h2] at hadj2
      all_goals try exact False.elim hadj1
      all_goals try exact False.elim hadj2
      · have h' : Sum.elim id id (c.getVert i) = Sum.elim id id (c.getVert (i + 2)) := heq
        rw [h0, h2] at h'
        exact congrArg Sum.inl (by simpa using h')
      · have h' : Sum.elim id id (c.getVert i) = Sum.elim id id (c.getVert (i + 2)) := heq
        rw [h0, h2] at h'
        exact congrArg Sum.inr (by simpa using h')
    exact hc.getVert_sub_one_ne_getVert_add_one (i := i + 1) (by omega) (by simpa using hceq)
  obtain ⟨v, c₀, hc₀, hlen₀⟩ := exists_isCycle_le_of_noBacktrack w.length w rfl hwpos hwnb
  calc G.egirth ≤ (c₀.length : ℕ∞) := hc₀.egirth_le_length
    _ ≤ (w.length : ℕ∞) := Nat.cast_le.mpr hlen₀
    _ = (c.length : ℕ∞) := by simp only [w, Walk.length_map]

end BipartiteDoubleCoverGirth

/-! ### 2. Construction of `(v, 2m, g, 1)` Edge-Girth-Regular Graphs -/

section ExistenceConstruction

private def cycleGraphCast {m g : ℕ} (h : m = g) : cycleGraph m ≃g cycleGraph g where
  toEquiv := Fin.castOrderIso h |>.toEquiv
  map_rel_iff' := by subst h; simp

private lemma cycleGraph_neighborSet_of_le {g : ℕ} (hg : 3 ≤ g) [NeZero g] (r : Fin g) :
    (cycleGraph g).neighborSet r = {r - 1, r + 1} := by
  ext s
  rw [mem_neighborSet, cycleGraph_adj', Set.mem_insert_iff, Set.mem_singleton_iff]
  have h1lt : 1 < g := by omega
  have h1val : (1 : Fin g).val = 1 := Nat.mod_eq_of_lt h1lt
  constructor
  · rintro (h | h)
    · left; rw [← sub_sub_cancel r s, Fin.ext (h.trans h1val.symm)]
    · right; rw [← sub_add_cancel s r, Fin.ext (h.trans h1val.symm), add_comm]
  · rintro (rfl | rfl)
    · left; simp [Nat.mod_eq_of_lt h1lt]
    · right; simp [Nat.mod_eq_of_lt h1lt]

private lemma cycleGraph_pred_ne_succ {g : ℕ} (hg : 3 ≤ g) [NeZero g] (r : Fin g) :
    r - 1 ≠ r + 1 := fun heq ↦ by
  have h1lt : 1 < g := by omega
  have h2lt : 2 < g := by omega
  have h1val : (1 : Fin g).val = 1 := Nat.mod_eq_of_lt h1lt
  have h := congrArg (· + 1) heq
  rw [sub_add_cancel] at h
  have h1 : r + (1 + 1) = r + 0 := by rw [← add_assoc, ← h, add_zero]
  have h2 : ((1 : Fin g) + 1) = 0 := add_left_cancel h1
  have hv := congrArg Fin.val h2
  rw [Fin.val_add, h1val, Nat.mod_eq_of_lt h2lt, Fin.val_zero] at hv
  omega

private lemma cycleGraph_degree_of_le {g : ℕ} (hg : 3 ≤ g) (r : Fin g) :
    (cycleGraph g).degree r = 2 := by
  let _ : NeZero g := ⟨by omega⟩
  have hpair : (cycleGraph g).neighborFinset r = {r - 1, r + 1} := by
    ext s; rw [mem_neighborFinset, ← mem_neighborSet, cycleGraph_neighborSet_of_le hg r]
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [← card_neighborFinset_eq_degree, hpair, Finset.card_pair (cycleGraph_pred_ne_succ hg r)]

private def cycleGraph_cycle_of_le {g : ℕ} (hg : 3 ≤ g) :
    (cycleGraph g).Walk (cycleGraphCast (by omega : (g - 3) + 3 = g) 0)
      (cycleGraphCast (by omega : (g - 3) + 3 = g) 0) :=
  (cycleGraph.cycle (g - 3)).map (cycleGraphCast (by omega : (g - 3) + 3 = g)).toHom

private lemma cycleGraph_cycle_of_le_isCycle {g : ℕ} (hg : 3 ≤ g) :
    (cycleGraph_cycle_of_le hg).IsCycle :=
  (cycleGraph.isCycle_cycle (n := g - 3)).map (cycleGraphCast _).injective

private lemma cycleGraph_cycle_of_le_length {g : ℕ} (hg : 3 ≤ g) :
    (cycleGraph_cycle_of_le hg).length = g := by
  simp [cycleGraph_cycle_of_le, cycleGraph.length_cycle]; omega

private lemma mem_edges_getVert_succ {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) {k : ℕ}, k < p.length →
      s(p.getVert k, p.getVert (k + 1)) ∈ p.edges
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons _ q, 0, _ => by simp
  | _, _, .cons _ q, k + 1, hk => by
    simp [Walk.edges_cons, mem_edges_getVert_succ q (by simpa using hk)]

private lemma cycleGraph_isCycle_length_eq {g : ℕ} (hg : 3 ≤ g) {u : Fin g}
    {c : (cycleGraph g).Walk u u} (hc : c.IsCycle) :
    c.length = g ∧ c.edges.toFinset = (cycleGraph g).edgeFinset := by
  have hnb_all : ∀ x ∈ c.support, (cycleGraph g).neighborFinset x ⊆ c.support.toFinset := by
    intro x hx y hy; rw [mem_neighborFinset] at hy
    let γ := SimpleCycle.ofWalk c hc
    have hinc_ex : ∃ e ∈ γ.edges, x ∈ e := by
      obtain ⟨k, hxk, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases hkl : k < c.length
      · exact ⟨s(x, c.getVert (k + 1)), hxk ▸ mem_edges_getVert_succ c hkl, Sym2.mem_mk_left _ _⟩
      · obtain rfl : k = c.length := by omega
        have hxu : x = u := by simpa [Walk.getVert_length] using hxk.symm
        subst hxu
        cases hceq : c with
        | nil => exact (hc.ne_nil hceq).elim
        | @cons _ w _ _ _ =>
          exact ⟨s(x, w), by rw [SimpleCycle.mem_edges_ofWalk_iff, hceq, Walk.edges_cons]; simp,
            Sym2.mem_mk_left _ _⟩
    have hcard2 := γ.card_edges_incident_of_mem hinc_ex
    let incγ : Finset (Sym2 (Fin g)) := γ.edges.filter fun e ↦ x ∈ e
    have hinc_sub : incγ ⊆ (cycleGraph g).incidenceFinset x := fun e he ↦ by
      rw [Finset.mem_filter] at he; rw [mem_incidenceFinset]
      exact ⟨γ.edges_subset_edgeSet he.1, he.2⟩
    have hdeg2 : ((cycleGraph g).incidenceFinset x).card = 2 := by
      rw [card_incidenceFinset_eq_degree, cycleGraph_degree_of_le hg x]
    have hinc_eq : incγ = (cycleGraph g).incidenceFinset x :=
      Finset.eq_of_subset_of_card_le hinc_sub (by rw [hdeg2, hcard2])
    have he_c : s(x, y) ∈ c.edges := (Finset.mem_filter.mp
      (hinc_eq ▸ (mem_incidenceFinset.mpr ((cycleGraph g).mk'_mem_incidenceSet_left_iff.mpr hy)))).1
    exact List.mem_toFinset.mpr (c.snd_mem_support_of_mem_edges he_c)
  have hreach_supp : ∀ a ∈ c.support, ∀ b, (cycleGraph g).Reachable a b → b ∈ c.support := by
    intro a ha b ⟨p⟩
    induction p with
    | nil => exact ha
    | cons hadj _ ih =>
      exact ih (List.mem_toFinset.mp (hnb_all _ ha ((mem_neighborFinset _ _ _).mpr hadj)))
  have hall_tail : ∀ z : Fin g, z ∈ c.support.tail := fun z ↦ by
    have hz : z ∈ c.support := hreach_supp u c.start_mem_support z (preconnected_cycleGraph u z)
    cases hceq : c with
    | nil => exact (hc.ne_nil hceq).elim
    | @cons _ _ _ _ q =>
      rw [hceq, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · simp [Walk.support_cons]
      · simp [Walk.support_cons, hz']
  have hlen_ge : g ≤ c.length := by
    have hcard := Finset.card_le_card (fun z _ ↦ List.mem_toFinset.mpr (hall_tail z) :
      Finset.univ ⊆ c.support.tail.toFinset)
    rwa [Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hc.support_nodup,
      List.length_tail, c.length_support, Nat.add_sub_cancel] at hcard
  have hlen : c.length = g := le_antisymm
    (by simpa [Fintype.card_fin] using (SimpleCycle.ofWalk c hc).length_le_card) hlen_ge
  refine ⟨hlen, Finset.eq_of_subset_of_card_le (fun e he ↦ (cycleGraph g).mem_edgeFinset.mpr
    (c.edges_subset_edgeSet (List.mem_toFinset.mp he))) ?_⟩
  have hsum := (cycleGraph g).sum_degrees_eq_twice_card_edges
  simp_rw [cycleGraph_degree_of_le hg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  rw [List.toFinset_card_of_nodup hc.edges_nodup, c.length_edges, hlen]; omega

private lemma exists_splitting_equivs {N m g : ℕ} (H₀ : SimpleGraph (Fin N))
    [DecidableRel H₀.Adj] (hreg : H₀.IsRegularOfDegree (m * g)) :
    Nonempty ((∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m) ×
      (∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)) := by
  have hL : ∀ u : Fin N, Fintype.card {v : Fin N // H₀.Adj u v} = Fintype.card (Fin g × Fin m) :=
    fun u ↦ by
      have hc : Fintype.card {v : Fin N // H₀.Adj u v} = H₀.degree u := by
        rw [← card_neighborSet_eq_degree]; rfl
      rw [hc, hreg u, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hR : ∀ v : Fin N, Fintype.card {u : Fin N // H₀.Adj v u} = Fintype.card (Fin m × Fin g) :=
    fun v ↦ by
      have hc : Fintype.card {u : Fin N // H₀.Adj v u} = H₀.degree v := by
        rw [← card_neighborSet_eq_degree]; rfl
      rw [hc, hreg v, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact ⟨⟨fun u ↦ Fintype.equivOfCardEq (hL u), fun v ↦ Fintype.equivOfCardEq (hR v)⟩⟩

private def splitBipartiteGraph {N m g : ℕ} (H₀ : SimpleGraph (Fin N))
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g) :
    SimpleGraph ((Fin N × Fin g) ⊕ (Fin N × Fin m)) where
  Adj
  | .inl (u, i), .inr (v, j) =>
    ∃ h : H₀.Adj u v, (eL u ⟨v, h⟩).1 = i ∧ (eR v ⟨u, h.symm⟩).1 = j
  | .inr (v, j), .inl (u, i) =>
    ∃ h : H₀.Adj u v, (eL u ⟨v, h⟩).1 = i ∧ (eR v ⟨u, h.symm⟩).1 = j
  | _, _ => False
  symm := ⟨by rintro (⟨u, i⟩ | ⟨v, j⟩) (⟨u', i'⟩ | ⟨v', j'⟩) h <;> exact h⟩
  loopless := ⟨by rintro (⟨u, i⟩ | ⟨v, j⟩) h <;> exact h⟩

private lemma splitBipartiteGraph_degree_inl {N m g : ℕ} {H₀ : SimpleGraph (Fin N)}
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    [DecidableRel (splitBipartiteGraph H₀ eL eR).Adj] (u : Fin N) (i : Fin g) :
    (splitBipartiteGraph H₀ eL eR).degree (.inl (u, i)) = m := by
  let B := splitBipartiteGraph H₀ eL eR
  rw [← card_neighborSet_eq_degree]
  have heq : Fintype.card (B.neighborSet (.inl (u, i))) = Fintype.card (Fin m) := by
    refine Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ match y with
          | .inl _ => False.elim hy | .inr (v, _) => (eL u ⟨v, hy.1⟩).2
        invFun := fun k ↦ let p := (eL u).symm (i, k)
          ⟨.inr (p.val, (eR p.val ⟨u, p.property.symm⟩).1), ⟨p.property, by simp [p], rfl⟩⟩
        left_inv := ?_
        right_inv := fun k ↦ by dsimp; simp }
    rintro ⟨y, hy⟩; rcases y with ⟨u', i'⟩ | ⟨v, j⟩
    · exact False.elim hy
    · rcases hy with ⟨hadj, hi, hj⟩
      have hp : (eL u).symm (i, (eL u ⟨v, hadj⟩).2) = ⟨v, hadj⟩ := by
        have hpair : (i, (eL u ⟨v, hadj⟩).2) = eL u ⟨v, hadj⟩ := by ext <;> simp [hi]
        rw [hpair, Equiv.symm_apply_apply]
      have hsub : ∀ (p : {w // H₀.Adj u w}) (_ : p = ⟨v, hadj⟩),
          (eR p.val ⟨u, p.property.symm⟩).1 = j := by rintro _ rfl; exact hj
      exact Subtype.ext (congrArg Sum.inr (Prod.ext (congrArg Subtype.val hp) (hsub _ hp)))
  simpa using heq

private lemma splitBipartiteGraph_edge_eq_of_inl_inr {N m g : ℕ} {H₀ : SimpleGraph (Fin N)}
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    {u : Fin N} {i₁ i₂ : Fin g} {v : Fin N} {j₁ j₂ : Fin m}
    (h1 : (splitBipartiteGraph H₀ eL eR).Adj (.inl (u, i₁)) (.inr (v, j₁)))
    (h2 : (splitBipartiteGraph H₀ eL eR).Adj (.inl (u, i₂)) (.inr (v, j₂))) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  rcases h1 with ⟨_, rfl, rfl⟩; rcases h2 with ⟨_, rfl, rfl⟩; exact ⟨rfl, rfl⟩

private lemma splitBipartiteGraph_orient_edge {N m g : ℕ} {H₀ : SimpleGraph (Fin N)}
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    {e : Sym2 ((Fin N × Fin g) ⊕ (Fin N × Fin m))}
    (he : e ∈ (splitBipartiteGraph H₀ eL eR).edgeSet) :
    ∃ (u : Fin N) (i : Fin g) (v : Fin N) (j : Fin m),
      (splitBipartiteGraph H₀ eL eR).Adj (.inl (u, i)) (.inr (v, j)) ∧
      e = s(.inl (u, i), .inr (v, j)) := by
  induction e using Sym2.ind with | _ x y =>
  rw [mem_edgeSet] at he
  rcases x with ⟨u, i⟩ | ⟨v, j⟩ <;> rcases y with ⟨u', i'⟩ | ⟨v', j'⟩
  · exact False.elim he
  · exact ⟨u, i, v', j', he, rfl⟩
  · exact ⟨u', i', v, j, he.symm, Sym2.eq_swap⟩
  · exact False.elim he

private lemma splitBipartiteGraph_proj_inj {N m g : ℕ} {H₀ : SimpleGraph (Fin N)}
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g) :
    Set.InjOn (Sym2.map (Sum.elim (fun p : Fin N × Fin g ↦ (Sum.inl p.1 : Fin N ⊕ Fin N))
      (fun q : Fin N × Fin m ↦ Sum.inr q.1))) (splitBipartiteGraph H₀ eL eR).edgeSet := by
  rintro e₁ he₁ e₂ he₂ heq
  obtain ⟨u₁, i₁, v₁, j₁, h1, rfl⟩ := splitBipartiteGraph_orient_edge eL eR he₁
  obtain ⟨u₂, i₂, v₂, j₂, h2, rfl⟩ := splitBipartiteGraph_orient_edge eL eR he₂
  simp only [Sym2.map_mk, Sum.elim_inl, Sum.elim_inr, Sym2.eq_iff] at heq
  rcases heq with ⟨hl, hr⟩ | ⟨habs, _⟩
  · obtain rfl := Sum.inl.inj hl; obtain rfl := Sum.inr.inj hr
    obtain ⟨rfl, rfl⟩ := splitBipartiteGraph_edge_eq_of_inl_inr eL eR h1 h2
    rfl
  · exact (Sum.inl_ne_inr habs).elim

private lemma egirth_splitBipartiteGraph {N m g : ℕ} {H₀ : SimpleGraph (Fin N)}
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    (hgirth : (2 * g + 1 : ℕ∞) ≤ H₀.egirth) :
    (2 * g + 1 : ℕ∞) ≤ (splitBipartiteGraph H₀ eL eR).egirth := by
  let B := splitBipartiteGraph H₀ eL eR
  let H := H₀.bipartiteDoubleCover
  let π : B →g H :=
    { toFun := Sum.elim (fun p ↦ .inl p.1) (fun q ↦ .inr q.1)
      map_rel' := by rintro (⟨u, i⟩ | ⟨v, j⟩) (⟨u', i'⟩ | ⟨v', j'⟩) hadj <;>
        [exact False.elim hadj; exact hadj.1; exact hadj.1.symm; exact False.elim hadj] }
  rw [le_egirth]
  intro a c hc
  let c' : H.Walk (π a) (π a) := c.map π
  have htrail' : c'.IsTrail := by
    rw [Walk.isTrail_def, Walk.edges_map]
    exact hc.edges_nodup.map_on (fun e₁ he₁ e₂ he₂ ↦
      splitBipartiteGraph_proj_inj eL eR (c.edges_subset_edgeSet he₁) (c.edges_subset_edgeSet he₂))
  have hcirc' : c'.IsCircuit := ⟨htrail', fun hnil ↦ hc.ne_nil (by simpa [c'] using hnil)⟩
  have hle' : (2 * g + 1 : ℕ∞) ≤ H.egirth := hgirth.trans (egirth_le_bipartiteDoubleCover H₀)
  simpa [c', Walk.length_map] using (hle'.trans hcirc'.egirth_le_length)

private def rightNeighborEmb {N m g : ℕ} (H₀ : SimpleGraph (Fin N))
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    (w : Fin N × Fin m) : Fin g ↪ Fin N × Fin g where
  toFun r :=
    let p := (eR w.1).symm (w.2, r)
    (p.val, (eL p.val ⟨w.1, p.property.symm⟩).1)
  inj' r₁ r₂ heq := by
    have hsub : (eR w.1).symm (w.2, r₁) = (eR w.1).symm (w.2, r₂) :=
      Subtype.ext (congrArg Prod.fst heq)
    exact congrArg Prod.snd ((eR w.1).symm.injective hsub)

private lemma splitBipartiteGraph_adj_inl_inr_iff {N m g : ℕ} (H₀ : SimpleGraph (Fin N))
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    (x : Fin N × Fin g) (w : Fin N × Fin m) :
    (splitBipartiteGraph H₀ eL eR).Adj (.inl x) (.inr w) ↔
      ∃ r : Fin g, rightNeighborEmb H₀ eL eR w r = x := by
  rcases x with ⟨u, i⟩; rcases w with ⟨v, j⟩
  constructor
  · rintro ⟨hadj, rfl, hj⟩
    let r := (eR v ⟨u, hadj.symm⟩).2
    have hpair : (j, r) = eR v ⟨u, hadj.symm⟩ := by ext <;> simp [hj, r]
    have hsymm : (eR v).symm (j, r) = ⟨u, hadj.symm⟩ := by rw [hpair, Equiv.symm_apply_apply]
    refine ⟨r, Prod.ext ?_ ?_⟩
    · change ((eR v).symm (j, r)).val = u
      rw [hsymm]
    · dsimp [rightNeighborEmb]
      have hsub : ∀ (p : {u' : Fin N // H₀.Adj v u'}) (_ : p = ⟨u, hadj.symm⟩),
          (eL p.val ⟨v, p.property.symm⟩).1 = (eL u ⟨v, hadj⟩).1 := by
        rintro _ rfl; rfl
      exact hsub _ hsymm
  · rintro ⟨r, hr⟩
    let p := (eR v).symm (j, r)
    have hpx : p.val = u := congrArg Prod.fst hr
    have hadj : H₀.Adj u v := hpx ▸ p.property.symm
    have hR : (eR v ⟨u, hadj.symm⟩).1 = j := by
      have h1 : eR v p = (j, r) := (eR v).apply_symm_apply (j, r)
      rw [show p = ⟨u, hadj.symm⟩ from Subtype.ext hpx] at h1
      exact congrArg Prod.fst h1
    have hL : (eL u ⟨v, hadj⟩).1 = i := by
      have h2 := congrArg Prod.snd hr; dsimp [rightNeighborEmb] at h2
      have hsub : ∀ (u' : Fin N) (_ : u' = u) (h' : H₀.Adj u' v),
          (eL u' ⟨v, h'⟩).1 = (eL u ⟨v, hadj⟩).1 := by rintro _ rfl _; rfl
      exact (hsub p.val hpx p.property.symm).symm.trans h2
    exact ⟨hadj, hL, hR⟩

private lemma splitBipartiteGraph_unique_right {N m g : ℕ} (H₀ : SimpleGraph (Fin N))
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    (hg : 3 ≤ g) (hgirth : (2 * g + 1 : ℕ∞) ≤ H₀.egirth)
    {x₁ x₂ : Fin N × Fin g} {w₁ w₂ : Fin N × Fin m} (hx : x₁ ≠ x₂)
    (h11 : (splitBipartiteGraph H₀ eL eR).Adj (.inl x₁) (.inr w₁))
    (h21 : (splitBipartiteGraph H₀ eL eR).Adj (.inl x₂) (.inr w₁))
    (h12 : (splitBipartiteGraph H₀ eL eR).Adj (.inl x₁) (.inr w₂))
    (h22 : (splitBipartiteGraph H₀ eL eR).Adj (.inl x₂) (.inr w₂)) :
    w₁ = w₂ := by
  by_contra hw
  let B := splitBipartiteGraph H₀ eL eR
  let c : B.Walk (.inl x₁) (.inl x₁) :=
    .cons h11 (.cons h21.symm (.cons h22 (.cons h12.symm .nil)))
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨Walk.IsPath.mk' (by simp [hx.symm, hw]), by simp [Walk.edges_cons, hw, hx]⟩
  have hnat : 2 * g + 1 ≤ 4 := ENat.natCast_le_natCast.mp
    ((egirth_splitBipartiteGraph eL eR hgirth).trans (by simpa [c] using hc.egirth_le_length))
  omega

private def cycleReplaceGraph {N m g : ℕ} (H₀ : SimpleGraph (Fin N))
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g) :
    SimpleGraph (Fin N × Fin g) where
  Adj x y := ∃ (w : Fin N × Fin m) (r₁ r₂ : Fin g),
    (cycleGraph g).Adj r₁ r₂ ∧
      rightNeighborEmb H₀ eL eR w r₁ = x ∧ rightNeighborEmb H₀ eL eR w r₂ = y
  symm := ⟨fun _ _ ⟨w, r₁, r₂, hadj, hx, hy⟩ ↦ ⟨w, r₂, r₁, hadj.symm, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨w, _, _, hadj, hx, hy⟩ ↦
    hadj.ne ((rightNeighborEmb H₀ eL eR w).injective (hx.trans hy.symm))⟩

private def cycleReplaceEmb {N m g : ℕ} (H₀ : SimpleGraph (Fin N))
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    (hg : 3 ≤ g) (hgirth : (2 * g + 1 : ℕ∞) ≤ H₀.egirth) (w : Fin N × Fin m) :
    cycleGraph g ↪g cycleReplaceGraph H₀ eL eR where
  toEmbedding := rightNeighborEmb H₀ eL eR w
  map_rel_iff' {r₁ r₂} := by
    refine ⟨?_, fun h ↦ ⟨w, r₁, r₂, h, rfl, rfl⟩⟩
    rintro ⟨w', s₁, s₂, hadj, hs₁, hs₂⟩
    have hne : rightNeighborEmb H₀ eL eR w r₁ ≠ rightNeighborEmb H₀ eL eR w r₂ := fun heq ↦ by
      have hr : r₁ = r₂ := (rightNeighborEmb H₀ eL eR w).injective heq
      exact hadj.ne ((rightNeighborEmb H₀ eL eR w').injective (hs₁.trans (hr ▸ hs₂).symm))
    have hw_eq : w = w' :=
      splitBipartiteGraph_unique_right H₀ eL eR hg hgirth hne
        ((splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR _ _).mpr ⟨r₁, rfl⟩)
        ((splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR _ _).mpr ⟨r₂, rfl⟩)
        ((splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR _ _).mpr ⟨s₁, hs₁⟩)
        ((splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR _ _).mpr ⟨s₂, hs₂⟩)
    subst hw_eq
    rwa [← (rightNeighborEmb H₀ eL eR w).injective hs₁,
      ← (rightNeighborEmb H₀ eL eR w).injective hs₂]

private lemma cycleReplaceGraph_degree {N m g : ℕ} (H₀ : SimpleGraph (Fin N))
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    (hg : 3 ≤ g) (hgirth : (2 * g + 1 : ℕ∞) ≤ H₀.egirth)
    [DecidableRel (cycleReplaceGraph H₀ eL eR).Adj] (x : Fin N × Fin g) :
    (cycleReplaceGraph H₀ eL eR).degree x = 2 * m := by
  classical
  let _ : NeZero g := ⟨by omega⟩
  let B := splitBipartiteGraph H₀ eL eR
  let Γ := cycleReplaceGraph H₀ eL eR
  let φ := rightNeighborEmb H₀ eL eR
  let R := {w : Fin N × Fin m // B.Adj (.inl x) (.inr w)}
  have hRcard : Fintype.card R = m := by
    have hnb : Fintype.card R = Fintype.card (B.neighborSet (.inl x)) :=
      Fintype.card_congr
        { toFun := fun ⟨w, hw⟩ ↦ ⟨.inr w, hw⟩
          invFun := fun ⟨y, hy⟩ ↦
            match y with
            | .inl _ => False.elim hy
            | .inr w => ⟨w, hy⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := by rintro ⟨(_ | _), h⟩ <;> [exact False.elim h; rfl] }
    rw [hnb, card_neighborSet_eq_degree, splitBipartiteGraph_degree_inl eL eR x.1 x.2]
  have hidx : ∀ w : R, ∃ r : Fin g, φ w.val r = x :=
    fun w ↦ (splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR x w.val).mp w.property
  let r₀ : R → Fin g := fun w ↦ (hidx w).choose
  have hr₀ : ∀ w : R, φ w.val (r₀ w) = x := fun w ↦ (hidx w).choose_spec
  have hstep_adj : ∀ (w : R) (b : Bool),
      (cycleGraph g).Adj (r₀ w) (if b then r₀ w + 1 else r₀ w - 1) := by
    intro w b
    have hmem := cycleGraph_neighborSet_of_le hg (r₀ w)
    cases b <;> · rw [← mem_neighborSet, hmem]; simp
  have hex : ∀ y : Γ.neighborSet x,
      ∃ (w : R) (b : Bool), φ w.val (if b then r₀ w + 1 else r₀ w - 1) = y.val := fun ⟨y, hy⟩ ↦ by
    rcases hy with ⟨w, r₁, r₂, hadj, hr₁, hr₂⟩
    have hwB : B.Adj (.inl x) (.inr w) :=
      (splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR x w).mpr ⟨r₁, hr₁⟩
    let wR : R := ⟨w, hwB⟩
    have hr1_eq : r₁ = r₀ wR := (φ w).injective (hr₁.trans (hr₀ wR).symm)
    rw [hr1_eq, ← mem_neighborSet, cycleGraph_neighborSet_of_le hg (r₀ wR),
      Set.mem_insert_iff, Set.mem_singleton_iff] at hadj
    rcases hadj with rfl | rfl
    · exact ⟨wR, false, by simpa using hr₂⟩
    · exact ⟨wR, true, by simpa using hr₂⟩
  have hbij : Fintype.card (R × Bool) = Fintype.card (Γ.neighborSet x) := by
    refine Fintype.card_congr
      { toFun := fun ⟨w, b⟩ ↦
          ⟨φ w.val (if b then r₀ w + 1 else r₀ w - 1),
            ⟨w.val, r₀ w, _, hstep_adj w b, hr₀ w, rfl⟩⟩
        invFun := fun y ↦ ((hex y).choose, (hex y).choose_spec.choose)
        left_inv := ?_
        right_inv := fun y ↦ Subtype.ext (hex y).choose_spec.choose_spec }
    rintro ⟨w₁, b₁⟩
    let y : Γ.neighborSet x :=
      ⟨φ w₁.val (if b₁ then r₀ w₁ + 1 else r₀ w₁ - 1),
        ⟨w₁.val, r₀ w₁, _, hstep_adj w₁ b₁, hr₀ w₁, rfl⟩⟩
    let w₂ := (hex y).choose
    have heq_y : φ w₂.val (if (hex y).choose_spec.choose then r₀ w₂ + 1 else r₀ w₂ - 1) = y.val :=
      (hex y).choose_spec.choose_spec
    have hy_adj : Γ.Adj x y.val := y.property
    have hw_eq : w₂ = w₁ := Subtype.ext <|
      splitBipartiteGraph_unique_right H₀ eL eR hg hgirth hy_adj.ne
        w₂.property ((splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR _ _).mpr ⟨_, heq_y⟩)
        w₁.property ((splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR _ _).mpr ⟨_, rfl⟩)
    have hb_eq : (hex y).choose_spec.choose = b₁ := by
      have hr_eq : (if (hex y).choose_spec.choose then r₀ w₁ + 1 else r₀ w₁ - 1) =
          (if b₁ then r₀ w₁ + 1 else r₀ w₁ - 1) :=
        (φ w₁.val).injective (by simpa [hw_eq, w₂, y] using heq_y)
      generalize (hex y).choose_spec.choose = b₂ at hr_eq ⊢
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr_eq
      · rfl
      · exact (cycleGraph_pred_ne_succ hg (r₀ w₁) hr_eq.symm).elim
      · exact (cycleGraph_pred_ne_succ hg (r₀ w₁) hr_eq).elim
      · rfl
    exact Prod.ext hw_eq hb_eq
  rw [← card_neighborSet_eq_degree, ← hbij, Fintype.card_prod, hRcard, Fintype.card_bool, mul_comm]

private lemma bipartite_altWalk {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)}
    (y : ℕ → V₁) (u : ℕ → V₂) (hy_adj : ∀ s : ℕ, B.Adj (.inl (y s)) (.inr (u s)))
    (hu_adj : ∀ s : ℕ, B.Adj (.inl (y (s + 1))) (.inr (u s))) :
    ∀ m : ℕ, ∃ p : B.Walk (.inl (y 0)) (.inl (y m)),
      p.length = 2 * m ∧
      (∀ k ≤ m, p.getVert (2 * k) = .inl (y k)) ∧
      (∀ k < m, p.getVert (2 * k + 1) = .inr (u k)) := by
  intro m
  induction m with
  | zero =>
    refine ⟨.nil, rfl, fun k hk ↦ ?_, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
    obtain rfl : k = 0 := by omega
    rfl
  | succ m ih =>
    obtain ⟨p, hlen, heven, hodd⟩ := ih
    let step : B.Walk (.inl (y m)) (.inl (y (m + 1))) :=
      Walk.cons (hy_adj m) (Walk.cons (hu_adj m).symm Walk.nil)
    refine ⟨p.append step, by simp [step, hlen, Nat.mul_add], fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [Walk.getVert_append]
      by_cases hkm : k < m
      · have hlt : 2 * k < p.length := by omega
        simp only [hlt, ↓reduceIte]; exact heven k (by omega)
      · have hge : ¬ (2 * k < p.length) := by omega
        simp only [hge, ↓reduceIte]
        rcases eq_or_lt_of_le hk with rfl | hk_lt
        · rw [show 2 * (m + 1) - p.length = 2 by omega]; rfl
        · have hk_eq : k = m := by omega
          rw [hk_eq, show 2 * m - p.length = 0 by omega]; rfl
    · rw [Walk.getVert_append]
      by_cases hkm : k < m
      · have hlt : 2 * k + 1 < p.length := by omega
        simp only [hlt, ↓reduceIte]; exact hodd k hkm
      · have hk_eq : k = m := by omega
        have hge : ¬ (2 * k + 1 < p.length) := by omega
        simp only [hge, ↓reduceIte]
        rw [hk_eq, show 2 * m + 1 - p.length = 1 by omega]; rfl

private lemma bipartite_cycle_of_alt_diff {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)}
    {k : ℕ} (hk2 : 2 ≤ k) (v : Fin k → V₁) (w : Fin k → V₂) (hvinj : Function.Injective v)
    (hadj : ∀ t : Fin k, B.Adj (.inl (v t)) (.inr (w t)) ∧
      B.Adj (.inl (v ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) (.inr (w t)))
    (hdiff : ∀ t : Fin k, w t ≠ w ⟨(t.val + 1) % k, Nat.mod_lt _ (by omega)⟩) :
    B.egirth ≤ (2 * k : ℕ∞) := by
  let y : ℕ → V₁ := fun s ↦ v ⟨s % k, Nat.mod_lt _ (by omega)⟩
  let u : ℕ → V₂ := fun s ↦ w ⟨s % k, Nat.mod_lt _ (by omega)⟩
  have hy_adj : ∀ s : ℕ, B.Adj (.inl (y s)) (.inr (u s)) := fun s ↦
    (hadj ⟨s % k, Nat.mod_lt _ (by omega)⟩).1
  have hu_adj : ∀ s : ℕ, B.Adj (.inl (y (s + 1))) (.inr (u s)) := fun s ↦ by
    have hmod : (s % k + 1) % k = (s + 1) % k := by simp [Nat.add_mod]
    simpa [y, u, hmod] using (hadj ⟨s % k, Nat.mod_lt _ (by omega)⟩).2
  have hmod_ne : ∀ s : ℕ, s % k ≠ (s + 1) % k := fun s ↦ by
    have hs := Nat.mod_lt s (by omega : 0 < k)
    have hmod : (s + 1) % k = (s % k + 1) % k := by simp [Nat.add_mod]
    rw [hmod]
    by_cases hlast : s % k + 1 = k
    · rw [hlast, Nat.mod_self]; omega
    · have hlt_s : s % k + 1 < k := by omega
      rw [Nat.mod_eq_of_lt hlt_s]; omega
  have hy_ne : ∀ s : ℕ, y s ≠ y (s + 1) := fun s heq ↦
    hmod_ne s (congrArg Fin.val (hvinj heq))
  have hu_ne : ∀ s : ℕ, u s ≠ u (s + 1) := fun s ↦ by
    have hmod : (s % k + 1) % k = (s + 1) % k := by simp [Nat.add_mod]
    simpa [u, hmod] using hdiff ⟨s % k, Nat.mod_lt _ (by omega)⟩
  obtain ⟨W, hW_len, hW_even, hW_odd⟩ := bipartite_altWalk y u hy_adj hu_adj k
  have hy_k : y k = y 0 := congrArg v (Fin.ext (by simp))
  let W₀ : B.Walk (.inl (y 0)) (.inl (y 0)) := W.copy rfl (congrArg Sum.inl hy_k)
  have hW₀_len : W₀.length = 2 * k := by simp [W₀, hW_len]
  have hget : ∀ m ≤ 2 * k, W₀.getVert m = W.getVert m := fun m _ ↦ by
    simp only [W₀, Walk.getVert_copy]
  have hW₀_nb : NoBacktrack W₀ := by
    intro i hi heq
    rw [hW₀_len] at hi
    rw [hget i (by omega), hget (i + 2) (by omega)] at heq
    rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j = 2 * j by omega] at heq
      rw [hW_even j (by omega), show 2 * j + 2 = 2 * (j + 1) by omega,
        hW_even (j + 1) (by omega)] at heq
      exact hy_ne j (Sum.inl.inj heq)
    · rw [hW_odd j (by omega), show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega,
        hW_odd (j + 1) (by omega)] at heq
      exact hu_ne j (Sum.inr.inj heq)
  obtain ⟨_, c_B, hc_B, hc_B_len⟩ :=
    exists_isCycle_le_of_noBacktrack W₀.length W₀ rfl (by omega) hW₀_nb
  calc B.egirth ≤ (c_B.length : ℕ∞) := hc_B.egirth_le_length
    _ ≤ (W₀.length : ℕ∞) := Nat.cast_le.mpr hc_B_len
    _ = (2 * k : ℕ∞) := by rw [hW₀_len]; norm_cast

private lemma bipartite_const_of_alt_adj {V₁ V₂ : Type*} {B : SimpleGraph (V₁ ⊕ V₂)} :
    ∀ k : ℕ, (hk2 : 2 ≤ k) → (2 * k : ℕ∞) < B.egirth →
      ∀ (v : Fin k → V₁) (w : Fin k → V₂), Function.Injective v →
        (∀ t : Fin k, B.Adj (.inl (v t)) (.inr (w t)) ∧
          B.Adj (.inl (v ⟨(t.val +
              1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩)) (.inr (w t))) →
        ∀ t : Fin k, w t = w ⟨0, by omega⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk2 hlt v w hvinj hadj
    by_cases hdiff : ∀ t : Fin k,
        w t ≠ w ⟨(t.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)⟩
    · exact (not_lt_of_ge (bipartite_cycle_of_alt_diff hk2 v w hvinj hadj hdiff) hlt).elim
    · push Not at hdiff
      obtain ⟨t₀, ht₀⟩ := hdiff
      rcases eq_or_lt_of_le hk2 with rfl | hk3
      · intro t; fin_cases t <;> fin_cases t₀ <;> first | rfl | exact ht₀ | exact ht₀.symm
      · let _ : NeZero k := ⟨by omega⟩
        let k' := k - 1; have hk'2 : 2 ≤ k' := by omega
        have hlt' : (2 * k' : ℕ∞) < B.egirth :=
          lt_of_le_of_lt (by exact_mod_cast (by omega : 2 * k' ≤ 2 * k)) hlt
        let v₁ : Fin k → V₁ := fun i ↦ v (t₀ + i); let w₁ : Fin k → V₂ := fun i ↦ w (t₀ + i)
        have hv₁_inj : Function.Injective v₁ := fun _ _ h ↦ add_left_cancel (hvinj h)
        have hsucc_fin : ∀ i : Fin k,
            (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i + 1 := fun i ↦ by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k)]
        have hadj₁ : ∀ i : Fin k, B.Adj (.inl (v₁ i)) (.inr (w₁ i)) ∧
            B.Adj (.inl (v₁ (i + 1))) (.inr (w₁ i)) := fun i ↦ by
          have h := hadj (t₀ + i); rwa [hsucc_fin, add_assoc] at h
        have hw₁_01 : w₁ 0 = w₁ 1 := by
          have h := ht₀; rw [hsucc_fin] at h; simpa [w₁] using h
        let ι : Fin k' → Fin k := fun i ↦ if i.val = 0 then ⟨0, by omega⟩ else ⟨i.val + 1, by omega⟩
        let v' : Fin k' → V₁ := v₁ ∘ ι; let w' : Fin k' → V₂ := fun i ↦ w₁ ⟨i.val + 1, by omega⟩
        have hv'_inj : Function.Injective v' := fun ⟨a, ha⟩ ⟨b, hb⟩ h ↦ by
          have hι := congrArg Fin.val (hv₁_inj h); dsimp [ι] at hι
          split_ifs at hι <;> exact Fin.ext (by dsimp at hι ⊢; omega)
        have hadj' : ∀ i : Fin k', B.Adj (.inl (v' i)) (.inr (w' i)) ∧
            B.Adj (.inl (v' ⟨(i.val + 1) % k', Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))
              (.inr (w' i)) := by
          intro ⟨i, hi⟩
          by_cases hi0 : i = 0
          · subst hi0; have hm1 : (0 + 1) % k' = 1 := Nat.mod_eq_of_lt (by omega)
            simp only [v', w', ι, Function.comp_apply, ↓reduceIte, hm1, one_ne_zero]
            have h01' : w₁ ⟨0 + 1, by omega⟩ = w₁ 0 := by
              have h1eq : (⟨0 + 1, by omega⟩ : Fin k) = 1 :=
                Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k)])
              rw [h1eq]; exact hw₁_01.symm
            refine ⟨by rw [h01']; exact (hadj₁ 0).1, ?_⟩
            have h := (hadj₁ ⟨1, by omega⟩).2
            rwa [show (⟨1, by omega⟩ : Fin k) + 1 = ⟨2, by omega⟩ by
              ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < k)]] at h
          · by_cases hlast : i + 1 = k'
            · have hm0 : (i + 1) % k' = 0 := by rw [hlast, Nat.mod_self]
              simp only [v', w', ι, Function.comp_apply, hi0, ↓reduceIte, hm0]
              refine ⟨(hadj₁ ⟨i + 1, by omega⟩).1, ?_⟩
              have h := (hadj₁ ⟨i + 1, by omega⟩).2
              rwa [show (⟨i + 1, by omega⟩ : Fin k) + 1 = ⟨0, by omega⟩ by
                ext; simp [Fin.val_add, show i + 1 + 1 = k by omega]] at h
            · have hms : (i + 1) % k' = i + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [v', w', ι, Function.comp_apply, hi0, ↓reduceIte, hms,
                show i + 1 ≠ 0 by omega]
              refine ⟨(hadj₁ ⟨i + 1, by omega⟩).1, ?_⟩
              have h := (hadj₁ ⟨i + 1, by omega⟩).2
              rwa [show (⟨i + 1, by omega⟩ : Fin k) + 1 = ⟨i + 1 + 1, by omega⟩ by
                ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i + 1 + 1 < k)]] at h
        have hconst' := ih k' (by omega) hk'2 hlt' v' w' hv'_inj hadj'
        have hw₁_const : ∀ i : Fin k, w₁ i = w₁ 0 := fun ⟨i, hi⟩ ↦ by
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · rfl
          · have h1 := hconst' ⟨i - 1, by omega⟩
            have h0 : w' ⟨0, by omega⟩ = w₁ 0 := by
              have h1eq : (⟨0 + 1, by omega⟩ : Fin k) = 1 :=
                Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k)])
              simpa [w', h1eq] using hw₁_01.symm
            have hi_eq : (⟨i - 1 + 1, by omega⟩ : Fin k) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
            simpa [w', hi_eq, h0] using h1
        intro t; simpa [w₁] using (hw₁_const (t - t₀)).trans (hw₁_const (0 - t₀)).symm

private lemma cycleReplaceGraph_cycle_within_block {N m g : ℕ} (H₀ : SimpleGraph (Fin N))
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    (hgirth : (2 * g + 1 : ℕ∞) ≤ H₀.egirth)
    {u : Fin N × Fin g} (c : (cycleReplaceGraph H₀ eL eR).Walk u u)
    (hc : c.IsCycle) (hclen : c.length ≤ g) :
    ∃ w₀ : Fin N × Fin m, ∀ t : Fin c.length,
      (splitBipartiteGraph H₀ eL eR).Adj (.inl (c.getVert t)) (.inr w₀) ∧
      (splitBipartiteGraph H₀ eL eR).Adj (.inl (c.getVert ((t.val + 1) % c.length))) (.inr w₀) := by
  classical
  let B := splitBipartiteGraph H₀ eL eR
  have hc3 : 3 ≤ c.length := hc.three_le_length
  have hex_w : ∀ t : Fin c.length, ∃ w : Fin N × Fin m,
      B.Adj (.inl (c.getVert t)) (.inr w) ∧
      B.Adj (.inl (c.getVert ((t.val + 1) % c.length))) (.inr w) := fun ⟨t, ht⟩ ↦ by
    rcases c.adj_getVert_succ ht with ⟨w, r₁, r₂, _, hr₁, hr₂⟩
    have hmod : c.getVert ((t + 1) % c.length) = c.getVert (t + 1) := by
      by_cases hlast : t + 1 = c.length
      · rw [hlast, Nat.mod_self, c.getVert_zero, c.getVert_length]
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    exact ⟨w, (splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR _ _).mpr ⟨r₁, hr₁⟩,
      (splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR _ _).mpr ⟨r₂, hr₂⟩⟩
  let v : Fin c.length → Fin N × Fin g := fun t ↦ c.getVert t
  let w : Fin c.length → Fin N × Fin m := fun t ↦ (hex_w t).choose
  have hvinj : Function.Injective v := fun ⟨a, ha⟩ ⟨b, hb⟩ heq ↦
    Fin.ext (hc.getVert_injOn' ha hb heq)
  have hlt_B : (2 * c.length : ℕ∞) < B.egirth := lt_of_lt_of_le
    (by exact_mod_cast (by omega : 2 * c.length < 2 * g + 1))
    (egirth_splitBipartiteGraph eL eR hgirth)
  have hconst := bipartite_const_of_alt_adj c.length (by omega) hlt_B v w hvinj
    fun t ↦ (hex_w t).choose_spec
  exact ⟨w ⟨0, by omega⟩, fun t ↦ by rw [← hconst t]; exact (hex_w t).choose_spec⟩

private lemma exists_lift_walk_of_embedding {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (f : G₁ ↪g G₂) :
    ∀ {a b : V₂} (p : G₂.Walk a b), (∀ z ∈ p.support, ∃ r : V₁, f r = z) →
      ∀ (ra rb : V₁), f ra = a → f rb = b →
      ∃ q : G₁.Walk ra rb, q.length = p.length ∧
        q.support.map f = p.support ∧ q.edges.map (Sym2.map f) = p.edges
  | a, _, .nil, _, ra, rb, ha, hb => by
    obtain rfl : ra = rb := f.injective (ha.trans hb.symm)
    exact ⟨.nil, rfl, by simp [ha], rfl⟩
  | a, b, .cons (v := z) hadj p', hp, ra, rb, ha, hb => by
    obtain ⟨rz, hrz⟩ := hp z (by simp)
    have hadj₁ : G₁.Adj ra rz := f.map_adj_iff.mp (by rwa [ha, hrz])
    obtain ⟨q', hlen', hsupp', hedges'⟩ :=
      exists_lift_walk_of_embedding f p' (fun x hx ↦ hp x (by simp [hx])) rz rb hrz hb
    exact ⟨Walk.cons hadj₁ q', by simp [hlen'], by simp [hsupp', ha],
      by simp [Walk.edges_cons, hedges', ha, hrz]⟩

private lemma exists_lift_isCycle_of_embedding {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableEq V₁] [DecidableEq V₂] (f : G₁ ↪g G₂)
    {u : V₂} (c : G₂.Walk u u) (hc : c.IsCycle)
    (hmem : ∀ z ∈ c.support, ∃ r : V₁, f r = z) :
    ∃ (r₀ : V₁) (c₀ : G₁.Walk r₀ r₀),
      c₀.IsCycle ∧ c₀.length = c.length ∧
      c.edges.toFinset = c₀.edges.toFinset.map f.toEmbedding.sym2Map := by
  obtain ⟨r₀, hr₀⟩ := hmem u c.start_mem_support
  obtain ⟨c₀, hlen, hsupp, hedges⟩ := exists_lift_walk_of_embedding f c hmem r₀ r₀ hr₀ hr₀
  have hne_nil : c₀ ≠ .nil := by
    rintro rfl; have h3 := hc.three_le_length; simp at hlen; omega
  have htail : c₀.support.tail.map f = c.support.tail := by
    have ht := congrArg List.tail hsupp
    cases c₀ with
    | nil => exact (hne_nil rfl).elim
    | cons _ _ => simpa using ht
  have hc₀ : c₀.IsCycle :=
    { edges_nodup := List.Nodup.of_map (Sym2.map f) (hedges ▸ hc.edges_nodup)
      ne_nil := hne_nil
      support_nodup := List.Nodup.of_map f (htail ▸ hc.support_nodup) }
  refine ⟨r₀, c₀, hc₀, hlen, ?_⟩
  ext e; simp only [List.mem_toFinset, Finset.mem_map]
  rw [← hedges, List.mem_map]; exact ⟨fun h ↦ h, fun h ↦ h⟩

private lemma mem_range_emb_of_cycle {N m g : ℕ} (H₀ : SimpleGraph (Fin N))
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    (hg : 3 ≤ g) (hgirth : (2 * g + 1 : ℕ∞) ≤ H₀.egirth)
    {u : Fin N × Fin g} (c : (cycleReplaceGraph H₀ eL eR).Walk u u)
    (hc : c.IsCycle) {w₀ : Fin N × Fin m}
    (hw₀ : ∀ t : Fin c.length,
      (splitBipartiteGraph H₀ eL eR).Adj (.inl (c.getVert t)) (.inr w₀) ∧
      (splitBipartiteGraph H₀ eL eR).Adj (.inl (c.getVert ((t.val + 1) % c.length))) (.inr w₀)) :
    ∀ z ∈ c.support, ∃ r : Fin g, cycleReplaceEmb H₀ eL eR hg hgirth w₀ r = z := fun z hz ↦ by
  obtain ⟨t, ht, _⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hB : (splitBipartiteGraph H₀ eL eR).Adj (.inl z) (.inr w₀) := by
    by_cases hlt_c : t < c.length
    · exact ht ▸ (hw₀ ⟨t, hlt_c⟩).1
    · obtain rfl : t = c.length := by omega
      exact (by simpa [Walk.getVert_length] using ht.symm : z = c.getVert 0) ▸
        (hw₀ ⟨0, by have := hc.three_le_length; omega⟩).1
  exact (splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR z w₀).mp hB

private lemma cycleReplaceGraph_egirth {N m g : ℕ} (hN : 0 < N) (hg : 3 ≤ g)
    (H₀ : SimpleGraph (Fin N))
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    (hgirth : (2 * g + 1 : ℕ∞) ≤ H₀.egirth) (hm : 0 < m) :
    (cycleReplaceGraph H₀ eL eR).egirth = (g : ℕ∞) := by
  classical
  refine le_antisymm ?_ ?_
  · let emb := cycleReplaceEmb H₀ eL eR hg hgirth (⟨0, hN⟩, ⟨0, hm⟩)
    have hcycΓ : ((cycleGraph_cycle_of_le hg).map emb.toHom).IsCycle :=
      (cycleGraph_cycle_of_le_isCycle hg).map emb.injective
    simpa [Walk.length_map, cycleGraph_cycle_of_le_length hg] using hcycΓ.egirth_le_length
  · rw [le_egirth]; intro u c hc; by_contra hlt
    have hclen : c.length < g := Nat.cast_lt.mp (not_le.mp hlt)
    obtain ⟨w₀, hw₀⟩ := cycleReplaceGraph_cycle_within_block H₀ eL eR hgirth c hc hclen.le
    obtain ⟨_, c₀, hc₀, hlen₀, _⟩ := exists_lift_isCycle_of_embedding
      (cycleReplaceEmb H₀ eL eR hg hgirth w₀) c hc
      (mem_range_emb_of_cycle H₀ eL eR hg hgirth c hc hw₀)
    have := (cycleGraph_isCycle_length_eq hg hc₀).1; omega

private lemma cycleReplaceGraph_edgeCycleCountOfLength {N m g : ℕ} (hg : 3 ≤ g)
    (H₀ : SimpleGraph (Fin N))
    (eL : ∀ u : Fin N, {v : Fin N // H₀.Adj u v} ≃ Fin g × Fin m)
    (eR : ∀ v : Fin N, {u : Fin N // H₀.Adj v u} ≃ Fin m × Fin g)
    (hgirth : (2 * g + 1 : ℕ∞) ≤ H₀.egirth)
    {e : Sym2 (Fin N × Fin g)} (he : e ∈ (cycleReplaceGraph H₀ eL eR).edgeSet) :
    (cycleReplaceGraph H₀ eL eR).edgeCycleCountOfLength g e = 1 := by
  classical
  let Γ := cycleReplaceGraph H₀ eL eR
  let B := splitBipartiteGraph H₀ eL eR
  induction e using Sym2.ind with | _ x y =>
  rw [mem_edgeSet] at he
  rcases he with ⟨w₀, r₁, r₂, hadj_r, hr₁, hr₂⟩
  let emb := cycleReplaceEmb H₀ eL eR hg hgirth w₀
  have hBx : B.Adj (.inl x) (.inr w₀) :=
    (splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR x w₀).mpr ⟨r₁, hr₁⟩
  have hBy : B.Adj (.inl y) (.inr w₀) :=
    (splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR y w₀).mpr ⟨r₂, hr₂⟩
  let cyc0 := cycleGraph_cycle_of_le hg
  let γ₀ : SimpleCycle Γ :=
    SimpleCycle.ofWalk (cyc0.map emb.toHom) ((cycleGraph_cycle_of_le_isCycle hg).map emb.injective)
  have hγ₀_edges : γ₀.edges = (cycleGraph g).edgeFinset.map emb.toEmbedding.sym2Map := by
    rw [SimpleCycle.edges_ofWalk_eq_toFinset]
    ext e'; simp only [Walk.edges_map, List.mem_toFinset, List.mem_map, Finset.mem_map]
    have hcyc0_edges := (cycleGraph_isCycle_length_eq hg (cycleGraph_cycle_of_le_isCycle hg)).2
    exact ⟨fun ⟨e₁, he₁, h⟩ ↦ ⟨e₁, hcyc0_edges ▸ List.mem_toFinset.mpr he₁, h⟩,
      fun ⟨e₁, he₁, h⟩ ↦ ⟨e₁, List.mem_toFinset.mp (hcyc0_edges.symm ▸ he₁), h⟩⟩
  have hγ₀_mem : γ₀ ∈ Γ.edgeCyclesOfLength g s(x, y) := by
    rw [mem_edgeCyclesOfLength]
    refine ⟨by simp [γ₀, cyc0, cycleGraph_cycle_of_le_length hg], ?_⟩
    rw [hγ₀_edges, Finset.mem_map]
    exact ⟨s(r₁, r₂), (cycleGraph g).mem_edgeFinset.mpr hadj_r,
      by simp [emb, cycleReplaceEmb, hr₁, hr₂]⟩
  have hsing : Γ.edgeCyclesOfLength g s(x, y) = {γ₀} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨hγ₀_mem, fun γ hγ ↦ ?_⟩
    rw [mem_edgeCyclesOfLength] at hγ
    obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    rw [SimpleCycle.length_ofWalk, SimpleCycle.mem_edges_ofWalk_iff] at hγ
    obtain ⟨w', hw'⟩ := cycleReplaceGraph_cycle_within_block H₀ eL eR hgirth c hc hγ.1.le
    have hmem_w' := mem_range_emb_of_cycle H₀ eL eR hg hgirth c hc hw'
    have hxy_ne : x ≠ y := hr₁ ▸ hr₂ ▸ (rightNeighborEmb H₀ eL eR w₀).injective.ne hadj_r.ne
    have hBx' : B.Adj (.inl x) (.inr w') :=
      let ⟨r, hr⟩ := hmem_w' x (c.fst_mem_support_of_mem_edges hγ.2)
      (splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR x w').mpr ⟨r, hr⟩
    have hBy' : B.Adj (.inl y) (.inr w') :=
      let ⟨r, hr⟩ := hmem_w' y (c.snd_mem_support_of_mem_edges hγ.2)
      (splitBipartiteGraph_adj_inl_inr_iff H₀ eL eR y w').mpr ⟨r, hr⟩
    have hw_eq : w' = w₀ :=
      splitBipartiteGraph_unique_right H₀ eL eR hg hgirth hxy_ne hBx' hBy' hBx hBy
    subst hw_eq
    obtain ⟨_, c₀, hc₀, _, hedges_eq⟩ := exists_lift_isCycle_of_embedding emb c hc hmem_w'
    apply SimpleCycle.ext
    rw [SimpleCycle.edges_ofWalk_eq_toFinset, hedges_eq, (cycleGraph_isCycle_length_eq hg hc₀).2,
      hγ₀_edges]
  rw [edgeCycleCountOfLength_def, hsing, Finset.card_singleton]

/-- Existence of `(v, 2 * m, g, 1)` edge-girth-regular graphs on arbitrarily large vertex sets
for all `m ≥ 2` and `g ≥ 3`. -/
theorem exists_isEdgeGirthRegular_two_mul_one :
    ∀ m g n₀ : ℕ, 2 ≤ m → 3 ≤ g →
      ∃ v ≥ n₀, ∃ G : SimpleGraph (Fin v), G.IsEdgeGirthRegular v (2 * m) g 1 := by
  intro m g n₀ hm hg
  classical
  let N := 2 * max (erdosSachsBound (m * g) (2 * g + 1)) n₀
  have hmg : 2 ≤ m * g := hm.trans (Nat.le_mul_of_pos_right m (by omega))
  have hbound : erdosSachsBound (m * g) (2 * g + 1) ≤ N := by omega
  have hES_pos : 0 < erdosSachsBound (m * g) (2 * g + 1) := erdosSachsBound_pos hmg (by omega)
  have hN_pos : 0 < N := by omega
  have heven : Even ((m * g) * N) :=
    Even.mul_left ⟨max (erdosSachsBound (m * g) (2 * g + 1)) n₀, by omega⟩ (m * g)
  obtain ⟨H₀, _, hreg₀, hgirth₀⟩ :=
    exists_isRegularOfDegree_and_le_egirth hmg (by omega) heven hbound
  obtain ⟨eL, eR⟩ := exists_splitting_equivs H₀ hreg₀
  let Γ := cycleReplaceGraph H₀ eL eR
  have hΓ : Γ.IsEdgeGirthRegular (N * g) (2 * m) g 1 :=
    (isEdgeGirthRegular_iff Γ (N * g) (2 * m) g 1).mpr
      ⟨by simp, fun x ↦ cycleReplaceGraph_degree H₀ eL eR hg hgirth₀ x,
        cycleReplaceGraph_egirth hN_pos hg H₀ eL eR hgirth₀ (by omega),
        fun _ he ↦ cycleReplaceGraph_edgeCycleCountOfLength hg H₀ eL eR hgirth₀ he⟩
  have hcard : Fintype.card (Fin N × Fin g) = N * g := by simp
  exact ⟨N * g, (by omega : n₀ ≤ N).trans (Nat.le_mul_of_pos_right N (by omega)),
    Γ.overFin hcard, (Γ.overFinIso hcard).isEdgeGirthRegular_iff (N * g) (2 * m) g 1 |>.mp hΓ⟩

/-- Corollary of `exists_isEdgeGirthRegular_two_mul_one` for `2`-power degrees `2 ^ r` with
`r ≥ 2` and girth `g ≥ 3`. -/
theorem exists_isEdgeGirthRegular_pow_two_one :
    ∀ r g n₀ : ℕ, 2 ≤ r → 3 ≤ g →
      ∃ v ≥ n₀, ∃ G : SimpleGraph (Fin v), G.IsEdgeGirthRegular v (2 ^ r) g 1 := by
  intro r g n₀ hr hg
  have hm : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨v, hv, G, hG⟩ := exists_isEdgeGirthRegular_two_mul_one (2 ^ (r - 1)) g n₀ hm hg
  have hpow : 2 * 2 ^ (r - 1) = 2 ^ r := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  exact ⟨v, hv, G, hpow ▸ hG⟩

end ExistenceConstruction

end SimpleGraph
