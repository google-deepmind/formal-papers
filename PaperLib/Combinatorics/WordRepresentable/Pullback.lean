/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WordRepresentable.Characterization
public import PaperLib.Combinatorics.WordRepresentable.Orientation
public import PaperLib.Combinatorics.WordRepresentable.Uniformization
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Homomorphism Pullbacks, Cycle Forcing, and Source Shifting for Semi-Transitive Orientations

This module complements `PaperLib.Combinatorics.WordRepresentable.Orientation` and
`PaperLib.Combinatorics.WordRepresentable.Characterization` with structural tools on arbitrary
universe-polymorphic vertex types:

1. **Chain chordality, transitivity, and non-clique cycle forcing**:
   - `Digraph.IsSemiTransitive.adj_of_chain`: forward chordality along any directed list chain of
     length `≥ 2` in a semi-transitive digraph whose first and last vertices are joined by a chord.
   - `Digraph.IsTransitive.isSemiTransitive` and
     `Digraph.IsTransitiveOrientationOf.isSemiTransitiveOrientationOf`: every transitive loopless
     digraph (in particular, every transitive orientation of a simple graph) is semi-transitive.
   - `Digraph.IsSemiTransitiveOrientationOf.cycle_opposite_of_not_isClique_two` and
     `Digraph.IsSemiTransitiveOrientationOf.cycle_opposite_of_not_isClique`: in a semi-transitive
     orientation of `G`, if a cycle of length `m ≥ 4` not inducing a clique has `m - 2` edges
     oriented forward, then the remaining two cycle edges are forced in the reverse cyclic
     direction.
2. **Homomorphism pullbacks and rank criteria**:
   - `SimpleGraph.Hom.pullbackDigraph`: pullback orientation along a graph homomorphism
     `φ : G →g H`, preserving orientation and acyclicity.
   - `SimpleGraph.Hom.isSemiTransitive_pullback_of_no_shortcut`,
     `SimpleGraph.Hom.isSemiTransitive_pullback_of_rank`,
     `SimpleGraph.Hom.isSemiTransitive_pullback_of_rank_three`, and
     `SimpleGraph.Hom.isSemiTransitive_pullback_of_no_length_three_path`: height/rank-bounded and
     3-edge-walk-free criteria for proving semi-transitive orientability of `G` via homomorphisms.
3. **Applications (`3`-colorable graphs, source shifting, and `wheelGraph 5`)**:
   - `SimpleGraph.Colorable.semiTransitivelyOrientable` and
     `SimpleGraph.Colorable.isWordRepresentable`: every `3`-colorable graph is semi-transitively
     orientable (and word-representable when finite).
   - `SimpleGraph.IsWordRepresentable.exists_isSemiTransitiveOrientationOf_isSource`: every vertex
     of a word-representable graph is a source in some semi-transitive orientation.
   - `SimpleGraph.not_isWordRepresentable_wheelGraph_five` and
     `SimpleGraph.wheelGraph_five_le_top`: the `5`-wheel `wheelGraph 5` is non-word-representable,
     providing a sharpness witness against monotonicity under non-induced subgraphs.

## Main declarations

- `Digraph.IsSemiTransitive.adj_of_chain`, `Digraph.IsTransitive.isSemiTransitive`,
  `Digraph.IsTransitiveOrientationOf.isSemiTransitiveOrientationOf`
- `Digraph.IsSemiTransitiveOrientationOf.cycle_opposite_of_not_isClique_two`,
  `Digraph.IsSemiTransitiveOrientationOf.cycle_opposite_of_not_isClique`
- `SimpleGraph.Hom.pullbackDigraph`, `SimpleGraph.Hom.pullbackDigraph_def`,
  `SimpleGraph.Hom.pullbackDigraph_adj`, `SimpleGraph.Hom.isOrientationOf_pullbackDigraph`,
  `SimpleGraph.Hom.isAcyclic_pullbackDigraph`,
  `SimpleGraph.Hom.isSemiTransitive_pullback_of_no_shortcut`,
  `SimpleGraph.Hom.isSemiTransitive_pullback_of_rank`,
  `SimpleGraph.Hom.isSemiTransitive_pullback_of_rank_three`,
  `SimpleGraph.Hom.isSemiTransitive_pullback_of_no_length_three_path`
- `SimpleGraph.Colorable.semiTransitivelyOrientable`, `SimpleGraph.Colorable.isWordRepresentable`,
  `SimpleGraph.IsWordRepresentable.exists_isSemiTransitiveOrientationOf_isSource`,
  `SimpleGraph.exists_semiTransitivelyOrientable_fin_three`, `SimpleGraph.wheelGraph_five_le_top`,
  `SimpleGraph.not_isWordRepresentable_wheelGraph_five`

## References

* Sumin Huang, Sergey Kitaev, Artem Pyatkin, *An embedding technique in the study of
  word-representabiliy of graphs*, arXiv:2312.10377 (2023) (source licensed under CC BY 4.0).
-/

public section

open Function Relation

namespace Digraph

section ChainAndCycleForcing

variable {V : Type*}

/-- In a semi-transitive digraph `D`, every directed list chain `l` of length at least `2` whose
first and last elements are joined by a chord `D.Adj x y` satisfies `D.Adj l[i] l[j]` for all
`i < j`. -/
theorem IsSemiTransitive.adj_of_chain {D : Digraph V} (h : D.IsSemiTransitive) {l : List V}
    (hlen : 2 ≤ l.length) (hch : l.IsChain D.Adj)
    (hcord : ∀ x ∈ l.head?, ∀ y ∈ l.getLast?, D.Adj x y)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    D.Adj (l[i]'hi) (l[j]'hj) := by
  rcases Nat.lt_trichotomy (j - i) 1 with _ | h1 | _
  · omega
  · have hj_eq : j = i + 1 := by omega
    subst hj_eq
    exact List.isChain_iff_getElem.mp hch i hj
  · by_cases hlen4 : l.length ≤ 3
    · have hl3 : l.length = 3 := by omega
      have hi0 : i = 0 := by omega
      have hj2 : j = 2 := by omega
      subst hi0 hj2
      have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hhd : l[0]'hi ∈ l.head? := by
        rw [List.head?_eq_some_head hne, Option.mem_some_iff, List.head_eq_getElem]
      have hgl : l[2]'hj ∈ l.getLast? := by
        rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff, List.getLast_eq_getElem]
        congr 1; omega
      exact hcord _ hhd _ hgl
    · have hn : 4 ≤ l.length := by omega
      have hwalk : ∀ {p q : ℕ}, (hpq : p < q) → (hq : q < l.length) →
          TransGen D.Adj (l[p]'(Nat.lt_trans hpq hq)) (l[q]'hq) := by
        intro p q hpq hq
        induction q with
        | zero => omega
        | succ q ih =>
          have hstep := List.isChain_iff_getElem.mp hch q hq
          rcases Nat.lt_succ_iff_lt_or_eq.mp hpq with hlt | rfl
          · exact (ih hlt (by omega)).tail hstep
          · exact .single hstep
      have hnodup : l.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b heq
        change l[a.val] = l[b.val] at heq
        by_contra hab
        have hval : a.val ≠ b.val := fun hval ↦ hab (Fin.ext hval)
        rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
        · have ht := hwalk hlt b.isLt
          rw [heq] at ht
          exact h.isAcyclic _ ht
        · have ht := hwalk hgt a.isLt
          rw [heq] at ht
          exact h.isAcyclic _ ht
      let a : Fin l.length → V := fun k ↦ l[k.val]'k.isLt
      have hinj : Injective a := List.nodup_iff_injective_getElem.mp hnodup
      have hchain' : ∀ (k : ℕ) (hk : k + 1 < l.length),
          D.Adj (a ⟨k, by omega⟩) (a ⟨k + 1, hk⟩) :=
        List.isChain_iff_getElem.mp hch
      have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hhd : a ⟨0, by omega⟩ ∈ l.head? := by
        rw [List.head?_eq_some_head hne, Option.mem_some_iff, List.head_eq_getElem]
      have hgl : a ⟨l.length - 1, by omega⟩ ∈ l.getLast? := by
        rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff, List.getLast_eq_getElem]
      have hshort : D.Adj (a ⟨0, by omega⟩) (a ⟨l.length - 1, by omega⟩) :=
        hcord _ hhd _ hgl
      exact h.isShortcutFree l.length hn a hinj hchain' hshort ⟨i, hi⟩ ⟨j, hj⟩ hij

/-- Every transitive and loopless digraph is semi-transitive. -/
theorem IsTransitive.isSemiTransitive {D : Digraph V} (htr : D.IsTransitive)
    (hloop : D.IsLoopless) : D.IsSemiTransitive := by
  refine ⟨htr.isAcyclic_of_isLoopless hloop, fun n hn a _ hchain _ i j hij ↦ ?_⟩
  have hwalk : ∀ {p q : ℕ}, (hpq : p < q) → (hq : q < n) →
      D.Adj (a ⟨p, Nat.lt_trans hpq hq⟩) (a ⟨q, hq⟩) := by
    intro p q hpq hq
    induction q with
    | zero => omega
    | succ q ih =>
      have hstep := hchain q hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hpq with hlt | rfl
      · exact htr (ih hlt (by omega)) hstep
      · exact hstep
  exact hwalk hij j.isLt

/-- Every transitive orientation of `G` is a semi-transitive orientation of `G`. -/
theorem IsTransitiveOrientationOf.isSemiTransitiveOrientationOf {D : Digraph V}
    {G : SimpleGraph V} (h : D.IsTransitiveOrientationOf G) :
    D.IsSemiTransitiveOrientationOf G :=
  ⟨h.1, h.2.isSemiTransitive h.1.isLoopless⟩

private lemma mod_eq_of_lt_two_mul {x m : ℕ} (hx : x < 2 * m) :
    x % m = if x < m then x else x - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show x = x - m + m by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma not_cycle_all_but_one_of_not_isClique {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) (c : List V) (hc : 4 ≤ c.length)
    (hcyc : ∀ i : ℕ, (hi : i < c.length) →
      G.Adj (c[i]'hi) (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))))
    (hnoclique : ∃ i j : ℕ, ∃ (hi : i < c.length) (hj : j < c.length),
      i ≠ j ∧ ¬ G.Adj (c[i]'hi) (c[j]'hj))
    (s : Fin c.length) :
    ¬ ∀ r : Fin c.length, r ≠ s →
      D.Adj (c[r.val]'r.isLt) (c[(r.val + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
  intro hdir
  have hs_lt : s.val < c.length := s.isLt
  have getElem_congr : ∀ {a b : ℕ} (ha : a < c.length) (hb : b < c.length),
      a = b → c[a]'ha = c[b]'hb := by
    intro a b ha hb hab; subst hab; rfl
  let c' : List V := List.ofFn (fun k : Fin c.length ↦
    c[(s.val + 1 + k.val) % c.length]'(Nat.mod_lt _ (by omega)))
  have hclen : c'.length = c.length := List.length_ofFn
  have hc'_get : ∀ k : ℕ, (hk : k < c.length) →
      c'[k]'(by omega) = c[(s.val + 1 + k) % c.length]'(Nat.mod_lt _ (by omega)) := by
    intro k hk; simp [c']
  have hc'_chain : c'.IsChain D.Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [hclen] at hk
    rw [hc'_get k (by omega), hc'_get (k + 1) hk]
    let r : Fin c.length := ⟨(s.val + 1 + k) % c.length, Nat.mod_lt _ (by omega)⟩
    have hrs : r ≠ s := by
      intro heq
      have hval : (s.val + 1 + k) % c.length = s.val := congrArg Fin.val heq
      rw [mod_eq_of_lt_two_mul (by omega)] at hval
      split_ifs at hval <;> omega
    have hstep := hdir r hrs
    have hnext : (r.val + 1) % c.length = (s.val + 1 + (k + 1)) % c.length := by
      change ((s.val + 1 + k) % c.length + 1) % c.length = (s.val + 1 + (k + 1)) % c.length
      rw [Nat.mod_add_mod, show s.val + 1 + k + 1 = s.val + 1 + (k + 1) by omega]
    rwa [getElem_congr _ _ hnext] at hstep
  have hwalk : ∀ k : ℕ, (hk : k + 1 < c'.length) →
      TransGen D.Adj (c'[0]'(by omega)) (c'[k + 1]'hk) := by
    intro k hk
    induction k with
    | zero => exact .single (List.isChain_iff_getElem.mp hc'_chain 0 (by omega))
    | succ k' ih =>
      exact (ih (by omega)).tail (List.isChain_iff_getElem.mp hc'_chain (k' + 1) hk)
  have htrans : TransGen D.Adj (c'[0]'(by omega)) (c'[c.length - 1]'(by omega)) := by
    have h0 := hwalk (c.length - 2) (by omega)
    have hidx : c.length - 2 + 1 = c.length - 1 := by omega
    simpa [hidx] using h0
  have hc'0 : c'[0]'(by omega) = c[(s.val + 1) % c.length]'(Nat.mod_lt _ (by omega)) := by
    simpa using hc'_get 0 (by omega)
  have hc'last : c'[c.length - 1]'(by omega) = c[s.val]'s.isLt := by
    rw [hc'_get (c.length - 1) (by omega)]
    refine getElem_congr _ _ ?_
    rw [mod_eq_of_lt_two_mul (by omega)]
    split_ifs <;> omega
  rcases hD.1.adj_or_adj_of_adj (hcyc s.val s.isLt) with hadj_fwd | hadj_bwd
  · rw [hc'0, hc'last] at htrans
    exact hD.isAcyclic _ (htrans.tail hadj_fwd)
  · have hc'_cord : ∀ x ∈ c'.head?, ∀ y ∈ c'.getLast?, D.Adj x y := by
      intro x hx y hy
      have hhd : c'.head? = some (c'[0]'(by omega)) := by
        rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega)),
          List.head_eq_getElem]
      have hgl : c'.getLast? = some (c'[c.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos (by omega)),
          List.getLast_eq_getElem]
        exact congrArg some (by simp [hclen])
      rw [hhd] at hx; rw [hgl] at hy
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      rwa [hc'0, hc'last]
    have hinv : ∀ idx : ℕ, (hidx : idx < c.length) →
        (s.val + 1 + (idx + c.length - (s.val + 1)) % c.length) % c.length = idx := by
      intro idx hidx
      rw [Nat.add_mod_mod]
      have heq : s.val + 1 + (idx + c.length - (s.val + 1)) = idx + c.length := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
    obtain ⟨i, j, hi, hj, hne, hnadj⟩ := hnoclique
    let i' := (i + c.length - (s.val + 1)) % c.length
    let j' := (j + c.length - (s.val + 1)) % c.length
    have hi' : i' < c'.length := by rw [hclen]; exact Nat.mod_lt _ (by omega)
    have hj' : j' < c'.length := by rw [hclen]; exact Nat.mod_lt _ (by omega)
    have hne' : i' ≠ j' := by
      intro heq
      apply hne
      have hi_inv := hinv i hi
      have hj_inv := hinv j hj
      dsimp only [i'] at heq
      rw [heq] at hi_inv
      exact hi_inv.symm.trans hj_inv
    have hci : c'[i']'hi' = c[i]'hi := by
      rw [hc'_get i' (Nat.mod_lt _ (by omega))]
      exact getElem_congr _ _ (hinv i hi)
    have hcj : c'[j']'hj' = c[j]'hj := by
      rw [hc'_get j' (Nat.mod_lt _ (by omega))]
      exact getElem_congr _ _ (hinv j hj)
    rw [← hci, ← hcj] at hnadj
    rcases lt_or_gt_of_ne hne' with hij' | hji'
    · exact hnadj (hD.1.adj_of_adj
        (hD.isSemiTransitive.adj_of_chain (by omega) hc'_chain hc'_cord hi' hj' hij'))
    · exact hnadj (hD.1.adj_of_adj
        (hD.isSemiTransitive.adj_of_chain (by omega) hc'_chain hc'_cord hj' hi' hji')).symm

/-- **General cycle-orientation forcing lemma**: in any semi-transitive orientation `D` of `G`, if
`c = [v₀, v₁, ..., v_{m-1}]` (`4 ≤ m`) forms a closed cycle in `G` whose vertices do not induce a
clique in `G`, and for two distinct indices `p ≠ q` in `Fin c.length` all remaining `m - 2` cyclic
edges `r ∉ {p, q}` are oriented forward (`D.Adj c[r] c[(r + 1) % m]`), then both remaining edges
`p` and `q` must be oriented in the opposite cyclic direction (`D.Adj c[(p + 1) % m] c[p]` and
`D.Adj c[(q + 1) % m] c[q]`). -/
theorem IsSemiTransitiveOrientationOf.cycle_opposite_of_not_isClique_two
    {D : Digraph V} {G : SimpleGraph V} (hD : D.IsSemiTransitiveOrientationOf G)
    (c : List V) (hc : 4 ≤ c.length)
    (hcyc : ∀ i : ℕ, (hi : i < c.length) →
      G.Adj (c[i]'hi) (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))))
    (hnoclique : ∃ i j : ℕ, ∃ (hi : i < c.length) (hj : j < c.length),
      i ≠ j ∧ ¬ G.Adj (c[i]'hi) (c[j]'hj))
    {p q : Fin c.length} (hpq : p ≠ q)
    (hdir : ∀ r : Fin c.length, r ≠ p → r ≠ q →
      D.Adj (c[r.val]'r.isLt) (c[(r.val + 1) % c.length]'(Nat.mod_lt _ (by omega)))) :
    D.Adj (c[(p.val + 1) % c.length]'(Nat.mod_lt _ (by omega))) (c[p.val]'p.isLt) ∧
      D.Adj (c[(q.val + 1) % c.length]'(Nat.mod_lt _ (by omega))) (c[q.val]'q.isLt) := by
  classical
  let B : Finset (Fin c.length) := Finset.univ.filter fun r ↦
    D.Adj (c[(r.val + 1) % c.length]'(Nat.mod_lt _ (by omega))) (c[r.val]'r.isLt)
  have hsub : B ⊆ ({p, q} : Finset (Fin c.length)) := by
    intro r hr
    have hbwd : D.Adj (c[(r.val + 1) % c.length]'(Nat.mod_lt _ (by omega))) (c[r.val]'r.isLt) :=
      (Finset.mem_filter.mp hr).2
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hD.1.isOriented (hdir r hnot.1 hnot.2) hbwd
  have hcard : 2 ≤ B.card := by
    by_contra hlt
    have hle1 : B.card ≤ 1 := by omega
    obtain ⟨s, hs⟩ : ∃ s : Fin c.length, ∀ r ∈ B, r = s := by
      rcases B.eq_empty_or_nonempty with hemp | ⟨s, hsB⟩
      · refine ⟨⟨0, by omega⟩, fun _ hr ↦ ?_⟩
        rw [hemp] at hr
        exact False.elim (Finset.notMem_empty _ hr)
      · exact ⟨s, fun r hr ↦ Finset.card_le_one_iff.mp hle1 hr hsB⟩
    refine not_cycle_all_but_one_of_not_isClique hD c hc hcyc hnoclique s fun r hrs ↦ ?_
    rcases hD.1.adj_or_adj_of_adj (hcyc r.val r.isLt) with hfwd | hbwd
    · exact hfwd
    · exact False.elim (hrs (hs r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hbwd⟩)))
  have hBeq : B = {p, q} :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpq]; exact hcard)
  have hpB : p ∈ B := by rw [hBeq]; simp
  have hqB : q ∈ B := by rw [hBeq]; simp
  exact ⟨(Finset.mem_filter.mp hpB).2, (Finset.mem_filter.mp hqB).2⟩

/-- **Cycle-orientation forcing lemma**: in any semi-transitive orientation `D` of `G`, if
`c = [v₀, v₁, ..., v_{m-1}]` (`4 ≤ m`) forms a closed cycle (every cyclic consecutive pair is
adjacent in `G`) whose vertices do not induce a clique in `G`, and `m - 2` cyclic edges are
oriented consistently in `D` (say `D.Adj c[i] c[(i + 1) % m]` for all `i < m - 2`), then the
remaining two edges must be oriented in the opposite cyclic direction (`D.Adj c[0] c[m - 1]` and
`D.Adj c[m - 1] c[m - 2]`). -/
theorem IsSemiTransitiveOrientationOf.cycle_opposite_of_not_isClique {D : Digraph V}
    {G : SimpleGraph V} (hD : D.IsSemiTransitiveOrientationOf G) (c : List V) (hc : 4 ≤ c.length)
    (hcyc : ∀ i : ℕ, (hi : i < c.length) →
      G.Adj (c[i]'hi) (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))))
    (hnoclique : ∃ i j, ∃ (hi : i < c.length) (hj : j < c.length),
      i ≠ j ∧ ¬ G.Adj (c[i]'hi) (c[j]'hj))
    (hdir : ∀ i : ℕ, (hi : i + 2 < c.length) →
      D.Adj (c[i]'(by omega)) (c[i + 1]'(by omega))) :
    D.Adj (c[0]'(by omega)) (c[c.length - 1]'(by omega)) ∧
      D.Adj (c[c.length - 1]'(by omega)) (c[c.length - 2]'(by omega)) := by
  let p : Fin c.length := ⟨c.length - 2, by omega⟩
  let q : Fin c.length := ⟨c.length - 1, by omega⟩
  have hpq : p ≠ q := by
    intro h
    have hval := congrArg Fin.val h
    dsimp only [p, q] at hval
    omega
  obtain ⟨hp, hq⟩ := hD.cycle_opposite_of_not_isClique_two c hc hcyc hnoclique hpq
    fun r hrp hrq ↦ by
      have hrp' : r.val ≠ c.length - 2 := fun h ↦ hrp (Fin.ext h)
      have hrq' : r.val ≠ c.length - 1 := fun h ↦ hrq (Fin.ext h)
      have hr_lt : r.val < c.length := r.isLt
      have hmod : (r.val + 1) % c.length = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using hdir r.val (by omega)
  have hp_mod : (p.val + 1) % c.length = c.length - 1 := by
    dsimp only [p]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hq_mod : (q.val + 1) % c.length = 0 := by
    dsimp only [q]
    rw [show c.length - 1 + 1 = c.length by omega, Nat.mod_self]
  exact ⟨by simpa [q, hq_mod] using hq, by simpa [p, hp_mod] using hp⟩

end ChainAndCycleForcing

end Digraph

namespace SimpleGraph

section HomPullback

variable {V W : Type*}

/-- **Homomorphism pullback digraph**: given a graph homomorphism `φ : G →g H` and a digraph `D` on
`W`, orient `G` by `G.Adj u v ∧ D.Adj (φ u) (φ v)`. When `D` is an orientation of `H`, this is
an orientation of `G`. -/
@[expose] def Hom.pullbackDigraph {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →g H)
    (D : Digraph W) : Digraph V where
  Adj u v := G.Adj u v ∧ D.Adj (φ u) (φ v)

/-- Definitional unfolding of `SimpleGraph.Hom.pullbackDigraph`. -/
lemma Hom.pullbackDigraph_def {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →g H)
    (D : Digraph W) : φ.pullbackDigraph D = ⟨fun u v ↦ G.Adj u v ∧ D.Adj (φ u) (φ v)⟩ := rfl

/-- Adjacency characterization of `SimpleGraph.Hom.pullbackDigraph`. -/
@[simp, grind =]
theorem Hom.pullbackDigraph_adj {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →g H)
    (D : Digraph W) (u v : V) :
    (φ.pullbackDigraph D).Adj u v ↔ G.Adj u v ∧ D.Adj (φ u) (φ v) := .rfl

/-- Pulling back an orientation `D` of `H` along a graph homomorphism `φ : G →g H` yields an
orientation of `G`. -/
theorem Hom.isOrientationOf_pullbackDigraph {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) {D : Digraph W} (hD : D.IsOrientationOf H) :
    (φ.pullbackDigraph D).IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, Hom.pullbackDigraph_adj, Digraph.bot_adj,
      iff_false, not_and]
    rintro ⟨_, huv⟩ _ hvu
    exact hD.isOriented.not_adj_symm huv hvu
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, Hom.pullbackDigraph_adj, toDigraph_adj]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun huv ↦ ?_⟩
    rcases hD.adj_or_adj_of_adj (φ.map_adj huv) with h1 | h2
    · exact .inl ⟨huv, h1⟩
    · exact .inr ⟨huv.symm, h2⟩

/-- If `D` is acyclic on `W`, then its pullback `φ.pullbackDigraph D` along `φ : G →g H` is
acyclic on `V`. -/
theorem Hom.isAcyclic_pullbackDigraph {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →g H)
    {D : Digraph W} (hD : D.IsAcyclic) : (φ.pullbackDigraph D).IsAcyclic :=
  Digraph.Hom.isAcyclic_of_codomain ⟨φ, fun h ↦ h.2⟩ hD

/-- **General embedding-technique semi-transitivity criterion**: if `φ : G →g H` is a graph
homomorphism, `D` is an acyclic orientation of `H`, and every directed path `l` of length `≥ 4`
in `φ.pullbackDigraph D` with a chord `v₀ → v_last` is forward-transitive, then
`φ.pullbackDigraph D` is a semi-transitive orientation of `G`. -/
theorem Hom.isSemiTransitive_pullback_of_no_shortcut {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) {D : Digraph W} (hD : D.IsOrientationOf H) (hacyc : D.IsAcyclic)
    (hnoshort : ∀ (l : List V), 4 ≤ l.length → l.IsChain (φ.pullbackDigraph D).Adj →
      (∀ x ∈ l.head?, ∀ y ∈ l.getLast?, (φ.pullbackDigraph D).Adj x y) →
      ∀ i j, (hi : i < l.length) → (hj : j < l.length) → i < j →
        (φ.pullbackDigraph D).Adj l[i] l[j]) :
    (φ.pullbackDigraph D).IsSemiTransitiveOrientationOf G := by
  refine ⟨φ.isOrientationOf_pullbackDigraph hD, φ.isAcyclic_pullbackDigraph hacyc, ?_⟩
  intro n hn a _ hchain hshort i j hij
  let l : List V := List.ofFn a
  have hlen : 4 ≤ l.length := by simpa [l] using hn
  have hch : l.IsChain (φ.pullbackDigraph D).Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [List.length_ofFn] at hk
    simpa [l] using hchain k hk
  have hcord : ∀ x ∈ l.head?, ∀ y ∈ l.getLast?, (φ.pullbackDigraph D).Adj x y := by
    intro x hx y hy
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.head?_eq_some_head hne, Option.mem_some_iff, List.head_eq_getElem] at hx
    rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff, List.getLast_eq_getElem] at hy
    have hx' : x = a ⟨0, by omega⟩ := by simpa [l] using hx.symm
    have hy' : y = a ⟨n - 1, by omega⟩ := by
      have hl1 : l.length - 1 = n - 1 := by simp [l]
      simpa [l, hl1] using hy.symm
    rw [hx', hy']
    exact hshort
  have hadj := hnoshort l hlen hch hcord i.val j.val (by simp [l]) (by simp [l]) hij
  simpa [l] using hadj

/-- **Step-bounded height/rank criterion for pullback semi-transitivity**: suppose `φ : G →g H`,
`D` is an orientation of `H`, `r : W → ℤ` satisfies `1 ≤ r y - r x ≤ M` on every arc `D.Adj x y`,
and every directed path `l` of length `4 ≤ l.length ≤ M + 1` in `φ.pullbackDigraph D` with a chord
`v₀ → v_last` is forward-transitive. Since `1 ≤ r y - r x` forces `D` acyclic and `r y - r x ≤ M`
bounds any chorded path length by `M + 1`, `φ.pullbackDigraph D` is semi-transitive on `G`. -/
theorem Hom.isSemiTransitive_pullback_of_rank {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) {D : Digraph W} (hD : D.IsOrientationOf H) (r : W → ℤ) (M : ℕ)
    (hstep : ∀ ⦃x y : W⦄, D.Adj x y → 1 ≤ r y - r x ∧ r y - r x ≤ M)
    (hno4 : ∀ (l : List V), 4 ≤ l.length → l.length ≤ M + 1 →
      l.IsChain (φ.pullbackDigraph D).Adj →
      (∀ x ∈ l.head?, ∀ y ∈ l.getLast?, (φ.pullbackDigraph D).Adj x y) →
      ∀ i j, (hi : i < l.length) → (hj : j < l.length) → i < j →
        (φ.pullbackDigraph D).Adj l[i] l[j]) :
    (φ.pullbackDigraph D).IsSemiTransitiveOrientationOf G := by
  have hacyc : D.IsAcyclic := by
    intro v hv
    have hlt : ∀ {a b : W}, TransGen D.Adj a b → r a < r b := by
      intro a b h
      induction h with
      | single hab => have := hstep hab; omega
      | tail _ hbc ih => have := hstep hbc; omega
    exact lt_irrefl (r v) (hlt hv)
  refine φ.isSemiTransitive_pullback_of_no_shortcut hD hacyc ?_
  intro l hlen hch hcord i j hi hj hij
  have hchain_bound : ∀ k, (hk : k < l.length) →
      r (φ (l[0]'(by omega))) + k ≤ r (φ (l[k]'hk)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k' ih =>
      have hprev := ih (by omega)
      have hadj := (List.isChain_iff_getElem.mp hch) k' (by omega)
      have := hstep hadj.2
      omega
  have hlast := hchain_bound (l.length - 1) (by omega)
  have hhd : l.head? = some (l[0]'(by omega)) := by
    cases l with
    | nil => simp at hlen
    | cons _ _ => rfl
  have hgl : l.getLast? = some (l[l.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_length_pos (by omega)),
      List.getLast_eq_getElem]
  have hcord_adj := hcord (l[0]'(by omega)) hhd (l[l.length - 1]'(by omega)) hgl
  have hcord_step := (hstep hcord_adj.2).2
  have hlen_le : l.length ≤ M + 1 := by omega
  exact hno4 l hlen hlen_le hch hcord i j hi hj hij

/-- **Rank-3 specialization of pullback semi-transitivity**: if `r : W → ℤ` satisfies
`1 ≤ r y - r x ≤ 3` on every arc of `D` (an orientation of `H`), then any shortcutting path in
`φ.pullbackDigraph D` has exact length `4` (`[v₀, v₁, v₂, v₃]` with `v₀ → v₁ → v₂ → v₃` and
`v₀ → v₃`), so ruling out non-transitive 4-vertex chains suffices to prove that
`φ.pullbackDigraph D` is a semi-transitive orientation of `G` on arbitrary `V` (and hence that
`G` is word-representable when `[Finite V]`). -/
theorem Hom.isSemiTransitive_pullback_of_rank_three {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) {D : Digraph W} (hD : D.IsOrientationOf H) (r : W → ℤ)
    (hstep : ∀ ⦃x y : W⦄, D.Adj x y → 1 ≤ r y - r x ∧ r y - r x ≤ 3)
    (hno4 : ∀ v₀ v₁ v₂ v₃ : V,
      (φ.pullbackDigraph D).Adj v₀ v₁ → (φ.pullbackDigraph D).Adj v₁ v₂ →
      (φ.pullbackDigraph D).Adj v₂ v₃ → (φ.pullbackDigraph D).Adj v₀ v₃ →
      (φ.pullbackDigraph D).Adj v₀ v₂ ∧ (φ.pullbackDigraph D).Adj v₁ v₃) :
    (φ.pullbackDigraph D).IsSemiTransitiveOrientationOf G := by
  refine φ.isSemiTransitive_pullback_of_rank hD r 3 hstep ?_
  intro l hl4 hl_le hch hcord i j hi hj hij
  have hlen4 : l.length = 4 := by omega
  rcases l with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, _ | r'⟩⟩⟩⟩
  · simp at hlen4
  · simp at hlen4
  · simp at hlen4
  · simp at hlen4
  · have h01 : (φ.pullbackDigraph D).Adj v₀ v₁ := (List.isChain_cons_cons.mp hch).1
    have h12 : (φ.pullbackDigraph D).Adj v₁ v₂ :=
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
    have h23 : (φ.pullbackDigraph D).Adj v₂ v₃ :=
      (List.isChain_cons_cons.mp
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).2).1
    have h03 : (φ.pullbackDigraph D).Adj v₀ v₃ := hcord v₀ rfl v₃ rfl
    obtain ⟨h02, h13⟩ := hno4 v₀ v₁ v₂ v₃ h01 h12 h23 h03
    have hi4 : i < 4 := by omega
    have hj4 : j < 4 := by omega
    interval_cases i <;> interval_cases j <;>
      first | omega | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
  · simp at hlen4

/-- **Zero-3-edge-walk pullback criterion**: if `D` is an orientation of `H` containing no
directed walk `x → y → z → w` of `3` arcs (for example, `R → B → G` from a `3`-coloring with
sources `R` and sinks `G`), then `D` is acyclic and `φ.pullbackDigraph D` is a semi-transitive
orientation of `G`. -/
theorem Hom.isSemiTransitive_pullback_of_no_length_three_path {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G →g H) {D : Digraph W} (hD : D.IsOrientationOf H)
    (hno3 : ∀ x y z w : W, D.Adj x y → D.Adj y z → D.Adj z w → False) :
    (φ.pullbackDigraph D).IsSemiTransitiveOrientationOf G := by
  have hacyc : D.IsAcyclic := by
    intro v hv
    have hex : ∀ {a b : W}, TransGen D.Adj a b →
        D.Adj a b ∨ ∃ c, D.Adj a c ∧ D.Adj c b := by
      intro a b h
      induction h with
      | single hab => exact .inl hab
      | @tail b d _ hbd ih =>
        rcases ih with hab | ⟨c, hac, hcb⟩
        · exact .inr ⟨b, hab, hbd⟩
        · exact absurd hbd (hno3 a c b d hac hcb)
    rcases hex hv with hvv | ⟨c, hvc, hcv⟩
    · exact hD.isLoopless v hvv
    · exact hD.isOriented hvc hcv
  refine φ.isSemiTransitive_pullback_of_no_shortcut hD hacyc ?_
  intro l hlen hch _
  exfalso
  have h01 := (List.isChain_iff_getElem.mp hch 0 (by omega)).2
  have h12 := (List.isChain_iff_getElem.mp hch 1 (by omega)).2
  have h23 := (List.isChain_iff_getElem.mp hch 2 (by omega)).2
  exact hno3 _ _ _ _ h01 h12 h23

end HomPullback

section ApplicationsAndWitnesses

variable {V : Type*}

/-- Every `3`-colorable simple graph on an arbitrary vertex type admits a semi-transitive
orientation. -/
theorem Colorable.semiTransitivelyOrientable {G : SimpleGraph V} (h : G.Colorable 3) :
    G.SemiTransitivelyOrientable := by
  obtain ⟨c⟩ := h
  let φ : G →g (⊤ : SimpleGraph (Fin 3)) :=
    ⟨c, fun hadj ↦ (top_adj (c _) (c _)).mpr (c.valid hadj)⟩
  let D3 : Digraph (Fin 3) := ⟨fun a b ↦ a < b⟩
  have hD3 : D3.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext a b
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, D3]
      fin_cases a <;> fin_cases b <;> decide
    · ext a b
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, D3]
      fin_cases a <;> fin_cases b <;> decide
  have hno3 : ∀ x y z w : Fin 3, D3.Adj x y → D3.Adj y z → D3.Adj z w → False := by
    intro x y z w h1 h2 h3
    dsimp only [D3] at h1 h2 h3
    omega
  exact ⟨φ.pullbackDigraph D3, φ.isSemiTransitive_pullback_of_no_length_three_path hD3 hno3⟩

/-- Every finite `3`-colorable simple graph is word-representable. -/
theorem Colorable.isWordRepresentable [Finite V] {G : SimpleGraph V} (h : G.Colorable 3) :
    G.IsWordRepresentable :=
  isWordRepresentable_iff_semiTransitivelyOrientable.mpr h.semiTransitivelyOrientable

/-- **Source-shifting theorem**: for every vertex `u` of a word-representable graph `G`, there
exists a semi-transitive orientation `D` of `G` having `u` as a source. -/
theorem IsWordRepresentable.exists_isSemiTransitiveOrientationOf_isSource {G : SimpleGraph V}
    (h : G.IsWordRepresentable) (u : V) :
    ∃ D : Digraph V, D.IsSemiTransitiveOrientationOf G ∧ D.IsSource u := by
  classical
  obtain ⟨k, hk, w, huni, hw⟩ := h
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (huni.mem hk u)
  let w' : List V := (u :: l₂) ++ l₁
  have huni' : w'.IsKUniform k := (List.isKUniform_append_comm l₁ (u :: l₂) k).mp huni
  have hw' : G.WordRepresents w' :=
    (wordRepresents_append_comm_of_isKUniform G huni).mpr hw
  refine ⟨Digraph.firstOccurrenceOrientation G w',
    hw'.isSemiTransitiveOrientationOf_firstOccurrenceOrientation huni' hk, ?_⟩
  rw [Digraph.isSource_iff]
  intro v hadj
  rw [Digraph.firstOccurrenceOrientation_adj] at hadj
  have h0 : w'.idxOf u = 0 := by
    change ((u :: l₂) ++ l₁).idxOf u = 0
    rw [List.cons_append, List.idxOf_cons_self]
  omega

/-- Positive and negative witnesses on `⊤ : SimpleGraph (Fin 3)`: a transitive orientation is
semi-transitive, whereas the cyclic orientation `0 → 1 → 2 → 0` is not. -/
theorem exists_semiTransitivelyOrientable_fin_three :
    (⊤ : SimpleGraph (Fin 3)).SemiTransitivelyOrientable ∧
      ∃ D : Digraph (Fin 3), D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) ∧
        ¬ D.IsSemiTransitive := by
  refine ⟨semiTransitivelyOrientable_top, ⟨⟨fun u v ↦ v = u + 1⟩, ?_, ?_⟩⟩
  · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj]
      fin_cases u <;> fin_cases v <;> decide
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
      fin_cases u <;> fin_cases v <;> decide
  · intro h
    let r : Fin 3 → Fin 3 → Prop := fun u v ↦ v = u + 1
    have h01 : r 0 1 := rfl
    have h12 : r 1 2 := rfl
    have h20 : r 2 0 := rfl
    exact h.isAcyclic 0 (((TransGen.single h01).tail h12).tail h20)

/-- Sharpness witness for non-induced subgraph inclusion: `wheelGraph 5` is a non-induced subgraph
(`≤`) of `⊤ : SimpleGraph (Option (Fin 5))`, where `⊤` is word-representable while `wheelGraph 5`
is not (see `SimpleGraph.not_isWordRepresentable_wheelGraph_five`). -/
theorem wheelGraph_five_le_top :
    wheelGraph 5 ≤ (⊤ : SimpleGraph (Option (Fin 5))) := fun _ _ hadj ↦
  (wheelGraph 5).ne_of_adj hadj

/-- The `5`-wheel `wheelGraph 5` is not word-representable (the minimal non-word-representable
wheel graph). -/
theorem not_isWordRepresentable_wheelGraph_five : ¬ (wheelGraph 5).IsWordRepresentable := by
  intro h
  obtain ⟨D, hD, hsrc⟩ := h.exists_isSemiTransitiveOrientationOf_isSource none
  have hhub : ∀ i : Fin 5, D.Adj none (some i) := fun i ↦
    (hD.1.adj_or_adj_of_adj (wheelGraph_adj_none_some 5 i)).elim id
      fun hbad ↦ absurd hbad (hsrc.not_adj (some i))
  have hrim_adj : ∀ i : Fin 5, (wheelGraph 5).Adj (some i) (some (i + 1)) := by
    intro i
    rw [wheelGraph_adj_some_some, cycleGraph_adj]
    right; simp
  let P : Fin 5 → Prop := fun i ↦ D.Adj (some i) (some (i + 1))
  have hrim_rev : ∀ i : Fin 5, ¬ P i → D.Adj (some (i + 1)) (some i) := fun i hni ↦
    (hD.1.adj_or_adj_of_adj (hrim_adj i)).elim (fun h1 ↦ absurd h1 hni) id
  have hex : ∃ a b c : Fin 5, D.Adj (some a) (some b) ∧ D.Adj (some b) (some c) ∧
      ¬ (cycleGraph 5).Adj a c := by
    by_contra! hnot
    have hnot_fwd : ∀ i : Fin 5, ¬ (P i ∧ P (i + 1)) := fun i ⟨h1, h2⟩ ↦ by
      have hnac : ¬ (cycleGraph 5).Adj i (i + 1 + 1) := by fin_cases i <;> decide
      exact hnac (hnot i (i + 1) (i + 1 + 1) h1 h2)
    have hnot_bwd : ∀ i : Fin 5, ¬ (¬ P i ∧ ¬ P (i + 1)) := fun i ⟨h1, h2⟩ ↦ by
      have hnac : ¬ (cycleGraph 5).Adj (i + 1 + 1) i := by fin_cases i <;> decide
      exact hnac (hnot (i + 1 + 1) (i + 1) i (hrim_rev (i + 1) h2) (hrim_rev i h1))
    have halt : ∀ i : Fin 5, P i ↔ ¬ P (i + 1) := fun i ↦
      ⟨fun hi hnext ↦ hnot_fwd i ⟨hi, hnext⟩, fun hnnext ↦ by
        by_contra hni; exact hnot_bwd i ⟨hni, hnnext⟩⟩
    have h0 := halt 0; have h1 := halt 1; have h2 := halt 2; have h3 := halt 3; have h4 := halt 4
    simp only [Fin.reduceAdd] at h0 h1 h2 h3 h4
    tauto
  obtain ⟨a, b, c, hab, hbc, hnac⟩ := hex
  let l : List (Option (Fin 5)) := [none, some a, some b, some c]
  have hch : l.IsChain D.Adj :=
    List.isChain_cons_cons.mpr ⟨hhub a,
      List.isChain_cons_cons.mpr ⟨hab,
        List.isChain_cons_cons.mpr ⟨hbc, List.isChain_singleton _⟩⟩⟩
  have hcord : ∀ x ∈ l.head?, ∀ y ∈ l.getLast?, D.Adj x y := fun x hx y hy ↦ by
    have hx' : x = none := by
      have hh : l.head? = some none := rfl
      rw [hh] at hx
      exact (Option.mem_some_iff.mp hx).symm
    have hy' : y = some c := by
      have hg : l.getLast? = some (some c) := rfl
      rw [hg] at hy
      exact (Option.mem_some_iff.mp hy).symm
    rw [hx', hy']
    exact hhub c
  have hac : D.Adj (some a) (some c) :=
    hD.isSemiTransitive.adj_of_chain (by simp [l]) hch hcord (i := 1) (j := 3)
      (by simp [l]) (by simp [l]) (by decide)
  exact hnac (hD.1.adj_of_adj hac)

end ApplicationsAndWitnesses

end SimpleGraph
