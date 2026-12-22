module

public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import PaperLib.Combinatorics.WordRepresentable.Basic
public import PaperLib.Combinatorics.WordRepresentable.CyclicOrder
public import PaperLib.Combinatorics.WordRepresentable.Uniformization
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Neighborhood Comparability, Representation Number API, and 2-Uniform Constructions

This module extends the word-representable graph library with four groups of reusable results:

1. **Kitaev–Pyatkin neighborhood comparability theorem**: for every word-representable simple graph
   `G` and every vertex `v`, the induced subgraph on `G.neighborSet v` is a comparability graph
   (`SimpleGraph.IsWordRepresentable.isComparabilityGraph_neighborSet`).
2. **Extended-natural representation number (`repNumENat`) API**: characterizations of `⊤`,
   finiteness, lower bounds `1`, `2`, `3`, exact characterizations of values `1`, `2`, `3`, and
   monotonicity under graph embeddings (`SimpleGraph.repNumENat_eq_top_iff`,
   `SimpleGraph.repNumENat_ne_top_iff`, `SimpleGraph.one_le_repNumENat`,
   `SimpleGraph.repNumENat_le_iff`, `SimpleGraph.repNumENat_le_of_embedding`,
   `SimpleGraph.repNumENat_eq_one_iff`, `SimpleGraph.two_le_repNumENat_of_not_adj`,
   `SimpleGraph.repNumENat_eq_two_of_isKWordRepresentable_two`,
   `SimpleGraph.three_le_repNumENat_of_not_isKWordRepresentable_two`,
   `SimpleGraph.repNumENat_eq_three`).
3. **Factor insertion rules for `2`-uniform words**: inserting `[z, p, q, z]` around an adjacent
   pair `[p, q]` or `[z, p, z]` around a single letter `[p]` preserves all existing alternations
   and makes `z` alternate precisely with `{p, q}` or `{p}` (`List.count_insert_pair_self`,
   `List.count_insert_pair_ne`, `List.alternatesIn_insert_pair_of_ne`,
   `List.alternatesIn_insert_pair`, `List.count_insert_single_self`,
   `List.count_insert_single_ne`, `List.alternatesIn_insert_single_of_ne`,
   `List.alternatesIn_insert_single`).
4. **Graph constructions preserving `k`-word-representability and concrete witnesses**:
   edgeless graphs are `2`-word-representable (`SimpleGraph.isKWordRepresentable_bot_two`),
   vertex partitions with no cross-edges preserve `k`-word-representability for `k ≥ 2`
   (`SimpleGraph.IsKWordRepresentable.of_partition`,
   `SimpleGraph.repNumENat_le_max_of_partition`), true-twin duplication preserves
   `k`-word-representability (`SimpleGraph.trueTwinProd`, `SimpleGraph.trueTwinProd_adj`,
   `SimpleGraph.IsKWordRepresentable.of_trueTwin_prod`), path graphs are `2`-word-representable
   (`SimpleGraph.isKWordRepresentable_pathGraph_two`), and non-vacuity witnesses on `pathGraph 3`
   and `⊤ : SimpleGraph (Fin 3)` (`SimpleGraph.repNumENat_pathGraph_three`,
   `SimpleGraph.isComparabilityGraph_neighborSet_top_fin_three`).

All results are proved under standard Lean axioms.

## References

* Sergey Kitaev, Artem Pyatkin, *On the representation number of chessboard graphs*,
  arXiv:2609.22311 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Kitaev–Pyatkin Neighborhood Comparability Theorem -/

namespace SimpleGraph

section NeighborhoodComparability

variable {V : Type*}

/-- **Kitaev–Pyatkin Neighborhood Comparability Theorem**: in any word-representable simple graph
`G`, the subgraph induced on the open neighborhood `G.neighborSet v` of any vertex `v` is a
comparability graph. -/
theorem IsWordRepresentable.isComparabilityGraph_neighborSet {G : SimpleGraph V}
    (hG : G.IsWordRepresentable) (v : V) :
    (G.induce (G.neighborSet v)).IsComparabilityGraph := by
  obtain ⟨k, hk, w, hunif, hrep⟩ := hG
  let D : Digraph (G.neighborSet v) :=
    ⟨fun x y ↦ G.Adj x.val y.val ∧ w.CyclicForallOrder v x.val y.val⟩
  refine isComparabilityGraph_iff.mpr ⟨D, ?_, ?_⟩
  · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and, D]
      rintro ⟨_, hxy⟩ _ hyx
      exact not_cyclicExistsOrder_of_cyclicForallOrder hrep hunif x.property y.property hxy
        hyx.cyclicExistsOrder
    · ext x y
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, induce_adj, D]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun hxy ↦ ?_⟩
      rcases xor_cyclicForallOrder_of_adj hrep hunif hk x.property y.property hxy with ⟨h1, _⟩ |
          ⟨h2, _⟩
      · exact Or.inl ⟨hxy, h1⟩
      · exact Or.inr ⟨hxy.symm, h2⟩
  · intro x y z ⟨_, hxy⟩ ⟨_, hyz⟩
    have hxz_ne : x.val ≠ z.val := by
      intro heq
      rw [← heq] at hyz
      exact not_cyclicExistsOrder_of_cyclicForallOrder hrep hunif x.property y.property hxy
        hyz.cyclicExistsOrder
    have hxz_adj : G.Adj x.val z.val := by
      by_contra hnxz
      have hzx_ex : w.CyclicExistsOrder v z.val x.val :=
        (cyclicExistsOrder_of_not_adj hrep hunif hk x.property z.property hxz_ne hnxz).2
      have hyx_ex : w.CyclicExistsOrder v y.val x.val :=
        hyz.trans_cyclicExistsOrder hrep hunif z.property hzx_ex
      exact not_cyclicExistsOrder_of_cyclicForallOrder hrep hunif x.property y.property hxy hyx_ex
    rcases xor_cyclicForallOrder_of_adj hrep hunif hk x.property z.property hxz_adj with
      ⟨hxz_for, _⟩ | ⟨hzx_for, _⟩
    · exact ⟨hxz_adj, hxz_for⟩
    · have hyx_ex : w.CyclicExistsOrder v y.val x.val :=
        hyz.trans_cyclicExistsOrder hrep hunif z.property hzx_for.cyclicExistsOrder
      exact (not_cyclicExistsOrder_of_cyclicForallOrder hrep hunif x.property y.property hxy
          hyx_ex).elim

end NeighborhoodComparability

/-! ### 2. Extended-Natural Representation Number API -/

section RepNumENatAPI

variable {V W : Type*}

/-- `G.repNumENat = ⊤` if and only if `G` is not word-representable. -/
theorem repNumENat_eq_top_iff (G : SimpleGraph V) :
    G.repNumENat = ⊤ ↔ ¬ G.IsWordRepresentable := by
  refine ⟨fun htop hrep ↦ hrep.repNumENat_ne_top htop, fun hnot ↦ ?_⟩
  rw [repNumENat_def]
  exact eq_top_iff.mpr (le_iInf₂ fun k hk ↦ absurd ⟨k, hk⟩ hnot)

/-- `G.repNumENat ≠ ⊤` if and only if `G` is word-representable. -/
theorem repNumENat_ne_top_iff (G : SimpleGraph V) :
    G.repNumENat ≠ ⊤ ↔ G.IsWordRepresentable := by
  rw [ne_eq, repNumENat_eq_top_iff, not_not]

/-- Every simple graph has extended-natural representation number at least `1`. -/
theorem one_le_repNumENat (G : SimpleGraph V) : 1 ≤ G.repNumENat := by
  rw [repNumENat_def]
  refine le_iInf₂ fun k hk ↦ ?_
  exact_mod_cast hk.1

/-- `G.repNumENat ≤ k` holds if and only if `G` is `k`-word-representable. -/
theorem repNumENat_le_iff {G : SimpleGraph V} {k : ℕ} :
    G.repNumENat ≤ k ↔ G.IsKWordRepresentable k := by
  refine ⟨fun hle ↦ ?_, repNumENat_le⟩
  have hne : G.repNumENat ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
  have hrep : G.IsWordRepresentable := (repNumENat_ne_top_iff G).mp hne
  rw [← hrep.coe_repNum, ENat.natCast_le_natCast] at hle
  exact hrep.repNum_le_iff.mp hle

/-- Graph embeddings are monotone with respect to `repNumENat`. -/
theorem repNumENat_le_of_embedding {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) :
    H.repNumENat ≤ G.repNumENat := by
  rw [repNumENat_def, repNumENat_def]
  exact le_iInf₂ fun k hk ↦ iInf₂_le k (hk.of_embedding f)

/-- `G.repNumENat = 1` holds if and only if `V` is finite and `G = ⊤`. -/
theorem repNumENat_eq_one_iff (G : SimpleGraph V) :
    G.repNumENat = 1 ↔ Finite V ∧ G = ⊤ := by
  have hle_iff : G.repNumENat = 1 ↔ G.repNumENat ≤ (1 : ℕ) :=
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (one_le_repNumENat G)⟩
  rw [hle_iff, repNumENat_le_iff, isKWordRepresentable_one_iff_isPermKRepresentable_one,
    isPermKRepresentable_one_iff_finite_and_eq_top]

/-- Any simple graph containing a pair of distinct non-adjacent vertices has
`2 ≤ G.repNumENat`. -/
theorem two_le_repNumENat_of_not_adj {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : 2 ≤ G.repNumENat := by
  rw [repNumENat_def]
  refine le_iInf₂ fun k hk ↦ ?_
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by have := hk.1; omega
    subst hk1
    have htop : G = ⊤ :=
      ((isPermKRepresentable_one_iff_finite_and_eq_top G).mp
        ((isKWordRepresentable_one_iff_isPermKRepresentable_one G).mp hk)).2
    exact hnadj (by rw [htop, top_adj]; exact hne)
  exact_mod_cast hk2

/-- A `2`-word-representable graph with at least one non-edge has `G.repNumENat = 2`. -/
theorem repNumENat_eq_two_of_isKWordRepresentable_two {G : SimpleGraph V}
    (h2 : G.IsKWordRepresentable 2) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.repNumENat = 2 :=
  le_antisymm (repNumENat_le h2) (two_le_repNumENat_of_not_adj hne hnadj)

/-- A graph that is not `2`-word-representable has `3 ≤ G.repNumENat`. -/
theorem three_le_repNumENat_of_not_isKWordRepresentable_two {G : SimpleGraph V}
    (hnot2 : ¬ G.IsKWordRepresentable 2) : 3 ≤ G.repNumENat := by
  rw [repNumENat_def]
  refine le_iInf₂ fun k hk ↦ ?_
  have hk3 : 3 ≤ k := by
    by_contra hlt
    exact hnot2 (hk.mono (by omega))
  exact_mod_cast hk3

/-- A `3`-word-representable graph that is not `2`-word-representable has `G.repNumENat = 3`. -/
theorem repNumENat_eq_three {G : SimpleGraph V}
    (h3 : G.IsKWordRepresentable 3) (hnot2 : ¬ G.IsKWordRepresentable 2) :
    G.repNumENat = 3 :=
  le_antisymm (repNumENat_le h3) (three_le_repNumENat_of_not_isKWordRepresentable_two hnot2)

end RepNumENatAPI

end SimpleGraph

/-! ### 3. Factor Insertion Rules for `2`-Uniform Words -/

namespace List

section FactorInsertion

variable {α : Type*}

private lemma filter_eq_nil_of_count_zero [DecidableEq α] {u : List α} {a b : α}
    (ha : u.count a = 0) (hb : u.count b = 0) :
    u.filter (fun x ↦ decide (x = a ∨ x = b)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  simp only [decide_eq_true_eq, not_or]
  exact ⟨fun h ↦ by subst h; exact (List.count_eq_zero.mp ha) hx,
    fun h ↦ by subst h; exact (List.count_eq_zero.mp hb) hx⟩

private lemma filter_eq_singleton_of_count [DecidableEq α] {u : List α} {a b : α}
    (ha : u.count a = 1) (hb : u.count b = 0) :
    u.filter (fun x ↦ decide (x = a ∨ x = b)) = [a] := by
  let p : α → Bool := fun x ↦ decide (x = a ∨ x = b)
  have hmem : ∀ x ∈ u.filter p, x = a := by
    intro x hx
    have ⟨hxu, hpx⟩ := List.mem_filter.mp hx
    rcases of_decide_eq_true hpx with rfl | rfl
    · rfl
    · exact absurd hxu (List.count_eq_zero.mp hb)
  have hcnt : (u.filter p).count a = 1 := by
    rw [List.count_filter]
    · exact ha
    · simp [p]
  have hlen : (u.filter p).length = 1 := by
    have hle : ∀ l : List α, (∀ x ∈ l, x = a) → l.length ≤ l.count a := by
      intro l hl
      induction l with
      | nil => simp
      | cons y ys ih =>
        have hy : y = a := hl y List.mem_cons_self
        subst hy
        have hys := ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
        simp [List.count_cons_self]
        omega
    have hle' := hle (u.filter p) hmem
    have hge : (u.filter p).count a ≤ (u.filter p).length := List.count_le_length
    omega
  rcases h : u.filter p with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp [h] at hlen
  · have hx : x = a := hmem x (h ▸ List.mem_cons_self)
    subst hx; rfl
  · simp [h] at hlen

private lemma not_alternatesIn_of_pair_infix {u₁ u₂ : List α} {z : α} :
    ¬ (u₁ ++ [z, z] ++ u₂).IsChain (· ≠ ·) := by
  intro hch
  have hsub : ([z, z] : List α).IsChain (· ≠ ·) :=
    hch.infix ⟨u₁, u₂, by simp [List.append_assoc]⟩
  exact (List.isChain_cons_cons.mp hsub).1 rfl

private lemma alternatesIn_sandwich [DecidableEq α] {l r : List α} {z p : α}
    (hzl : z ∉ l) (hzr : z ∉ r) (hzp : z ≠ p)
    (hcnt : l.count p + r.count p = 1)
    {mid : List α}
    (hmid : mid.filter (fun x ↦ decide (x = z ∨ x = p)) = [z, p, z]) :
    (l ++ mid ++ r).AlternatesIn z p := by
  rw [List.alternatesIn_iff_filter]
  set q : α → Bool := fun x ↦ decide (x = z ∨ x = p)
  have hzl0 : l.count z = 0 := List.count_eq_zero.mpr hzl
  have hzr0 : r.count z = 0 := List.count_eq_zero.mpr hzr
  have hfilt : (l ++ mid ++ r).filter q = l.filter q ++ [z, p, z] ++ r.filter q := by
    simp only [List.filter_append, hmid]
  rw [hfilt]
  have hcases : (l.count p = 1 ∧ r.count p = 0) ∨ (l.count p = 0 ∧ r.count p = 1) := by omega
  rcases hcases with ⟨hl1, hr0⟩ | ⟨hl0, hr1⟩
  · have hfl : l.filter q = [p] := by
      simpa only [q, or_comm] using filter_eq_singleton_of_count hl1 hzl0
    have hfr : r.filter q = [] := filter_eq_nil_of_count_zero hzr0 hr0
    rw [hfl, hfr]
    refine ⟨by simp, ?_⟩
    simp [hzp, hzp.symm]
  · have hfl : l.filter q = [] := filter_eq_nil_of_count_zero hzl0 hl0
    have hfr : r.filter q = [p] := by
      simpa only [q, or_comm] using filter_eq_singleton_of_count hr1 hzr0
    rw [hfl, hfr]
    refine ⟨by simp, ?_⟩
    simp [hzp, hzp.symm]

/-- Wrapping an adjacent pair `[p, q]` in `l ++ [p, q] ++ r` with a fresh letter `z` gives `z`
count `2`. -/
theorem count_insert_pair_self [DecidableEq α] {l r : List α} {p q z : α}
    (hz : z ∉ l ++ [p, q] ++ r) :
    (l ++ [z, p, q, z] ++ r).count z = 2 := by
  have hzl : z ∉ l := fun h ↦ hz (by simp [h])
  have hzr : z ∉ r := fun h ↦ hz (by simp [h])
  have hzp : z ≠ p := fun h ↦ hz (by simp [h])
  have hzq : z ≠ q := fun h ↦ hz (by simp [h])
  rw [List.count_append, List.count_append, List.count_eq_zero.mpr hzl, List.count_eq_zero.mpr hzr]
  simp [hzp.symm, hzq.symm]

/-- Wrapping `[p, q]` with `z` does not change the multiplicity of any letter `x ≠ z`. -/
theorem count_insert_pair_ne [DecidableEq α] (l r : List α) {p q z x : α} (hxz : x ≠ z) :
    (l ++ [z, p, q, z] ++ r).count x = (l ++ [p, q] ++ r).count x := by
  rw [List.count_append, List.count_append, List.count_append, List.count_append]
  simp [List.count_cons, Ne.symm hxz]

/-- Wrapping `[p, q]` with `z` preserves alternation between any two letters distinct from `z`. -/
theorem alternatesIn_insert_pair_of_ne (l r : List α) {p q z a b : α}
    (ha : a ≠ z) (hb : b ≠ z) :
    (l ++ [z, p, q, z] ++ r).AlternatesIn a b ↔ (l ++ [p, q] ++ r).AlternatesIn a b := by
  classical
  simp only [List.alternatesIn_iff_filter, List.filter_append, List.filter_cons,
    List.filter_nil, ha.symm, hb.symm, or_self, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- **Pair-insertion rule for `2`-uniform words**: if `z` is fresh in `w = l ++ [p, q] ++ r`,
`p ≠ q`, and both `p` and `q` occur twice in `w`, then in `l ++ [z, p, q, z] ++ r` the letter `z`
alternates precisely with `p` and `q`. -/
theorem alternatesIn_insert_pair [DecidableEq α] {l r : List α} {p q z x : α}
    (hz : z ∉ l ++ [p, q] ++ r) (hpq : p ≠ q)
    (hcp : (l ++ [p, q] ++ r).count p = 2) (hcq : (l ++ [p, q] ++ r).count q = 2) :
    (l ++ [z, p, q, z] ++ r).AlternatesIn z x ↔ x = p ∨ x = q := by
  have hzl : z ∉ l := fun h ↦ hz (by simp [h])
  have hzr : z ∉ r := fun h ↦ hz (by simp [h])
  have hzp : z ≠ p := fun h ↦ hz (by simp [h])
  have hzq : z ≠ q := fun h ↦ hz (by simp [h])
  constructor
  · intro halt
    by_contra hnot
    push Not at hnot
    obtain ⟨hxp, hxq⟩ := hnot
    by_cases hxz : x = z
    · subst hxz
      exact List.alternatesIn_self x _ halt
    · rw [List.alternatesIn_iff_filter] at halt
      have hmid : ([z, p, q, z] : List α).filter (fun y ↦ decide (y = z ∨ y = x)) = [z, z] := by
        simp [hzp.symm, hzq.symm, Ne.symm hxp, Ne.symm hxq]
      have hfilt : (l ++ [z, p, q, z] ++ r).filter (fun y ↦ decide (y = z ∨ y = x)) =
          l.filter (fun y ↦ decide (y = z ∨ y = x)) ++ [z, z] ++
            r.filter (fun y ↦ decide (y = z ∨ y = x)) := by
        simp only [List.filter_append, hmid]
      exact not_alternatesIn_of_pair_infix (hfilt ▸ halt.2)
  · rintro (hxp | hxq)
    · rw [hxp]
      have hcnt : l.count p + r.count p = 1 := by
        simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
          beq_iff_eq, List.count_nil, hpq.symm] at hcp
        omega
      refine alternatesIn_sandwich hzl hzr hzp hcnt ?_
      simp [hzp.symm, hpq.symm, hzq.symm]
    · rw [hxq]
      have hcnt : l.count q + r.count q = 1 := by
        simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
          beq_iff_eq, List.count_nil, hpq] at hcq
        omega
      refine alternatesIn_sandwich hzl hzr hzq hcnt ?_
      simp [hzq.symm, hpq, hzp.symm]

/-- Wrapping a single letter `[p]` in `l ++ [p] ++ r` with a fresh letter `z` gives `z`
count `2`. -/
theorem count_insert_single_self [DecidableEq α] {l r : List α} {p z : α}
    (hz : z ∉ l ++ [p] ++ r) :
    (l ++ [z, p, z] ++ r).count z = 2 := by
  have hzl : z ∉ l := fun h ↦ hz (by simp [h])
  have hzr : z ∉ r := fun h ↦ hz (by simp [h])
  have hzp : z ≠ p := fun h ↦ hz (by simp [h])
  rw [List.count_append, List.count_append, List.count_eq_zero.mpr hzl, List.count_eq_zero.mpr hzr]
  simp [hzp.symm]

/-- Wrapping `[p]` with `z` does not change the multiplicity of any letter `x ≠ z`. -/
theorem count_insert_single_ne [DecidableEq α] (l r : List α) {p z x : α} (hxz : x ≠ z) :
    (l ++ [z, p, z] ++ r).count x = (l ++ [p] ++ r).count x := by
  rw [List.count_append, List.count_append, List.count_append, List.count_append]
  simp [List.count_cons, Ne.symm hxz]

/-- Wrapping `[p]` with `z` preserves alternation between any two letters distinct from `z`. -/
theorem alternatesIn_insert_single_of_ne (l r : List α) {p z a b : α}
    (ha : a ≠ z) (hb : b ≠ z) :
    (l ++ [z, p, z] ++ r).AlternatesIn a b ↔ (l ++ [p] ++ r).AlternatesIn a b := by
  classical
  simp only [List.alternatesIn_iff_filter, List.filter_append, List.filter_cons,
    List.filter_nil, ha.symm, hb.symm, or_self, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- **Single-letter insertion rule for `2`-uniform words**: if `z` is fresh in `w = l ++ [p] ++ r`
and `p` occurs twice in `w`, then in `l ++ [z, p, z] ++ r` the letter `z` alternates precisely
with `p`. -/
theorem alternatesIn_insert_single [DecidableEq α] {l r : List α} {p z x : α}
    (hz : z ∉ l ++ [p] ++ r) (hcp : (l ++ [p] ++ r).count p = 2) :
    (l ++ [z, p, z] ++ r).AlternatesIn z x ↔ x = p := by
  have hzl : z ∉ l := fun h ↦ hz (by simp [h])
  have hzr : z ∉ r := fun h ↦ hz (by simp [h])
  have hzp : z ≠ p := fun h ↦ hz (by simp [h])
  constructor
  · intro halt
    by_contra hxp
    by_cases hxz : x = z
    · subst hxz
      exact List.alternatesIn_self x _ halt
    · rw [List.alternatesIn_iff_filter] at halt
      have hmid : ([z, p, z] : List α).filter (fun y ↦ decide (y = z ∨ y = x)) = [z, z] := by
        simp [hzp.symm, Ne.symm hxp]
      have hfilt : (l ++ [z, p, z] ++ r).filter (fun y ↦ decide (y = z ∨ y = x)) =
          l.filter (fun y ↦ decide (y = z ∨ y = x)) ++ [z, z] ++
            r.filter (fun y ↦ decide (y = z ∨ y = x)) := by
        simp only [List.filter_append, hmid]
      exact not_alternatesIn_of_pair_infix (hfilt ▸ halt.2)
  · intro hxp
    rw [hxp]
    have hcnt : l.count p + r.count p = 1 := by
      simp only [List.count_append, List.count_cons, beq_self_eq_true, ↓reduceIte,
        List.count_nil] at hcp
      omega
    refine alternatesIn_sandwich hzl hzr hzp hcnt ?_
    simp [hzp.symm]

end FactorInsertion

end List

/-! ### 4. Graph Constructions Preserving `k`-Word-Representability -/

namespace SimpleGraph

section GraphConstructions

variable {V : Type*}

private lemma count_flatMap_dup [DecidableEq V] (u : List V) (v : V) :
    (u.flatMap fun x ↦ [x, x]).count v = 2 * u.count v := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.count_append, ih, List.count_cons]
    by_cases h : x = v
    · subst h; simp; omega
    · simp [h]

/-- Every edgeless graph `⊥` on a finite vertex type is `2`-word-representable. -/
theorem isKWordRepresentable_bot_two [Finite V] :
    (⊥ : SimpleGraph V).IsKWordRepresentable 2 := by
  classical
  obtain ⟨u, hu_nodup, hu_mem⟩ := Finite.exists_univ_list V
  let w : List V := u.flatMap fun x ↦ [x, x]
  refine ⟨by omega, w, ?_, ?_, ?_⟩
  · rw [List.isKUniform_iff_count]
    intro v
    rw [count_flatMap_dup, List.count_eq_one_of_mem hu_nodup (hu_mem v)]
  · intro v
    exact List.count_pos_iff.mp (by rw [count_flatMap_dup,
      List.count_eq_one_of_mem hu_nodup (hu_mem v)]; omega)
  · intro a b hab
    simp only [bot_adj, false_iff]
    intro halt
    rw [List.alternatesIn_iff_filter] at halt
    obtain ⟨l, r, hu_eq⟩ := List.mem_iff_append.mp (hu_mem a)
    have hw_eq : w = (l.flatMap fun x ↦ [x, x]) ++ [a, a] ++ (r.flatMap fun x ↦ [x, x]) := by
      simp [w, hu_eq, List.flatMap_append, List.append_assoc]
    let p : V → Bool := fun x ↦ decide (x = a ∨ x = b)
    have hfilt : w.filter p = (l.flatMap fun x ↦ [x, x]).filter p ++ [a, a] ++
        (r.flatMap fun x ↦ [x, x]).filter p := by
      rw [hw_eq]
      simp [List.filter_append, p]
    have hch : ([a, a] : List V).IsChain (· ≠ ·) :=
      (hfilt ▸ halt.2).infix ⟨(l.flatMap fun x ↦ [x, x]).filter p,
        (r.flatMap fun x ↦ [x, x]).filter p, by simp [List.append_assoc]⟩
    exact (List.isChain_cons_cons.mp hch).1 rfl

private lemma not_isChain_of_all_eq_of_two_le {α : Type*} {l : List α} {a : α}
    (hlen : 2 ≤ l.length) (hall : ∀ x ∈ l, x = a) : ¬ l.IsChain (· ≠ ·) := by
  match l, hlen with
  | x :: y :: rest, _ =>
    intro hch
    have hx : x = a := hall x List.mem_cons_self
    have hy : y = a := hall y (List.mem_cons_of_mem _ List.mem_cons_self)
    exact (List.isChain_cons_cons.mp hch).1 (hx.trans hy.symm)

private lemma not_alternatesIn_append_of_mem_left_count [DecidableEq V]
    {w₁ w₂ : List V} {a b : V} (ha : 2 ≤ w₁.count a) (hb : b ∉ w₁) :
    ¬ (w₁ ++ w₂).AlternatesIn a b := by
  intro halt
  rw [List.alternatesIn_iff_filter] at halt
  let p : V → Bool := fun x ↦ decide (x = a ∨ x = b)
  have hch₁ : (w₁.filter p).IsChain (· ≠ ·) := by
    have hch := halt.2
    rw [List.filter_append] at hch
    exact hch.infix ⟨[], w₂.filter p, by simp only [List.nil_append]; rfl⟩
  have hall : ∀ x ∈ w₁.filter p, x = a := by
    intro x hx
    have ⟨hxw, hpx⟩ := List.mem_filter.mp hx
    rcases of_decide_eq_true hpx with rfl | rfl
    · rfl
    · exact absurd hxw hb
  have hlen : 2 ≤ (w₁.filter p).length := by
    have hcnt : (w₁.filter p).count a = w₁.count a := by
      rw [List.count_filter]
      simp [p]
    have hle : (w₁.filter p).count a ≤ (w₁.filter p).length := List.count_le_length
    omega
  exact not_isChain_of_all_eq_of_two_le hlen hall hch₁

/-- **Partition / disjoint-union preservation**: if `S` has no edges to `Sᶜ` in `G` and both
`G.induce S` and `G.induce Sᶜ` are `k`-word-representable with `2 ≤ k`, then `G` is
`k`-word-representable. -/
theorem IsKWordRepresentable.of_partition {G : SimpleGraph V} (S : Set V)
    (hno : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) {k : ℕ} (hk : 2 ≤ k)
    (h1 : (G.induce S).IsKWordRepresentable k)
    (h2 : (G.induce Sᶜ).IsKWordRepresentable k) :
    G.IsKWordRepresentable k := by
  classical
  obtain ⟨_, w₁, hw₁_unif, hw₁_rep⟩ := h1
  obtain ⟨_, w₂, hw₂_unif, hw₂_rep⟩ := h2
  let u₁ : List V := w₁.map Subtype.val
  let u₂ : List V := w₂.map Subtype.val
  have hu₁_mem : ∀ x ∈ u₁, x ∈ S := by
    rintro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property
  have hu₂_mem : ∀ x ∈ u₂, x ∉ S := by
    rintro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property
  have hu₁_cnt : ∀ v (hv : v ∈ S), u₁.count v = k := fun v hv ↦ by
    have h1 := List.count_map_of_injective w₁ Subtype.val Subtype.val_injective ⟨v, hv⟩
    have h2 := List.isKUniform_iff_count.mp hw₁_unif ⟨v, hv⟩
    refine h1.trans (Eq.trans ?_ h2)
    simp only [List.count_eq_countP]
    exact List.countP_congr fun x _ ↦ by simp [Subtype.ext_iff]
  have hu₂_cnt : ∀ v (hv : v ∉ S), u₂.count v = k := fun v hv ↦ by
    have h1 := List.count_map_of_injective w₂ Subtype.val Subtype.val_injective ⟨v, hv⟩
    have h2 := List.isKUniform_iff_count.mp hw₂_unif ⟨v, hv⟩
    refine h1.trans (Eq.trans ?_ h2)
    simp only [List.count_eq_countP]
    exact List.countP_congr fun x _ ↦ by simp [Subtype.ext_iff]
  have hunif : (u₁ ++ u₂).IsKUniform k := by
    rw [List.isKUniform_iff_count]
    intro v
    rw [List.count_append]
    by_cases hv : v ∈ S
    · have h0 : u₂.count v = 0 := List.count_eq_zero.mpr fun hm ↦ hu₂_mem v hm hv
      rw [hu₁_cnt v hv, h0, Nat.add_zero]
    · have h0 : u₁.count v = 0 := List.count_eq_zero.mpr fun hm ↦ hv (hu₁_mem v hm)
      rw [h0, hu₂_cnt v hv, Nat.zero_add]
  refine ⟨by omega, u₁ ++ u₂, hunif, fun v ↦ ?_, fun a b hab ↦ ?_⟩
  · exact List.count_pos_iff.mp (by rw [List.isKUniform_iff_count.mp hunif v]; omega)
  · by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · have hf₂ : u₂.filter (fun x ↦ decide (x = a ∨ x = b)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp only [decide_eq_true_eq, not_or]
          exact ⟨fun h ↦ hu₂_mem x hx (h ▸ ha), fun h ↦ hu₂_mem x hx (h ▸ hb)⟩
        have halt_iff : (u₁ ++ u₂).AlternatesIn a b ↔ u₁.AlternatesIn a b := by
          simp only [List.alternatesIn_iff_filter, List.filter_append, hf₂, List.append_nil]
        rw [halt_iff]
        have hmap := List.alternatesIn_map_iff_of_injective Subtype.val_injective
          (⟨a, ha⟩ : S) ⟨b, hb⟩ w₁
        have hne_sub : (⟨a, ha⟩ : S) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
        exact (hw₁_rep.2 ⟨a, ha⟩ ⟨b, hb⟩ hne_sub).trans hmap.symm
      · refine iff_of_false (hno a ha b hb) ?_
        exact not_alternatesIn_append_of_mem_left_count (by rw [hu₁_cnt a ha]; exact hk)
          (fun hm ↦ hb (hu₁_mem b hm))
    · by_cases hb : b ∈ S
      · refine iff_of_false (fun h ↦ hno b hb a ha h.symm) ?_
        rw [List.alternatesIn_comm]
        exact not_alternatesIn_append_of_mem_left_count (by rw [hu₁_cnt b hb]; exact hk)
          (fun hm ↦ ha (hu₁_mem a hm))
      · have hf₁ : u₁.filter (fun x ↦ decide (x = a ∨ x = b)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp only [decide_eq_true_eq, not_or]
          exact ⟨fun h ↦ ha (h ▸ hu₁_mem x hx), fun h ↦ hb (h ▸ hu₁_mem x hx)⟩
        have halt_iff : (u₁ ++ u₂).AlternatesIn a b ↔ u₂.AlternatesIn a b := by
          simp only [List.alternatesIn_iff_filter, List.filter_append, hf₁, List.nil_append]
        rw [halt_iff]
        have hmap := List.alternatesIn_map_iff_of_injective Subtype.val_injective
          (⟨a, ha⟩ : (Sᶜ : Set V)) ⟨b, hb⟩ w₂
        have hne_sub : (⟨a, ha⟩ : (Sᶜ : Set V)) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
        exact (hw₂_rep.2 ⟨a, ha⟩ ⟨b, hb⟩ hne_sub).trans hmap.symm

/-- Representation-number upper bound for a vertex partition with no cross-edges. -/
theorem repNumENat_le_max_of_partition {G : SimpleGraph V} (S : Set V)
    (hno : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) :
    G.repNumENat ≤ max 2 (max (G.induce S).repNumENat (G.induce Sᶜ).repNumENat) := by
  set m : ℕ∞ := max 2 (max (G.induce S).repNumENat (G.induce Sᶜ).repNumENat)
  by_cases hm : m = ⊤
  · rw [hm]; exact le_top
  · set k : ℕ := m.toNat
    have hkm : (k : ℕ∞) = m := ENat.natCast_toNat hm
    have hk2 : 2 ≤ k := by
      have h : (2 : ℕ∞) ≤ (k : ℕ∞) := hkm.symm ▸ le_max_left 2 _
      exact_mod_cast h
    have h1 : (G.induce S).IsKWordRepresentable k := by
      rw [← repNumENat_le_iff, hkm]
      exact (le_max_left _ _).trans (le_max_right 2 _)
    have h2 : (G.induce Sᶜ).IsKWordRepresentable k := by
      rw [← repNumENat_le_iff, hkm]
      exact (le_max_right _ _).trans (le_max_right 2 _)
    rw [← hkm, repNumENat_le_iff]
    exact IsKWordRepresentable.of_partition S hno hk2 h1 h2

/-- The **true-twin duplication** of a simple graph `G`: vertex set `Fin 2 × V`, where distinct
pairs `(i, u)` and `(j, v)` are adjacent if and only if `u = v` or `G.Adj u v`. -/
def trueTwinProd (G : SimpleGraph V) : SimpleGraph (Fin 2 × V) where
  Adj p q := p ≠ q ∧ (p.2 = q.2 ∨ G.Adj p.2 q.2)
  symm.symm _ _ h :=
    ⟨h.1.symm, h.2.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm)⟩
  loopless.irrefl _ h := h.1 rfl

/-- Adjacency characterization for `SimpleGraph.trueTwinProd`. -/
@[simp, grind =]
theorem trueTwinProd_adj (G : SimpleGraph V) (p q : Fin 2 × V) :
    G.trueTwinProd.Adj p q ↔ p ≠ q ∧ (p.2 = q.2 ∨ G.Adj p.2 q.2) :=
  Iff.rfl

private lemma count_flatMap_twin [DecidableEq V] (w : List V) (p : Fin 2 × V) :
    (w.flatMap fun v ↦ ([(0, v), (1, v)] : List (Fin 2 × V))).count p = w.count p.2 := by
  induction w with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons, List.count_append, ih, List.count_cons]
    rcases p with ⟨i, u⟩
    fin_cases i
    · by_cases h : v = u
      · subst h; simp; omega
      · simp [h]
    · by_cases h : v = u
      · subst h; simp; omega
      · simp [h]

private lemma filter_flatMap_twin_same [DecidableEq V] (w : List V) {p q : Fin 2 × V}
    (hpq : p ≠ q) (h2 : p.2 = q.2) :
    (w.flatMap fun v ↦ ([(0, v), (1, v)] : List (Fin 2 × V))).filter
      (fun x ↦ decide (x = p ∨ x = q)) =
      (List.replicate (w.count p.2) ([(0, p.2), (1, p.2)] : List (Fin 2 × V))).flatten := by
  rcases p with ⟨i, u⟩
  rcases q with ⟨j, u'⟩
  dsimp only at h2
  subst h2
  have hij : i ≠ j := fun h ↦ hpq (by subst h; rfl)
  induction w with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.count_cons]
    by_cases hvu : v = u
    · subst hvu
      have hpair : ([(0, v), (1, v)] : List (Fin 2 × V)).filter
          (fun x ↦ decide (x = (i, v) ∨ x = (j, v))) = [(0, v), (1, v)] := by
        fin_cases i <;> fin_cases j <;> simp_all
      rw [hpair]
      simp [List.replicate_succ]
    · have hpair : ([(0, v), (1, v)] : List (Fin 2 × V)).filter
          (fun x ↦ decide (x = (i, u) ∨ x = (j, u))) = [] := by
        simp [hvu]
      rw [hpair]
      simp [hvu]

private lemma isChain_flatten_replicate_pair_ne {α : Type*} {a b : α} (hab : a ≠ b) :
    ∀ n : ℕ, ((List.replicate n [a, b]).flatten).IsChain (· ≠ ·)
  | 0 => .nil
  | 1 => by simp [hab]
  | n + 2 => by
    have ih := isChain_flatten_replicate_pair_ne hab (n + 1)
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
    exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_cons_cons.mpr ⟨hab.symm, ih⟩⟩

private lemma filter_flatMap_twin_ne [DecidableEq V] (w : List V) {p q : Fin 2 × V}
    (h2 : p.2 ≠ q.2) :
    (w.flatMap fun v ↦ ([(0, v), (1, v)] : List (Fin 2 × V))).filter
      (fun x ↦ decide (x = p ∨ x = q)) =
      (w.filter fun v ↦ decide (v = p.2 ∨ v = q.2)).map (fun v ↦ if v = p.2 then p else q) := by
  rcases p with ⟨i, u⟩
  rcases q with ⟨j, u'⟩
  dsimp only at h2
  induction w with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons, List.filter_append, ih]
    by_cases hvu : v = u
    · subst hvu
      have hpair : ([(0, v), (1, v)] : List (Fin 2 × V)).filter
          (fun x ↦ decide (x = (i, v) ∨ x = (j, u'))) = [(i, v)] := by
        fin_cases i <;> simp [h2]
      rw [hpair, List.filter_cons]
      simp
    · by_cases hvu' : v = u'
      · subst hvu'
        have hpair : ([(0, v), (1, v)] : List (Fin 2 × V)).filter
            (fun x ↦ decide (x = (i, u) ∨ x = (j, v))) = [(j, v)] := by
          fin_cases j <;> simp [hvu]
        rw [hpair, List.filter_cons]
        simp [hvu]
      · have hpair : ([(0, v), (1, v)] : List (Fin 2 × V)).filter
            (fun x ↦ decide (x = (i, u) ∨ x = (j, u'))) = [] := by
          simp [hvu, hvu']
        rw [hpair, List.filter_cons]
        simp [hvu, hvu']

/-- **True-twin duplication preserves `k`-word-representability**: if `G` is `k`-word-representable,
then its true-twin duplication `G.trueTwinProd` is also `k`-word-representable. -/
theorem IsKWordRepresentable.of_trueTwin_prod {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsKWordRepresentable k) : G.trueTwinProd.IsKWordRepresentable k := by
  classical
  obtain ⟨hk, w, hunif, hrep⟩ := hG
  let w' : List (Fin 2 × V) := w.flatMap fun v ↦ [(0, v), (1, v)]
  have hw'_unif : w'.IsKUniform k := by
    rw [List.isKUniform_iff_count] at hunif ⊢
    intro p
    rw [count_flatMap_twin, hunif p.2]
  refine ⟨hk, w', hw'_unif, fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · exact List.count_pos_iff.mp (by rw [List.isKUniform_iff_count.mp hw'_unif p]; omega)
  · rw [trueTwinProd_adj]
    by_cases h2 : p.2 = q.2
    · refine iff_of_true ⟨hpq, Or.inl h2⟩ ?_
      rw [List.alternatesIn_iff_filter, filter_flatMap_twin_same w hpq h2]
      have hcnt : w.count p.2 = k := List.isKUniform_iff_count.mp hunif p.2
      rw [hcnt]
      have h01 : ((0 : Fin 2), p.2) ≠ ((1 : Fin 2), p.2) := by simp
      refine ⟨?_, isChain_flatten_replicate_pair_ne h01 k⟩
      have hlen : ((List.replicate k ([(0, p.2), (1, p.2)] : List (Fin 2 × V))).flatten).length =
          2 * k := by
        simp [Nat.mul_comm]
      omega
    · simp only [h2, false_or]
      rw [and_iff_right hpq, hrep.2 p.2 q.2 h2, List.alternatesIn_iff_filter,
        List.alternatesIn_iff_filter, filter_flatMap_twin_ne w h2, List.length_map]
      refine and_congr_right fun _ ↦ ?_
      set l := w.filter fun v ↦ decide (v = p.2 ∨ v = q.2)
      set g : V → Fin 2 × V := fun v ↦ if v = p.2 then p else q
      have hmem : ∀ x ∈ l, x = p.2 ∨ x = q.2 := fun x hx ↦
        of_decide_eq_true (List.mem_filter.mp hx).2
      have hch_iff : ∀ u : List V, (∀ x ∈ u, x = p.2 ∨ x = q.2) →
          ((u.map g).IsChain (· ≠ ·) ↔ u.IsChain (· ≠ ·)) := by
        intro u hu
        induction u using List.twoStepInduction with
        | nil => simp
        | singleton x => simp
        | cons_cons x y xs _ ih =>
          have hx := hu x List.mem_cons_self
          have hy := hu y (List.mem_cons_of_mem _ List.mem_cons_self)
          have hih := ih y (fun z hz ↦ hu z (List.mem_cons_of_mem _ hz))
          simp only [List.map_cons, List.isChain_cons_cons] at hih ⊢
          refine and_congr ?_ hih
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [g, h2, Ne.symm h2, hpq, hpq.symm]
      exact (hch_iff l hmem).symm

/-- Every path graph `pathGraph n` is `2`-word-representable. -/
theorem isKWordRepresentable_pathGraph_two (n : ℕ) :
    (pathGraph n).IsKWordRepresentable 2 := by
  induction n with
  | zero =>
    refine ⟨by omega, [], ?_, fun v ↦ Fin.elim0 v, fun a ↦ Fin.elim0 a⟩
    rw [List.isKUniform_iff_count]
    intro v
    exact Fin.elim0 v
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨by omega, [0, 0], ?_, fun v ↦ by fin_cases v; simp, fun a b hab ↦ ?_⟩
      · rw [List.isKUniform_iff_count]
        intro v
        fin_cases v
        decide
      · fin_cases a; fin_cases b; exact absurd rfl hab
    | succ k =>
      obtain ⟨_, w, hw_unif, hw_rep⟩ := ih
      let w₀ : List (Fin (k + 2)) := w.map Fin.castSucc
      let p : Fin (k + 2) := Fin.castSucc ⟨k, Nat.lt_succ_self k⟩
      let z : Fin (k + 2) := Fin.last (k + 1)
      have hz_not : z ∉ w₀ := by
        intro hm
        obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
        exact Fin.castSucc_ne_last i hi
      have hw₀_cnt : ∀ i : Fin (k + 1), w₀.count (Fin.castSucc i) = 2 := fun i ↦ by
        rw [List.count_map_of_injective w Fin.castSucc (Fin.castSucc_injective _) i]
        exact List.isKUniform_iff_count.mp hw_unif i
      have hp_mem : p ∈ w₀ := List.count_pos_iff.mp (by rw [hw₀_cnt ⟨k, Nat.lt_succ_self k⟩]; omega)
      obtain ⟨l, r, hw₀_eq⟩ := List.mem_iff_append.mp hp_mem
      let w' : List (Fin (k + 2)) := l ++ [z, p, z] ++ r
      have hw₀_eq' : w₀ = l ++ [p] ++ r := by simpa [List.append_assoc] using hw₀_eq
      have hz_not' : z ∉ l ++ [p] ++ r := hw₀_eq' ▸ hz_not
      have hcp : (l ++ [p] ++ r).count p = 2 := hw₀_eq' ▸ hw₀_cnt ⟨k, Nat.lt_succ_self k⟩
      have hw'_unif : w'.IsKUniform 2 := by
        rw [List.isKUniform_iff_count]
        intro v
        refine Fin.lastCases ?_ ?_ v
        · exact List.count_insert_single_self hz_not'
        · intro i
          rw [List.count_insert_single_ne l r (Fin.castSucc_ne_last i), ← hw₀_eq']
          exact hw₀_cnt i
      refine ⟨by omega, w', hw'_unif, fun v ↦ ?_, fun a b hab ↦ ?_⟩
      · exact List.count_pos_iff.mp (by rw [List.isKUniform_iff_count.mp hw'_unif v]; omega)
      · revert hab
        refine Fin.lastCases ?_ ?_ a
        · refine Fin.lastCases ?_ ?_ b
          · intro hab; exact absurd rfl hab
          · intro j _
            have halt := List.alternatesIn_insert_single (x := Fin.castSucc j) hz_not' hcp
            change (pathGraph (k + 2)).Adj z (Fin.castSucc j) ↔ w'.AlternatesIn z (Fin.castSucc j)
            rw [halt, pathGraph_adj]
            simp only [z, p, Fin.val_last, Fin.val_castSucc, Fin.ext_iff]
            have hj : j.val < k + 1 := j.isLt
            omega
        · intro i
          refine Fin.lastCases ?_ ?_ b
          · intro _
            have halt := List.alternatesIn_insert_single (x := Fin.castSucc i) hz_not' hcp
            change (pathGraph (k + 2)).Adj (Fin.castSucc i) z ↔ w'.AlternatesIn (Fin.castSucc i) z
            rw [List.alternatesIn_comm, halt, pathGraph_adj]
            simp only [z, p, Fin.val_last, Fin.val_castSucc, Fin.ext_iff]
            have hi : i.val < k + 1 := i.isLt
            omega
          · intro j hab
            have hij : i ≠ j := fun h ↦ hab (congrArg Fin.castSucc h)
            have halt := List.alternatesIn_insert_single_of_ne l r
              (p := p) (z := z) (Fin.castSucc_ne_last i) (Fin.castSucc_ne_last j)
            change (pathGraph (k + 2)).Adj (Fin.castSucc i) (Fin.castSucc j) ↔
              w'.AlternatesIn (Fin.castSucc i) (Fin.castSucc j)
            rw [halt, ← hw₀_eq',
              List.alternatesIn_map_iff_of_injective (Fin.castSucc_injective _) i j w,
              ← hw_rep.2 i j hij, pathGraph_adj, pathGraph_adj]
            simp

end GraphConstructions

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- The path graph `pathGraph 3` has extended-natural representation number `2`. -/
theorem repNumENat_pathGraph_three : (pathGraph 3).repNumENat = 2 :=
  repNumENat_eq_two_of_isKWordRepresentable_two (isKWordRepresentable_pathGraph_two 3)
    (by decide : (0 : Fin 3) ≠ 2) (by simp [pathGraph_adj])

/-- The open neighborhood of vertex `0` in `⊤ : SimpleGraph (Fin 3)` induces a comparability
graph. -/
theorem isComparabilityGraph_neighborSet_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).induce
      ((⊤ : SimpleGraph (Fin 3)).neighborSet 0)).IsComparabilityGraph :=
  (isWordRepresentable_top (V := Fin 3)).isComparabilityGraph_neighborSet 0

end Witnesses

end SimpleGraph
