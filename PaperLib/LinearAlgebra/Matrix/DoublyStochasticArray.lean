module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Data.Matrix.SupportGraph

import Mathlib.Tactic.Positivity

/-!
# Doubly Stochastic Rectangular Arrays, Support Graphs, and Extremal Characterizations

This module develops rectangular doubly stochastic arrays with uniform marginals, their bipartite
support graphs, permutation equivalence, extremal characterizations, and the general support-size
lower bound:

1. **Bipartite relation graphs (`SimpleGraph.bipartiteOfRel`)**:
   the simple graph on `α ⊕ β` induced by `r : α → β → Prop`, its bipartiteness, edge-set
   cardinality in terms of `{p : α × β | r p.1 p.2}.ncard`, and the equivalence between
   acyclicity (`IsAcyclic`) and absence of alternating bipartite cycles of length `2 * s`
   (`2 ≤ s`).
2. **Rectangular doubly stochastic arrays and support (`Matrix.doublyStochasticArray`,
   `Matrix.entrySupport`, `Matrix.supportGraph`, `Matrix.PermEquiv`)**:
   nonnegative `α × β` matrices with column sums `|α|` and row sums `|β|`, convexity,
   transpose and reindexing invariance, scaling bridge to Mathlib's `Matrix.doublyStochastic`,
   entry support and its bridge to `TauCeti`'s `Matrix.supportGraph`, and row-column permutation
   equivalence `Matrix.PermEquiv`.
3. **Extremal characterizations over `ℝ`**:
   equivalences between extremality in `Matrix.doublyStochasticArray ℝ α β`, acyclicity of the
   support graph, uniqueness of the array with a given support, and minimality of the support
   under inclusion; integrality as multiples of `gcd |α| |β|`; and classification of extremal
   `n × (k * n)` arrays up to `Matrix.PermEquiv`.
4. **General support lower bound**:
   for any matrix over a characteristic-zero semiring with uniform column sums `|α|` and row sums
   `|β|` (without nonnegativity), at least `|α| + |β| - gcd |α| |β|` entries are nonzero.
5. **Concrete witnesses on `Fin 3 × Fin 4` and `Fin 2 × Fin 2`**:
   two non-permutation-equivalent extremal `3 × 4` arrays of minimal support size `6`, and the
   non-extremal all-ones `2 × 2` array.

## Main declarations

- `SimpleGraph.bipartiteOfRel`, `SimpleGraph.bipartiteOfRel_adj`,
  `SimpleGraph.bipartiteOfRel_adj_inl_inr`, `SimpleGraph.bipartiteOfRel_adj_inr_inl`,
  `SimpleGraph.bipartiteOfRel_adj_inl_inl`, `SimpleGraph.bipartiteOfRel_adj_inr_inr`,
  `SimpleGraph.isBipartiteWith_bipartiteOfRel`, `SimpleGraph.ncard_edgeSet_bipartiteOfRel`,
  `SimpleGraph.isAcyclic_bipartiteOfRel_iff_no_cycle`
- `Matrix.doublyStochasticArray`, `Matrix.convex_doublyStochasticArray`,
  `Matrix.transpose_mem_doublyStochasticArray_iff`,
  `Matrix.reindex_mem_doublyStochasticArray_iff`, `Matrix.mem_doublyStochasticArray_same_iff`
- `Matrix.entrySupport`, `Matrix.supportGraph_eq_bipartiteOfRel`,
  `Matrix.ncard_edgeSet_supportGraph`, `Matrix.PermEquiv`, `Matrix.permEquiv_equivalence`
- `Matrix.mem_extremePoints_doublyStochasticArray_iff_isAcyclic`,
  `Matrix.mem_extremePoints_doublyStochasticArray_iff_unique_support`,
  `Matrix.mem_extremePoints_doublyStochasticArray_iff_minimal_support`,
  `Matrix.exists_nat_mul_gcd_eq_of_mem_extremePoints_doublyStochasticArray`,
  `Matrix.blockDiagDoublyStochastic`,
  `Matrix.permEquiv_blockDiag_of_mem_extremePoints_doublyStochasticArray_mul`,
  `Matrix.mem_extremePoints_doublyStochasticArray_iff_ncard_entrySupport_eq_of_mul`
- `Matrix.card_add_card_sub_gcd_le_ncard_entrySupport`
- `Matrix.fin34ExtremalLeft`, `Matrix.fin34ExtremalRight`, `Matrix.fin22AllOnes`,
  `Matrix.fin34Extremal_witnesses`, `Matrix.fin22AllOnes_not_mem_extremePoints`

## References

* Maria Loukaki, *Doubly stochastic arrays with small support*, arXiv:2202.00639 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section BipartiteOfRel

variable {α β : Type*}

/-- The bipartite simple graph on `α ⊕ β` induced by a relation `r : α → β → Prop`,
joining `Sum.inl i` and `Sum.inr j` if and only if `r i j`. -/
def bipartiteOfRel (r : α → β → Prop) : SimpleGraph (α ⊕ β) where
  Adj
    | .inl i, .inr j => r i j
    | .inr j, .inl i => r i j
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

/-- Definitional characterization of adjacency in `SimpleGraph.bipartiteOfRel r`. -/
lemma bipartiteOfRel_adj (r : α → β → Prop) (x y : α ⊕ β) :
    (bipartiteOfRel r).Adj x y ↔
      (∃ i j, x = .inl i ∧ y = .inr j ∧ r i j) ∨
        (∃ i j, x = .inr j ∧ y = .inl i ∧ r i j) := by
  cases x <;> cases y <;> simp [bipartiteOfRel]

@[simp, grind =]
theorem bipartiteOfRel_adj_inl_inr (r : α → β → Prop) (i : α) (j : β) :
    (bipartiteOfRel r).Adj (.inl i) (.inr j) ↔ r i j := Iff.rfl

@[simp, grind =]
theorem bipartiteOfRel_adj_inr_inl (r : α → β → Prop) (j : β) (i : α) :
    (bipartiteOfRel r).Adj (.inr j) (.inl i) ↔ r i j := Iff.rfl

@[simp, grind =]
theorem bipartiteOfRel_adj_inl_inl (r : α → β → Prop) (i i' : α) :
    (bipartiteOfRel r).Adj (.inl i) (.inl i') ↔ False := Iff.rfl

@[simp, grind =]
theorem bipartiteOfRel_adj_inr_inr (r : α → β → Prop) (j j' : β) :
    (bipartiteOfRel r).Adj (.inr j) (.inr j') ↔ False := Iff.rfl

/-- `SimpleGraph.bipartiteOfRel r` is bipartite with respect to `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_bipartiteOfRel (r : α → β → Prop) :
    (bipartiteOfRel r).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint :=
    Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ Sum.inl_ne_inr (hi.trans hj.symm)
  mem_of_adj := by
    rintro (i | j) (i' | j') h
    · exact h.elim
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · exact h.elim

/-- `SimpleGraph.bipartiteOfRel r` is bipartite (`Colorable 2`). -/
theorem isBipartite_bipartiteOfRel (r : α → β → Prop) : (bipartiteOfRel r).IsBipartite :=
  (isBipartiteWith_bipartiteOfRel r).isBipartite

/-- The number of edges of `SimpleGraph.bipartiteOfRel r` equals the cardinality of the relation
set `{p : α × β | r p.1 p.2}`. -/
theorem ncard_edgeSet_bipartiteOfRel (r : α → β → Prop) :
    (bipartiteOfRel r).edgeSet.ncard = {p : α × β | r p.1 p.2}.ncard := by
  have himg :
      (bipartiteOfRel r).edgeSet =
        (fun p : α × β ↦ s(Sum.inl p.1, Sum.inr p.2)) '' {p : α × β | r p.1 p.2} := by
    ext e
    induction e with | mk x y =>
      cases x <;> cases y
      · simp
      · refine ⟨fun h ↦ ⟨(_, _), h, rfl⟩, ?_⟩
        rintro ⟨⟨i, j⟩, hij, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · rw [← Sum.inl.inj h1, ← Sum.inr.inj h2]; exact hij
        · exact (Sum.inl_ne_inr h1).elim
      · refine ⟨fun h ↦ ⟨(_, _), h, Sym2.eq_swap⟩, ?_⟩
        rintro ⟨⟨i, j⟩, hij, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact (Sum.inl_ne_inr h1).elim
        · rw [← Sum.inl.inj h1, ← Sum.inr.inj h2]; exact hij
      · simp
  have hinj : Function.Injective (fun p : α × β ↦ s(Sum.inl p.1, Sum.inr p.2)) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact (Sum.inl_ne_inr h1).elim
  rw [himg, Set.ncard_image_of_injective _ hinj]

private def finPredMod {s : ℕ} (k : Fin s) : Fin s :=
  ⟨(k.val + (s - 1)) % s, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

private lemma finPredMod_add_one {s : ℕ} (hs : 2 ≤ s) (k : Fin s) :
    finPredMod k + ⟨1, by omega⟩ = k := by
  ext
  change ((k.val + (s - 1)) % s + 1) % s = k.val
  rw [Nat.mod_add_mod, show k.val + (s - 1) + 1 = k.val + s by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt k.isLt]

private lemma bipartiteOfRel_walk_getVert_parity {r : α → β → Prop} :
    ∀ {u v : α ⊕ β} (p : (bipartiteOfRel r).Walk u v) (m : ℕ),
      m ≤ p.length → (p.getVert m).isLeft = (u.isLeft != decide (m % 2 = 1))
  | _, _, .nil, 0, _ => by simp
  | u, _, .cons _ _, 0, _ => by cases u <;> rfl
  | u, _, @Walk.cons _ _ _ w _ hadj q, m + 1, hm => by
    have ih := bipartiteOfRel_walk_getVert_parity q m (Nat.le_of_succ_le_succ hm)
    change (q.getVert m).isLeft = (u.isLeft != decide ((m + 1) % 2 = 1))
    rw [ih]
    have hflip : w.isLeft = !u.isLeft := by cases u <;> cases w <;> simp at hadj ⊢
    rw [hflip]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩ <;> simp [Nat.add_mod]

private lemma exists_cycle_inl_of_not_isAcyclic {r : α → β → Prop}
    (h : ¬ (bipartiteOfRel r).IsAcyclic) :
    ∃ (a : α) (c : (bipartiteOfRel r).Walk (.inl a) (.inl a)), c.IsCycle := by
  classical
  rw [not_isAcyclic_iff_exists_isCycle] at h
  obtain ⟨v, c, hc⟩ := h
  cases v with
  | inl a => exact ⟨a, c, hc⟩
  | inr b =>
    have hnot : ¬ c.Nil := hc.not_nil
    have hadj := c.adj_snd hnot
    cases hc2 : c.snd with
    | inl a =>
      have hmem_tail : Sum.inl a ∈ c.support.tail := by
        rw [← hc2]; exact c.snd_mem_tail_support hnot
      have hmem : Sum.inl a ∈ c.support := List.mem_of_mem_tail hmem_tail
      exact ⟨a, c.rotate (.inl a) hmem, hc.rotate hmem⟩
    | inr b' =>
      rw [hc2] at hadj; exact absurd hadj (by simp)

private def alternatingCycleWalk {r : α → β → Prop} {s : ℕ} (hs : 2 ≤ s)
    (rows : Fin s → α) (cols : Fin s → β)
    (hr : ∀ k : Fin s, r (rows k) (cols k) ∧ r (rows (k + ⟨1, by omega⟩)) (cols k)) :
    ∀ d : ℕ, d ≤ s →
      (bipartiteOfRel r).Walk (.inl (rows ⟨(s - d) % s, Nat.mod_lt _ (by omega)⟩))
        (.inl (rows ⟨0, by omega⟩))
  | 0, _ => Walk.nil.copy (by simp) rfl
  | d + 1, hd =>
    let k : Fin s := ⟨s - (d + 1), by omega⟩
    have hnext : k + ⟨1, by omega⟩ = ⟨(s - d) % s, Nat.mod_lt _ (by omega)⟩ := by
      ext; simp [Fin.val_add, k, show s - (d + 1) + 1 = s - d by omega]
    have hadj1 : (bipartiteOfRel r).Adj (.inl (rows k)) (.inr (cols k)) :=
      (bipartiteOfRel_adj_inl_inr r _ _).mpr (hr k).1
    have hadj2 :
        (bipartiteOfRel r).Adj (.inr (cols k))
          (.inl (rows ⟨(s - d) % s, Nat.mod_lt _ (by omega)⟩)) :=
      (bipartiteOfRel_adj_inr_inl r _ _).mpr (by simpa [hnext] using (hr k).2)
    (Walk.cons hadj1 (Walk.cons hadj2 (alternatingCycleWalk hs rows cols hr d (by omega)))).copy
      (by simp [k, Nat.mod_eq_of_lt (by omega : s - (d + 1) < s)]) rfl

private lemma alternatingCycleWalk_support_tail {r : α → β → Prop} {s : ℕ} (hs : 2 ≤ s)
    (rows : Fin s → α) (cols : Fin s → β)
    (hr : ∀ k : Fin s, r (rows k) (cols k) ∧ r (rows (k + ⟨1, by omega⟩)) (cols k)) :
    ∀ (d : ℕ) (hd : d ≤ s),
      (alternatingCycleWalk hs rows cols hr d hd).support.tail =
        (List.finRange d).flatMap fun i ↦
          let k : Fin s := ⟨s - d + i.val, by omega⟩
          [Sum.inr (cols k), Sum.inl (rows (k + ⟨1, by omega⟩))]
  | 0, _ => by simp [alternatingCycleWalk]
  | d + 1, hd => by
    have ih := alternatingCycleWalk_support_tail hs rows cols hr d (by omega)
    let k0 : Fin s := ⟨s - (d + 1), by omega⟩
    have hnext : k0 + ⟨1, by omega⟩ = ⟨(s - d) % s, Nat.mod_lt _ (by omega)⟩ := by
      ext; simp [Fin.val_add, k0, show s - (d + 1) + 1 = s - d by omega]
    have hstep :
        (alternatingCycleWalk hs rows cols hr (d + 1) hd).support.tail =
          Sum.inr (cols k0) ::
            (alternatingCycleWalk hs rows cols hr d (by omega)).support := by
      dsimp only [alternatingCycleWalk]
      rw [Walk.support_copy, Walk.support_cons, List.tail_cons, Walk.support_cons]
    rw [hstep, ← (alternatingCycleWalk hs rows cols hr d (by omega)).cons_tail_support]
    change Sum.inr (cols k0) ::
        Sum.inl (rows ⟨(s - d) % s, Nat.mod_lt _ (by omega)⟩) ::
          (alternatingCycleWalk hs rows cols hr d (by omega)).support.tail = _
    rw [ih, ← hnext, List.finRange_succ, List.flatMap_cons]
    simp only [Fin.val_zero, add_zero, k0, List.cons_append, List.nil_append, List.cons.injEq,
      true_and]
    rw [List.flatMap_map]
    refine List.flatMap_congr fun i _ ↦ ?_
    simp [show s - (d + 1) + (i.val + 1) = s - d + i.val by omega]

/-- A bipartite relation graph `SimpleGraph.bipartiteOfRel r` is acyclic if and only if it
contains no alternating cycle `(rows k, cols k)` and `(rows (k + 1), cols k)` of length `2 * s`
with `2 ≤ s` and injective row and column sequences. -/
theorem isAcyclic_bipartiteOfRel_iff_no_cycle (r : α → β → Prop) :
    (bipartiteOfRel r).IsAcyclic ↔
      ¬ ∃ (s : ℕ) (hs : 2 ≤ s) (rows : Fin s → α) (cols : Fin s → β),
        Function.Injective rows ∧ Function.Injective cols ∧
          ∀ k : Fin s, r (rows k) (cols k) ∧ r (rows (k + ⟨1, by omega⟩)) (cols k) := by
  classical
  constructor
  · rintro hacyc ⟨s, hs, rows, cols, hrows, hcols, hr⟩
    have h0 : (⟨(s - s) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨0, by omega⟩ :=
      Fin.ext (by simp)
    let w := (alternatingCycleWalk hs rows cols hr s le_rfl).copy
      (congrArg (fun k ↦ Sum.inl (rows k)) h0) rfl
    have htail_eq :
        w.support.tail =
          (List.finRange s).flatMap fun i ↦
            [Sum.inr (cols i), Sum.inl (rows (i + ⟨1, by omega⟩))] := by
      simpa [w, Walk.support_copy, Nat.sub_self] using
        alternatingCycleWalk_support_tail hs rows cols hr s le_rfl
    have hnodup_tail : w.support.tail.Nodup := by
      rw [htail_eq, List.nodup_flatMap]
      refine ⟨fun i _ ↦ by simp, ?_⟩
      refine (List.nodup_finRange s).pairwise_of_forall_ne fun i _ j _ hij x hi hj ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with hjeq | hjeq
      · exact hij (hcols (Sum.inr.inj hjeq))
      · exact Sum.inr_ne_inl hjeq
      · exact Sum.inl_ne_inr hjeq
      · have heq := hrows (Sum.inl.inj hjeq)
        exact hij (by
          simpa [add_assoc, finPredMod_add_one hs] using
            congrArg (· + finPredMod ⟨0, by omega⟩) heq)
    have hne_nil : w ≠ .nil := fun hnil ↦ by
      have hlen := congrArg List.length htail_eq
      simp [hnil] at hlen; omega
    have hnot_nil : ¬ w.Nil := fun h ↦ hne_nil h.eq_nil
    have htail_supp : w.tail.support = w.support.tail := by
      simpa [Walk.support_cons] using
        congrArg (List.tail ∘ Walk.support) (w.cons_tail_eq hnot_nil)
    have hpath_tail : w.tail.IsPath := by rw [Walk.isPath_def, htail_supp]; exact hnodup_tail
    have htrail : w.IsTrail := by
      rw [← w.cons_tail_eq hnot_nil, Walk.isTrail_cons]
      refine ⟨hpath_tail.isTrail, fun hmem ↦ ?_⟩
      have htail_len := hpath_tail.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ hmem)
      have hsup_len : w.support.tail.length = 2 := by
        rw [← htail_supp, Walk.length_support, htail_len]
      have hlen_tail : w.support.tail.length = 2 * s := by
        rw [htail_eq, List.length_flatMap]; simp [mul_comm]
      omega
    exact hacyc w ⟨⟨htrail, hne_nil⟩, hnodup_tail⟩
  · intro hno
    by_contra hnot
    obtain ⟨a₀, c, hc⟩ := exists_cycle_inl_of_not_isAcyclic hnot
    have h3 : 3 ≤ c.length := hc.three_le_length
    have heven : c.length % 2 = 0 := by
      have hpar := bipartiteOfRel_walk_getVert_parity c c.length le_rfl
      simp only [Walk.getVert_length, Sum.isLeft_inl, Bool.true_bne] at hpar
      by_cases hmod : c.length % 2 = 1
      · simp [hmod] at hpar
      · omega
    obtain ⟨s, hs_eq⟩ : ∃ s, c.length = 2 * s := ⟨c.length / 2, by omega⟩
    have hs : 2 ≤ s := by omega
    have hleft : ∀ k : Fin s, (c.getVert (2 * k.val)).isLeft = true := fun k ↦ by
      simpa [Nat.mul_mod_right] using bipartiteOfRel_walk_getVert_parity c (2 * k.val) (by omega)
    have hright : ∀ k : Fin s, (c.getVert (2 * k.val + 1)).isRight = true := fun k ↦ by
      have hpar := bipartiteOfRel_walk_getVert_parity c (2 * k.val + 1) (by omega)
      rw [show (2 * k.val + 1) % 2 = 1 by omega] at hpar
      cases hget : c.getVert (2 * k.val + 1) <;> simp_all
    let rows : Fin s → α := fun k ↦ (c.getVert (2 * k.val)).getLeft (hleft k)
    let cols : Fin s → β := fun k ↦ (c.getVert (2 * k.val + 1)).getRight (hright k)
    have hrows_eq : ∀ k : Fin s, c.getVert (2 * k.val) = .inl (rows k) := fun k ↦
      (Sum.inl_getLeft _ _).symm
    have hcols_eq : ∀ k : Fin s, c.getVert (2 * k.val + 1) = .inr (cols k) := fun k ↦
      (Sum.inr_getRight _ _).symm
    have hdrop : c.support.dropLast.Nodup := hc.nodup_dropLast_support
    have hgetVert_inj : ∀ {m₁ m₂ : ℕ}, m₁ < c.length → m₂ < c.length →
        c.getVert m₁ = c.getVert m₂ → m₁ = m₂ := by
      intro m₁ m₂ hm₁ hm₂ heq
      have hlt1 : m₁ < c.support.dropLast.length := by simp [Walk.length_support]; omega
      have hlt2 : m₂ < c.support.dropLast.length := by simp [Walk.length_support]; omega
      have hget1 : c.support.dropLast[m₁]'hlt1 = c.getVert m₁ := by
        rw [List.getElem_dropLast, Walk.getVert_eq_support_getElem _ (by omega)]
      have hget2 : c.support.dropLast[m₂]'hlt2 = c.getVert m₂ := by
        rw [List.getElem_dropLast, Walk.getVert_eq_support_getElem _ (by omega)]
      exact hdrop.getElem_inj_iff.mp (by rw [hget1, hget2, heq])
    have hrows_inj : Function.Injective rows := fun k₁ k₂ heq ↦ Fin.ext <| by
      have hgv := hgetVert_inj (m₁ := 2 * k₁.val) (m₂ := 2 * k₂.val) (by omega) (by omega)
        (by rw [hrows_eq, hrows_eq, heq])
      omega
    have hcols_inj : Function.Injective cols := fun k₁ k₂ heq ↦ Fin.ext <| by
      have hgv := hgetVert_inj (m₁ := 2 * k₁.val + 1) (m₂ := 2 * k₂.val + 1)
        (by omega) (by omega) (by rw [hcols_eq, hcols_eq, heq])
      omega
    refine hno ⟨s, hs, rows, cols, hrows_inj, hcols_inj, fun k ↦ ⟨?_, ?_⟩⟩
    · have hadj := c.adj_getVert_succ (by omega : 2 * k.val < c.length)
      rwa [hrows_eq, hcols_eq] at hadj
    · have hadj := c.adj_getVert_succ (by omega : 2 * k.val + 1 < c.length)
      rw [hcols_eq] at hadj
      have hnext : c.getVert (2 * k.val + 1 + 1) = .inl (rows (k + ⟨1, by omega⟩)) := by
        by_cases hlast : k.val + 1 < s
        · have hk1 : (k + ⟨1, by omega⟩).val = k.val + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt hlast]
          rw [← hrows_eq (k + ⟨1, by omega⟩), hk1,
            show 2 * (k.val + 1) = 2 * k.val + 1 + 1 by omega]
        · have hk0 : k + ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
            ext; simp [Fin.val_add, show k.val + 1 = s by omega, Nat.mod_self]
          rw [show 2 * k.val + 1 + 1 = c.length by omega, Walk.getVert_length, hk0, ← hrows_eq]
          simp
      rwa [hnext, bipartiteOfRel_adj_inr_inl] at hadj

end BipartiteOfRel

end SimpleGraph

namespace Matrix

/-! ### Rectangular doubly stochastic arrays -/

section DoublyStochasticArray

/-- The set of `α × β` doubly stochastic arrays over `R`: nonnegative matrices whose column sums
equal `Fintype.card α` and whose row sums equal `Fintype.card β`. -/
def doublyStochasticArray (R α β : Type*) [Fintype α] [Fintype β] [Semiring R]
    [PartialOrder R] : Set (Matrix α β R) :=
  {A | (∀ i j, 0 ≤ A i j) ∧
    (∀ j, ∑ i, A i j = Fintype.card α) ∧ (∀ i, ∑ j, A i j = Fintype.card β)}

lemma doublyStochasticArray_def (R α β : Type*) [Fintype α] [Fintype β]
    [Semiring R] [PartialOrder R] :
    doublyStochasticArray R α β =
      ({A : Matrix α β R | (∀ i j, 0 ≤ A i j) ∧
        (∀ j, ∑ i, A i j = (Fintype.card α : R)) ∧
        (∀ i, ∑ j, A i j = (Fintype.card β : R))} : Set (Matrix α β R)) := by rfl

lemma mem_doublyStochasticArray_iff {R α β : Type*} [Fintype α] [Fintype β]
    [Semiring R] [PartialOrder R] {A : Matrix α β R} :
    A ∈ doublyStochasticArray R α β ↔
      (∀ i j, 0 ≤ A i j) ∧
        (∀ j, ∑ i, A i j = Fintype.card α) ∧
        (∀ i, ∑ j, A i j = Fintype.card β) := Iff.rfl

section Basic

variable {R α β : Type*} [Fintype α] [Fintype β] [Semiring R] [PartialOrder R]
  {A : Matrix α β R}

lemma nonneg_of_mem_doublyStochasticArray
    (hA : A ∈ doublyStochasticArray R α β) (i : α) (j : β) :
    0 ≤ A i j := hA.1 i j

lemma sum_col_of_mem_doublyStochasticArray (hA : A ∈ doublyStochasticArray R α β) (j : β) :
    ∑ i, A i j = Fintype.card α := hA.2.1 j

lemma sum_row_of_mem_doublyStochasticArray (hA : A ∈ doublyStochasticArray R α β) (i : α) :
    ∑ j, A i j = Fintype.card β := hA.2.2 i

lemma le_card_rows_of_mem_doublyStochasticArray [AddLeftMono R]
    (hA : A ∈ doublyStochasticArray R α β) (i : α) (j : β) :
    A i j ≤ Fintype.card α := by
  rw [← sum_col_of_mem_doublyStochasticArray hA j]
  exact Finset.single_le_sum (fun i' _ ↦ nonneg_of_mem_doublyStochasticArray hA i' j)
    (Finset.mem_univ i)

lemma le_card_cols_of_mem_doublyStochasticArray [AddLeftMono R]
    (hA : A ∈ doublyStochasticArray R α β) (i : α) (j : β) :
    A i j ≤ Fintype.card β := by
  rw [← sum_row_of_mem_doublyStochasticArray hA i]
  exact Finset.single_le_sum (fun j' _ ↦ nonneg_of_mem_doublyStochasticArray hA i j')
    (Finset.mem_univ j)

/-- The set of `α × β` doubly stochastic arrays over an ordered semiring is convex. -/
theorem convex_doublyStochasticArray [IsOrderedRing R] :
    Convex R (doublyStochasticArray R α β) := by
  intro x hx y hy a b ha hb hab
  rw [mem_doublyStochasticArray_iff] at hx hy ⊢
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hx.1 i j)) (mul_nonneg hb (hy.1 i j)),
    fun j ↦ ?_, fun i ↦ ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1 j, hy.2.1 j]
    rw [← add_mul, hab, one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.2 i, hy.2.2 i]
    rw [← add_mul, hab, one_mul]

/-- Transposing a matrix preserves membership in `Matrix.doublyStochasticArray`. -/
theorem transpose_mem_doublyStochasticArray_iff :
    Aᵀ ∈ doublyStochasticArray R β α ↔ A ∈ doublyStochasticArray R α β := by
  simp only [mem_doublyStochasticArray_iff, transpose_apply]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun i j ↦ h1 j i, h3, h2⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun j i ↦ h1 i j, h3, h2⟩⟩

/-- Reindexing rows and columns by equivalences preserves membership in
`Matrix.doublyStochasticArray`. -/
theorem reindex_mem_doublyStochasticArray_iff {α' β' : Type*} [Fintype α'] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') :
    A.reindex e₁ e₂ ∈ doublyStochasticArray R α' β' ↔
      A ∈ doublyStochasticArray R α β := by
  simp only [mem_doublyStochasticArray_iff, reindex_apply, submatrix_apply]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i' j' ↦ h1 _ _, fun j' ↦ ?_, fun i' ↦ ?_⟩⟩
  · simpa using h1 (e₁ i) (e₂ j)
  · have h := h2 (e₂ j)
    simp only [Equiv.symm_apply_apply] at h
    rw [Equiv.sum_comp e₁.symm (fun i ↦ A i j), ← Fintype.card_congr e₁] at h
    exact h
  · have h := h3 (e₁ i)
    simp only [Equiv.symm_apply_apply] at h
    rw [Equiv.sum_comp e₂.symm (fun j ↦ A i j), ← Fintype.card_congr e₂] at h
    exact h
  · rw [Equiv.sum_comp e₁.symm (fun i ↦ A i (e₂.symm j')), ← Fintype.card_congr e₁]
    exact h2 (e₂.symm j')
  · rw [Equiv.sum_comp e₂.symm (fun j ↦ A (e₁.symm i') j), ← Fintype.card_congr e₂]
    exact h3 (e₁.symm i')

end Basic

/-- A square matrix lies in `Matrix.doublyStochasticArray R α α` if and only if it is
`Fintype.card α` times a matrix in Mathlib's `doublyStochastic R α`. -/
theorem mem_doublyStochasticArray_same_iff {R α : Type*} [Fintype α] [DecidableEq α]
    [Semifield R] [LinearOrder R] [IsStrictOrderedRing R] {M : Matrix α α R} :
    M ∈ doublyStochasticArray R α α ↔
      ∃ B ∈ doublyStochastic R α, M = (Fintype.card α : R) • B := by
  rw [mem_doublyStochasticArray_iff,
    exists_mem_doublyStochastic_eq_smul_iff (Nat.cast_nonneg (Fintype.card α))]
  exact and_congr_right fun _ ↦ and_comm

end DoublyStochasticArray

/-! ### Entry support, bipartite support graph, and permutation equivalence -/

section EntrySupport

variable {α β R : Type*}

/-- The set of index pairs `(i, j)` where `A i j ≠ 0`. -/
def entrySupport [Zero R] (A : Matrix α β R) : Set (α × β) := {p | A p.1 p.2 ≠ 0}

@[simp, grind =]
theorem mem_entrySupport [Zero R] (A : Matrix α β R) (p : α × β) :
    p ∈ A.entrySupport ↔ A p.1 p.2 ≠ 0 := Iff.rfl

/-- The entry support of `Aᵀ` is the coordinate swap of `A.entrySupport`. -/
theorem entrySupport_transpose [Zero R] (A : Matrix α β R) :
    Aᵀ.entrySupport = Prod.swap '' A.entrySupport := by
  ext ⟨j, i⟩; simp [mem_entrySupport, Prod.swap]

/-- Entry support commutes with row/column reindexing by equivalences via preimage. -/
theorem entrySupport_submatrix_equiv {α' β' : Type*} [Zero R] (A : Matrix α β R)
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (A.submatrix e₁ e₂).entrySupport = (Equiv.prodCongr e₁ e₂) ⁻¹' A.entrySupport := by
  ext ⟨i', j'⟩; simp [mem_entrySupport]

/-- Transposing a matrix preserves the cardinality of `Matrix.entrySupport`. -/
theorem ncard_entrySupport_transpose [Zero R] (A : Matrix α β R) :
    Aᵀ.entrySupport.ncard = A.entrySupport.ncard := by
  rw [entrySupport_transpose, Set.ncard_image_of_injective _ Prod.swap_injective]

/-- Reindexing rows and columns by equivalences preserves `Matrix.entrySupport` cardinality. -/
theorem ncard_entrySupport_submatrix_equiv {α' β' : Type*} [Zero R] (A : Matrix α β R)
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) :
    (A.submatrix e₁ e₂).entrySupport.ncard = A.entrySupport.ncard := by
  rw [entrySupport_submatrix_equiv, ← (Equiv.prodCongr e₁ e₂).image_symm_eq_preimage,
    Set.ncard_image_of_injective _ (Equiv.prodCongr e₁ e₂).symm.injective]

/-- `TauCeti`'s bipartite support graph `A.supportGraph` coincides with
`SimpleGraph.bipartiteOfRel (fun i j ↦ A i j ≠ 0)`. -/
theorem supportGraph_eq_bipartiteOfRel [Zero R] (A : Matrix α β R) :
    A.supportGraph = SimpleGraph.bipartiteOfRel (fun i j ↦ A i j ≠ 0) := by
  ext (i | j) (i' | j') <;> simp

/-- The number of edges of `A.supportGraph` equals `A.entrySupport.ncard`. -/
theorem ncard_edgeSet_supportGraph [Zero R] (A : Matrix α β R) :
    A.supportGraph.edgeSet.ncard = A.entrySupport.ncard := by
  rw [supportGraph_eq_bipartiteOfRel, SimpleGraph.ncard_edgeSet_bipartiteOfRel]; rfl

end EntrySupport

section PermEquiv

variable {α β R : Type*}

/-- Two matrices `A, B : Matrix α β R` are permutation equivalent if `B` is obtained from `A`
by permuting rows and columns. -/
def PermEquiv (A B : Matrix α β R) : Prop :=
  ∃ (σ : Equiv.Perm α) (τ : Equiv.Perm β), B = A.submatrix σ τ

lemma permEquiv_def (A B : Matrix α β R) :
    A.PermEquiv B = ∃ (σ : Equiv.Perm α) (τ : Equiv.Perm β), B = A.submatrix σ τ := rfl

lemma permEquiv_iff (A B : Matrix α β R) :
    A.PermEquiv B ↔
      ∃ (σ : Equiv.Perm α) (τ : Equiv.Perm β), B = A.submatrix σ τ := Iff.rfl

/-- Permutation equivalence is reflexive. -/
theorem PermEquiv.refl (A : Matrix α β R) : A.PermEquiv A :=
  ⟨Equiv.refl α, Equiv.refl β, rfl⟩

/-- Permutation equivalence is symmetric. -/
theorem PermEquiv.symm {A B : Matrix α β R} (h : A.PermEquiv B) : B.PermEquiv A := by
  rcases h with ⟨σ, τ, rfl⟩; exact ⟨σ⁻¹, τ⁻¹, by ext i j; simp⟩

/-- Permutation equivalence is transitive. -/
theorem PermEquiv.trans {A B C : Matrix α β R} (hAB : A.PermEquiv B) (hBC : B.PermEquiv C) :
    A.PermEquiv C := by
  rcases hAB with ⟨σ₁, τ₁, rfl⟩; rcases hBC with ⟨σ₂, τ₂, rfl⟩
  exact ⟨σ₁ * σ₂, τ₁ * τ₂, by ext i j; simp⟩

/-- Permutation equivalence is an equivalence relation on `Matrix α β R`. -/
theorem permEquiv_equivalence : Equivalence (PermEquiv (α := α) (β := β) (R := R)) :=
  ⟨PermEquiv.refl, PermEquiv.symm, PermEquiv.trans⟩

/-- Permutation equivalence preserves membership in `Matrix.doublyStochasticArray`. -/
theorem PermEquiv.mem_doublyStochasticArray_iff [Fintype α] [Fintype β]
    [Semiring R] [PartialOrder R] {A B : Matrix α β R} (h : A.PermEquiv B) :
    B ∈ doublyStochasticArray R α β ↔ A ∈ doublyStochasticArray R α β := by
  rcases h with ⟨σ, τ, rfl⟩
  simpa [reindex_apply] using (reindex_mem_doublyStochasticArray_iff (A := A) σ.symm τ.symm)

/-- Permutation equivalence preserves membership in extreme points of
`Matrix.doublyStochasticArray ℝ α β`. -/
theorem PermEquiv.mem_extremePoints_doublyStochasticArray_iff [Fintype α] [Fintype β]
    {A B : Matrix α β ℝ} (h : A.PermEquiv B) :
    B ∈ (doublyStochasticArray ℝ α β).extremePoints ℝ ↔
      A ∈ (doublyStochasticArray ℝ α β).extremePoints ℝ := by
  rcases h with ⟨σ, τ, rfl⟩
  let e : Matrix α β ℝ ≃ₗ[ℝ] Matrix α β ℝ :=
    { toFun := fun M ↦ M.submatrix ⇑σ ⇑τ
      invFun := fun M ↦ M.submatrix ⇑σ.symm ⇑τ.symm
      left_inv := fun M ↦ by ext i j; simp
      right_inv := fun M ↦ by ext i j; simp
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun c M ↦ by ext i j; simp }
  have himage : e '' doublyStochasticArray ℝ α β = doublyStochasticArray ℝ α β := by
    ext M
    refine ⟨fun ⟨N, hN, hNM⟩ ↦ hNM ▸
        (PermEquiv.mem_doublyStochasticArray_iff ⟨σ, τ, rfl⟩).mpr hN,
      fun hM ↦ ⟨e.symm M,
        (PermEquiv.mem_doublyStochasticArray_iff ⟨σ.symm, τ.symm, rfl⟩).mpr hM,
        e.apply_symm_apply M⟩⟩
  have hextr := image_extremePoints e (doublyStochasticArray ℝ α β)
  rw [himage] at hextr
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ hextr ▸ ⟨A, hmem, rfl⟩⟩
  rw [← hextr] at hmem
  rcases hmem with ⟨M, hM, hMeq⟩
  exact (e.injective hMeq) ▸ hM

/-- Permutation-equivalent matrices have equal `Matrix.entrySupport` cardinalities. -/
theorem PermEquiv.ncard_entrySupport_eq [Zero R] {A B : Matrix α β R} (h : A.PermEquiv B) :
    A.entrySupport.ncard = B.entrySupport.ncard := by
  rcases h with ⟨σ, τ, rfl⟩; exact (ncard_entrySupport_submatrix_equiv A σ τ).symm

/-- Permutation-equivalent matrices have the same multiset of entries. -/
theorem PermEquiv.entryMultiset_eq [Fintype α] [Fintype β] {A B : Matrix α β R}
    (h : A.PermEquiv B) :
    (Finset.univ.val.map fun p : α × β ↦ A p.1 p.2) =
      (Finset.univ.val.map fun p : α × β ↦ B p.1 p.2) := by
  rcases h with ⟨σ, τ, rfl⟩
  have hmap : Finset.univ.val.map (Equiv.prodCongr σ τ) = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv (Equiv.prodCongr σ τ))
  conv_lhs => rw [← hmap, Multiset.map_map]
  rfl

end PermEquiv

/-! ### Extremal doubly stochastic arrays over `ℝ` -/

section Extremal

variable {α β : Type*} [Fintype α] [Fintype β]

private lemma exists_degree_one_of_isAcyclic_ne_bot {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) (hne : G.edgeSet.Nonempty) :
    ∃ v : V, G.degree v = 1 := by
  classical
  obtain ⟨e, he⟩ := hne
  induction e with | mk u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    let c := G.connectedComponentMk u
    let T := c.toSimpleGraph
    have hT : T.IsTree := hG.isTree_connectedComponent c
    have hv : v ∈ c.supp :=
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj he).symm
    have hne_uv : (⟨u, rfl⟩ : c.supp) ≠ ⟨v, hv⟩ :=
      fun h ↦ he.ne (congrArg Subtype.val h)
    have : Nontrivial c.supp := ⟨⟨⟨u, rfl⟩, ⟨v, hv⟩, hne_uv⟩⟩
    obtain ⟨x, hx⟩ := hT.exists_vert_degree_one_of_nontrivial
    refine ⟨x.val, ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hx
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard : (G.neighborFinset x.val).card = (T.neighborFinset x).card :=
      Finset.card_bij
        (fun y hy ↦ ⟨y, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          ((G.mem_neighborFinset x.val y).mp hy)).symm.trans x.property⟩)
        (fun y hy ↦ (T.mem_neighborFinset x _).mpr
          (show c.toSimpleGraph.Adj x ⟨y, _⟩ from (G.mem_neighborFinset x.val y).mp hy))
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y hy ↦ ⟨y.val, (G.mem_neighborFinset x.val y.val).mpr
          (show G.Adj x.val y.val from (T.mem_neighborFinset x y).mp hy), rfl⟩)
    omega

private lemma eq_zero_of_isAcyclic_supportGraph_sum_zero {D : Matrix α β ℝ}
    (hcol : ∀ j, ∑ i, D i j = 0) (hrow : ∀ i, ∑ j, D i j = 0)
    (hacyc : D.supportGraph.IsAcyclic) : D = 0 := by
  classical
  by_contra hne
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, D i j ≠ 0 := by
    by_contra h; push Not at h; exact hne (Matrix.ext h)
  obtain ⟨v, hv⟩ := exists_degree_one_of_isAcyclic_ne_bot hacyc
    ⟨s(.inl i₀, .inr j₀), (D.supportGraph_adj_inl_inr i₀ j₀).mpr hij₀⟩
  obtain ⟨w, hadj, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  cases v with
  | inl i =>
    cases w with
    | inl i' => exact False.elim ((D.supportGraph_not_adj_inl_inl i i') hadj)
    | inr j =>
      have hr := hrow i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_eq_zero fun j' hj' ↦ by
        by_contra hnz
        exact (Finset.ne_of_mem_erase hj')
          (Sum.inr.inj (hw _ ((D.supportGraph_adj_inl_inr i j').mpr hnz))), add_zero] at hr
      exact (D.supportGraph_adj_inl_inr i j).mp hadj hr
  | inr j =>
    cases w with
    | inr j' => exact False.elim ((D.supportGraph_not_adj_inr_inr j j') hadj)
    | inl i =>
      have hc := hcol j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_zero fun i' hi' ↦ by
        by_contra hnz
        exact (Finset.ne_of_mem_erase hi')
          (Sum.inl.inj (hw _ ((D.supportGraph_adj_inr_inl j i').mpr hnz))), add_zero] at hc
      exact (D.supportGraph_adj_inr_inl j i).mp hadj hc

/-- If `A ∈ Matrix.doublyStochasticArray ℝ α β` has an acyclic support graph, then every
array `B ∈ Matrix.doublyStochasticArray ℝ α β` with `B.entrySupport ⊆ A.entrySupport` equals
`A`. -/
theorem eq_of_mem_doublyStochasticArray_of_entrySupport_subset {A B : Matrix α β ℝ}
    (hA : A ∈ doublyStochasticArray ℝ α β) (hacyc : A.supportGraph.IsAcyclic)
    (hB : B ∈ doublyStochasticArray ℝ α β) (hsub : B.entrySupport ⊆ A.entrySupport) :
    B = A := by
  have hcol : ∀ j, ∑ i, (B - A) i j = 0 := fun j ↦ by
    simp [Finset.sum_sub_distrib, sum_col_of_mem_doublyStochasticArray hA j,
      sum_col_of_mem_doublyStochasticArray hB j]
  have hrow : ∀ i, ∑ j, (B - A) i j = 0 := fun i ↦ by
    simp [Finset.sum_sub_distrib, sum_row_of_mem_doublyStochasticArray hA i,
      sum_row_of_mem_doublyStochasticArray hB i]
  have hle : (B - A).supportGraph ≤ A.supportGraph := by
    rintro (i | j) (i' | j') h
    · exact False.elim ((supportGraph_not_adj_inl_inl _ i i') h)
    · rw [supportGraph_adj_inl_inr] at h ⊢
      intro h0
      have hB0 : B i j' = 0 := by by_contra hBnz; exact @hsub (i, j') hBnz h0
      exact h (by simp [h0, hB0])
    · rw [supportGraph_adj_inr_inl] at h ⊢
      intro h0
      have hB0 : B i' j = 0 := by by_contra hBnz; exact @hsub (i', j) hBnz h0
      exact h (by simp [h0, hB0])
    · exact False.elim ((supportGraph_not_adj_inr_inr _ j j') h)
  exact sub_eq_zero.mp (eq_zero_of_isAcyclic_supportGraph_sum_zero hcol hrow (hacyc.anti hle))

/-- **Acyclic support characterization of extremal arrays**: `A` is an extreme point of
`Matrix.doublyStochasticArray ℝ α β` if and only if `A` is a doubly stochastic array whose
bipartite support graph `A.supportGraph` is acyclic. -/
theorem mem_extremePoints_doublyStochasticArray_iff_isAcyclic {A : Matrix α β ℝ} :
    A ∈ (doublyStochasticArray ℝ α β).extremePoints ℝ ↔
      A ∈ doublyStochasticArray ℝ α β ∧ A.supportGraph.IsAcyclic := by
  classical
  constructor
  · intro hA
    refine ⟨hA.1, ?_⟩
    rw [supportGraph_eq_bipartiteOfRel, SimpleGraph.isAcyclic_bipartiteOfRel_iff_no_cycle]
    rintro ⟨s, hs, rows, cols, hrows, hcols, hr⟩
    have hpos1 : ∀ k : Fin s, 0 < A (rows k) (cols k) := fun k ↦
      lt_of_le_of_ne (nonneg_of_mem_doublyStochasticArray hA.1 _ _) (Ne.symm (hr k).1)
    have hpos2 : ∀ k : Fin s, 0 < A (rows (k + ⟨1, by omega⟩)) (cols k) := fun k ↦
      lt_of_le_of_ne (nonneg_of_mem_doublyStochasticArray hA.1 _ _) (Ne.symm (hr k).2)
    have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
    let ε : ℝ := min
      (Finset.univ.inf' Finset.univ_nonempty fun k : Fin s ↦ A (rows k) (cols k))
      (Finset.univ.inf' Finset.univ_nonempty fun k : Fin s ↦
        A (rows (k + ⟨1, by omega⟩)) (cols k))
    have hε_pos : 0 < ε := by
      refine lt_min ?_ ?_ <;> rw [Finset.lt_inf'_iff] <;> intro k _
      exacts [hpos1 k, hpos2 k]
    have hε_le1 : ∀ k : Fin s, ε ≤ A (rows k) (cols k) := fun k ↦
      (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))
    have hε_le2 : ∀ k : Fin s, ε ≤ A (rows (k + ⟨1, by omega⟩)) (cols k) := fun k ↦
      (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))
    let D : Matrix α β ℝ :=
      ∑ k : Fin s, (Matrix.single (rows k) (cols k) ε -
        Matrix.single (rows (k + ⟨1, by omega⟩)) (cols k) ε)
    have hD_apply : ∀ i j, D i j =
        ∑ k : Fin s, ((if rows k = i ∧ cols k = j then ε else 0) -
          (if rows (k + ⟨1, by omega⟩) = i ∧ cols k = j then ε else 0)) := fun i j ↦ by
      simp [D, Matrix.sum_apply, Matrix.single]
    have hD_col : ∀ j, ∑ i, D i j = 0 := fun j ↦ by
      simp only [hD_apply, Finset.sum_sub_distrib]
      rw [Finset.sum_comm,
        Finset.sum_comm (f := fun i k ↦
          if rows (k + ⟨1, by omega⟩) = i ∧ cols k = j then ε else 0)]
      have hs1 (k : Fin s) :
          ∑ i : α, (if rows k = i ∧ cols k = j then ε else 0) =
            if cols k = j then ε else 0 := by by_cases hjk : cols k = j <;> simp [hjk]
      have hs2 (k : Fin s) :
          ∑ i : α, (if rows (k + ⟨1, by omega⟩) = i ∧ cols k = j then ε else 0) =
            if cols k = j then ε else 0 := by by_cases hjk : cols k = j <;> simp [hjk]
      simp [hs1, hs2]
    have hD_row : ∀ i, ∑ j, D i j = 0 := fun i ↦ by
      simp only [hD_apply, Finset.sum_sub_distrib]
      rw [Finset.sum_comm,
        Finset.sum_comm (f := fun j k ↦
          if rows (k + ⟨1, by omega⟩) = i ∧ cols k = j then ε else 0)]
      have hs1 (k : Fin s) :
          ∑ j : β, (if rows k = i ∧ cols k = j then ε else 0) =
            if rows k = i then ε else 0 := by by_cases hik : rows k = i <;> simp [hik]
      have hs2 (k : Fin s) :
          ∑ j : β, (if rows (k + ⟨1, by omega⟩) = i ∧ cols k = j then ε else 0) =
            if rows (k + ⟨1, by omega⟩) = i then ε else 0 := by
        by_cases hik : rows (k + ⟨1, by omega⟩) = i <;> simp [hik]
      simp_rw [hs1, hs2]
      let eShift : Fin s ≃ Fin s :=
        { toFun := fun t ↦ t + (⟨1, by omega⟩ : Fin s)
          invFun := fun t ↦ t + (⟨s - 1, by omega⟩ : Fin s)
          left_inv := fun t ↦ Fin.ext <| by
            change ((t.val + 1) % s + (s - 1)) % s = t.val
            rw [Nat.mod_add_mod, show t.val + 1 + (s - 1) = t.val + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
          right_inv := fun t ↦ Fin.ext <| by
            change ((t.val + (s - 1)) % s + 1) % s = t.val
            rw [Nat.mod_add_mod, show t.val + (s - 1) + 1 = t.val + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt] }
      have heq_sum : (∑ k : Fin s, if rows (k + ⟨1, by omega⟩) = i then ε else 0) =
          ∑ k : Fin s, if rows k = i then ε else 0 :=
        Equiv.sum_comp eShift (fun k ↦ if rows k = i then ε else 0)
      rw [heq_sum, sub_self]
    have hD_bounds : ∀ i j, -A i j ≤ D i j ∧ D i j ≤ A i j := fun i j ↦ by
      rw [hD_apply]
      by_cases hj : ∃ k₀ : Fin s, cols k₀ = j
      · obtain ⟨k₀, rfl⟩ := hj
        rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hcols.ne hk]) (by simp)]
        have ht1 : 0 ≤ (if rows k₀ = i ∧ cols k₀ = cols k₀ then ε else 0) ∧
            (if rows k₀ = i ∧ cols k₀ = cols k₀ then ε else 0) ≤ A i (cols k₀) := by
          split_ifs with h
          · rw [← h.1]; exact ⟨hε_pos.le, hε_le1 k₀⟩
          · exact ⟨le_rfl, nonneg_of_mem_doublyStochasticArray hA.1 i (cols k₀)⟩
        have ht2 :
            0 ≤ (if rows (k₀ + ⟨1, by omega⟩) = i ∧ cols k₀ = cols k₀
                  then ε else 0) ∧
              (if rows (k₀ + ⟨1, by omega⟩) = i ∧ cols k₀ = cols k₀
                  then ε else 0) ≤ A i (cols k₀) := by
          split_ifs with h
          · rw [← h.1]; exact ⟨hε_pos.le, hε_le2 k₀⟩
          · exact ⟨le_rfl, nonneg_of_mem_doublyStochasticArray hA.1 i (cols k₀)⟩
        exact ⟨by linarith, by linarith⟩
      · have h0 : ∑ k : Fin s, ((if rows k = i ∧ cols k = j then ε else 0) -
            (if rows (k + ⟨1, by omega⟩) = i ∧ cols k = j then ε else 0)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hne : cols k ≠ j := fun h ↦ hj ⟨k, h⟩
            simp [hne]
        rw [h0]
        have hnn := nonneg_of_mem_doublyStochasticArray hA.1 i j
        exact ⟨by linarith, hnn⟩
    have hB1 : A + D ∈ doublyStochasticArray ℝ α β :=
      ⟨fun i j ↦ by simp only [Matrix.add_apply]; linarith [(hD_bounds i j).1],
        fun j ↦ by simp [Finset.sum_add_distrib, sum_col_of_mem_doublyStochasticArray hA.1 j,
          hD_col j],
        fun i ↦ by simp [Finset.sum_add_distrib, sum_row_of_mem_doublyStochasticArray hA.1 i,
          hD_row i]⟩
    have hB2 : A - D ∈ doublyStochasticArray ℝ α β :=
      ⟨fun i j ↦ by simp only [Matrix.sub_apply]; linarith [(hD_bounds i j).2],
        fun j ↦ by simp [Finset.sum_sub_distrib, sum_col_of_mem_doublyStochasticArray hA.1 j,
          hD_col j],
        fun i ↦ by simp [Finset.sum_sub_distrib, sum_row_of_mem_doublyStochasticArray hA.1 i,
          hD_row i]⟩
    have hseg : A ∈ openSegment ℝ (A + D) (A - D) :=
      ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num,
        by ext i j; simp; ring⟩
    have heq := hA.2 hB1 hB2 hseg
    have hD0 : D (rows ⟨0, by omega⟩) (cols ⟨0, by omega⟩) = 0 := by
      have := congrArg
        (fun M : Matrix α β ℝ ↦ M (rows ⟨0, by omega⟩) (cols ⟨0, by omega⟩)) heq
      simpa using this
    have hne0 : D (rows ⟨0, by omega⟩) (cols ⟨0, by omega⟩) = ε := by
      rw [hD_apply, Finset.sum_eq_single (⟨0, by omega⟩ : Fin s)
        (fun k _ hk ↦ by simp [hcols.ne hk]) (by simp)]
      have hne_row :
          rows (⟨0, by omega⟩ + (⟨1, by omega⟩ : Fin s)) ≠ rows ⟨0, by omega⟩ := by
        intro h
        have hval := congrArg Fin.val (hrows h)
        simp [Fin.val_add, Nat.mod_eq_of_lt hs] at hval
      simp [hne_row]
    linarith
  · rintro ⟨hA, hacyc⟩
    refine ⟨hA, fun B₁ hB₁ B₂ hB₂ hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, -, hcomb⟩
    have hsub : B₁.entrySupport ⊆ A.entrySupport := fun ⟨i, j⟩ hB1nz ↦ by
      rw [mem_entrySupport] at hB1nz ⊢
      have hsum : a * B₁ i j + b * B₂ i j = A i j := by
        simpa [Matrix.add_apply, Matrix.smul_apply] using
          congrArg (fun M : Matrix α β ℝ ↦ M i j) hcomb
      have hB1pos : 0 < B₁ i j :=
        lt_of_le_of_ne (nonneg_of_mem_doublyStochasticArray hB₁ i j) (Ne.symm hB1nz)
      linarith [mul_nonneg hb.le (nonneg_of_mem_doublyStochasticArray hB₂ i j), mul_pos ha hB1pos]
    exact eq_of_mem_doublyStochasticArray_of_entrySupport_subset hA hacyc hB₁ hsub

/-- **Unique-support characterization of extremal arrays**: `A` is an extreme point of
`Matrix.doublyStochasticArray ℝ α β` if and only if `A` is the unique doubly stochastic array
having support `A.entrySupport`. -/
theorem mem_extremePoints_doublyStochasticArray_iff_unique_support {A : Matrix α β ℝ} :
    A ∈ (doublyStochasticArray ℝ α β).extremePoints ℝ ↔
      A ∈ doublyStochasticArray ℝ α β ∧
        ∀ B ∈ doublyStochasticArray ℝ α β, B.entrySupport = A.entrySupport → B = A := by
  constructor
  · intro hA
    have hacyc := (mem_extremePoints_doublyStochasticArray_iff_isAcyclic.mp hA).2
    exact ⟨hA.1, fun B hB hsupp ↦
      eq_of_mem_doublyStochasticArray_of_entrySupport_subset hA.1 hacyc hB hsupp.subset⟩
  · rintro ⟨hA, huniq⟩
    refine ⟨hA, fun B₁ hB₁ B₂ hB₂ hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, -, hcomb⟩
    let M : Matrix α β ℝ := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B₁
    have hM : M ∈ doublyStochasticArray ℝ α β :=
      convex_doublyStochasticArray hA hB₁ (by norm_num) (by norm_num) (by norm_num)
    have hsupp : M.entrySupport = A.entrySupport := by
      ext ⟨i, j⟩
      simp only [mem_entrySupport, M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hsum : a * B₁ i j + b * B₂ i j = A i j := by
        simpa [Matrix.add_apply, Matrix.smul_apply] using
          congrArg (fun N : Matrix α β ℝ ↦ N i j) hcomb
      have hA0 := nonneg_of_mem_doublyStochasticArray hA i j
      have hB10 := nonneg_of_mem_doublyStochasticArray hB₁ i j
      have hB20 := nonneg_of_mem_doublyStochasticArray hB₂ i j
      refine ⟨fun hMnz hA0eq ↦ ?_, fun hAnz ↦ ?_⟩
      · have haB1 : a * B₁ i j ≤ 0 := by linarith [mul_nonneg hb.le hB20]
        have hB1_eq : B₁ i j = 0 := by nlinarith
        exact hMnz (by simp [hA0eq, hB1_eq])
      · have hApos : 0 < A i j := lt_of_le_of_ne hA0 (Ne.symm hAnz)
        linarith
    have hMA : M = A := huniq M hM hsupp
    ext i j
    have hij := congrArg (fun N : Matrix α β ℝ ↦ N i j) hMA
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
    linarith

/-- **Minimal-support characterization of extremal arrays**: `A` is an extreme point of
`Matrix.doublyStochasticArray ℝ α β` if and only if `A` is doubly stochastic and no doubly
stochastic array has support strictly contained in `A.entrySupport`. -/
theorem mem_extremePoints_doublyStochasticArray_iff_minimal_support {A : Matrix α β ℝ} :
    A ∈ (doublyStochasticArray ℝ α β).extremePoints ℝ ↔
      A ∈ doublyStochasticArray ℝ α β ∧
        ¬ ∃ B ∈ doublyStochasticArray ℝ α β, B.entrySupport ⊂ A.entrySupport := by
  classical
  constructor
  · intro hA
    have hacyc := (mem_extremePoints_doublyStochasticArray_iff_isAcyclic.mp hA).2
    refine ⟨hA.1, ?_⟩
    rintro ⟨B, hB, hssub⟩
    exact hssub.ne (congrArg entrySupport
      (eq_of_mem_doublyStochasticArray_of_entrySupport_subset hA.1 hacyc hB hssub.subset))
  · rintro ⟨hA, hmin⟩
    refine ⟨hA, fun B₁ hB₁ B₂ hB₂ hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, -, hcomb⟩
    by_contra hne
    have hsub1 : B₁.entrySupport ⊆ A.entrySupport := fun ⟨i, j⟩ hB1nz ↦ by
      rw [mem_entrySupport] at hB1nz ⊢
      have hsum : a * B₁ i j + b * B₂ i j = A i j := by
        simpa [Matrix.add_apply, Matrix.smul_apply] using
          congrArg (fun N : Matrix α β ℝ ↦ N i j) hcomb
      have hB1pos : 0 < B₁ i j :=
        lt_of_le_of_ne (nonneg_of_mem_doublyStochasticArray hB₁ i j) (Ne.symm hB1nz)
      linarith [mul_nonneg hb.le (nonneg_of_mem_doublyStochasticArray hB₂ i j), mul_pos ha hB1pos]
    have hpos_diff : ∃ p : α × β, A p.1 p.2 < B₁ p.1 p.2 := by
      by_contra hle
      push Not at hle
      have hsum_eq : ∑ p : α × β, B₁ p.1 p.2 = ∑ p : α × β, A p.1 p.2 := by
        simp only [Fintype.sum_prod_type, sum_row_of_mem_doublyStochasticArray hB₁,
          sum_row_of_mem_doublyStochasticArray hA]
      have hdiff_zero : ∑ p : α × β, (A p.1 p.2 - B₁ p.1 p.2) = 0 := by
        simp [Finset.sum_sub_distrib, hsum_eq]
      have heq_all := Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ sub_nonneg.mpr (hle p)) |>.mp
        hdiff_zero
      apply hne; ext i j
      exact (sub_eq_zero.mp (heq_all (i, j) (Finset.mem_univ _))).symm
    let S : Finset (α × β) :=
      Finset.univ.filter fun p : α × β ↦ A p.1 p.2 < B₁ p.1 p.2
    have hSne : S.Nonempty :=
      let ⟨p, hp⟩ := hpos_diff; ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    let ratio : α × β → ℝ := fun p ↦ A p.1 p.2 / (B₁ p.1 p.2 - A p.1 p.2)
    obtain ⟨p₀, hp₀S, hp₀min⟩ := S.exists_min_image ratio hSne
    have hp₀lt : A p₀.1 p₀.2 < B₁ p₀.1 p₀.2 := (Finset.mem_filter.mp hp₀S).2
    have hAp₀_pos : 0 < A p₀.1 p₀.2 := by
      by_contra hle0
      have hA0 : A p₀.1 p₀.2 = 0 :=
        le_antisymm (not_lt.mp hle0) (nonneg_of_mem_doublyStochasticArray hA p₀.1 p₀.2)
      have hB1nz : B₁ p₀.1 p₀.2 ≠ 0 := by linarith
      exact (@hsub1 p₀ hB1nz) hA0
    let s : ℝ := ratio p₀
    have hs_pos : 0 < s := div_pos hAp₀_pos (sub_pos.mpr hp₀lt)
    let C : Matrix α β ℝ := (1 + s) • A - s • B₁
    have hC_mem : C ∈ doublyStochasticArray ℝ α β := by
      refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
      · simp only [C, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hij : A i j < B₁ i j
        · have hs_le : s ≤ A i j / (B₁ i j - A i j) :=
            hp₀min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
          have hmul : s * (B₁ i j - A i j) ≤ A i j := (le_div_iff₀ (sub_pos.mpr hij)).mp hs_le
          linarith
        · have hle : B₁ i j ≤ A i j := not_lt.mp hij
          have hAi0 := nonneg_of_mem_doublyStochasticArray hA i j
          nlinarith
      · simp only [C, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, sum_col_of_mem_doublyStochasticArray hA j,
          sum_col_of_mem_doublyStochasticArray hB₁ j]
        ring
      · simp only [C, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, sum_row_of_mem_doublyStochasticArray hA i,
          sum_row_of_mem_doublyStochasticArray hB₁ i]
        ring
    have hC_sub : C.entrySupport ⊆ A.entrySupport := fun ⟨i, j⟩ hCnz hA0 ↦ by
      have hB10 : B₁ i j = 0 := by by_contra hB1nz; exact @hsub1 (i, j) hB1nz hA0
      exact hCnz (by simp [C, hA0, hB10])
    have hC_p₀ : C p₀.1 p₀.2 = 0 := by
      simp only [C, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, s, ratio]
      have hne0 : B₁ p₀.1 p₀.2 - A p₀.1 p₀.2 ≠ 0 := (sub_pos.mpr hp₀lt).ne'
      field_simp; ring
    refine hmin ⟨C, hC_mem, hC_sub, fun hAC ↦ ?_⟩
    exact absurd (hAC (by simpa [mem_entrySupport] using hAp₀_pos.ne'))
      (by simpa [mem_entrySupport] using hC_p₀)

private lemma int_mul_gcd_of_row_col_sum {A : Matrix α β ℝ} (hacyc : A.supportGraph.IsAcyclic)
    (d : ℕ) (hd_row : ∀ i : α, ∃ q : ℤ, (q : ℝ) * d = ∑ j, A i j)
    (hd_col : ∀ j : β, ∃ p : ℤ, (p : ℝ) * d = ∑ i, A i j) (i : α) (j : β) :
    ∃ z : ℤ, (z : ℝ) * d = A i j := by
  classical
  let isMult (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) * d = x
  let H : SimpleGraph (α ⊕ β) :=
    SimpleGraph.bipartiteOfRel fun a b ↦ A a b ≠ 0 ∧ ¬ isMult (A a b)
  have hH_le : H ≤ A.supportGraph := by
    rintro (a | b) (a' | b') h
    · exact h.elim
    · exact (A.supportGraph_adj_inl_inr a b').mpr h.1
    · exact (A.supportGraph_adj_inr_inl b a').mpr h.1
    · exact h.elim
  by_contra hnot
  have hnz : A i j ≠ 0 := fun h0 ↦ hnot ⟨0, by simp [h0]⟩
  obtain ⟨v, hv⟩ := exists_degree_one_of_isAcyclic_ne_bot (hacyc.anti hH_le)
    ⟨s(.inl i, .inr j), ⟨hnz, hnot⟩⟩
  obtain ⟨w, hadj, hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  cases v with
  | inl a =>
    cases w with
    | inl a' => exact hadj.elim
    | inr b =>
      have hmo : ∀ b' : {b' : β // b' ≠ b}, isMult (A a b'.val) := fun b' ↦ by
        by_cases h0 : A a b'.val = 0
        · exact ⟨0, by simp [h0]⟩
        · by_contra hnm; exact b'.property (Sum.inr.inj (hw _ ⟨h0, hnm⟩))
      choose z hz using hmo
      obtain ⟨q, hq⟩ := hd_row a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hq
      have hsum_other : ∑ b' ∈ Finset.univ.erase b, A a b' =
          (∑ b' ∈ (Finset.univ.erase b).attach,
            (z ⟨b'.val, Finset.ne_of_mem_erase b'.property⟩ : ℝ)) * d := by
        rw [← Finset.sum_attach (Finset.univ.erase b) (fun b' ↦ A a b')]
        have hcongr : ∀ b' ∈ (Finset.univ.erase b).attach,
            A a b'.val = (z ⟨b'.val, Finset.ne_of_mem_erase b'.property⟩ : ℝ) * d :=
          fun b' _ ↦ (hz ⟨b'.val, Finset.ne_of_mem_erase b'.property⟩).symm
        rw [Finset.sum_congr rfl hcongr, Finset.sum_mul]
      refine hadj.2 ⟨q - ∑ b' ∈ (Finset.univ.erase b).attach,
        z ⟨b'.val, Finset.ne_of_mem_erase b'.property⟩, ?_⟩
      push_cast; linarith
  | inr b =>
    cases w with
    | inr b' => exact hadj.elim
    | inl a =>
      have hmo : ∀ a' : {a' : α // a' ≠ a}, isMult (A a'.val b) := fun a' ↦ by
        by_cases h0 : A a'.val b = 0
        · exact ⟨0, by simp [h0]⟩
        · by_contra hnm; exact a'.property (Sum.inl.inj (hw _ ⟨h0, hnm⟩))
      choose z hz using hmo
      obtain ⟨p, hp⟩ := hd_col b
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hp
      have hsum_other : ∑ a' ∈ Finset.univ.erase a, A a' b =
          (∑ a' ∈ (Finset.univ.erase a).attach,
            (z ⟨a'.val, Finset.ne_of_mem_erase a'.property⟩ : ℝ)) * d := by
        rw [← Finset.sum_attach (Finset.univ.erase a) (fun a' ↦ A a' b)]
        have hcongr : ∀ a' ∈ (Finset.univ.erase a).attach,
            A a'.val b = (z ⟨a'.val, Finset.ne_of_mem_erase a'.property⟩ : ℝ) * d :=
          fun a' _ ↦ (hz ⟨a'.val, Finset.ne_of_mem_erase a'.property⟩).symm
        rw [Finset.sum_congr rfl hcongr, Finset.sum_mul]
      refine hadj.2 ⟨p - ∑ a' ∈ (Finset.univ.erase a).attach,
        z ⟨a'.val, Finset.ne_of_mem_erase a'.property⟩, ?_⟩
      push_cast; linarith

/-- Every entry of an extremal `α × β` doubly stochastic array over `ℝ` is a natural-number
multiple of `Nat.gcd (Fintype.card α) (Fintype.card β)`. -/
theorem exists_nat_mul_gcd_eq_of_mem_extremePoints_doublyStochasticArray {A : Matrix α β ℝ}
    (hA : A ∈ (doublyStochasticArray ℝ α β).extremePoints ℝ) (i : α) (j : β) :
    ∃ c : ℕ, (c * Nat.gcd (Fintype.card α) (Fintype.card β) : ℝ) = A i j := by
  let d : ℕ := Nat.gcd (Fintype.card α) (Fintype.card β)
  have hacyc := (mem_extremePoints_doublyStochasticArray_iff_isAcyclic.mp hA).2
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right (Fintype.card α) (Fintype.card β)
  obtain ⟨p, hp⟩ := Nat.gcd_dvd_left (Fintype.card α) (Fintype.card β)
  obtain ⟨z, hz⟩ := int_mul_gcd_of_row_col_sum hacyc d
    (fun i' ↦ ⟨(q : ℤ), by
      rw [sum_row_of_mem_doublyStochasticArray hA.1 i']
      exact_mod_cast (by simpa [mul_comm] using hq.symm : q * d = Fintype.card β)⟩)
    (fun j' ↦ ⟨(p : ℤ), by
      rw [sum_col_of_mem_doublyStochasticArray hA.1 j']
      exact_mod_cast (by simpa [mul_comm] using hp.symm : p * d = Fintype.card α)⟩) i j
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · exact False.elim ((Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_gcd_eq_zero_left hd0)).false i)
  · have hnn : 0 ≤ (z : ℝ) * d := hz.symm ▸ nonneg_of_mem_doublyStochasticArray hA.1 i j
    have hz_nonneg : 0 ≤ z := by
      by_contra hlt
      have hz_neg : (z : ℝ) < 0 := Int.cast_lt_zero.mpr (not_le.mp hlt)
      linarith [mul_neg_of_neg_of_pos hz_neg (Nat.cast_pos.mpr hdpos)]
    lift z to ℕ using hz_nonneg
    exact ⟨z, by simpa [Nat.cast_mul] using hz⟩

end Extremal

section BlockDiag

/-- The canonical `α × (α × Fin k)` block-diagonal doubly stochastic array over `R`, having
entry `Fintype.card α` at `(i, (i, r))` and `0` elsewhere. -/
def blockDiagDoublyStochastic (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ)
    (R : Type*) [Semiring R] : Matrix α (α × Fin k) R :=
  Matrix.of fun i p ↦ if i = p.1 then (Fintype.card α : R) else 0

lemma blockDiagDoublyStochastic_def (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ)
    (R : Type*) [Semiring R] :
    blockDiagDoublyStochastic α k R =
      Matrix.of fun i p ↦ if i = p.1 then (Fintype.card α : R) else 0 := rfl

@[simp, grind =]
theorem blockDiagDoublyStochastic_apply (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ)
    (R : Type*) [Semiring R] (i : α) (p : α × Fin k) :
    blockDiagDoublyStochastic α k R i p = if i = p.1 then (Fintype.card α : R) else 0 := rfl

/-- `Matrix.blockDiagDoublyStochastic α k R` is a doubly stochastic array over any ordered
semiring `R`. -/
theorem blockDiagDoublyStochastic_mem_doublyStochasticArray (α : Type*) [Fintype α]
    [DecidableEq α] (k : ℕ) (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    blockDiagDoublyStochastic α k R ∈ doublyStochasticArray R α (α × Fin k) := by
  refine ⟨fun i p ↦ by rw [blockDiagDoublyStochastic_apply]; split_ifs <;> positivity,
    fun p ↦ ?_, fun i ↦ ?_⟩
  · simp [blockDiagDoublyStochastic_apply]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [blockDiagDoublyStochastic_apply, Finset.sum_ite_eq, Fintype.card_prod, mul_comm]

end BlockDiag

section ExtremalMul

variable {α β : Type*} [Fintype α] [Fintype β]

/-- If `e : β ≃ α × Fin k`, every extremal `α × β` doubly stochastic array over `ℝ` is
permutation equivalent to `(blockDiagDoublyStochastic α k ℝ).submatrix id e`. -/
theorem permEquiv_blockDiag_of_mem_extremePoints_doublyStochasticArray_mul [DecidableEq α]
    {k : ℕ} (e : β ≃ α × Fin k) {A : Matrix α β ℝ}
    (hA : A ∈ (doublyStochasticArray ℝ α β).extremePoints ℝ) :
    A.PermEquiv ((blockDiagDoublyStochastic α k ℝ).submatrix id e) := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · have : IsEmpty β := e.isEmpty
    rw [Subsingleton.elim A ((blockDiagDoublyStochastic α k ℝ).submatrix id e)]
    exact PermEquiv.refl _
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : IsEmpty β := e.isEmpty
      rw [Subsingleton.elim A ((blockDiagDoublyStochastic α 0 ℝ).submatrix id e)]
      exact PermEquiv.refl _
    · have hn_pos : 0 < Fintype.card α := Fintype.card_pos
      have hm_eq : Fintype.card β = k * Fintype.card α := by
        rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, mul_comm]
      have hgcd : Nat.gcd (Fintype.card α) (Fintype.card β) = Fintype.card α := by
        rw [hm_eq]; exact Nat.gcd_eq_left (dvd_mul_left _ _)
      have hmult : ∀ i j, ∃ c : ℕ, (c * Fintype.card α : ℝ) = A i j := fun i j ↦ by
        simpa [hgcd] using exists_nat_mul_gcd_eq_of_mem_extremePoints_doublyStochasticArray hA i j
      choose c hc using hmult
      have hcol_sum : ∀ j, ∑ i, c i j = 1 := fun j ↦ by
        have hsum := sum_col_of_mem_doublyStochasticArray hA.1 j
        have hcast : ((∑ i, c i j : ℕ) * Fintype.card α : ℝ) = (Fintype.card α : ℝ) := by
          simpa [Nat.cast_sum, Finset.sum_mul, hc] using hsum
        have hnat : (∑ i, c i j) * Fintype.card α = 1 * Fintype.card α := by
          exact_mod_cast (by simpa using hcast : ((∑ i, c i j) * Fintype.card α : ℝ) =
            (1 * Fintype.card α : ℝ))
        exact Nat.eq_of_mul_eq_mul_right hn_pos hnat
      have hcol_uniq : ∀ j, ∃! i, c i j = 1 := fun j ↦ by
        have h1 := hcol_sum j
        obtain ⟨i, hi⟩ : ∃ i, c i j ≠ 0 := by
          by_contra h0; push Not at h0; simp [h0] at h1
        have hle1 : c i j ≤ 1 := h1 ▸
          Finset.single_le_sum (fun x _ ↦ Nat.zero_le (c x j)) (Finset.mem_univ i)
        have hci : c i j = 1 := by omega
        refine ⟨i, hci, fun i' hi' ↦ ?_⟩
        by_contra hne
        have hle2 : c i j + c i' j ≤ ∑ x, c x j :=
          Finset.add_le_sum (fun x _ ↦ Nat.zero_le (c x j)) (Finset.mem_univ i)
            (Finset.mem_univ i') (Ne.symm hne)
        omega
      choose r hr_eq hr_uniq using hcol_uniq
      have hA_eq : ∀ i j, A i j = if i = r j then (Fintype.card α : ℝ) else 0 := fun i j ↦ by
        rw [← hc i j]
        by_cases hir : i = r j
        · subst hir; simp [hr_eq j]
        · have hc0 : c i j = 0 := by
            have hle := hcol_sum j
            have h2 := Finset.add_le_sum (fun x _ ↦ Nat.zero_le (c x j))
              (Finset.mem_univ (r j)) (Finset.mem_univ i) (Ne.symm hir)
            rw [hr_eq j, hle] at h2; omega
          simp [hir, hc0]
      have hfiber_card :
          ∀ i : α, (Finset.univ.filter fun j : β ↦ r j = i).card = k := fun i ↦ by
        have hrow := sum_row_of_mem_doublyStochasticArray hA.1 i
        simp_rw [hA_eq i] at hrow
        have hfilt :
            (Finset.univ.filter fun j : β ↦ i = r j) =
              (Finset.univ.filter fun j : β ↦ r j = i) := by
          ext j; simp [eq_comm]
        have hsum_ind :
            (∑ j : β, if i = r j then (Fintype.card α : ℝ) else 0) =
              ((Finset.univ.filter fun j : β ↦ r j = i).card : ℝ) *
                (Fintype.card α : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            hfilt]
        rw [hsum_ind, hm_eq] at hrow
        have hnat : (Finset.univ.filter fun j : β ↦ r j = i).card * Fintype.card α =
            k * Fintype.card α := by exact_mod_cast hrow
        exact Nat.eq_of_mul_eq_mul_right hn_pos hnat
      have he_fiber : ∀ i : α, Nonempty ({j : β // r j = i} ≃ Fin k) := fun i ↦
        Fintype.card_eq.mp (by simpa [Fintype.card_subtype] using hfiber_card i)
      let ψ : β ≃ α × Fin k :=
        (Equiv.sigmaFiberEquiv r).symm.trans
          (Equiv.sigmaCongrRight fun i ↦ (he_fiber i).some) |>.trans
          (Equiv.sigmaEquivProd α (Fin k))
      let τ : Equiv.Perm β := e.trans ψ.symm
      refine ⟨Equiv.refl α, τ, ?_⟩
      ext i j
      simp only [Matrix.submatrix_apply, Equiv.refl_apply, id_eq, blockDiagDoublyStochastic_apply]
      rw [hA_eq]
      have hτ : τ j = ψ.symm (e j) := rfl
      have hψ_fst : ∀ b : β, (ψ b).1 = r b := fun b ↦ by simp [ψ]
      have hrτ : r (τ j) = (e j).1 := by
        rw [hτ, ← hψ_fst (ψ.symm (e j)), Equiv.apply_symm_apply]
      rw [hrτ]

/-- When `Fintype.card β = k * Fintype.card α`, an array `A : Matrix α β ℝ` is an extreme
point of `Matrix.doublyStochasticArray ℝ α β` if and only if
`A ∈ Matrix.doublyStochasticArray ℝ α β` and `A.entrySupport.ncard = Fintype.card β`. -/
theorem mem_extremePoints_doublyStochasticArray_iff_ncard_entrySupport_eq_of_mul
    {k : ℕ} (hcard : Fintype.card β = k * Fintype.card α) {A : Matrix α β ℝ} :
    A ∈ (doublyStochasticArray ℝ α β).extremePoints ℝ ↔
      A ∈ doublyStochasticArray ℝ α β ∧ A.entrySupport.ncard = Fintype.card β := by
  classical
  have e : β ≃ α × Fin k :=
    Fintype.equivOfCardEq (by rw [hcard, Fintype.card_prod, Fintype.card_fin, mul_comm])
  constructor
  · intro hA
    refine ⟨hA.1, ?_⟩
    rcases isEmpty_or_nonempty α with hα | hα
    · have : IsEmpty β := e.isEmpty
      simp [Set.eq_empty_of_isEmpty A.entrySupport, Fintype.card_eq_zero]
    · have hperm := permEquiv_blockDiag_of_mem_extremePoints_doublyStochasticArray_mul e hA
      rw [hperm.ncard_entrySupport_eq]
      change ((blockDiagDoublyStochastic α k ℝ).submatrix
        (Equiv.refl α) e).entrySupport.ncard = _
      rw [ncard_entrySupport_submatrix_equiv]
      have hsupp :
          (blockDiagDoublyStochastic α k ℝ).entrySupport =
            Set.range fun p : α × Fin k ↦ (p.1, p) := by
        ext ⟨i, q⟩
        simp only [mem_entrySupport, blockDiagDoublyStochastic_apply, Set.mem_range]
        have hn0 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        constructor
        · intro h; split_ifs at h with hiq
          · exact ⟨q, by rw [hiq]⟩
          · exact absurd rfl h
        · rintro ⟨p, hp⟩; cases hp; simp [hn0]
      rw [hsupp, Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
        Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, mul_comm, hcard]
  · rintro ⟨hA, hncard⟩
    rcases isEmpty_or_nonempty α with hα | hα
    · have : IsEmpty β := e.isEmpty
      rw [Set.extremePoints_eq_self]; exact hA
    · rw [mem_extremePoints_doublyStochasticArray_iff_minimal_support]
      refine ⟨hA, ?_⟩
      rintro ⟨B, hB, hssub⟩
      have hcol_ne : ∀ j : β, ∃ i : α, (i, j) ∈ B.entrySupport := fun j ↦ by
        by_contra hall; push Not at hall
        have hzero : ∀ i : α, B i j = 0 := fun i ↦ by by_contra hnz; exact hall i hnz
        have hsum := sum_col_of_mem_doublyStochasticArray hB j
        simp [hzero] at hsum
        exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp hsum.symm)
      choose f hf using hcol_ne
      have hle_B : Fintype.card β ≤ B.entrySupport.ncard := by
        have hle := Set.ncard_le_ncard
          (show Set.range (fun j : β ↦ (f j, j)) ⊆ B.entrySupport from
            by rintro _ ⟨j, rfl⟩; exact hf j) (Set.toFinite _)
        rwa [Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
          Nat.card_eq_fintype_card] at hle
      have hlt_B : B.entrySupport.ncard < A.entrySupport.ncard :=
        Set.ncard_lt_ncard hssub (Set.toFinite _)
      omega

end ExtremalMul

/-! ### General support lower bound -/

section SupportLowerBound

/-- **General support lower bound**: for any `α × β` matrix `A` over a characteristic-zero
semiring whose column sums equal `Fintype.card α` and whose row sums equal `Fintype.card β`
(without any nonnegativity hypothesis), at least
`Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β)` entries are
nonzero. -/
theorem card_add_card_sub_gcd_le_ncard_entrySupport {R α β : Type*} [Fintype α] [Fintype β]
    [Semiring R] [CharZero R] {A : Matrix α β R}
    (hcol : ∀ j, ∑ i, A i j = Fintype.card α)
    (hrow : ∀ i, ∑ j, A i j = Fintype.card β) :
    Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β) ≤
      A.entrySupport.ncard := by
  classical
  set n := Fintype.card α
  set m := Fintype.card β
  set d := Nat.gcd n m
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · simp [d, hn0]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simp [d, hm0]
  let G := A.supportGraph
  obtain ⟨F, hFG, hFacyc, hFreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hFcard := hFacyc.ncard_edgeSet_add_card_connectedComponent
  have hcc_eq : Nat.card F.ConnectedComponent = Nat.card G.ConnectedComponent :=
    congrArg (fun rel ↦ Nat.card (Quot rel)) hFreach
  have hEdge_le : F.edgeSet.ncard ≤ A.entrySupport.ncard := by
    rw [← A.ncard_edgeSet_supportGraph]
    exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hFG) (Set.toFinite _)
  have hV_eq : Nat.card (α ⊕ β) = n + m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum]
  have hr_le : Nat.card G.ConnectedComponent ≤ d := by
    let p := n / d
    let q := m / d
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hn_pos
    have hp_eq : d * p = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
    have hq_eq : d * q = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
    have hp_pos : 0 < p := Nat.div_pos (Nat.le_of_dvd hn_pos (Nat.gcd_dvd_left n m)) hd_pos
    have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hd_pos
    have hcomp_bound :
        ∀ c : G.ConnectedComponent,
          p ≤ (Finset.univ.filter fun i : α ↦ G.connectedComponentMk (.inl i) = c).card := by
      intro c
      let U := Finset.univ.filter fun i : α ↦ G.connectedComponentMk (.inl i) = c
      let V := Finset.univ.filter fun j : β ↦ G.connectedComponentMk (.inr j) = c
      have hU_zero : ∀ i ∈ U, ∀ j ∉ V, A i j = 0 := fun i hi j hj ↦ by
        by_contra hnz
        have hsame := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          ((A.supportGraph_adj_inl_inr i j).mpr hnz)
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hsame.symm.trans (Finset.mem_filter.mp hi).2⟩)
      have hV_zero : ∀ j ∈ V, ∀ i ∉ U, A i j = 0 := fun j hj i hi ↦ by
        by_contra hnz
        have hsame := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          ((A.supportGraph_adj_inl_inr i j).mpr hnz)
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hsame.trans (Finset.mem_filter.mp hj).2⟩)
      have hsum1 : ∑ i ∈ U, ∑ j ∈ V, A i j = (U.card * m : ℕ) := by
        have hinner : ∀ i ∈ U, ∑ j ∈ V, A i j = (m : R) := fun i hi ↦ by
          rw [Finset.sum_subset (Finset.subset_univ V) fun j _ hj ↦ hU_zero i hi j hj]
          exact hrow i
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
      have hsum2 : ∑ j ∈ V, ∑ i ∈ U, A i j = (V.card * n : ℕ) := by
        have hinner : ∀ j ∈ V, ∑ i ∈ U, A i j = (n : R) := fun j hj ↦ by
          rw [Finset.sum_subset (Finset.subset_univ U) fun i _ hi ↦ hV_zero j hj i hi]
          exact hcol j
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
      have hnat_eq : U.card * m = V.card * n :=
        Nat.cast_injective (hsum1.symm.trans (Finset.sum_comm.trans hsum2))
      have hcross : U.card * q = V.card * p := by
        have h1 : d * (U.card * q) = d * (V.card * p) := by
          calc d * (U.card * q) = U.card * (d * q) := by ring
            _ = U.card * m := by rw [hq_eq]
            _ = V.card * n := hnat_eq
            _ = V.card * (d * p) := by rw [hp_eq]
            _ = d * (V.card * p) := by ring
        exact Nat.mul_left_cancel hd_pos h1
      have hdvd : p ∣ U.card :=
        hcop.dvd_of_dvd_mul_right ⟨V.card, by rw [hcross, mul_comm]⟩
      have hU_pos : 0 < U.card := by
        obtain ⟨x, hx⟩ := c.nonempty_supp
        cases x with
        | inl i =>
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        | inr j =>
          have hV_pos : 0 < V.card :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
          exact Nat.pos_of_mul_pos_right (by rw [hnat_eq]; exact Nat.mul_pos hV_pos hn_pos)
      exact Nat.le_of_dvd hU_pos hdvd
    have hsum_part :
        ∑ c : G.ConnectedComponent,
            (Finset.univ.filter fun i : α ↦ G.connectedComponentMk (.inl i) = c).card = n := by
      rw [← Finset.card_biUnion]
      · convert Finset.card_univ; ext i; simp
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
          hne ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
    have hmul_le : Nat.card G.ConnectedComponent * p ≤ d * p := by
      rw [Nat.card_eq_fintype_card, hp_eq, ← hsum_part]
      calc (Fintype.card G.ConnectedComponent) * p
          = ∑ _c : G.ConnectedComponent, p := by simp
        _ ≤ ∑ c : G.ConnectedComponent,
              (Finset.univ.filter fun i : α ↦ G.connectedComponentMk (.inl i) = c).card :=
            Finset.sum_le_sum fun c _ ↦ hcomp_bound c
    exact Nat.le_of_mul_le_mul_right hmul_le hp_pos
  omega

end SupportLowerBound

/-! ### Concrete witnesses on `Fin 3 × Fin 4` and `Fin 2 × Fin 2` -/

section Witnesses

/-- Concrete `3 × 4` doubly stochastic array with diagonal `3`s and last column `1`s. -/
def fin34ExtremalLeft : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 3 else if j.val = 3 then 1 else 0

/-- Concrete `3 × 4` doubly stochastic array non-equivalent to `Matrix.fin34ExtremalLeft`. -/
def fin34ExtremalRight : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1 | 0, 3 => 3 | 1, 0 => 2 | 1, 1 => 2 | 2, 1 => 1 | 2, 2 => 3 | _, _ => 0

/-- All-ones `2 × 2` doubly stochastic array, providing a non-extremal witness. -/
def fin22AllOnes : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

/-- `Matrix.fin34ExtremalLeft` belongs to `Matrix.doublyStochasticArray ℝ (Fin 3) (Fin 4)`. -/
lemma fin34ExtremalLeft_mem : fin34ExtremalLeft ∈ doublyStochasticArray ℝ (Fin 3) (Fin 4) := by
  rw [mem_doublyStochasticArray_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [fin34ExtremalLeft]
  · fin_cases j <;> simp [Fin.sum_univ_three, fin34ExtremalLeft]; norm_num
  · fin_cases i <;> simp [Fin.sum_univ_four, fin34ExtremalLeft] <;> norm_num

/-- `Matrix.fin34ExtremalRight` belongs to `Matrix.doublyStochasticArray ℝ (Fin 3) (Fin 4)`. -/
lemma fin34ExtremalRight_mem :
    fin34ExtremalRight ∈ doublyStochasticArray ℝ (Fin 3) (Fin 4) := by
  rw [mem_doublyStochasticArray_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [fin34ExtremalRight]
  · fin_cases j <;> simp [Fin.sum_univ_three, fin34ExtremalRight] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_four, fin34ExtremalRight] <;> norm_num

private lemma extremal_of_card_add_card_sub_gcd {α β : Type*} [Fintype α] [Fintype β]
    {A : Matrix α β ℝ} (hA : A ∈ doublyStochasticArray ℝ α β)
    (hcard : A.entrySupport.ncard =
      Fintype.card α + Fintype.card β - Nat.gcd (Fintype.card α) (Fintype.card β)) :
    A ∈ (doublyStochasticArray ℝ α β).extremePoints ℝ := by
  rw [mem_extremePoints_doublyStochasticArray_iff_minimal_support]
  refine ⟨hA, ?_⟩
  rintro ⟨B, hB, hssub⟩
  have hlb := card_add_card_sub_gcd_le_ncard_entrySupport
    (sum_col_of_mem_doublyStochasticArray hB) (sum_row_of_mem_doublyStochasticArray hB)
  have hlt := Set.ncard_lt_ncard hssub (Set.toFinite _)
  omega

/-- Concrete non-vacuity and non-equivalence witness on `Fin 3 × Fin 4`: both
`Matrix.fin34ExtremalLeft` and `Matrix.fin34ExtremalRight` are extremal doubly stochastic arrays of
minimal support size `6`, yet they are not permutation equivalent. -/
theorem fin34Extremal_witnesses :
    fin34ExtremalLeft ∈ (doublyStochasticArray ℝ (Fin 3) (Fin 4)).extremePoints ℝ ∧
      fin34ExtremalRight ∈ (doublyStochasticArray ℝ (Fin 3) (Fin 4)).extremePoints ℝ ∧
      fin34ExtremalLeft.entrySupport.ncard = 6 ∧
      fin34ExtremalRight.entrySupport.ncard = 6 ∧
      ¬ fin34ExtremalLeft.PermEquiv fin34ExtremalRight := by
  have hS1 : fin34ExtremalLeft.entrySupport =
      ({(0, 0), (1, 1), (2, 2), (0, 3), (1, 3), (2, 3)} : Set (Fin 3 × Fin 4)) := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [mem_entrySupport, fin34ExtremalLeft]
  have hS2 : fin34ExtremalRight.entrySupport =
      ({(0, 0), (0, 3), (1, 0), (1, 1), (2, 1), (2, 2)} : Set (Fin 3 × Fin 4)) := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [mem_entrySupport, fin34ExtremalRight]
  have hc1 : fin34ExtremalLeft.entrySupport.ncard = 6 := by
    rw [hS1]; simp [Set.ncard_insert_of_notMem]
  have hc2 : fin34ExtremalRight.entrySupport.ncard = 6 := by
    rw [hS2]; simp [Set.ncard_insert_of_notMem]
  refine ⟨extremal_of_card_add_card_sub_gcd fin34ExtremalLeft_mem (by simpa using hc1),
    extremal_of_card_add_card_sub_gcd fin34ExtremalRight_mem (by simpa using hc2),
    hc1, hc2, ?_⟩
  rintro ⟨σ, τ, heq⟩
  have hval : fin34ExtremalRight 1 0 = fin34ExtremalLeft (σ 1) (τ 0) :=
    congrArg (fun M : Matrix (Fin 3) (Fin 4) ℝ ↦ M 1 0) heq
  have h2 : fin34ExtremalRight 1 0 = 2 := by norm_num [fin34ExtremalRight]
  rw [h2] at hval
  generalize σ 1 = a at hval; generalize τ 0 = b at hval
  fin_cases a <;> fin_cases b <;> norm_num [fin34ExtremalLeft] at hval

/-- Negative extremality witness on `Fin 2 × Fin 2`: the all-ones matrix lies in
`Matrix.doublyStochasticArray ℝ (Fin 2) (Fin 2)` but is neither acyclic nor an extreme point. -/
theorem fin22AllOnes_not_mem_extremePoints :
    fin22AllOnes ∈ doublyStochasticArray ℝ (Fin 2) (Fin 2) ∧
      ¬ fin22AllOnes.supportGraph.IsAcyclic ∧
      fin22AllOnes ∉ (doublyStochasticArray ℝ (Fin 2) (Fin 2)).extremePoints ℝ := by
  have hmem : fin22AllOnes ∈ doublyStochasticArray ℝ (Fin 2) (Fin 2) := by
    rw [mem_doublyStochasticArray_iff]
    refine ⟨fun _ _ ↦ by norm_num [fin22AllOnes], fun j ↦ ?_, fun i ↦ ?_⟩ <;>
      simp [fin22AllOnes]
  have hnot_acyc : ¬ fin22AllOnes.supportGraph.IsAcyclic := by
    rw [supportGraph_eq_bipartiteOfRel, SimpleGraph.isAcyclic_bipartiteOfRel_iff_no_cycle]
    push Not
    refine ⟨2, le_rfl, id, id, Function.injective_id, Function.injective_id, fun k ↦ ?_⟩
    fin_cases k <;> simp [fin22AllOnes]
  refine ⟨hmem, hnot_acyc, fun hextr ↦ ?_⟩
  exact hnot_acyc (mem_extremePoints_doublyStochasticArray_iff_isAcyclic.mp hextr).2

end Witnesses

end Matrix
