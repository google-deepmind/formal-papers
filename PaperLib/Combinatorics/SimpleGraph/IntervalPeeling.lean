module

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth

/-!
# Minimal-Cover Peeling and Bounded-Forward-Degree Colorings of Interval Families
This module proves that every finite family of nonempty closed intervals `[s v, t v]` in a linear
order with maximum point multiplicity at most `p` admits a proper `(2 * p)`-coloring in which
every interval intersects at most two intervals of each strictly higher color class, proved under
standard Lean axioms. Applying this peeling construction to the bag-occurrence intervals of a path
decomposition converts any finite path decomposition of bag size at most `p` into a path
decomposition in which no bag is contained in its immediate predecessor, equipped with a
bag-injective ranking of at most `2 * p` ranks and forward co-occurrence multiplicity at most `2`
per higher rank.

## Main definitions

* `PaperLib.SimpleGraph.closedIntervalGraph`: endpoint-overlap graph of pairs `(s v, t v)` in a
  preorder (coinciding with `closedIntervalIntersectionGraph` in a linear order with nonempty
  intervals).
* `PaperLib.SimpleGraph.closedIntervalIntersectionGraph`: intersection graph of closed intervals
  `Set.Icc (s v) (t v)` in an arbitrary preorder, factored onto
  `PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph`.
* `PaperLib.SimpleGraph.IsIntervalPeelingChain`: greedy minimal-cover chain of intervals whose
  even- and odd-indexed elements form two independent sets covering the union of the family.
* `PaperLib.SimpleGraph.IsLowForwardIntervalRanking`,
  `PaperLib.SimpleGraph.IsStrictLowForwardIntervalRanking`: proper colorings `ρ : V → Fin r` of a
  closed interval family in which every interval meets at most two intervals of each color
  `j > ρ v` (with explicit finiteness on arbitrary `V` in the strict variant).
* `PaperLib.SimpleGraph.peelIntervalChainList`, `PaperLib.SimpleGraph.peelIntervalRankingList`:
  computable list algorithms computing a greedy peeling chain and a `(2 * p)`-ranking of a finite
  list of natural-number intervals.

## Main results

* `PaperLib.SimpleGraph.IsIntervalPeelingChain.exists_mem_cover`: a peeling chain covers every
  point of every interval in the family, decreasing the maximum point multiplicity by at least `1`.
* `PaperLib.SimpleGraph.IsIntervalPeelingChain.lt_of_add_two_le`: elements at index distance at
  least `2` in a peeling chain are disjoint, so the even and odd sublists are independent sets.
* `PaperLib.SimpleGraph.IsIntervalPeelingChain.index_le_add_two`: every interval in the family
  intersects at most three consecutive elements of a peeling chain, hence at most two of each
  parity.
* `PaperLib.SimpleGraph.exists_isLowForwardIntervalRanking`,
  `PaperLib.SimpleGraph.exists_isStrictLowForwardIntervalRanking`: every finite family of closed
  intervals of maximum point multiplicity at most `p` admits a low-forward-degree ranking with
  `2 * p` colors.
* `PaperLib.SimpleGraph.peelIntervalRankingList_spec`: correctness of the computable list ranking
  algorithm `peelIntervalRankingList`.
* `PaperLib.SimpleGraph.exists_normalized_ranked_pathDecomposition`: every path decomposition of
  a finite graph with bags of size at most `p` admits a path decomposition in which no bag is
  contained in its immediate predecessor (`¬ (X' b ⊆ X' (b - 1))`) and a bag-injective ranking
  `ρ : V → Fin (2 * p)` with at most two co-occurring vertices per strictly higher rank.

## References

* M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*, 2nd ed., Annals of Discrete
  Mathematics 57, Elsevier, 2004, ISBN 978-0-444-51530-8.
* S. V. Pemmaraju, R. Raman, and K. Varadarajan, *Buffer minimization using max-coloring*,
  Proc. 15th ACM-SIAM Symposium on Discrete Algorithms (SODA 2004), 562–571.
* N. S. Narayanaswamy and R. Subhash Babu, *A note on first-fit coloring of interval graphs*,
  Order 25 (2008), no. 1, 49–53, doi:10.1007/s11083-008-9076-6.
* Michael Lampis, *First Order Logic on Pathwidth Revisited Again*, arXiv:2210.09899 (2022)
  (source licensed under CC BY 4.0).

## Tags

interval graph, greedy coloring, minimal cover, path decomposition, vertex ranking -/

public section

namespace PaperLib.SimpleGraph

section ClosedIntervalGraph

variable {V α : Type*} [Preorder α]

/-- The endpoint overlap relation `s u ≤ t v ∧ s v ≤ t u` on endpoint pairs `(s u, t u)` and
`(s v, t v)` in a preorder. Over a linear order with nonempty intervals (`s u ≤ t u` and
`s v ≤ t v`), this is equivalent to `[s u, t u]` and `[s v, t v]` sharing a point; see
`intervalsOverlap_iff_exists_mem`. -/
@[expose]
def IntervalsOverlap (s t : V → α) (u v : V) : Prop :=
  s u ≤ t v ∧ s v ≤ t u

/-- Symmetry of `IntervalsOverlap`. -/
theorem IntervalsOverlap.symm {s t : V → α} {u v : V} (h : IntervalsOverlap s t u v) :
    IntervalsOverlap s t v u :=
  ⟨h.2, h.1⟩

/-- If `x` lies in both `[s u, t u]` and `[s v, t v]`, the intervals overlap. -/
theorem intervalsOverlap_of_mem {s t : V → α} {u v : V} {x : α}
    (hu : s u ≤ x ∧ x ≤ t u) (hv : s v ≤ x ∧ x ≤ t v) : IntervalsOverlap s t u v :=
  ⟨hu.1.trans hv.2, hv.1.trans hu.2⟩

instance instDecidableIntervalsOverlap [DecidableRel ((· ≤ ·) : α → α → Prop)]
    (s t : V → α) (u v : V) : Decidable (IntervalsOverlap s t u v) :=
  inferInstanceAs (Decidable (s u ≤ t v ∧ s v ≤ t u))

/-- The simple graph on `V` joining distinct vertices `u ≠ v` satisfying `IntervalsOverlap s t u v`.
Over a linear order with nonempty intervals (`∀ v, s v ≤ t v`), this is the intersection graph of
the closed intervals `Set.Icc (s v) (t v)`; see `closedIntervalGraph_adj_iff_inter_nonempty` and
`closedIntervalGraph_eq_canonical`. -/
@[expose]
def closedIntervalGraph (s t : V → α) : _root_.SimpleGraph V where
  Adj u v := u ≠ v ∧ IntervalsOverlap s t u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem closedIntervalGraph_adj {s t : V → α} {u v : V} :
    (closedIntervalGraph s t).Adj u v ↔ u ≠ v ∧ IntervalsOverlap s t u v := Iff.rfl

/-- The intersection simple graph of the closed intervals `Set.Icc (s v) (t v)` in an arbitrary
preorder `α`, defined as the canonical `PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph`.
Over a linear order with nonempty intervals (`∀ v, s v ≤ t v`), this coincides with
`closedIntervalGraph s t`. -/
@[expose]
def closedIntervalIntersectionGraph (s t : V → α) : _root_.SimpleGraph V :=
  PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph s t

lemma closedIntervalIntersectionGraph_eq (s t : V → α) :
    closedIntervalIntersectionGraph s t =
      PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph s t := rfl

@[simp]
theorem closedIntervalIntersectionGraph_adj {s t : V → α} {u v : V} :
    (closedIntervalIntersectionGraph s t).Adj u v ↔
      u ≠ v ∧ (Set.Icc (s u) (t u) ∩ Set.Icc (s v) (t v)).Nonempty :=
  PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph_adj

/-- A ranking `ρ : V → Fin r` of a closed interval family `[s v, t v]` has *low forward degree* if
overlapping distinct intervals receive distinct ranks and every interval `v` overlaps at most two
intervals of each strictly higher rank `j > ρ v`. Because `ncard_higher_le` uses `Set.ncard` (which
is `0` on infinite sets), this definition is intended for `[Finite V]`; for arbitrary (possibly
infinite) `V`, see `IsStrictLowForwardIntervalRanking`. -/
structure IsLowForwardIntervalRanking (s t : V → α) {r : ℕ} (ρ : V → Fin r) : Prop where
  /-- Overlapping intervals with the same rank are equal. -/
  eq_of_overlap : ∀ ⦃u v : V⦄, IntervalsOverlap s t u v → ρ u = ρ v → u = v
  /-- Each vertex overlaps at most `2` vertices of any fixed strictly higher rank. -/
  ncard_higher_le : ∀ (v : V) (j : Fin r), ρ v < j →
    {u : V | ρ u = j ∧ IntervalsOverlap s t v u}.ncard ≤ 2

/-- A low-forward-degree interval ranking assigns distinct ranks to adjacent vertices of
`closedIntervalGraph s t` (a proper `r`-coloring). -/
theorem IsLowForwardIntervalRanking.ne_of_adj {s t : V → α} {r : ℕ} {ρ : V → Fin r}
    (hρ : IsLowForwardIntervalRanking s t ρ) {u v : V}
    (hadj : (closedIntervalGraph s t).Adj u v) : ρ u ≠ ρ v :=
  fun heq ↦ hadj.1 (hρ.eq_of_overlap hadj.2 heq)

/-- A low-forward-degree interval ranking assigns distinct ranks to adjacent vertices of
`closedIntervalIntersectionGraph s t` in any preorder `α`. -/
theorem IsLowForwardIntervalRanking.ne_of_adj_intersection {s t : V → α} {r : ℕ} {ρ : V → Fin r}
    (hρ : IsLowForwardIntervalRanking s t ρ) {u v : V}
    (hadj : (closedIntervalIntersectionGraph s t).Adj u v) : ρ u ≠ ρ v := by
  intro heq
  rcases hadj.2 with ⟨_, hu, hv⟩
  exact hadj.1 (hρ.eq_of_overlap (intervalsOverlap_of_mem hu hv) heq)

/-- Extending the codomain of a low-forward-degree ranking via `Fin.castLE` preserves the
property. -/
theorem IsLowForwardIntervalRanking.castLE {s t : V → α} {r r' : ℕ} {ρ : V → Fin r}
    (hρ : IsLowForwardIntervalRanking s t ρ) (hr : r ≤ r') :
    IsLowForwardIntervalRanking s t (fun v ↦ Fin.castLE hr (ρ v)) where
  eq_of_overlap _ _ hov heq :=
    hρ.eq_of_overlap hov (Fin.ext (by simpa using congrArg Fin.val heq))
  ncard_higher_le v j hj := by
    by_cases hjr : j.val < r
    · let j₀ : Fin r := ⟨j.val, hjr⟩
      have hset : {u : V | Fin.castLE hr (ρ u) = j ∧ IntervalsOverlap s t v u} =
          {u : V | ρ u = j₀ ∧ IntervalsOverlap s t v u} := by
        ext u
        simp only [Set.mem_ofPred_eq, Fin.ext_iff, Fin.val_castLE, j₀]
      rw [hset]
      exact hρ.ncard_higher_le v j₀ (Fin.lt_def.mpr hj)
    · have hempty : {u : V | Fin.castLE hr (ρ u) = j ∧ IntervalsOverlap s t v u} = ∅ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro heq
        have hlt : (ρ u).val < r := (ρ u).isLt
        have hval : (ρ u).val = j.val := by simpa using congrArg Fin.val heq
        omega
      simp [hempty]

/-- Strengthened low-forward-degree interval ranking valid for arbitrary (possibly infinite) vertex
types `V`: overlapping distinct intervals receive distinct ranks and, for every `v : V` and every
strictly higher rank `j > ρ v`, the set of rank-`j` intervals overlapping `v` is finite of
cardinality at most `2`. -/
structure IsStrictLowForwardIntervalRanking (s t : V → α) {r : ℕ} (ρ : V → Fin r) : Prop where
  /-- Overlapping intervals with the same rank are equal. -/
  eq_of_overlap : ∀ ⦃u v : V⦄, IntervalsOverlap s t u v → ρ u = ρ v → u = v
  /-- Each vertex overlaps only finitely many vertices of any fixed strictly higher rank. -/
  finite_higher : ∀ (v : V) (j : Fin r), ρ v < j →
    {u : V | ρ u = j ∧ IntervalsOverlap s t v u}.Finite
  /-- Each vertex overlaps at most `2` vertices of any fixed strictly higher rank. -/
  ncard_higher_le : ∀ (v : V) (j : Fin r), ρ v < j →
    {u : V | ρ u = j ∧ IntervalsOverlap s t v u}.ncard ≤ 2

/-- Every strict low-forward-degree interval ranking is a low-forward-degree interval ranking. -/
theorem IsStrictLowForwardIntervalRanking.toIsLowForwardIntervalRanking {s t : V → α} {r : ℕ}
    {ρ : V → Fin r} (hρ : IsStrictLowForwardIntervalRanking s t ρ) :
    IsLowForwardIntervalRanking s t ρ :=
  ⟨hρ.eq_of_overlap, hρ.ncard_higher_le⟩

/-- On a finite vertex type `V`, every `IsLowForwardIntervalRanking` is automatically strict. -/
theorem IsLowForwardIntervalRanking.toStrict [Finite V] {s t : V → α} {r : ℕ} {ρ : V → Fin r}
    (hρ : IsLowForwardIntervalRanking s t ρ) : IsStrictLowForwardIntervalRanking s t ρ :=
  ⟨hρ.eq_of_overlap, fun _ _ _ ↦ Set.toFinite _, hρ.ncard_higher_le⟩

/-- On a finite vertex type `V`, `IsStrictLowForwardIntervalRanking` and
`IsLowForwardIntervalRanking` are equivalent. -/
theorem isStrictLowForwardIntervalRanking_iff [Finite V] {s t : V → α} {r : ℕ} {ρ : V → Fin r} :
    IsStrictLowForwardIntervalRanking s t ρ ↔ IsLowForwardIntervalRanking s t ρ :=
  ⟨IsStrictLowForwardIntervalRanking.toIsLowForwardIntervalRanking,
    IsLowForwardIntervalRanking.toStrict⟩

/-- A strict low-forward-degree interval ranking assigns distinct ranks to adjacent vertices of
`closedIntervalGraph s t`. -/
theorem IsStrictLowForwardIntervalRanking.ne_of_adj {s t : V → α} {r : ℕ} {ρ : V → Fin r}
    (hρ : IsStrictLowForwardIntervalRanking s t ρ) {u v : V}
    (hadj : (closedIntervalGraph s t).Adj u v) : ρ u ≠ ρ v :=
  hρ.toIsLowForwardIntervalRanking.ne_of_adj hadj

/-- A strict low-forward-degree interval ranking assigns distinct ranks to adjacent vertices of
`closedIntervalIntersectionGraph s t` in any preorder `α`. -/
theorem IsStrictLowForwardIntervalRanking.ne_of_adj_intersection {s t : V → α} {r : ℕ}
    {ρ : V → Fin r} (hρ : IsStrictLowForwardIntervalRanking s t ρ) {u v : V}
    (hadj : (closedIntervalIntersectionGraph s t).Adj u v) : ρ u ≠ ρ v :=
  hρ.toIsLowForwardIntervalRanking.ne_of_adj_intersection hadj

/-- Extending the codomain of a strict low-forward-degree ranking via `Fin.castLE` preserves the
property on arbitrary vertex types `V`. -/
theorem IsStrictLowForwardIntervalRanking.castLE {s t : V → α} {r r' : ℕ} {ρ : V → Fin r}
    (hρ : IsStrictLowForwardIntervalRanking s t ρ) (hr : r ≤ r') :
    IsStrictLowForwardIntervalRanking s t (fun v ↦ Fin.castLE hr (ρ v)) where
  eq_of_overlap := (hρ.toIsLowForwardIntervalRanking.castLE hr).eq_of_overlap
  finite_higher v j hj := by
    by_cases hjr : j.val < r
    · let j₀ : Fin r := ⟨j.val, hjr⟩
      have hset : {u : V | Fin.castLE hr (ρ u) = j ∧ IntervalsOverlap s t v u} =
          {u : V | ρ u = j₀ ∧ IntervalsOverlap s t v u} := by
        ext u
        simp only [Set.mem_ofPred_eq, Fin.ext_iff, Fin.val_castLE, j₀]
      rw [hset]
      exact hρ.finite_higher v j₀ (Fin.lt_def.mpr hj)
    · have hempty : {u : V | Fin.castLE hr (ρ u) = j ∧ IntervalsOverlap s t v u} = ∅ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro heq
        have hlt : (ρ u).val < r := (ρ u).isLt
        have hval : (ρ u).val = j.val := by simpa using congrArg Fin.val heq
        omega
      rw [hempty]
      exact Set.finite_empty
  ncard_higher_le := (hρ.toIsLowForwardIntervalRanking.castLE hr).ncard_higher_le

end ClosedIntervalGraph

section LinearOrderIntervals

variable {V α : Type*} [LinearOrder α]

/-- In a linear order, two nonempty closed intervals `[s u, t u]` and `[s v, t v]` satisfy
`IntervalsOverlap s t u v` if and only if they share a common point. -/
theorem intervalsOverlap_iff_exists_mem {s t : V → α} {u v : V}
    (hu : s u ≤ t u) (hv : s v ≤ t v) :
    IntervalsOverlap s t u v ↔ ∃ x : α, s u ≤ x ∧ x ≤ t u ∧ s v ≤ x ∧ x ≤ t v := by
  constructor
  · intro ⟨huv, hvu⟩
    exact ⟨max (s u) (s v), le_max_left _ _, max_le hu hvu, le_max_right _ _, max_le huv hv⟩
  · rintro ⟨x, hsu, htu, hsv, htv⟩
    exact intervalsOverlap_of_mem ⟨hsu, htu⟩ ⟨hsv, htv⟩

/-- Over a linear order with nonempty intervals, adjacency in `closedIntervalGraph s t` is
equivalent to distinctness together with nonempty intersection of `Set.Icc (s u) (t u)` and
`Set.Icc (s v) (t v)`. -/
theorem closedIntervalGraph_adj_iff_inter_nonempty {s t : V → α}
    (hle : ∀ v : V, s v ≤ t v) {u v : V} :
    (closedIntervalGraph s t).Adj u v ↔
      u ≠ v ∧ (Set.Icc (s u) (t u) ∩ Set.Icc (s v) (t v)).Nonempty := by
  rw [closedIntervalGraph_adj, intervalsOverlap_iff_exists_mem (hle u) (hle v)]
  exact ⟨fun ⟨h, x, a, b, c, d⟩ ↦ ⟨h, x, ⟨a, b⟩, ⟨c, d⟩⟩,
    fun ⟨h, x, ⟨a, b⟩, ⟨c, d⟩⟩ ↦ ⟨h, x, a, b, c, d⟩⟩

/-- Over a linear order with nonempty intervals, `closedIntervalIntersectionGraph s t` coincides
with `closedIntervalGraph s t`. -/
theorem closedIntervalIntersectionGraph_eq_closedIntervalGraph {s t : V → α}
    (hle : ∀ v : V, s v ≤ t v) :
    closedIntervalIntersectionGraph s t = closedIntervalGraph s t := by
  ext u v; rw [closedIntervalIntersectionGraph_adj, closedIntervalGraph_adj_iff_inter_nonempty hle]

/-- Over a linear order with nonempty intervals, `PaperLib.SimpleGraph.closedIntervalGraph s t`
coincides with `PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph s t`. -/
theorem closedIntervalGraph_eq_canonical {s t : V → α} (hle : ∀ v : V, s v ≤ t v) :
    closedIntervalGraph s t = PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph s t :=
  (closedIntervalIntersectionGraph_eq_closedIntervalGraph hle).symm

end LinearOrderIntervals

/-! ### Greedy minimal-cover peeling chains -/

section PeelingChain

variable {V α : Type*} [LinearOrder α]

/-- A list `c : List V` is a *greedy interval peeling chain* for `U : Finset V` with endpoints
`s, t : V → α` if `c` is nonempty with entries in `U` having strictly increasing right endpoints,
starts at a minimum left endpoint, ends at a maximum right endpoint, and at each step either
maximizes `t` among intervals overlapping `t c[k]` or (when none overlaps) starts at a minimum
left endpoint among intervals extending past `t c[k]`. -/
structure IsIntervalPeelingChain (U : Finset V) (s t : V → α) (c : List V) : Prop where
  /-- The chain is nonempty. -/
  ne_nil : c ≠ []
  /-- Every entry belongs to `U`. -/
  mem_of_mem : ∀ v ∈ c, v ∈ U
  /-- Right endpoints strictly increase along the chain. -/
  right_strictMono : ∀ ⦃a b : ℕ⦄ (ha : a < c.length) (hb : b < c.length),
    a < b → t c[a] < t c[b]
  /-- The first entry achieves the minimum left endpoint in `U`. -/
  first_left_le : ∀ u ∈ U, s (c[0]'(List.length_pos_of_ne_nil ne_nil)) ≤ s u
  /-- The last entry achieves the maximum right endpoint in `U`. -/
  le_last_right : ∀ u ∈ U, t u ≤ t (c.getLast ne_nil)
  /-- Greedy transition law from `c[k]` to `c[k + 1]`. -/
  step_spec : ∀ (k : ℕ) (hk : k + 1 < c.length),
    (s c[k + 1] ≤ t c[k] ∧ ∀ u ∈ U, s u ≤ t c[k] → t u ≤ t c[k + 1]) ∨
    ((∀ u ∈ U, t c[k] < t u → t c[k] < s u) ∧
      ∀ u ∈ U, t c[k] < t u → s c[k + 1] ≤ s u)

namespace IsIntervalPeelingChain

variable {U : Finset V} {s t : V → α} {c : List V}

/-- Every entry of a peeling chain is distinct. -/
theorem nodup (hc : IsIntervalPeelingChain U s t c) : c.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd (congrArg t hab) (hc.right_strictMono ha hb hlt).ne
  · rfl
  · exact absurd (congrArg t hab) (hc.right_strictMono hb ha hgt).ne'

/-- Any interval of `U` starting at or before `t c[k]` finishes at or before `t c[k + 1]`. -/
theorem right_le_succ (hc : IsIntervalPeelingChain U s t c) {k : ℕ} (hk : k + 1 < c.length)
    {u : V} (hu : u ∈ U) (hsu : s u ≤ t c[k]) : t u ≤ t c[k + 1] := by
  rcases hc.step_spec k hk with ⟨_, hmax⟩ | ⟨hgap, _⟩
  · exact hmax u hu hsu
  · by_contra hlt
    push Not at hlt
    have hprev : t c[k] < t u := (hc.right_strictMono (by omega) hk (by omega)).trans hlt
    exact not_lt_of_ge hsu (hgap u hu hprev)

/-- Entries at index distance at least `2` have strictly separated intervals `t c[a] < s c[b]`. -/
theorem lt_of_add_two_le (hc : IsIntervalPeelingChain U s t c) {a b : ℕ}
    (hab : a + 2 ≤ b) (hb : b < c.length) : t c[a] < s c[b] := by
  by_contra hle
  push Not at hle
  have hcb : c[b] ∈ U := hc.mem_of_mem _ (List.getElem_mem hb)
  have h1 : t c[b] ≤ t c[a + 1] := hc.right_le_succ (by omega) hcb hle
  have h2 : t c[a + 1] < t c[b] := hc.right_strictMono (by omega) hb (by omega)
  exact not_lt_of_ge h1 h2

/-- Entries of equal parity in a peeling chain are pairwise non-overlapping. -/
theorem eq_of_overlap_of_mod_eq' (hc : IsIntervalPeelingChain U s t c)
    {a b : ℕ} (ha : a < c.length) (hb : b < c.length)
    (hmod : a % 2 = b % 2) (hov : IntervalsOverlap s t c[a] c[b]) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hsep := hc.lt_of_add_two_le (a := a) (b := b) (by omega) hb
    exact absurd hov.2 (not_le_of_gt hsep)
  · rfl
  · have hsep := hc.lt_of_add_two_le (a := b) (b := a) (by omega) ha
    exact absurd hov.1 (not_le_of_gt hsep)

/-- Entries of equal parity in a peeling chain are pairwise non-overlapping.
This compatibility wrapper retains an unused endpoint-ordering hypothesis; see
`eq_of_overlap_of_mod_eq'` for the hypothesis-free version. -/
theorem eq_of_overlap_of_mod_eq (hc : IsIntervalPeelingChain U s t c)
    (_ : ∀ v ∈ U, s v ≤ t v) {a b : ℕ} (ha : a < c.length) (hb : b < c.length)
    (hmod : a % 2 = b % 2) (hov : IntervalsOverlap s t c[a] c[b]) : a = b :=
  hc.eq_of_overlap_of_mod_eq' ha hb hmod hov

/-- Every interval `u ∈ U` overlaps indices of `c` spanning at most three consecutive positions. -/
theorem index_le_add_two (hc : IsIntervalPeelingChain U s t c) {u : V} (hu : u ∈ U)
    {a b : ℕ} (ha : a < c.length) (hb : b < c.length)
    (hova : IntervalsOverlap s t u c[a]) (hovb : IntervalsOverlap s t u c[b]) :
    b ≤ a + 2 := by
  by_contra hgt
  have h1 : t u ≤ t c[a + 1] := hc.right_le_succ (by omega) hu hova.1
  have h2 : t c[a + 1] < s c[b] := hc.lt_of_add_two_le (a := a + 1) (b := b) (by omega) hb
  exact not_le_of_gt (h1.trans_lt h2) hovb.2

/-- A peeling chain overlaps every `u ∈ U` in at most two entries of any given parity `ε`. -/
theorem card_parity_overlap_le_two (hc : IsIntervalPeelingChain U s t c) {u : V} (hu : u ∈ U)
    (ε : ℕ) :
    ((Finset.univ : Finset (Fin c.length)).filter
      fun k ↦ k.val % 2 = ε ∧ IntervalsOverlap s t u c[k.val]).card ≤ 2 := by
  set S := (Finset.univ : Finset (Fin c.length)).filter
    fun k ↦ k.val % 2 = ε ∧ IntervalsOverlap s t u c[k.val]
  rcases S.eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · let k₀ : Fin c.length := S.min' hne
    have hk₀ : k₀ ∈ S := Finset.min'_mem S hne
    have hk₀_prop := (Finset.mem_filter.mp hk₀).2
    have hsub : S.image Fin.val ⊆ {k₀.val, k₀.val + 2} := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hmin : k₀.val ≤ k.val := S.min'_le k hk
      have hk_prop := (Finset.mem_filter.mp hk).2
      have hmax : k.val ≤ k₀.val + 2 :=
        hc.index_le_add_two hu k₀.isLt k.isLt hk₀_prop.2 hk_prop.2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc S.card = (S.image Fin.val).card :=
          (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ ({k₀.val, k₀.val + 2} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

/-- Every point covered by some `u ∈ U` is covered by some entry of the peeling chain. -/
theorem exists_mem_cover (hc : IsIntervalPeelingChain U s t c) {u : V} (hu : u ∈ U)
    {x : α} (hsx : s u ≤ x) (hxt : x ≤ t u) :
    ∃ (k : ℕ) (hk : k < c.length), s c[k] ≤ x ∧ x ≤ t c[k] := by
  classical
  have hlen_pos : 0 < c.length := List.length_pos_of_ne_nil hc.ne_nil
  have hlast_idx : c.getLast hc.ne_nil = c[c.length - 1]'(by omega) :=
    List.getLast_eq_getElem hc.ne_nil
  have hex : ∃ k : ℕ, ∃ hk : k < c.length, x ≤ t c[k] :=
    ⟨c.length - 1, by omega, hxt.trans (hlast_idx ▸ hc.le_last_right u hu)⟩
  let k := Nat.find hex
  obtain ⟨hk_lt, hk_le⟩ : ∃ hk : k < c.length, x ≤ t c[k] := Nat.find_spec hex
  refine ⟨k, hk_lt, ?_, hk_le⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp only [hk0]
    exact (hc.first_left_le u hu).trans hsx
  · have hprev_not : ¬ (∃ hk : k - 1 < c.length, x ≤ t c[k - 1]) :=
      Nat.find_min hex (Nat.sub_lt hkpos Nat.one_pos)
    have hprev_lt : t (c[k - 1]'(by omega)) < x :=
      lt_of_not_ge fun hle ↦ hprev_not ⟨by omega, hle⟩
    have hstep := hc.step_spec (k - 1) (by omega)
    have hkeq : k - 1 + 1 = k := by omega
    rcases hstep with ⟨hov, _⟩ | ⟨_, hmin⟩
    · have hov' : s (c[k]'hk_lt) ≤ t (c[k - 1]'(by omega)) := by simpa only [hkeq] using hov
      exact hov'.trans hprev_lt.le
    · have hmin' : s (c[k]'hk_lt) ≤ s u := by
        simpa only [hkeq] using hmin u hu (hprev_lt.trans_le hxt)
      exact hmin'.trans hsx

end IsIntervalPeelingChain

/-- Auxiliary builder extending a partial peeling chain until the maximum right endpoint is
reached. -/
private noncomputable def buildPeelingTail (U : Finset V) (s t : V → α) :
    ℕ → V → List V
  | 0, _ => []
  | fuel + 1, last => by
    classical
    let R := U.filter fun u ↦ t last < t u
    exact if hR : R.Nonempty then
      let Rov := R.filter fun u ↦ s u ≤ t last
      let next : V :=
        if hRov : Rov.Nonempty then
          (Rov.exists_max_image t hRov).choose
        else
          (R.exists_min_image s hR).choose
      next :: buildPeelingTail U s t fuel next
    else []

private lemma buildPeelingTail_spec (U : Finset V) (s t : V → α) :
    ∀ (fuel : ℕ) (last : V), last ∈ U →
      (U.filter fun u ↦ t last < t u).card ≤ fuel →
      let tail := buildPeelingTail U s t fuel last
      let c := last :: tail
      (∀ v ∈ tail, v ∈ U) ∧
      (∀ ⦃a b : ℕ⦄ (ha : a < c.length) (hb : b < c.length), a < b → t c[a] < t c[b]) ∧
      (∀ u ∈ U, t u ≤ t (c.getLast (List.cons_ne_nil _ _))) ∧
      (∀ (k : ℕ) (hk : k + 1 < c.length),
        (s c[k + 1] ≤ t c[k] ∧ ∀ u ∈ U, s u ≤ t c[k] → t u ≤ t c[k + 1]) ∨
        ((∀ u ∈ U, t c[k] < t u → t c[k] < s u) ∧
          ∀ u ∈ U, t c[k] < t u → s c[k + 1] ≤ s u)) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro last _ hcard
    have hR : (U.filter fun u ↦ t last < t u) = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨by simp [buildPeelingTail], ?_, ?_, ?_⟩
    · intro a b ha hb hab
      simp only [buildPeelingTail, List.length_singleton] at ha hb
      omega
    · intro u hu
      simp only [buildPeelingTail, List.getLast_singleton]
      by_contra hlt
      push Not at hlt
      have hmem : u ∈ U.filter fun w ↦ t last < t w := Finset.mem_filter.mpr ⟨hu, hlt⟩
      simp [hR] at hmem
    · intro k hk
      simp only [buildPeelingTail, List.length_singleton] at hk
      omega
  | succ fuel ih =>
    intro last hlast hcard
    let R := U.filter fun u ↦ t last < t u
    by_cases hR : R.Nonempty
    · let Rov := R.filter fun u ↦ s u ≤ t last
      let next : V :=
        if hRov : Rov.Nonempty then
          (Rov.exists_max_image t hRov).choose
        else
          (R.exists_min_image s hR).choose
      have htail_eq : buildPeelingTail U s t (fuel + 1) last =
          next :: buildPeelingTail U s t fuel next := by
        simp only [buildPeelingTail, dite_eq_left hR, R, Rov, next]
      have hnext_R : next ∈ R ∧
          ((s next ≤ t last ∧ ∀ u ∈ U, s u ≤ t last → t u ≤ t next) ∨
           ((∀ u ∈ U, t last < t u → t last < s u) ∧
             ∀ u ∈ U, t last < t u → s next ≤ s u)) := by
        by_cases hRov : Rov.Nonempty
        · have hspec := (Rov.exists_max_image t hRov).choose_spec
          have hnx : next = (Rov.exists_max_image t hRov).choose := dite_eq_left hRov
          rw [← hnx] at hspec
          have hmemR := (Finset.mem_filter.mp hspec.1).1
          have hsle := (Finset.mem_filter.mp hspec.1).2
          have htlt := (Finset.mem_filter.mp hmemR).2
          refine ⟨hmemR, Or.inl ⟨hsle, fun u hu hsu ↦ ?_⟩⟩
          by_cases htu : t last < t u
          · exact hspec.2 u (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu, htu⟩, hsu⟩)
          · exact (le_of_not_gt htu).trans htlt.le
        · have hspec := (R.exists_min_image s hR).choose_spec
          have hnx : next = (R.exists_min_image s hR).choose := dite_eq_right hRov
          rw [← hnx] at hspec
          refine ⟨hspec.1, Or.inr ⟨fun u hu htu ↦ ?_, fun u hu htu ↦ ?_⟩⟩
          · by_contra hle
            exact hRov ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu, htu⟩,
              le_of_not_gt hle⟩⟩
          · exact hspec.2 u (Finset.mem_filter.mpr ⟨hu, htu⟩)
      have hnext_U : next ∈ U := (Finset.mem_filter.mp hnext_R.1).1
      have hnext_lt : t last < t next := (Finset.mem_filter.mp hnext_R.1).2
      have hssub : (U.filter fun u ↦ t next < t u) ⊂ R := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩
        · have ⟨huU, htu⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨huU, hnext_lt.trans htu⟩
        · have : next ∈ U.filter fun u ↦ t next < t u := heq ▸ hnext_R.1
          exact lt_irrefl _ (Finset.mem_filter.mp this).2
      have hcard' : (U.filter fun u ↦ t next < t u).card ≤ fuel :=
        Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hcard)
      obtain ⟨hmem_ih, hmono_ih, hlast_ih, hstep_ih⟩ := ih next hnext_U hcard'
      simp only [htail_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hnext_U
        · exact hmem_ih v hv'
      · intro a b ha hb hab
        cases a with
        | zero =>
          cases b with
          | zero => omega
          | succ b' =>
            have hb' : b' < (next :: buildPeelingTail U s t fuel next).length :=
              Nat.lt_of_succ_lt_succ hb
            rcases Nat.eq_zero_or_pos b' with rfl | hbpos
            · exact hnext_lt
            · exact hnext_lt.trans (hmono_ih (by simp) hb' hbpos)
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            exact hmono_ih (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) (by omega)
      · intro u hu
        simpa only [List.getLast_cons (List.cons_ne_nil _ _)] using hlast_ih u hu
      · intro k hk
        cases k with
        | zero => exact hnext_R.2
        | succ k' => exact hstep_ih k' (Nat.lt_of_succ_lt_succ hk)
    · have htail_eq : buildPeelingTail U s t (fuel + 1) last = [] := by
        simp only [buildPeelingTail, dite_eq_right hR, R]
      have hRemp : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
      simp only [htail_eq]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · intro a b ha hb hab
        simp only [List.length_singleton] at ha hb
        omega
      · intro u hu
        simp only [List.getLast_singleton]
        by_contra hlt
        have : u ∈ R := Finset.mem_filter.mpr ⟨hu, lt_of_not_ge hlt⟩
        simp [hRemp] at this
      · intro k hk
        simp only [List.length_singleton] at hk
        omega

/-- Every nonempty finite set of intervals in a linear order admits a greedy peeling chain. -/
theorem exists_isIntervalPeelingChain {U : Finset V} (hU : U.Nonempty) (s t : V → α) :
    ∃ c : List V, IsIntervalPeelingChain U s t c := by
  obtain ⟨v₀, hv₀, hmin⟩ := U.exists_min_image s hU
  have hcard : (U.filter fun u ↦ t v₀ < t u).card ≤ U.card := Finset.card_filter_le _ _
  obtain ⟨hmem, hmono, hlast, hstep⟩ := buildPeelingTail_spec U s t U.card v₀ hv₀ hcard
  refine ⟨v₀ :: buildPeelingTail U s t U.card v₀,
    List.cons_ne_nil _ _, ?_, hmono, hmin, hlast, hstep⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv'
  · exact hv₀
  · exact hmem v hv'

/-- Auxiliary theorem on a finite subset `U : Finset V` with point multiplicity at most `p`. -/
private lemma exists_lowForwardRanking_finset (s t : V → α) :
    ∀ (p : ℕ) (U : Finset V),
      (∀ v ∈ U, s v ≤ t v) →
      (∀ x : α, (by classical exact (U.filter fun v ↦ s v ≤ x ∧ x ≤ t v).card) ≤ p) →
      ∃ ρ : V → ℕ,
        (∀ u ∈ U, ρ u < 2 * p) ∧
        (∀ ⦃u v : V⦄, u ∈ U → v ∈ U → IntervalsOverlap s t u v → ρ u = ρ v → u = v) ∧
        (∀ v ∈ U, ∀ j < 2 * p, ρ v < j →
          (by classical exact (U.filter fun u ↦ ρ u = j ∧ IntervalsOverlap s t v u).card) ≤ 2) := by
  classical
  intro p
  induction p with
  | zero =>
    intro U hle hmult
    have hU : U = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hpos : 1 ≤ (U.filter fun u ↦ s u ≤ s v ∧ s v ≤ t u).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, le_rfl, hle v hv⟩⟩
      exact absurd (hpos.trans (hmult (s v))) (by omega)
    subst hU
    exact ⟨fun _ ↦ 0, by simp, by simp, by simp⟩
  | succ p ih =>
    intro U hle hmult
    rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨fun _ ↦ 0, by simp, by simp, by simp⟩
    obtain ⟨c, hc⟩ := exists_isIntervalPeelingChain hU s t
    let M : Finset V := c.toFinset
    let U' : Finset V := U \ M
    have hle' : ∀ v ∈ U', s v ≤ t v := fun v hv ↦ hle v (Finset.sdiff_subset hv)
    have hmult' : ∀ x : α, (U'.filter fun v ↦ s v ≤ x ∧ x ≤ t v).card ≤ p := by
      intro x
      set S' := U'.filter fun v ↦ s v ≤ x ∧ x ≤ t v
      rcases S'.eq_empty_or_nonempty with hemp | hne
      · simp [hemp]
      · obtain ⟨u, hu⟩ := hne
        have ⟨huU', hsx, hxt⟩ := Finset.mem_filter.mp hu
        have huU : u ∈ U := Finset.sdiff_subset huU'
        obtain ⟨k, hk, hck⟩ := hc.exists_mem_cover huU hsx hxt
        have hckU : c[k] ∈ U := hc.mem_of_mem _ (List.getElem_mem hk)
        have hck_not : c[k] ∉ S' := fun hmem ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2
            (List.mem_toFinset.mpr (List.getElem_mem hk))
        have hsub : insert c[k] S' ⊆ U.filter fun v ↦ s v ≤ x ∧ x ≤ t v := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_filter.mpr ⟨hckU, hck⟩
          · have ⟨hwU', hwx⟩ := Finset.mem_filter.mp hw'
            exact Finset.mem_filter.mpr ⟨Finset.sdiff_subset hwU', hwx⟩
        have hcard := (Finset.card_le_card hsub).trans (hmult x)
        rw [Finset.card_insert_of_notMem hck_not] at hcard
        omega
    obtain ⟨ρ', hlt_ρ', hinj', hdeg'⟩ := ih U' hle' hmult'
    let idxOf (v : V) : ℕ := c.idxOf v
    let ρ (v : V) : ℕ :=
      if v ∈ M then 2 * p + idxOf v % 2 else ρ' v
    have hidx_lt {v : V} (hv : v ∈ M) : idxOf v < c.length :=
      List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hv)
    have hget_idx {v : V} (hv : v ∈ M) : c[idxOf v]'(hidx_lt hv) = v :=
      List.getElem_idxOf (hidx_lt hv)
    have hparity_card (v : V) (hv : v ∈ U) (ε : ℕ) :
        (U.filter fun u ↦ u ∈ M ∧ idxOf u % 2 = ε ∧ IntervalsOverlap s t v u).card ≤ 2 := by
      set A := U.filter fun u ↦ u ∈ M ∧ idxOf u % 2 = ε ∧ IntervalsOverlap s t v u
      set B := (Finset.univ : Finset (Fin c.length)).filter
        fun k ↦ k.val % 2 = ε ∧ IntervalsOverlap s t v c[k.val]
      have hcard_le : A.card ≤ B.card := by
        refine Finset.card_le_card_of_injOn
          (fun u ↦ if hu : u ∈ M then ⟨idxOf u, hidx_lt hu⟩ else ⟨0,
            List.length_pos_of_ne_nil hc.ne_nil⟩)
          (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
        · have ⟨_, huM, hmod, hov⟩ := Finset.mem_filter.mp hu
          simp only [Finset.mem_coe, dite_eq_left huM, B, Finset.mem_filter, Finset.mem_univ,
            true_and, hget_idx huM]
          exact ⟨hmod, hov⟩
        · have hu₁M := (Finset.mem_filter.mp hu₁).2.1
          have hu₂M := (Finset.mem_filter.mp hu₂).2.1
          simp only [dite_eq_left hu₁M, dite_eq_left hu₂M, Fin.ext_iff] at heq
          calc u₁ = c[idxOf u₁]'(hidx_lt hu₁M) := (hget_idx hu₁M).symm
            _ = c[idxOf u₂]'(hidx_lt hu₂M) := by simp [heq]
            _ = u₂ := hget_idx hu₂M
      exact hcard_le.trans (hc.card_parity_overlap_le_two hv ε)
    refine ⟨ρ, fun u hu ↦ ?_, ?_, ?_⟩
    · by_cases huM : u ∈ M
      · simp only [ρ, ite_eq_left huM]; omega
      · have := hlt_ρ' u (Finset.mem_sdiff.mpr ⟨hu, huM⟩)
        simp only [ρ, ite_eq_right huM]; omega
    · intro u v hu hv hov heq
      by_cases huM : u ∈ M <;> by_cases hvM : v ∈ M
      · simp only [ρ, ite_eq_left huM, ite_eq_left hvM] at heq
        have hmod : idxOf u % 2 = idxOf v % 2 := by omega
        have hov' : IntervalsOverlap s t (c[idxOf u]'(hidx_lt huM))
            (c[idxOf v]'(hidx_lt hvM)) := by
          rwa [hget_idx huM, hget_idx hvM]
        have hidx_eq := hc.eq_of_overlap_of_mod_eq' (hidx_lt huM) (hidx_lt hvM) hmod hov'
        calc u = c[idxOf u]'(hidx_lt huM) := (hget_idx huM).symm
          _ = c[idxOf v]'(hidx_lt hvM) := by simp [hidx_eq]
          _ = v := hget_idx hvM
      · simp only [ρ, ite_eq_left huM, ite_eq_right hvM] at heq
        have := hlt_ρ' v (Finset.mem_sdiff.mpr ⟨hv, hvM⟩); omega
      · simp only [ρ, ite_eq_right huM, ite_eq_left hvM] at heq
        have := hlt_ρ' u (Finset.mem_sdiff.mpr ⟨hu, huM⟩); omega
      · simp only [ρ, ite_eq_right huM, ite_eq_right hvM] at heq
        exact hinj' (Finset.mem_sdiff.mpr ⟨hu, huM⟩) (Finset.mem_sdiff.mpr ⟨hv, hvM⟩) hov heq
    · intro v hv j hj_bound hj
      by_cases hj_low : j < 2 * p
      · have hvM : v ∉ M := by
          intro hvM
          simp only [ρ, ite_eq_left hvM] at hj; omega
        have hlt' : ρ' v < j := by simpa only [ρ, ite_eq_right hvM] using hj
        have hsub : (U.filter fun u ↦ ρ u = j ∧ IntervalsOverlap s t v u) ⊆
            U'.filter fun u ↦ ρ' u = j ∧ IntervalsOverlap s t v u := by
          intro u hu
          have ⟨huU, hρu, hov⟩ := Finset.mem_filter.mp hu
          have huM : u ∉ M := fun hm ↦ by simp only [ρ, ite_eq_left hm] at hρu; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huU, huM⟩, ?_, hov⟩
          simpa only [ρ, ite_eq_right huM] using hρu
        exact (Finset.card_le_card hsub).trans
          (hdeg' v (Finset.mem_sdiff.mpr ⟨hv, hvM⟩) j hj_low hlt')
      · let ε : ℕ := j - 2 * p
        have hε : ε < 2 ∧ j = 2 * p + ε := by omega
        have hsub : (U.filter fun u ↦ ρ u = j ∧ IntervalsOverlap s t v u) ⊆
            U.filter fun u ↦ u ∈ M ∧ idxOf u % 2 = ε ∧ IntervalsOverlap s t v u := by
          intro u hu
          have ⟨huU, hρu, hov⟩ := Finset.mem_filter.mp hu
          have huM : u ∈ M := by
            by_contra huM
            simp only [ρ, ite_eq_right huM] at hρu
            have := hlt_ρ' u (Finset.mem_sdiff.mpr ⟨huU, huM⟩); omega
          simp only [ρ, ite_eq_left huM] at hρu
          exact Finset.mem_filter.mpr ⟨huU, huM, by omega, hov⟩
        exact (Finset.card_le_card hsub).trans (hparity_card v hv ε)

/-- Every finite family of nonempty closed intervals `[s v, t v]` in a linear order with maximum
point multiplicity at most `p` admits a proper `(2 * p)`-ranking in which each interval overlaps
at most two intervals of each strictly higher rank. -/
theorem exists_isLowForwardIntervalRanking [Finite V] {s t : V → α} (p : ℕ)
    (hle : ∀ v : V, s v ≤ t v)
    (hmult : ∀ x : α, {v : V | s v ≤ x ∧ x ≤ t v}.ncard ≤ p) :
    ∃ ρ : V → Fin (2 * p), IsLowForwardIntervalRanking s t ρ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hmult' : ∀ x : α, (Finset.univ.filter fun v : V ↦ s v ≤ x ∧ x ≤ t v).card ≤ p := by
    intro x
    simpa [Set.ncard_eq_toFinset_card'] using hmult x
  obtain ⟨ρ₀, hlt, hinj, hdeg⟩ := exists_lowForwardRanking_finset s t p Finset.univ
    (fun v _ ↦ hle v) hmult'
  let ρ (v : V) : Fin (2 * p) := ⟨ρ₀ v, hlt v (Finset.mem_univ v)⟩
  refine ⟨ρ, fun u v hov heq ↦ hinj (Finset.mem_univ u) (Finset.mem_univ v) hov
      (congrArg Fin.val heq), fun v j hj ↦ ?_⟩
  have h := hdeg v (Finset.mem_univ v) j.val j.isLt hj
  simpa [ρ, Fin.ext_iff, Set.ncard_eq_toFinset_card'] using h

/-- Strengthened version of `exists_isLowForwardIntervalRanking` producing an
`IsStrictLowForwardIntervalRanking` (explicitly carrying finiteness of every higher-rank
overlapping neighbor set). -/
theorem exists_isStrictLowForwardIntervalRanking [Finite V] {s t : V → α} (p : ℕ)
    (hle : ∀ v : V, s v ≤ t v)
    (hmult : ∀ x : α, {v : V | s v ≤ x ∧ x ≤ t v}.ncard ≤ p) :
    ∃ ρ : V → Fin (2 * p), IsStrictLowForwardIntervalRanking s t ρ := by
  obtain ⟨ρ, hρ⟩ := exists_isLowForwardIntervalRanking p hle hmult
  exact ⟨ρ, hρ.toStrict⟩

end PeelingChain

/-! ### Computable list algorithm for interval peeling -/

section ComputablePeeling

/-- Select an element `i ∈ rem` maximizing `(ivs.getD i (0, 0)).2`. -/
@[expose]
def pickMaxRight (ivs : List (ℕ × ℕ)) : List ℕ → ℕ
  | [] => 0
  | i :: is =>
    is.foldl (fun best j ↦ if (ivs.getD best (0, 0)).2 < (ivs.getD j (0, 0)).2 then j else best) i

/-- Select an element `i ∈ rem` minimizing `(ivs.getD i (0, 0)).1`. -/
@[expose]
def pickMinLeft (ivs : List (ℕ × ℕ)) : List ℕ → ℕ
  | [] => 0
  | i :: is =>
    is.foldl (fun best j ↦ if (ivs.getD j (0, 0)).1 < (ivs.getD best (0, 0)).1 then j else best) i

private lemma foldl_pickMaxRight_spec (ivs : List (ℕ × ℕ)) :
    ∀ (is : List ℕ) (best : ℕ),
      let res := is.foldl
        (fun b j ↦ if (ivs.getD b (0, 0)).2 < (ivs.getD j (0, 0)).2 then j else b) best
      (res = best ∨ res ∈ is) ∧
      (ivs.getD best (0, 0)).2 ≤ (ivs.getD res (0, 0)).2 ∧
      ∀ k ∈ is, (ivs.getD k (0, 0)).2 ≤ (ivs.getD res (0, 0)).2 := by
  intro is
  induction is with
  | nil => intro best; simp
  | cons j is ih =>
    intro best
    let next := if (ivs.getD best (0, 0)).2 < (ivs.getD j (0, 0)).2 then j else best
    obtain ⟨hmem, hle, hall⟩ := ih next
    refine ⟨?_, ?_, ?_⟩
    · rcases hmem with h1 | h2
      · simp only [List.foldl_cons]
        by_cases hlt : (ivs.getD best (0, 0)).2 < (ivs.getD j (0, 0)).2
        · simp only [next, hlt, ↓reduceIte] at h1 ⊢
          exact Or.inr (List.mem_cons.mpr (Or.inl h1))
        · simp only [next, hlt, ↓reduceIte] at h1 ⊢; exact Or.inl h1
      · exact Or.inr (List.mem_cons.mpr (Or.inr h2))
    · have hbn : (ivs.getD best (0, 0)).2 ≤ (ivs.getD next (0, 0)).2 := by
        simp only [next]; split_ifs <;> omega
      exact hbn.trans hle
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · have hjn : (ivs.getD k (0, 0)).2 ≤ (ivs.getD next (0, 0)).2 := by
          simp only [next]; split_ifs <;> omega
        exact hjn.trans hle
      · exact hall k hk'

private lemma pickMaxRight_spec (ivs : List (ℕ × ℕ)) {rem : List ℕ} (h : rem ≠ []) :
    pickMaxRight ivs rem ∈ rem ∧
      ∀ k ∈ rem, (ivs.getD k (0, 0)).2 ≤ (ivs.getD (pickMaxRight ivs rem) (0, 0)).2 := by
  cases rem with
  | nil => contradiction
  | cons i is =>
    obtain ⟨hmem, hle, hall⟩ := foldl_pickMaxRight_spec ivs is i
    refine ⟨List.mem_cons.mpr hmem, fun k hk ↦ ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hle
    · exact hall k hk'

private lemma foldl_pickMinLeft_spec (ivs : List (ℕ × ℕ)) :
    ∀ (is : List ℕ) (best : ℕ),
      let res := is.foldl
        (fun b j ↦ if (ivs.getD j (0, 0)).1 < (ivs.getD b (0, 0)).1 then j else b) best
      (res = best ∨ res ∈ is) ∧
      (ivs.getD res (0, 0)).1 ≤ (ivs.getD best (0, 0)).1 ∧
      ∀ k ∈ is, (ivs.getD res (0, 0)).1 ≤ (ivs.getD k (0, 0)).1 := by
  intro is
  induction is with
  | nil => intro best; simp
  | cons j is ih =>
    intro best
    let next := if (ivs.getD j (0, 0)).1 < (ivs.getD best (0, 0)).1 then j else best
    obtain ⟨hmem, hle, hall⟩ := ih next
    refine ⟨?_, ?_, ?_⟩
    · rcases hmem with h1 | h2
      · simp only [List.foldl_cons]
        by_cases hlt : (ivs.getD j (0, 0)).1 < (ivs.getD best (0, 0)).1
        · simp only [next, hlt, ↓reduceIte] at h1 ⊢
          exact Or.inr (List.mem_cons.mpr (Or.inl h1))
        · simp only [next, hlt, ↓reduceIte] at h1 ⊢; exact Or.inl h1
      · exact Or.inr (List.mem_cons.mpr (Or.inr h2))
    · have hnb : (ivs.getD next (0, 0)).1 ≤ (ivs.getD best (0, 0)).1 := by
        simp only [next]; split_ifs <;> omega
      exact hle.trans hnb
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · have hnj : (ivs.getD next (0, 0)).1 ≤ (ivs.getD k (0, 0)).1 := by
          simp only [next]; split_ifs <;> omega
        exact hle.trans hnj
      · exact hall k hk'

private lemma pickMinLeft_spec (ivs : List (ℕ × ℕ)) {rem : List ℕ} (h : rem ≠ []) :
    pickMinLeft ivs rem ∈ rem ∧
      ∀ k ∈ rem, (ivs.getD (pickMinLeft ivs rem) (0, 0)).1 ≤ (ivs.getD k (0, 0)).1 := by
  cases rem with
  | nil => contradiction
  | cons i is =>
    obtain ⟨hmem, hle, hall⟩ := foldl_pickMinLeft_spec ivs is i
    refine ⟨List.mem_cons.mpr hmem, fun k hk ↦ ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hle
    · exact hall k hk'

/-- One step extending a computable greedy peeling chain `(chain, last)` on `rem`. -/
@[expose]
def peelChainStep (ivs : List (ℕ × ℕ)) (rem : List ℕ) (st : List ℕ × ℕ) : List ℕ × ℕ :=
  let tLast := (ivs.getD st.2 (0, 0)).2
  let R := rem.filter fun u ↦ decide (tLast < (ivs.getD u (0, 0)).2)
  if R.isEmpty then st
  else
    let Rov := R.filter fun u ↦ decide ((ivs.getD u (0, 0)).1 ≤ tLast)
    let next := if Rov.isEmpty then pickMinLeft ivs R else pickMaxRight ivs Rov
    (st.1 ++ [next], next)

/-- Computable greedy peeling chain over indices `rem` into `ivs : List (ℕ × ℕ)`. -/
@[expose]
def peelIntervalChainList (ivs : List (ℕ × ℕ)) (rem : List ℕ) : List ℕ :=
  if rem.isEmpty then []
  else
    let first := pickMinLeft ivs rem
    ((peelChainStep ivs rem)^[rem.length] ([first], first)).1

private lemma peelIntervalChainList_spec (ivs : List (ℕ × ℕ)) {rem : List ℕ} (hrem : rem ≠ []) :
    IsIntervalPeelingChain rem.toFinset
      (fun i ↦ (ivs.getD i (0, 0)).1) (fun i ↦ (ivs.getD i (0, 0)).2)
      (peelIntervalChainList ivs rem) := by
  let s (i : ℕ) : ℕ := (ivs.getD i (0, 0)).1
  let t (i : ℕ) : ℕ := (ivs.getD i (0, 0)).2
  let U : Finset ℕ := rem.toFinset
  have hstep_inv : ∀ (fuel : ℕ) (c : List ℕ) (last : ℕ),
      (hne : c ≠ []) → c.getLast hne = last →
      (∀ v ∈ c, v ∈ U) →
      (∀ ⦃a b : ℕ⦄ (ha : a < c.length) (hb : b < c.length), a < b → t c[a] < t c[b]) →
      (∀ u ∈ U, s (c[0]'(List.length_pos_of_ne_nil hne)) ≤ s u) →
      (∀ (k : ℕ) (hk : k + 1 < c.length),
        (s c[k + 1] ≤ t c[k] ∧ ∀ u ∈ U, s u ≤ t c[k] → t u ≤ t c[k + 1]) ∨
        ((∀ u ∈ U, t c[k] < t u → t c[k] < s u) ∧
          ∀ u ∈ U, t c[k] < t u → s c[k + 1] ≤ s u)) →
      (U.filter fun u ↦ t last < t u).card ≤ fuel →
      IsIntervalPeelingChain U s t ((peelChainStep ivs rem)^[fuel] (c, last)).1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro c last hne hlast hmem hmono hfirst hstep hcard
      have hRemp : (U.filter fun u ↦ t last < t u) = ∅ := Finset.card_eq_zero.mp (by omega)
      dsimp only [Function.iterate_zero, id_eq]
      refine ⟨hne, hmem, hmono, hfirst, ?_, hstep⟩
      intro u hu
      rw [hlast]
      by_contra hlt
      have : u ∈ U.filter fun w ↦ t last < t w := Finset.mem_filter.mpr ⟨hu, lt_of_not_ge hlt⟩
      simp [hRemp] at this
    | succ fuel ih =>
      intro c last hne hlast hmem hmono hfirst hstep hcard
      rw [Function.iterate_succ_apply]
      let R := rem.filter fun u ↦ decide (t last < t u)
      by_cases hR : R.isEmpty = true
      · have hst : peelChainStep ivs rem (c, last) = (c, last) := by
          simp only [peelChainStep, R, t, hR, ↓reduceIte]
        rw [hst]
        have hcard0 : (U.filter fun u ↦ t last < t u).card ≤ fuel := by
          have hRnil : R = [] := List.isEmpty_iff.mp hR
          have hemp : (U.filter fun u ↦ t last < t u) = ∅ := by
            ext u
            simp only [Finset.mem_filter, U, List.mem_toFinset, Finset.notMem_empty, iff_false,
              not_and]
            intro hu htu
            have : u ∈ R := List.mem_filter.mpr ⟨hu, decide_eq_true htu⟩
            simp [hRnil] at this
          simp [hemp]
        exact ih c last hne hlast hmem hmono hfirst hstep hcard0
      · have hRne : R ≠ [] := fun hnil ↦ hR (List.isEmpty_iff.mpr hnil)
        let Rov := R.filter fun u ↦ decide (s u ≤ t last)
        let next := if Rov.isEmpty then pickMinLeft ivs R else pickMaxRight ivs Rov
        have hst : peelChainStep ivs rem (c, last) = (c ++ [next], next) := by
          simp only [peelChainStep, R, Rov, next, s, t, hR, Bool.false_eq_true, ↓reduceIte]
        rw [hst]
        have hnext_spec : next ∈ R ∧
            ((s next ≤ t last ∧ ∀ u ∈ U, s u ≤ t last → t u ≤ t next) ∨
             ((∀ u ∈ U, t last < t u → t last < s u) ∧
               ∀ u ∈ U, t last < t u → s next ≤ s u)) := by
          by_cases hRov : Rov.isEmpty = true
          · have hnx : next = pickMinLeft ivs R := ite_eq_left hRov
            have ⟨hm, hle⟩ := pickMinLeft_spec ivs hRne
            rw [← hnx] at hm hle
            have hRov_nil : Rov = [] := List.isEmpty_iff.mp hRov
            refine ⟨hm, Or.inr ⟨fun u hu htu ↦ ?_, fun u hu htu ↦ ?_⟩⟩
            · by_contra hsu
              have huR : u ∈ R := List.mem_filter.mpr ⟨List.mem_toFinset.mp hu, decide_eq_true htu⟩
              have : u ∈ Rov := List.mem_filter.mpr ⟨huR, decide_eq_true (le_of_not_gt hsu)⟩
              simp [hRov_nil] at this
            · exact hle u (List.mem_filter.mpr ⟨List.mem_toFinset.mp hu, decide_eq_true htu⟩)
          · have hnx : next = pickMaxRight ivs Rov := ite_eq_right hRov
            have hRov_ne : Rov ≠ [] := fun hnil ↦ hRov (List.isEmpty_iff.mpr hnil)
            have ⟨hm, hge⟩ := pickMaxRight_spec ivs hRov_ne
            rw [← hnx] at hm hge
            have ⟨hmR, hsle_d⟩ := List.mem_filter.mp hm
            have hsle : s next ≤ t last := of_decide_eq_true hsle_d
            have htlt : t last < t next := of_decide_eq_true (List.mem_filter.mp hmR).2
            refine ⟨hmR, Or.inl ⟨hsle, fun u hu hsu ↦ ?_⟩⟩
            by_cases htu : t last < t u
            · have huR : u ∈ R := List.mem_filter.mpr ⟨List.mem_toFinset.mp hu, decide_eq_true htu⟩
              exact hge u (List.mem_filter.mpr ⟨huR, decide_eq_true hsu⟩)
            · exact (le_of_not_gt htu).trans htlt.le
        have hnext_U : next ∈ U :=
          List.mem_toFinset.mpr (List.mem_filter.mp hnext_spec.1).1
        have hnext_lt : t last < t next :=
          of_decide_eq_true (List.mem_filter.mp hnext_spec.1).2
        have hlast_idx : c[c.length - 1]'(List.length_pos_of_ne_nil hne |> fun _ ↦ by omega) =
            last := by rw [← List.getLast_eq_getElem hne, hlast]
        have hc_pos : 0 < c.length := List.length_pos_of_ne_nil hne
        have hne' : c ++ [next] ≠ [] := List.append_ne_nil_of_right_ne_nil c (List.cons_ne_nil _ _)
        have hssub : (U.filter fun u ↦ t next < t u) ⊂ (U.filter fun u ↦ t last < t u) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩
          · have ⟨huU, htu⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨huU, hnext_lt.trans htu⟩
          · have hmemL : next ∈ U.filter fun u ↦ t last < t u :=
              Finset.mem_filter.mpr ⟨hnext_U, hnext_lt⟩
            have hmemN : next ∈ U.filter fun u ↦ t next < t u := heq ▸ hmemL
            exact lt_irrefl _ (Finset.mem_filter.mp hmemN).2
        refine ih (c ++ [next]) next hne' (by simp) ?_ ?_ ?_ ?_
          (Nat.le_of_lt_succ ((Finset.card_lt_card hssub).trans_le hcard))
        · intro v hv
          rcases List.mem_append.mp hv with hvc | hvn
          · exact hmem v hvc
          · exact (List.mem_singleton.mp hvn) ▸ hnext_U
        · intro a b ha hb hab
          simp only [List.length_append, List.length_singleton] at ha hb
          by_cases hbc : b < c.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hbc]
            exact hmono (by omega) hbc hab
          · have hbeq : b = c.length := by omega
            subst hbeq
            rw [List.getElem_append_left (by omega), List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            by_cases hal : a = c.length - 1
            · subst hal; rwa [hlast_idx]
            · exact (hmono (by omega) (by omega) (by omega)).trans (hlast_idx ▸ hnext_lt)
        · intro u hu
          rw [List.getElem_append_left hc_pos]
          exact hfirst u hu
        · intro k hk
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hkc : k + 1 < c.length
          · rw [List.getElem_append_left hkc, List.getElem_append_left (by omega)]
            exact hstep k hkc
          · have hkeq : k = c.length - 1 := by omega
            have hk1 : k + 1 = c.length := by omega
            have hgl : (c ++ [next])[k + 1] = next := by simp [hk1]
            rw [hgl, List.getElem_append_left (by omega)]
            simpa only [hkeq, hlast_idx] using hnext_spec.2
  have hnot_empty : rem.isEmpty = false :=
    Bool.eq_false_iff.mpr fun h ↦ hrem (List.isEmpty_iff.mp h)
  simp only [peelIntervalChainList, hnot_empty, Bool.false_eq_true, ↓reduceIte]
  let first := pickMinLeft ivs rem
  obtain ⟨hf_mem, hf_min⟩ := pickMinLeft_spec ivs hrem
  have hcard : (U.filter fun u ↦ t first < t u).card ≤ rem.length :=
    (Finset.card_filter_le _ _).trans (List.toFinset_card_le rem)
  exact hstep_inv rem.length [first] first (List.cons_ne_nil _ _) rfl
    (fun v hv ↦ (List.mem_singleton.mp hv) ▸ List.mem_toFinset.mpr hf_mem)
    (fun a b ha hb hab ↦ by simp at ha hb; omega)
    (fun u hu ↦ hf_min u (List.mem_toFinset.mp hu))
    (fun k hk ↦ by simp at hk) hcard

/-- Update a ranking list `ranks : List ℕ` at the entries of a peeled chain `c`, assigning even
positions rank `base` and odd positions rank `base + 1`. -/
@[expose]
def assignChainRanks (c : List ℕ) (base : ℕ) (ranks : List ℕ) : List ℕ :=
  (List.range ranks.length).map fun i ↦
    if c.contains i then base + c.idxOf i % 2 else ranks.getD i 0

/-- One peeling round `(rem, ranks) ↦ (rem', ranks')` at round index `round` (assigning ranks
`2 * (p - 1 - round)` and `2 * (p - 1 - round) + 1`). -/
@[expose]
def peelRankingRound (ivs : List (ℕ × ℕ)) (p : ℕ) (st : List ℕ × List ℕ) (round : ℕ) :
    List ℕ × List ℕ :=
  if st.1.isEmpty then st
  else
    let c := peelIntervalChainList ivs st.1
    let rem' := st.1.filter fun i ↦ !c.contains i
    let ranks' := assignChainRanks c (2 * (p - 1 - round)) st.2
    (rem', ranks')

/-- Computable algorithm taking a multiplicity bound `p` and a list `ivs : List (ℕ × ℕ)` of
nonempty closed intervals `[s, t]` (`s ≤ t`), returning a list of ranks `< 2 * p` of length
`ivs.length`. -/
@[expose]
def peelIntervalRankingList (p : ℕ) (ivs : List (ℕ × ℕ)) : List ℕ :=
  ((List.range p).foldl (peelRankingRound ivs p)
    (List.range ivs.length, List.replicate ivs.length 0)).2

private lemma peelRankingRound_foldl_spec (ivs : List (ℕ × ℕ))
    (hle : ∀ i < ivs.length, (ivs.getD i (0, 0)).1 ≤ (ivs.getD i (0, 0)).2) :
    ∀ (k : ℕ) (rem ranks : List ℕ),
      ranks.length = ivs.length →
      rem.Nodup →
      (∀ i ∈ rem, i < ivs.length) →
      (∀ x : ℕ, (rem.toFinset.filter
        fun i ↦ (ivs.getD i (0, 0)).1 ≤ x ∧ x ≤ (ivs.getD i (0, 0)).2).card ≤ k) →
      let out := ((List.range k).foldl (peelRankingRound ivs k) (rem, ranks)).2
      out.length = ivs.length ∧
      (∀ i < ivs.length, i ∉ rem → out.getD i 0 = ranks.getD i 0) ∧
      (∀ i ∈ rem, out.getD i 0 < 2 * k) ∧
      (∀ i ∈ rem, ∀ j ∈ rem,
        IntervalsOverlap (fun u ↦ (ivs.getD u (0, 0)).1) (fun u ↦ (ivs.getD u (0, 0)).2) i j →
        out.getD i 0 = out.getD j 0 → i = j) ∧
      (∀ i ∈ rem, ∀ r < 2 * k, out.getD i 0 < r →
        (rem.toFinset.filter fun j ↦ out.getD j 0 = r ∧
          IntervalsOverlap (fun u ↦ (ivs.getD u (0, 0)).1)
            (fun u ↦ (ivs.getD u (0, 0)).2) i j).card ≤ 2) := by
  let s (u : ℕ) : ℕ := (ivs.getD u (0, 0)).1
  let t (u : ℕ) : ℕ := (ivs.getD u (0, 0)).2
  have hshift : ∀ (k d : ℕ) (st : List ℕ × List ℕ),
      (List.range k).foldl (fun acc r ↦ peelRankingRound ivs (k + d) acc (r + d)) st =
        (List.range k).foldl (peelRankingRound ivs k) st := by
    intro k d st
    have hfun : (fun acc r ↦ peelRankingRound ivs (k + d) acc (r + d)) =
        peelRankingRound ivs k := by
      funext acc r
      simp only [peelRankingRound, show k + d - 1 - (r + d) = k - 1 - r by omega]
    rw [hfun]
  intro k
  induction k with
  | zero =>
    intro rem ranks hlen _ hlt hmult
    have hrem : rem = [] := by
      cases rem with
      | nil => rfl
      | cons i is =>
        have hi : i < ivs.length := hlt i List.mem_cons_self
        have hpos : 1 ≤ ((i :: is).toFinset.filter fun u ↦ s u ≤ s i ∧ s i ≤ t u).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr List.mem_cons_self, le_rfl, hle i hi⟩⟩
        exact absurd (hpos.trans (hmult (s i))) (by omega)
    subst hrem
    simp [hlen]
  | succ k ih =>
    intro rem ranks hlen hnd hlt hmult
    have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) :=
      List.range_succ_eq_map
    have hfold : ((List.range (k + 1)).foldl (peelRankingRound ivs (k + 1)) (rem, ranks)).2 =
        ((List.range k).foldl (peelRankingRound ivs k)
          (peelRankingRound ivs (k + 1) (rem, ranks) 0)).2 := by
      rw [hrange, List.foldl_cons, List.foldl_map]
      exact congrArg Prod.snd (hshift k 1 _)
    rw [hfold]
    by_cases hrem_emp : rem.isEmpty = true
    · have hrem : rem = [] := List.isEmpty_iff.mp hrem_emp
      subst hrem
      have hst : peelRankingRound ivs (k + 1) ([], ranks) 0 = ([], ranks) := by
        simp [peelRankingRound]
      rw [hst]
      obtain ⟨hl, hkeep, _, _, _⟩ := ih [] ranks hlen List.nodup_nil (by simp) (by simp)
      exact ⟨hl, fun i hi _ ↦ hkeep i hi (by simp), by simp, by simp, by simp⟩
    · have hrem_ne : rem ≠ [] := fun hnil ↦ hrem_emp (List.isEmpty_iff.mpr hnil)
      let c := peelIntervalChainList ivs rem
      let rem' := rem.filter fun i ↦ !c.contains i
      let ranks' := assignChainRanks c (2 * k) ranks
      have hst : peelRankingRound ivs (k + 1) (rem, ranks) 0 = (rem', ranks') := by
        simp only [peelRankingRound, hrem_emp, Bool.false_eq_true, ↓reduceIte,
          show k + 1 - 1 - 0 = k by omega, c, rem', ranks']
      rw [hst]
      have hc : IsIntervalPeelingChain rem.toFinset s t c :=
        peelIntervalChainList_spec ivs hrem_ne
      have hranks'_len : ranks'.length = ivs.length := by simp [ranks', assignChainRanks, hlen]
      have hranks'_get {i : ℕ} (hi : i < ivs.length) :
          ranks'.getD i 0 = if i ∈ c then 2 * k + c.idxOf i % 2 else ranks.getD i 0 := by
        simp [ranks', assignChainRanks, hlen, hi]
      have hrem'_nd : rem'.Nodup := hnd.filter _
      have hrem'_mem {i : ℕ} : i ∈ rem' ↔ i ∈ rem ∧ i ∉ c := by
        simp [rem']
      have hrem'_lt : ∀ i ∈ rem', i < ivs.length :=
        fun i hi ↦ hlt i (hrem'_mem.mp hi).1
      have hmult' : ∀ x : ℕ, (rem'.toFinset.filter fun i ↦ s i ≤ x ∧ x ≤ t i).card ≤ k := by
        intro x
        set S' := rem'.toFinset.filter fun i ↦ s i ≤ x ∧ x ≤ t i
        rcases S'.eq_empty_or_nonempty with hemp | hne
        · simp [hemp]
        · obtain ⟨u, hu⟩ := hne
          have ⟨huR', hsx, hxt⟩ := Finset.mem_filter.mp hu
          have huR : u ∈ rem.toFinset :=
            List.mem_toFinset.mpr (hrem'_mem.mp (List.mem_toFinset.mp huR')).1
          obtain ⟨a, ha, hca⟩ := hc.exists_mem_cover huR hsx hxt
          have hca_U : c[a] ∈ rem.toFinset := hc.mem_of_mem _ (List.getElem_mem ha)
          have hca_not : c[a] ∉ S' := fun hm ↦
            (hrem'_mem.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)).2
              (List.getElem_mem ha)
          have hsub : insert c[a] S' ⊆ rem.toFinset.filter fun i ↦ s i ≤ x ∧ x ≤ t i := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_filter.mpr ⟨hca_U, hca⟩
            · have ⟨hwR', hwx⟩ := Finset.mem_filter.mp hw'
              exact Finset.mem_filter.mpr
                ⟨List.mem_toFinset.mpr (hrem'_mem.mp (List.mem_toFinset.mp hwR')).1, hwx⟩
          have hcard := (Finset.card_le_card hsub).trans (hmult x)
          rw [Finset.card_insert_of_notMem hca_not] at hcard
          omega
      obtain ⟨hout_len, hout_keep, hout_lt, hout_inj, hout_deg⟩ :=
        ih rem' ranks' hranks'_len hrem'_nd hrem'_lt hmult'
      set out := ((List.range k).foldl (peelRankingRound ivs k) (rem', ranks')).2
      have hout_on_c {i : ℕ} (hic : i ∈ c) : out.getD i 0 = 2 * k + c.idxOf i % 2 := by
        have hi_rem : i ∈ rem := List.mem_toFinset.mp (hc.mem_of_mem i hic)
        have hi_lt : i < ivs.length := hlt i hi_rem
        have hi_not : i ∉ rem' := fun h ↦ (hrem'_mem.mp h).2 hic
        rw [hout_keep i hi_lt hi_not, hranks'_get hi_lt, ite_eq_left hic]
      refine ⟨hout_len, ?_, ?_, ?_, ?_⟩
      · intro i hi hnot
        have hnot' : i ∉ rem' := fun h ↦ hnot (hrem'_mem.mp h).1
        have hnotc : i ∉ c := fun h ↦ hnot (List.mem_toFinset.mp (hc.mem_of_mem i h))
        rw [hout_keep i hi hnot', hranks'_get hi, ite_eq_right hnotc]
      · intro i hi
        by_cases hic : i ∈ c
        · rw [hout_on_c hic]; omega
        · exact (hout_lt i (hrem'_mem.mpr ⟨hi, hic⟩)).trans (by omega)
      · intro i hi j hj hov heq
        by_cases hic : i ∈ c <;> by_cases hjc : j ∈ c
        · rw [hout_on_c hic, hout_on_c hjc] at heq
          have ha := List.idxOf_lt_length_of_mem hic
          have hb := List.idxOf_lt_length_of_mem hjc
          have hov' : IntervalsOverlap s t c[c.idxOf i] c[c.idxOf j] := by
            simpa only [List.getElem_idxOf] using hov
          have hidx := hc.eq_of_overlap_of_mod_eq' ha hb (by omega) hov'
          calc i = c[c.idxOf i] := (List.getElem_idxOf ha).symm
            _ = c[c.idxOf j] := by simp [hidx]
            _ = j := List.getElem_idxOf hb
        · rw [hout_on_c hic] at heq
          have := hout_lt j (hrem'_mem.mpr ⟨hj, hjc⟩); omega
        · rw [hout_on_c hjc] at heq
          have := hout_lt i (hrem'_mem.mpr ⟨hi, hic⟩); omega
        · exact hout_inj i (hrem'_mem.mpr ⟨hi, hic⟩) j (hrem'_mem.mpr ⟨hj, hjc⟩) hov heq
      · intro i hi r hr hlt_r
        by_cases hr_low : r < 2 * k
        · have hic : i ∉ c := by intro hic; rw [hout_on_c hic] at hlt_r; omega
          have hsub : (rem.toFinset.filter fun j ↦ out.getD j 0 = r ∧ IntervalsOverlap s t i j) ⊆
              rem'.toFinset.filter fun j ↦ out.getD j 0 = r ∧ IntervalsOverlap s t i j := by
            intro j hj
            have ⟨hjR, hjr, hov⟩ := Finset.mem_filter.mp hj
            have hjc : j ∉ c := by intro hjc; rw [hout_on_c hjc] at hjr; omega
            exact Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (hrem'_mem.mpr ⟨List.mem_toFinset.mp hjR, hjc⟩), hjr, hov⟩
          exact (Finset.card_le_card hsub).trans
            (hout_deg i (hrem'_mem.mpr ⟨hi, hic⟩) r hr_low hlt_r)
        · let ε := r - 2 * k
          set A := rem.toFinset.filter fun j ↦ out.getD j 0 = r ∧ IntervalsOverlap s t i j
          set B := (Finset.univ : Finset (Fin c.length)).filter
            fun a ↦ a.val % 2 = ε ∧ IntervalsOverlap s t i c[a.val]
          have hcard : A.card ≤ B.card := by
            refine Finset.card_le_card_of_injOn
              (fun j ↦ if hjc : j ∈ c then ⟨c.idxOf j, List.idxOf_lt_length_of_mem hjc⟩
                else ⟨0, List.length_pos_of_ne_nil hc.ne_nil⟩)
              (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
            · have ⟨hjR, hjr, hov⟩ := Finset.mem_filter.mp hj
              have hjc : j ∈ c := by
                by_contra hjc
                have := hout_lt j (hrem'_mem.mpr ⟨List.mem_toFinset.mp hjR, hjc⟩); omega
              rw [hout_on_c hjc] at hjr
              simp only [Finset.mem_coe, dite_eq_left hjc, B, Finset.mem_filter, Finset.mem_univ,
                true_and, List.getElem_idxOf]
              exact ⟨by omega, hov⟩
            · have ⟨hj₁R, hj₁r, _⟩ := Finset.mem_filter.mp hj₁
              have ⟨hj₂R, hj₂r, _⟩ := Finset.mem_filter.mp hj₂
              have hj₁c : j₁ ∈ c := by
                by_contra h; have :=
                  hout_lt j₁ (hrem'_mem.mpr ⟨List.mem_toFinset.mp hj₁R, h⟩); omega
              have hj₂c : j₂ ∈ c := by
                by_contra h; have :=
                  hout_lt j₂ (hrem'_mem.mpr ⟨List.mem_toFinset.mp hj₂R, h⟩); omega
              simp only [dite_eq_left hj₁c, dite_eq_left hj₂c, Fin.ext_iff] at heq
              calc j₁ = c[c.idxOf j₁]'(List.idxOf_lt_length_of_mem hj₁c) :=
                    (List.getElem_idxOf _).symm
                _ = c[c.idxOf j₂]'(List.idxOf_lt_length_of_mem hj₂c) := by simp [heq]
                _ = j₂ := List.getElem_idxOf _
          exact hcard.trans (hc.card_parity_overlap_le_two (List.mem_toFinset.mpr hi) ε)

/-- Correctness of `peelIntervalRankingList`: given a list `ivs` of nonempty natural-number
intervals with maximum point multiplicity at most `p`, the returned list has length `ivs.length`,
entries `< 2 * p`, assigns distinct ranks to overlapping intervals, and bounds the number of
overlapping intervals of each strictly higher rank by `2`. -/
theorem peelIntervalRankingList_spec (p : ℕ) (ivs : List (ℕ × ℕ))
    (hle : ∀ i < ivs.length, (ivs.getD i (0, 0)).1 ≤ (ivs.getD i (0, 0)).2)
    (hmult : ∀ x : ℕ, ((Finset.range ivs.length).filter
      fun i ↦ (ivs.getD i (0, 0)).1 ≤ x ∧ x ≤ (ivs.getD i (0, 0)).2).card ≤ p) :
    let out := peelIntervalRankingList p ivs
    out.length = ivs.length ∧
    (∀ i < ivs.length, out.getD i 0 < 2 * p) ∧
    (∀ i < ivs.length, ∀ j < ivs.length,
      IntervalsOverlap (fun u ↦ (ivs.getD u (0, 0)).1) (fun u ↦ (ivs.getD u (0, 0)).2) i j →
      out.getD i 0 = out.getD j 0 → i = j) ∧
    (∀ i < ivs.length, ∀ r < 2 * p, out.getD i 0 < r →
      ((Finset.range ivs.length).filter fun j ↦ out.getD j 0 = r ∧
        IntervalsOverlap (fun u ↦ (ivs.getD u (0, 0)).1)
          (fun u ↦ (ivs.getD u (0, 0)).2) i j).card ≤ 2) := by
  have htoFin : (List.range ivs.length).toFinset = Finset.range ivs.length :=
    List.toFinset_range ivs.length
  obtain ⟨hlen, _, hlt, hinj, hdeg⟩ := peelRankingRound_foldl_spec ivs hle p
    (List.range ivs.length) (List.replicate ivs.length 0)
    (List.length_replicate ..) List.nodup_range
    (fun _ h ↦ List.mem_range.mp h) (by simpa only [htoFin] using hmult)
  refine ⟨hlen, fun i hi ↦ hlt i (List.mem_range.mpr hi),
    fun i hi j hj ↦ hinj i (List.mem_range.mpr hi) j (List.mem_range.mpr hj),
    fun i hi r hr hlt_r ↦ ?_⟩
  have h := hdeg i (List.mem_range.mpr hi) r hr hlt_r
  rw [htoFin] at h
  exact h

end ComputablePeeling

/-! ### Application to normalized ranked path decompositions -/

section PathDecompositionRanking

variable {V : Type*}

/-- Every path decomposition `X : Fin m → Set V` of a finite graph `G` with bags of cardinality
at most `p` can be converted into a path decomposition `X' : Fin m' → Set V` (`m' ≤ m`, bags of
cardinality at most `p`, and no bag contained in its immediate predecessor:
`¬ (X' b ⊆ X' (b - 1))`) equipped with a bag-injective ranking `ρ : V → Fin (2 * p)` such that
every vertex shares a bag with at most two vertices of each strictly higher rank. -/
theorem exists_normalized_ranked_pathDecomposition [Finite V] (G : _root_.SimpleGraph V)
    {m p : ℕ} (X : Fin m → Set V) (hPD : G.IsPathDecomposition X)
    (hcard : ∀ i : Fin m, (X i).ncard ≤ p) :
    ∃ (m' : ℕ) (X' : Fin m' → Set V) (ρ : V → Fin (2 * p)),
      m' ≤ m ∧
      G.IsPathDecomposition X' ∧
      (∀ b : Fin m', (X' b).ncard ≤ p) ∧
      (∀ b : Fin m', (X' b).InjOn ρ) ∧
      (∀ (v : V) (j : Fin (2 * p)), ρ v < j →
        {u : V | ρ u = j ∧ ∃ b : Fin m', v ∈ X' b ∧ u ∈ X' b}.ncard ≤ 2) ∧
      (∀ (b : Fin m') (hb : 0 < b.val), ¬ (X' b ⊆ X' ⟨b.val - 1, by omega⟩)) := by
  classical
  have hsub_idx : ∀ (is : List (Fin m)), is.Pairwise (· < ·) →
      ∃ idx : List (Fin m),
        idx.Pairwise (· < ·) ∧
        (is ≠ [] → idx ≠ []) ∧
        (∀ r ∈ is, ∃ k ∈ idx, X r ⊆ X k) ∧
        (∀ k (hk : k + 1 < idx.length), ¬ (X idx[k + 1] ⊆ X idx[k])) := by
    intro is hpw
    let idx := is.foldl
      (fun (acc : List (Fin m)) i ↦ match acc.getLast? with
        | none => [i]
        | some prev => if X i ⊆ X prev then acc else acc ++ [i]) []
    have haux : ∀ (l : List (Fin m)), l.Pairwise (· < ·) →
        ∀ (acc : List (Fin m)), acc.Pairwise (· < ·) →
          (∀ a ∈ acc, ∀ b ∈ l, a < b) →
          (∀ k (hk : k + 1 < acc.length), ¬ (X acc[k + 1] ⊆ X acc[k])) →
          let res := l.foldl
            (fun (ac : List (Fin m)) i ↦ match ac.getLast? with
              | none => [i]
              | some prev => if X i ⊆ X prev then ac else ac ++ [i]) acc
          res.Pairwise (· < ·) ∧
          (acc ≠ [] ∨ l ≠ [] → res ≠ []) ∧
          (∀ a ∈ acc, a ∈ res) ∧
          (∀ r ∈ l, ∃ k ∈ res, X r ⊆ X k) ∧
          (∀ k (hk : k + 1 < res.length), ¬ (X res[k + 1] ⊆ X res[k])) := by
      intro l
      induction l with
      | nil =>
        intro _ acc hacc _ hnr
        exact ⟨hacc, fun h ↦ h.resolve_right (by simp), fun _ h ↦ h, by simp, hnr⟩
      | cons i l ihl =>
        intro hpwl acc hacc hlt hnr
        obtain ⟨hil, hpwl'⟩ := List.pairwise_cons.mp hpwl
        cases hlast : acc.getLast? with
        | none =>
          have hnil : acc = [] := List.getLast?_eq_none_iff.mp hlast
          subst hnil
          obtain ⟨h1, h2, h3, h4, h5⟩ := ihl hpwl' [i] (List.pairwise_singleton _ _)
            (fun a ha b hb ↦ (List.mem_singleton.mp ha) ▸ hil b hb) (by simp)
          refine ⟨h1, fun _ ↦ h2 (Or.inl (List.cons_ne_nil _ _)), by simp, ?_, h5⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact ⟨r, h3 r (by simp), Set.Subset.rfl⟩
          · exact h4 r hr'
        | some prev =>
          have hne : acc ≠ [] := fun h ↦ by simp [h] at hlast
          have hprev_eq : prev = acc.getLast hne :=
            Option.some.inj (hlast.symm.trans (List.getLast?_eq_some_getLast hne))
          have hprev_mem : prev ∈ acc := hprev_eq ▸ List.getLast_mem hne
          by_cases hsub : X i ⊆ X prev
          · simp only [List.foldl_cons, hlast, ite_eq_left hsub]
            obtain ⟨h1, h2, h3, h4, h5⟩ := ihl hpwl' acc hacc
              (fun a ha b hb ↦ hlt a ha b (List.mem_cons_of_mem _ hb)) hnr
            refine ⟨h1, fun _ ↦ h2 (Or.inl hne), h3, ?_, h5⟩
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨prev, h3 prev hprev_mem, hsub⟩
            · exact h4 r hr'
          · simp only [List.foldl_cons, hlast, ite_eq_right hsub]
            have hacc' : (acc ++ [i]).Pairwise (· < ·) :=
              List.pairwise_append.mpr ⟨hacc, List.pairwise_singleton _ _,
                fun a ha b hb ↦ (List.mem_singleton.mp hb) ▸ hlt a ha i List.mem_cons_self⟩
            have hlt' : ∀ a ∈ acc ++ [i], ∀ b ∈ l, a < b := by
              intro a ha b hb
              rcases List.mem_append.mp ha with hac | hai
              · exact hlt a hac b (List.mem_cons_of_mem _ hb)
              · exact (List.mem_singleton.mp hai) ▸ hil b hb
            have hnr' : ∀ k (hk : k + 1 < (acc ++ [i]).length),
                ¬ (X (acc ++ [i])[k + 1] ⊆ X (acc ++ [i])[k]) := by
              intro k hk
              simp only [List.length_append, List.length_singleton] at hk
              by_cases hkc : k + 1 < acc.length
              · rw [List.getElem_append_left hkc, List.getElem_append_left (by omega)]
                exact hnr k hkc
              · have hlen_pos : 0 < acc.length := List.length_pos_of_ne_nil hne
                have hk0 : k = acc.length - 1 := by omega
                have hk1 : k + 1 = acc.length := by omega
                have hget_last : (acc ++ [i])[k + 1] = i := by simp [hk1]
                rw [hget_last, List.getElem_append_left (by omega)]
                have hget : acc[k]'(by omega) = prev := by
                  rw [hprev_eq, List.getLast_eq_getElem hne]; simp [hk0]
                rwa [hget]
            obtain ⟨h1, h2, h3, h4, h5⟩ := ihl hpwl' (acc ++ [i]) hacc' hlt' hnr'
            refine ⟨h1, fun _ ↦ h2 (Or.inl (by simp)),
              fun a ha ↦ h3 a (List.mem_append_left _ ha), ?_, h5⟩
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨r, h3 r (by simp), Set.Subset.rfl⟩
            · exact h4 r hr'
    obtain ⟨h1, h2, _, h4, h5⟩ := haux is hpw [] List.Pairwise.nil (by simp) (by simp)
    exact ⟨_, h1, fun h ↦ h2 (Or.inr h), h4, h5⟩
  have hfr_ne : List.finRange m ≠ [] := by
    intro h; have := hPD.one_le; have := congrArg List.length h; simp at this; omega
  obtain ⟨idx, hpw, hne_imp, hcov, hnr⟩ := hsub_idx (List.finRange m) (List.pairwise_lt_finRange m)
  have hidx_ne : idx ≠ [] := hne_imp hfr_ne
  let m' : ℕ := idx.length
  let X' : Fin m' → Set V := fun b ↦ X idx[b.val]
  have hm'_pos : 1 ≤ m' := List.length_pos_of_ne_nil hidx_ne
  have hidx_mono : StrictMono (fun b : Fin m' ↦ idx[b.val]) := by
    intro a b hab
    exact List.pairwise_iff_getElem.mp hpw a.val b.val a.isLt b.isLt hab
  have hm'_le : m' ≤ m := by
    have hinj : Function.Injective (fun b : Fin m' ↦ idx[b.val]) := hidx_mono.injective
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hPD' : G.IsPathDecomposition X' := by
    refine ⟨hm'_pos, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := hPD.exists_mem_of_vertex v
      obtain ⟨k, hk, hsub⟩ := hcov i (List.mem_finRange i)
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hk
      exact ⟨⟨b, hb⟩, hsub hi⟩
    · intro u v hadj
      obtain ⟨i, hu, hv⟩ := hPD.exists_bag_of_adj hadj
      obtain ⟨k, hk, hsub⟩ := hcov i (List.mem_finRange i)
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hk
      exact ⟨⟨b, hb⟩, hsub hu, hsub hv⟩
    · intro a b c hab hbc
      exact hPD.inter_subset_of_le (hidx_mono.monotone hab) (hidx_mono.monotone hbc)
  have hnonempty_bags (v : V)
    : ((Finset.univ : Finset (Fin m')).filter fun b ↦ v ∈ X' b).Nonempty :=
    let ⟨b, hb⟩ := hPD'.exists_mem_of_vertex v
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  let s (v : V) : ℕ := (((Finset.univ : Finset (Fin m')).filter fun b ↦ v ∈ X' b).min'
    (hnonempty_bags v)).val
  let t (v : V) : ℕ := (((Finset.univ : Finset (Fin m')).filter fun b ↦ v ∈ X' b).max'
    (hnonempty_bags v)).val
  have hmem_bag_iff (v : V) (b : Fin m') : v ∈ X' b ↔ s v ≤ b.val ∧ b.val ≤ t v := by
    let S := (Finset.univ : Finset (Fin m')).filter fun a ↦ v ∈ X' a
    have hmin_mem : v ∈ X' (S.min' (hnonempty_bags v)) :=
      (Finset.mem_filter.mp (Finset.min'_mem S (hnonempty_bags v))).2
    have hmax_mem : v ∈ X' (S.max' (hnonempty_bags v)) :=
      (Finset.mem_filter.mp (Finset.max'_mem S (hnonempty_bags v))).2
    constructor
    · intro hb
      have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
      exact ⟨Finset.min'_le S b hbS, Finset.le_max' S b hbS⟩
    · rintro ⟨hsb, hbt⟩
      exact hPD'.inter_subset_of_le hsb hbt ⟨hmin_mem, hmax_mem⟩
  have hst_le (v : V) : s v ≤ t v :=
    let ⟨b, hb⟩ := hPD'.exists_mem_of_vertex v
    ((hmem_bag_iff v b).mp hb).1.trans ((hmem_bag_iff v b).mp hb).2
  have hst_lt (v : V) : t v < m' :=
    (((Finset.univ : Finset (Fin m')).filter fun b ↦ v ∈ X' b).max' (hnonempty_bags v)).isLt
  have hoverlap_iff (u v : V) : IntervalsOverlap s t u v ↔ ∃ b : Fin m', u ∈ X' b ∧ v ∈ X' b := by
    constructor
    · rintro ⟨hsu, hsv⟩
      let x := max (s u) (s v)
      have hx_lt : x < m' := max_lt ((hst_le u).trans_lt (hst_lt u))
        ((hst_le v).trans_lt (hst_lt v))
      refine ⟨⟨x, hx_lt⟩, (hmem_bag_iff u _).mpr ⟨le_max_left _ _, max_le (hst_le u) hsv⟩,
        (hmem_bag_iff v _).mpr ⟨le_max_right _ _, max_le hsu (hst_le v)⟩⟩
    · rintro ⟨b, hu, hv⟩
      exact intervalsOverlap_of_mem ((hmem_bag_iff u b).mp hu) ((hmem_bag_iff v b).mp hv)
  have hmult (x : ℕ) : {v : V | s v ≤ x ∧ x ≤ t v}.ncard ≤ p := by
    by_cases hx : x < m'
    · have hset : {v : V | s v ≤ x ∧ x ≤ t v} = X' ⟨x, hx⟩ := by
        ext v; exact (hmem_bag_iff v ⟨x, hx⟩).symm
      rw [hset]
      exact hcard idx[x]
    · have hempty : {v : V | s v ≤ x ∧ x ≤ t v} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hxt
        exact absurd (hxt.trans_lt (hst_lt v)) hx
      simp [hempty]
  obtain ⟨ρ, hρ⟩ := exists_isLowForwardIntervalRanking p hst_le hmult
  refine ⟨m', X', ρ, hm'_le, hPD', fun b ↦ hcard idx[b.val], ?_, ?_, ?_⟩
  · intro b u hu v hv heq
    exact hρ.eq_of_overlap ((hoverlap_iff u v).mpr ⟨b, hu, hv⟩) heq
  · intro v j hj
    have hset : {u : V | ρ u = j ∧ ∃ b : Fin m', v ∈ X' b ∧ u ∈ X' b} =
        {u : V | ρ u = j ∧ IntervalsOverlap s t v u} := by
      ext u; simp only [Set.mem_ofPred_eq, hoverlap_iff]
    rw [hset]
    exact hρ.ncard_higher_le v j hj
  · intro b hb
    have hprev := hnr (b.val - 1) (by omega)
    have hbeq : b.val - 1 + 1 = b.val := by omega
    simpa only [X', hbeq] using hprev

-- Sanity check: a 4-vertex path decomposition of width `1` admits a `4`-ranking with forward
-- co-occurrence degree at most `2`.
private theorem pathGraph_four_has_normalized_ranking :
    ∃ (m' : ℕ) (X' : Fin m' → Set (Fin 4)) (ρ : Fin 4 → Fin 4),
      (_root_.SimpleGraph.pathGraph 4).IsPathDecomposition X' ∧
      (∀ b : Fin m', (X' b).InjOn ρ) ∧
      (∀ (v : Fin 4) (j : Fin 4), ρ v < j →
        {u : Fin 4 | ρ u = j ∧ ∃ b : Fin m', v ∈ X' b ∧ u ∈ X' b}.ncard ≤ 2) := by
  obtain ⟨m, X, hPD, hbags⟩ :=
    (_root_.SimpleGraph.pathwidth_le_iff.mp
      ((_root_.SimpleGraph.pathwidth_pathGraph_of_two_le (n := 4) (by omega)).le))
  obtain ⟨m', X', ρ, _, hPD', _, hinj, hdeg, _⟩ :=
    exists_normalized_ranked_pathDecomposition (_root_.SimpleGraph.pathGraph 4) X hPD
      (fun i ↦ (hbags i).2)
  exact ⟨m', X', ρ, hPD', hinj, hdeg⟩

end PathDecompositionRanking

end PaperLib.SimpleGraph
