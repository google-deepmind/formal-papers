module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Basic
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Regular
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming and Inclusion–Exclusion for the Chromatic Index

This module establishes two classical exact characterizations of the chromatic index
`SimpleGraph.chromaticIndex` of a finite simple graph via matchings (independent sets of edges):

1. **Matching-cover dynamic programming (Lawler, 1976)**: for every edge subset `S ⊆ G.edgeFinset`,
   the minimum number of matchings covering `S` satisfies the subset recurrence
   `matchingCoverDP G S = 1 + min { matchingCoverDP G (S \ M) | ∅ ≠ M ⊆ S, M matching }` for
   nonempty `S`, with `matchingCoverDP G ∅ = 0`. Evaluating this recurrence on `G.edgeFinset`
   computes `G.chromaticIndex` in `O^*(3^{|E(G)|})` operations.
2. **Inclusion–exclusion formula (Björklund–Husfeldt–Koivisto, 2009)**: the number of `k`-tuples of
   matchings of `G` whose union equals `G.edgeFinset` is
   `∑_{S ⊆ E(G)} (-1)^{|E(G)| - |S|} · I_G(S)^k`, where `I_G(S)` counts matchings contained in `S`.
   Consequently, `G.EdgeColorable k` holds if and only if this alternating sum is positive, yielding
   an `O^*(2^{|E(G)|})` exact algorithm when combined with the fast zeta transform.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SimpleGraph.IsMatchingEdgeSet`: predicate asserting that a finite set of unordered pairs
  consists of pairwise vertex-disjoint edges of `G`.
* `PaperLib.SimpleGraph.matchingCoverDP`: exact minimum number of matchings covering an edge subset
  `S`, defined by strong recursion on `S.card`.
* `PaperLib.SimpleGraph.matchingCount`: number of matchings of `G` contained in an edge subset `S`.
* `PaperLib.SimpleGraph.matchingCoverIE`: alternating inclusion–exclusion sum counting `k`-tuples of
  matchings covering `G.edgeFinset`.

## Main results

* `PaperLib.SimpleGraph.edgeColorable_iff_exists_matching_cover`: `G.EdgeColorable k` holds iff
  `G.edgeFinset` is covered by `k` matchings (possibly overlapping).
* `PaperLib.SimpleGraph.matchingCoverDP_le_iff`: for `S ⊆ G.edgeFinset`, `matchingCoverDP G S ≤ k`
  iff `S` is covered by `k` matchings of `G`.
* `PaperLib.SimpleGraph.matchingCoverDP_edgeFinset_eq_chromaticIndex`:
  `(matchingCoverDP G G.edgeFinset : ℕ∞) = G.chromaticIndex`.
* `PaperLib.SimpleGraph.chromaticIndex_le_card_edgeFinset`: `G.chromaticIndex ≤ G.edgeFinset.card`.
* `PaperLib.SimpleGraph.matchingCoverIE_eq_card_covers`: `matchingCoverIE G k` equals the number of
  `k`-tuples of matchings whose union is `G.edgeFinset`.
* `PaperLib.SimpleGraph.edgeColorable_iff_matchingCoverIE_pos`:
  `G.EdgeColorable k ↔ 0 < matchingCoverIE G k`.

## References

* E. L. Lawler, *A note on the complexity of the chromatic number problem*, Information Processing
  Letters 5 (1976), no. 3, 66–67, doi:10.1016/0020-0190(76)90065-X.
* A. Björklund, T. Husfeldt, M. Koivisto, *Set partitioning via inclusion-exclusion*, SIAM Journal
  on Computing 39 (2009), no. 2, 546–563, doi:10.1137/070683933.
* Alexander S. Kulikov, Ivan Mihajlin, *If Edge Coloring is Hard under SETH, then SETH is
  False*, arXiv:2607.21276 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

variable {V : Type*}

/-- A finite set `M` of unordered pairs is a matching edge set of `G` when every element of `M` is
an edge of `G` and no two distinct edges in `M` share an endpoint. -/
@[expose] def IsMatchingEdgeSet (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∉ f

instance instDecidableIsMatchingEdgeSet [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Decidable (IsMatchingEdgeSet G M) := by
  have : ∀ e f : Sym2 V, Decidable (∀ v : V, v ∈ e → v ∉ f) := fun e f => by
    let b : Bool := Sym2.lift ⟨fun x y => decide (x ∉ f ∧ y ∉ f),
      fun x y => by simp [and_comm]⟩ e
    refine decidable_of_iff (b = true) ?_
    induction e using Sym2.ind with
    | _ x y =>
      simp only [b, Sym2.lift_mk, decide_eq_true_eq]
      constructor
      · intro ⟨hx, hy⟩ v hv
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      · intro h
        exact ⟨h x (Sym2.mem_mk_left x y), h y (Sym2.mem_mk_right x y)⟩
  exact inferInstanceAs (Decidable ((∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v : V, v ∈ e → v ∉ f))

/-- The empty edge set is a matching of every simple graph. -/
@[simp]
theorem isMatchingEdgeSet_empty (G : SimpleGraph V) : IsMatchingEdgeSet G ∅ :=
  ⟨by simp, by simp⟩

/-- Every singleton edge of `G` is a matching edge set of `G`. -/
theorem isMatchingEdgeSet_singleton {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsMatchingEdgeSet G {e} := by
  refine ⟨fun x hx => ?_, fun x hx y hy hne => ?_⟩
  · rw [Finset.mem_singleton.mp hx]; exact he
  · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne
    exact (hne rfl).elim

/-- Any subset of a matching edge set is a matching edge set. -/
theorem IsMatchingEdgeSet.subset {G : SimpleGraph V} {M N : Finset (Sym2 V)}
    (hM : IsMatchingEdgeSet G M) (hNM : N ⊆ M) : IsMatchingEdgeSet G N :=
  ⟨fun e he => hM.1 e (hNM he), fun e he f hf hne => hM.2 e (hNM he) f (hNM hf) hne⟩

/-- A proper edge-coloring induces a matching on each color class. -/
theorem isMatchingEdgeSet_colorClass [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (c : G.EdgeColoring (Fin k)) (i : Fin k) :
    IsMatchingEdgeSet G ((G.edgeFinset.attach).filter (fun e => c ⟨e.val,
      G.mem_edgeFinset.mp e.property⟩ = i) |>.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  refine ⟨fun e he => ?_, fun e he f hf hne v hv hf' => ?_⟩
  · obtain ⟨⟨e, heG⟩, -, rfl⟩ := Finset.mem_map.mp he
    exact G.mem_edgeFinset.mp heG
  · obtain ⟨⟨e, heG⟩, heF, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨⟨f, hfG⟩, hfF, rfl⟩ := Finset.mem_map.mp hf
    rw [Finset.mem_filter] at heF hfF
    have hne' : (⟨e, G.mem_edgeFinset.mp heG⟩ : G.edgeSet) ≠ ⟨f, G.mem_edgeFinset.mp hfG⟩ :=
      fun h => hne (congrArg Subtype.val h)
    exact c.ne_of_mem hne' hv hf' (heF.2.trans hfF.2.symm)

/-- A simple graph is `k`-edge-colorable if and only if its edge set is covered by `k` matchings
(allowing overlaps between the matchings). -/
theorem edgeColorable_iff_exists_matching_cover [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.EdgeColorable k ↔
      ∃ M : Fin k → Finset (Sym2 V),
        (∀ i, IsMatchingEdgeSet G (M i)) ∧ ∀ e ∈ G.edgeFinset, ∃ i, e ∈ M i := by
  classical
  constructor
  · rintro ⟨c⟩
    refine ⟨fun i => (G.edgeFinset.attach.filter (fun e => c ⟨e.val,
        G.mem_edgeFinset.mp e.property⟩ = i)).map ⟨Subtype.val, Subtype.val_injective⟩,
      fun i => isMatchingEdgeSet_colorClass c i, fun e he => ?_⟩
    refine ⟨c ⟨e, G.mem_edgeFinset.mp he⟩, Finset.mem_map.mpr ⟨⟨e, he⟩, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩
  · rintro ⟨M, hM, hcov⟩
    let col : G.edgeSet → Fin k := fun e => (hcov e.val (G.mem_edgeFinset.mpr e.property)).choose
    have hcol : ∀ e : G.edgeSet, e.val ∈ M (col e) :=
      fun e => (hcov e.val (G.mem_edgeFinset.mpr e.property)).choose_spec
    refine ⟨EdgeColoring.mk col fun e f v hef hve hvf hceq => ?_⟩
    have hf : f.val ∈ M (col e) := hceq ▸ hcol f
    exact (hM (col e)).2 e.val (hcol e) f.val hf (fun h => hef (Subtype.ext h)) v hve hvf

/-- The filtered powerset of nonempty matching subsets of `S`. -/
@[expose] def nonemptyMatchings [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  S.powerset.filter fun M => M.Nonempty ∧ IsMatchingEdgeSet G M

theorem mem_nonemptyMatchings [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S M : Finset (Sym2 V)} :
    M ∈ nonemptyMatchings G S ↔ M ⊆ S ∧ M.Nonempty ∧ IsMatchingEdgeSet G M := by
  simp only [nonemptyMatchings, Finset.mem_filter, Finset.mem_powerset]

/-- For a nonempty edge subset `S ⊆ G.edgeFinset`, `nonemptyMatchings G S` is nonempty. -/
theorem nonemptyMatchings_nonempty [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset (Sym2 V)} (hSG : S ⊆ G.edgeFinset) (hS : S.Nonempty) :
    (nonemptyMatchings G S).Nonempty := by
  obtain ⟨e, he⟩ := hS
  refine ⟨{e}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he),
    Finset.singleton_nonempty e, isMatchingEdgeSet_singleton (by simpa using hSG he)⟩⟩

/-- Exact minimum number of matchings of `G` needed to cover the edge subset `S`, computed by
Lawler's subset dynamic programming recurrence. Returns `S.card` on invalid inputs where
`nonemptyMatchings G S` is empty (never reached when `S ⊆ G.edgeFinset`). -/
def matchingCoverDP [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) : ℕ :=
  if h : S = ∅ then 0
  else if hne : (nonemptyMatchings G S).Nonempty then
    1 + (nonemptyMatchings G S).attach.inf'
      (hne.elim fun M hM => ⟨⟨M, hM⟩, Finset.mem_attach _ _⟩) (fun M =>
      have : (S \ M.val).card < S.card := by
        have hM := (Finset.mem_filter.mp M.property).2.1
        have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp M.property).1
        obtain ⟨e, he⟩ := hM
        exact Finset.card_lt_card (Finset.sdiff_ssubset hsub ⟨e, he⟩)
      matchingCoverDP G (S \ M.val))
  else S.card
termination_by S.card

/-- The matching-cover DP value of the empty edge set is `0`. -/
@[simp]
theorem matchingCoverDP_empty [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    matchingCoverDP G ∅ = 0 := by
  rw [matchingCoverDP]
  simp

/-- Unfolding recurrence for `matchingCoverDP` on a nonempty edge subset `S ⊆ G.edgeFinset`. -/
theorem matchingCoverDP_eq_succ_inf' [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset (Sym2 V)} (hSG : S ⊆ G.edgeFinset) (hS : S.Nonempty) :
    matchingCoverDP G S =
      1 + (nonemptyMatchings G S).inf' (nonemptyMatchings_nonempty hSG hS)
        (fun M => matchingCoverDP G (S \ M)) := by
  have hne : S ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr hS
  have hM : (nonemptyMatchings G S).Nonempty := nonemptyMatchings_nonempty hSG hS
  rw [matchingCoverDP]
  simp only [hne, hM, ↓reduceDIte]
  congr 1
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun M hM =>
      Finset.inf'_le (f := fun x : {x // x ∈ nonemptyMatchings G S} =>
        matchingCoverDP G (S \ x.val)) (Finset.mem_attach _ ⟨M, hM⟩)
  · exact Finset.le_inf' _ _ fun M _ =>
      Finset.inf'_le (f := fun M => matchingCoverDP G (S \ M)) M.property

/-- A subset `S ⊆ G.edgeFinset` has `matchingCoverDP G S ≤ k` if and only if `S` can be covered by
`k` matchings of `G`. -/
theorem matchingCoverDP_le_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset (Sym2 V)} (hSG : S ⊆ G.edgeFinset) (k : ℕ) :
    matchingCoverDP G S ≤ k ↔
      ∃ M : Fin k → Finset (Sym2 V),
        (∀ i, IsMatchingEdgeSet G (M i)) ∧ ∀ e ∈ S, ∃ i, e ∈ M i := by
  induction hn : S.card using Nat.strong_induction_on generalizing S k with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [matchingCoverDP_empty, Nat.zero_le, true_iff]
      exact ⟨fun _ => ∅, fun _ => isMatchingEdgeSet_empty G,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    · rw [matchingCoverDP_eq_succ_inf' G hSG hS]
      constructor
      · intro hle
        cases k with
        | zero => omega
        | succ k =>
          have hinf : (nonemptyMatchings G S).inf' (nonemptyMatchings_nonempty hSG hS)
              (fun M => matchingCoverDP G (S \ M)) ≤ k := by omega
          obtain ⟨M₀, hM₀_mem, hM₀_le⟩ := Finset.exists_mem_eq_inf'
            (nonemptyMatchings_nonempty hSG hS) (fun M => matchingCoverDP G (S \ M))
          rw [hM₀_le] at hinf
          have hM₀_sub : M₀ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hM₀_mem).1
          have hM₀_ne : M₀.Nonempty := (Finset.mem_filter.mp hM₀_mem).2.1
          have hM₀_match : IsMatchingEdgeSet G M₀ := (Finset.mem_filter.mp hM₀_mem).2.2
          have hlt : (S \ M₀).card < n := by
            rw [← hn]
            obtain ⟨e, he⟩ := hM₀_ne
            exact Finset.card_lt_card (Finset.sdiff_ssubset hM₀_sub ⟨e, he⟩)
          obtain ⟨M, hM, hcov⟩ :=
            (ih (S \ M₀).card hlt (Finset.sdiff_subset.trans hSG) k rfl).mp hinf
          refine ⟨Fin.cons M₀ M, fun i => Fin.cases hM₀_match hM i, fun e he => ?_⟩
          by_cases heM₀ : e ∈ M₀
          · exact ⟨0, by simpa using heM₀⟩
          · obtain ⟨i, hi⟩ := hcov e (Finset.mem_sdiff.mpr ⟨he, heM₀⟩)
            exact ⟨i.succ, by simpa using hi⟩
      · rintro ⟨M, hM, hcov⟩
        cases k with
        | zero =>
          obtain ⟨e, he⟩ := hS
          obtain ⟨i, -⟩ := hcov e he
          exact Fin.elim0 i
        | succ k =>
          let M₀ : Finset (Sym2 V) := S ∩ M 0
          by_cases hM₀_ne : M₀.Nonempty
          · have hM₀_mem : M₀ ∈ nonemptyMatchings G S :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,
                hM₀_ne, (hM 0).subset Finset.inter_subset_right⟩
            have hlt : (S \ M₀).card < n := by
              rw [← hn]
              obtain ⟨e, he⟩ := hM₀_ne
              exact Finset.card_lt_card (Finset.sdiff_ssubset Finset.inter_subset_left ⟨e, he⟩)
            have hrest : matchingCoverDP G (S \ M₀) ≤ k := by
              refine (ih (S \ M₀).card hlt (Finset.sdiff_subset.trans hSG) k rfl).mpr
                ⟨fun i => M i.succ, fun i => hM i.succ, fun e he => ?_⟩
              obtain ⟨heS, henot⟩ := Finset.mem_sdiff.mp he
              obtain ⟨i, hi⟩ := hcov e heS
              refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
              intro h0
              exact (henot (Finset.mem_inter.mpr ⟨heS, h0⟩)).elim
            have hinf := Finset.inf'_le (f := fun N => matchingCoverDP G (S \ N)) hM₀_mem
            omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hM₀_ne
            have hzero : ∀ e ∈ S, e ∉ M 0 := fun e heS he0 =>
              (Finset.notMem_empty e) (hM₀_ne ▸ Finset.mem_inter.mpr ⟨heS, he0⟩)
            obtain ⟨e₀, he₀⟩ := hS
            have hM₀_mem : ({e₀} : Finset (Sym2 V)) ∈ nonemptyMatchings G S :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he₀),
                Finset.singleton_nonempty e₀, isMatchingEdgeSet_singleton (by simpa using hSG he₀)⟩
            have hlt : (S \ {e₀}).card < n := by
              rw [← hn]
              exact Finset.card_lt_card
                (Finset.sdiff_ssubset (Finset.singleton_subset_iff.mpr he₀) ⟨e₀,
                  Finset.mem_singleton_self _⟩)
            have hrest : matchingCoverDP G (S \ {e₀}) ≤ k := by
              refine (ih (S \ {e₀}).card hlt (Finset.sdiff_subset.trans hSG) k rfl).mpr
                ⟨fun i => M i.succ, fun i => hM i.succ, fun e he => ?_⟩
              have heS : e ∈ S := (Finset.mem_sdiff.mp he).1
              obtain ⟨i, hi⟩ := hcov e heS
              exact Fin.cases (fun h0 => (hzero e heS h0).elim) (fun j hj => ⟨j, hj⟩) i hi
            have hinf := Finset.inf'_le (f := fun N => matchingCoverDP G (S \ N)) hM₀_mem
            omega

/-- The matching-cover DP value on `G.edgeFinset` is bounded by `G.edgeFinset.card`. -/
theorem matchingCoverDP_edgeFinset_le_card [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    matchingCoverDP G G.edgeFinset ≤ G.edgeFinset.card := by
  rw [matchingCoverDP_le_iff G (Finset.Subset.refl _)]
  let e : Fin G.edgeFinset.card ≃ G.edgeFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm
  refine ⟨fun i => {(e i).val},
    fun i => isMatchingEdgeSet_singleton (G.mem_edgeFinset.mp (e i).property),
    fun x hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-- Every finite simple graph is edge-colorable with `G.edgeFinset.card` colors. -/
theorem edgeColorable_card_edgeFinset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.EdgeColorable G.edgeFinset.card := by
  classical
  rw [edgeColorable_iff_exists_matching_cover, ← matchingCoverDP_le_iff G (Finset.Subset.refl _)]
  exact matchingCoverDP_edgeFinset_le_card G

/-- The chromatic index of a finite simple graph is at most the number of edges. -/
theorem chromaticIndex_le_card_edgeFinset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chromaticIndex ≤ G.edgeFinset.card :=
  (chromaticIndex_le_iff_edgeColorable G).mpr (edgeColorable_card_edgeFinset G)

/-- The matching-cover DP value on `G.edgeFinset` equals `G.chromaticIndex`. -/
theorem matchingCoverDP_edgeFinset_eq_chromaticIndex [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (matchingCoverDP G G.edgeFinset : ℕ∞) = G.chromaticIndex := by
  have hiff : ∀ k : ℕ, matchingCoverDP G G.edgeFinset ≤ k ↔ G.chromaticIndex ≤ k := fun k => by
    rw [matchingCoverDP_le_iff G (Finset.Subset.refl _), ← edgeColorable_iff_exists_matching_cover,
      ← chromaticIndex_le_iff_edgeColorable]
  have hfin : G.chromaticIndex ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (chromaticIndex_le_card_edgeFinset G)
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hfin
  change G.chromaticIndex = (k : ℕ∞) at hk
  rw [hk]
  apply le_antisymm
  · exact Nat.cast_le.mpr ((hiff k).mpr (hk ▸ le_rfl))
  · exact (hiff (matchingCoverDP G G.edgeFinset)).mp le_rfl |> fun h => hk ▸ h

/-- Number of matchings of `G` contained in the edge subset `S`. -/
def matchingCount [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) : ℕ :=
  (S.powerset.filter (IsMatchingEdgeSet G)).card

/-- Alternating inclusion–exclusion sum of Björklund–Husfeldt–Koivisto counting `k`-tuples of
matchings of `G` whose union equals `G.edgeFinset`. -/
def matchingCoverIE [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : ℤ :=
  ∑ S ∈ G.edgeFinset.powerset,
    (-1 : ℤ) ^ (G.edgeFinset.card - S.card) * (matchingCount G S : ℤ) ^ k

private theorem sum_powerset_neg_one_pow_sub [DecidableEq V] (R : Finset (Sym2 V)) :
    ∑ T ∈ R.powerset, (-1 : ℤ) ^ (R.card - T.card) = if R = ∅ then 1 else 0 := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a R ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard : (insert a R).card = R.card + 1 := Finset.card_insert_of_notMem ha
      rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq => by
        have h1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
        have h2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (Finset.erase · a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
      have h1 : ∑ T ∈ R.powerset, (-1 : ℤ) ^ ((insert a R).card - T.card) =
          - ∑ T ∈ R.powerset, (-1 : ℤ) ^ (R.card - T.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hle : T.card ≤ R.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
        rw [hcard, show R.card + 1 - T.card = (R.card - T.card) + 1 by omega, pow_succ]
        ring
      have h2 : ∑ T ∈ R.powerset, (-1 : ℤ) ^ ((insert a R).card - (insert a T).card) =
          ∑ T ∈ R.powerset, (-1 : ℤ) ^ (R.card - T.card) := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [hcard, Finset.card_insert_of_notMem haT, Nat.add_sub_add_right]
      rw [h1, h2, neg_add_cancel]
      simp only [(Finset.insert_nonempty a R).ne_empty, ↓reduceIte]
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hS2
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))

/-- `matchingCoverIE G k` equals the number of `k`-tuples of matchings of `G` whose union is
`G.edgeFinset`. -/
theorem matchingCoverIE_eq_card_covers [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    matchingCoverIE G k =
      (((Fintype.piFinset fun _ : Fin k =>
          G.edgeFinset.powerset.filter (IsMatchingEdgeSet G)).filter
        fun M => Finset.univ.biUnion M = G.edgeFinset).card : ℤ) := by
  classical
  let E := G.edgeFinset
  let MAll := E.powerset.filter (IsMatchingEdgeSet G)
  have hpow : ∀ S ∈ E.powerset, (matchingCount G S : ℤ) ^ k =
      ∑ M ∈ Fintype.piFinset (fun _ : Fin k => MAll),
        if ∀ i, M i ⊆ S then (1 : ℤ) else 0 := by
    intro S hS
    have hSE : S ⊆ E := Finset.mem_powerset.mp hS
    have hsub : S.powerset.filter (IsMatchingEdgeSet G) = MAll.filter (fun M => M ⊆ S) := by
      ext M
      simp only [MAll, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨hMS, hM⟩ => ⟨⟨hMS.trans hSE, hM⟩, hMS⟩, fun ⟨⟨_, hM⟩, hMS⟩ => ⟨hMS, hM⟩⟩
    have hcard_eq : (matchingCount G S) ^ k =
        ((Fintype.piFinset fun _ : Fin k => MAll).filter fun M => ∀ i, M i ⊆ S).card := by
      have h1 : (Fintype.piFinset fun _ : Fin k => MAll.filter fun M => M ⊆ S) =
          (Fintype.piFinset fun _ : Fin k => MAll).filter fun M => ∀ i, M i ⊆ S := by
        ext M
        simp [Fintype.mem_piFinset, forall_and]
      rw [← h1, Fintype.card_piFinset]
      simp [matchingCount, hsub]
    rw [← Nat.cast_pow, hcard_eq, Finset.card_filter, Nat.cast_sum]
    simp
  unfold matchingCoverIE
  calc
    ∑ S ∈ E.powerset, (-1 : ℤ) ^ (E.card - S.card) * (matchingCount G S : ℤ) ^ k
      = ∑ S ∈ E.powerset, ∑ M ∈ Fintype.piFinset (fun _ : Fin k => MAll),
          (-1 : ℤ) ^ (E.card - S.card) * (if ∀ i, M i ⊆ S then 1 else 0) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hpow S hS, Finset.mul_sum]
    _ = ∑ M ∈ Fintype.piFinset (fun _ : Fin k => MAll),
          ∑ S ∈ E.powerset, (-1 : ℤ) ^ (E.card - S.card) * (if ∀ i, M i ⊆ S then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ M ∈ Fintype.piFinset (fun _ : Fin k => MAll),
          if Finset.univ.biUnion M = E then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun M hM => ?_
        have hME : ∀ i, M i ⊆ E := fun i =>
          Finset.mem_powerset.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hM) i)).1
        let U := Finset.univ.biUnion M
        have hUE : U ⊆ E := Finset.biUnion_subset.mpr fun i _ => hME i
        have hfilt : (∑ S ∈ E.powerset,
            (-1 : ℤ) ^ (E.card - S.card) * (if ∀ i, M i ⊆ S then 1 else 0)) =
            ∑ S ∈ E.powerset.filter (fun S => U ⊆ S), (-1 : ℤ) ^ (E.card - S.card) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hiff : (∀ i, M i ⊆ S) ↔ U ⊆ S := by
            simp [U]
          simp [hiff]
        rw [hfilt]
        let R := E \ U
        have hbij : ∑ S ∈ E.powerset.filter (fun S => U ⊆ S), (-1 : ℤ) ^ (E.card - S.card) =
            ∑ T ∈ R.powerset, (-1 : ℤ) ^ (R.card - T.card) := by
          refine (Finset.sum_bij (fun T _ => U ∪ T) ?_ ?_ ?_ ?_).symm
          · intro T hT
            have hTR : T ⊆ R := Finset.mem_powerset.mp hT
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr (Finset.union_subset hUE (hTR.trans Finset.sdiff_subset)),
                Finset.subset_union_left⟩
          · intro T₁ hT₁ T₂ hT₂ heq
            have h1 : Disjoint U T₁ :=
              Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT₁)
            have h2 : Disjoint U T₂ :=
              Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT₂)
            have := congrArg (· \ U) heq
            simpa [Finset.union_sdiff_cancel_left h1, Finset.union_sdiff_cancel_left h2] using this
          · intro S hS
            obtain ⟨hSE, hUS⟩ := Finset.mem_filter.mp hS
            refine ⟨S \ U, Finset.mem_powerset.mpr
              (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hSE) (Finset.Subset.refl _)),
              Finset.union_sdiff_of_subset hUS⟩
          · intro T hT
            have hTR : T ⊆ R := Finset.mem_powerset.mp hT
            have hdisj : Disjoint U T := Finset.disjoint_sdiff.mono_right hTR
            have hER : E.card = U.card + R.card := by
              have hcard := Finset.card_sdiff_add_card_eq_card hUE
              change R.card + U.card = E.card at hcard
              omega
            rw [Finset.card_union_of_disjoint hdisj, hER]
            congr 1
            omega
        rw [hbij, sum_powerset_neg_one_pow_sub]
        have hRemp : R = ∅ ↔ U = E := by
          rw [Finset.sdiff_eq_empty_iff_subset]
          exact ⟨fun h => Finset.Subset.antisymm hUE h, fun h => h ▸ Finset.Subset.refl _⟩
        simp [hRemp, U]
    _ = _ := by
        rw [← Finset.sum_filter]
        simp [MAll, E]

/-- Björklund–Husfeldt–Koivisto inclusion–exclusion criterion: a finite simple graph is
`k`-edge-colorable if and only if `matchingCoverIE G k` is strictly positive. -/
theorem edgeColorable_iff_matchingCoverIE_pos [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.EdgeColorable k ↔ 0 < matchingCoverIE G k := by
  rw [matchingCoverIE_eq_card_covers, Int.natCast_pos, Finset.card_pos,
    edgeColorable_iff_exists_matching_cover]
  constructor
  · rintro ⟨M, hM, hcov⟩
    let M' : Fin k → Finset (Sym2 V) := fun i => G.edgeFinset ∩ M i
    refine ⟨M', Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,
        (hM i).subset Finset.inter_subset_right⟩, ?_⟩⟩
    ext e
    simp only [M', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    exact ⟨fun ⟨_, he, _⟩ => he, fun he => let ⟨i, hi⟩ := hcov e he; ⟨i, he, hi⟩⟩
  · rintro ⟨M, hM⟩
    obtain ⟨hMpi, hunion⟩ := Finset.mem_filter.mp hM
    refine ⟨M, fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hMpi i)).2, fun e he => ?_⟩
    rw [← hunion, Finset.mem_biUnion] at he
    obtain ⟨i, -, hi⟩ := he
    exact ⟨i, hi⟩

/-! ### Private non-vacuity and sharpness checks -/

private theorem top_fin3_edgeFinset_card :
    (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
  have heq : (⊤ : SimpleGraph (Fin 3)).edgeFinset =
      {s((0 : Fin 3), 1), s(0, 2), s(1, 2)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      revert a b
      decide
  rw [heq, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_singleton]

private theorem not_edgeColorable_top_fin3_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).EdgeColorable 2 := by
  rintro ⟨c⟩
  have h01 : s((0 : Fin 3), 1) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by simp
  have h02 : s((0 : Fin 3), 2) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by simp
  have h12 : s((1 : Fin 3), 2) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := by simp
  have c1 : (c ⟨_, h01⟩).val ≠ (c ⟨_, h02⟩).val :=
    Fin.val_ne_of_ne (EdgeColoring.ne_of_mem c (by simp [Subtype.ext_iff])
      (Sym2.mem_mk_left 0 1) (Sym2.mem_mk_left 0 2))
  have c2 : (c ⟨_, h01⟩).val ≠ (c ⟨_, h12⟩).val :=
    Fin.val_ne_of_ne (EdgeColoring.ne_of_mem c (by simp [Subtype.ext_iff])
      (Sym2.mem_mk_right 0 1) (Sym2.mem_mk_left 1 2))
  have c3 : (c ⟨_, h02⟩).val ≠ (c ⟨_, h12⟩).val :=
    Fin.val_ne_of_ne (EdgeColoring.ne_of_mem c (by simp [Subtype.ext_iff])
      (Sym2.mem_mk_right 0 2) (Sym2.mem_mk_right 1 2))
  omega

private example : matchingCoverDP (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)).edgeFinset =
    3 := by
  have hle : matchingCoverDP (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)).edgeFinset ≤ 3 :=
    top_fin3_edgeFinset_card ▸ matchingCoverDP_edgeFinset_le_card (⊤ : SimpleGraph (Fin 3))
  have hgt : ¬ matchingCoverDP (⊤ : SimpleGraph (Fin 3))
      (⊤ : SimpleGraph (Fin 3)).edgeFinset ≤ 2 := by
    rw [matchingCoverDP_le_iff _ (Finset.Subset.refl _), ← edgeColorable_iff_exists_matching_cover]
    exact not_edgeColorable_top_fin3_two
  omega

private example : matchingCoverIE (⊤ : SimpleGraph (Fin 3)) 2 = 0 := by
  have hnonneg : 0 ≤ matchingCoverIE (⊤ : SimpleGraph (Fin 3)) 2 := by
    rw [matchingCoverIE_eq_card_covers]
    exact Int.natCast_nonneg _
  have hnpos : ¬ 0 < matchingCoverIE (⊤ : SimpleGraph (Fin 3)) 2 := by
    rw [← edgeColorable_iff_matchingCoverIE_pos]
    exact not_edgeColorable_top_fin3_two
  omega

private example : 0 < matchingCoverIE (⊤ : SimpleGraph (Fin 3)) 3 := by
  rw [← edgeColorable_iff_matchingCoverIE_pos]
  exact top_fin3_edgeFinset_card ▸ edgeColorable_card_edgeFinset (⊤ : SimpleGraph (Fin 3))

end PaperLib.SimpleGraph
