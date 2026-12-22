module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.CellularDecomposition
public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.WiringRealization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

/-!
# Serre Graph Skeleton and Slot-Event Combinatorics of Wiring Diagrams

This module extracts the finite combinatorial one-skeleton
`PaperLib.LineArrangement.wiringGraph W` of a projective wiring diagram
`W : LineArrangement.WiringDiagram n` as a connected `TauCeti.SerreGraph` over `W.VertexIndex`,
together with ordered slope indices, per-slot event chains, gap-closing event chains, vertex
counts, edge counts, and exact vertex degrees.

## Main definitions

- `PaperLib.LineArrangement.slopeFinset`, `PaperLib.LineArrangement.slopeEquiv`,
  `PaperLib.LineArrangement.slopeFun`, `PaperLib.LineArrangement.slopeIndex`: ordered bijection
  from `Fin (slopeFinset W).card` onto realized slopes `Set.range W.slope`.
- `PaperLib.LineArrangement.slotEvents`, `PaperLib.LineArrangement.firstEvent`,
  `PaperLib.LineArrangement.nextAfter`, `PaperLib.LineArrangement.prevInSlot`,
  `PaperLib.LineArrangement.lastEvent`: ordered event chains along vertical wire slots and their
  boundary endpoints.
- `PaperLib.LineArrangement.gapCloseEvents`, `PaperLib.LineArrangement.firstCloseEvent`,
  `PaperLib.LineArrangement.nextCloseEvent`, `PaperLib.LineArrangement.prevCloseEvent`,
  `PaperLib.LineArrangement.lastCloseEvent`: ordered crossing events closing the gap between
  adjacent slots.
- `PaperLib.LineArrangement.WiringGeomEdge`, `PaperLib.LineArrangement.WiringDart`,
  `PaperLib.LineArrangement.wiringGraph`: the finite combinatorial Serre one-skeleton of `W`.

## Main results

- `PaperLib.LineArrangement.card_wiringGraph_V`, `PaperLib.LineArrangement.card_wiringGeomEdge`,
  `PaperLib.LineArrangement.connected_wiringGraph`,
  `PaperLib.LineArrangement.vertexDegree_wiringGraph_inl`,
  `PaperLib.LineArrangement.vertexDegree_wiringGraph_inr`: connectivity, cardinalities, and exact
  vertex degrees of `wiringGraph W` proved unconditionally under standard Lean axioms.

## References

- B. Grünbaum, *Arrangements and Spreads*, CBMS Reg. Conf. Ser. Math. 10, AMS, 1972.
- J. E. Goodman and R. Pollack, *Semispaces of configurations, cell complexes of arrangements*,
  J. Combin. Theory Ser. A 37 (1984), 257–293.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open LineArrangement TauCeti

namespace PaperLib.LineArrangement

section ListPairwiseHelpers

private lemma pairwise_finRange_lt (m : ℕ) :
    (List.finRange m).Pairwise (fun a b : Fin m ↦ a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

/-- Every member of a strictly increasing list of `Fin m` is bounded below by its head. -/
lemma pairwise_head_le {m : ℕ} {l : List (Fin m)}
    (hp : l.Pairwise (fun a b ↦ a.val < b.val)) (hne : l ≠ []) {x : Fin m} (hx : x ∈ l) :
    (l.head hne).val ≤ x.val := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a as =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hp).1 x hmem).le

/-- Every member of a strictly increasing list of `Fin m` is bounded above by its last element. -/
lemma pairwise_le_getLast {m : ℕ} {l : List (Fin m)}
    (hp : l.Pairwise (fun a b ↦ a.val < b.val)) (hne : l ≠ []) {x : Fin m} (hx : x ∈ l) :
    x.val ≤ (l.getLast hne).val := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_rfl
      · simp at hmem
    | cons b bs =>
      have hne' : b :: bs ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons hne']
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ((List.pairwise_cons.mp hp).1 _ (List.getLast_mem hne')).le
      · exact ih (List.pairwise_cons.mp hp).2 hne' hmem

/-- Characterization of the head of `{u ∈ l | t < u}` for strictly increasing `l`. -/
lemma filter_gt_head?_eq_some_iff {m : ℕ} {l : List (Fin m)}
    (hp : l.Pairwise (fun a b ↦ a.val < b.val)) (t t' : Fin m) :
    (l.filter (fun u ↦ decide (t.val < u.val))).head? = some t' ↔
      t' ∈ l ∧ t.val < t'.val ∧ ∀ u ∈ l, t.val < u.val → t'.val ≤ u.val := by
  let lf := l.filter (fun u ↦ decide (t.val < u.val))
  have hpf : lf.Pairwise (fun a b ↦ a.val < b.val) := hp.filter _
  constructor
  · intro h
    cases hlf : lf with
    | nil =>
      have hnil : lf.head? = none := by rw [hlf, List.head?_nil]
      change lf.head? = some t' at h
      rw [hnil] at h
      cases h
    | cons a as =>
      have hhead : lf.head? = some a := by rw [hlf, List.head?_cons]
      change lf.head? = some t' at h
      rw [hhead, Option.some.injEq] at h
      subst h
      have ha : a ∈ lf := hlf ▸ List.mem_cons_self
      rw [List.mem_filter, decide_eq_true_eq] at ha
      refine ⟨ha.1, ha.2, fun u hu hut ↦ ?_⟩
      have hne : lf ≠ [] := by rw [hlf]; exact List.cons_ne_nil a as
      have hle := pairwise_head_le hpf hne (List.mem_filter.mpr ⟨hu, decide_eq_true hut⟩)
      simp only [hlf, List.head_cons] at hle
      exact hle
  · rintro ⟨ht', ht'_gt, hmin⟩
    have ht'_lf : t' ∈ lf := List.mem_filter.mpr ⟨ht', decide_eq_true ht'_gt⟩
    have hne : lf ≠ [] := List.ne_nil_of_mem ht'_lf
    cases hlf : lf with
    | nil => exact absurd hlf hne
    | cons a as =>
      have ha : a ∈ lf := hlf ▸ List.mem_cons_self
      rw [List.mem_filter, decide_eq_true_eq] at ha
      have h1 : t'.val ≤ a.val := hmin a ha.1 ha.2
      have h2 : a.val ≤ t'.val := by
        have hle := pairwise_head_le hpf hne ht'_lf
        simp only [hlf, List.head_cons] at hle
        exact hle
      change lf.head? = some t'
      rw [hlf, List.head?_cons, Fin.ext (le_antisymm h2 h1)]

/-- Characterization of emptiness of `{u ∈ l | t < u}`. -/
lemma filter_gt_head?_eq_none_iff {m : ℕ} (l : List (Fin m)) (t : Fin m) :
    (l.filter (fun u ↦ decide (t.val < u.val))).head? = none ↔
      ∀ u ∈ l, u.val ≤ t.val := by
  rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
  simp only [decide_eq_true_eq, not_lt]

/-- Characterization of the last element of `{u ∈ l | u < t}` for strictly increasing `l`. -/
lemma filter_lt_getLast?_eq_some_iff {m : ℕ} {l : List (Fin m)}
    (hp : l.Pairwise (fun a b ↦ a.val < b.val)) (t t₀ : Fin m) :
    (l.filter (fun u ↦ decide (u.val < t.val))).getLast? = some t₀ ↔
      t₀ ∈ l ∧ t₀.val < t.val ∧ ∀ u ∈ l, u.val < t.val → u.val ≤ t₀.val := by
  let lf := l.filter (fun u ↦ decide (u.val < t.val))
  have hpf : lf.Pairwise (fun a b ↦ a.val < b.val) := hp.filter _
  constructor
  · intro h
    cases hlf : lf with
    | nil =>
      have hnil : lf.getLast? = none := by rw [hlf, List.getLast?_nil]
      change lf.getLast? = some t₀ at h
      rw [hnil] at h
      cases h
    | cons a as =>
      have hne : lf ≠ [] := by rw [hlf]; exact List.cons_ne_nil a as
      change lf.getLast? = some t₀ at h
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h
      have ht₀ : t₀ ∈ lf := h ▸ List.getLast_mem hne
      rw [List.mem_filter, decide_eq_true_eq] at ht₀
      refine ⟨ht₀.1, ht₀.2, fun u hu hut ↦ ?_⟩
      have hle := pairwise_le_getLast hpf hne (List.mem_filter.mpr ⟨hu, decide_eq_true hut⟩)
      rwa [h] at hle
  · rintro ⟨ht₀, ht₀_lt, hmax⟩
    have ht₀_lf : t₀ ∈ lf := List.mem_filter.mpr ⟨ht₀, decide_eq_true ht₀_lt⟩
    have hne : lf ≠ [] := List.ne_nil_of_mem ht₀_lf
    change lf.getLast? = some t₀
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq]
    have hlast := List.getLast_mem hne
    rw [List.mem_filter, decide_eq_true_eq] at hlast
    exact Fin.ext (le_antisymm (hmax _ hlast.1 hlast.2) (pairwise_le_getLast hpf hne ht₀_lf))

/-- Characterization of emptiness of `{u ∈ l | u < t}`. -/
lemma filter_lt_getLast?_eq_none_iff {m : ℕ} (l : List (Fin m)) (t : Fin m) :
    (l.filter (fun u ↦ decide (u.val < t.val))).getLast? = none ↔
      ∀ u ∈ l, t.val ≤ u.val := by
  rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
  simp only [decide_eq_true_eq, not_lt]

end ListPairwiseHelpers

section SlopeAndEventCombinatorics

private instance instDecidableInEvent {n : ℕ} {W : WiringDiagram n}
    (t : Fin W.numEvents) (i : Fin n) : Decidable (W.inEvent t i) :=
  inferInstanceAs (Decidable (W.leftIdx t ≤ (W.permAt t.val i).val ∧
    (W.permAt t.val i).val ≤ W.rightIdx t))

/-- Finite set of all asymptotic wire slopes realized by `W`. -/
@[expose] def slopeFinset {n : ℕ} (W : WiringDiagram n) : Finset ℤ :=
  Finset.univ.image W.slope

/-- Coercion of `slopeFinset W` to `Set ℤ` equals `Set.range W.slope`. -/
@[simp] lemma coe_slopeFinset {n : ℕ} (W : WiringDiagram n) :
    (slopeFinset W : Set ℤ) = Set.range W.slope := by
  simp [slopeFinset]

/-- Membership in `slopeFinset W` characterizes `Set.range W.slope`. -/
@[simp] lemma mem_slopeFinset_iff {n : ℕ} (W : WiringDiagram n) (z : ℤ) :
    z ∈ slopeFinset W ↔ z ∈ Set.range W.slope := by
  simp [slopeFinset]

/-- Cardinality of `slopeFinset W` equals `(Set.range W.slope).ncard`. -/
lemma slopeFinset_card_eq_ncard {n : ℕ} (W : WiringDiagram n) :
    (slopeFinset W).card = (Set.range W.slope).ncard := by
  rw [← coe_slopeFinset W, Set.ncard_coe_finset]

/-- Order-reversing bijection from `Fin (slopeFinset W).card` onto `Set.range W.slope`. -/
def slopeEquiv {n : ℕ} (W : WiringDiagram n) :
    Fin (slopeFinset W).card ≃ ↥(Set.range W.slope) :=
  (Fin.revPerm.trans ((slopeFinset W).orderIsoOfFin rfl).toEquiv).trans
    (Equiv.subtypeEquivRight (mem_slopeFinset_iff W))

/-- Ordered slope enumeration `Fin (slopeFinset W).card → ↥(Set.range W.slope)`. -/
@[expose] def slopeFun {n : ℕ} (W : WiringDiagram n) (k : Fin (slopeFinset W).card) :
    ↥(Set.range W.slope) :=
  slopeEquiv W k

/-- `slopeFun W` is strictly antitone on the slope values in `ℤ`. -/
lemma slopeFun_strictAnti {n : ℕ} (W : WiringDiagram n) :
    StrictAnti (fun k : Fin (slopeFinset W).card ↦ (slopeFun W k).val) := by
  intro i j hij
  dsimp only [slopeFun, slopeEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply,
    RelIso.coe_fn_toEquiv]
  exact ((slopeFinset W).orderIsoOfFin rfl).strictMono (Fin.rev_lt_rev.mpr hij)

/-- `slopeFun W` is injective. -/
lemma slopeFun_eq_iff {n : ℕ} (W : WiringDiagram n)
    {k₁ k₂ : Fin (slopeFinset W).card} :
    slopeFun W k₁ = slopeFun W k₂ ↔ k₁ = k₂ :=
  (slopeEquiv W).injective.eq_iff

/-- Index in `Fin (slopeFinset W).card` corresponding to an asymptotic slope `z : ℤ`. -/
@[expose] def slopeIndex {n : ℕ} (W : WiringDiagram n) (z : ℤ) :
    Fin (slopeFinset W).card :=
  if hz : z ∈ Set.range W.slope then (slopeEquiv W).symm ⟨z, hz⟩
  else ⟨0, Finset.card_pos.mpr ⟨W.slope ⟨0, by have := W.two_le; omega⟩,
    (mem_slopeFinset_iff W _).mpr ⟨_, rfl⟩⟩⟩

/-- Evaluating `slopeFun W` at `slopeIndex W z` recovers `⟨z, hz⟩`. -/
@[simp] lemma slopeFun_slopeIndex {n : ℕ} (W : WiringDiagram n) {z : ℤ}
    (hz : z ∈ Set.range W.slope) :
    slopeFun W (slopeIndex W z) = ⟨z, hz⟩ := by
  simp only [slopeIndex, hz, ↓reduceDIte, slopeFun, Equiv.apply_symm_apply]

/-- Evaluating `slopeIndex W` at `(slopeFun W k).1` recovers `k`. -/
@[simp] lemma slopeIndex_slopeFun {n : ℕ} (W : WiringDiagram n) (k : Fin (slopeFinset W).card) :
    slopeIndex W (slopeFun W k).val = k := by
  rw [← slopeFun_eq_iff W, slopeFun_slopeIndex W (slopeFun W k).property]

/-- Order-reversal equivalence for `slopeIndex W` on realized slopes. -/
lemma slopeIndex_lt_iff {n : ℕ} (W : WiringDiagram n) {z₁ z₂ : ℤ}
    (hz₁ : z₁ ∈ Set.range W.slope) (hz₂ : z₂ ∈ Set.range W.slope) :
    slopeIndex W z₁ < slopeIndex W z₂ ↔ z₂ < z₁ := by
  have h1 : (slopeFun W (slopeIndex W z₁)).val = z₁ :=
    congrArg Subtype.val (slopeFun_slopeIndex W hz₁)
  have h2 : (slopeFun W (slopeIndex W z₂)).val = z₂ :=
    congrArg Subtype.val (slopeFun_slopeIndex W hz₂)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hs := slopeFun_strictAnti W h; dsimp only at hs; rwa [h1, h2] at hs
  · by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have he := congrArg (fun k ↦ (slopeFun W k).val) heq; rw [h1, h2] at he; omega
    · have hs := slopeFun_strictAnti W hgt; dsimp only at hs; rw [h1, h2] at hs; omega

/-- Weak order-reversal equivalence for `slopeIndex W` on realized slopes. -/
lemma slopeIndex_le_iff {n : ℕ} (W : WiringDiagram n) {z₁ z₂ : ℤ}
    (hz₁ : z₁ ∈ Set.range W.slope) (hz₂ : z₂ ∈ Set.range W.slope) :
    slopeIndex W z₁ ≤ slopeIndex W z₂ ↔ z₂ ≤ z₁ := by
  rw [← not_lt, ← not_lt, slopeIndex_lt_iff W hz₂ hz₁]

/-- After the unique crossing `t₀` of wires `i < j`, wire `j` stays strictly below wire `i`. -/
lemma permAt_gt_after_crossing {n : ℕ} (W : WiringDiagram n) {i j : Fin n} (hij : i < j)
    {t₀ : Fin W.numEvents}
    (huniq : ∀ t : Fin W.numEvents, W.inEvent t i ∧ W.inEvent t j ↔ t = t₀) :
    ∀ k, t₀.val < k → k ≤ W.numEvents → W.permAt k j < W.permAt k i := by
  intro k htk hk
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = t₀.val + 1 + d := ⟨k - (t₀.val + 1), by omega⟩
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rw [W.permAt_succ_of_lt t₀.isLt]
    simp only [Equiv.trans_apply]
    obtain ⟨hi, hj⟩ := (huniq t₀).mpr rfl
    exact (reverseIntervalPerm_lt_iff_of_both (W.rightIdx_lt t₀) hj hi).mpr
      (W.permAt_lt_before_crossing hij huniq t₀.val le_rfl)
  | succ d ih =>
    have hm : t₀.val + 1 + d < W.numEvents := by omega
    have hstep : t₀.val + 1 + (d + 1) = (t₀.val + 1 + d) + 1 := by omega
    rw [hstep, W.permAt_succ_of_lt hm]
    simp only [Equiv.trans_apply]
    have hnot : ¬ (W.inEvent ⟨t₀.val + 1 + d, hm⟩ j ∧ W.inEvent ⟨t₀.val + 1 + d, hm⟩ i) := by
      rw [and_comm, huniq ⟨t₀.val + 1 + d, hm⟩]
      intro hEq
      have hv := congrArg Fin.val hEq; dsimp at hv; omega
    exact (reverseIntervalPerm_lt_iff_of_not_both (W.rightIdx_lt ⟨t₀.val + 1 + d, hm⟩) hnot).mpr
      (ih (by omega) (by omega))

private lemma exists_distinct_slope_in_event0 {n : ℕ} (W : WiringDiagram n) :
    ∃ u₁ u₂ : Fin n, u₁ ≠ u₂ ∧ W.slope u₁ ≠ W.slope u₂ := by
  let t₀ : Fin W.numEvents := ⟨0, W.pos_numEvents⟩
  have hlt := W.lt_idx t₀
  have hr := W.rightIdx_lt t₀
  let u₁ : Fin n := (W.permAt 0).symm ⟨W.leftIdx t₀, lt_trans hlt hr⟩
  let u₂ : Fin n := (W.permAt 0).symm ⟨W.rightIdx t₀, hr⟩
  have hu_ne : u₁ ≠ u₂ := fun h ↦ by
    have hv := congrArg (fun u ↦ (W.permAt 0 u).val) h
    simp only [u₁, u₂, Equiv.apply_symm_apply] at hv; omega
  have hu₁ : W.inEvent t₀ u₁ := by simp [W.inEvent_iff, t₀, u₁, hlt.le]
  have hu₂ : W.inEvent t₀ u₂ := by simp [W.inEvent_iff, t₀, u₂, hlt.le]
  exact ⟨u₁, u₂, hu_ne, fun hsl ↦ hu_ne (W.parallel_disjoint t₀ u₁ u₂ hsl hu₁ hu₂)⟩

/-- Every projective wiring diagram realizes at least two distinct slopes. -/
lemma two_le_slopeCard {n : ℕ} (W : WiringDiagram n) : 2 ≤ (slopeFinset W).card := by
  obtain ⟨u₁, u₂, -, hne⟩ := exists_distinct_slope_in_event0 W
  exact Finset.one_lt_card.mpr ⟨W.slope u₁, (mem_slopeFinset_iff W _).mpr ⟨u₁, rfl⟩,
    W.slope u₂, (mem_slopeFinset_iff W _).mpr ⟨u₂, rfl⟩, hne⟩

private lemma slope_last_lt_zero {n : ℕ} (W : WiringDiagram n) :
    W.slope ⟨n - 1, by have := W.two_le; omega⟩ <
      W.slope ⟨0, by have := W.two_le; omega⟩ := by
  obtain ⟨u₁, u₂, -, hne⟩ := exists_distinct_slope_in_event0 W
  have h01 := W.slope_antitone (Fin.le_def.mpr (Nat.zero_le u₁.val) :
    ⟨0, by have := W.two_le; omega⟩ ≤ u₁)
  have h02 := W.slope_antitone (Fin.le_def.mpr (Nat.zero_le u₂.val) :
    ⟨0, by have := W.two_le; omega⟩ ≤ u₂)
  have h1n := W.slope_antitone (Fin.le_def.mpr (Nat.le_pred_of_lt u₁.isLt) :
    u₁ ≤ ⟨n - 1, by have := W.two_le; omega⟩)
  have h2n := W.slope_antitone (Fin.le_def.mpr (Nat.le_pred_of_lt u₂.isLt) :
    u₂ ≤ ⟨n - 1, by have := W.two_le; omega⟩)
  omega

/-- The `0`-th slope in `slopeFun W` is the largest slope `W.slope 0`. -/
lemma slopeFun_zero {n : ℕ} (W : WiringDiagram n) :
    (slopeFun W ⟨0, by have := two_le_slopeCard W; omega⟩).val =
      W.slope ⟨0, by have := W.two_le; omega⟩ := by
  obtain ⟨i, hi⟩ := (slopeFun W ⟨0, by have := two_le_slopeCard W; omega⟩).property
  have hle1 : (slopeFun W ⟨0, by have := two_le_slopeCard W; omega⟩).val ≤
      W.slope ⟨0, by have := W.two_le; omega⟩ := hi ▸ W.slope_antitone (Nat.zero_le _)
  obtain ⟨k₀, hk₀⟩ := (slopeEquiv W).surjective ⟨W.slope ⟨0, by have := W.two_le; omega⟩,
    ⟨_, rfl⟩⟩
  have hle2 : W.slope ⟨0, by have := W.two_le; omega⟩ ≤
      (slopeFun W ⟨0, by have := two_le_slopeCard W; omega⟩).val := by
    have hval := congrArg Subtype.val hk₀
    change (slopeFun W k₀).val = W.slope ⟨0, by have := W.two_le; omega⟩ at hval
    rw [← hval]
    by_cases h0 : k₀ = ⟨0, by have := two_le_slopeCard W; omega⟩
    · rw [h0]
    · exact ((slopeFun_strictAnti W)
        (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)))).le
  exact le_antisymm hle1 hle2

/-- The last slope in `slopeFun W` is the smallest slope `W.slope (n - 1)`. -/
lemma slopeFun_last {n : ℕ} (W : WiringDiagram n) :
    (slopeFun W ⟨(slopeFinset W).card - 1, by have := two_le_slopeCard W; omega⟩).val =
      W.slope ⟨n - 1, by have := W.two_le; omega⟩ := by
  obtain ⟨i, hi⟩ := (slopeFun W ⟨(slopeFinset W).card - 1, by
    have := two_le_slopeCard W; omega⟩).property
  have hle1 : W.slope ⟨n - 1, by have := W.two_le; omega⟩ ≤
      (slopeFun W ⟨(slopeFinset W).card - 1, by have := two_le_slopeCard W; omega⟩).val :=
    hi ▸ W.slope_antitone (Nat.le_pred_of_lt i.isLt)
  obtain ⟨k₁, hk₁⟩ := (slopeEquiv W).surjective
    ⟨W.slope ⟨n - 1, by have := W.two_le; omega⟩, ⟨_, rfl⟩⟩
  have hle2 : (slopeFun W ⟨(slopeFinset W).card - 1, by have := two_le_slopeCard W; omega⟩).val ≤
      W.slope ⟨n - 1, by have := W.two_le; omega⟩ := by
    have hval := congrArg Subtype.val hk₁
    change (slopeFun W k₁).val = W.slope ⟨n - 1, by have := W.two_le; omega⟩ at hval
    rw [← hval]
    by_cases hlast : k₁ = ⟨(slopeFinset W).card - 1, by have := two_le_slopeCard W; omega⟩
    · rw [hlast]
    · exact ((slopeFun_strictAnti W) (lt_of_le_of_ne (Nat.le_pred_of_lt k₁.isLt) hlast)).le
  exact le_antisymm hle2 hle1

/-- `slopeIndex W (W.slope 0)` equals `0`. -/
lemma slopeIndex_zero {n : ℕ} (W : WiringDiagram n) :
    slopeIndex W (W.slope ⟨0, by have := W.two_le; omega⟩) =
      ⟨0, by have := two_le_slopeCard W; omega⟩ := by
  rw [← slopeFun_eq_iff W, slopeFun_slopeIndex W ⟨_, rfl⟩]
  exact Subtype.ext (slopeFun_zero W).symm

/-- `slopeIndex W (W.slope (n - 1))` equals `(slopeFinset W).card - 1`. -/
lemma slopeIndex_last {n : ℕ} (W : WiringDiagram n) :
    slopeIndex W (W.slope ⟨n - 1, by have := W.two_le; omega⟩) =
      ⟨(slopeFinset W).card - 1, by have := two_le_slopeCard W; omega⟩ := by
  rw [← slopeFun_eq_iff W, slopeFun_slopeIndex W ⟨_, rfl⟩]
  exact Subtype.ext (slopeFun_last W).symm

/-- A wire participates in event `t` iff its post-event slot lies in `[leftIdx t, rightIdx t]`. -/
lemma inEvent_iff_permAt_succ {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents)
    (i : Fin n) :
    W.inEvent t i ↔
      W.leftIdx t ≤ (W.permAt (t.val + 1) i).val ∧
        (W.permAt (t.val + 1) i).val ≤ W.rightIdx t := by
  constructor
  · intro hi
    rw [W.permAt_succ_val_of_inEvent hi]
    have := W.lt_idx t; have := W.rightIdx_lt t; have := hi.1; have := hi.2
    exact ⟨by omega, by omega⟩
  · intro hsucc
    by_contra hnot
    have hfix : W.permAt (t.val + 1) i = W.permAt t.val i := by
      rw [W.permAt_succ_of_lt t.isLt]
      exact reverseIntervalPerm_apply_of_not_mem (W.rightIdx_lt t) hnot
    rw [hfix] at hsucc
    exact hnot hsucc

/-- If wire `i` does not participate in event `t`, its slot is unchanged by event `t`. -/
lemma permAt_succ_eq_of_not_inEvent {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents)
    (i : Fin n) (hnot : ¬ W.inEvent t i) :
    W.permAt (t.val + 1) i = W.permAt t.val i := by
  rw [W.permAt_succ_of_lt t.isLt]
  exact reverseIntervalPerm_apply_of_not_mem (W.rightIdx_lt t) hnot

/-- If wire `i` avoids all events in `[a, b)`, its slot at `b` equals its slot at `a`. -/
lemma permAt_eq_of_forall_not_inEvent {n : ℕ} (W : WiringDiagram n) (i : Fin n)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ W.numEvents)
    (hnot : ∀ t : Fin W.numEvents, a ≤ t.val → t.val < b → ¬ W.inEvent t i) :
    W.permAt b i = W.permAt a i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hk : a + d < W.numEvents := by omega
    rw [show a + (d + 1) = (a + d) + 1 by omega,
      permAt_succ_eq_of_not_inEvent W ⟨a + d, hk⟩ i
        (hnot ⟨a + d, hk⟩ (by dsimp; omega) (by dsimp; omega)),
      ih (by omega) (fun t ht1 ht2 ↦ hnot t ht1 (by omega))]

/-- If slot `s` avoids all events in `[a, b)`, the same wire occupies slot `s` at `a` and `b`. -/
lemma permAt_symm_eq_of_forall_not_slot {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ W.numEvents)
    (hnot : ∀ t : Fin W.numEvents, a ≤ t.val → t.val < b →
      ¬ (W.leftIdx t ≤ s.val ∧ s.val ≤ W.rightIdx t)) :
    (W.permAt b).symm s = (W.permAt a).symm s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hk : a + d < W.numEvents := by omega
    have hprev := ih (by omega) (fun t ht1 ht2 ↦ hnot t ht1 (by omega))
    have hnot_k : ¬ W.inEvent ⟨a + d, hk⟩ ((W.permAt (a + d)).symm s) := by
      rw [W.inEvent_iff, Equiv.apply_symm_apply]
      exact hnot ⟨a + d, hk⟩ (by dsimp; omega) (by dsimp; omega)
    have hsucc := permAt_succ_eq_of_not_inEvent W ⟨a + d, hk⟩ ((W.permAt (a + d)).symm s) hnot_k
    dsimp only at hsucc
    rw [Equiv.apply_symm_apply] at hsucc
    rw [show a + (d + 1) = a + d + 1 by omega]
    exact ((W.permAt (a + d + 1)).symm_apply_eq.mpr hsucc.symm).trans hprev

/-- After all events, slopes are monotone with respect to final vertical slot order. -/
lemma slope_permAt_end_mono {n : ℕ} (W : WiringDiagram n) :
    Monotone (fun s : Fin n ↦ W.slope ((W.permAt W.numEvents).symm s)) := by
  intro s₁ s₂ hs
  by_contra! hlt
  let i₁ := (W.permAt W.numEvents).symm s₁
  let i₂ := (W.permAt W.numEvents).symm s₂
  have hij : i₁ < i₂ := by
    by_contra! hle
    exact absurd (W.slope_antitone hle) hlt.not_ge
  obtain ⟨t₀, ht₀, huniq⟩ := W.existsUnique_crossing i₁ i₂ hlt.ne.symm
  have hgt := permAt_gt_after_crossing W hij (fun t ↦ ⟨fun h ↦ huniq t h, fun h ↦ h ▸ ht₀⟩)
    W.numEvents t₀.isLt le_rfl
  dsimp only [i₁, i₂] at hgt
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hgt
  exact absurd hs hgt.not_ge

/-- The wire ending in slot `0` has the smallest slope `W.slope (n - 1)`. -/
lemma slope_permAt_end_zero {n : ℕ} (W : WiringDiagram n) :
    W.slope ((W.permAt W.numEvents).symm ⟨0, by have := W.two_le; omega⟩) =
      W.slope ⟨n - 1, by have := W.two_le; omega⟩ := by
  let i₀ := (W.permAt W.numEvents).symm ⟨0, by have := W.two_le; omega⟩
  have h1 : W.slope ⟨n - 1, by have := W.two_le; omega⟩ ≤ W.slope i₀ :=
    W.slope_antitone (Nat.le_pred_of_lt i₀.isLt)
  let s₁ := W.permAt W.numEvents ⟨n - 1, by have := W.two_le; omega⟩
  have h2 : W.slope i₀ ≤ W.slope ((W.permAt W.numEvents).symm s₁) :=
    slope_permAt_end_mono W (Nat.zero_le _)
  rw [Equiv.symm_apply_apply] at h2
  exact le_antisymm h2 h1

/-- The wire ending in slot `n - 1` has the largest slope `W.slope 0`. -/
lemma slope_permAt_end_last {n : ℕ} (W : WiringDiagram n) :
    W.slope ((W.permAt W.numEvents).symm ⟨n - 1, by have := W.two_le; omega⟩) =
      W.slope ⟨0, by have := W.two_le; omega⟩ := by
  let i₁ := (W.permAt W.numEvents).symm ⟨n - 1, by have := W.two_le; omega⟩
  have h1 : W.slope i₁ ≤ W.slope ⟨0, by have := W.two_le; omega⟩ :=
    W.slope_antitone (Nat.zero_le _)
  let s₀ := W.permAt W.numEvents ⟨0, by have := W.two_le; omega⟩
  have h2 : W.slope ((W.permAt W.numEvents).symm s₀) ≤ W.slope i₁ :=
    slope_permAt_end_mono W (Nat.le_pred_of_lt s₀.isLt)
  rw [Equiv.symm_apply_apply] at h2
  exact le_antisymm h1 h2

/-- Boolean test whether crossing event `t` covers vertical slot `s`. -/
@[expose] def inSlot {n : ℕ} (W : WiringDiagram n) (s : Fin n) (t : Fin W.numEvents) : Bool :=
  decide (W.leftIdx t ≤ s.val ∧ s.val ≤ W.rightIdx t)

/-- Sorted list of all crossing events covering vertical slot `s`. -/
@[expose] def slotEvents {n : ℕ} (W : WiringDiagram n) (s : Fin n) : List (Fin W.numEvents) :=
  (List.finRange W.numEvents).filter (inSlot W s)

/-- Membership characterization for `slotEvents W s`. -/
lemma mem_slotEvents_iff {n : ℕ} (W : WiringDiagram n) (s : Fin n)
    {t : Fin W.numEvents} :
    t ∈ slotEvents W s ↔ W.leftIdx t ≤ s.val ∧ s.val ≤ W.rightIdx t := by
  simp [slotEvents, inSlot]

/-- `slotEvents W s` is strictly increasing. -/
lemma pairwise_slotEvents {n : ℕ} (W : WiringDiagram n) (s : Fin n) :
    (slotEvents W s).Pairwise (fun a b ↦ a.val < b.val) :=
  (pairwise_finRange_lt W.numEvents).filter _

private lemma exists_inEvent_of_wire {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    ∃ t : Fin W.numEvents, W.inEvent t i := by
  obtain ⟨u₁, u₂, -, hne⟩ := exists_distinct_slope_in_event0 W
  by_cases h1 : W.slope i = W.slope u₁
  · obtain ⟨t, ht, -⟩ := W.existsUnique_crossing i u₂ (h1 ▸ hne)
    exact ⟨t, ht.1⟩
  · obtain ⟨t, ht, -⟩ := W.existsUnique_crossing i u₁ h1
    exact ⟨t, ht.1⟩

/-- Every vertical slot `s` is covered by at least one crossing event. -/
lemma slotEvents_ne_nil {n : ℕ} (W : WiringDiagram n) (s : Fin n) :
    slotEvents W s ≠ [] := by
  let S := Finset.univ.filter (fun t ↦ W.inEvent t s)
  have hS : S.Nonempty := by
    obtain ⟨t, ht⟩ := exists_inEvent_of_wire W s
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let tMin := S.min' hS
  have htMin : W.inEvent tMin s := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hnot : ∀ t : Fin W.numEvents, 0 ≤ t.val → t.val < tMin.val → ¬ W.inEvent t s := by
    intro t _ htlt hmem
    have hle : tMin ≤ t := Finset.min'_le S t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hmem⟩)
    exact (Fin.lt_def.mp htlt).not_ge hle
  have hperm : W.permAt tMin.val s = s := by
    simpa using permAt_eq_of_forall_not_inEvent W s (Nat.zero_le _) tMin.isLt.le hnot
  rw [W.inEvent_iff, hperm] at htMin
  exact List.ne_nil_of_mem ((mem_slotEvents_iff W s).mpr htMin)

/-- First crossing event covering vertical slot `i` (and first event of wire `i`). -/
@[expose] def firstEvent {n : ℕ} (W : WiringDiagram n) (i : Fin n) : Fin W.numEvents :=
  (slotEvents W i).head (slotEvents_ne_nil W i)

/-- `firstEvent W i` belongs to `slotEvents W i`. -/
lemma firstEvent_mem_slotEvents {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    firstEvent W i ∈ slotEvents W i :=
  List.head_mem (slotEvents_ne_nil W i)

/-- `firstEvent W i` precedes every member of `slotEvents W i`. -/
lemma firstEvent_le_of_mem_slotEvents {n : ℕ} (W : WiringDiagram n) (i : Fin n)
    {t : Fin W.numEvents} (ht : t ∈ slotEvents W i) :
    (firstEvent W i).val ≤ t.val :=
  pairwise_head_le (pairwise_slotEvents W i) (slotEvents_ne_nil W i) ht

/-- Before and at `firstEvent W i`, wire `i` remains in slot `i`. -/
lemma permAt_le_firstEvent {n : ℕ} (W : WiringDiagram n) (i : Fin n)
    {k : ℕ} (hk : k ≤ (firstEvent W i).val) :
    W.permAt k i = i := by
  have hnot : ∀ t : Fin W.numEvents, 0 ≤ t.val → t.val < k → ¬ W.inEvent t i := by
    intro t _ htk hmem
    let S := Finset.univ.filter (fun u ↦ W.inEvent u i)
    let m₀ := S.min' ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hmem⟩⟩
    have hm₀_le : m₀ ≤ t := Finset.min'_le S t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hmem⟩)
    have hm₀_mem : W.inEvent m₀ i := (Finset.mem_filter.mp (Finset.min'_mem S _)).2
    have hnot0 : ∀ u : Fin W.numEvents, 0 ≤ u.val → u.val < m₀.val → ¬ W.inEvent u i := by
      intro u _ hu hmu
      exact (Fin.lt_def.mp hu).not_ge
        (Finset.min'_le S u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmu⟩))
    have hp0 : W.permAt m₀.val i = i := by
      simpa using permAt_eq_of_forall_not_inEvent W i (Nat.zero_le _) m₀.isLt.le hnot0
    rw [W.inEvent_iff, hp0] at hm₀_mem
    have hfe := firstEvent_le_of_mem_slotEvents W i ((mem_slotEvents_iff W i).mpr hm₀_mem)
    have hlt : m₀.val < k := lt_of_le_of_lt hm₀_le htk
    omega
  simpa using permAt_eq_of_forall_not_inEvent W i (Nat.zero_le _)
    (hk.trans (firstEvent W i).isLt.le) hnot

/-- Wire `i` participates in `firstEvent W i`. -/
lemma firstEvent_inEvent {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    W.inEvent (firstEvent W i) i := by
  rw [W.inEvent_iff, permAt_le_firstEvent W i le_rfl]
  exact (mem_slotEvents_iff W i).mp (firstEvent_mem_slotEvents W i)

/-- Every event in which wire `i` participates is at least `firstEvent W i`. -/
lemma firstEvent_le_of_inEvent {n : ℕ} (W : WiringDiagram n) {t : Fin W.numEvents} {i : Fin n}
    (hi : W.inEvent t i) : (firstEvent W i).val ≤ t.val := by
  by_contra! hlt
  have hperm := permAt_le_firstEvent W i hlt.le
  rw [W.inEvent_iff, hperm] at hi
  have := firstEvent_le_of_mem_slotEvents W i ((mem_slotEvents_iff W i).mpr hi)
  omega

/-- Next event strictly after `t` covering slot `s`, if any. -/
@[expose] def nextAfter {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents) (s : Fin n) :
    Option (Fin W.numEvents) :=
  ((slotEvents W s).filter (fun t' ↦ decide (t.val < t'.val))).head?

/-- Characterization of `nextAfter W t s = some t'`. -/
lemma nextAfter_eq_some_iff {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents)
    (s : Fin n) (t' : Fin W.numEvents) :
    nextAfter W t s = some t' ↔
      t' ∈ slotEvents W s ∧ t.val < t'.val ∧
        ∀ u ∈ slotEvents W s, t.val < u.val → t'.val ≤ u.val :=
  filter_gt_head?_eq_some_iff (pairwise_slotEvents W s) t t'

/-- Characterization of `nextAfter W t s = none`. -/
lemma nextAfter_eq_none_iff {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents)
    (s : Fin n) :
    nextAfter W t s = none ↔ ∀ u ∈ slotEvents W s, u.val ≤ t.val :=
  filter_gt_head?_eq_none_iff (slotEvents W s) t

/-- Previous event strictly before `t` covering slot `s`, if any. -/
@[expose] def prevInSlot {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents) (s : Fin n) :
    Option (Fin W.numEvents) :=
  ((slotEvents W s).filter (fun t₀ ↦ decide (t₀.val < t.val))).getLast?

/-- Characterization of `prevInSlot W t s = some t₀`. -/
lemma prevInSlot_eq_some_iff {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents)
    (s : Fin n) (t₀ : Fin W.numEvents) :
    prevInSlot W t s = some t₀ ↔
      t₀ ∈ slotEvents W s ∧ t₀.val < t.val ∧
        ∀ u ∈ slotEvents W s, u.val < t.val → u.val ≤ t₀.val :=
  filter_lt_getLast?_eq_some_iff (pairwise_slotEvents W s) t t₀

/-- Characterization of `prevInSlot W t s = none`. -/
lemma prevInSlot_eq_none_iff {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents)
    (s : Fin n) :
    prevInSlot W t s = none ↔ ∀ u ∈ slotEvents W s, t.val ≤ u.val :=
  filter_lt_getLast?_eq_none_iff (slotEvents W s) t

/-- Continuity of a wire across an adjacent slot step `prevInSlot W t s = some t'`: the wire
occupying slot `s` at `t` exited `t'` into slot `s`, participates in `t'`, and has `nextAfter =
  some t`. -/
lemma permAt_succ_eq_of_prevInSlot {n : ℕ} (W : WiringDiagram n) {t t' : Fin W.numEvents}
    {s : Fin n} (ht : t ∈ slotEvents W s) (hprev : prevInSlot W t s = some t') :
    W.permAt (t'.val + 1) ((W.permAt t.val).symm s) = s ∧
      W.inEvent t' ((W.permAt t.val).symm s) ∧ nextAfter W t' s = some t := by
  have hspec := (prevInSlot_eq_some_iff W t s t').mp hprev
  have hno : ∀ u : Fin W.numEvents, t'.val + 1 ≤ u.val → u.val < t.val →
      ¬ (W.leftIdx u ≤ s.val ∧ s.val ≤ W.rightIdx u) := fun u hu1 hu2 hs ↦ by
    have := hspec.2.2 u ((mem_slotEvents_iff W s).mpr hs) hu2; omega
  have hsymm := permAt_symm_eq_of_forall_not_slot W s (Nat.succ_le_of_lt hspec.2.1) t.isLt.le hno
  have hp : W.permAt (t'.val + 1) ((W.permAt t.val).symm s) = s := by
    rw [hsymm, Equiv.apply_symm_apply]
  refine ⟨hp, (inEvent_iff_permAt_succ W t' _).mpr
    (by rw [hp]; exact (mem_slotEvents_iff W s).mp hspec.1), ?_⟩
  rw [nextAfter_eq_some_iff]
  refine ⟨ht, hspec.2.1, fun u hu hut ↦ ?_⟩
  by_contra! hlt
  exact hno u hut hlt ((mem_slotEvents_iff W s).mp hu)

/-- Continuity of a wire across an adjacent slot step `nextAfter W t s = some t'`. -/
lemma permAt_eq_of_nextAfter {n : ℕ} (W : WiringDiagram n) {t t' : Fin W.numEvents}
    {s : Fin n} (ht : t ∈ slotEvents W s) (hnext : nextAfter W t s = some t') :
    W.permAt t'.val ((W.permAt (t.val + 1)).symm s) = s ∧
      W.inEvent t' ((W.permAt (t.val + 1)).symm s) ∧ prevInSlot W t' s = some t := by
  have hspec := (nextAfter_eq_some_iff W t s t').mp hnext
  have hno : ∀ u : Fin W.numEvents, t.val + 1 ≤ u.val → u.val < t'.val →
      ¬ (W.leftIdx u ≤ s.val ∧ s.val ≤ W.rightIdx u) := fun u hu1 hu2 hs ↦ by
    have := hspec.2.2 u ((mem_slotEvents_iff W s).mpr hs) hu1; omega
  have hsymm := permAt_symm_eq_of_forall_not_slot W s (Nat.succ_le_of_lt hspec.2.1) t'.isLt.le hno
  have hp : W.permAt t'.val ((W.permAt (t.val + 1)).symm s) = s := by
    rw [← hsymm, Equiv.apply_symm_apply]
  refine ⟨hp, ?_, ?_⟩
  · rw [W.inEvent_iff, hp]; exact (mem_slotEvents_iff W s).mp hspec.1
  · rw [prevInSlot_eq_some_iff]
    refine ⟨ht, hspec.2.1, fun u hu hut ↦ ?_⟩
    by_contra! hlt
    exact hno u hlt hut ((mem_slotEvents_iff W s).mp hu)

/-- When `nextAfter W t (W.permAt (t.val + 1) i) = none`, wire `i` remains in that slot through
the end. -/
lemma permAt_end_eq_of_nextAfter_eq_none {n : ℕ} (W : WiringDiagram n)
    {t : Fin W.numEvents} {i : Fin n}
    (hnext : nextAfter W t (W.permAt (t.val + 1) i) = none) :
    W.permAt W.numEvents i = W.permAt (t.val + 1) i := by
  have hall := (nextAfter_eq_none_iff W t _).mp hnext
  have hnot : ∀ u : Fin W.numEvents, t.val + 1 ≤ u.val → u.val < W.numEvents →
      ¬ (W.leftIdx u ≤ (W.permAt (t.val + 1) i).val ∧
          (W.permAt (t.val + 1) i).val ≤ W.rightIdx u) := fun u hu1 _ hs ↦ by
    have := hall u ((mem_slotEvents_iff W _).mpr hs); omega
  have hsymm := permAt_symm_eq_of_forall_not_slot W (W.permAt (t.val + 1) i) t.isLt le_rfl hnot
  rw [Equiv.symm_apply_apply] at hsymm
  have h := congrArg (W.permAt W.numEvents) hsymm
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Last crossing event in which wire `i` participates. -/
@[expose] def lastEvent {n : ℕ} (W : WiringDiagram n) (i : Fin n) : Fin W.numEvents :=
  (slotEvents W (W.permAt W.numEvents i)).getLast (slotEvents_ne_nil W _)

/-- `lastEvent W i` belongs to `slotEvents W (W.permAt W.numEvents i)`. -/
lemma lastEvent_mem_slotEvents {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    lastEvent W i ∈ slotEvents W (W.permAt W.numEvents i) :=
  List.getLast_mem (slotEvents_ne_nil W _)

/-- Every member of `slotEvents W (W.permAt W.numEvents i)` is bounded above by `lastEvent W i`. -/
lemma le_lastEvent_of_mem_slotEvents {n : ℕ} (W : WiringDiagram n) (i : Fin n)
    {t : Fin W.numEvents} (ht : t ∈ slotEvents W (W.permAt W.numEvents i)) :
    t.val ≤ (lastEvent W i).val :=
  pairwise_le_getLast (pairwise_slotEvents W _) (slotEvents_ne_nil W _) ht

private lemma permAt_ge_lastEvent {n : ℕ} (W : WiringDiagram n) (i : Fin n)
    {k : ℕ} (hk1 : (lastEvent W i).val + 1 ≤ k) (hk2 : k ≤ W.numEvents) :
    W.permAt k i = W.permAt W.numEvents i := by
  have hnot : ∀ u : Fin W.numEvents, k ≤ u.val → u.val < W.numEvents →
      ¬ (W.leftIdx u ≤ (W.permAt W.numEvents i).val ∧
          (W.permAt W.numEvents i).val ≤ W.rightIdx u) := fun u huk _ hu ↦ by
    have := le_lastEvent_of_mem_slotEvents W i ((mem_slotEvents_iff W _).mpr hu); omega
  have hsymm := permAt_symm_eq_of_forall_not_slot W (W.permAt W.numEvents i) hk2 le_rfl hnot
  rw [Equiv.symm_apply_apply] at hsymm
  have h := congrArg (W.permAt k) hsymm
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- Wire `i` participates in `lastEvent W i`. -/
lemma lastEvent_inEvent {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    W.inEvent (lastEvent W i) i := by
  rw [inEvent_iff_permAt_succ, permAt_ge_lastEvent W i le_rfl (lastEvent W i).isLt]
  exact (mem_slotEvents_iff W _).mp (lastEvent_mem_slotEvents W i)

/-- No crossing event follows `lastEvent W i` along wire `i`. -/
lemma nextAfter_lastEvent {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    nextAfter W (lastEvent W i) (W.permAt ((lastEvent W i).val + 1) i) = none := by
  rw [permAt_ge_lastEvent W i le_rfl (lastEvent W i).isLt, nextAfter_eq_none_iff]
  exact fun _ hu ↦ le_lastEvent_of_mem_slotEvents W i hu

/-- Wire `i` exits event `t` directly to infinity iff `t = lastEvent W i`. -/
lemma nextAfter_eq_none_iff_eq_lastEvent {n : ℕ} (W : WiringDiagram n)
    {t : Fin W.numEvents} {i : Fin n} (hi : W.inEvent t i) :
    nextAfter W t (W.permAt (t.val + 1) i) = none ↔ t = lastEvent W i := by
  refine ⟨fun hnone ↦ ?_, fun h ↦ h ▸ nextAfter_lastEvent W i⟩
  have hend := permAt_end_eq_of_nextAfter_eq_none W hnone
  have ht_mem : t ∈ slotEvents W (W.permAt W.numEvents i) := by
    rw [hend, mem_slotEvents_iff]; exact (inEvent_iff_permAt_succ W t i).mp hi
  have hl_mem : lastEvent W i ∈ slotEvents W (W.permAt (t.val + 1) i) :=
    hend ▸ lastEvent_mem_slotEvents W i
  exact Fin.ext (le_antisymm (le_lastEvent_of_mem_slotEvents W i ht_mem)
    ((nextAfter_eq_none_iff W t _).mp hnone (lastEvent W i) hl_mem))

/-- Boolean test whether event `t` reverses across the gap `(j, j + 1)`. -/
@[expose] def closesGap {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    (t : Fin W.numEvents) : Bool :=
  decide (W.leftIdx t ≤ j.val ∧ j.val + 1 ≤ W.rightIdx t)

/-- Sorted list of all crossing events reversing across the gap `(j, j + 1)`. -/
@[expose] def gapCloseEvents {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1)) :
    List (Fin W.numEvents) :=
  (List.finRange W.numEvents).filter (closesGap W j)

/-- Membership characterization for `gapCloseEvents W j`. -/
lemma mem_gapCloseEvents_iff {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    {t : Fin W.numEvents} :
    t ∈ gapCloseEvents W j ↔ W.leftIdx t ≤ j.val ∧ j.val + 1 ≤ W.rightIdx t := by
  simp [gapCloseEvents, closesGap]

/-- Any gap-closing event in `gapCloseEvents W j` belongs to `slotEvents W j`. -/
lemma mem_slotEvents_of_mem_gapCloseEvents_left {n : ℕ} (W : WiringDiagram n)
    (j : Fin (n - 1)) {t : Fin W.numEvents} (ht : t ∈ gapCloseEvents W j) :
    t ∈ slotEvents W ⟨j.val, by have := j.isLt; omega⟩ := by
  rw [mem_gapCloseEvents_iff] at ht; rw [mem_slotEvents_iff]; exact ⟨ht.1, by dsimp; omega⟩

/-- Any gap-closing event in `gapCloseEvents W j` belongs to `slotEvents W (j + 1)`. -/
lemma mem_slotEvents_of_mem_gapCloseEvents_right {n : ℕ} (W : WiringDiagram n)
    (j : Fin (n - 1)) {t : Fin W.numEvents} (ht : t ∈ gapCloseEvents W j) :
    t ∈ slotEvents W ⟨j.val + 1, by have := j.isLt; omega⟩ := by
  rw [mem_gapCloseEvents_iff] at ht; rw [mem_slotEvents_iff]; exact ⟨by dsimp; omega, ht.2⟩

/-- `gapCloseEvents W j` is strictly increasing. -/
lemma pairwise_gapCloseEvents {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1)) :
    (gapCloseEvents W j).Pairwise (fun a b ↦ a.val < b.val) :=
  (pairwise_finRange_lt W.numEvents).filter _

/-- Every adjacent slot gap `(j, j + 1)` is closed by at least one crossing event. -/
lemma gapCloseEvents_ne_nil {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1)) :
    gapCloseEvents W j ≠ [] := by
  by_contra hemp
  have hno : ∀ t : Fin W.numEvents, ¬ (W.leftIdx t ≤ j.val ∧ j.val + 1 ≤ W.rightIdx t) := by
    intro t ht
    have hmem : t ∈ gapCloseEvents W j := (mem_gapCloseEvents_iff W j).mpr ht
    rw [hemp] at hmem; simp at hmem
  have hpres : ∀ (k : ℕ) (hk : k ≤ W.numEvents) (i : Fin n),
      (W.permAt k i).val ≤ j.val ↔ i.val ≤ j.val := by
    intro k hk i
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < W.numEvents := by omega
      rw [W.permAt_succ_of_lt hk_lt, Equiv.trans_apply]
      let t : Fin W.numEvents := ⟨k, hk_lt⟩
      have hr : W.rightIdx t ≤ j.val ∨ j.val + 1 ≤ W.leftIdx t := by have := hno t; omega
      let p := W.permAt k i
      have hiff : (reverseIntervalPerm (W.leftIdx t) (W.rightIdx t) (W.rightIdx_lt t) p).val ≤
          j.val ↔ p.val ≤ j.val := by
        by_cases hp : W.leftIdx t ≤ p.val ∧ p.val ≤ W.rightIdx t
        · rw [reverseIntervalPerm_apply_of_mem (W.rightIdx_lt t) hp.1 hp.2]
          rcases hr with hle | hge <;> omega
        · rw [reverseIntervalPerm_apply_of_not_mem (W.rightIdx_lt t) hp]
      exact hiff.trans (ih (by omega))
  let a : Fin n := ⟨0, by have := W.two_le; omega⟩
  let b : Fin n := ⟨n - 1, by have := W.two_le; omega⟩
  obtain ⟨t, ⟨ha, hb⟩, -⟩ := W.existsUnique_crossing a b (slope_last_lt_zero W).ne'
  have ha_le : (W.permAt t.val a).val ≤ j.val := (hpres t.val t.isLt.le a).mpr (Nat.zero_le _)
  have hb_ge : j.val + 1 ≤ (W.permAt t.val b).val := by
    by_contra! hlt
    have hle := (hpres t.val t.isLt.le b).mp (by omega)
    dsimp only [b] at hle; have := j.isLt; omega
  exact hno t ⟨ha.1.trans ha_le, hb_ge.trans hb.2⟩

/-- First gap-closing event in `gapCloseEvents W j`. -/
@[expose] def firstCloseEvent {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1)) :
    Fin W.numEvents :=
  (gapCloseEvents W j).head (gapCloseEvents_ne_nil W j)

/-- Next gap-closing event strictly after `t` in `gapCloseEvents W j`. -/
@[expose] def nextCloseEvent {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    (t : Fin W.numEvents) : Option (Fin W.numEvents) :=
  ((gapCloseEvents W j).filter (fun t' ↦ decide (t.val < t'.val))).head?

/-- Previous gap-closing event strictly before `t` in `gapCloseEvents W j`. -/
@[expose] def prevCloseEvent {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    (t : Fin W.numEvents) : Option (Fin W.numEvents) :=
  ((gapCloseEvents W j).filter (fun t' ↦ decide (t'.val < t.val))).getLast?

/-- Last gap-closing event in `gapCloseEvents W j`. -/
@[expose] def lastCloseEvent {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1)) :
    Fin W.numEvents :=
  (gapCloseEvents W j).getLast (gapCloseEvents_ne_nil W j)

/-- `firstCloseEvent W j` belongs to `gapCloseEvents W j`. -/
lemma firstCloseEvent_mem {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1)) :
    firstCloseEvent W j ∈ gapCloseEvents W j :=
  List.head_mem (gapCloseEvents_ne_nil W j)

/-- `firstCloseEvent W j` precedes every member of `gapCloseEvents W j`. -/
lemma firstCloseEvent_le_of_mem {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    {t : Fin W.numEvents} (ht : t ∈ gapCloseEvents W j) :
    (firstCloseEvent W j).val ≤ t.val :=
  pairwise_head_le (pairwise_gapCloseEvents W j) (gapCloseEvents_ne_nil W j) ht

/-- Characterization of `nextCloseEvent W j t = some t'`. -/
lemma nextCloseEvent_eq_some_iff {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    (t t' : Fin W.numEvents) :
    nextCloseEvent W j t = some t' ↔
      t' ∈ gapCloseEvents W j ∧ t.val < t'.val ∧
        ∀ u ∈ gapCloseEvents W j, t.val < u.val → t'.val ≤ u.val :=
  filter_gt_head?_eq_some_iff (pairwise_gapCloseEvents W j) t t'

/-- Characterization of `nextCloseEvent W j t = none`. -/
lemma nextCloseEvent_eq_none_iff {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    (t : Fin W.numEvents) :
    nextCloseEvent W j t = none ↔ ∀ u ∈ gapCloseEvents W j, u.val ≤ t.val :=
  filter_gt_head?_eq_none_iff (gapCloseEvents W j) t

/-- `lastCloseEvent W j` belongs to `gapCloseEvents W j`. -/
lemma lastCloseEvent_mem {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1)) :
    lastCloseEvent W j ∈ gapCloseEvents W j :=
  List.getLast_mem (gapCloseEvents_ne_nil W j)

/-- Every member of `gapCloseEvents W j` is bounded above by `lastCloseEvent W j`. -/
lemma le_lastCloseEvent_of_mem {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    {t : Fin W.numEvents} (ht : t ∈ gapCloseEvents W j) :
    t.val ≤ (lastCloseEvent W j).val :=
  pairwise_le_getLast (pairwise_gapCloseEvents W j) (gapCloseEvents_ne_nil W j) ht

/-- No gap-closing event follows `lastCloseEvent W j`. -/
lemma nextCloseEvent_lastCloseEvent {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1)) :
    nextCloseEvent W j (lastCloseEvent W j) = none :=
  (nextCloseEvent_eq_none_iff W j (lastCloseEvent W j)).mpr
    (fun _ hu ↦ le_lastCloseEvent_of_mem W j hu)

/-- Characterization of `prevCloseEvent W j t = some t₀`. -/
lemma prevCloseEvent_eq_some_iff {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    (t t₀ : Fin W.numEvents) :
    prevCloseEvent W j t = some t₀ ↔
      t₀ ∈ gapCloseEvents W j ∧ t₀.val < t.val ∧
        ∀ u ∈ gapCloseEvents W j, u.val < t.val → u.val ≤ t₀.val :=
  filter_lt_getLast?_eq_some_iff (pairwise_gapCloseEvents W j) t t₀

/-- Characterization of `prevCloseEvent W j t = none`. -/
lemma prevCloseEvent_eq_none_iff {n : ℕ} (W : WiringDiagram n) (j : Fin (n - 1))
    (t : Fin W.numEvents) :
    prevCloseEvent W j t = none ↔ ∀ u ∈ gapCloseEvents W j, t.val ≤ u.val :=
  filter_lt_getLast?_eq_none_iff (gapCloseEvents W j) t

end SlopeAndEventCombinatorics

section SerreGraphConstruction

/-- Geometric edges of the projective wiring diagram cellulation: initial wire segments from
$-\infty$ to each wire's first event, event segments leaving each event along each participating
wire, and segments of the line at infinity between consecutive realized slopes. -/
inductive WiringGeomEdge {n : ℕ} (W : WiringDiagram n) : Type
  | initSeg (i : Fin n)
  | eventSeg (t : Fin W.numEvents) (i : Fin n) (hi : W.inEvent t i)
  | infSeg (k : Fin (slopeFinset W).card)

/-- Explicit sum equivalence decomposing `WiringGeomEdge W`. -/
def wiringGeomEdgeEquiv {n : ℕ} (W : WiringDiagram n) :
    WiringGeomEdge W ≃
      Fin n ⊕ (Σ t : Fin W.numEvents, {i : Fin n // W.inEvent t i}) ⊕
        Fin (slopeFinset W).card where
  toFun := fun
    | .initSeg i => .inl i
    | .eventSeg t i hi => .inr (.inl ⟨t, ⟨i, hi⟩⟩)
    | .infSeg k => .inr (.inr k)
  invFun := fun
    | .inl i => .initSeg i
    | .inr (.inl ⟨t, ⟨i, hi⟩⟩) => .eventSeg t i hi
    | .inr (.inr k) => .infSeg k
  left_inv := fun
    | .initSeg _ => rfl
    | .eventSeg _ _ _ => rfl
    | .infSeg _ => rfl
  right_inv := fun
    | .inl _ => rfl
    | .inr (.inl ⟨_, ⟨_, _⟩⟩) => rfl
    | .inr (.inr _) => rfl

/-- Decidable equality on geometric edges of `wiringGraph W`. -/
instance instDecidableEqWiringGeomEdge {n : ℕ} (W : WiringDiagram n) :
    DecidableEq (WiringGeomEdge W) :=
  (wiringGeomEdgeEquiv W).decidableEq

/-- Fintype instance on geometric edges of `wiringGraph W`. -/
noncomputable instance instFintypeWiringGeomEdge {n : ℕ} (W : WiringDiagram n) :
    Fintype (WiringGeomEdge W) := by
  classical
  exact Fintype.ofEquiv _ (wiringGeomEdgeEquiv W).symm

/-- Directed darts of `wiringGraph W`. -/
abbrev WiringDart {n : ℕ} (W : WiringDiagram n) : Type :=
  WiringGeomEdge W × Bool

/-- Initial vertex of a forward (`true`) geometric edge in `W.VertexIndex`. -/
@[expose] def wiringSegSrc {n : ℕ} (W : WiringDiagram n) : WiringGeomEdge W → W.VertexIndex
  | .initSeg i => Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩
  | .eventSeg t _ _ => Sum.inl t
  | .infSeg k => Sum.inr (slopeFun W k)

/-- Terminal vertex of a forward (`true`) geometric edge in `W.VertexIndex`. -/
@[expose] def wiringSegTgt {n : ℕ} (W : WiringDiagram n) : WiringGeomEdge W → W.VertexIndex
  | .initSeg i => Sum.inl (firstEvent W i)
  | .eventSeg t i _ =>
      match nextAfter W t (W.permAt (t.val + 1) i) with
      | some t' => Sum.inl t'
      | none => Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩
  | .infSeg k => Sum.inr (slopeFun W (finRotate (slopeFinset W).card k))

/-- Source vertex of a dart in `wiringGraph W`. -/
@[expose] def wiringSrc {n : ℕ} (W : WiringDiagram n) (d : WiringDart W) : W.VertexIndex :=
  cond d.2 (wiringSegSrc W d.1) (wiringSegTgt W d.1)

/-- Reversal of a dart in `wiringGraph W`. -/
@[expose] def wiringRev {n : ℕ} (W : WiringDiagram n) (d : WiringDart W) : WiringDart W :=
  (d.1, !d.2)

/-- Target vertex of a dart in `wiringGraph W`. -/
@[expose] def wiringTgt {n : ℕ} (W : WiringDiagram n) (d : WiringDart W) : W.VertexIndex :=
  wiringSrc W (wiringRev W d)

/-- Target of a dart expressed conditionally on its Boolean orientation. -/
@[simp] lemma wiringTgt_eq_cond {n : ℕ} (W : WiringDiagram n) (d : WiringDart W) :
    wiringTgt W d = cond d.2 (wiringSegTgt W d.1) (wiringSegSrc W d.1) := by
  rcases d with ⟨g, _ | _⟩ <;> rfl

/-- Initial vertex of an initial segment `initSeg i`. -/
@[simp] lemma wiringSegSrc_initSeg {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    wiringSegSrc W (.initSeg i) = Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩ := rfl

/-- Initial vertex of an event segment `eventSeg t i hi`. -/
@[simp] lemma wiringSegSrc_eventSeg {n : ℕ} (W : WiringDiagram n)
    (t : Fin W.numEvents) (i : Fin n) (hi : W.inEvent t i) :
    wiringSegSrc W (.eventSeg t i hi) = Sum.inl t := rfl

/-- Initial vertex of an infinity segment `infSeg k`. -/
@[simp] lemma wiringSegSrc_infSeg {n : ℕ} (W : WiringDiagram n)
    (k : Fin (slopeFinset W).card) :
    wiringSegSrc W (.infSeg k) = Sum.inr (slopeFun W k) := rfl

/-- Terminal vertex of an initial segment `initSeg i`. -/
@[simp] lemma wiringSegTgt_initSeg {n : ℕ} (W : WiringDiagram n) (i : Fin n) :
    wiringSegTgt W (.initSeg i) = Sum.inl (firstEvent W i) := rfl

/-- Terminal vertex of an event segment `eventSeg t i hi` when no subsequent event covers `i`'s
exit slot. -/
lemma wiringSegTgt_eventSeg_none {n : ℕ} (W : WiringDiagram n)
    {t : Fin W.numEvents} {i : Fin n} (hi : W.inEvent t i)
    (hnext : nextAfter W t (W.permAt (t.val + 1) i) = none) :
    wiringSegTgt W (.eventSeg t i hi) = Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩ := by
  change (match nextAfter W t (W.permAt (t.val + 1) i) with
    | some t' => Sum.inl t'
    | none => (Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩ : W.VertexIndex)) = _
  rw [hnext]

/-- Terminal vertex of an event segment `eventSeg t i hi` when `t'` is the next event covering
`i`'s exit slot. -/
lemma wiringSegTgt_eventSeg_some {n : ℕ} (W : WiringDiagram n)
    {t t' : Fin W.numEvents} {i : Fin n} (hi : W.inEvent t i)
    (hnext : nextAfter W t (W.permAt (t.val + 1) i) = some t') :
    wiringSegTgt W (.eventSeg t i hi) = Sum.inl t' := by
  change (match nextAfter W t (W.permAt (t.val + 1) i) with
    | some t' => Sum.inl t'
    | none => (Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩ : W.VertexIndex)) = _
  rw [hnext]

/-- Terminal vertex of an infinity segment `infSeg k`. -/
@[simp] lemma wiringSegTgt_infSeg {n : ℕ} (W : WiringDiagram n)
    (k : Fin (slopeFinset W).card) :
    wiringSegTgt W (.infSeg k) = Sum.inr (slopeFun W (finRotate (slopeFinset W).card k)) := rfl

/-- Reversal flips the orientation flag of a `WiringDart`. -/
@[simp] lemma wiringRev_apply {n : ℕ} (W : WiringDiagram n) (g : WiringGeomEdge W) (b : Bool) :
    wiringRev W (g, b) = (g, !b) := rfl

/-- The Serre one-skeleton of `W` on `W.VertexIndex`. -/
@[expose] def wiringGraph {n : ℕ} (W : WiringDiagram n) : TauCeti.SerreGraph.{0, 0} where
  V := W.VertexIndex
  E := WiringDart W
  src := wiringSrc W
  rev := wiringRev W
  rev_rev d := by rcases d with ⟨g, _ | _⟩ <;> rfl
  rev_ne d := by rcases d with ⟨g, _ | _⟩ <;> simp [wiringRev]

/-- Vertices of `wiringGraph W` are `W.VertexIndex`. -/
@[simp] lemma wiringGraph_V {n : ℕ} (W : WiringDiagram n) :
    (wiringGraph W).V = W.VertexIndex := rfl

/-- Darts of `wiringGraph W` are `WiringDart W`. -/
@[simp] lemma wiringGraph_E {n : ℕ} (W : WiringDiagram n) :
    (wiringGraph W).E = WiringDart W := rfl

/-- Source vertex of a dart in `wiringGraph W`. -/
@[simp] lemma wiringGraph_src {n : ℕ} (W : WiringDiagram n) (d : WiringDart W) :
    (wiringGraph W).src d = wiringSrc W d := rfl

/-- Dart reversal in `wiringGraph W`. -/
@[simp] lemma wiringGraph_rev {n : ℕ} (W : WiringDiagram n) (d : WiringDart W) :
    (wiringGraph W).rev d = wiringRev W d := rfl

/-- Number of vertices of `wiringGraph W`. -/
lemma card_wiringGraph_V {n : ℕ} (W : WiringDiagram n) :
    Nat.card (wiringGraph W).V = W.numEvents + (slopeFinset W).card := by
  change Nat.card (Fin W.numEvents ⊕ ↥(Set.range W.slope)) = _
  rw [Nat.card_sum, Nat.card_congr (slopeEquiv W).symm, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]

/-- Bijection between wires participating in event `t` and relative slot offsets in
`[0, rightIdx t - leftIdx t]`. -/
def inEventSlotEquiv {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents) :
    {i : Fin n // W.inEvent t i} ≃ Fin (W.rightIdx t - W.leftIdx t + 1) where
  toFun i := ⟨(W.permAt t.val i.val).val - W.leftIdx t, by
    have hi := (W.inEvent_iff t i.val).mp i.property; omega⟩
  invFun d := ⟨(W.permAt t.val).symm ⟨W.leftIdx t + d.val, by
    have := W.lt_idx t; have := W.rightIdx_lt t; have := d.isLt; omega⟩,
    by
      rw [W.inEvent_iff, Equiv.apply_symm_apply]
      dsimp only
      have := W.lt_idx t; have := d.isLt; omega⟩
  left_inv i := by
    apply Subtype.ext
    have hi := (W.inEvent_iff t i.val).mp i.property
    have hfin : (⟨W.leftIdx t + ((W.permAt t.val i.val).val - W.leftIdx t),
        by have := W.rightIdx_lt t; omega⟩ : Fin n) = W.permAt t.val i.val :=
      Fin.ext (by dsimp; omega)
    change (W.permAt t.val).symm ⟨W.leftIdx t + ((W.permAt t.val i.val).val - W.leftIdx t), _⟩ =
        i.val
    rw [hfin, Equiv.symm_apply_apply]
  right_inv d := by
    apply Fin.ext; dsimp only; rw [Equiv.apply_symm_apply]; dsimp only; omega

/-- Number of geometric edges of `wiringGraph W`. -/
lemma card_wiringGeomEdge {n : ℕ} (W : WiringDiagram n) :
    Nat.card (wiringGraph W).GeomEdge =
      n + (slopeFinset W).card + ∑ t : Fin W.numEvents, (W.rightIdx t - W.leftIdx t + 1) := by
  let gEquiv : (wiringGraph W).GeomEdge ≃ WiringGeomEdge W :=
    { toFun := fun y ↦ (SerreGraph.GeomEdge.out (wiringGraph W) y).1
      invFun := fun g ↦ (wiringGraph W).toGeomEdge (g, true)
      left_inv := fun y ↦ by
        rcases h : SerreGraph.GeomEdge.out (wiringGraph W) y with ⟨g, b⟩
        have hy : (wiringGraph W).toGeomEdge (g, b) = y :=
          h ▸ SerreGraph.toGeomEdge_out (wiringGraph W) y
        change (wiringGraph W).toGeomEdge ((SerreGraph.GeomEdge.out (wiringGraph W) y).1, true) = y
        rw [h]
        cases b
        · exact ((wiringGraph W).toGeomEdge_rev (g, true)).symm.trans hy
        · exact hy
      right_inv := fun g ↦ by
        rcases SerreGraph.GeomEdge.out_toGeomEdge_eq_or_eq_rev (wiringGraph W) (g, true) with
          h | h <;> exact congrArg Prod.fst h }
  classical
  rw [Nat.card_congr gEquiv, Nat.card_congr (wiringGeomEdgeEquiv W),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_sigma]
  have hsum : (∑ t : Fin W.numEvents, Fintype.card {i : Fin n // W.inEvent t i}) =
      ∑ t : Fin W.numEvents, (W.rightIdx t - W.leftIdx t + 1) :=
    Finset.sum_congr rfl fun t _ ↦ by
      rw [Fintype.card_congr (inEventSlotEquiv W t), Fintype.card_fin]
  rw [hsum]; omega

/-- Incoming geometric edge entering event `t` along participating wire `i`. -/
@[expose] def wireIncomingGeomEdge {n : ℕ} (W : WiringDiagram n)
    (t : Fin W.numEvents) (i : Fin n) (hi : W.inEvent t i) : WiringGeomEdge W :=
  match hprev : prevInSlot W t (W.permAt t.val i) with
  | none => .initSeg i
  | some t' =>
      .eventSeg t' i (by
        have ht_mem := (mem_slotEvents_iff W (W.permAt t.val i)).mpr ((W.inEvent_iff t i).mp hi)
        have hstep := (permAt_succ_eq_of_prevInSlot W ht_mem hprev).2.1
        rwa [Equiv.symm_apply_apply] at hstep)

/-- Characterization of `wireIncomingGeomEdge` when no prior event covers the entry slot. -/
lemma wireIncomingGeomEdge_eq_initSeg {n : ℕ} (W : WiringDiagram n)
    {t : Fin W.numEvents} {i : Fin n} (hi : W.inEvent t i)
    (hprev : prevInSlot W t (W.permAt t.val i) = none) :
    wireIncomingGeomEdge W t i hi = .initSeg i := by
  unfold wireIncomingGeomEdge
  split
  · rfl
  · rename_i t₀ h₀; rw [hprev] at h₀; cases h₀

/-- Characterization of `wireIncomingGeomEdge` when `t'` precedes `t` along the entry slot. -/
lemma wireIncomingGeomEdge_eq_eventSeg {n : ℕ} (W : WiringDiagram n)
    {t t' : Fin W.numEvents} {i : Fin n} (hi : W.inEvent t i)
    (hprev : prevInSlot W t (W.permAt t.val i) = some t') (hi' : W.inEvent t' i) :
    wireIncomingGeomEdge W t i hi = .eventSeg t' i hi' := by
  unfold wireIncomingGeomEdge
  split
  · rename_i h₀; rw [hprev] at h₀; cases h₀
  · rename_i t₀ h₀; rw [hprev] at h₀; obtain rfl := Option.some.inj h₀; rfl

/-- Every incoming geometric edge at event `t` terminates at `Sum.inl t`. -/
lemma wireIncomingGeomEdge_tgt {n : ℕ} (W : WiringDiagram n)
    (t : Fin W.numEvents) (i : Fin n) (hi : W.inEvent t i) :
    wiringSegTgt W (wireIncomingGeomEdge W t i hi) = Sum.inl t := by
  cases hprev : prevInSlot W t (W.permAt t.val i) with
  | none =>
    rw [wireIncomingGeomEdge_eq_initSeg W hi hprev]
    have hall := (prevInSlot_eq_none_iff W t (W.permAt t.val i)).mp hprev
    have ht_mem : t ∈ slotEvents W (W.permAt t.val i) :=
      (mem_slotEvents_iff W _).mpr ((W.inEvent_iff t i).mp hi)
    have hfirst_s : firstEvent W (W.permAt t.val i) = t := Fin.ext (le_antisymm
      (firstEvent_le_of_mem_slotEvents W _ ht_mem) (hall _ (firstEvent_mem_slotEvents W _)))
    have hp : W.permAt t.val (W.permAt t.val i) = W.permAt t.val i := by
      have h := permAt_le_firstEvent W (W.permAt t.val i) le_rfl; rwa [hfirst_s] at h
    have hi_eq : i = W.permAt t.val i := ((W.permAt t.val).injective hp).symm
    exact congrArg Sum.inl (hi_eq ▸ hfirst_s)
  | some t' =>
    have ht_mem := (mem_slotEvents_iff W (W.permAt t.val i)).mpr ((W.inEvent_iff t i).mp hi)
    have hstep := permAt_succ_eq_of_prevInSlot W ht_mem hprev
    rw [Equiv.symm_apply_apply] at hstep
    rw [wireIncomingGeomEdge_eq_eventSeg W hi hprev hstep.2.1]
    exact wiringSegTgt_eventSeg_some W hstep.2.1 (by rw [hstep.1, hstep.2.2])

private lemma reachable_to_slope_from_event {n : ℕ} (W : WiringDiagram n) (k : ℕ) :
    ∀ t : Fin W.numEvents, t.val ≤ k →
      ∃ s : ↥(Set.range W.slope),
        Nonempty ((wiringGraph W).Path (Sum.inl t) (Sum.inr s)) := by
  induction k with
  | zero =>
    intro t ht
    have ht0 : t.val = 0 := Nat.eq_zero_of_le_zero ht
    let i : Fin n := (W.permAt t.val).symm ⟨W.leftIdx t, lt_trans (W.lt_idx t) (W.rightIdx_lt t)⟩
    have hi : W.inEvent t i := by
      rw [W.inEvent_iff, Equiv.apply_symm_apply]; exact ⟨le_rfl, (W.lt_idx t).le⟩
    have hfirst : firstEvent W i = t := by
      have hmem : t ∈ slotEvents W i := by
        rw [mem_slotEvents_iff]; simpa [ht0] using (W.inEvent_iff t i).mp hi
      exact Fin.ext (le_antisymm (firstEvent_le_of_mem_slotEvents W i hmem) (ht0 ▸ Nat.zero_le _))
    have hsrc : (wiringGraph W).src (.initSeg i, false) = Sum.inl t :=
      congrArg Sum.inl hfirst
    have htgt : (wiringGraph W).tgt (.initSeg i, false) = Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩ := rfl
    exact ⟨⟨W.slope i, ⟨i, rfl⟩⟩,
      ⟨hsrc ▸ htgt ▸ ((wiringGraph W).dart (.initSeg i, false)).toPath⟩⟩
  | succ k ih =>
    intro t ht
    let i : Fin n := (W.permAt t.val).symm ⟨W.leftIdx t, lt_trans (W.lt_idx t) (W.rightIdx_lt t)⟩
    have hi : W.inEvent t i := by
      rw [W.inEvent_iff, Equiv.apply_symm_apply]; exact ⟨le_rfl, (W.lt_idx t).le⟩
    let g := wireIncomingGeomEdge W t i hi
    have hsrc : (wiringGraph W).src (g, false) = Sum.inl t := wireIncomingGeomEdge_tgt W t i hi
    cases hprev : prevInSlot W t (W.permAt t.val i) with
    | none =>
      have hg : g = .initSeg i := wireIncomingGeomEdge_eq_initSeg W hi hprev
      have htgt : (wiringGraph W).tgt (g, false) = Sum.inr ⟨W.slope i, ⟨i, rfl⟩⟩ := by
        rw [hg]; rfl
      exact ⟨⟨W.slope i, ⟨i, rfl⟩⟩, ⟨hsrc ▸ htgt ▸ ((wiringGraph W).dart (g, false)).toPath⟩⟩
    | some t' =>
      have hspec := (prevInSlot_eq_some_iff W t (W.permAt t.val i) t').mp hprev
      have ht_mem := (mem_slotEvents_iff W (W.permAt t.val i)).mpr ((W.inEvent_iff t i).mp hi)
      have hstep := (permAt_succ_eq_of_prevInSlot W ht_mem hprev).2.1
      rw [Equiv.symm_apply_apply] at hstep
      have hg : g = .eventSeg t' i hstep := wireIncomingGeomEdge_eq_eventSeg W hi hprev hstep
      have htgt : (wiringGraph W).tgt (g, false) = Sum.inl t' := by rw [hg]; rfl
      have hd : Nonempty ((wiringGraph W).Path (Sum.inl t) (Sum.inl t')) :=
        ⟨hsrc ▸ htgt ▸ ((wiringGraph W).dart (g, false)).toPath⟩
      obtain ⟨s, ⟨p⟩⟩ := ih t' (by have := hspec.2.1; omega)
      exact ⟨s, ⟨hd.some.comp p⟩⟩

private lemma reachable_slope_zero {n : ℕ} (W : WiringDiagram n) :
    ∀ k : Fin (slopeFinset W).card,
      Nonempty ((wiringGraph W).Path
        (Sum.inr (slopeFun W ⟨0, by have := two_le_slopeCard W; omega⟩))
        (Sum.inr (slopeFun W k))) := by
  intro k
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero => exact ⟨.nil⟩
  | succ m ih =>
    have hm_lt : m < (slopeFinset W).card := by omega
    obtain ⟨p⟩ := ih hm_lt
    have hrot : finRotate (slopeFinset W).card ⟨m, hm_lt⟩ = ⟨m + 1, hm⟩ := by
      apply Fin.ext; rw [Fin.coe_finRotate_eq_ite]; dsimp only; split_ifs <;> omega
    have hsrc : (wiringGraph W).src (.infSeg ⟨m, hm_lt⟩, true) =
        Sum.inr (slopeFun W ⟨m, hm_lt⟩) := rfl
    have htgt : (wiringGraph W).tgt (.infSeg ⟨m, hm_lt⟩, true) =
        Sum.inr (slopeFun W ⟨m + 1, hm⟩) :=
      congrArg (fun x ↦ Sum.inr (slopeFun W x)) hrot
    have hd : (wiringGraph W).Path (Sum.inr (slopeFun W ⟨m, hm_lt⟩))
        (Sum.inr (slopeFun W ⟨m + 1, hm⟩)) :=
      hsrc ▸ htgt ▸ ((wiringGraph W).dart (.infSeg ⟨m, hm_lt⟩, true)).toPath
    exact ⟨p.comp hd⟩

/-- The Serre graph `wiringGraph W` is nonempty and connected. -/
lemma connected_wiringGraph {n : ℕ} (W : WiringDiagram n) :
    (wiringGraph W).Connected := by
  let v₀ : (wiringGraph W).V :=
    Sum.inr (slopeFun W ⟨0, by have := two_le_slopeCard W; omega⟩)
  refine (SerreGraph.connected_iff _).mpr
    ⟨⟨v₀⟩, SerreGraph.preconnected_of_forall_nonempty_path _ v₀ fun v ↦ ?_⟩
  rcases v with t | s
  · obtain ⟨s', ⟨p⟩⟩ := reachable_to_slope_from_event W W.numEvents t t.isLt.le
    obtain ⟨q⟩ := reachable_slope_zero W ((slopeEquiv W).symm s')
    have hsq : slopeFun W ((slopeEquiv W).symm s') = s' := (slopeEquiv W).apply_symm_apply s'
    rw [hsq] at q
    exact ⟨q.comp p.reverse⟩
  · obtain ⟨q⟩ := reachable_slope_zero W ((slopeEquiv W).symm s)
    have hsq : slopeFun W ((slopeEquiv W).symm s) = s := (slopeEquiv W).apply_symm_apply s
    exact ⟨hsq ▸ q⟩

/-- Exact degree of an affine crossing event vertex `Sum.inl t` in `wiringGraph W`. -/
lemma vertexDegree_wiringGraph_inl {n : ℕ} (W : WiringDiagram n) (t : Fin W.numEvents) :
    (wiringGraph W).vertexDegree (Sum.inl t) = 2 * (W.rightIdx t - W.leftIdx t + 1) := by
  let v : (wiringGraph W).V := Sum.inl t
  change (wiringGraph W).vertexDegree v = _
  rw [SerreGraph.vertexDegree_def]
  let toDart : {i : Fin n // W.inEvent t i} × Bool →
      {d : (wiringGraph W).E // (wiringGraph W).src d = v}
    | (i, true) => ⟨(.eventSeg t i.val i.property, true), rfl⟩
    | (i, false) => ⟨(wireIncomingGeomEdge W t i.val i.property, false),
        wireIncomingGeomEdge_tgt W t i.val i.property⟩
  let ofDart : {d : (wiringGraph W).E // (wiringGraph W).src d = v} →
      {i : Fin n // W.inEvent t i} × Bool := fun ⟨⟨g, b⟩, hg⟩ ↦
    match g, b with
    | .eventSeg t' i hi, true => (⟨i, (Sum.inl.inj hg) ▸ hi⟩, true)
    | .initSeg i, false => (⟨i, (Sum.inl.inj hg) ▸ firstEvent_inEvent W i⟩, false)
    | .eventSeg t' i hi, false =>
      match hnext : nextAfter W t' (W.permAt (t'.val + 1) i) with
      | some t'' =>
        have ht : t'' = t := by
          have hg' := hg
          dsimp only [wiringGraph, wiringSrc, wiringSegTgt, v] at hg'
          rw [hnext] at hg'
          exact Sum.inl.inj hg'
        have ht' := (mem_slotEvents_iff W _).mpr ((inEvent_iff_permAt_succ W t' i).mp hi)
        have hstep := (permAt_eq_of_nextAfter W ht' hnext).2.1
        (⟨i, ht ▸ (Equiv.symm_apply_apply (W.permAt (t'.val + 1)) i ▸ hstep)⟩, false)
      | none => False.elim (by
          dsimp only [wiringGraph, wiringSrc, wiringSegTgt, v] at hg
          rw [hnext] at hg
          cases hg)
    | .initSeg _, true => False.elim (by
        dsimp only [wiringGraph, wiringSrc, wiringSegSrc, v] at hg; cases hg)
    | .infSeg _, true => False.elim (by
        dsimp only [wiringGraph, wiringSrc, wiringSegSrc, v] at hg; cases hg)
    | .infSeg _, false => False.elim (by
        dsimp only [wiringGraph, wiringSrc, wiringSegTgt, v] at hg; cases hg)
  have hleft : Function.LeftInverse ofDart toDart := by
    have hcong : ∀ {g₁ g₂ : WiringGeomEdge W} {b : Bool} {hg₁ hg₂}, g₁ = g₂ →
        ofDart ⟨(g₁, b), hg₁⟩ = ofDart ⟨(g₂, b), hg₂⟩ := by
      rintro g _ b hg₁ hg₂ rfl; rfl
    rintro ⟨⟨i, hi⟩, _ | _⟩
    · dsimp only [toDart]
      cases hprev : prevInSlot W t (W.permAt t.val i) with
      | none =>
        have hweq := wireIncomingGeomEdge_eq_initSeg W hi hprev
        have hg₂ : (wiringGraph W).src (.initSeg i, false) = v := by
          have htgt : (wiringGraph W).src (wireIncomingGeomEdge W t i hi, false) = v :=
            wireIncomingGeomEdge_tgt W t i hi
          rwa [hweq] at htgt
        exact (hcong (hg₂ := hg₂) hweq).trans rfl
      | some t' =>
        have ht_mem := (mem_slotEvents_iff W (W.permAt t.val i)).mpr ((W.inEvent_iff t i).mp hi)
        have hstep := permAt_succ_eq_of_prevInSlot W ht_mem hprev
        rw [Equiv.symm_apply_apply] at hstep
        have hweq := wireIncomingGeomEdge_eq_eventSeg W hi hprev hstep.2.1
        have hg₂ : (wiringGraph W).src (.eventSeg t' i hstep.2.1, false) = v := by
          have htgt : (wiringGraph W).src (wireIncomingGeomEdge W t i hi, false) = v :=
            wireIncomingGeomEdge_tgt W t i hi
          rwa [hweq] at htgt
        refine (hcong (hg₂ := hg₂) hweq).trans ?_
        dsimp only [ofDart]
        have heq_next : nextAfter W t' (W.permAt (t'.val + 1) i) = some t := by
          rw [hstep.1, hstep.2.2]
        split
        · rename_i t'' hnext
          have ht'' : t = t'' := Option.some.inj (heq_next.symm.trans hnext)
          subst ht''
          rfl
        · rename_i hnext
          exfalso
          rw [heq_next] at hnext
          cases hnext
    · rfl
  have hright : Function.RightInverse ofDart toDart := by
    rintro ⟨⟨g, b⟩, hg⟩
    cases g with
    | initSeg i =>
      cases b
      · apply Subtype.ext
        have hfirst : firstEvent W i = t := Sum.inl.inj hg
        have hprev : prevInSlot W t (W.permAt t.val i) = none := by
          rw [prevInSlot_eq_none_iff, permAt_le_firstEvent W i hfirst.symm.le]
          exact fun u hu ↦ hfirst ▸ firstEvent_le_of_mem_slotEvents W i hu
        have hweq : wireIncomingGeomEdge W t i (hfirst ▸ firstEvent_inEvent W i) = .initSeg i :=
          wireIncomingGeomEdge_eq_initSeg W (hfirst ▸ firstEvent_inEvent W i) hprev
        exact congrArg (·, false) hweq
      · exact False.elim (by dsimp only [wiringGraph, wiringSrc, wiringSegSrc, v] at hg; cases hg)
    | eventSeg t' i hi =>
      cases b
      · dsimp only [ofDart]
        split
        · rename_i t'' hnext
          apply Subtype.ext
          have ht'' : t'' = t := by
            have hg' := hg
            dsimp only [wiringGraph, wiringSrc, wiringSegTgt, v] at hg'
            rw [hnext] at hg'
            exact Sum.inl.inj hg'
          have ht' := (mem_slotEvents_iff W _).mpr ((inEvent_iff_permAt_succ W t' i).mp hi)
          have hstep := permAt_eq_of_nextAfter W ht' hnext
          rw [Equiv.symm_apply_apply] at hstep
          subst ht''
          have hprev : prevInSlot W t'' (W.permAt t''.val i) = some t' := by
            rw [hstep.1]; exact hstep.2.2
          have hweq : wireIncomingGeomEdge W t'' i hstep.2.1 = .eventSeg t' i hi :=
            wireIncomingGeomEdge_eq_eventSeg W hstep.2.1 hprev hi
          exact congrArg (·, false) hweq
        · rename_i hnext
          exact False.elim (by
            dsimp only [wiringGraph, wiringSrc, wiringSegTgt, v] at hg
            rw [hnext] at hg; cases hg)
      · apply Subtype.ext; have ht' : t' = t := Sum.inl.inj hg; subst ht'; rfl
    | infSeg k =>
      cases b
      · exact False.elim (by dsimp only [wiringGraph, wiringSrc, wiringSegTgt, v] at hg; cases hg)
      · exact False.elim (by dsimp only [wiringGraph, wiringSrc, wiringSegSrc, v] at hg; cases hg)
  let eqv : {d : (wiringGraph W).E // (wiringGraph W).src d = v} ≃
      {i : Fin n // W.inEvent t i} × Bool :=
    ⟨ofDart, toDart, hright, hleft⟩
  rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_congr (inEventSlotEquiv W t),
    Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

/-- Exact degree of a slope vertex at infinity `Sum.inr s` in `wiringGraph W`. -/
lemma vertexDegree_wiringGraph_inr {n : ℕ} (W : WiringDiagram n) (s : ↥(Set.range W.slope)) :
    (wiringGraph W).vertexDegree (Sum.inr s) =
      2 * (1 + Nat.card {i : Fin n // W.slope i = s.val}) := by
  let v : (wiringGraph W).V := Sum.inr s
  change (wiringGraph W).vertexDegree v = _
  rw [SerreGraph.vertexDegree_def]
  let k₀ : Fin (slopeFinset W).card := slopeIndex W s.val
  have hk₀ : slopeFun W k₀ = s := slopeFun_slopeIndex W s.property
  let k₁ : Fin (slopeFinset W).card := (finRotate (slopeFinset W).card).symm k₀
  have hk₁ : slopeFun W (finRotate (slopeFinset W).card k₁) = s := by
    rw [Equiv.apply_symm_apply, hk₀]
  let toDart : Bool ⊕ ({i : Fin n // W.slope i = s.val} × Bool) →
      {d : (wiringGraph W).E // (wiringGraph W).src d = v}
    | .inl true => ⟨(.infSeg k₀, true), congrArg Sum.inr hk₀⟩
    | .inl false => ⟨(.infSeg k₁, false), congrArg Sum.inr hk₁⟩
    | .inr (i, true) => ⟨(.initSeg i.val, true), congrArg Sum.inr (Subtype.ext i.property)⟩
    | .inr (i, false) => ⟨(.eventSeg (lastEvent W i.val) i.val (lastEvent_inEvent W i.val), false),
        by
          dsimp only [wiringGraph, wiringSrc, wiringSegTgt, v]
          rw [nextAfter_lastEvent W i.val]
          exact congrArg Sum.inr (Subtype.ext i.property)⟩
  let ofDart : {d : (wiringGraph W).E // (wiringGraph W).src d = v} →
      Bool ⊕ ({i : Fin n // W.slope i = s.val} × Bool) := fun ⟨⟨g, b⟩, hg⟩ ↦
    match g, b with
    | .infSeg _, true => .inl true
    | .infSeg _, false => .inl false
    | .initSeg i, true => .inr (⟨i, congrArg Subtype.val (Sum.inr.inj hg)⟩, true)
    | .eventSeg t i hi, false =>
      match hnext : nextAfter W t (W.permAt (t.val + 1) i) with
      | none =>
        have hs : W.slope i = s.val := by
          have hg' := hg
          dsimp only [wiringGraph, wiringSrc, wiringSegTgt, v] at hg'
          rw [hnext] at hg'
          exact congrArg Subtype.val (Sum.inr.inj hg')
        .inr (⟨i, hs⟩, false)
      | some _ => False.elim (by
          dsimp only [wiringGraph, wiringSrc, wiringSegTgt, v] at hg
          rw [hnext] at hg
          cases hg)
    | .initSeg _, false => False.elim (by
        dsimp only [wiringGraph, wiringSrc, wiringSegTgt, v] at hg; cases hg)
    | .eventSeg _ _ _, true => False.elim (by
        dsimp only [wiringGraph, wiringSrc, wiringSegSrc, v] at hg; cases hg)
  have hleft : Function.LeftInverse ofDart toDart := by
    rintro ((_ | _) | ⟨⟨i, hi⟩, _ | _⟩)
    · rfl
    · rfl
    · dsimp only [toDart, ofDart]
      split
      · rfl
      · rename_i val hprev
        have hnone := nextAfter_lastEvent W i
        rw [hnone] at hprev; cases hprev
    · rfl
  have hright : Function.RightInverse ofDart toDart := by
    rintro ⟨⟨g, b⟩, hg⟩
    cases g with
    | infSeg k =>
      cases b
      · apply Subtype.ext
        have heq : k = k₁ := (finRotate _).injective
          ((slopeFun_eq_iff W).mp ((Sum.inr.inj hg).trans hk₁.symm))
        subst heq; rfl
      · apply Subtype.ext
        have heq : k = k₀ := (slopeFun_eq_iff W).mp ((Sum.inr.inj hg).trans hk₀.symm)
        subst heq; rfl
    | initSeg i =>
      cases b
      · exact False.elim (by dsimp only [wiringGraph, wiringSrc, wiringSegTgt, v] at hg; cases hg)
      · rfl
    | eventSeg t i hi =>
      cases b
      · dsimp only [ofDart]
        split
        · rename_i hnext
          apply Subtype.ext
          have ht : t = lastEvent W i := (nextAfter_eq_none_iff_eq_lastEvent W hi).mp hnext
          subst ht; rfl
        · rename_i hnext
          exact False.elim (by
            dsimp only [wiringGraph, wiringSrc, wiringSegTgt, v] at hg
            rw [hnext] at hg; cases hg)
      · exact False.elim (by dsimp only [wiringGraph, wiringSrc, wiringSegSrc, v] at hg; cases hg)
  let eqv : {d : (wiringGraph W).E // (wiringGraph W).src d = v} ≃
      Bool ⊕ ({i : Fin n // W.slope i = s.val} × Bool) :=
    ⟨ofDart, toDart, hright, hleft⟩
  rw [Nat.card_congr eqv, Nat.card_sum, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  ring

end SerreGraphConstruction

end PaperLib.LineArrangement
