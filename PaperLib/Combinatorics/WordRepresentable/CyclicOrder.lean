module

public import PaperLib.Combinatorics.WordRepresentable.Uniformization
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.List.Rotate

/-!
# Cyclic Interval Triple Orderings and Clique Block Structure

This module develops cyclic consecutive-occurrence intervals and the existential and universal
cyclic triple order predicates $\exists(a b c a)$ and $\forall(a b c a)$ for $k$-uniform word
representations of simple graphs (`List.OccursBefore`, `List.BetweenConsecutive`,
`List.CyclicExistsOrder`, `List.CyclicForallOrder`), proving:

1. **Rotation, reversal, and mixed transitivity** for cyclic triple orders
   (`List.betweenConsecutive_rotate_iff`, `List.cyclicExistsOrder_rotate_iff`,
   `List.cyclicExistsOrder_reverse_iff`, `List.cyclicForallOrder_rotate_iff`,
   `List.cyclicForallOrder_reverse_iff`, `List.CyclicForallOrder.cyclicExistsOrder`,
   `List.CyclicExistsOrder.trans_of_cyclicForallOrder`,
   `List.CyclicForallOrder.trans_cyclicExistsOrder`).
2. **Non-adjacency and adjacency trichotomies** (`SimpleGraph.cyclicExistsOrder_of_not_adj`,
   `SimpleGraph.xor_cyclicForallOrder_of_adj`) together with cyclic-order elimination helpers
   (`SimpleGraph.not_cyclicExistsOrder_self`,
   `SimpleGraph.not_cyclicExistsOrder_of_cyclicForallOrder`,
   `SimpleGraph.cyclicForallOrder_rotate_triangle`,
   `SimpleGraph.cyclicForallOrder_of_clique_four`).
3. **Uniform clique block structure** (`SimpleGraph.exists_cyclicForallOrder_chain_of_clique`):
   every finite clique in a graph represented by a $k$-uniform word admits a linear ordering
   starting at any chosen vertex `a₀` compatible with universal cyclic triple order and with
   first-occurrence order when the word starts at `a₀`.

## Main declarations

- `List.OccursBefore`, `List.occursBefore_def`, `List.occursBefore_iff`,
  `List.occursBefore_reverse_iff`
- `List.BetweenConsecutive`, `List.betweenConsecutive_def`, `List.betweenConsecutive_iff`,
  `List.betweenConsecutive_rotate_iff`
- `List.CyclicExistsOrder`, `List.cyclicExistsOrder_def`, `List.cyclicExistsOrder_iff`,
  `List.cyclicExistsOrder_rotate_iff`, `List.cyclicExistsOrder_reverse_iff`
- `List.CyclicForallOrder`, `List.cyclicForallOrder_def`, `List.cyclicForallOrder_iff`,
  `List.cyclicForallOrder_rotate_iff`, `List.cyclicForallOrder_reverse_iff`,
  `List.CyclicForallOrder.cyclicExistsOrder`
- `List.CyclicExistsOrder.trans_of_cyclicForallOrder`,
  `List.CyclicForallOrder.trans_cyclicExistsOrder`
- `SimpleGraph.cyclicExistsOrder_of_not_adj`, `SimpleGraph.xor_cyclicForallOrder_of_adj`,
  `SimpleGraph.not_cyclicExistsOrder_self`,
  `SimpleGraph.not_cyclicExistsOrder_of_cyclicForallOrder`,
  `SimpleGraph.cyclicForallOrder_rotate_triangle`,
  `SimpleGraph.cyclicForallOrder_of_clique_four`,
  `SimpleGraph.exists_cyclicForallOrder_chain_of_clique`

## References

* Khyodeno Mozhui, Tithi Dwary, K. V. Krishna, *Line Graphs of Non-Word-Representable Graphs are
  Not Always Non-Word-Representable*, arXiv:2509.03339 (2025) (source licensed under CC BY 4.0).
-/

public section

private lemma count_classical_eq {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    @List.count α (@instBEqOfDecidableEq α (Classical.decEq α)) a w = w.count a := by
  rw [Subsingleton.elim (Classical.decEq α) ‹DecidableEq α›]

private lemma notMem_of_append_cons_count_eq_one {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} {x : α} (h : (l₁ ++ x :: l₂).count x = 1) : x ∉ l₁ ∧ x ∉ l₂ := by
  rw [List.count_append, List.count_cons_self] at h
  exact ⟨fun hm ↦ by have := List.count_pos_iff.2 hm; omega,
    fun hm ↦ by have := List.count_pos_iff.2 hm; omega⟩

namespace List

section CyclicTripleOrder

variable {α : Type*}

/-- `mid.OccursBefore b c` holds when `mid = l₁ ++ [b] ++ l₂ ++ [c] ++ l₃`. -/
@[expose] def OccursBefore (mid : List α) (b c : α) : Prop :=
  ∃ l₁ l₂ l₃ : List α, mid = l₁ ++ [b] ++ l₂ ++ [c] ++ l₃

/-- Definitional equation for `List.OccursBefore`. -/
lemma occursBefore_def (mid : List α) (b c : α) :
    mid.OccursBefore b c = ∃ l₁ l₂ l₃ : List α, mid = l₁ ++ [b] ++ l₂ ++ [c] ++ l₃ := rfl

/-- Characterization of `List.OccursBefore`. -/
@[grind =]
theorem occursBefore_iff (mid : List α) (b c : α) :
    mid.OccursBefore b c ↔ ∃ l₁ l₂ l₃ : List α, mid = l₁ ++ [b] ++ l₂ ++ [c] ++ l₃ := Iff.rfl

private lemma occursBefore_reverse_of {mid : List α} {b c : α} (h : mid.OccursBefore c b) :
    mid.reverse.OccursBefore b c := by
  rcases h with ⟨l₁, l₂, l₃, rfl⟩
  refine ⟨l₃.reverse, l₂.reverse, l₁.reverse, ?_⟩
  simp only [reverse_append, reverse_cons, reverse_nil, nil_append, append_assoc]

/-- Reversing a list reverses the order in `List.OccursBefore`. -/
@[simp]
theorem occursBefore_reverse_iff (mid : List α) (b c : α) :
    mid.reverse.OccursBefore b c ↔ mid.OccursBefore c b :=
  ⟨fun h ↦ mid.reverse_reverse ▸ occursBefore_reverse_of h, occursBefore_reverse_of⟩

/-- `w.BetweenConsecutive a mid` holds when `mid` is the maximal contiguous subword between two
cyclically consecutive occurrences of `a` in `w`. -/
@[expose] def BetweenConsecutive (w : List α) (a : α) (mid : List α) : Prop := by
  classical exact
    (w.count a = 1 ∧ ∃ r : ℕ, w.rotate r = [a] ++ mid) ∨
    (2 ≤ w.count a ∧ ∃ (r : ℕ) (rest : List α),
      w.rotate r = [a] ++ mid ++ [a] ++ rest ∧ a ∉ mid)

/-- Definitional equation for `List.BetweenConsecutive`. -/
lemma betweenConsecutive_def (w : List α) (a : α) (mid : List α) :
    w.BetweenConsecutive a mid = by
      classical exact
        (w.count a = 1 ∧ ∃ r : ℕ, w.rotate r = [a] ++ mid) ∨
        (2 ≤ w.count a ∧ ∃ (r : ℕ) (rest : List α),
          w.rotate r = [a] ++ mid ++ [a] ++ rest ∧ a ∉ mid) := rfl

/-- Characterization of `List.BetweenConsecutive` using an explicit `DecidableEq` instance. -/
@[grind =]
theorem betweenConsecutive_iff [DecidableEq α] (w : List α) (a : α) (mid : List α) :
    w.BetweenConsecutive a mid ↔
      (w.count a = 1 ∧ ∃ r : ℕ, w.rotate r = [a] ++ mid) ∨
      (2 ≤ w.count a ∧ ∃ (r : ℕ) (rest : List α),
        w.rotate r = [a] ++ mid ++ [a] ++ rest ∧ a ∉ mid) := by
  rw [betweenConsecutive_def, count_classical_eq]

private lemma rotate_cancel_left (w : List α) (n r : ℕ) :
    (w.rotate n).rotate ((w.length - n % w.length) + r) = w.rotate r := by
  rcases Nat.eq_zero_or_pos w.length with h0 | hpos
  · rw [eq_nil_of_length_eq_zero h0]; simp
  · have h1 : (w.rotate n).rotate (w.length - n % w.length + r) =
        (w.rotate (n % w.length)).rotate (w.length - n % w.length + r) := by rw [rotate_mod]
    have hlen : (w.rotate r).length = w.length := length_rotate w r
    rw [h1, rotate_rotate, ← Nat.add_assoc, Nat.add_sub_cancel' (Nat.mod_lt n hpos).le,
      Nat.add_comm w.length r, ← rotate_rotate, ← hlen, rotate_length]

/-- Cyclic rotation preserves `List.BetweenConsecutive`. -/
theorem betweenConsecutive_rotate_iff (w : List α) (n : ℕ) (a : α) (mid : List α) :
    (w.rotate n).BetweenConsecutive a mid ↔ w.BetweenConsecutive a mid := by
  classical
  simp only [betweenConsecutive_iff, (rotate_perm w n).count_eq]
  have hr1 : (∃ r : ℕ, (w.rotate n).rotate r = [a] ++ mid) ↔
      ∃ r : ℕ, w.rotate r = [a] ++ mid :=
    ⟨fun ⟨r, hr⟩ ↦ ⟨n + r, by rw [← rotate_rotate, hr]⟩,
      fun ⟨r, hr⟩ ↦ ⟨(w.length - n % w.length) + r, by rw [rotate_cancel_left, hr]⟩⟩
  have hr2 : (∃ (r : ℕ) (rest : List α),
      (w.rotate n).rotate r = [a] ++ mid ++ [a] ++ rest ∧ a ∉ mid) ↔
      ∃ (r : ℕ) (rest : List α), w.rotate r = [a] ++ mid ++ [a] ++ rest ∧ a ∉ mid :=
    ⟨fun ⟨r, rest, hr, hm⟩ ↦ ⟨n + r, rest, by rw [← rotate_rotate, hr], hm⟩,
      fun ⟨r, rest, hr, hm⟩ ↦
        ⟨(w.length - n % w.length) + r, rest, by rw [rotate_cancel_left, hr], hm⟩⟩
  rw [hr1, hr2]

private lemma betweenConsecutive_reverse_of {w : List α} {a : α} {mid : List α}
    (h : w.BetweenConsecutive a mid.reverse) : w.reverse.BetweenConsecutive a mid := by
  classical
  rw [betweenConsecutive_iff] at h ⊢
  rw [count_reverse]
  rcases h with ⟨hcnt, r, hr⟩ | ⟨hcnt, r, rest, hr, hnot⟩
  · refine Or.inl ⟨hcnt, (w.length - r % w.length) + mid.length, ?_⟩
    rw [← rotate_rotate, ← reverse_rotate, hr]
    have hrev : ([a] ++ mid.reverse).reverse = mid ++ [a] := by simp
    rw [hrev, rotate_append_length_eq]
  · refine Or.inr ⟨hcnt, (w.length - r % w.length) + rest.length, rest.reverse, ?_,
      fun hm ↦ hnot (mem_reverse.2 hm)⟩
    rw [← rotate_rotate, ← reverse_rotate, hr]
    have hrev : ([a] ++ mid.reverse ++ [a] ++ rest).reverse =
        rest.reverse ++ ([a] ++ mid ++ [a]) := by
      simp only [reverse_append, reverse_cons, reverse_nil, nil_append, reverse_reverse,
        append_assoc]
    have hlen_r : rest.reverse.length = rest.length := length_reverse
    rw [hrev, ← hlen_r, rotate_append_length_eq]

private lemma betweenConsecutive_reverse_iff (w : List α) (a : α) (mid : List α) :
    w.reverse.BetweenConsecutive a mid ↔ w.BetweenConsecutive a mid.reverse :=
  ⟨fun h ↦ by
    have h' := betweenConsecutive_reverse_of (w := w.reverse) (mid := mid.reverse)
      (by simpa using h)
    simpa using h', betweenConsecutive_reverse_of⟩

/-- `w.CyclicExistsOrder a b c` holds when `b` occurs before `c` in some cyclic interval `mid`
between consecutive occurrences of `a` in `w`. -/
@[expose] def CyclicExistsOrder (w : List α) (a b c : α) : Prop :=
  ∃ mid : List α, w.BetweenConsecutive a mid ∧ mid.OccursBefore b c

/-- Definitional equation for `List.CyclicExistsOrder`. -/
lemma cyclicExistsOrder_def (w : List α) (a b c : α) :
    w.CyclicExistsOrder a b c =
      ∃ mid : List α, w.BetweenConsecutive a mid ∧ mid.OccursBefore b c := rfl

/-- Characterization of `List.CyclicExistsOrder`. -/
@[grind =]
theorem cyclicExistsOrder_iff (w : List α) (a b c : α) :
    w.CyclicExistsOrder a b c ↔
      ∃ mid : List α, w.BetweenConsecutive a mid ∧ mid.OccursBefore b c := Iff.rfl

/-- Cyclic rotation preserves `List.CyclicExistsOrder`. -/
theorem cyclicExistsOrder_rotate_iff (w : List α) (n : ℕ) (a b c : α) :
    (w.rotate n).CyclicExistsOrder a b c ↔ w.CyclicExistsOrder a b c := by
  simp only [cyclicExistsOrder_iff, betweenConsecutive_rotate_iff]

/-- Reversing a word swaps the second and third arguments in `List.CyclicExistsOrder`. -/
theorem cyclicExistsOrder_reverse_iff (w : List α) (a b c : α) :
    w.reverse.CyclicExistsOrder a b c ↔ w.CyclicExistsOrder a c b := by
  simp only [cyclicExistsOrder_iff, betweenConsecutive_reverse_iff]
  refine ⟨fun ⟨mid, h1, h2⟩ ↦ ⟨mid.reverse, h1, by simpa using h2⟩,
    fun ⟨mid, h1, h2⟩ ↦ ⟨mid.reverse, by simpa using h1, by simpa using h2⟩⟩

/-- `w.CyclicForallOrder a b c` holds when at least one cyclic interval `mid` between
consecutive occurrences of `a` exists and `b` occurs before `c` in every such interval. -/
@[expose] def CyclicForallOrder (w : List α) (a b c : α) : Prop :=
  (∃ mid : List α, w.BetweenConsecutive a mid) ∧
    ∀ mid : List α, w.BetweenConsecutive a mid → mid.OccursBefore b c

/-- Definitional equation for `List.CyclicForallOrder`. -/
lemma cyclicForallOrder_def (w : List α) (a b c : α) :
    w.CyclicForallOrder a b c =
      ((∃ mid : List α, w.BetweenConsecutive a mid) ∧
        ∀ mid : List α, w.BetweenConsecutive a mid → mid.OccursBefore b c) := rfl

/-- Characterization of `List.CyclicForallOrder`. -/
@[grind =]
theorem cyclicForallOrder_iff (w : List α) (a b c : α) :
    w.CyclicForallOrder a b c ↔
      (∃ mid : List α, w.BetweenConsecutive a mid) ∧
        ∀ mid : List α, w.BetweenConsecutive a mid → mid.OccursBefore b c := Iff.rfl

/-- Cyclic rotation preserves `List.CyclicForallOrder`. -/
theorem cyclicForallOrder_rotate_iff (w : List α) (n : ℕ) (a b c : α) :
    (w.rotate n).CyclicForallOrder a b c ↔ w.CyclicForallOrder a b c := by
  simp only [cyclicForallOrder_iff, betweenConsecutive_rotate_iff]

/-- Reversing a word swaps the second and third arguments in `List.CyclicForallOrder`. -/
theorem cyclicForallOrder_reverse_iff (w : List α) (a b c : α) :
    w.reverse.CyclicForallOrder a b c ↔ w.CyclicForallOrder a c b := by
  simp only [cyclicForallOrder_iff, betweenConsecutive_reverse_iff]
  constructor
  · rintro ⟨⟨mid, hmid⟩, hall⟩
    exact ⟨⟨mid.reverse, hmid⟩,
      fun mid' hmid' ↦ by simpa using hall mid'.reverse (by simpa using hmid')⟩
  · rintro ⟨⟨mid, hmid⟩, hall⟩
    exact ⟨⟨mid.reverse, by simpa using hmid⟩,
      fun mid' hmid' ↦ by simpa using hall mid'.reverse hmid'⟩

/-- Universal cyclic order implies existential cyclic order. -/
theorem CyclicForallOrder.cyclicExistsOrder {w : List α} {a b c : α}
    (h : w.CyclicForallOrder a b c) : w.CyclicExistsOrder a b c :=
  let ⟨⟨mid, hmid⟩, hall⟩ := h
  ⟨mid, hmid, hall mid hmid⟩

end CyclicTripleOrder

end List

namespace SimpleGraph

section CliqueBlockStructure

private def consHead {α : Type*} (x : α) : List (List α) → List (List α)
  | [] => [[x]]
  | b :: bs => (x :: b) :: bs

private def splitAtHead {α : Type*} [DecidableEq α] (a : α) : List α → List (List α)
  | [] => [[]]
  | x :: xs => if x = a then [] :: splitAtHead a xs else consHead x (splitAtHead a xs)

private lemma splitAtHead_ne_nil {α : Type*} [DecidableEq α] (a : α) (rest : List α) :
    splitAtHead a rest ≠ [] := by
  cases rest with
  | nil => simp [splitAtHead]
  | cons x xs =>
    dsimp [splitAtHead]
    split_ifs
    · simp
    · cases splitAtHead a xs <;> simp [consHead]

private lemma notMem_splitAtHead {α : Type*} [DecidableEq α] (a : α) (rest : List α) :
    ∀ m ∈ splitAtHead a rest, a ∉ m := by
  induction rest with
  | nil => simp [splitAtHead]
  | cons x xs ih =>
    dsimp [splitAtHead]
    split_ifs with hxa
    · intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact List.not_mem_nil
      · exact ih m hm
    · obtain ⟨b, bs, hsplit⟩ := List.exists_cons_of_ne_nil (splitAtHead_ne_nil a xs)
      rw [hsplit] at ih ⊢
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · simp [Ne.symm hxa, ih b List.mem_cons_self]
      · exact ih m (List.mem_cons_of_mem _ hm)

private lemma flatten_splitAtHead {α : Type*} [DecidableEq α] (a : α) (rest : List α) :
    ((splitAtHead a rest).map (a :: ·)).flatten = a :: rest := by
  induction rest with
  | nil => simp [splitAtHead]
  | cons x xs ih =>
    dsimp [splitAtHead]
    split_ifs with hxa
    · subst hxa; simp [ih]
    · obtain ⟨b, bs, hsplit⟩ := List.exists_cons_of_ne_nil (splitAtHead_ne_nil a xs)
      rw [hsplit] at ih ⊢
      simp only [consHead, List.map_cons, List.flatten_cons, List.cons_append] at ih ⊢
      rw [← (List.cons.inj ih).2]

private lemma length_splitAtHead {α : Type*} [DecidableEq α] (a : α) (rest : List α) :
    (splitAtHead a rest).length = (a :: rest).count a := by
  have hcnt : ∀ L : List (List α), (∀ m ∈ L, a ∉ m) →
      (L.map (a :: ·)).flatten.count a = L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons m ms ihL =>
      rw [List.map_cons, List.flatten_cons, List.count_append, List.count_cons_self,
        List.count_eq_zero.2 (hL m List.mem_cons_self), zero_add,
        ihL (fun m' hm' ↦ hL m' (List.mem_cons_of_mem _ hm')), List.length_cons, Nat.add_comm]
  rw [← flatten_splitAtHead a rest, hcnt _ (notMem_splitAtHead a rest)]

private lemma split_of_append_eq_flatten_map_cons {α : Type*} {a : α}
    (blocks : List (List α)) (hnot : ∀ m ∈ blocks, a ∉ m)
    (u v_tail : List α) (huv : u ++ (a :: v_tail) = (blocks.map (a :: ·)).flatten) :
    ∃ pref m suff, blocks = pref ++ [m] ++ suff ∧
      u = (pref.map (a :: ·)).flatten ∧
      a :: v_tail = (a :: m) ++ (suff.map (a :: ·)).flatten := by
  induction blocks generalizing u with
  | nil => simp at huv
  | cons m₀ bs ih =>
    rw [List.map_cons, List.flatten_cons] at huv
    cases u with
    | nil => exact ⟨[], m₀, bs, rfl, rfl, huv⟩
    | cons x u' =>
      simp only [List.cons_append, List.cons.injEq] at huv
      rcases huv with ⟨rfl, huv'⟩
      rcases List.append_eq_append_iff.1 huv' with ⟨s, hm₀, hs⟩ | ⟨s, hu', hbs⟩
      · cases s with
        | nil =>
          rw [List.append_nil] at hm₀
          rw [List.nil_append] at hs
          obtain ⟨pref', m, suff, hbs, hpref', hv⟩ :=
            ih (fun m' hm' ↦ hnot m' (List.mem_cons_of_mem _ hm')) [] hs
          exact ⟨m₀ :: pref', m, suff, by rw [hbs]; simp, by simp [hm₀, hpref'], hv⟩
        | cons y s' =>
          simp only [List.cons_append, List.cons.injEq] at hs
          exact absurd (hm₀ ▸ hs.1 ▸ List.mem_append_right u' List.mem_cons_self)
            (hnot m₀ List.mem_cons_self)
      · obtain ⟨pref', m, suff, hbs, hs, hv⟩ :=
          ih (fun m' hm' ↦ hnot m' (List.mem_cons_of_mem _ hm')) s hbs.symm
        exact ⟨m₀ :: pref', m, suff, by rw [hbs]; simp, by simp [hu', hs], hv⟩

private lemma rotate_to_block {α : Type*} {a : α} (pref suff : List (List α)) (m : List α) :
    ((pref ++ [m] ++ suff).map (a :: ·)).flatten.rotate (pref.map (a :: ·)).flatten.length =
      (a :: m) ++ ((suff ++ pref).map (a :: ·)).flatten := by
  have h1 : ((pref ++ [m] ++ suff).map (a :: ·)).flatten =
      (pref.map (a :: ·)).flatten ++ ((a :: m) ++ (suff.map (a :: ·)).flatten) := by
    simp [List.append_assoc]
  rw [h1, List.rotate_append_length_eq]
  simp [List.append_assoc]

private lemma exists_block_of_rotate_cons_eq {α : Type*} [DecidableEq α]
    (a : α) (rest tail : List α) (r : ℕ) (hr : (a :: rest).rotate r = a :: tail) :
    ∃ pref m suff, splitAtHead a rest = pref ++ [m] ++ suff ∧
      a :: tail = (a :: m) ++ ((suff ++ pref).map (a :: ·)).flatten := by
  set blocks := splitAtHead a rest
  have hnot : ∀ m ∈ blocks, a ∉ m := notMem_splitAtHead a rest
  have hflat : (blocks.map (a :: ·)).flatten = a :: rest := flatten_splitAtHead a rest
  let r' := r % (a :: rest).length
  have hdrop_ne : (a :: rest).drop r' ≠ [] := fun h ↦ by
    have hl := congrArg List.length h
    have hlt : r' < (a :: rest).length := Nat.mod_lt r (by simp)
    simp only [List.length_drop, List.length_nil] at hl
    omega
  obtain ⟨x, d_tail, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
  have hrot_eq : (x :: d_tail) ++ (a :: rest).take r' = a :: tail := by
    rw [← hdrop, ← List.rotate_eq_drop_append_take_mod, hr]
  simp only [List.cons_append, List.cons.injEq] at hrot_eq
  obtain ⟨hx, htail_eq⟩ := hrot_eq
  subst x
  have huv : (a :: rest).take r' ++ (a :: d_tail) = (blocks.map (a :: ·)).flatten := by
    rw [← hdrop, List.take_append_drop, hflat]
  obtain ⟨pref, m, suff, hblocks, hu, hv⟩ :=
    split_of_append_eq_flatten_map_cons blocks hnot ((a :: rest).take r') d_tail huv
  refine ⟨pref, m, suff, hblocks, ?_⟩
  rw [← htail_eq, ← List.cons_append, hv, hu]
  simp [List.append_assoc]

private lemma betweenConsecutive_cons_iff {α : Type*} [DecidableEq α]
    (a : α) (rest mid : List α) :
    (a :: rest).BetweenConsecutive a mid ↔ mid ∈ splitAtHead a rest := by
  rw [List.betweenConsecutive_iff]
  have hne : splitAtHead a rest ≠ [] := splitAtHead_ne_nil a rest
  have hnot : ∀ m ∈ splitAtHead a rest, a ∉ m := notMem_splitAtHead a rest
  have hflat : ((splitAtHead a rest).map (a :: ·)).flatten = a :: rest :=
    flatten_splitAtHead a rest
  have hlen : (splitAtHead a rest).length = (a :: rest).count a := length_splitAtHead a rest
  constructor
  · rintro (⟨hcnt, r, hr⟩ | ⟨hcnt, r, rest', hr, hmid_not⟩)
    · obtain ⟨pref, m, suff, hblocks, hrot⟩ :=
        exists_block_of_rotate_cons_eq a rest mid r (by simpa using hr)
      have hbl1 : (splitAtHead a rest).length = 1 := hlen.trans hcnt
      rw [hblocks] at hbl1
      simp only [List.length_append, List.length_singleton] at hbl1
      have hpref : pref = [] := List.length_eq_zero_iff.1 (by omega)
      have hsuff : suff = [] := List.length_eq_zero_iff.1 (by omega)
      subst hpref hsuff
      simp only [List.append_nil, List.map_nil, List.flatten_nil, List.cons.injEq, true_and] at hrot
      exact hrot ▸ hblocks ▸ List.mem_cons_self
    · obtain ⟨pref, m, suff, hblocks, hrot⟩ :=
        exists_block_of_rotate_cons_eq a rest (mid ++ [a] ++ rest') r
          (by simpa [List.append_assoc] using hr)
      have hm_mem : m ∈ splitAtHead a rest := hblocks ▸ by simp
      have hm_not : a ∉ m := hnot m hm_mem
      have hsp_ne : suff ++ pref ≠ [] := by
        intro hsp
        have hbl2 : 2 ≤ (splitAtHead a rest).length := le_trans hcnt hlen.symm.le
        rw [hblocks] at hbl2
        have hlen_sp : (suff ++ pref).length = 0 := hsp ▸ List.length_nil
        simp only [List.length_append, List.length_singleton] at hbl2 hlen_sp
        omega
      obtain ⟨m₁, bs, hm₁⟩ := List.exists_cons_of_ne_nil hsp_ne
      rw [hm₁] at hrot
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at hrot
      have hrot' : mid ++ (a :: rest') = m ++ (a :: (m₁ ++ (bs.map (a :: ·)).flatten)) := by
        simpa [List.append_assoc] using hrot
      have hidx_eq : (mid ++ (a :: rest')).idxOf a =
          (m ++ (a :: (m₁ ++ (bs.map (a :: ·)).flatten))).idxOf a :=
        congrArg (List.idxOf a) hrot'
      rw [List.idxOf_append_of_notMem hmid_not, List.idxOf_cons_self, add_zero,
        List.idxOf_append_of_notMem hm_not, List.idxOf_cons_self, add_zero] at hidx_eq
      exact (List.append_inj hrot' hidx_eq).1 ▸ hm_mem
  · intro hmid
    obtain ⟨pref, suff, hblocks⟩ := List.mem_iff_append.1 hmid
    have hblocks' : splitAtHead a rest = pref ++ [mid] ++ suff := by
      simpa [List.append_assoc] using hblocks
    have hrot := rotate_to_block pref suff mid (a := a)
    rw [← hblocks', hflat] at hrot
    rcases Nat.lt_trichotomy (splitAtHead a rest).length 1 with hlt1 | heq1 | hgt1
    · exact absurd hlt1 (Nat.not_lt.2 (List.length_pos_of_ne_nil hne))
    · left
      refine ⟨hlen.symm.trans heq1, (pref.map (a :: ·)).flatten.length, ?_⟩
      rw [hblocks'] at heq1
      simp only [List.length_append, List.length_singleton] at heq1
      have hpref : pref = [] := List.length_eq_zero_iff.1 (by omega)
      have hsuff : suff = [] := List.length_eq_zero_iff.1 (by omega)
      subst hpref hsuff
      simpa using hrot
    · right
      have hsp_ne : suff ++ pref ≠ [] := by
        intro hsp
        rw [hblocks'] at hgt1
        have hlen_sp : (suff ++ pref).length = 0 := hsp ▸ List.length_nil
        simp only [List.length_append, List.length_singleton] at hgt1 hlen_sp
        omega
      obtain ⟨m₁, bs, hm₁⟩ := List.exists_cons_of_ne_nil hsp_ne
      refine ⟨hlen.symm ▸ hgt1, (pref.map (a :: ·)).flatten.length,
        m₁ ++ (bs.map (a :: ·)).flatten, ?_, hnot mid hmid⟩
      rw [hm₁] at hrot
      simpa [List.append_assoc] using hrot

private lemma length_le_one_of_isChain_ne_of_forall_eq {α : Type*} {b : α} {c : List α}
    (hmem : ∀ x ∈ c, x = b) (hc : c.IsChain (· ≠ ·)) : c.length ≤ 1 := by
  cases c with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      exact absurd ((hmem x List.mem_cons_self).trans
        (hmem y (List.mem_cons_of_mem _ List.mem_cons_self)).symm) hc.rel

private lemma count_eq_one_of_betweenConsecutive_of_adj {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w : List V} {k : ℕ} (hw : G.WordRepresents w) (hunif : w.IsKUniform k)
    {a b : V} (hab : G.Adj a b) {mid : List V}
    (hmid : w.BetweenConsecutive a mid) : mid.count b = 1 := by
  have hab_ne : a ≠ b := hab.ne
  rw [List.betweenConsecutive_iff] at hmid
  rcases hmid with ⟨hcnt1, r, hr⟩ | ⟨_, r, rest, hr, ha_not⟩
  · have hwa : (w.rotate r).count a = 1 :=
      ((List.rotate_perm w r).count_eq (a := a)).trans hcnt1
    have hw_unif := (List.isKUniform_rotate_iff k r w).2 hunif
    rw [hr, List.isKUniform_iff_count] at hw_unif
    rw [hr, List.singleton_append, List.count_cons_self] at hwa
    have hca := hw_unif a
    have hcb := hw_unif b
    rw [List.singleton_append, List.count_cons_self] at hca
    simp only [List.singleton_append, List.count_cons, hab_ne, beq_iff_eq, ↓reduceIte,
      add_zero] at hcb
    omega
  · have hw_rep : G.WordRepresents (w.rotate r) :=
      (wordRepresents_rotate_iff_of_isKUniform G hunif r).2 hw
    have halt : (w.rotate r).AlternatesIn a b := (hw_rep.2 a b hab_ne).1 hab
    rw [hr, List.alternatesIn_iff_filter] at halt
    let p : V → Bool := fun x ↦ decide (x = a ∨ x = b)
    have hch : (([a] ++ mid ++ [a] ++ rest).filter p).IsChain (· ≠ ·) := halt.2
    have hpa : p a = true := by simp [p]
    have hfilt_eq : ([a] ++ mid ++ [a] ++ rest).filter p =
        ([a] ++ mid.filter p ++ [a]) ++ rest.filter p := by
      rw [List.singleton_append, List.filter_append, List.filter_append,
        List.filter_cons_of_pos hpa, List.filter_cons_of_pos hpa, List.filter_nil]
      simp [List.append_assoc]
    have hch_mid_a : ([a] ++ mid.filter p ++ [a]).IsChain (· ≠ ·) :=
      hch.infix ⟨[], rest.filter p, by simpa using hfilt_eq.symm⟩
    have hmid_ne : mid.filter p ≠ [] := by
      intro hnil
      rw [hnil] at hch_mid_a
      exact hch_mid_a.rel rfl
    have hch_mid : (mid.filter p).IsChain (· ≠ ·) :=
      hch.infix ⟨[a], [a] ++ rest.filter p, by simpa [List.append_assoc] using hfilt_eq.symm⟩
    have hmid_eq_b : ∀ x ∈ mid.filter p, x = b := by
      intro x hx
      rw [List.mem_filter] at hx
      rcases (by simpa [p] using hx.2 : x = a ∨ x = b) with rfl | rfl
      · exact absurd hx.1 ha_not
      · rfl
    have hlen_eq : (mid.filter p).length = 1 :=
      le_antisymm (length_le_one_of_isChain_ne_of_forall_eq hmid_eq_b hch_mid)
        (List.length_pos_of_ne_nil hmid_ne)
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hlen_eq
    have hxb : x = b := hmid_eq_b x (hx ▸ List.mem_cons_self)
    subst hxb
    have hcnt_f : (mid.filter p).count x = 1 := by rw [hx]; exact List.count_cons_self
    rw [List.count_filter] at hcnt_f
    · exact hcnt_f
    · simp [p]

private lemma occursBefore_trans_of_count_eq_one {α : Type*} [DecidableEq α]
    {mid : List α} {x y z : α} (hy : mid.count y = 1)
    (hxy : mid.OccursBefore x y) (hyz : mid.OccursBefore y z) :
    mid.OccursBefore x z := by
  rcases hxy with ⟨l₁, l₂, l₃, h1⟩
  rcases hyz with ⟨r₁, r₂, r₃, h2⟩
  have h1' : (l₁ ++ [x] ++ l₂) ++ y :: l₃ = mid := by simpa [List.append_assoc] using h1.symm
  have h2' : r₁ ++ y :: (r₂ ++ [z] ++ r₃) = mid := by simpa [List.append_assoc] using h2.symm
  have heq : (l₁ ++ [x] ++ l₂) ++ y :: l₃ = r₁ ++ y :: (r₂ ++ [z] ++ r₃) := h1'.trans h2'.symm
  have hy1 : y ∉ l₁ ++ [x] ++ l₂ := (notMem_of_append_cons_count_eq_one (h1'.symm ▸ hy)).1
  have hy2 : y ∉ r₁ := (notMem_of_append_cons_count_eq_one (h2'.symm ▸ hy)).1
  have hidx : (l₁ ++ [x] ++ l₂).length = r₁.length := by
    have h := congrArg (List.idxOf y) heq
    rwa [List.idxOf_append_of_notMem hy1, List.idxOf_cons_self, add_zero,
      List.idxOf_append_of_notMem hy2, List.idxOf_cons_self, add_zero] at h
  have hl3 : l₃ = r₂ ++ [z] ++ r₃ := (List.cons.inj (List.append_inj heq hidx).2).2
  exact ⟨l₁, l₂ ++ [y] ++ r₂, r₃, by rw [h1, hl3]; simp only [List.append_assoc]⟩

private lemma filter_pair_eq_of_count_eq_one {α : Type*} [DecidableEq α] {mid : List α}
    {b c : α} (hbc : b ≠ c) (hb : mid.count b = 1) (hc : mid.count c = 1) :
    (mid.OccursBefore b c ∨ mid.OccursBefore c b) ∧
      ¬ (mid.OccursBefore b c ∧ mid.OccursBefore c b) ∧
      (mid.OccursBefore b c → (mid.filter fun x ↦ decide (x = b ∨ x = c)) = [b, c]) ∧
      (mid.OccursBefore c b → (mid.filter fun x ↦ decide (x = b ∨ x = c)) = [c, b]) := by
  let p : α → Bool := fun x ↦ decide (x = b ∨ x = c)
  have hfilt_nil : ∀ l : List α, b ∉ l → c ∉ l → l.filter p = [] := fun l hbl hcl ↦
    List.filter_eq_nil_iff.2 fun x hx ↦ by
      simp only [p, decide_eq_true_eq, not_or]
      exact ⟨fun h ↦ hbl (h ▸ hx), fun h ↦ hcl (h ▸ hx)⟩
  have hfilt_pair : ∀ x y : α, (x = b ∧ y = c ∨ x = c ∧ y = b) →
      mid.count x = 1 → mid.count y = 1 → mid.OccursBefore x y → mid.filter p = [x, y] := by
    rintro x y hpair hx_cnt hy_cnt ⟨l₁, l₂, l₃, hmid_eq⟩
    have h1 : l₁ ++ x :: (l₂ ++ y :: l₃) = mid := by
      simpa [List.append_assoc] using hmid_eq.symm
    have h2 : (l₁ ++ [x] ++ l₂) ++ y :: l₃ = mid := by
      simpa [List.append_assoc] using hmid_eq.symm
    obtain ⟨hxl1, hxl23⟩ := notMem_of_append_cons_count_eq_one (h1.symm ▸ hx_cnt)
    obtain ⟨hyl12, hyl3⟩ := notMem_of_append_cons_count_eq_one (h2.symm ▸ hy_cnt)
    have hxl2 : x ∉ l₂ := fun hm ↦ hxl23 (List.mem_append_left (y :: l₃) hm)
    have hxl3 : x ∉ l₃ := fun hm ↦ hxl23 (List.mem_append_right l₂ (List.mem_cons_of_mem y hm))
    have hyl1 : y ∉ l₁ := fun hm ↦ hyl12 (List.mem_append_left _ (List.mem_append_left _ hm))
    have hyl2 : y ∉ l₂ := fun hm ↦ hyl12 (List.mem_append_right _ hm)
    have hpx : p x = true := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [p]
    have hpy : p y = true := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [p]
    have hnil_all : ∀ l : List α, x ∉ l → y ∉ l → l.filter p = [] := fun l hxl hyl ↦ by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hfilt_nil l hxl hyl
      · exact hfilt_nil l hyl hxl
    rw [hmid_eq]
    simp only [List.filter_append, List.filter_cons_of_pos hpx, List.filter_cons_of_pos hpy,
      List.filter_nil, hnil_all l₁ hxl1 hyl1, hnil_all l₂ hxl2 hyl2, hnil_all l₃ hxl3 hyl3]
    simp
  have hnot_both : ¬ (mid.OccursBefore b c ∧ mid.OccursBefore c b) := by
    rintro ⟨hbc_ord, hcb_ord⟩
    obtain ⟨u₁, u₂, u₃, hbb⟩ := occursBefore_trans_of_count_eq_one hc hbc_ord hcb_ord
    have hcnt2 : 2 ≤ mid.count b := by
      rw [hbb]
      simp [List.count_append, List.count_cons_self]
      omega
    omega
  obtain ⟨l₁, rest, hmid⟩ :=
    List.mem_iff_append.1 (List.count_pos_iff.1 (by omega : 0 < mid.count b))
  have hc_sum : l₁.count c + rest.count c = 1 := by
    have hcnt : mid.count c = l₁.count c + 0 + rest.count c := by
      rw [hmid]
      simp [List.count_append, List.count_cons, beq_false_of_ne hbc]
    omega
  have hor : mid.OccursBefore b c ∨ mid.OccursBefore c b := by
    rcases Nat.eq_zero_or_pos (l₁.count c) with _ | hcpos
    · obtain ⟨r₁, r₂, hrest⟩ := List.mem_iff_append.1
        (List.count_pos_iff.1 (by omega : 0 < rest.count c))
      exact Or.inl ⟨l₁, r₁, r₂, by rw [hmid, hrest]; simp [List.append_assoc]⟩
    · obtain ⟨r₁, r₂, hl1⟩ := List.mem_iff_append.1 (List.count_pos_iff.1 hcpos)
      exact Or.inr ⟨r₁, r₂, rest, by rw [hmid, hl1]; simp [List.append_assoc]⟩
  exact ⟨hor, hnot_both,
    fun h ↦ hfilt_pair b c (Or.inl ⟨rfl, rfl⟩) hb hc h,
    fun h ↦ hfilt_pair c b (Or.inr ⟨rfl, rfl⟩) hc hb h⟩

private lemma isChain_flatten_replicate_pair {α : Type*} {b c : α} (hbc : b ≠ c)
    (L : List (List α)) (hL : ∀ x ∈ L, x = [b, c]) :
    L.flatten.IsChain (· ≠ ·) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : x = [b, c] := hL x List.mem_cons_self
    have ih' := ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
    subst hx
    rw [List.flatten_cons]
    refine (List.isChain_pair.2 hbc).append ih' fun u hu v hv ↦ ?_
    simp only [List.getLast?_cons, Option.mem_some_iff] at hu
    subst hu
    cases xs with
    | nil => simp at hv
    | cons y ys =>
      have hy : y = [b, c] := hL y (List.mem_cons_of_mem _ List.mem_cons_self)
      subst hy
      simp only [List.flatten_cons, List.cons_append, List.head?_cons, Option.mem_some_iff] at hv
      exact hv ▸ hbc.symm

private lemma all_eq_of_isChain_flatten_pair {α : Type*} {b c : α}
    (L : List (List α)) (hmem : ∀ x ∈ L, x = [b, c] ∨ x = [c, b])
    (hch : L.flatten.IsChain (· ≠ ·)) :
    (∀ x ∈ L, x = [b, c]) ∨ (∀ x ∈ L, x = [c, b]) := by
  induction L using List.twoStepInduction with
  | nil => exact Or.inl fun _ h ↦ absurd h List.not_mem_nil
  | singleton x =>
    rcases hmem x List.mem_cons_self with rfl | rfl
    · exact Or.inl fun y hy ↦ (List.mem_singleton.1 hy) ▸ rfl
    · exact Or.inr fun y hy ↦ (List.mem_singleton.1 hy) ▸ rfl
  | cons_cons x y xs _ ih =>
    have hx := hmem x List.mem_cons_self
    have hy := hmem y (List.mem_cons_of_mem _ List.mem_cons_self)
    have hch_xy : (x ++ y).IsChain (· ≠ ·) :=
      hch.infix ⟨[], xs.flatten, by simp [List.flatten_cons, List.append_assoc]⟩
    have hxy_eq : x = y := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exfalso
        have hcc : ([b, c] ++ [c, b]).IsChain (· ≠ ·) := hch_xy
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hcc
        exact hcc.2.1 rfl
      · exfalso
        have hbb : ([c, b] ++ [b, c]).IsChain (· ≠ ·) := hch_xy
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hbb
        exact hbb.2.1 rfl
      · rfl
    have hch_tail : (y :: xs).flatten.IsChain (· ≠ ·) := by
      rw [List.flatten_cons] at hch ⊢
      exact hch.right_of_append
    rcases ih y (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz)) hch_tail with h1 | h2
    · left
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy_eq.trans (h1 y List.mem_cons_self)
      · exact h1 z hz
    · right
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy_eq.trans (h2 y List.mem_cons_self)
      · exact h2 z hz

end CliqueBlockStructure

end SimpleGraph

namespace List

/-- Mixed transitivity: `CyclicExistsOrder a x y` and `CyclicForallOrder a y z` imply
`CyclicExistsOrder a x z` when `w` is a `k`-uniform representation of `G` and `G.Adj a y`. -/
theorem CyclicExistsOrder.trans_of_cyclicForallOrder {V : Type*} {G : SimpleGraph V}
    {w : List V} {k : ℕ} {a x y z : V} (hw : G.WordRepresents w) (hunif : w.IsKUniform k)
    (hay : G.Adj a y) (hxy : w.CyclicExistsOrder a x y)
    (hyz : w.CyclicForallOrder a y z) : w.CyclicExistsOrder a x z := by
  classical
  obtain ⟨mid, hmid, hxy_mid⟩ := hxy
  exact ⟨mid, hmid, SimpleGraph.occursBefore_trans_of_count_eq_one
    (SimpleGraph.count_eq_one_of_betweenConsecutive_of_adj hw hunif hay hmid)
    hxy_mid (hyz.2 mid hmid)⟩

/-- Mixed transitivity: `CyclicForallOrder a x y` and `CyclicExistsOrder a y z` imply
`CyclicExistsOrder a x z` when `w` is a `k`-uniform representation of `G` and `G.Adj a y`. -/
theorem CyclicForallOrder.trans_cyclicExistsOrder {V : Type*} {G : SimpleGraph V}
    {w : List V} {k : ℕ} {a x y z : V} (hw : G.WordRepresents w) (hunif : w.IsKUniform k)
    (hay : G.Adj a y) (hxy : w.CyclicForallOrder a x y)
    (hyz : w.CyclicExistsOrder a y z) : w.CyclicExistsOrder a x z := by
  classical
  obtain ⟨mid, hmid, hyz_mid⟩ := hyz
  exact ⟨mid, hmid, SimpleGraph.occursBefore_trans_of_count_eq_one
    (SimpleGraph.count_eq_one_of_betweenConsecutive_of_adj hw hunif hay hmid)
    (hxy.2 mid hmid) hyz_mid⟩

end List

namespace SimpleGraph

section CliqueTrichotomyAndChain

private lemma blocks_of_uniform {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {w : List V} {k : ℕ} (hw : G.WordRepresents w) (hunif : w.IsKUniform k) (hk : 1 ≤ k)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc_ne : b ≠ c) :
    let p : V → Bool := fun x ↦ decide (x = b ∨ x = c)
    ∃ (w' : List V) (blocks : List (List V)),
      blocks ≠ [] ∧ G.WordRepresents w' ∧ w'.IsKUniform k ∧
      w'.filter p = (blocks.map fun m ↦ m.filter p).flatten ∧
      (∀ mid : List V, w.BetweenConsecutive a mid ↔ mid ∈ blocks) ∧
      ∀ m ∈ blocks,
        (m.OccursBefore b c ∨ m.OccursBefore c b) ∧
        ¬ (m.OccursBefore b c ∧ m.OccursBefore c b) ∧
        (m.OccursBefore b c → m.filter p = [b, c]) ∧
        (m.OccursBefore c b → m.filter p = [c, b]) := by
  intro p
  have ha_w : a ∈ w := List.count_pos_iff.1 (by rw [List.isKUniform_iff_count.1 hunif a]; omega)
  let w' := w.rotate (w.idxOf a)
  have hw'_ne : w' ≠ [] := fun hnil ↦ List.not_mem_nil ((List.rotate_eq_nil_iff.1 hnil) ▸ ha_w)
  have hw'_head : w'.head hw'_ne = a := by
    have h0 : 0 < w'.length := List.length_pos_of_ne_nil hw'_ne
    rw [List.head_eq_getElem]
    simp [w', Nat.mod_eq_of_lt (List.idxOf_lt_length_of_mem ha_w)]
  rcases hw'_cons : w' with _ | ⟨y, w'_tail⟩
  · exact absurd hw'_cons hw'_ne
  · have hy_eq : y = a := by
      have h := hw'_head
      simp only [hw'_cons, List.head_cons] at h
      exact h
    subst hy_eq
    have hw'_rep : G.WordRepresents (y :: w'_tail) :=
      hw'_cons ▸ (wordRepresents_rotate_iff_of_isKUniform G hunif (w.idxOf y)).2 hw
    have hw'_unif : (y :: w'_tail).IsKUniform k :=
      hw'_cons ▸ (List.isKUniform_rotate_iff k (w.idxOf y) w).2 hunif
    have hmid_iff : ∀ mid : List V, w.BetweenConsecutive y mid ↔ mid ∈ splitAtHead y w'_tail :=
      fun mid ↦ by
        rw [← List.betweenConsecutive_rotate_iff w (w.idxOf y) y mid]
        change w'.BetweenConsecutive y mid ↔ _
        rw [hw'_cons]
        exact betweenConsecutive_cons_iff y w'_tail mid
    refine ⟨y :: w'_tail, splitAtHead y w'_tail, splitAtHead_ne_nil y w'_tail, hw'_rep, hw'_unif,
      ?_, hmid_iff, fun m hm ↦ filter_pair_eq_of_count_eq_one hbc_ne
        (count_eq_one_of_betweenConsecutive_of_adj hw hunif hab ((hmid_iff m).2 hm))
        (count_eq_one_of_betweenConsecutive_of_adj hw hunif hac ((hmid_iff m).2 hm))⟩
    conv_lhs => rw [← flatten_splitAtHead y w'_tail]
    rw [List.filter_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun m _ ↦ ?_
    simp [p, hab.ne, hac.ne]

/-- Non-adjacency trichotomy: if `a` is adjacent to distinct non-adjacent vertices `b` and `c` in
a graph represented by a `k`-uniform word `w` (`1 ≤ k`), then both `w.CyclicExistsOrder a b c` and
`w.CyclicExistsOrder a c b` hold. -/
theorem cyclicExistsOrder_of_not_adj {V : Type*} {G : SimpleGraph V} {w : List V} {k : ℕ}
    (hw : G.WordRepresents w) (hunif : w.IsKUniform k) (hk : 1 ≤ k) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc_ne : b ≠ c) (hbc : ¬ G.Adj b c) :
    w.CyclicExistsOrder a b c ∧ w.CyclicExistsOrder a c b := by
  classical
  obtain ⟨w', blocks, _, hw'_rep, _, hfilt_w', hmid_iff, hm_prop⟩ :=
    blocks_of_uniform hw hunif hk hab hac hbc_ne
  let p : V → Bool := fun x ↦ decide (x = b ∨ x = c)
  have hnot_alt : ¬ w'.AlternatesIn b c := (hw'_rep.2 b c hbc_ne).not.1 hbc
  have hnot_ch : ¬ (w'.filter p).IsChain (· ≠ ·) := by
    rw [List.alternatesIn_iff_filter] at hnot_alt
    intro hch
    apply hnot_alt
    refine ⟨?_, hch⟩
    have hb_mem : b ∈ w'.filter p := List.mem_filter.2 ⟨hw'_rep.1 b, by simp [p]⟩
    have hc_mem : c ∈ w'.filter p := List.mem_filter.2 ⟨hw'_rep.1 c, by simp [p]⟩
    rcases hf : w'.filter p with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · rw [hf] at hb_mem; simp at hb_mem
    · rw [hf] at hb_mem hc_mem
      simp only [List.mem_singleton] at hb_mem hc_mem
      exact absurd (hb_mem.trans hc_mem.symm) hbc_ne
    · simp
  refine ⟨?_, ?_⟩
  · by_contra hno
    rw [List.cyclicExistsOrder_iff] at hno
    push Not at hno
    have hall_cb : ∀ x ∈ blocks.map (fun m ↦ m.filter p), x = [c, b] := by
      rintro x hx
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      exact (hm_prop m hm).2.2.2 ((hm_prop m hm).1.resolve_left (hno m ((hmid_iff m).2 hm)))
    exact hnot_ch (hfilt_w' ▸ isChain_flatten_replicate_pair hbc_ne.symm _ hall_cb)
  · by_contra hno
    rw [List.cyclicExistsOrder_iff] at hno
    push Not at hno
    have hall_bc : ∀ x ∈ blocks.map (fun m ↦ m.filter p), x = [b, c] := by
      rintro x hx
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      exact (hm_prop m hm).2.2.1 ((hm_prop m hm).1.resolve_right (hno m ((hmid_iff m).2 hm)))
    exact hnot_ch (hfilt_w' ▸ isChain_flatten_replicate_pair hbc_ne _ hall_bc)

/-- Adjacency trichotomy: if `{a, b, c}` forms a triangle in a graph represented by a `k`-uniform
word `w` (`1 ≤ k`), then `Xor (w.CyclicForallOrder a b c) (w.CyclicForallOrder a c b)`. -/
theorem xor_cyclicForallOrder_of_adj {V : Type*} {G : SimpleGraph V} {w : List V} {k : ℕ}
    (hw : G.WordRepresents w) (hunif : w.IsKUniform k) (hk : 1 ≤ k) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    Xor (w.CyclicForallOrder a b c) (w.CyclicForallOrder a c b) := by
  classical
  have hbc_ne : b ≠ c := hbc.ne
  obtain ⟨w', blocks, hblocks_ne, hw'_rep, _, hfilt_w', hmid_iff, hm_prop⟩ :=
    blocks_of_uniform hw hunif hk hab hac hbc_ne
  let p : V → Bool := fun x ↦ decide (x = b ∨ x = c)
  have halt : w'.AlternatesIn b c := (hw'_rep.2 b c hbc_ne).1 hbc
  rw [List.alternatesIn_iff_filter] at halt
  have hch : (w'.filter p).IsChain (· ≠ ·) := halt.2
  rw [hfilt_w'] at hch
  have hL_mem : ∀ x ∈ blocks.map (fun m ↦ m.filter p), x = [b, c] ∨ x = [c, b] := by
    rintro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    rcases (hm_prop m hm).1 with h1 | h2
    · exact Or.inl ((hm_prop m hm).2.2.1 h1)
    · exact Or.inr ((hm_prop m hm).2.2.2 h2)
  obtain ⟨mid₀, hmid₀_mem⟩ := List.exists_mem_of_ne_nil blocks hblocks_ne
  have hmid₀ : w.BetweenConsecutive a mid₀ := (hmid_iff mid₀).2 hmid₀_mem
  rcases all_eq_of_isChain_flatten_pair _ hL_mem hch with hall_bc | hall_cb
  · left
    have hforall_bc : w.CyclicForallOrder a b c := by
      refine ⟨⟨mid₀, hmid₀⟩, fun mid hmid ↦ ?_⟩
      have hm : mid ∈ blocks := (hmid_iff mid).1 hmid
      have hfilt_m := hall_bc (mid.filter p) (List.mem_map.2 ⟨mid, hm, rfl⟩)
      rcases (hm_prop mid hm).1 with h1 | h2
      · exact h1
      · rw [(hm_prop mid hm).2.2.2 h2] at hfilt_m
        exact absurd (List.cons.inj hfilt_m).1 hbc_ne.symm
    exact ⟨hforall_bc, fun hcb ↦ (hm_prop mid₀ hmid₀_mem).2.1
      ⟨hforall_bc.2 mid₀ hmid₀, hcb.2 mid₀ hmid₀⟩⟩
  · right
    have hforall_cb : w.CyclicForallOrder a c b := by
      refine ⟨⟨mid₀, hmid₀⟩, fun mid hmid ↦ ?_⟩
      have hm : mid ∈ blocks := (hmid_iff mid).1 hmid
      have hfilt_m := hall_cb (mid.filter p) (List.mem_map.2 ⟨mid, hm, rfl⟩)
      rcases (hm_prop mid hm).1 with h1 | h2
      · rw [(hm_prop mid hm).2.2.1 h1] at hfilt_m
        exact absurd (List.cons.inj hfilt_m).1 hbc_ne
      · exact h2
    exact ⟨hforall_cb, fun hbc_f ↦ (hm_prop mid₀ hmid₀_mem).2.1
      ⟨hbc_f.2 mid₀ hmid₀, hforall_cb.2 mid₀ hmid₀⟩⟩

/-- In a `k`-uniform word representation of `G`, if `a` is adjacent to `b`, no cyclic
consecutive-`a` interval contains `b` twice. -/
theorem not_cyclicExistsOrder_self {V : Type*} {G : SimpleGraph V} {w : List V} {k : ℕ}
    (hw : G.WordRepresents w) (hunif : w.IsKUniform k) {a b : V} (hab : G.Adj a b) :
    ¬ w.CyclicExistsOrder a b b := by
  classical
  rintro ⟨mid, hmid, l₁, l₂, l₃, hmid_eq⟩
  have hcnt2 : 2 ≤ mid.count b := by
    rw [hmid_eq]
    simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]
    omega
  rw [List.betweenConsecutive_iff] at hmid
  rcases hmid with ⟨hcnt_a, r, hr⟩ | ⟨_, r, rest, hr, ha_not⟩
  · have hrot_a : (w.rotate r).count a = 1 :=
      ((List.rotate_perm w r).count_eq (a := a)).trans hcnt_a
    have hrot_u : (w.rotate r).IsKUniform k := (List.isKUniform_rotate_iff k r w).2 hunif
    rw [List.isKUniform_iff_count] at hrot_u
    have hk1 : k = 1 := (hrot_u a).symm.trans hrot_a
    have hrot_b : (w.rotate r).count b = 1 := (hrot_u b).trans hk1
    rw [hr, List.singleton_append, List.count_cons] at hrot_b
    omega
  · have hw_rot : G.WordRepresents (w.rotate r) :=
      (wordRepresents_rotate_iff_of_isKUniform G hunif r).2 hw
    have halt : (w.rotate r).AlternatesIn a b := (hw_rot.2 a b hab.ne).1 hab
    rw [hr, List.alternatesIn_iff_filter] at halt
    let p : V → Bool := fun x ↦ decide (x = a ∨ x = b)
    have hpa : p a = true := by simp [p]
    have hpb : p b = true := by simp [p]
    have hfilt_rot : ([a] ++ mid ++ [a] ++ rest).filter p =
        [a] ++ mid.filter p ++ ([a] ++ rest.filter p) := by
      simp [List.filter_append, hpa, List.append_assoc]
    have hch_mid : (mid.filter p).IsChain (· ≠ ·) :=
      halt.2.infix ⟨[a], [a] ++ rest.filter p, hfilt_rot.symm⟩
    have hfilt_mid : mid.filter p = l₁.filter p ++ [b] ++ l₂.filter p ++ [b] ++ l₃.filter p := by
      rw [hmid_eq]
      simp [List.filter_append, hpb, List.append_assoc]
    have hmem_b : ∀ x ∈ l₂.filter p, x = b := by
      intro x hx
      rcases (by simpa [p] using (List.mem_filter.1 hx).2 : x = a ∨ x = b) with rfl | rfl
      · exact absurd (hmid_eq ▸ by simp [(List.mem_filter.1 hx).1] : x ∈ mid) ha_not
      · rfl
    have hch_sub : ([b] ++ l₂.filter p ++ [b]).IsChain (· ≠ ·) :=
      hch_mid.infix ⟨l₁.filter p, l₃.filter p, by rw [hfilt_mid]; simp [List.append_assoc]⟩
    cases hl₂ : l₂.filter p with
    | nil => rw [hl₂] at hch_sub; exact hch_sub.rel rfl
    | cons y ys =>
      have hy : y = b := hmem_b y (hl₂ ▸ List.mem_cons_self)
      rw [hl₂, hy] at hch_sub
      exact hch_sub.rel rfl

/-- Universal cyclic order `CyclicForallOrder a b c` contradicts `CyclicExistsOrder a c b` in any
`k`-uniform word representation where `a` is adjacent to `b` and `c`. -/
theorem not_cyclicExistsOrder_of_cyclicForallOrder {V : Type*} {G : SimpleGraph V}
    {w : List V} {k : ℕ} (hw : G.WordRepresents w) (hunif : w.IsKUniform k)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hforall : w.CyclicForallOrder a b c) (hex : w.CyclicExistsOrder a c b) : False :=
  not_cyclicExistsOrder_self hw hunif hab
    (hforall.trans_cyclicExistsOrder hw hunif hac hex)

private lemma split_first_mem {α : Type*} {l : List α} {x : α} (hx : x ∈ l) :
    ∃ q₁ q₂ : List α, l = q₁ ++ [x] ++ q₂ ∧ x ∉ q₁ := by
  classical
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy; exact ⟨[], ys, rfl, List.not_mem_nil⟩
    · obtain ⟨q₁, q₂, rfl, hnot⟩ := ih ((List.mem_cons.1 hx).resolve_left (Ne.symm hxy))
      exact ⟨y :: q₁, q₂, by simp [List.append_assoc],
        fun hm ↦ (List.mem_cons.1 hm).elim (fun h ↦ hxy h.symm) hnot⟩

private lemma occursBefore_append_right {α : Type*} {u : List α} (v : List α) {y z : α}
    (h : u.OccursBefore y z) : (u ++ v).OccursBefore y z := by
  obtain ⟨p₁, p₂, p₃, rfl⟩ := h
  exact ⟨p₁, p₂, p₃ ++ v, by simp [List.append_assoc]⟩

private lemma one_le_of_wordRepresents {V : Type*} {G : SimpleGraph V}
    {w : List V} {k : ℕ} (hw : G.WordRepresents w) (hunif : w.IsKUniform k)
    (a : V) : 1 ≤ k := by
  classical
  have hpos : 0 < w.count a := List.count_pos_iff.2 (hw.1 a)
  rw [List.isKUniform_iff_count.1 hunif a] at hpos
  omega

private lemma cyclicExistsOrder_shift_after_first {V : Type*} {G : SimpleGraph V}
    {w : List V} {k : ℕ} (hw : G.WordRepresents w) (hunif : w.IsKUniform k)
    {a x y z : V} (hax : G.Adj a x) {mid l₁ restMid : List V}
    (hmid : w.BetweenConsecutive a mid) (hmid_eq : mid = l₁ ++ [x] ++ restMid)
    (hyz : (restMid ++ [a]).OccursBefore y z) :
    w.CyclicExistsOrder x y z := by
  classical
  have hcnt_x : mid.count x = 1 :=
    count_eq_one_of_betweenConsecutive_of_adj hw hunif hax hmid
  have hx_not_restMid : x ∉ restMid := by
    rw [hmid_eq] at hcnt_x
    simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte] at hcnt_x
    exact List.count_eq_zero.1 (by omega)
  rw [List.betweenConsecutive_iff] at hmid
  rcases hmid with ⟨hcnt_a, r, hr⟩ | ⟨hcnt_a, r, rest, hr, _⟩
  · have hrot_u : (w.rotate r).IsKUniform k := (List.isKUniform_rotate_iff k r w).2 hunif
    rw [List.isKUniform_iff_count] at hrot_u
    have hk1 : k = 1 := (hrot_u a).symm.trans
      (((List.rotate_perm w r).count_eq (a := a)).trans hcnt_a)
    have hwx1 : w.count x = 1 := (List.isKUniform_iff_count.1 hunif x).trans hk1
    let w₁ := (w.rotate r).rotate (1 + l₁.length)
    have hw₁_eq : w₁ = [x] ++ (restMid ++ [a] ++ l₁) := by
      have hr' : w.rotate r = ([a] ++ l₁) ++ ([x] ++ restMid) := by
        rw [hr, hmid_eq]
        simp [List.append_assoc]
      have hlen : ([a] ++ l₁).length = 1 + l₁.length := by simp [Nat.add_comm]
      dsimp [w₁]
      rw [hr', ← hlen, List.rotate_append_length_eq]
      simp [List.append_assoc]
    have hwx1' : w₁.count x = 1 := by
      have h1 : w₁.count x = (w.rotate r).count x := (List.rotate_perm _ _).count_eq (a := x)
      have h2 : (w.rotate r).count x = w.count x := (List.rotate_perm _ _).count_eq (a := x)
      omega
    rw [← List.cyclicExistsOrder_rotate_iff w r, ← List.cyclicExistsOrder_rotate_iff _ (1 + _)]
    refine ⟨restMid ++ [a] ++ l₁, (List.betweenConsecutive_iff _ _ _).2 (.inl ⟨hwx1', 0, ?_⟩),
      occursBefore_append_right l₁ hyz⟩
    rw [List.rotate_zero]
    exact hw₁_eq
  · let w₁ := (w.rotate r).rotate (1 + l₁.length)
    have hw₁_eq : w₁ = [x] ++ ((restMid ++ [a]) ++ (rest ++ [a] ++ l₁)) := by
      have hr' : w.rotate r = ([a] ++ l₁) ++ ([x] ++ (restMid ++ [a] ++ rest)) := by
        rw [hr, hmid_eq]
        simp [List.append_assoc]
      have hlen : ([a] ++ l₁).length = 1 + l₁.length := by simp [Nat.add_comm]
      dsimp [w₁]
      rw [hr', ← hlen, List.rotate_append_length_eq]
      simp [List.append_assoc]
    have hwx2 : 2 ≤ w₁.count x := by
      have h1 : w₁.count x = (w.rotate r).count x := (List.rotate_perm _ _).count_eq (a := x)
      have h2 : (w.rotate r).count x = w.count x := (List.rotate_perm _ _).count_eq (a := x)
      have h3 : w.count x = w.count a := by
        rw [List.isKUniform_iff_count.1 hunif x, List.isKUniform_iff_count.1 hunif a]
      omega
    have hx_rem : x ∈ (restMid ++ [a]) ++ (rest ++ [a] ++ l₁) := by
      rw [hw₁_eq, List.singleton_append, List.count_cons_self] at hwx2
      exact List.count_pos_iff.1 (by omega)
    obtain ⟨q₁, q₂, hq_eq, hx_not_q1⟩ := split_first_mem hx_rem
    have hx_not_ra : x ∉ restMid ++ [a] := by simp [hx_not_restMid, hax.ne.symm]
    rw [← List.cyclicExistsOrder_rotate_iff w r, ← List.cyclicExistsOrder_rotate_iff _ (1 + _)]
    refine ⟨q₁, (List.betweenConsecutive_iff _ _ _).2 (.inr ⟨hwx2, 0, q₂, ?_, hx_not_q1⟩), ?_⟩
    · rw [List.rotate_zero]
      exact hw₁_eq.trans (by rw [hq_eq]; simp [List.append_assoc])
    · have hq_eq' : (restMid ++ [a]) ++ (rest ++ [a] ++ l₁) = q₁ ++ ([x] ++ q₂) := by
        simpa [List.append_assoc] using hq_eq
      rcases List.append_eq_append_iff.1 hq_eq' with ⟨s, hq1_eq, -⟩ | ⟨s, hra_eq, hs_eq⟩
      · rw [hq1_eq]; exact occursBefore_append_right s hyz
      · cases s with
        | nil => rw [List.append_nil] at hra_eq; exact hra_eq ▸ hyz
        | cons s₀ s' =>
          simp only [List.cons_append, List.cons.injEq] at hs_eq
          exact absurd (hra_eq ▸ by simp [hs_eq.1] : x ∈ restMid ++ [a]) hx_not_ra

/-- Cyclic rotation of universal cyclic order around a triangle `{a, b, c}`. -/
theorem cyclicForallOrder_rotate_triangle {V : Type*} {G : SimpleGraph V}
    {w : List V} {k : ℕ} (hw : G.WordRepresents w) (hunif : w.IsKUniform k)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (habc : w.CyclicForallOrder a b c) :
    w.CyclicForallOrder b c a := by
  have hk : 1 ≤ k := one_le_of_wordRepresents hw hunif a
  obtain ⟨⟨mid, hmid⟩, hall⟩ := habc
  obtain ⟨l₁, l₂, l₃, hmid_eq⟩ := hall mid hmid
  have hmid_eq' : mid = l₁ ++ [b] ++ (l₂ ++ [c] ++ l₃) := by
    simpa [List.append_assoc] using hmid_eq
  have hex : w.CyclicExistsOrder b c a :=
    cyclicExistsOrder_shift_after_first hw hunif hab hmid hmid_eq'
      ⟨l₂, l₃, [], by simp [List.append_assoc]⟩
  rcases xor_cyclicForallOrder_of_adj hw hunif hk hbc hab.symm hac.symm with
    ⟨hbca, -⟩ | ⟨hbac, -⟩
  · exact hbca
  · exact (not_cyclicExistsOrder_of_cyclicForallOrder hw hunif hab.symm hbc hbac hex).elim

/-- Propagation of universal cyclic order along a 4-clique `{a, x, y, z}`. -/
theorem cyclicForallOrder_of_clique_four {V : Type*} {G : SimpleGraph V}
    {w : List V} {k : ℕ} (hw : G.WordRepresents w) (hunif : w.IsKUniform k)
    {a x y z : V} (hax : G.Adj a x) (hay : G.Adj a y)
    (hxy_adj : G.Adj x y) (hxz_adj : G.Adj x z) (hyz_adj : G.Adj y z)
    (hxy : w.CyclicForallOrder a x y) (hyz : w.CyclicForallOrder a y z) :
    w.CyclicForallOrder x y z := by
  classical
  have hk : 1 ≤ k := one_le_of_wordRepresents hw hunif a
  obtain ⟨⟨mid, hmid⟩, hxy_all⟩ := hxy
  have hcnt_y : mid.count y = 1 := count_eq_one_of_betweenConsecutive_of_adj hw hunif hay hmid
  obtain ⟨l₁, l₂, l₃, hl⟩ := hxy_all mid hmid
  obtain ⟨r₁, r₂, r₃, hr⟩ := hyz.2 mid hmid
  have hl' : (l₁ ++ [x] ++ l₂) ++ (y :: l₃) = mid := by simpa [List.append_assoc] using hl.symm
  have hr' : r₁ ++ (y :: (r₂ ++ [z] ++ r₃)) = mid := by simpa [List.append_assoc] using hr.symm
  have hy_not_l : y ∉ l₁ ++ [x] ++ l₂ := by
    have hc := hcnt_y
    rw [← hl', List.count_append, List.count_cons_self] at hc
    exact List.count_eq_zero.1 (by omega)
  have hy_not_r : y ∉ r₁ := by
    have hc := hcnt_y
    rw [← hr', List.count_append, List.count_cons_self] at hc
    exact List.count_eq_zero.1 (by omega)
  have hlen_eq : (l₁ ++ [x] ++ l₂).length = r₁.length := by
    have hidx := congrArg (List.idxOf y) (hl'.trans hr'.symm)
    rwa [List.idxOf_append_of_notMem hy_not_l, List.idxOf_cons_self, add_zero,
      List.idxOf_append_of_notMem hy_not_r, List.idxOf_cons_self, add_zero] at hidx
  have hl₃ : l₃ = r₂ ++ [z] ++ r₃ :=
    (List.cons.inj (List.append_inj (hl'.trans hr'.symm) hlen_eq).2).2
  have hmid_eq : mid = l₁ ++ [x] ++ (l₂ ++ [y] ++ r₂ ++ [z] ++ r₃) := by
    rw [hl, hl₃]
    simp [List.append_assoc]
  have hex : w.CyclicExistsOrder x y z :=
    cyclicExistsOrder_shift_after_first hw hunif hax hmid hmid_eq
      ⟨l₂, r₂, r₃ ++ [a], by simp [List.append_assoc]⟩
  rcases xor_cyclicForallOrder_of_adj hw hunif hk hxy_adj hxz_adj hyz_adj with
    ⟨hxyz, -⟩ | ⟨hxzy, -⟩
  · exact hxyz
  · exact (not_cyclicExistsOrder_of_cyclicForallOrder hw hunif hxz_adj hxy_adj hxzy hex).elim

/-- Clique block structure: for any finite clique `s` containing `a₀` in a graph represented by a
`k`-uniform word `w` (`1 ≤ k`), there exists a duplicate-free list `u` of the vertices of `s`
starting with `a₀` whose tail is pairwise ordered by `w.CyclicForallOrder a₀`, and such that `u`
is ordered by first-occurrence index `w.idxOf` whenever `w` starts with `a₀`. -/
theorem exists_cyclicForallOrder_chain_of_clique {V : Type*} {G : SimpleGraph V}
    {s : Finset V} (hs : G.IsClique (s : Set V)) {a₀ : V} (ha₀ : a₀ ∈ s)
    {w : List V} {k : ℕ} (hw : G.WordRepresents w) (hunif : w.IsKUniform k) (hk : 1 ≤ k) :
    ∃ u : List V, u.Nodup ∧ (∀ v : V, v ∈ u ↔ v ∈ s) ∧ u.head? = some a₀ ∧
      u.tail.Pairwise (w.CyclicForallOrder a₀ · ·) ∧
      (w.head? = some a₀ → by classical exact u.Pairwise fun x y ↦ w.idxOf x < w.idxOf y) := by
  classical
  let t : Finset V := s.erase a₀
  let T := {x : V // x ∈ t}
  let rT : T → T → Prop := fun x y ↦ x = y ∨ w.CyclicForallOrder a₀ x.val y.val
  have htot : Std.Total rT := ⟨fun x y ↦ by
    by_cases hxy : x = y
    · exact Or.inl (Or.inl hxy)
    · have hx_ne : x.val ≠ a₀ := (Finset.mem_erase.1 x.property).1
      have hy_ne : y.val ≠ a₀ := (Finset.mem_erase.1 y.property).1
      have hx_s : x.val ∈ s := (Finset.mem_erase.1 x.property).2
      have hy_s : y.val ∈ s := (Finset.mem_erase.1 y.property).2
      rcases xor_cyclicForallOrder_of_adj hw hunif hk (hs ha₀ hx_s hx_ne.symm)
        (hs ha₀ hy_s hy_ne.symm) (hs hx_s hy_s (fun h ↦ hxy (Subtype.ext h))) with
        ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h2)⟩
  have htrans : IsTrans T rT := ⟨fun x y z hxy hyz ↦ by
    rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr (hxy ▸ hyz)
    · exact Or.inr (hyz ▸ hxy)
    · right
      have hy_ne : y.val ≠ a₀ := (Finset.mem_erase.1 y.property).1
      have hy_s : y.val ∈ s := (Finset.mem_erase.1 y.property).2
      exact ⟨hxy.1, fun mid hmid ↦ occursBefore_trans_of_count_eq_one
        (count_eq_one_of_betweenConsecutive_of_adj hw hunif (hs ha₀ hy_s hy_ne.symm) hmid)
        (hxy.2 mid hmid) (hyz.2 mid hmid)⟩⟩
  let sortedT : List T := t.attach.toList.insertionSort rT
  let u_tail : List V := sortedT.map Subtype.val
  have hsortedT_nodup : sortedT.Nodup :=
    (List.perm_insertionSort rT t.attach.toList).nodup_iff.2 (Finset.nodup_toList t.attach)
  have hu_tail_nodup : u_tail.Nodup := hsortedT_nodup.map Subtype.val_injective
  have hu_tail_mem : ∀ v : V, v ∈ u_tail ↔ v ∈ t := fun v ↦ by simp [u_tail, sortedT]
  have ha₀_not_tail : a₀ ∉ u_tail := fun hm ↦ (Finset.mem_erase.1 ((hu_tail_mem a₀).1 hm)).1 rfl
  have hu_tail_pair : u_tail.Pairwise (w.CyclicForallOrder a₀ · ·) := by
    have hpT : sortedT.Pairwise rT := List.pairwise_insertionSort rT t.attach.toList
    have hpV : u_tail.Pairwise fun x y ↦ x = y ∨ w.CyclicForallOrder a₀ x y := by
      rw [List.pairwise_map]
      exact hpT.imp fun h ↦ h.imp (congrArg Subtype.val) id
    exact (hu_tail_nodup.and hpV).imp fun ⟨hne, hrel⟩ ↦ hrel.resolve_left hne
  refine ⟨a₀ :: u_tail, List.nodup_cons.2 ⟨ha₀_not_tail, hu_tail_nodup⟩, fun v ↦ ?_, rfl,
    hu_tail_pair, fun hw_head ↦ ?_⟩
  · rw [List.mem_cons, hu_tail_mem]
    exact Finset.mem_insert.symm.trans (by rw [Finset.insert_erase ha₀])
  · obtain ⟨w_rest, hw_eq⟩ := List.head?_eq_some_iff.1 hw_head
    obtain ⟨mid₁, bs, hblocks⟩ := List.exists_cons_of_ne_nil (splitAtHead_ne_nil a₀ w_rest)
    have hflat : w = (a₀ :: mid₁) ++ (bs.map (a₀ :: ·)).flatten := by
      have h := flatten_splitAtHead a₀ w_rest
      rw [hblocks, List.map_cons, List.flatten_cons] at h
      exact hw_eq.trans h.symm
    have hmid₁ : w.BetweenConsecutive a₀ mid₁ := by
      rw [hw_eq, betweenConsecutive_cons_iff, hblocks]
      exact List.mem_cons_self
    have hidx_eq : ∀ v ∈ u_tail, w.idxOf v = 1 + mid₁.idxOf v := fun v hv ↦ by
      have hvt : v ∈ t := (hu_tail_mem v).1 hv
      have hv_ne : v ≠ a₀ := (Finset.mem_erase.1 hvt).1
      have hv_s : v ∈ s := (Finset.mem_erase.1 hvt).2
      have hcnt : mid₁.count v = 1 :=
        count_eq_one_of_betweenConsecutive_of_adj hw hunif (hs ha₀ hv_s hv_ne.symm) hmid₁
      have hv_head : v ∈ a₀ :: mid₁ := List.mem_cons_of_mem _ (List.count_pos_iff.1 (by omega))
      rw [hflat, List.idxOf_append_of_mem hv_head, List.idxOf_cons_ne _ hv_ne.symm, Nat.add_comm]
    rw [List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, hu_tail_pair.imp_of_mem fun {x y} hx hy hxy ↦ ?_⟩
    · rw [hw_eq, List.idxOf_cons_self, ← hw_eq, hidx_eq y hy]
      omega
    · have hxt : x ∈ t := (hu_tail_mem x).1 hx
      have hyt : y ∈ t := (hu_tail_mem y).1 hy
      have hx_ne : x ≠ a₀ := (Finset.mem_erase.1 hxt).1
      have hy_ne : y ≠ a₀ := (Finset.mem_erase.1 hyt).1
      have hx_s : x ∈ s := (Finset.mem_erase.1 hxt).2
      have hy_s : y ∈ s := (Finset.mem_erase.1 hyt).2
      have hcnt_x : mid₁.count x = 1 :=
        count_eq_one_of_betweenConsecutive_of_adj hw hunif (hs ha₀ hx_s hx_ne.symm) hmid₁
      have hcnt_y : mid₁.count y = 1 :=
        count_eq_one_of_betweenConsecutive_of_adj hw hunif (hs ha₀ hy_s hy_ne.symm) hmid₁
      obtain ⟨l₁, l₂, l₃, hmid₁_eq⟩ := hxy.2 mid₁ hmid₁
      have hmid₁_x : l₁ ++ x :: (l₂ ++ y :: l₃) = mid₁ := by
        simpa [List.append_assoc] using hmid₁_eq.symm
      have hmid₁_y : (l₁ ++ [x] ++ l₂) ++ y :: l₃ = mid₁ := by
        simpa [List.append_assoc] using hmid₁_eq.symm
      have hx_l1 : x ∉ l₁ := (notMem_of_append_cons_count_eq_one (hmid₁_x.symm ▸ hcnt_x)).1
      have hy_l12 : y ∉ l₁ ++ [x] ++ l₂ :=
        (notMem_of_append_cons_count_eq_one (hmid₁_y.symm ▸ hcnt_y)).1
      have hidx_x : mid₁.idxOf x = l₁.length := by
        have h := congrArg (List.idxOf x) hmid₁_eq
        simpa [List.append_assoc, List.idxOf_append_of_notMem hx_l1, List.idxOf_cons_self] using h
      have hidx_y : mid₁.idxOf y = l₁.length + 1 + l₂.length := by
        have h := congrArg (List.idxOf y) hmid₁_y.symm
        rw [List.idxOf_append_of_notMem hy_l12, List.idxOf_cons_self, add_zero] at h
        simp only [List.length_append, List.length_singleton] at h
        exact h
      rw [hidx_eq x hx, hidx_eq y hy, hidx_x, hidx_y]
      omega

end CliqueTrichotomyAndChain

end SimpleGraph
