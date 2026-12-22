module

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Word-Level Pinnacle Sets and Generic Admissible Pinnacle Sets

Word-level pinnacle sets on linearly ordered lists, canonical interleaving witnesses, the
necessity inequality for duplicate-free words, and the Davis–Nelson–Petersen–Tenner
characterization and order-embedding transport of admissible pinnacle sets on arbitrary finite
linear orders.

## Main declarations

- `PaperLib.List.pinnacleSet`, `PaperLib.List.pinnacleSet_def`,
  `PaperLib.List.mem_pinnacleSet_iff`, `PaperLib.List.mem_pinnacleSet_iff_of_nodup`,
  `PaperLib.List.pinnacleSet_nil`, `PaperLib.List.pinnacleSet_singleton`,
  `PaperLib.List.pinnacleSet_reverse`, `PaperLib.List.pinnacleSet_subset_toFinset`,
  `PaperLib.List.pinnacleSet_eq_empty_of_pairwise_lt`: word-level pinnacle sets and basic
  properties.
- `PaperLib.List.isPeakAt_map`, `PaperLib.List.peakWord_map`, `PaperLib.List.pinnacleSet_map`:
  order-embedding invariance on words.
- `PaperLib.List.interleavePrefix`, `PaperLib.List.length_interleavePrefix`,
  `PaperLib.List.perm_interleavePrefix`, `PaperLib.List.nodup_interleavePrefix`,
  `PaperLib.List.toFinset_interleavePrefix`, `PaperLib.List.isPeakAt_interleavePrefix_iff`,
  `PaperLib.List.pinnacleSet_interleavePrefix`: canonical interleaving witness construction and
  exact pinnacle set evaluation.
- `PaperLib.List.two_mul_card_pinnacleSet_filter_add_one_le`: prefix cardinality lower bound for
  any duplicate-free word.
- `PaperLib.Finset.orderWord`, `PaperLib.Finset.orderWord_def`, `PaperLib.Finset.nodup_orderWord`,
  `PaperLib.Finset.toFinset_orderWord`, `PaperLib.Finset.orderWord_injective`,
  `PaperLib.Finset.exists_orderWord_eq_of_nodup`, `PaperLib.Finset.orderWord_peakWord`,
  `PaperLib.Finset.pinnacleSet_orderWord`: permutation-to-word realization on arbitrary finite
  linear orders.
- `PaperLib.Finset.aps`, `PaperLib.Finset.aps_def`, `PaperLib.Finset.mem_aps_iff_exists_perm`,
  `PaperLib.Finset.mem_aps_iff_exists_list`, `PaperLib.Finset.mem_aps_iff`,
  `PaperLib.Finset.empty_mem_aps`, `PaperLib.Finset.subset_mem_aps_of_mem_aps`,
  `PaperLib.Finset.aps_empty`, `PaperLib.Finset.aps_singleton`: three-way characterization and
  ideal closure of admissible pinnacle sets on arbitrary finite linear orders.
- `PaperLib.Finset.aps_map`, `PaperLib.Finset.apsEquivOfOrderIso`, `PaperLib.Finset.apsEquiv`,
  `PaperLib.Finset.card_aps_eq_of_card_eq`, `PaperLib.Finset.aps_univ_fin`: order-embedding and
  cardinality transport, and specialization to `Fin n`.

## References

- T. K. Petersen, *Eulerian Numbers*, Birkhäuser, 2015,
  DOI `10.1007/978-1-4939-3091-3`.
- M. Bóna, *Combinatorics of Permutations*, Chapman and Hall/CRC, 2022,
  DOI `10.1201/9780429274107`.
- T. K. Petersen, *Enriched P-partitions and peak algebras*, Adv. Math. 209 (2007),
  DOI `10.1016/j.aim.2006.05.016`.
- R. P. Stanley, *Ordered structures and partitions*, Mem. Amer. Math. Soc. 119 (1972),
  DOI `10.1090/memo/0119`.
* Nicolle González, Pamela E. Harris, Gordon Rojas Kirby, Mariana Smit Vega Garcia, Bridget
  Eileen Tenner, *Pinnacle sets of signed permutations*, arXiv:2301.02628 (2023) (source
  licensed under CC BY 4.0).
-/

public section

private lemma finRange_filter_map_cast' {α : Type*} {n m : ℕ} (h : n = m)
    (p : Fin n → Bool) (f : Fin n → α) :
    ((List.finRange n).filter p).map f =
      ((List.finRange m).filter (fun i ↦ p (i.cast h.symm))).map (fun i ↦ f (i.cast h.symm)) := by
  subst h; rfl

namespace PaperLib.List

section PinnacleSet

variable {α : Type*} [LinearOrder α]

/-- The pinnacle set of a word `w : List α`, defined as the finset of peak values occurring in
`w.peakWord`. -/
@[expose] def pinnacleSet (w : List α) : Finset α := w.peakWord.toFinset

theorem pinnacleSet_def (w : List α) : pinnacleSet w = w.peakWord.toFinset := rfl

@[grind =] theorem mem_pinnacleSet_iff (w : List α) (v : α) :
    v ∈ pinnacleSet w ↔ ∃ (k : ℕ) (hk : k < w.length), w.IsPeakAt k ∧ w[k] = v := by
  rw [pinnacleSet_def, List.mem_toFinset, List.mem_peakWord_iff]

/-- In a duplicate-free word `w`, `v ∈ pinnacleSet w` iff `v` is both a descent top and an ascent
top of `w`. -/
theorem mem_pinnacleSet_iff_of_nodup {w : List α} (hw : w.Nodup) (v : α) :
    v ∈ pinnacleSet w ↔ w.IsDescentTop v ∧ w.IsAscentTop v := by
  rw [pinnacleSet_def, List.mem_toFinset, List.mem_peakWord_iff_of_nodup hw]

@[simp, grind =] theorem pinnacleSet_nil : pinnacleSet ([] : List α) = ∅ := by
  simp [pinnacleSet_def]

@[simp, grind =] theorem pinnacleSet_singleton (a : α) : pinnacleSet [a] = ∅ := by
  simp [pinnacleSet_def]

@[simp, grind =] theorem pinnacleSet_reverse (w : List α) :
    pinnacleSet w.reverse = pinnacleSet w := by
  ext v
  rw [pinnacleSet_def, List.peakWord_reverse, List.mem_toFinset, List.mem_reverse,
    ← List.mem_toFinset, ← pinnacleSet_def]

/-- Every pinnacle of a word `w` is an element of `w.toFinset`. -/
theorem pinnacleSet_subset_toFinset (w : List α) : pinnacleSet w ⊆ w.toFinset := by
  intro v hv
  rcases (mem_pinnacleSet_iff w v).mp hv with ⟨k, hk, _, rfl⟩
  exact List.mem_toFinset.mpr (List.getElem_mem hk)

/-- A strictly increasing word has no pinnacles. -/
theorem pinnacleSet_eq_empty_of_pairwise_lt {w : List α} (hw : w.Pairwise (· < ·)) :
    pinnacleSet w = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rcases (mem_pinnacleSet_iff w v).mp hv with ⟨k, hk, hkpeak, _⟩
  rcases (List.isPeakAt_def w k).mp hkpeak with ⟨_, h2, _, hlt2⟩
  have hlt : w[k] < w[k + 1] := hw.sortedLT.getElem_lt_getElem_of_lt (Nat.lt_succ_self k)
  exact (lt_asymm hlt hlt2).elim

section OrderEmbedding

variable {β : Type*} [LinearOrder β]

/-- Mapping a word along an order embedding `f : α ↪o β` preserves peak positions. -/
theorem isPeakAt_map (f : α ↪o β) (w : List α) (k : ℕ) :
    (w.map f).IsPeakAt k ↔ w.IsPeakAt k := by
  rw [List.isPeakAt_def, List.isPeakAt_def]
  simp only [List.length_map, List.getElem_map, f.lt_iff_lt]

/-- Mapping a word along an order embedding `f : α ↪o β` commutes with `List.peakWord`. -/
@[simp, grind =] theorem peakWord_map (f : α ↪o β) (w : List α) :
    (w.map f).peakWord = w.peakWord.map f := by
  rw [List.peakWord_def, List.peakWord_def,
    finRange_filter_map_cast' (List.length_map (f := f)), List.map_map]
  have hfilt :
      (List.finRange w.length).filter
          (fun i ↦ decide ((w.map f).IsPeakAt
            (i.cast (List.length_map (f := f)).symm).val)) =
        (List.finRange w.length).filter (fun i ↦ decide (w.IsPeakAt i.val)) :=
    List.filter_congr fun i _ ↦ by
      simp only [Fin.val_cast, decide_eq_decide]
      exact isPeakAt_map f w i.val
  rw [hfilt]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, Fin.val_cast, List.getElem_map]

/-- Mapping a word along an order embedding `f : α ↪o β` maps its pinnacle set via `f`. -/
@[simp, grind =] theorem pinnacleSet_map (f : α ↪o β) (w : List α) :
    pinnacleSet (w.map f) = (pinnacleSet w).map f.toEmbedding := by
  ext y
  rw [pinnacleSet_def, peakWord_map, List.mem_toFinset, List.mem_map, Finset.mem_map]
  simp [pinnacleSet_def]

end OrderEmbedding

end PinnacleSet

section InterleavePrefix

/-- Interleave `xs` into a prefix of `ys` as `[y₀, x₀, y₁, x₁, ..., y_{k-1}, x_{k-1}, y_k, ...]`.
Used to construct canonical witness words realizing an admissible pinnacle set. -/
@[expose] def interleavePrefix {α : Type*} : List α → List α → List α
  | [], ys => ys
  | x :: xs, y :: ys => y :: x :: interleavePrefix xs ys
  | xs, [] => xs

@[simp, grind =] theorem interleavePrefix_nil_left {α : Type*} (ys : List α) :
    interleavePrefix [] ys = ys := rfl

@[simp, grind =] theorem interleavePrefix_nil_right {α : Type*} (xs : List α) :
    interleavePrefix xs [] = xs := by
  cases xs <;> rfl

@[simp, grind =] theorem interleavePrefix_cons_cons {α : Type*}
    (x : α) (xs : List α) (y : α) (ys : List α) :
    interleavePrefix (x :: xs) (y :: ys) = y :: x :: interleavePrefix xs ys := rfl

@[simp, grind =] theorem length_interleavePrefix {α : Type*} (xs ys : List α) :
    (interleavePrefix xs ys).length = xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [interleavePrefix_cons_cons, List.length_cons, ih]
      omega

/-- `interleavePrefix xs ys` is a list permutation of `xs ++ ys`. -/
theorem perm_interleavePrefix {α : Type*} (xs ys : List α) :
    (interleavePrefix xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [interleavePrefix_cons_cons]
      have h1 : (y :: x :: interleavePrefix xs ys).Perm (y :: x :: (xs ++ ys)) :=
        (ih ys).cons x |>.cons y
      have h2 : (y :: x :: (xs ++ ys)).Perm (x :: y :: (xs ++ ys)) := List.Perm.swap x y (xs ++ ys)
      have h3 : (x :: y :: (xs ++ ys)).Perm (x :: (xs ++ y :: ys)) :=
        List.Perm.cons x List.perm_middle.symm
      exact h1.trans (h2.trans h3)

@[simp, grind =] theorem mem_interleavePrefix {α : Type*} {xs ys : List α} {a : α} :
    a ∈ interleavePrefix xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  rw [(perm_interleavePrefix xs ys).mem_iff, List.mem_append]

/-- `interleavePrefix xs ys` is duplicate-free iff `xs` and `ys` are duplicate-free and
disjoint. -/
theorem nodup_interleavePrefix {α : Type*} {xs ys : List α} :
    (interleavePrefix xs ys).Nodup ↔ xs.Nodup ∧ ys.Nodup ∧ List.Disjoint xs ys := by
  rw [(perm_interleavePrefix xs ys).nodup_iff, List.nodup_append, List.disjoint_iff_ne]

@[simp, grind =] theorem toFinset_interleavePrefix {α : Type*} [DecidableEq α]
    (xs ys : List α) :
    (interleavePrefix xs ys).toFinset = xs.toFinset ∪ ys.toFinset := by
  ext a
  simp

/-- Even-index lookup in the interleaved prefix of `interleavePrefix xs ys`. -/
theorem getElem_interleavePrefix_two_mul {α : Type*} {xs ys : List α}
    (hlen : xs.length ≤ ys.length) {i : ℕ} (hi : i < xs.length) :
    (interleavePrefix xs ys)[2 * i]'(by rw [length_interleavePrefix]; omega) =
      ys[i]'(by omega) := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length ≤ ys.length := by simpa using hlen
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < xs.length := by simpa using hi
        simpa [Nat.mul_add] using ih hlen' hj

/-- Odd-index lookup in the interleaved prefix of `interleavePrefix xs ys`. -/
theorem getElem_interleavePrefix_two_mul_add_one {α : Type*} {xs ys : List α}
    (hlen : xs.length ≤ ys.length) {i : ℕ} (hi : i < xs.length) :
    (interleavePrefix xs ys)[2 * i + 1]'(by rw [length_interleavePrefix]; omega) = xs[i] := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length ≤ ys.length := by simpa using hlen
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < xs.length := by simpa using hi
        simpa [Nat.mul_add, Nat.add_assoc] using ih hlen' hj

/-- Tail lookup in `interleavePrefix xs ys` for indices `k ≥ 2 * xs.length`. -/
theorem getElem_interleavePrefix_tail {α : Type*} {xs ys : List α}
    (hlen : xs.length ≤ ys.length) {k : ℕ} (hk1 : 2 * xs.length ≤ k)
    (hk2 : k < xs.length + ys.length) :
    (interleavePrefix xs ys)[k]'(by rw [length_interleavePrefix]; exact hk2) =
      ys[k - xs.length]'(by omega) := by
  induction xs generalizing ys k with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length ≤ ys.length := by simpa using hlen
      rcases Nat.exists_eq_add_of_le' (show 2 ≤ k by simp at hk1; omega) with ⟨k', rfl⟩
      have hk1' : 2 * xs.length ≤ k' := by simp at hk1; omega
      have hk2' : k' < xs.length + ys.length := by simp at hk2; omega
      have hsub : k' + 2 - (x :: xs).length = (k' - xs.length) + 1 := by simp; omega
      simp only [interleavePrefix_cons_cons, List.getElem_cons_succ]
      rw [ih hlen' hk1' hk2']
      simp only [hsub, List.getElem_cons_succ]

section InterleavePinnacle

variable {α : Type*} [LinearOrder α]

/-- Exact characterization of peak positions in `interleavePrefix xs ys` when `ys` is strictly
increasing, `xs.length + 1 ≤ ys.length`, and every `xs[i]` dominates its neighbors `ys[i]` and
`ys[i + 1]`. -/
theorem isPeakAt_interleavePrefix_iff {xs ys : List α}
    (hlen : xs.length + 1 ≤ ys.length) (hys : ys.Pairwise (· < ·))
    (hlt0 : ∀ (i : ℕ) (hi : i < xs.length), ys[i]'(by omega) < xs[i])
    (hlt1 : ∀ (i : ℕ) (hi : i < xs.length), ys[i + 1]'(by omega) < xs[i])
    (k : ℕ) :
    (interleavePrefix xs ys).IsPeakAt k ↔ ∃ i < xs.length, k = 2 * i + 1 := by
  have hlen0 : xs.length ≤ ys.length := by omega
  have hys_lt : ∀ {a b : ℕ} (ha : a < ys.length) (hb : b < ys.length), a < b → ys[a] < ys[b] :=
    fun ha hb hab ↦ hys.sortedLT.getElem_lt_getElem_of_lt hab
  rw [List.isPeakAt_def]
  constructor
  · rintro ⟨h1, h2, hleft, hright⟩
    rw [length_interleavePrefix] at h2
    by_cases hk : k < 2 * xs.length
    · rcases Nat.even_or_odd k with ⟨i, hi_eq⟩ | ⟨i, hi_eq⟩
      · have hi0 : 0 < i := by omega
        have hi_lt : i < xs.length := by omega
        have hk_sub : k - 1 = 2 * (i - 1) + 1 := by omega
        have hi1_lt : i - 1 < xs.length := by omega
        have hleft_val : (interleavePrefix xs ys)[k - 1]'(by omega) = xs[i - 1] := by
          simpa [hk_sub] using getElem_interleavePrefix_two_mul_add_one hlen0 hi1_lt
        have hk_val : (interleavePrefix xs ys)[k]'(by omega) = ys[i]'(by omega) := by
          simpa [hi_eq, Nat.two_mul] using getElem_interleavePrefix_two_mul hlen0 hi_lt
        have hcmp : ys[i]'(by omega) < xs[i - 1] := by
          simpa [Nat.sub_add_cancel hi0] using hlt1 (i - 1) hi1_lt
        rw [hleft_val, hk_val] at hleft
        exact (lt_asymm hleft hcmp).elim
      · exact ⟨i, by omega, hi_eq⟩
    · have hk_ge : 2 * xs.length ≤ k := by omega
      by_cases hkeq : k = 2 * xs.length
      · subst hkeq
        have hxs_pos : 0 < xs.length := by omega
        have hk_sub : 2 * xs.length - 1 = 2 * (xs.length - 1) + 1 := by omega
        have hlast_lt : xs.length - 1 < xs.length := Nat.sub_lt hxs_pos zero_lt_one
        have hleft_val : (interleavePrefix xs ys)[2 * xs.length - 1]'(by
            rw [length_interleavePrefix]; omega) = xs[xs.length - 1] := by
          simpa [hk_sub] using getElem_interleavePrefix_two_mul_add_one hlen0 hlast_lt
        have hk_val : (interleavePrefix xs ys)[2 * xs.length]'(by
            rw [length_interleavePrefix]; omega) = ys[xs.length]'(by omega) := by
          simpa [show 2 * xs.length - xs.length = xs.length by omega] using
            getElem_interleavePrefix_tail hlen0 le_rfl (by omega)
        have hcmp : ys[xs.length]'(by omega) < xs[xs.length - 1] := by
          simpa [Nat.sub_add_cancel hxs_pos] using hlt1 (xs.length - 1) hlast_lt
        rw [hleft_val, hk_val] at hleft
        exact (lt_asymm hleft hcmp).elim
      · have hk_val : (interleavePrefix xs ys)[k]'(by
            rw [length_interleavePrefix]; omega) = ys[k - xs.length]'(by omega) :=
          getElem_interleavePrefix_tail hlen0 hk_ge (by omega)
        have hk1_val : (interleavePrefix xs ys)[k + 1]'(by
            rw [length_interleavePrefix]; exact h2) = ys[k + 1 - xs.length]'(by omega) :=
          getElem_interleavePrefix_tail hlen0 (by omega) h2
        have hlt_tail : ys[k - xs.length]'(by omega) < ys[k + 1 - xs.length]'(by omega) :=
          hys_lt (by omega) (by omega) (by omega)
        rw [hk_val, hk1_val] at hright
        exact (lt_asymm hright hlt_tail).elim
  · rintro ⟨i, hi, rfl⟩
    refine ⟨by omega, by rw [length_interleavePrefix]; omega, ?_, ?_⟩
    · have hleft_val : (interleavePrefix xs ys)[2 * i + 1 - 1]'(by
          rw [length_interleavePrefix]; omega) = ys[i]'(by omega) := by
        simpa using getElem_interleavePrefix_two_mul hlen0 hi
      have hmid_val : (interleavePrefix xs ys)[2 * i + 1]'(by
          rw [length_interleavePrefix]; omega) = xs[i] :=
        getElem_interleavePrefix_two_mul_add_one hlen0 hi
      rw [hleft_val, hmid_val]
      exact hlt0 i hi
    · have hmid_val : (interleavePrefix xs ys)[2 * i + 1]'(by
          rw [length_interleavePrefix]; omega) = xs[i] :=
        getElem_interleavePrefix_two_mul_add_one hlen0 hi
      have hright_val : (interleavePrefix xs ys)[2 * i + 1 + 1]'(by
          rw [length_interleavePrefix]; omega) = ys[i + 1]'(by omega) := by
        by_cases hi1 : i + 1 < xs.length
        · simpa [Nat.mul_add, Nat.add_assoc] using getElem_interleavePrefix_two_mul hlen0 hi1
        · have hk1 : 2 * xs.length ≤ 2 * i + 1 + 1 := by omega
          have hk2 : 2 * i + 1 + 1 < xs.length + ys.length := by omega
          simpa [show 2 * i + 1 + 1 - xs.length = i + 1 by omega] using
            getElem_interleavePrefix_tail hlen0 hk1 hk2
      rw [hmid_val, hright_val]
      exact hlt1 i hi

/-- The pinnacle set of `interleavePrefix xs ys` is `xs.toFinset` under the canonical witness
hypotheses. -/
theorem pinnacleSet_interleavePrefix {xs ys : List α}
    (hlen : xs.length + 1 ≤ ys.length) (hys : ys.Pairwise (· < ·))
    (hlt0 : ∀ (i : ℕ) (hi : i < xs.length), ys[i]'(by omega) < xs[i])
    (hlt1 : ∀ (i : ℕ) (hi : i < xs.length), ys[i + 1]'(by omega) < xs[i]) :
    pinnacleSet (interleavePrefix xs ys) = xs.toFinset := by
  have hlen0 : xs.length ≤ ys.length := by omega
  ext v
  rw [mem_pinnacleSet_iff, List.mem_toFinset]
  constructor
  · rintro ⟨k, hk, hkpeak, rfl⟩
    rcases (isPeakAt_interleavePrefix_iff hlen hys hlt0 hlt1 k).mp hkpeak with ⟨i, hi, rfl⟩
    rw [getElem_interleavePrefix_two_mul_add_one hlen0 hi]
    exact List.getElem_mem hi
  · intro hv
    rcases List.getElem_of_mem hv with ⟨i, hi, rfl⟩
    refine ⟨2 * i + 1, by rw [length_interleavePrefix]; omega, ?_, ?_⟩
    · exact (isPeakAt_interleavePrefix_iff hlen hys hlt0 hlt1 (2 * i + 1)).mpr ⟨i, hi, rfl⟩
    · exact getElem_interleavePrefix_two_mul_add_one hlen0 hi

end InterleavePinnacle

end InterleavePrefix

section Necessity

variable {α : Type*} [LinearOrder α]

/-- Necessity inequality for any duplicate-free word `w`: for every pinnacle `s ∈ pinnacleSet w`,
at least `2 * |{p ∈ pinnacleSet w | p ≤ s}| + 1` elements of `w` are `≤ s`. -/
theorem two_mul_card_pinnacleSet_filter_add_one_le {w : List α} (hw : w.Nodup) {s : α}
    (hs : s ∈ pinnacleSet w) :
    2 * ((pinnacleSet w).filter (· ≤ s)).card + 1 ≤ (w.toFinset.filter (· ≤ s)).card := by
  let I : Finset (Fin w.length) :=
    Finset.univ.filter (fun i : Fin w.length ↦ w.IsPeakAt i.val ∧ w[i.val] ≤ s)
  let K : Finset (Fin w.length) :=
    Finset.univ.filter (fun i : Fin w.length ↦ w[i.val] ≤ s)
  have hI_ne : I.Nonempty := by
    rcases (mem_pinnacleSet_iff w s).mp hs with ⟨k, hk, hkpeak, hkeq⟩
    exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkpeak, hkeq.le⟩⟩
  have hI_card : I.card = ((pinnacleSet w).filter (· ≤ s)).card := by
    have hinj : Set.InjOn (fun i : Fin w.length ↦ w[i.val]) I := fun i _ j _ hij ↦
      Fin.ext (hw.getElem_inj_iff.mp hij)
    rw [← Finset.card_image_of_injOn hinj]
    congr 1
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_pinnacleSet_iff, I]
    constructor
    · rintro ⟨i, ⟨hi_peak, hi_le⟩, rfl⟩
      exact ⟨⟨i.val, i.isLt, hi_peak, rfl⟩, hi_le⟩
    · rintro ⟨⟨k, hk, hk_peak, rfl⟩, hle⟩
      exact ⟨⟨k, hk⟩, ⟨hk_peak, hle⟩, rfl⟩
  have hK_card : K.card = (w.toFinset.filter (· ≤ s)).card := by
    have hinj : Set.InjOn (fun i : Fin w.length ↦ w[i.val]) K := fun i _ j _ hij ↦
      Fin.ext (hw.getElem_inj_iff.mp hij)
    rw [← Finset.card_image_of_injOn hinj]
    congr 1
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, K]
    constructor
    · rintro ⟨i, hi_le, rfl⟩
      exact ⟨List.getElem_mem i.isLt, hi_le⟩
    · rintro ⟨hv, hle⟩
      rcases List.getElem_of_mem hv with ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, hle, rfl⟩
  let leftNbr : Fin w.length → Fin w.length :=
    fun i ↦ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
  let J : Finset (Fin w.length) := I.image leftNbr
  have hJ_card : J.card = I.card := by
    refine Finset.card_image_of_injOn fun i hi j hj hij ↦ ?_
    have hi_pos : 0 < i.val := ((List.isPeakAt_def w i.val).mp (Finset.mem_filter.mp hi).2.1).1
    have hj_pos : 0 < j.val := ((List.isPeakAt_def w j.val).mp (Finset.mem_filter.mp hj).2.1).1
    have hval : i.val - 1 = j.val - 1 := congrArg Fin.val hij
    exact Fin.ext (by omega)
  let imax : Fin w.length := I.max' hI_ne
  have himax_mem : imax ∈ I := I.max'_mem hI_ne
  have himax_peak : w.IsPeakAt imax.val := (Finset.mem_filter.mp himax_mem).2.1
  have himax_le : w[imax.val] ≤ s := (Finset.mem_filter.mp himax_mem).2.2
  have himax_next_lt : imax.val + 1 < w.length :=
    (List.isPeakAt_def w imax.val).mp himax_peak |>.2.1
  let r : Fin w.length := ⟨imax.val + 1, himax_next_lt⟩
  have hI_sub_K : I ⊆ K := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
  have hJ_sub_K : J ⊆ K := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have hi_peak : w.IsPeakAt i.val := (Finset.mem_filter.mp hi).2.1
    have hi_le : w[i.val] ≤ s := (Finset.mem_filter.mp hi).2.2
    have hlt1 : w[i.val - 1] < w[i.val] := (List.isPeakAt_def w i.val).mp hi_peak |>.2.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt1.le).trans hi_le⟩
  have hr_mem_K : r ∈ K := by
    have hlt2 : w[imax.val + 1] < w[imax.val] :=
      (List.isPeakAt_def w imax.val).mp himax_peak |>.2.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt2.le).trans himax_le⟩
  have hIJ_disj : _root_.Disjoint I J := by
    rw [Finset.disjoint_left]
    intro j hjI hjJ
    rcases Finset.mem_image.mp hjJ with ⟨i, hiI, hij⟩
    have hj_peak : w.IsPeakAt j.val := (Finset.mem_filter.mp hjI).2.1
    have hi_peak : w.IsPeakAt i.val := (Finset.mem_filter.mp hiI).2.1
    have hi_pos : 0 < i.val := (List.isPeakAt_def w i.val).mp hi_peak |>.1
    have hj_eq : j.val = i.val - 1 := (congrArg Fin.val hij).symm
    have hi_eq : i.val = j.val + 1 := by omega
    have hlt_j : w[j.val + 1] < w[j.val] := (List.isPeakAt_def w j.val).mp hj_peak |>.2.2.2
    have hlt_i : w[i.val - 1] < w[i.val] := (List.isPeakAt_def w i.val).mp hi_peak |>.2.2.1
    have h1 : w[j.val + 1] < w[j.val] := hlt_j
    have h2 : w[j.val] < w[j.val + 1] := by
      simpa [hi_eq] using hlt_i
    exact lt_asymm h1 h2
  have hr_not_I : r ∉ I := fun hrI ↦ by
    have hle : r ≤ imax := I.le_max' r hrI
    change imax.val + 1 ≤ imax.val at hle
    omega
  have hr_not_J : r ∉ J := fun hrJ ↦ by
    rcases Finset.mem_image.mp hrJ with ⟨i, hiI, hir⟩
    have hi_pos : 0 < i.val := ((List.isPeakAt_def w i.val).mp (Finset.mem_filter.mp hiI).2.1).1
    have hval : i.val - 1 = imax.val + 1 := congrArg Fin.val hir
    have hle : i ≤ imax := I.le_max' i hiI
    change i.val ≤ imax.val at hle
    omega
  have hsub : insert r (I ∪ J) ⊆ K := Finset.insert_subset_iff.mpr
    ⟨hr_mem_K, Finset.union_subset hI_sub_K hJ_sub_K⟩
  have hr_not_IJ : r ∉ I ∪ J := fun h ↦ (Finset.mem_union.mp h).elim hr_not_I hr_not_J
  have hcard_le : (insert r (I ∪ J)).card ≤ K.card := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hr_not_IJ, Finset.card_union_of_disjoint hIJ_disj,
    hJ_card, hI_card, hK_card] at hcard_le
  omega

end Necessity

end PaperLib.List

/-! ### Generic admissible pinnacle sets on arbitrary finite linear orders -/

namespace PaperLib.Finset

section GenericAPS

variable {α : Type*} [LinearOrder α]

/-- Realize a permutation `σ : Equiv.Perm (Fin X.card)` as a duplicate-free word listing the
elements of `X` in the order determined by `σ`. -/
def orderWord (X : Finset α) (σ : Equiv.Perm (Fin X.card)) : List α :=
  σ.toWord.map (X.orderEmbOfFin rfl)

theorem orderWord_def (X : Finset α) (σ : Equiv.Perm (Fin X.card)) :
    orderWord X σ = σ.toWord.map (X.orderEmbOfFin rfl) := by rfl

@[simp, grind =] theorem length_orderWord (X : Finset α) (σ : Equiv.Perm (Fin X.card)) :
    (orderWord X σ).length = X.card := by
  simp [orderWord_def]

/-- Entry lookup in `orderWord X σ`. -/
theorem getElem_orderWord (X : Finset α) (σ : Equiv.Perm (Fin X.card))
    (i : ℕ) (hi : i < (orderWord X σ).length) :
    (orderWord X σ)[i] = X.orderEmbOfFin rfl (σ ⟨i, (length_orderWord X σ) ▸ hi⟩) := by
  simp [orderWord_def]

/-- `orderWord X σ` is duplicate-free. -/
theorem nodup_orderWord (X : Finset α) (σ : Equiv.Perm (Fin X.card)) :
    (orderWord X σ).Nodup := by
  rw [orderWord_def]
  exact σ.nodup_toWord.map (X.orderEmbOfFin rfl).injective

@[simp, grind =] theorem mem_orderWord_iff (X : Finset α) (σ : Equiv.Perm (Fin X.card))
    (x : α) :
    x ∈ orderWord X σ ↔ x ∈ X := by
  rw [orderWord_def, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact X.orderEmbOfFin_mem rfl i
  · intro hx
    let i : Fin X.card := (X.orderIsoOfFin rfl).symm ⟨x, hx⟩
    refine ⟨i, σ.mem_toWord i, ?_⟩
    rw [← X.coe_orderIsoOfFin_apply rfl]
    simp [i]

@[simp, grind =] theorem toFinset_orderWord (X : Finset α) (σ : Equiv.Perm (Fin X.card)) :
    (orderWord X σ).toFinset = X := by
  ext x
  simp

/-- `orderWord X` is injective on `Equiv.Perm (Fin X.card)`. -/
theorem orderWord_injective (X : Finset α) : Function.Injective (orderWord X) := by
  intro σ₁ σ₂ h
  rw [orderWord_def, orderWord_def] at h
  exact Equiv.Perm.toWord_injective (List.map_injective_iff.mpr (X.orderEmbOfFin rfl).injective h)

/-- Every duplicate-free list `w` with `w.toFinset = X` equals `orderWord X σ` for a unique
permutation `σ : Equiv.Perm (Fin X.card)`. -/
theorem exists_orderWord_eq_of_nodup {X : Finset α} {w : List α} (hw : w.Nodup)
    (hX : w.toFinset = X) :
    ∃ σ : Equiv.Perm (Fin X.card), orderWord X σ = w := by
  have hlen : w.length = X.card := by
    rw [← hX, List.toFinset_card_of_nodup hw]
  let u : List (Fin X.card) :=
    (List.finRange X.card).map
      (fun i ↦ (X.orderIsoOfFin rfl).symm ⟨w[i.val]'(by omega),
        hX ▸ List.mem_toFinset.mpr (List.getElem_mem (by omega))⟩)
  have hu_len : u.length = X.card := by simp [u]
  have hu_nodup : u.Nodup := by
    refine (List.nodup_finRange X.card).map ?_
    intro i j hij
    have hval := congrArg (fun k ↦ ((X.orderIsoOfFin rfl k : X) : α)) hij
    simp only [OrderIso.apply_symm_apply] at hval
    exact Fin.ext (hw.getElem_inj_iff.mp hval)
  have hu_mem : ∀ k : Fin X.card, k ∈ u := by
    have hu_finset : u.toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card u.toFinset ?_
      rw [List.toFinset_card_of_nodup hu_nodup, hu_len, Fintype.card_fin]
    intro k
    exact List.mem_toFinset.mp (hu_finset ▸ Finset.mem_univ k)
  have hu_perm : u.Perm (List.finRange X.card) :=
    (List.perm_ext_iff_of_nodup hu_nodup (List.nodup_finRange X.card)).mpr fun k ↦
      ⟨fun _ ↦ List.mem_finRange k, fun _ ↦ hu_mem k⟩
  refine ⟨Equiv.Perm.ofWord u hu_perm, ?_⟩
  rw [orderWord_def, Equiv.Perm.toWord_ofWord]
  refine List.ext_getElem (by simp [u, hlen]) fun i _ _ ↦ ?_
  simp only [u, List.map_map, List.getElem_map, List.getElem_finRange, Function.comp_apply,
    Fin.val_cast]
  rw [← X.coe_orderIsoOfFin_apply rfl]
  simp

/-- Peak word compatibility for `orderWord X σ`. -/
theorem orderWord_peakWord (X : Finset α) (σ : Equiv.Perm (Fin X.card)) :
    (orderWord X σ).peakWord = σ.peakWord.map (X.orderEmbOfFin rfl) := by
  rw [orderWord_def, PaperLib.List.peakWord_map, Equiv.Perm.peakWord_eq_toWord_peakWord]

@[simp, grind =] theorem pinnacleSet_orderWord (X : Finset α) (σ : Equiv.Perm (Fin X.card)) :
    PaperLib.List.pinnacleSet (orderWord X σ) =
      σ.peakValSet.map (X.orderEmbOfFin rfl).toEmbedding := by
  rw [orderWord_def, PaperLib.List.pinnacleSet_map, PaperLib.List.pinnacleSet_def,
    ← Equiv.Perm.peakWord_eq_toWord_peakWord, Equiv.Perm.toFinset_peakWord]

/-- The finset of admissible pinnacle sets of a finite linearly ordered set `X : Finset α`. -/
def aps (X : Finset α) : Finset (Finset α) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin X.card) ↦ PaperLib.List.pinnacleSet (orderWord X σ))

theorem aps_def (X : Finset α) :
    aps X = Finset.univ.image
      (fun σ : Equiv.Perm (Fin X.card) ↦ PaperLib.List.pinnacleSet (orderWord X σ)) := by rfl

/-- Permutation-witness characterization of `aps X`. -/
theorem mem_aps_iff_exists_perm (X : Finset α) (S : Finset α) :
    S ∈ aps X ↔
      ∃ σ : Equiv.Perm (Fin X.card), PaperLib.List.pinnacleSet (orderWord X σ) = S := by
  simp [aps_def]

/-- Duplicate-free word characterization of `aps X`. -/
theorem mem_aps_iff_exists_list (X : Finset α) (S : Finset α) :
    S ∈ aps X ↔ ∃ w : List α, w.Nodup ∧ w.toFinset = X ∧ PaperLib.List.pinnacleSet w = S := by
  rw [mem_aps_iff_exists_perm]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨orderWord X σ, nodup_orderWord X σ, toFinset_orderWord X σ, rfl⟩
  · rintro ⟨w, hw, hX, rfl⟩
    rcases exists_orderWord_eq_of_nodup hw hX with ⟨σ, rfl⟩
    exact ⟨σ, rfl⟩

/-- The Davis–Nelson–Petersen–Tenner characterization of admissible pinnacle sets on an arbitrary
finite linearly ordered set `X`: `S ∈ aps X` iff `S ⊆ X` and every `s ∈ S` satisfies
`2 * |{p ∈ S | p ≤ s}| + 1 ≤ |{x ∈ X | x ≤ s}|`. -/
theorem mem_aps_iff (X : Finset α) (S : Finset α) :
    S ∈ aps X ↔ S ⊆ X ∧ ∀ s ∈ S, 2 * (S.filter (· ≤ s)).card + 1 ≤ (X.filter (· ≤ s)).card := by
  constructor
  · intro hS
    rcases (mem_aps_iff_exists_list X S).mp hS with ⟨w, hw, rfl, rfl⟩
    refine ⟨PaperLib.List.pinnacleSet_subset_toFinset w, fun s hs ↦ ?_⟩
    exact PaperLib.List.two_mul_card_pinnacleSet_filter_add_one_le hw hs
  · rintro ⟨hSX, hbound⟩
    rw [mem_aps_iff_exists_list]
    by_cases hSne : S.Nonempty
    · let xs : List α := S.sort
      let ys : List α := (X \ S).sort
      have hxs_nodup : xs.Nodup := S.sort_nodup (· ≤ ·)
      have hys_nodup : ys.Nodup := (X \ S).sort_nodup (· ≤ ·)
      have hxs_fin : xs.toFinset = S := S.sort_toFinset (· ≤ ·)
      have hys_fin : ys.toFinset = X \ S := (X \ S).sort_toFinset (· ≤ ·)
      have hys_pair : ys.Pairwise (· < ·) := (X \ S).sortedLT_sort.pairwise
      have hxs_pair : xs.Pairwise (· < ·) := S.sortedLT_sort.pairwise
      have hdisj : List.Disjoint xs ys := by
        rw [List.disjoint_left]
        intro a haS haYS
        have ha1 : a ∈ S := (S.mem_sort (· ≤ ·)).mp haS
        have ha2 : a ∈ X \ S := ((X \ S).mem_sort (· ≤ ·)).mp haYS
        exact (Finset.mem_sdiff.mp ha2).2 ha1
      have hfilter_xs : ∀ (i : ℕ) (hi : i < xs.length),
          (S.filter (· ≤ xs[i])).card = i + 1 := by
        intro i hi
        have hEq : S.filter (· ≤ xs[i]) = ((List.finRange (i + 1)).map
            (fun j : Fin (i + 1) ↦ xs[j.val]'(Nat.lt_of_lt_of_le j.isLt hi))).toFinset := by
          ext a
          simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_finRange,
            true_and]
          constructor
          · rintro ⟨haS, hale⟩
            have ha_xs : a ∈ xs := (S.mem_sort (· ≤ ·)).mpr haS
            rcases List.getElem_of_mem ha_xs with ⟨k, hk, rfl⟩
            have hki : k ≤ i := by
              by_contra hlt
              have hik : i < k := by omega
              have hlt' : xs[i] < xs[k] := hxs_pair.sortedLT.getElem_lt_getElem_of_lt hik
              exact (not_le_of_gt hlt' hale).elim
            exact ⟨⟨k, by omega⟩, rfl⟩
          · rintro ⟨j, rfl⟩
            refine ⟨(S.mem_sort (· ≤ ·)).mp
              (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt hi)), ?_⟩
            by_cases hj : j.val = i
            · simp [hj]
            · exact (hxs_pair.sortedLT.getElem_lt_getElem_of_lt
                (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj)).le
        rw [hEq, List.toFinset_card_of_nodup]
        · simp
        · refine (List.nodup_finRange (i + 1)).map ?_
          intro a b hab
          exact Fin.ext (hxs_nodup.getElem_inj_iff.mp hab)
      have hys_lower : ∀ (i : ℕ) (hi : i < xs.length),
          i + 2 ≤ ((X \ S).filter (· ≤ xs[i])).card := by
        intro i hi
        have hs_mem : xs[i] ∈ S := (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
        have hb := hbound xs[i] hs_mem
        rw [hfilter_xs i hi] at hb
        have hpart : (X.filter (· ≤ xs[i])).card =
            (S.filter (· ≤ xs[i])).card + ((X \ S).filter (· ≤ xs[i])).card := by
          have hunion : X.filter (· ≤ xs[i]) =
              S.filter (· ≤ xs[i]) ∪ (X \ S).filter (· ≤ xs[i]) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro ⟨haX, hale⟩
              by_cases haS : a ∈ S
              · exact Or.inl ⟨haS, hale⟩
              · exact Or.inr ⟨⟨haX, haS⟩, hale⟩
            · rintro (⟨haS, hale⟩ | ⟨⟨haX, _⟩, hale⟩)
              · exact ⟨hSX haS, hale⟩
              · exact ⟨haX, hale⟩
          rw [hunion, Finset.card_union_of_disjoint]
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha2).1).2 (Finset.mem_filter.mp ha1).1
        rw [hpart, hfilter_xs i hi] at hb
        omega
      have hlen : xs.length + 1 ≤ ys.length := by
        have hxs_pos : 0 < xs.length := by
          rw [Finset.length_sort]
          exact Finset.card_pos.mpr hSne
        have hlast := hys_lower (xs.length - 1) (Nat.sub_lt hxs_pos zero_lt_one)
        have hsub : ((X \ S).filter (· ≤ xs[xs.length - 1])).card ≤ ys.length := by
          calc ((X \ S).filter (· ≤ xs[xs.length - 1])).card
              ≤ (X \ S).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = ys.length := (Finset.length_sort (s := X \ S) (r := (· ≤ ·))).symm
        omega
      have hlt1 : ∀ (i : ℕ) (hi : i < xs.length), ys[i + 1]'(by omega) < xs[i] := by
        intro i hi
        have hcard_ge : i + 2 ≤ ((X \ S).filter (· ≤ xs[i])).card := hys_lower i hi
        have hle_ys : ys[i + 1]'(by omega) ≤ xs[i] := by
          by_contra hgt
          have hlt_s : xs[i] < ys[i + 1]'(by omega) := lt_of_not_ge hgt
          have hsub : (X \ S).filter (· ≤ xs[i]) ⊆ ((List.finRange (i + 1)).map
              (fun j : Fin (i + 1) ↦ ys[j.val]'(by omega))).toFinset := by
            intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hyXS, hyle⟩
            have hy_mem : y ∈ ys := ((X \ S).mem_sort (· ≤ ·)).mpr hyXS
            rcases List.getElem_of_mem hy_mem with ⟨k, hk, rfl⟩
            have hk_lt : k < i + 1 := by
              by_contra hge
              have hik : i + 1 ≤ k := by omega
              rcases eq_or_lt_of_le hik with rfl | hlt_ik
              · exact (not_le_of_gt hlt_s hyle).elim
              · have hlt_y : ys[i + 1]'(by omega) < ys[k] :=
                  hys_pair.sortedLT.getElem_lt_getElem_of_lt hlt_ik
                exact (not_le_of_gt (hlt_s.trans hlt_y) hyle).elim
            simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
            exact ⟨⟨k, hk_lt⟩, rfl⟩
          have hle_card := Finset.card_le_card hsub
          have hcard_rhs : (((List.finRange (i + 1)).map
              (fun j : Fin (i + 1) ↦ ys[j.val]'(by omega))).toFinset).card ≤ i + 1 := by
            calc (((List.finRange (i + 1)).map
                  (fun j : Fin (i + 1) ↦ ys[j.val]'(by omega))).toFinset).card
                ≤ ((List.finRange (i + 1)).map
                    (fun j : Fin (i + 1) ↦ ys[j.val]'(by omega))).length :=
                  List.toFinset_card_le _
              _ = i + 1 := by simp
          omega
        refine lt_of_le_of_ne hle_ys ?_
        intro heq
        have hy_lt : i + 1 < ys.length := by omega
        have hy_mem : ys[i + 1]'hy_lt ∈ X \ S :=
          ((X \ S).mem_sort (· ≤ ·)).mp (List.getElem_mem hy_lt)
        have hx_mem : xs[i] ∈ S := (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
        rw [heq] at hy_mem
        exact (Finset.mem_sdiff.mp hy_mem).2 hx_mem
      have hlt0 : ∀ (i : ℕ) (hi : i < xs.length), ys[i]'(by omega) < xs[i] := fun i hi ↦
        (hys_pair.sortedLT.getElem_lt_getElem_of_lt (Nat.lt_succ_self i)).trans (hlt1 i hi)
      refine ⟨PaperLib.List.interleavePrefix xs ys, ?_, ?_, ?_⟩
      · exact PaperLib.List.nodup_interleavePrefix.mpr ⟨hxs_nodup, hys_nodup, hdisj⟩
      · rw [PaperLib.List.toFinset_interleavePrefix, hxs_fin, hys_fin,
          Finset.union_sdiff_of_subset hSX]
      · rw [PaperLib.List.pinnacleSet_interleavePrefix hlen hys_pair hlt0 hlt1, hxs_fin]
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      refine ⟨X.sort, X.sort_nodup (· ≤ ·), X.sort_toFinset (· ≤ ·), ?_⟩
      exact PaperLib.List.pinnacleSet_eq_empty_of_pairwise_lt X.sortedLT_sort.pairwise

/-- Every element of an admissible pinnacle set of `X` belongs to `X`. -/
theorem subset_of_mem_aps {X S : Finset α} (hS : S ∈ aps X) : S ⊆ X :=
  ((mem_aps_iff X S).mp hS).1

/-- The empty set is always an admissible pinnacle set of `X`. -/
theorem empty_mem_aps (X : Finset α) : ∅ ∈ aps X :=
  (mem_aps_iff X ∅).mpr ⟨Finset.empty_subset X, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

/-- Any subset of an admissible pinnacle set of `X` is again an admissible pinnacle set of `X`. -/
theorem subset_mem_aps_of_mem_aps {X S T : Finset α} (hS : S ∈ aps X) (hTS : T ⊆ S) :
    T ∈ aps X := by
  rcases (mem_aps_iff X S).mp hS with ⟨hSX, hbound⟩
  refine (mem_aps_iff X T).mpr ⟨hTS.trans hSX, fun t ht ↦ ?_⟩
  have hle : (T.filter (· ≤ t)).card ≤ (S.filter (· ≤ t)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hTS)
  have hb := hbound t (hTS ht)
  omega

@[simp, grind =] theorem aps_empty : aps (∅ : Finset α) = {∅} := by
  ext S
  rw [Finset.mem_singleton, mem_aps_iff]
  constructor
  · rintro ⟨hS, _⟩
    exact Finset.subset_empty.mp hS
  · rintro rfl
    exact ⟨Finset.Subset.rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

@[simp, grind =] theorem aps_singleton (a : α) : aps ({a} : Finset α) = {∅} := by
  ext S
  rw [Finset.mem_singleton, mem_aps_iff]
  constructor
  · rintro ⟨hS, hbound⟩
    rcases Finset.subset_singleton_iff.mp hS with rfl | rfl
    · rfl
    · have hb := hbound a (Finset.mem_singleton_self a)
      have hfilt : ({a} : Finset α).filter (· ≤ a) = {a} := by simp
      rw [hfilt, Finset.card_singleton] at hb
      omega
  · rintro rfl
    exact ⟨Finset.empty_subset _, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

section Transport

variable {β : Type*} [LinearOrder β]

/-- Order-embedding transport of admissible pinnacle sets. -/
theorem aps_map (f : α ↪o β) (X : Finset α) :
    aps (X.map f.toEmbedding) = (aps X).image (Finset.map f.toEmbedding) := by
  ext T
  rw [Finset.mem_image]
  constructor
  · intro hT
    rcases (mem_aps_iff (X.map f.toEmbedding) T).mp hT with ⟨hTX, hbound⟩
    let S : Finset α := X.filter (fun x ↦ f x ∈ T)
    have hST : S.map f.toEmbedding = T := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, RelEmbedding.coe_toEmbedding, S]
      constructor
      · rintro ⟨x, ⟨_, hfx⟩, rfl⟩
        exact hfx
      · intro hyT
        rcases Finset.mem_map.mp (hTX hyT) with ⟨x, hxX, rfl⟩
        exact ⟨x, ⟨hxX, hyT⟩, rfl⟩
    refine ⟨S, (mem_aps_iff X S).mpr ⟨Finset.filter_subset _ _, fun s hs ↦ ?_⟩, hST⟩
    have hfs : f s ∈ T := (Finset.mem_filter.mp hs).2
    have hb := hbound (f s) hfs
    have hS_filter : (T.filter (· ≤ f s)).card = (S.filter (· ≤ s)).card := by
      rw [← hST]
      have hEq : (S.map f.toEmbedding).filter (· ≤ f s) =
          (S.filter (· ≤ s)).map f.toEmbedding := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨⟨x, hxS, rfl⟩, hle⟩
          exact ⟨x, ⟨hxS, f.le_iff_le.mp hle⟩, rfl⟩
        · rintro ⟨x, ⟨hxS, hle⟩, rfl⟩
          exact ⟨⟨x, hxS, rfl⟩, f.le_iff_le.mpr hle⟩
      rw [hEq, Finset.card_map]
    have hX_filter : ((X.map f.toEmbedding).filter (· ≤ f s)).card = (X.filter (· ≤ s)).card := by
      have hEq : (X.map f.toEmbedding).filter (· ≤ f s) =
          (X.filter (· ≤ s)).map f.toEmbedding := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨⟨x, hxX, rfl⟩, hle⟩
          exact ⟨x, ⟨hxX, f.le_iff_le.mp hle⟩, rfl⟩
        · rintro ⟨x, ⟨hxX, hle⟩, rfl⟩
          exact ⟨⟨x, hxX, rfl⟩, f.le_iff_le.mpr hle⟩
      rw [hEq, Finset.card_map]
    omega
  · rintro ⟨S, hS, rfl⟩
    rcases (mem_aps_iff_exists_list X S).mp hS with ⟨w, hw, rfl, rfl⟩
    rw [mem_aps_iff_exists_list]
    refine ⟨w.map f, hw.map f.injective, ?_, PaperLib.List.pinnacleSet_map f w⟩
    ext y
    simp

/-- Order-isomorphism equivalence between admissible pinnacle sets of `X` and `X.map e`. -/
def apsEquivOfOrderIso (e : α ≃o β) (X : Finset α) :
    {S : Finset α // S ∈ aps X} ≃ {T : Finset β // T ∈ aps (X.map e.toEmbedding)} where
  toFun S := ⟨S.val.map e.toEmbedding, by
    have he : e.toEmbedding = e.toOrderEmbedding.toEmbedding := Function.Embedding.ext fun _ ↦ rfl
    rw [he, aps_map e.toOrderEmbedding X]
    exact Finset.mem_image_of_mem _ S.property⟩
  invFun T := ⟨T.val.map e.symm.toEmbedding, by
    have he : e.toEmbedding = e.toOrderEmbedding.toEmbedding := Function.Embedding.ext fun _ ↦ rfl
    have hT_map : (T.val.map e.symm.toEmbedding).map e.toEmbedding = T.val := by
      ext y
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hy
        exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
    have hmem : (T.val.map e.symm.toEmbedding).map e.toOrderEmbedding.toEmbedding ∈
        aps (X.map e.toOrderEmbedding.toEmbedding) := by
      rw [← he, hT_map]
      exact T.property
    rw [aps_map e.toOrderEmbedding X, Finset.mem_image] at hmem
    rcases hmem with ⟨S, hS, hEq⟩
    have hSeq : S = T.val.map e.symm.toEmbedding :=
      Finset.map_injective e.toOrderEmbedding.toEmbedding hEq
    exact hSeq ▸ hS⟩
  left_inv S := Subtype.ext (by
    ext x
    simp)
  right_inv T := Subtype.ext (by
    ext y
    simp)

@[simp] theorem apsEquivOfOrderIso_apply (e : α ≃o β) (X : Finset α)
    (S : {S : Finset α // S ∈ aps X}) :
    (apsEquivOfOrderIso e X S).val = S.val.map e.toEmbedding := by rfl

@[simp] theorem apsEquivOfOrderIso_symm_apply (e : α ≃o β) (X : Finset α)
    (T : {T : Finset β // T ∈ aps (X.map e.toEmbedding)}) :
    ((apsEquivOfOrderIso e X).symm T).val = T.val.map e.symm.toEmbedding := by rfl

/-- Characterization of `S ∈ aps X` inside the subtype `X`. -/
theorem mem_aps_iff_subtype_mem_aps_univ (X S : Finset α) :
    S ∈ aps X ↔ ∃ _ : S ⊆ X, S.subtype (· ∈ X) ∈ aps (Finset.univ : Finset X) := by
  have hXmap : (Finset.univ : Finset X).map (OrderEmbedding.subtype (· ∈ X)).toEmbedding = X := by
    ext a
    simp
  have hsub : (OrderEmbedding.subtype (· ∈ X)).toEmbedding = Function.Embedding.subtype (· ∈ X) :=
    Function.Embedding.ext fun _ ↦ rfl
  constructor
  · intro hS
    have hSX : S ⊆ X := subset_of_mem_aps hS
    refine ⟨hSX, ?_⟩
    have hmem : S ∈ aps ((Finset.univ : Finset X).map
        (OrderEmbedding.subtype (· ∈ X)).toEmbedding) := hXmap.symm ▸ hS
    rw [aps_map (OrderEmbedding.subtype (· ∈ X)) Finset.univ, Finset.mem_image] at hmem
    rcases hmem with ⟨U, hU, hEq⟩
    have hUeq : U = S.subtype (· ∈ X) := by
      apply Finset.map_injective (OrderEmbedding.subtype (· ∈ X)).toEmbedding
      rw [hEq, hsub, Finset.subtype_map_of_mem (fun x hx ↦ hSX hx)]
    exact hUeq ▸ hU
  · rintro ⟨hSX, hU⟩
    rw [← hXmap, aps_map (OrderEmbedding.subtype (· ∈ X)) Finset.univ, Finset.mem_image]
    exact ⟨S.subtype (· ∈ X), hU, by rw [hsub, Finset.subtype_map_of_mem (fun x hx ↦ hSX hx)]⟩

private lemma orderEmbOfFin_cast {γ : Type*} [LinearOrder γ] {s : Finset γ} {k l : ℕ}
    (hk : s.card = k) (hl : s.card = l) (i : Fin k) (j : Fin l) (hij : i.val = j.val) :
    s.orderEmbOfFin hk i = s.orderEmbOfFin hl j := by
  simp only [Finset.orderEmbOfFin_apply, Fin.getElem_fin, hij]

/-- Canonical bijection between `{S : Finset α // S ∈ aps X}` and `{T : Finset β // T ∈ aps Y}`
whenever `X.card = Y.card`, induced by `Finset.orderIsoOfFin`. -/
def apsEquiv {X : Finset α} {Y : Finset β} (h : X.card = Y.card) :
    {S : Finset α // S ∈ aps X} ≃ {T : Finset β // T ∈ aps Y} :=
  let f : X ↪o β := ((X.orderIsoOfFin h).symm.toOrderEmbedding).trans (Y.orderEmbOfFin rfl)
  let g : Y ↪o α := ((Y.orderIsoOfFin h.symm).symm.toOrderEmbedding).trans (X.orderEmbOfFin rfl)
  have hf_univ : (Finset.univ : Finset X).map f.toEmbedding = Y := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding,
      RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding, Function.comp_apply, true_and, f]
    constructor
    · rintro ⟨x, rfl⟩
      exact Y.orderEmbOfFin_mem rfl _
    · intro hy
      refine ⟨X.orderIsoOfFin h ((Y.orderIsoOfFin rfl).symm ⟨y, hy⟩), ?_⟩
      simp only [OrderIso.symm_apply_apply, ← Y.coe_orderIsoOfFin_apply rfl,
        OrderIso.apply_symm_apply]
  have hg_univ : (Finset.univ : Finset Y).map g.toEmbedding = X := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding,
      RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding, Function.comp_apply, true_and, g]
    constructor
    · rintro ⟨y, rfl⟩
      exact X.orderEmbOfFin_mem rfl _
    · intro hx
      refine ⟨Y.orderIsoOfFin h.symm ((X.orderIsoOfFin rfl).symm ⟨x, hx⟩), ?_⟩
      simp only [OrderIso.symm_apply_apply, ← X.coe_orderIsoOfFin_apply rfl,
        OrderIso.apply_symm_apply]
  have hgf : ∀ x : X, g ⟨f x, by
      rw [← hf_univ]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ x)⟩ = x.val := by
    intro x
    let k : Fin Y.card := (X.orderIsoOfFin h).symm x
    have hfx : f x = Y.orderEmbOfFin h.symm (k.cast h.symm) := by
      change Y.orderEmbOfFin rfl k = Y.orderEmbOfFin h.symm (k.cast h.symm)
      exact orderEmbOfFin_cast rfl h.symm k (k.cast h.symm) rfl
    have hinv : (Y.orderIsoOfFin h.symm).symm ⟨f x, by
        rw [← hf_univ]
        exact Finset.mem_map_of_mem _ (Finset.mem_univ x)⟩ = k.cast h.symm := by
      apply (Y.orderIsoOfFin h.symm).injective
      ext
      simp only [OrderIso.apply_symm_apply, Y.coe_orderIsoOfFin_apply]
      exact hfx
    change X.orderEmbOfFin rfl ((Y.orderIsoOfFin h.symm).symm _) = x.val
    rw [hinv, orderEmbOfFin_cast rfl h (k.cast h.symm) k rfl, ← X.coe_orderIsoOfFin_apply h]
    simp [k]
  have hfg : ∀ y : Y, f ⟨g y, by
      rw [← hg_univ]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ y)⟩ = y.val := by
    intro y
    let k : Fin X.card := (Y.orderIsoOfFin h.symm).symm y
    have hgy : g y = X.orderEmbOfFin h (k.cast h) := by
      change X.orderEmbOfFin rfl k = X.orderEmbOfFin h (k.cast h)
      exact orderEmbOfFin_cast rfl h k (k.cast h) rfl
    have hinv : (X.orderIsoOfFin h).symm ⟨g y, by
        rw [← hg_univ]
        exact Finset.mem_map_of_mem _ (Finset.mem_univ y)⟩ = k.cast h := by
      apply (X.orderIsoOfFin h).injective
      ext
      simp only [OrderIso.apply_symm_apply, X.coe_orderIsoOfFin_apply]
      exact hgy
    change Y.orderEmbOfFin rfl ((X.orderIsoOfFin h).symm _) = y.val
    rw [hinv, orderEmbOfFin_cast rfl h.symm (k.cast h) k rfl, ← Y.coe_orderIsoOfFin_apply h.symm]
    simp [k]
  { toFun := fun S ↦ ⟨(S.val.subtype (· ∈ X)).map f.toEmbedding, by
      rw [← hf_univ, aps_map f Finset.univ]
      exact Finset.mem_image_of_mem _ ((mem_aps_iff_subtype_mem_aps_univ X S.val).mp S.property).2⟩
    invFun := fun T ↦ ⟨(T.val.subtype (· ∈ Y)).map g.toEmbedding, by
      rw [← hg_univ, aps_map g Finset.univ]
      exact Finset.mem_image_of_mem _ ((mem_aps_iff_subtype_mem_aps_univ Y T.val).mp T.property).2⟩
    left_inv := fun S ↦ Subtype.ext (by
      ext x
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mem_subtype]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with ⟨x', hx', hfx'⟩
        have hy_eq : y = ⟨f x', by
            rw [← hf_univ]
            exact Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩ := Subtype.ext hfx'.symm
        rw [hy_eq, hgf x']
        exact hx'
      · intro hxS
        have hxX : x ∈ X := subset_of_mem_aps S.property hxS
        have hfxY : f ⟨x, hxX⟩ ∈ Y := by
          rw [← hf_univ]
          exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
        exact ⟨⟨f ⟨x, hxX⟩, hfxY⟩, ⟨⟨x, hxX⟩, hxS, rfl⟩, hgf ⟨x, hxX⟩⟩)
    right_inv := fun T ↦ Subtype.ext (by
      ext y
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mem_subtype]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hx with ⟨y', hy', hgy'⟩
        have hx_eq : x = ⟨g y', by
            rw [← hg_univ]
            exact Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩ := Subtype.ext hgy'.symm
        rw [hx_eq, hfg y']
        exact hy'
      · intro hyT
        have hyY : y ∈ Y := subset_of_mem_aps T.property hyT
        have hgyX : g ⟨y, hyY⟩ ∈ X := by
          rw [← hg_univ]
          exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
        exact ⟨⟨g ⟨y, hyY⟩, hgyX⟩, ⟨⟨y, hyY⟩, hyT, rfl⟩, hfg ⟨y, hyY⟩⟩) }

@[simp] theorem apsEquiv_apply {X : Finset α} {Y : Finset β} (h : X.card = Y.card)
    (S : {S : Finset α // S ∈ aps X}) :
    (apsEquiv h S).val =
      (S.val.subtype (· ∈ X)).map
        (((X.orderIsoOfFin h).symm.toOrderEmbedding).trans (Y.orderEmbOfFin rfl)).toEmbedding := by
  rfl

@[simp] theorem apsEquiv_symm_apply {X : Finset α} {Y : Finset β} (h : X.card = Y.card)
    (T : {T : Finset β // T ∈ aps Y}) :
    ((apsEquiv h).symm T).val = (T.val.subtype (· ∈ Y)).map
        (((Y.orderIsoOfFin h.symm).symm.toOrderEmbedding).trans
          (X.orderEmbOfFin rfl)).toEmbedding := by
  rfl

/-- The number of admissible pinnacle sets of a finite linearly ordered set `X` depends only on
the cardinality `X.card`. -/
theorem card_aps_eq_of_card_eq {X : Finset α} {Y : Finset β} (h : X.card = Y.card) :
    (aps X).card = (aps Y).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (apsEquiv h)

/-- On `Finset.univ : Finset (Fin n)`, admissible pinnacle sets are precisely the peak value sets
`σ.peakValSet` of permutations `σ : Equiv.Perm (Fin n)`. -/
theorem aps_univ_fin (n : ℕ) (S : Finset (Fin n)) :
    S ∈ aps (Finset.univ : Finset (Fin n)) ↔ ∃ σ : Equiv.Perm (Fin n), σ.peakValSet = S := by
  rw [mem_aps_iff_exists_list]
  constructor
  · rintro ⟨w, hw, hw_univ, rfl⟩
    have hw_mem : ∀ x : Fin n, x ∈ w := fun x ↦
      List.mem_toFinset.mp (hw_univ ▸ Finset.mem_univ x)
    have hw_perm : w.Perm (List.finRange n) :=
      (List.perm_ext_iff_of_nodup hw (List.nodup_finRange n)).mpr fun x ↦
        ⟨fun _ ↦ List.mem_finRange x, fun _ ↦ hw_mem x⟩
    refine ⟨Equiv.Perm.ofWord w hw_perm, ?_⟩
    rw [← Equiv.Perm.toFinset_peakWord, Equiv.Perm.peakWord_eq_toWord_peakWord,
      Equiv.Perm.toWord_ofWord, PaperLib.List.pinnacleSet_def]
  · rintro ⟨σ, rfl⟩
    refine ⟨σ.toWord, σ.nodup_toWord, ?_, ?_⟩
    · ext x
      simp [Equiv.Perm.mem_toWord]
    · rw [PaperLib.List.pinnacleSet_def, ← Equiv.Perm.peakWord_eq_toWord_peakWord,
        Equiv.Perm.toFinset_peakWord]

end Transport

end GenericAPS

/-! ### Non-vacuity and non-tautology witnesses -/

section PinnacleSetBasicWitnesses

private theorem aps_witnesses_int :
    ({4, 100} : Finset ℤ) ∈ aps ({-2, 0, 4, 5, 100} : Finset ℤ) ∧
      ({5, 100} : Finset ℤ) ∈ aps ({-2, 0, 4, 5, 100} : Finset ℤ) ∧
      ({0} : Finset ℤ) ∉ aps ({-2, 0, 4, 5, 100} : Finset ℤ) ∧
      ({-2} : Finset ℤ) ∉ aps ({-2, 0, 4, 5, 100} : Finset ℤ) ∧
      ({4, 5} : Finset ℤ) ∉ aps ({-2, 0, 4, 5, 100} : Finset ℤ) ∧
      aps ({-2, 0, 4, 5, 100} : Finset ℤ) = {∅, {4}, {5}, {100}, {4, 100}, {5, 100}} ∧
      (aps ({-2, 0, 4, 5, 100} : Finset ℤ)).card = 6 := by
  let X : Finset ℤ := {-2, 0, 4, 5, 100}
  have h1 : ({4, 100} : Finset ℤ) ∈ aps X := by
    rw [mem_aps_iff]
    refine ⟨by decide, fun s hs ↦ ?_⟩
    fin_cases hs <;> decide
  have h2 : ({5, 100} : Finset ℤ) ∈ aps X := by
    rw [mem_aps_iff]
    refine ⟨by decide, fun s hs ↦ ?_⟩
    fin_cases hs <;> decide
  have h3 : ({0} : Finset ℤ) ∉ aps X := by
    rw [mem_aps_iff]
    rintro ⟨_, hb⟩
    have := hb 0 (by simp)
    revert this; decide
  have h4 : ({-2} : Finset ℤ) ∉ aps X := by
    rw [mem_aps_iff]
    rintro ⟨_, hb⟩
    have := hb (-2) (by simp)
    revert this; decide
  have h5 : ({4, 5} : Finset ℤ) ∉ aps X := by
    rw [mem_aps_iff]
    rintro ⟨_, hb⟩
    have := hb 5 (by simp)
    revert this; decide
  have hEq : aps X = {∅, {4}, {5}, {100}, {4, 100}, {5, 100}} := by
    ext S
    rw [mem_aps_iff]
    constructor
    · rintro ⟨hSX, hb⟩
      have hpow : S ∈ X.powerset := Finset.mem_powerset.mpr hSX
      revert hb
      fin_cases hpow <;> decide
    · intro hS
      fin_cases hS
      · exact ⟨by decide, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      · exact ⟨by decide, fun s hs ↦ by fin_cases hs; decide⟩
      · exact ⟨by decide, fun s hs ↦ by fin_cases hs; decide⟩
      · exact ⟨by decide, fun s hs ↦ by fin_cases hs; decide⟩
      · exact ⟨by decide, fun s hs ↦ by fin_cases hs <;> decide⟩
      · exact ⟨by decide, fun s hs ↦ by fin_cases hs <;> decide⟩
  refine ⟨h1, h2, h3, h4, h5, hEq, ?_⟩
  rw [hEq]
  decide

private theorem aps_witnesses_nat :
    ({5} : Finset ℕ) ∈ aps ({1, 3, 5} : Finset ℕ) ∧
      ({1} : Finset ℕ) ∉ aps ({1, 3, 5} : Finset ℕ) ∧
      ({3} : Finset ℕ) ∉ aps ({1, 3, 5} : Finset ℕ) ∧
      PaperLib.List.pinnacleSet ([1, 5, 3] : List ℕ) = {5} := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · rw [mem_aps_iff]
    refine ⟨by decide, fun s hs ↦ ?_⟩
    fin_cases hs
    decide
  · rw [mem_aps_iff]
    rintro ⟨_, hb⟩
    have := hb 1 (by simp)
    revert this; decide
  · rw [mem_aps_iff]
    rintro ⟨_, hb⟩
    have := hb 3 (by simp)
    revert this; decide

end PinnacleSetBasicWitnesses

end PaperLib.Finset
