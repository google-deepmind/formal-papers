module

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

/-!
# Permutation Top and Peak Statistics, Refined Wilf-Equivalence, and Dumont Permutations

Canonical length-4 patterns `perm2143` and `perm1243`, word-level descent tops, ascent tops,
peaks, and peak words on linearly ordered lists, the one-line word equivalence between
`Equiv.Perm (Fin n)` and permutations of `List.finRange n`, ascent/descent-top/peak-set/peak-word
statistics on `Equiv.Perm (Fin n)` with their reversal dualities, Wilf-equivalence and
statistic-refined Wilf-equivalence, and Dumont permutations of the first kind.

## Main declarations

- `PatternPerm.perm2143`, `PatternPerm.perm1243`, dihedral identities (`reverse_perm3412`..
  `inv_perm2143`), 4-index characterizations, and `Equiv.Perm.avoidsPattern_mul_revPerm_perm*`.
- `List.IsDescentTop`, `List.IsAscentTop`, `List.IsPeakAt`, `List.peakWord`, reversal dualities,
  `List.mem_peakWord_iff_of_nodup`, and `List.nodup_peakWord`.
- `Equiv.Perm.toWord`, `Equiv.Perm.ofWord`, `Equiv.Perm.wordEquivPerm`, `toWord_mul_revPerm`,
  `IsAscentAt`, `ascentSet`, `ascentCount`, `descentTopSet`, `ascentTopSet`, `IsPeakAt`,
  `peakValSet`, `peakWord`, peak-intersection and reversal identities.
- `PatternPerm.IsWilfEquivalent`, `PatternPerm.IsStatWilfEquivalent`,
  `Equiv.Perm.IsDumontFirstKind`, `Equiv.Perm.dumontFirstKindAvoiding`,
  `Equiv.Perm.dumontFirstKindAvoidingEquivOfEquiv`, `card_dumontFirstKindAvoiding_eq_of_equiv`.

## References

* Toufik Mansour, Reza Rastegar, *Pattern occurrences in $k$-ary words revisited: a few new and
  old observations*, arXiv:2102.00443 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

private lemma exists_quad_rev_iff {n : ℕ} {P : Fin n → Fin n → Fin n → Fin n → Prop} :
    (∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ P i.rev j.rev k.rev l.rev) ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ P l k j i := by
  refine ⟨fun ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ ⟨l.rev, k.rev, j.rev, i.rev,
      Fin.rev_lt_rev.mpr hkl, Fin.rev_lt_rev.mpr hjk, Fin.rev_lt_rev.mpr hij, hp⟩,
    fun ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ ⟨l.rev, k.rev, j.rev, i.rev, Fin.rev_lt_rev.mpr hkl,
      Fin.rev_lt_rev.mpr hjk, Fin.rev_lt_rev.mpr hij, by simpa only [Fin.rev_rev] using hp⟩⟩

private lemma finRange_filter_map_cast {α : Type*} {n m : ℕ} (h : n = m)
    (p : Fin n → Bool) (f : Fin n → α) :
    ((List.finRange n).filter p).map f =
      ((List.finRange m).filter (fun i ↦ p (i.cast h.symm))).map (fun i ↦ f (i.cast h.symm)) := by
  subst h; rfl

/-! ### Canonical length-4 patterns `2143` and `1243` -/

namespace PatternPerm

section Patterns2143And1243

/-- The permutation `2143` of size `4` (`0 ↦ 1, 1 ↦ 0, 2 ↦ 3, 3 ↦ 2`). -/
def perm2143 : PatternPerm := ofList [2, 1, 4, 3] (by decide) (by decide) (by decide)

/-- The permutation `1243` of size `4` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 3, 3 ↦ 2`). -/
def perm1243 : PatternPerm := ofList [1, 2, 4, 3] (by decide) (by decide) (by decide)

@[simp, grind =] theorem size_perm2143 : perm2143.size = 4 := rfl

@[simp, grind =] theorem size_perm1243 : perm1243.size = 4 := rfl

/-- Entry values of the pattern `perm2143`. -/
theorem val_perm_perm2143 (i : Fin 4) :
    (perm2143.perm i).val = ([1, 0, 3, 2] : List ℕ)[i.val] := by fin_cases i <;> rfl

/-- Entry values of the pattern `perm1243`. -/
theorem val_perm_perm1243 (i : Fin 4) :
    (perm1243.perm i).val = ([0, 1, 3, 2] : List ℕ)[i.val] := by fin_cases i <;> rfl

@[simp, grind =] theorem reverse_perm3412 : perm3412.reverse = perm2143 := by decide

@[simp, grind =] theorem reverse_perm2143 : perm2143.reverse = perm3412 := by decide

@[simp, grind =] theorem complement_perm3412 : perm3412.complement = perm2143 := by decide

@[simp, grind =] theorem complement_perm2143 : perm2143.complement = perm3412 := by decide

@[simp, grind =] theorem reverse_perm3421 : perm3421.reverse = perm1243 := by decide

@[simp, grind =] theorem reverse_perm1243 : perm1243.reverse = perm3421 := by decide

@[simp, grind =] theorem inv_perm2143 : perm2143.inv = perm2143 := by decide

/-- `2143` is contained in `π` iff there exist `i < j < k < l` with
`π(j) < π(i) < π(l) < π(k)`. -/
theorem perm2143_le_iff (π : PatternPerm) :
    perm2143 ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm j < π.perm i ∧ π.perm i < π.perm l ∧ π.perm l < π.perm k := by
  rw [← reverse_perm3412, ← le_reverse_iff, perm3412_le_iff]
  exact exists_quad_rev_iff
    (P := fun a b c d ↦ π.perm c < π.perm d ∧ π.perm d < π.perm a ∧ π.perm a < π.perm b)

theorem avoids_perm2143_iff (π : PatternPerm) :
    π.Avoids perm2143 ↔
      ∀ i j k l : Fin π.size, i < j → j < k → k < l →
        ¬ (π.perm j < π.perm i ∧ π.perm i < π.perm l ∧ π.perm l < π.perm k) :=
  (avoids_iff.trans (perm2143_le_iff π).not).trans not_exists_quad

/-- `1243` is contained in `π` iff there exist `i < j < k < l` with
`π(i) < π(j) < π(l) < π(k)`. -/
theorem perm1243_le_iff (π : PatternPerm) :
    perm1243 ≤ π ↔
      ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
        π.perm i < π.perm j ∧ π.perm j < π.perm l ∧ π.perm l < π.perm k := by
  rw [← reverse_perm3421, ← le_reverse_iff, perm3421_le_iff]
  exact exists_quad_rev_iff
    (P := fun a b c d ↦ π.perm d < π.perm c ∧ π.perm c < π.perm a ∧ π.perm a < π.perm b)

theorem avoids_perm1243_iff (π : PatternPerm) :
    π.Avoids perm1243 ↔
      ∀ i j k l : Fin π.size, i < j → j < k → k < l →
        ¬ (π.perm i < π.perm j ∧ π.perm j < π.perm l ∧ π.perm l < π.perm k) :=
  (avoids_iff.trans (perm1243_le_iff π).not).trans not_exists_quad

end Patterns2143And1243

end PatternPerm

namespace Equiv.Perm

section Patterns2143And1243

private lemma containsPattern_lift_exists {n : ℕ} {ω : Perm (Fin n)} {π : PatternPerm}
    {P : Fin n → Prop} (hpos : ∀ hn : 0 < n, π ≤ PatternPerm.ofPerm hn ω ↔ ∃ i, P i) :
    ω.ContainsPattern π ↔ ∃ i, P i := by
  by_cases hn : 0 < n
  · rw [containsPattern_iff_le_ofPerm hn, hpos hn]
  · exact ⟨fun ⟨h, _⟩ ↦ absurd h hn, fun ⟨i, _⟩ ↦ absurd ((Nat.zero_le _).trans_lt i.isLt) hn⟩

theorem containsPattern_perm2143_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm2143 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω j < ω i ∧ ω i < ω l ∧ ω l < ω k :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm2143_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm2143_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm2143 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω j < ω i ∧ ω i < ω l ∧ ω l < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm2143_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm1243_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern PatternPerm.perm1243 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω i < ω j ∧ ω j < ω l ∧ ω l < ω k :=
  containsPattern_lift_exists fun hn ↦ PatternPerm.perm1243_le_iff (PatternPerm.ofPerm hn ω)

theorem avoidsPattern_perm1243_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm1243 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω i < ω j ∧ ω j < ω l ∧ ω l < ω k) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm1243_iff ω).not.trans not_exists_quad)

/-- Reversing `ω` avoids `3412` iff `ω` avoids `2143`. -/
theorem avoidsPattern_mul_revPerm_perm3412 {n : ℕ} (ω : Perm (Fin n)) :
    (ω * Fin.revPerm).AvoidsPattern PatternPerm.perm3412 ↔ ω.AvoidsPattern PatternPerm.perm2143 :=
  by rw [avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm3412]

/-- Reversing `ω` avoids `2143` iff `ω` avoids `3412`. -/
theorem avoidsPattern_mul_revPerm_perm2143 {n : ℕ} (ω : Perm (Fin n)) :
    (ω * Fin.revPerm).AvoidsPattern PatternPerm.perm2143 ↔ ω.AvoidsPattern PatternPerm.perm3412 :=
  by rw [avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm2143]

/-- Reversing `ω` avoids `3421` iff `ω` avoids `1243`. -/
theorem avoidsPattern_mul_revPerm_perm3421 {n : ℕ} (ω : Perm (Fin n)) :
    (ω * Fin.revPerm).AvoidsPattern PatternPerm.perm3421 ↔ ω.AvoidsPattern PatternPerm.perm1243 :=
  by rw [avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm3421]

/-- Reversing `ω` avoids `1243` iff `ω` avoids `3421`. -/
theorem avoidsPattern_mul_revPerm_perm1243 {n : ℕ} (ω : Perm (Fin n)) :
    (ω * Fin.revPerm).AvoidsPattern PatternPerm.perm1243 ↔ ω.AvoidsPattern PatternPerm.perm3421 :=
  by rw [avoidsPattern_mul_revPerm_iff, PatternPerm.reverse_perm1243]

end Patterns2143And1243

end Equiv.Perm

/-! ### Word-level descent tops, ascent tops, peaks, and peak words -/

namespace List

section WordTopStatistics

variable {α : Type*} [LinearOrder α]

/-- An element `v` is a descent top of `w` when `k + 1 < w.length`, `w[k] = v`, and
`w[k + 1] < w[k]` for some `k`. -/
def IsDescentTop (w : List α) (v : α) : Prop :=
  ∃ (k : ℕ) (h : k + 1 < w.length), w[k] = v ∧ w[k + 1] < w[k]

theorem isDescentTop_def (w : List α) (v : α) :
    w.IsDescentTop v ↔ ∃ (k : ℕ) (h : k + 1 < w.length), w[k] = v ∧ w[k + 1] < w[k] := Iff.rfl

@[simp] theorem not_isDescentTop_nil (v : α) : ¬ ([] : List α).IsDescentTop v :=
  fun ⟨_, h, _⟩ ↦ Nat.not_lt_zero _ h

@[simp] theorem not_isDescentTop_singleton (a v : α) : ¬ [a].IsDescentTop v := by
  rintro ⟨_, h, _⟩; simp at h

/-- An element `v` is an ascent top of `w` when `k + 1 < w.length`, `w[k + 1] = v`, and
`w[k] < w[k + 1]` for some `k`. -/
def IsAscentTop (w : List α) (v : α) : Prop :=
  ∃ (k : ℕ) (h : k + 1 < w.length), w[k + 1] = v ∧ w[k] < w[k + 1]

theorem isAscentTop_def (w : List α) (v : α) :
    w.IsAscentTop v ↔ ∃ (k : ℕ) (h : k + 1 < w.length), w[k + 1] = v ∧ w[k] < w[k + 1] := Iff.rfl

@[simp] theorem not_isAscentTop_nil (v : α) : ¬ ([] : List α).IsAscentTop v :=
  fun ⟨_, h, _⟩ ↦ Nat.not_lt_zero _ h

@[simp] theorem not_isAscentTop_singleton (a v : α) : ¬ [a].IsAscentTop v := by
  rintro ⟨_, h, _⟩; simp at h

/-- Position `k` is a peak of `w` when `0 < k`, `k + 1 < w.length`, `w[k - 1] < w[k]`, and
`w[k + 1] < w[k]`. -/
def IsPeakAt (w : List α) (k : ℕ) : Prop :=
  ∃ (h1 : 0 < k) (h2 : k + 1 < w.length), w[k - 1] < w[k] ∧ w[k + 1] < w[k]

theorem isPeakAt_def (w : List α) (k : ℕ) :
    w.IsPeakAt k ↔ ∃ (h1 : 0 < k) (h2 : k + 1 < w.length), w[k - 1] < w[k] ∧ w[k + 1] < w[k] :=
  Iff.rfl

/-- Computable decidability of `List.IsPeakAt`. -/
instance instDecidableIsPeakAt (w : List α) (k : ℕ) : Decidable (w.IsPeakAt k) :=
  if h1 : 0 < k then
    if h2 : k + 1 < w.length then
      decidable_of_iff (w[k - 1] < w[k] ∧ w[k + 1] < w[k])
        ⟨fun h ↦ ⟨h1, h2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    else isFalse fun ⟨_, h2', _⟩ ↦ h2 h2'
  else isFalse fun ⟨h1', _⟩ ↦ h1 h1'

@[simp] theorem not_isPeakAt_zero (w : List α) : ¬ w.IsPeakAt 0 :=
  fun ⟨h1, _⟩ ↦ Nat.lt_irrefl 0 h1

/-- The peak word of `w`, consisting of all peak values `w[k]` (for `k` satisfying `w.IsPeakAt k`)
read from left to right. -/
def peakWord (w : List α) : List α :=
  ((List.finRange w.length).filter (fun i ↦ decide (w.IsPeakAt i.val))).map (fun i ↦ w[i.val])

theorem peakWord_def (w : List α) :
    w.peakWord =
      ((List.finRange w.length).filter (fun i ↦ decide (w.IsPeakAt i.val))).map
        (fun i ↦ w[i.val]) := rfl

@[simp, grind =] theorem peakWord_nil : ([] : List α).peakWord = [] := rfl

@[simp, grind =] theorem peakWord_singleton (a : α) : [a].peakWord = [] := by
  simp [peakWord_def, List.finRange_succ]

theorem mem_peakWord_iff (w : List α) (v : α) :
    v ∈ w.peakWord ↔ ∃ (k : ℕ) (hk : k < w.length), w.IsPeakAt k ∧ w[k] = v := by
  simp only [peakWord_def, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨fun ⟨i, hp, hv⟩ ↦ ⟨i.val, i.isLt, hp, hv⟩, fun ⟨k, hk, hp, hv⟩ ↦ ⟨⟨k, hk⟩, hp, hv⟩⟩

/-- Reversing a word exchanges descent tops and ascent tops. -/
@[simp, grind =] theorem isDescentTop_reverse_iff (w : List α) (v : α) :
    w.reverse.IsDescentTop v ↔ w.IsAscentTop v := by
  constructor
  · rintro ⟨k, hk, hv, hlt⟩; rw [List.length_reverse] at hk
    have h1 : w.length - 1 - k = w.length - 2 - k + 1 := by omega
    have h2 : w.length - 1 - (k + 1) = w.length - 2 - k := by omega
    exact ⟨w.length - 2 - k, by omega, by simpa only [List.getElem_reverse, h1] using hv,
      by simpa only [List.getElem_reverse, h1, h2] using hlt⟩
  · rintro ⟨k, hk, hv, hlt⟩
    have h1 : w.length - 1 - (w.length - 2 - k) = k + 1 := by omega
    have h2 : w.length - 1 - (w.length - 2 - k + 1) = k := by omega
    exact ⟨w.length - 2 - k, by rw [List.length_reverse]; omega,
      by simpa only [List.getElem_reverse, h1] using hv,
      by simpa only [List.getElem_reverse, h1, h2] using hlt⟩

/-- Reversing a word exchanges ascent tops and descent tops. -/
@[simp, grind =] theorem isAscentTop_reverse_iff (w : List α) (v : α) :
    w.reverse.IsAscentTop v ↔ w.IsDescentTop v := by
  simpa only [List.reverse_reverse] using (isDescentTop_reverse_iff w.reverse v).symm

private lemma isPeakAt_reverse_of {w : List α} {k : ℕ} (h : w.reverse.IsPeakAt k) :
    w.IsPeakAt (w.length - (k + 1)) := by
  rcases h with ⟨h1, h2, hlt1, hlt2⟩; rw [List.length_reverse] at h2
  have ha : w.length - 1 - (k + 1) = w.length - (k + 1) - 1 := by omega
  have hb : w.length - 1 - (k - 1) = w.length - (k + 1) + 1 := by omega
  have hc : w.length - 1 - k = w.length - (k + 1) := by omega
  exact ⟨by omega, by omega, by simpa only [List.getElem_reverse, ha, hc] using hlt2,
    by simpa only [List.getElem_reverse, hb, hc] using hlt1⟩

private lemma isPeakAt_reverse_iff (w : List α) {k : ℕ} (hk : k < w.length) :
    w.reverse.IsPeakAt k ↔ w.IsPeakAt (w.length - (k + 1)) :=
  ⟨isPeakAt_reverse_of, fun h ↦ by
    have hr := isPeakAt_reverse_of (w := w.reverse) (by simpa only [List.reverse_reverse] using h)
    have hidx : w.reverse.length - (w.length - (k + 1) + 1) = k := by
      rw [List.length_reverse]; omega
    rwa [hidx] at hr⟩

private lemma reverse_finRange_eq_map_rev (n : ℕ) :
    (List.finRange n).reverse = (List.finRange n).map Fin.rev := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.getElem_reverse, List.getElem_finRange, List.length_finRange, List.getElem_map]
  refine Fin.ext ?_; simp only [Fin.val_cast, Fin.val_rev]; omega

/-- The peak word of `w.reverse` is the reversal of `w.peakWord`. -/
@[simp, grind =] theorem peakWord_reverse (w : List α) :
    w.reverse.peakWord = w.peakWord.reverse := by
  rw [peakWord_def, peakWord_def,
    finRange_filter_map_cast (List.length_reverse (as := w)),
    ← List.map_reverse, ← List.filter_reverse, reverse_finRange_eq_map_rev,
    List.filter_map, List.map_map]
  have hfilt :
      (List.finRange w.length).filter
          (fun i ↦ decide (w.reverse.IsPeakAt (i.cast (List.length_reverse (as := w)).symm).val)) =
        (List.finRange w.length).filter (fun i ↦ decide (w.IsPeakAt i.rev.val)) :=
    List.filter_congr fun i _ ↦ by
      simp only [Fin.val_cast, decide_eq_decide, Fin.val_rev]; exact isPeakAt_reverse_iff w i.isLt
  rw [hfilt]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, Fin.val_cast, List.getElem_reverse, Fin.val_rev]; congr 1; omega

/-- In a duplicate-free word `w`, an element lies in `w.peakWord` iff it is both a descent top
and an ascent top of `w`. -/
theorem mem_peakWord_iff_of_nodup {w : List α} (hw : w.Nodup) (v : α) :
    v ∈ w.peakWord ↔ w.IsDescentTop v ∧ w.IsAscentTop v := by
  rw [mem_peakWord_iff]
  constructor
  · rintro ⟨k, _, ⟨h1, h2, hlt1, hlt2⟩, rfl⟩
    have hk : k - 1 + 1 = k := by omega
    exact ⟨⟨k, h2, rfl, hlt2⟩, ⟨k - 1, by omega, by simp only [hk], by simpa only [hk] using hlt1⟩⟩
  · rintro ⟨⟨k₁, hk₁, rfl, hdesc⟩, ⟨k₂, hk₂, heq, hasc⟩⟩
    have hidx : k₂ + 1 = k₁ := hw.getElem_inj_iff.mp heq
    subst hidx
    exact ⟨k₂ + 1, by omega, ⟨Nat.succ_pos _, hk₁, by simpa only [Nat.add_sub_cancel] using hasc,
      hdesc⟩, rfl⟩

/-- The peak word of a duplicate-free word is duplicate-free. -/
theorem nodup_peakWord {w : List α} (hw : w.Nodup) : w.peakWord.Nodup := by
  rw [peakWord_def]
  exact ((List.nodup_finRange w.length).filter _).map fun _ _ hij ↦
    Fin.ext (hw.getElem_inj_iff.mp hij)

end WordTopStatistics

end List

/-! ### One-line word bridge and permutation top/peak statistics -/

namespace Equiv.Perm

section OneLineWord

variable {n : ℕ}

/-- The one-line word `[ω 0, ω 1, ..., ω (n - 1)]` of a permutation `ω : Perm (Fin n)`. -/
def toWord (ω : Perm (Fin n)) : List (Fin n) := (List.finRange n).map ω

theorem toWord_def (ω : Perm (Fin n)) : ω.toWord = (List.finRange n).map ω := rfl

@[simp, grind =] theorem length_toWord (ω : Perm (Fin n)) : ω.toWord.length = n := by
  simp [toWord_def]

@[simp, grind =] theorem getElem_toWord (ω : Perm (Fin n)) (i : ℕ) (hi : i < ω.toWord.length) :
    ω.toWord[i] = ω ⟨i, ω.length_toWord ▸ hi⟩ := by simp [toWord_def]

/-- The one-line word `ω.toWord` is duplicate-free. -/
theorem nodup_toWord (ω : Perm (Fin n)) : ω.toWord.Nodup := (List.nodup_finRange n).map ω.injective

@[simp] theorem mem_toWord (ω : Perm (Fin n)) (x : Fin n) : x ∈ ω.toWord := by
  rw [toWord_def, List.mem_map]; exact ⟨ω.symm x, List.mem_finRange _, ω.apply_symm_apply x⟩

/-- The one-line word `ω.toWord` is a list permutation of `List.finRange n`. -/
theorem perm_toWord_finRange (ω : Perm (Fin n)) : ω.toWord.Perm (List.finRange n) :=
  (List.perm_ext_iff_of_nodup ω.nodup_toWord (List.nodup_finRange n)).mpr fun _ ↦ by
    simp [mem_toWord]

/-- Passing to the one-line word is injective on `Perm (Fin n)`. -/
theorem toWord_injective : Function.Injective (toWord (n := n)) := fun ω₁ ω₂ h ↦
  Equiv.ext fun i ↦ by
    have hi : i.val < ω₁.toWord.length := by simp
    have hq := congrArg (fun l : List (Fin n) ↦ l[i.val]?) h
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi),
      Option.some.injEq, getElem_toWord, Fin.eta] using hq

/-- Precomposing with `Fin.revPerm` reverses the one-line word. -/
@[simp, grind =] theorem toWord_mul_revPerm (ω : Perm (Fin n)) :
    (ω * Fin.revPerm).toWord = ω.toWord.reverse := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [getElem_toWord, List.getElem_reverse, getElem_toWord]
  simp only [Perm.mul_apply, Fin.revPerm_apply, length_toWord]
  congr 1; exact Fin.ext (by simp only [Fin.val_rev]; omega)

/-- Reconstruct a permutation `Perm (Fin n)` from a list permutation `w` of `List.finRange n`. -/
def ofWord (w : List (Fin n)) (hw : w.Perm (List.finRange n)) : Perm (Fin n) :=
  have hlen : w.length = n := hw.length_eq.trans List.length_finRange
  have hnodup : w.Nodup := hw.nodup_iff.mpr (List.nodup_finRange n)
  have hmem : ∀ v : Fin n, v ∈ w := fun v ↦ hw.mem_iff.mpr (List.mem_finRange v)
  { toFun := fun i ↦ w[i.val]'(i.isLt.trans_eq hlen.symm)
    invFun := fun v ↦ ⟨w.idxOf v, (List.idxOf_lt_length_iff.mpr (hmem v)).trans_eq hlen⟩
    left_inv := fun i ↦ Fin.ext (hnodup.idxOf_getElem i.val (i.isLt.trans_eq hlen.symm))
    right_inv := fun v ↦ List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem v)) }

@[simp, grind =] theorem ofWord_apply (w : List (Fin n)) (hw : w.Perm (List.finRange n))
    (i : Fin n) :
    ofWord w hw i = w[i.val]'(i.isLt.trans_eq (hw.length_eq.trans List.length_finRange).symm) := rfl

@[simp, grind =] theorem toWord_ofWord (w : List (Fin n)) (hw : w.Perm (List.finRange n)) :
    (ofWord w hw).toWord = w := by
  have hlen : w.length = n := hw.length_eq.trans List.length_finRange
  refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
  rw [getElem_toWord, ofWord_apply]

@[simp, grind =] theorem ofWord_toWord (ω : Perm (Fin n)) :
    ofWord ω.toWord ω.perm_toWord_finRange = ω :=
  toWord_injective (toWord_ofWord ω.toWord ω.perm_toWord_finRange)

/-- Index-wise equality `(ofWord w hw).toWord[i] = w[i]` for `i < n`. -/
theorem getElem_toWord_ofWord (w : List (Fin n)) (hw : w.Perm (List.finRange n))
    (i : ℕ) (hi : i < n) :
    (ofWord w hw).toWord[i]'(by rw [length_toWord]; exact hi) =
      w[i]'(hi.trans_eq (hw.length_eq.trans List.length_finRange).symm) := by
  rw [getElem_toWord, ofWord_apply]

/-- Canonical equivalence between `Perm (Fin n)` and list permutations of `List.finRange n`. -/
def wordEquivPerm (n : ℕ) : Perm (Fin n) ≃ {w : List (Fin n) // w.Perm (List.finRange n)} where
  toFun := fun ω ↦ ⟨ω.toWord, ω.perm_toWord_finRange⟩
  invFun := fun w ↦ ofWord w.val w.property
  left_inv := ofWord_toWord
  right_inv := fun w ↦ Subtype.ext (toWord_ofWord w.val w.property)

@[simp, grind =] theorem wordEquivPerm_apply (n : ℕ) (ω : Perm (Fin n)) :
    (wordEquivPerm n ω).val = ω.toWord := rfl

@[simp, grind =] theorem wordEquivPerm_symm_apply (n : ℕ)
    (w : {w : List (Fin n) // w.Perm (List.finRange n)}) :
    (wordEquivPerm n).symm w = ofWord w.val w.property := rfl

end OneLineWord

section AscentsAndTops

variable {n : ℕ}

/-- A permutation `ω : Perm (Fin n)` has an ascent at position `i : Fin n` if `i.val + 1 < n` and
`ω i < ω ⟨i.val + 1, h⟩`. -/
def IsAscentAt (ω : Perm (Fin n)) (i : Fin n) : Prop :=
  ∃ h : i.val + 1 < n, ω i < ω ⟨i.val + 1, h⟩

@[simp, grind =] theorem isAscentAt_iff (ω : Perm (Fin n)) (i : Fin n) :
    ω.IsAscentAt i ↔ ∃ h : i.val + 1 < n, ω i < ω ⟨i.val + 1, h⟩ := Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsAscentAt` (providing `DecidablePred ω.IsAscentAt`). -/
instance instDecidablePredIsAscentAt (ω : Perm (Fin n)) (i : Fin n) : Decidable (ω.IsAscentAt i) :=
  inferInstanceAs (Decidable (∃ h : i.val + 1 < n, ω i < ω ⟨i.val + 1, h⟩))

/-- The ascent finset `{i : Fin n | ω.IsAscentAt i}` of a permutation `ω : Perm (Fin n)`. -/
def ascentSet (ω : Perm (Fin n)) : Finset (Fin n) := Finset.univ.filter ω.IsAscentAt

theorem ascentSet_def (ω : Perm (Fin n)) : ω.ascentSet = Finset.univ.filter ω.IsAscentAt := rfl

@[simp, grind =] theorem mem_ascentSet_iff (ω : Perm (Fin n)) (i : Fin n) :
    i ∈ ω.ascentSet ↔ ω.IsAscentAt i := by simp [ascentSet_def]

@[simp, grind =] theorem ascentSet_zero (ω : Perm (Fin 0)) : ω.ascentSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =] theorem ascentSet_one (ω : Perm (Fin 1)) : ω.ascentSet = ∅ := by
  ext i; simp only [mem_ascentSet_iff, isAscentAt_iff, Finset.notMem_empty, iff_false, not_exists]
  intro h; omega

/-- The final position `Fin.last n` is never an ascent position. -/
theorem not_mem_ascentSet_last (ω : Perm (Fin (n + 1))) : Fin.last n ∉ ω.ascentSet := by
  simp [Fin.val_last]

theorem castSucc_mem_ascentSet_iff (ω : Perm (Fin (n + 1))) (j : Fin n) :
    j.castSucc ∈ ω.ascentSet ↔ ω j.castSucc < ω j.succ := by
  simp only [mem_ascentSet_iff, isAscentAt_iff, Fin.val_castSucc]
  exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨Nat.succ_lt_succ j.isLt, hlt⟩⟩

/-- The ascent count `|ω.ascentSet|` of a permutation `ω : Perm (Fin n)`. -/
def ascentCount (ω : Perm (Fin n)) : ℕ := ω.ascentSet.card

theorem ascentCount_def (ω : Perm (Fin n)) : ω.ascentCount = ω.ascentSet.card := rfl

@[simp, grind =] theorem ascentCount_zero (ω : Perm (Fin 0)) : ω.ascentCount = 0 := by
  simp [ascentCount_def]

@[simp, grind =] theorem ascentCount_one (ω : Perm (Fin 1)) : ω.ascentCount = 0 := by
  simp [ascentCount_def]

/-- The descent-top finset of `ω : Perm (Fin n)`, defined as the image of `ω.descentSet` under
`ω`. -/
def descentTopSet (ω : Perm (Fin n)) : Finset (Fin n) := ω.descentSet.image ω

theorem descentTopSet_def (ω : Perm (Fin n)) : ω.descentTopSet = ω.descentSet.image ω := rfl

@[simp, grind =] theorem mem_descentTopSet_iff (ω : Perm (Fin n)) (v : Fin n) :
    v ∈ ω.descentTopSet ↔
      ∃ (i : Fin n) (h : i.val + 1 < n), ω i = v ∧ ω ⟨i.val + 1, h⟩ < ω i := by
  simp only [descentTopSet_def, Finset.mem_image, mem_descentSet_iff, isDescentAt_iff]
  exact ⟨fun ⟨i, ⟨h, hlt⟩, hv⟩ ↦ ⟨i, h, hv, hlt⟩, fun ⟨i, h, hv, hlt⟩ ↦ ⟨i, ⟨h, hlt⟩, hv⟩⟩

/-- Membership in `ω.descentTopSet` coincides with `List.IsDescentTop` on `ω.toWord`. -/
theorem mem_descentTopSet_iff_toWord (ω : Perm (Fin n)) (v : Fin n) :
    v ∈ ω.descentTopSet ↔ ω.toWord.IsDescentTop v := by
  rw [mem_descentTopSet_iff, List.isDescentTop_def]
  refine ⟨fun ⟨i, h, hv, hlt⟩ ↦ ⟨i.val, by simpa using h, by simpa [getElem_toWord] using hv,
      by simpa [getElem_toWord] using hlt⟩, fun ⟨k, h, hv, hlt⟩ ↦ ?_⟩
  have hk : k + 1 < n := by simpa using h
  exact ⟨⟨k, Nat.lt_of_succ_lt hk⟩, hk, by simpa [getElem_toWord] using hv,
    by simpa [getElem_toWord] using hlt⟩

@[simp, grind =] theorem descentTopSet_zero (ω : Perm (Fin 0)) : ω.descentTopSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =] theorem descentTopSet_one (ω : Perm (Fin 1)) : ω.descentTopSet = ∅ := by
  simp [descentTopSet_def]

/-- The number of descent tops equals the descent count. -/
theorem card_descentTopSet (ω : Perm (Fin n)) : ω.descentTopSet.card = ω.descentCount := by
  rw [descentTopSet_def, Finset.card_image_of_injective _ ω.injective, descentCount_def]

/-- The ascent-top finset of `ω : Perm (Fin n)`, consisting of all values `ω (i + 1)` at ascents
`ω i < ω (i + 1)`. -/
def ascentTopSet (ω : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦
    ∃ (i : Fin n) (h : i.val + 1 < n), ω ⟨i.val + 1, h⟩ = v ∧ ω i < ω ⟨i.val + 1, h⟩

theorem ascentTopSet_def (ω : Perm (Fin n)) :
    ω.ascentTopSet =
      Finset.univ.filter fun v : Fin n ↦
        ∃ (i : Fin n) (h : i.val + 1 < n), ω ⟨i.val + 1, h⟩ = v ∧ ω i < ω ⟨i.val + 1, h⟩ := rfl

@[simp, grind =] theorem mem_ascentTopSet_iff (ω : Perm (Fin n)) (v : Fin n) :
    v ∈ ω.ascentTopSet ↔
      ∃ (i : Fin n) (h : i.val + 1 < n), ω ⟨i.val + 1, h⟩ = v ∧ ω i < ω ⟨i.val + 1, h⟩ := by
  simp [ascentTopSet_def]

/-- Membership in `ω.ascentTopSet` coincides with `List.IsAscentTop` on `ω.toWord`. -/
theorem mem_ascentTopSet_iff_toWord (ω : Perm (Fin n)) (v : Fin n) :
    v ∈ ω.ascentTopSet ↔ ω.toWord.IsAscentTop v := by
  rw [mem_ascentTopSet_iff, List.isAscentTop_def]
  refine ⟨fun ⟨i, h, hv, hlt⟩ ↦ ⟨i.val, by simpa using h, by simpa [getElem_toWord] using hv,
      by simpa [getElem_toWord] using hlt⟩, fun ⟨k, h, hv, hlt⟩ ↦ ?_⟩
  have hk : k + 1 < n := by simpa using h
  exact ⟨⟨k, Nat.lt_of_succ_lt hk⟩, hk, by simpa [getElem_toWord] using hv,
    by simpa [getElem_toWord] using hlt⟩

@[simp, grind =] theorem ascentTopSet_zero (ω : Perm (Fin 0)) : ω.ascentTopSet = ∅ :=
  Finset.eq_empty_of_isEmpty _

@[simp, grind =] theorem ascentTopSet_one (ω : Perm (Fin 1)) : ω.ascentTopSet = ∅ := by
  ext v; simp only [mem_ascentTopSet_iff, Finset.notMem_empty, iff_false, not_exists]
  intro i h; omega

end AscentsAndTops

section PeaksAndReversal

variable {n : ℕ}

/-- A permutation `ω : Perm (Fin n)` has a peak at position `i : Fin n` when `0 < i.val`,
`i.val + 1 < n`, `ω (i - 1) < ω i`, and `ω (i + 1) < ω i`. -/
def IsPeakAt (ω : Perm (Fin n)) (i : Fin n) : Prop :=
  0 < i.val ∧ ∃ h2 : i.val + 1 < n,
    ω ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ < ω i ∧ ω ⟨i.val + 1, h2⟩ < ω i

@[simp, grind =] theorem isPeakAt_iff (ω : Perm (Fin n)) (i : Fin n) :
    ω.IsPeakAt i ↔
      0 < i.val ∧ ∃ h2 : i.val + 1 < n,
        ω ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ < ω i ∧
          ω ⟨i.val + 1, h2⟩ < ω i := Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsPeakAt` (providing `DecidablePred ω.IsPeakAt`). -/
instance instDecidablePredIsPeakAt (ω : Perm (Fin n)) (i : Fin n) : Decidable (ω.IsPeakAt i) :=
  if h1 : 0 < i.val then
    if h2 : i.val + 1 < n then
      decidable_of_iff
        (ω ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ < ω i ∧
          ω ⟨i.val + 1, h2⟩ < ω i)
        ⟨fun h ↦ ⟨h1, h2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    else isFalse fun ⟨_, h2', _⟩ ↦ h2 h2'
  else isFalse fun ⟨h1', _⟩ ↦ h1 h1'

/-- `ω.IsPeakAt i` agrees with `List.IsPeakAt` on the one-line word `ω.toWord`. -/
theorem isPeakAt_iff_toWord (ω : Perm (Fin n)) (i : Fin n) :
    ω.IsPeakAt i ↔ ω.toWord.IsPeakAt i.val := by
  rw [isPeakAt_iff, List.isPeakAt_def]
  exact ⟨fun ⟨h1, h2, hlt1, hlt2⟩ ↦ ⟨h1, by simpa using h2, by simpa [getElem_toWord] using hlt1,
      by simpa [getElem_toWord] using hlt2⟩,
    fun ⟨h1, h2, hlt1, hlt2⟩ ↦ ⟨h1, by simpa using h2, by simpa [getElem_toWord] using hlt1,
      by simpa [getElem_toWord] using hlt2⟩⟩

/-- The finset of peak values `{ω i | ω.IsPeakAt i}` of a permutation `ω : Perm (Fin n)`. -/
def peakValSet (ω : Perm (Fin n)) : Finset (Fin n) := (Finset.univ.filter ω.IsPeakAt).image ω

theorem peakValSet_def (ω : Perm (Fin n)) :
    ω.peakValSet = (Finset.univ.filter ω.IsPeakAt).image ω := rfl

@[simp, grind =] theorem mem_peakValSet_iff (ω : Perm (Fin n)) (v : Fin n) :
    v ∈ ω.peakValSet ↔ ∃ i : Fin n, ω.IsPeakAt i ∧ ω i = v := by simp [peakValSet_def]

/-- The peak word of `ω : Perm (Fin n)`, listing all peak values `ω i` from left to right. -/
def peakWord (ω : Perm (Fin n)) : List (Fin n) :=
  ((List.finRange n).filter (fun i ↦ decide (ω.IsPeakAt i))).map ω

theorem peakWord_def (ω : Perm (Fin n)) :
    ω.peakWord = ((List.finRange n).filter (fun i ↦ decide (ω.IsPeakAt i))).map ω := rfl

/-- The peak word of `ω` coincides with the word-level peak word of `ω.toWord`. -/
theorem peakWord_eq_toWord_peakWord (ω : Perm (Fin n)) : ω.peakWord = ω.toWord.peakWord := by
  rw [peakWord_def, List.peakWord_def, finRange_filter_map_cast ω.length_toWord]
  have hfilt :
      (List.finRange n).filter (fun i ↦ decide (ω.IsPeakAt i)) =
        (List.finRange n).filter
          (fun i ↦ decide (ω.toWord.IsPeakAt (i.cast ω.length_toWord.symm).val)) :=
    List.filter_congr fun i _ ↦ by
      simp only [Fin.val_cast, decide_eq_decide]; exact isPeakAt_iff_toWord ω i
  rw [hfilt]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Fin.val_cast, getElem_toWord, Fin.eta]

@[simp, grind =] theorem toFinset_peakWord (ω : Perm (Fin n)) :
    ω.peakWord.toFinset = ω.peakValSet := by ext v; simp [peakWord_def, peakValSet_def]

/-- The peak word of a permutation is duplicate-free. -/
theorem nodup_peakWord (ω : Perm (Fin n)) : ω.peakWord.Nodup := by
  rw [peakWord_eq_toWord_peakWord]; exact List.nodup_peakWord ω.nodup_toWord

/-- The peak value set of a permutation equals the intersection of its descent-top and ascent-top
sets. -/
theorem peakValSet_eq_descentTopSet_inter_ascentTopSet (ω : Perm (Fin n)) :
    ω.peakValSet = ω.descentTopSet ∩ ω.ascentTopSet := by
  ext v
  rw [← toFinset_peakWord, List.mem_toFinset, peakWord_eq_toWord_peakWord,
    List.mem_peakWord_iff_of_nodup ω.nodup_toWord, Finset.mem_inter,
    mem_descentTopSet_iff_toWord, mem_ascentTopSet_iff_toWord]

/-- Reversal sends the descent-top set of `ω * Fin.revPerm` to the ascent-top set of `ω`. -/
@[simp, grind =] theorem descentTopSet_mul_revPerm (ω : Perm (Fin n)) :
    (ω * Fin.revPerm).descentTopSet = ω.ascentTopSet := by
  ext v; rw [mem_descentTopSet_iff_toWord, toWord_mul_revPerm, List.isDescentTop_reverse_iff,
    ← mem_ascentTopSet_iff_toWord]

/-- Reversal sends the ascent-top set of `ω * Fin.revPerm` to the descent-top set of `ω`. -/
@[simp, grind =] theorem ascentTopSet_mul_revPerm (ω : Perm (Fin n)) :
    (ω * Fin.revPerm).ascentTopSet = ω.descentTopSet := by
  ext v; rw [mem_ascentTopSet_iff_toWord, toWord_mul_revPerm, List.isAscentTop_reverse_iff,
    ← mem_descentTopSet_iff_toWord]

/-- Reversal preserves the peak value set. -/
@[simp, grind =] theorem peakValSet_mul_revPerm (ω : Perm (Fin n)) :
    (ω * Fin.revPerm).peakValSet = ω.peakValSet := by
  rw [peakValSet_eq_descentTopSet_inter_ascentTopSet, descentTopSet_mul_revPerm,
    ascentTopSet_mul_revPerm, Finset.inter_comm, ← peakValSet_eq_descentTopSet_inter_ascentTopSet]

/-- Reversal reverses the peak word. -/
@[simp, grind =] theorem peakWord_mul_revPerm (ω : Perm (Fin n)) :
    (ω * Fin.revPerm).peakWord = ω.peakWord.reverse := by
  rw [peakWord_eq_toWord_peakWord, toWord_mul_revPerm, List.peakWord_reverse,
    ← peakWord_eq_toWord_peakWord]

end PeaksAndReversal

end Equiv.Perm

/-! ### Wilf-equivalence and statistic-refined Wilf-equivalence -/

namespace PatternPerm

section WilfEquivalence

/-- Two patterns `σ` and `τ` are Wilf-equivalent when `σ`-avoiding and `τ`-avoiding permutations
in `Equiv.Perm (Fin n)` have the same cardinality for every `n : ℕ`. -/
def IsWilfEquivalent (σ τ : PatternPerm) : Prop :=
  ∀ n : ℕ,
    (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern σ)).card =
      (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern τ)).card

theorem isWilfEquivalent_def (σ τ : PatternPerm) :
    IsWilfEquivalent σ τ ↔
      ∀ n : ℕ,
        (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern σ)).card =
          (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern τ)).card := Iff.rfl

@[refl] theorem IsWilfEquivalent.refl (σ : PatternPerm) : IsWilfEquivalent σ σ := fun _ ↦ rfl

@[symm] theorem IsWilfEquivalent.symm {σ τ : PatternPerm} (h : IsWilfEquivalent σ τ) :
    IsWilfEquivalent τ σ := fun n ↦ (h n).symm

@[trans] theorem IsWilfEquivalent.trans {σ τ ρ : PatternPerm} (h1 : IsWilfEquivalent σ τ)
    (h2 : IsWilfEquivalent τ ρ) : IsWilfEquivalent σ ρ := fun n ↦ (h1 n).trans (h2 n)

/-- A family of bijections between `σ`-avoiding and `τ`-avoiding permutations witnesses
Wilf-equivalence. -/
theorem isWilfEquivalent_of_equiv {σ τ : PatternPerm}
    (e : ∀ n : ℕ,
      {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern σ} ≃
        {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ}) :
    IsWilfEquivalent σ τ := fun n ↦ by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]; exact Fintype.card_congr (e n)

/-- Two patterns `σ` and `τ` are `st`-Wilf-equivalent when for every `n : ℕ` and `a : α n`,
the fibers of `σ`-avoiding and `τ`-avoiding permutations with `st n ω = a` have equal
cardinality. -/
def IsStatWilfEquivalent {α : ℕ → Type*} (st : ∀ n, Equiv.Perm (Fin n) → α n)
    (σ τ : PatternPerm) : Prop :=
  ∀ (n : ℕ) (a : α n),
    Nat.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern σ ∧ st n ω = a} =
      Nat.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ ∧ st n ω = a}

theorem isStatWilfEquivalent_def {α : ℕ → Type*} (st : ∀ n, Equiv.Perm (Fin n) → α n)
    (σ τ : PatternPerm) :
    IsStatWilfEquivalent st σ τ ↔
      ∀ (n : ℕ) (a : α n),
        Nat.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern σ ∧ st n ω = a} =
          Nat.card {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ ∧ st n ω = a} := Iff.rfl

@[refl] theorem IsStatWilfEquivalent.refl {α : ℕ → Type*} (st : ∀ n, Equiv.Perm (Fin n) → α n)
    (σ : PatternPerm) : IsStatWilfEquivalent st σ σ := fun _ _ ↦ rfl

@[symm] theorem IsStatWilfEquivalent.symm {α : ℕ → Type*}
    {st : ∀ n, Equiv.Perm (Fin n) → α n} {σ τ : PatternPerm}
    (h : IsStatWilfEquivalent st σ τ) : IsStatWilfEquivalent st τ σ := fun n a ↦ (h n a).symm

@[trans] theorem IsStatWilfEquivalent.trans {α : ℕ → Type*}
    {st : ∀ n, Equiv.Perm (Fin n) → α n} {σ τ ρ : PatternPerm}
    (h1 : IsStatWilfEquivalent st σ τ) (h2 : IsStatWilfEquivalent st τ ρ) :
    IsStatWilfEquivalent st σ ρ := fun n a ↦ (h1 n a).trans (h2 n a)

/-- When `α n` has decidable equality, `IsStatWilfEquivalent` is equivalent to equality of
`Finset.filter` cardinalities on every fiber. -/
theorem isStatWilfEquivalent_iff_card_filter {α : ℕ → Type*} [∀ n, DecidableEq (α n)]
    (st : ∀ n, Equiv.Perm (Fin n) → α n) (σ τ : PatternPerm) :
    IsStatWilfEquivalent st σ τ ↔
      ∀ (n : ℕ) (a : α n),
        (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern σ ∧ st n ω = a)).card =
          (Finset.univ.filter
            (fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern τ ∧ st n ω = a)).card := by
  refine forall₂_congr fun n a ↦ ?_
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]

/-- A family of statistic-preserving bijections between `σ`-avoiding and `τ`-avoiding permutations
witnesses `IsStatWilfEquivalent`. -/
theorem isStatWilfEquivalent_of_equiv {α : ℕ → Type*}
    {st : ∀ n, Equiv.Perm (Fin n) → α n} {σ τ : PatternPerm}
    (e : ∀ n : ℕ,
      {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern σ} ≃
        {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern τ})
    (he : ∀ (n : ℕ) (ω : {ω : Equiv.Perm (Fin n) // ω.AvoidsPattern σ}),
      st n (e n ω).val = st n ω.val) :
    IsStatWilfEquivalent st σ τ := fun n a ↦
  Nat.card_congr
    { toFun := fun x ↦ ⟨(e n ⟨x.val, x.property.1⟩).val, (e n ⟨x.val, x.property.1⟩).property,
        (he n ⟨x.val, x.property.1⟩).trans x.property.2⟩
      invFun := fun y ↦ ⟨((e n).symm ⟨y.val, y.property.1⟩).val,
          ((e n).symm ⟨y.val, y.property.1⟩).property, by
        have h1 := he n ((e n).symm ⟨y.val, y.property.1⟩)
        rw [(e n).apply_symm_apply] at h1; exact h1.symm.trans y.property.2⟩
      left_inv := fun x ↦ Subtype.ext (by
        simpa only [Subtype.coe_eta] using
          congrArg Subtype.val ((e n).symm_apply_apply ⟨x.val, x.property.1⟩))
      right_inv := fun y ↦ Subtype.ext (by
        simpa only [Subtype.coe_eta] using
          congrArg Subtype.val ((e n).apply_symm_apply ⟨y.val, y.property.1⟩)) }

/-- Post-composing a statistic with any levelwise function preserves statistic-refined
Wilf-equivalence. -/
theorem isStatWilfEquivalent_comp {α β : ℕ → Type*}
    {st : ∀ n, Equiv.Perm (Fin n) → α n} {σ τ : PatternPerm}
    (f : ∀ n, α n → β n) (h : IsStatWilfEquivalent st σ τ) :
    IsStatWilfEquivalent (fun n ω ↦ f n (st n ω)) σ τ := fun n b ↦ by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  let F : PatternPerm → Finset (Equiv.Perm (Fin n)) := fun ρ ↦
    Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern ρ ∧ f n (st n ω) = b)
  let A : Finset (α n) := ((F σ).image (st n) ∪ (F τ).image (st n)).filter (fun a ↦ f n a = b)
  have hS : (F σ).card = ∑ a ∈ A, ((F σ).filter (fun ω ↦ st n ω = a)).card :=
    Finset.card_eq_sum_card_fiberwise fun ω hω ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem (st n) hω), (Finset.mem_filter.mp hω).2.2⟩
  have hT : (F τ).card = ∑ a ∈ A, ((F τ).filter (fun ω ↦ st n ω = a)).card :=
    Finset.card_eq_sum_card_fiberwise fun ω hω ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem (st n) hω), (Finset.mem_filter.mp hω).2.2⟩
  have hfib : ∀ (ρ : PatternPerm) (a : α n), f n a = b →
      (F ρ).filter (fun ω ↦ st n ω = a) =
        Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦ ω.AvoidsPattern ρ ∧ st n ω = a) :=
    fun ρ a hfa ↦ by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F]
      exact ⟨fun ⟨⟨hρ, _⟩, ha'⟩ ↦ ⟨hρ, ha'⟩, fun ⟨hρ, ha'⟩ ↦ ⟨⟨hρ, ha'.symm ▸ hfa⟩, ha'⟩⟩
  change (F σ).card = (F τ).card
  rw [hS, hT]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hfa : f n a = b := (Finset.mem_filter.mp ha).2
  rw [hfib σ a hfa, hfib τ a hfa, ← Fintype.card_subtype, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact h n a

/-- Any statistic-refined Wilf-equivalence implies ordinary Wilf-equivalence. -/
theorem IsStatWilfEquivalent.isWilfEquivalent {α : ℕ → Type*}
    {st : ∀ n, Equiv.Perm (Fin n) → α n} {σ τ : PatternPerm}
    (h : IsStatWilfEquivalent st σ τ) : IsWilfEquivalent σ τ := fun n ↦ by
  have h0 := (isStatWilfEquivalent_iff_card_filter (fun _ _ ↦ ()) σ τ).mp
    (isStatWilfEquivalent_comp (fun _ _ ↦ ()) h) n ()
  simpa only [and_true] using h0

end WilfEquivalence

end PatternPerm

/-! ### Dumont permutations of the first kind -/

namespace Equiv.Perm

section DumontFirstKind

/-- A permutation `ω : Perm (Fin (2 * n))` is a Dumont permutation of the first kind when its
descent-top set consists precisely of the even 1-indexed values `{v : Fin (2 * n) | Even (v + 1)}`.
-/
def IsDumontFirstKind {n : ℕ} (ω : Perm (Fin (2 * n))) : Prop :=
  ω.descentTopSet = Finset.univ.filter (fun v : Fin (2 * n) ↦ Even (v.val + 1))

@[simp, grind =] theorem isDumontFirstKind_iff {n : ℕ} (ω : Perm (Fin (2 * n))) :
    ω.IsDumontFirstKind ↔
      ω.descentTopSet = Finset.univ.filter (fun v : Fin (2 * n) ↦ Even (v.val + 1)) := Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsDumontFirstKind` (providing `DecidablePred`). -/
instance instDecidablePredIsDumontFirstKind {n : ℕ} (ω : Perm (Fin (2 * n))) :
    Decidable ω.IsDumontFirstKind :=
  inferInstanceAs
    (Decidable (ω.descentTopSet = Finset.univ.filter (fun v : Fin (2 * n) ↦ Even (v.val + 1))))

/-- Every permutation in `Perm (Fin 0)` is vacuously a Dumont permutation of the first kind. -/
theorem isDumontFirstKind_zero (ω : Perm (Fin (2 * 0))) : ω.IsDumontFirstKind := by
  rw [isDumontFirstKind_iff]; ext v; exact Fin.elim0 v

/-- The finset of `τ`-avoiding Dumont permutations of the first kind in `Perm (Fin (2 * n))`. -/
def dumontFirstKindAvoiding (n : ℕ) (τ : PatternPerm) : Finset (Perm (Fin (2 * n))) :=
  Finset.univ.filter (fun ω ↦ ω.IsDumontFirstKind ∧ ω.AvoidsPattern τ)

theorem dumontFirstKindAvoiding_def (n : ℕ) (τ : PatternPerm) :
    dumontFirstKindAvoiding n τ =
      Finset.univ.filter (fun ω ↦ ω.IsDumontFirstKind ∧ ω.AvoidsPattern τ) := rfl

@[simp, grind =] theorem mem_dumontFirstKindAvoiding_iff (n : ℕ) (τ : PatternPerm)
    (ω : Perm (Fin (2 * n))) :
    ω ∈ dumontFirstKindAvoiding n τ ↔ ω.IsDumontFirstKind ∧ ω.AvoidsPattern τ := by
  simp [dumontFirstKindAvoiding_def]

section DumontEquiv

variable {n : ℕ} {σ τ : PatternPerm}
  (e : {ω : Perm (Fin (2 * n)) // ω.AvoidsPattern σ} ≃
    {ω : Perm (Fin (2 * n)) // ω.AvoidsPattern τ})
  (he : ∀ ω : {ω : Perm (Fin (2 * n)) // ω.AvoidsPattern σ},
    (e ω).val.descentTopSet = ω.val.descentTopSet)

/-- A descent-top-preserving bijection between `σ`-avoiding and `τ`-avoiding permutations in
`Perm (Fin (2 * n))` restricts to an explicit bijection between `σ`-avoiding and `τ`-avoiding
Dumont permutations of the first kind. -/
def dumontFirstKindAvoidingEquivOfEquiv :
    {ω : Perm (Fin (2 * n)) // ω ∈ dumontFirstKindAvoiding n σ} ≃
      {ω : Perm (Fin (2 * n)) // ω ∈ dumontFirstKindAvoiding n τ} where
  toFun := fun x ↦
    ⟨(e ⟨x.val, ((mem_dumontFirstKindAvoiding_iff n σ x.val).mp x.property).2⟩).val,
      (mem_dumontFirstKindAvoiding_iff n τ _).mpr ⟨by
        rw [isDumontFirstKind_iff, he ⟨x.val,
            ((mem_dumontFirstKindAvoiding_iff n σ x.val).mp x.property).2⟩]
        exact ((mem_dumontFirstKindAvoiding_iff n σ x.val).mp x.property).1,
       (e ⟨x.val, ((mem_dumontFirstKindAvoiding_iff n σ x.val).mp x.property).2⟩).property⟩⟩
  invFun := fun y ↦
    ⟨(e.symm ⟨y.val, ((mem_dumontFirstKindAvoiding_iff n τ y.val).mp y.property).2⟩).val,
      (mem_dumontFirstKindAvoiding_iff n σ _).mpr ⟨by
        have hdes := he (e.symm ⟨y.val,
            ((mem_dumontFirstKindAvoiding_iff n τ y.val).mp y.property).2⟩)
        rw [e.apply_symm_apply] at hdes; rw [isDumontFirstKind_iff, ← hdes]
        exact ((mem_dumontFirstKindAvoiding_iff n τ y.val).mp y.property).1,
       (e.symm ⟨y.val, ((mem_dumontFirstKindAvoiding_iff n τ y.val).mp y.property).2⟩).property⟩⟩
  left_inv := fun x ↦ Subtype.ext (by
    simpa only [Subtype.coe_eta] using congrArg Subtype.val
      (e.symm_apply_apply ⟨x.val, ((mem_dumontFirstKindAvoiding_iff n σ x.val).mp x.property).2⟩))
  right_inv := fun y ↦ Subtype.ext (by
    simpa only [Subtype.coe_eta] using congrArg Subtype.val
      (e.apply_symm_apply ⟨y.val, ((mem_dumontFirstKindAvoiding_iff n τ y.val).mp y.property).2⟩))

@[simp] theorem dumontFirstKindAvoidingEquivOfEquiv_apply
    (ω : {ω : Perm (Fin (2 * n)) // ω ∈ dumontFirstKindAvoiding n σ}) :
    (dumontFirstKindAvoidingEquivOfEquiv e he ω).val =
      (e ⟨ω.val, ((mem_dumontFirstKindAvoiding_iff n σ ω.val).mp ω.property).2⟩).val := rfl

@[simp] theorem dumontFirstKindAvoidingEquivOfEquiv_symm_apply
    (ω : {ω : Perm (Fin (2 * n)) // ω ∈ dumontFirstKindAvoiding n τ}) :
    ((dumontFirstKindAvoidingEquivOfEquiv e he).symm ω).val =
      (e.symm ⟨ω.val, ((mem_dumontFirstKindAvoiding_iff n τ ω.val).mp ω.property).2⟩).val := rfl

include e he in
/-- A descent-top-preserving bijection between `σ`-avoiding and `τ`-avoiding permutations in
`Perm (Fin (2 * n))` equates the counts of `σ`-avoiding and `τ`-avoiding Dumont permutations of
the first kind. -/
theorem card_dumontFirstKindAvoiding_eq_of_equiv :
    (dumontFirstKindAvoiding n σ).card = (dumontFirstKindAvoiding n τ).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (dumontFirstKindAvoidingEquivOfEquiv e he)

end DumontEquiv

end DumontFirstKind

end Equiv.Perm

/-! ### Non-vacuity and non-tautology witnesses -/

section TopStatisticsWitnesses

/-- The canonical length-4 patterns `2143` and `1243` are distinct. -/
theorem PatternPerm.perm2143_ne_perm1243 : PatternPerm.perm2143 ≠ PatternPerm.perm1243 := by decide

/-- Positive and negative avoidance witnesses for `2143` and `1243` on `Fin 4`. -/
theorem Equiv.Perm.perm2143_and_perm1243_witnesses_fin4 :
    (PatternPerm.perm2143.perm : Equiv.Perm (Fin 4)).ContainsPattern PatternPerm.perm2143 ∧
      (PatternPerm.perm2143.perm : Equiv.Perm (Fin 4)).AvoidsPattern PatternPerm.perm1243 ∧
      (PatternPerm.perm1243.perm : Equiv.Perm (Fin 4)).ContainsPattern PatternPerm.perm1243 ∧
      (PatternPerm.perm1243.perm : Equiv.Perm (Fin 4)).AvoidsPattern PatternPerm.perm2143 ∧
      (1 : Equiv.Perm (Fin 4)).AvoidsPattern PatternPerm.perm2143 ∧
      (1 : Equiv.Perm (Fin 4)).AvoidsPattern PatternPerm.perm1243 := by decide

/-- Word-level positive and negative witnesses for `List.IsDescentTop`, `List.IsAscentTop`,
`List.IsPeakAt`, and `List.peakWord` on `[1, 3, 2] : List ℕ`. -/
theorem List.word_top_peak_witness :
    ([1, 3, 2] : List ℕ).IsDescentTop 3 ∧ ¬ ([1, 3, 2] : List ℕ).IsDescentTop 1 ∧
      ([1, 3, 2] : List ℕ).IsAscentTop 3 ∧ ¬ ([1, 3, 2] : List ℕ).IsAscentTop 2 ∧
      ([1, 3, 2] : List ℕ).IsPeakAt 1 ∧ ¬ ([1, 3, 2] : List ℕ).IsPeakAt 0 ∧
      ([1, 3, 2] : List ℕ).peakWord = [3] := by
  refine ⟨⟨1, by decide, rfl, by decide⟩, ?_, ⟨0, by decide, rfl, by decide⟩, ?_,
    by decide, by decide, by decide⟩
  · rintro ⟨k, hk, h1, hlt⟩; rcases k with _ | _ | k
    · simp at hlt
    · simp at h1
    · simp at hk; omega
  · rintro ⟨k, hk, h1, hlt⟩; rcases k with _ | _ | k
    · simp at h1
    · simp at hlt
    · simp at hk; omega

/-- Positive and negative witnesses for `IsAscentAt`, `IsPeakAt`, `peakValSet`, and `peakWord`
on `Fin 3` via `231` (`Equiv.swap 0 1 * Equiv.swap 1 2`). -/
theorem Equiv.Perm.peak_witness_fin3 :
    (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).IsAscentAt 0 ∧
      ¬ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).IsAscentAt 1 ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).IsPeakAt 1 ∧
      ¬ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).IsPeakAt 0 ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).peakValSet = {2} ∧
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).peakWord = [2] := by decide

/-- Positive and negative witnesses for `IsDumontFirstKind`, `peakValSet`, and `peakWord`
on `Fin 4`: `2143` (`swap 0 1 * swap 2 3`) is a Dumont permutation of the first kind while `1`
is not, and both `2143` and `1243` (`swap 2 3`) have peak value set `{3}` and peak word `[3]`. -/
theorem Equiv.Perm.dumontFirstKind_and_peak_witness_fin4 :
    (Equiv.swap (0 : Fin (2 * 2)) 1 * Equiv.swap 2 3).IsDumontFirstKind ∧
      ¬ (1 : Equiv.Perm (Fin (2 * 2))).IsDumontFirstKind ∧
      (Equiv.swap (0 : Fin (2 * 2)) 1 * Equiv.swap 2 3).peakValSet = {3} ∧
      (Equiv.swap (0 : Fin (2 * 2)) 1 * Equiv.swap 2 3).peakWord = [3] ∧
      (Equiv.swap (2 : Fin (2 * 2)) 3).peakValSet = {3} ∧
      (Equiv.swap (2 : Fin (2 * 2)) 3).peakWord = [3] := by decide

/-- Reversal yields a nontrivial `peakValSet`-refined Wilf-equivalence (and hence ordinary
Wilf-equivalence) between `3412` and `2143`. -/
theorem PatternPerm.isStatWilfEquivalent_peakValSet_perm3412_perm2143 :
    IsStatWilfEquivalent (fun _ ω ↦ ω.peakValSet) perm3412 perm2143 :=
  isStatWilfEquivalent_of_equiv
    (fun _ ↦
      { toFun := fun ⟨ω, hω⟩ ↦
          ⟨ω * Fin.revPerm, (Equiv.Perm.avoidsPattern_mul_revPerm_perm2143 ω).mpr hω⟩
        invFun := fun ⟨ω, hω⟩ ↦
          ⟨ω * Fin.revPerm, (Equiv.Perm.avoidsPattern_mul_revPerm_perm3412 ω).mpr hω⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; simp)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by ext i; simp) })
    (fun _ ω ↦ Equiv.Perm.peakValSet_mul_revPerm ω.val)

/-- Non-tautology witness: `1` and `12` are neither Wilf-equivalent nor `descentTopSet`-refined
Wilf-equivalent. -/
theorem PatternPerm.not_isWilfEquivalent_perm1_perm12 :
    ¬ IsWilfEquivalent perm1 perm12 ∧
      ¬ IsStatWilfEquivalent (fun _ ω ↦ ω.descentTopSet) perm1 perm12 := by
  have hnot : ¬ IsWilfEquivalent perm1 perm12 := fun h ↦ by
    have hne : (Finset.univ.filter (fun ω : Equiv.Perm (Fin 1) ↦ ω.AvoidsPattern perm1)).card ≠
        (Finset.univ.filter (fun ω : Equiv.Perm (Fin 1) ↦ ω.AvoidsPattern perm12)).card := by
      decide
    exact hne (h 1)
  exact ⟨hnot, fun hs ↦ hnot hs.isWilfEquivalent⟩

end TopStatisticsWitnesses
