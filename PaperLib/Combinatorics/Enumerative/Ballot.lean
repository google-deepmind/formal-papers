module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Max

/-!
# Ballot Sequences and Bertrand's Ballot Theorem

This module develops `(p, q)`-ballot sequences over `{X, Y}` modeled canonically on `List Bool`
(`true` representing a favorable step `X` and `false` representing an unfavorable step `Y`),
proving the `1`-based `false`-position subset characterization, boundary and emptiness properties,
the last-step decomposition and Pascal-type recurrence, Bertrand's Ballot Theorem in multiplicative,
integer-division, and rational forms, and the Catalan specialization for `(d + 1, d)`-ballot
sequences.

## Main declarations

- `Combinatorics.IsBallotSequence`, `Combinatorics.instDecidableIsBallotSequence`,
  `Combinatorics.isBallotSequence_iff`, `Combinatorics.length_of_isBallotSequence`:
  predicate for `(p, q)`-ballot sequences on `List Bool`, its computable `Decidable` instance,
  and total-length identity `w.length = p + q`.
- `Combinatorics.ballotSequences`, `Combinatorics.mem_ballotSequences_iff`,
  `Combinatorics.ballotSequences_eq_empty_of_le`, `Combinatorics.ballotSequences_zero_right`,
  `Combinatorics.ballotSequences_nonempty`: finite set of `(p, q)`-ballot sequences and its
  degenerate, pure-`true`, and nonemptiness regimes.
- `Combinatorics.ballotSequencesEquivFalsePos`, `Combinatorics.ballotSequencesEquivFalsePos_apply`,
  `Combinatorics.ballotSequencesEquivFalsePos_symm_apply`: canonical equivalence for `q < p` between
  `ballotSequences p q` and `q`-element subsets `T ⊆ Finset.Icc 1 (p + q)` satisfying
  `2 * (T.filter (· ≤ t)).card < t` for all `t ∈ T`.
- `Combinatorics.isBallotSequence_append_false_iff`,
  `Combinatorics.isBallotSequence_append_true_iff`,
  `Combinatorics.ballotSequences_eq_union_image`, `Combinatorics.card_ballotSequences_eq_add`,
  `Combinatorics.card_ballotSequences_rec`: last-step decomposition and Pascal recurrence for
  `1 ≤ q < p`.
- `Combinatorics.mul_card_ballotSequences`, `Combinatorics.card_ballotSequences`,
  `Combinatorics.card_ballotSequences_rat`: Bertrand's Ballot Theorem for `q < p`.
- `Combinatorics.card_ballotSequences_succ_self`,
  `Combinatorics.card_ballotSequences_succ_self_rat`,
  `Combinatorics.mem_ballotSequences_six_two`, `Combinatorics.notMem_ballotSequences_two_one`,
  `Combinatorics.card_ballotSequences_six_two`: Catalan specialization at `(d + 1, d)` and concrete
  witnesses.

## References

* Rachel Domagalski, Jinting Liang, Quinn Minnich, Bruce E. Sagan, Jamie Schmidt, et al.,
  *Pinnacle Set Properties*, arXiv:2105.10388 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### Ballot sequence predicate and prefix properties -/

private lemma count_true_add_count_false (w : List Bool) :
    w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b l ih =>
    cases b
    · rw [List.count_cons_of_ne (by decide), List.count_cons_self, List.length_cons]
      omega
    · rw [List.count_cons_self, List.count_cons_of_ne (by decide), List.length_cons]
      omega

private lemma count_replicate_false_true (n : ℕ) : (List.replicate n true).count false = 0 :=
  List.count_eq_zero.mpr (by simp)

private lemma count_replicate_true_false (n : ℕ) : (List.replicate n false).count true = 0 :=
  List.count_eq_zero.mpr (by simp)

/-- A binary word `w : List Bool` is a `(p, q)`-ballot sequence (`true` representing a favorable
vote `X` and `false` an unfavorable vote `Y`) if `w` contains `p` occurrences of `true`, `q`
occurrences of `false`, and every nonempty prefix of `w` contains strictly more `true`s than
`false`s. -/
def IsBallotSequence (p q : ℕ) (w : List Bool) : Prop :=
  w.count true = p ∧ w.count false = q ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ w.length → (w.take i).count false < (w.take i).count true

/-- Computable `Decidable` instance for `IsBallotSequence p q w`. -/
instance instDecidableIsBallotSequence (p q : ℕ) (w : List Bool) :
    Decidable (IsBallotSequence p q w) :=
  decidable_of_iff
    (w.count true = p ∧ w.count false = q ∧
      ∀ j : Fin w.length, (w.take (j.val + 1)).count false < (w.take (j.val + 1)).count true)
    (by
      rw [IsBallotSequence]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      constructor
      · intro h i hi₁ hi₂
        have hj := h ⟨i - 1, by omega⟩
        rwa [show i - 1 + 1 = i by omega] at hj
      · intro h j
        exact h (j.val + 1) (by omega) (by omega))

/-- Definitional unfolding of `IsBallotSequence`. -/
theorem isBallotSequence_def (p q : ℕ) (w : List Bool) :
    IsBallotSequence p q w ↔
      w.count true = p ∧ w.count false = q ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ w.length → (w.take i).count false < (w.take i).count true :=
  Iff.rfl

/-- Characterization of `IsBallotSequence p q w` in terms of `true`/`false` counts and strict
prefix dominance. -/
@[simp, grind =]
theorem isBallotSequence_iff (p q : ℕ) (w : List Bool) :
    IsBallotSequence p q w ↔
      w.count true = p ∧ w.count false = q ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ w.length → (w.take i).count false < (w.take i).count true :=
  Iff.rfl

/-- Every `(p, q)`-ballot sequence has length `p + q`. -/
theorem length_of_isBallotSequence {p q : ℕ} {w : List Bool} (hw : IsBallotSequence p q w) :
    w.length = p + q := by
  have hsum := count_true_add_count_false w
  rw [hw.1, hw.2.1] at hsum
  exact hsum.symm

/-- Every nonempty `(p, q)`-ballot sequence starts with `true`. -/
theorem IsBallotSequence.head_eq_true {p q : ℕ} {w : List Bool} (hw : IsBallotSequence p q w)
    (hne : w ≠ []) : w.head hne = true := by
  rcases w with _ | ⟨b, l⟩
  · exact absurd rfl hne
  · have h1 := hw.2.2 1 le_rfl (by simp)
    cases b <;> simp at h1 ⊢

/-- Equivalent characterization of `IsBallotSequence p q w` via `2 * (w.take i).count false < i`
for all `1 ≤ i ≤ p + q`. -/
theorem isBallotSequence_iff_two_mul_count_false_lt (p q : ℕ) (w : List Bool) :
    IsBallotSequence p q w ↔
      w.count true = p ∧ w.count false = q ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ p + q → 2 * (w.take i).count false < i := by
  rw [isBallotSequence_def]
  refine and_congr_right fun ht ↦ and_congr_right fun hf ↦ ?_
  have hlen : w.length = p + q := by
    have hsum := count_true_add_count_false w
    omega
  rw [hlen]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ imp_congr_right fun hi₂ ↦ ?_
  have hsum_take := count_true_add_count_false (w.take i)
  rw [List.length_take_of_le (by omega)] at hsum_take
  omega

/-! ### Finite set of ballot sequences and boundary cases -/

/-- The finite set of all `(p, q)`-ballot sequences in `List Bool`. -/
def ballotSequences (p q : ℕ) : Finset (List Bool) :=
  ((Fintype.piFinset fun _ : Fin (p + q) ↦ ({false, true} : Finset Bool)).image
    List.ofFn).filter (IsBallotSequence p q)

/-- Definitional expansion of `ballotSequences`. -/
theorem ballotSequences_def (p q : ℕ) :
    ballotSequences p q =
      ((Fintype.piFinset fun _ : Fin (p + q) ↦ ({false, true} : Finset Bool)).image
        List.ofFn).filter (IsBallotSequence p q) :=
  rfl

/-- Membership characterization for `ballotSequences p q`. -/
@[simp, grind =]
theorem mem_ballotSequences_iff {p q : ℕ} {w : List Bool} :
    w ∈ ballotSequences p q ↔ IsBallotSequence p q w := by
  rw [ballotSequences_def, Finset.mem_filter]
  refine ⟨And.right, fun hw ↦ ⟨?_, hw⟩⟩
  have hlen : w.length = p + q := length_of_isBallotSequence hw
  refine Finset.mem_image.mpr ⟨fun j ↦ w[j.val]'(by omega), ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro j
    cases w[j.val]'(by omega) <;> simp
  · refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    simp

/-- When `p ≤ q` and `0 < p + q`, there are no `(p, q)`-ballot sequences. -/
theorem ballotSequences_eq_empty_of_le {p q : ℕ} (hpq : p ≤ q) (hne : 0 < p + q) :
    ballotSequences p q = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_ballotSequences_iff] at hw
  have hlen := length_of_isBallotSequence hw
  have hfull := hw.2.2 w.length (by omega) le_rfl
  rw [List.take_length, hw.1, hw.2.1] at hfull
  omega

/-- For any `q : ℕ`, `ballotSequences 0 (q + 1)` is empty. -/
@[simp]
theorem ballotSequences_zero_succ (q : ℕ) : ballotSequences 0 (q + 1) = ∅ :=
  ballotSequences_eq_empty_of_le (Nat.zero_le _) (by omega)

/-- For `q = 0`, `List.replicate p true` is the unique `(p, 0)`-ballot sequence. -/
@[simp]
theorem ballotSequences_zero_right (p : ℕ) :
    ballotSequences p 0 = {List.replicate p true} := by
  ext w
  rw [mem_ballotSequences_iff, Finset.mem_singleton, isBallotSequence_def]
  constructor
  · rintro ⟨ht, hf, _⟩
    have hlen : w.length = p := by
      have hsum := count_true_add_count_false w
      omega
    refine List.eq_replicate_iff.mpr ⟨hlen, fun b hb ↦ ?_⟩
    have hnot : false ∉ w := List.count_eq_zero.mp hf
    cases b
    · exact absurd hb hnot
    · rfl
  · rintro rfl
    refine ⟨List.count_replicate_self, count_replicate_false_true p, fun i hi₁ hi₂ ↦ ?_⟩
    rw [List.length_replicate] at hi₂
    rw [List.take_replicate, Nat.min_eq_left hi₂, List.count_replicate_self,
      count_replicate_false_true]
    omega

/-- There is exactly `1` `(p, 0)`-ballot sequence for every `p : ℕ`. -/
theorem card_ballotSequences_zero_right (p : ℕ) :
    (ballotSequences p 0).card = 1 := by
  rw [ballotSequences_zero_right, Finset.card_singleton]

/-- Whenever `q < p`, `List.replicate p true ++ List.replicate q false` (`X^p Y^q`) is a
`(p, q)`-ballot sequence. -/
theorem replicate_true_append_replicate_false_mem_ballotSequences {p q : ℕ} (hpq : q < p) :
    List.replicate p true ++ List.replicate q false ∈ ballotSequences p q := by
  rw [mem_ballotSequences_iff, isBallotSequence_def]
  refine ⟨?_, ?_, fun i hi₁ hi₂ ↦ ?_⟩
  · rw [List.count_append, List.count_replicate_self, count_replicate_true_false, add_zero]
  · rw [List.count_append, count_replicate_false_true, List.count_replicate_self, zero_add]
  · rw [List.length_append, List.length_replicate, List.length_replicate] at hi₂
    rcases le_or_gt i p with hip | hip
    · rw [List.take_append_of_le_length (by simp [hip]), List.take_replicate,
        Nat.min_eq_left hip, List.count_replicate_self, count_replicate_false_true]
      omega
    · rw [List.take_append, List.length_replicate, List.take_of_length_le (by simp [hip.le]),
        List.take_replicate, Nat.min_eq_left (by omega)]
      rw [List.count_append, List.count_append, count_replicate_false_true,
        List.count_replicate_self, List.count_replicate_self, count_replicate_true_false]
      omega

/-- Whenever `q < p`, the finite set `ballotSequences p q` is nonempty. -/
theorem ballotSequences_nonempty {p q : ℕ} (hpq : q < p) :
    (ballotSequences p q).Nonempty :=
  ⟨List.replicate p true ++ List.replicate q false,
    replicate_true_append_replicate_false_mem_ballotSequences hpq⟩

/-! ### Equivalence with `1`-based `false`-position subsets -/

private lemma card_Icc_filter_getElem?_false (w : List Bool) (k : ℕ) :
    ((Finset.Icc 1 k).filter (fun i ↦ w[i - 1]? = some false)).card = (w.take k).count false := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.filter_insert, List.take_add_one, List.count_append, ← ih]
    split_ifs with hk
    · rw [Finset.card_insert_of_notMem (fun h ↦ hnotMem (Finset.mem_of_mem_filter _ h))]
      have hk' : w[k]? = some false := by simpa using hk
      rw [hk']
      rfl
    · rcases hget : w[k]? with _ | b
      · simp
      · cases b
        · exact absurd (by simpa using hget) hk
        · simp

private lemma filter_falsePos_ofFn {n : ℕ} {T : Finset ℕ} (hsub : T ⊆ Finset.Icc 1 n) :
    (Finset.Icc 1 n).filter
        (fun i ↦ (List.ofFn (fun j : Fin n ↦ !decide ((j : ℕ) + 1 ∈ T)))[i - 1]? = some false) =
      T := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hi₁, hi₂⟩, hget⟩
    have hlt : i - 1 < n := by omega
    simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, Option.some.injEq] at hget
    have hsub_add : i - 1 + 1 = i := by omega
    simpa [hsub_add] using hget
  · intro hiT
    have hiIcc := Finset.mem_Icc.mp (hsub hiT)
    have hlt : i - 1 < n := by omega
    have hsub_add : i - 1 + 1 = i := by omega
    refine ⟨hiIcc, ?_⟩
    simp [hlt, hsub_add, hiT]

/-- For `q < p`, canonical equivalence between `ballotSequences p q` and `q`-element subsets
`T ⊆ Finset.Icc 1 (p + q)` of `1`-based `false`-positions satisfying
`2 * (T.filter (· ≤ t)).card < t` for every `t ∈ T`. -/
def ballotSequencesEquivFalsePos {p q : ℕ} (hpq : q < p) :
    ballotSequences p q ≃
      {T : Finset ℕ //
        T ⊆ Finset.Icc 1 (p + q) ∧ T.card = q ∧ ∀ t ∈ T, 2 * (T.filter (· ≤ t)).card < t} where
  toFun w :=
    ⟨(Finset.Icc 1 (p + q)).filter (fun i ↦ w.val[i - 1]? = some false), by
      have hw : IsBallotSequence p q w.val := mem_ballotSequences_iff.mp w.property
      have hlen : w.val.length = p + q := length_of_isBallotSequence hw
      refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
      · rw [card_Icc_filter_getElem?_false, ← hlen, List.take_length, hw.2.1]
      · intro t ht
        have htIcc : 1 ≤ t ∧ t ≤ p + q := Finset.mem_Icc.mp (Finset.mem_of_mem_filter t ht)
        have hfilt :
            ((Finset.Icc 1 (p + q)).filter (fun i ↦ w.val[i - 1]? = some false)).filter (· ≤ t) =
              (Finset.Icc 1 t).filter (fun i ↦ w.val[i - 1]? = some false) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨⟨⟨h1, _⟩, hw'⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, hw'⟩,
            fun ⟨⟨h1, h2⟩, hw'⟩ ↦ ⟨⟨⟨h1, h2.trans htIcc.2⟩, hw'⟩, h2⟩⟩
        rw [hfilt, card_Icc_filter_getElem?_false]
        exact (isBallotSequence_iff_two_mul_count_false_lt p q w.val).mp hw |>.2.2 t htIcc.1
          htIcc.2⟩
  invFun T :=
    ⟨List.ofFn (fun j : Fin (p + q) ↦ !decide ((j : ℕ) + 1 ∈ T.val)), by
      let w := List.ofFn (fun j : Fin (p + q) ↦ !decide ((j : ℕ) + 1 ∈ T.val))
      rcases T with ⟨T, hsub, hcard, hbal⟩
      have hT : (Finset.Icc 1 (p + q)).filter (fun i ↦ w[i - 1]? = some false) = T :=
        filter_falsePos_ofFn hsub
      have htake_false : ∀ k ≤ p + q, (w.take k).count false = (T.filter (· ≤ k)).card := by
        intro k hk
        rw [← card_Icc_filter_getElem?_false w k]
        congr 1
        rw [← hT]
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨h1, h2⟩, hw'⟩ ↦ ⟨⟨⟨h1, h2.trans hk⟩, hw'⟩, h2⟩,
          fun ⟨⟨⟨h1, _⟩, hw'⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, hw'⟩⟩
      have hfalse : w.count false = q := by
        have hall := htake_false (p + q) le_rfl
        rw [List.take_of_length_le (by simp [w])] at hall
        have hT_all : T.filter (· ≤ p + q) = T :=
          Finset.filter_eq_self.mpr fun t ht ↦ (Finset.mem_Icc.mp (hsub ht)).2
        rw [hall, hT_all, hcard]
      have htrue : w.count true = p := by
        have hsum := count_true_add_count_false w
        rw [List.length_ofFn, hfalse] at hsum
        omega
      rw [mem_ballotSequences_iff, isBallotSequence_iff_two_mul_count_false_lt]
      refine ⟨htrue, hfalse, fun k hk₁ hk₂ ↦ ?_⟩
      rw [htake_false k hk₂]
      rcases eq_or_lt_of_le hk₂ with rfl | hk_lt
      · have hT_all : T.filter (· ≤ p + q) = T :=
          Finset.filter_eq_self.mpr fun t ht ↦ (Finset.mem_Icc.mp (hsub ht)).2
        rw [hT_all, hcard]
        omega
      · rcases (T.filter (· ≤ k)).eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.card_empty]
          omega
        · let t₀ := (T.filter (· ≤ k)).max' hne
          have ht₀_mem : t₀ ∈ T.filter (· ≤ k) := Finset.max'_mem _ hne
          have ht₀_T : t₀ ∈ T := Finset.mem_of_mem_filter t₀ ht₀_mem
          have ht₀_le : t₀ ≤ k := (Finset.mem_filter.mp ht₀_mem).2
          have hfilt_eq : T.filter (· ≤ k) = T.filter (· ≤ t₀) := by
            ext x
            simp only [Finset.mem_filter]
            refine ⟨fun ⟨hxT, hxk⟩ ↦ ⟨hxT, Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hxT, hxk⟩)⟩,
              fun ⟨hxT, hxt₀⟩ ↦ ⟨hxT, hxt₀.trans ht₀_le⟩⟩
          rw [hfilt_eq]
          exact (hbal t₀ ht₀_T).trans_le ht₀_le⟩
  left_inv w := by
    ext1
    have hw : IsBallotSequence p q w.val := mem_ballotSequences_iff.mp w.property
    have hlen : w.val.length = p + q := length_of_isBallotSequence hw
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_ofFn, Finset.mem_filter, Finset.mem_Icc, add_tsub_cancel_right]
    have hiIcc : 1 ≤ i + 1 ∧ i + 1 ≤ p + q := ⟨by omega, by omega⟩
    rw [List.getElem?_eq_getElem hi₂]
    cases hbi : w.val[i] <;> simp [hiIcc]
  right_inv T := by
    ext1
    exact filter_falsePos_ofFn T.property.1

/-- Forward evaluation of `ballotSequencesEquivFalsePos`. -/
@[simp, grind =]
theorem ballotSequencesEquivFalsePos_apply {p q : ℕ} (hpq : q < p) (w : ballotSequences p q) :
    (ballotSequencesEquivFalsePos hpq w : Finset ℕ) =
      (Finset.Icc 1 (p + q)).filter (fun i ↦ (w : List Bool)[i - 1]? = some false) :=
  rfl

/-- Inverse evaluation of `ballotSequencesEquivFalsePos`. -/
@[simp, grind =]
theorem ballotSequencesEquivFalsePos_symm_apply {p q : ℕ} (hpq : q < p)
    (T : {T : Finset ℕ //
      T ⊆ Finset.Icc 1 (p + q) ∧ T.card = q ∧ ∀ t ∈ T, 2 * (T.filter (· ≤ t)).card < t}) :
    ((ballotSequencesEquivFalsePos hpq).symm T : List Bool) =
      List.ofFn (fun j : Fin (p + q) ↦ !decide ((j : ℕ) + 1 ∈ (T : Finset ℕ))) :=
  rfl

/-! ### Last-step decomposition and Pascal-type recurrence -/

/-- For `1 ≤ p`, appending `true` at the end of `u` yields a `(p, q)`-ballot sequence if and only
if `u` is a `(p - 1, q)`-ballot sequence. -/
theorem isBallotSequence_append_true_iff {p q : ℕ} (hp : 1 ≤ p) (u : List Bool) :
    IsBallotSequence p q (u ++ [true]) ↔ IsBallotSequence (p - 1) q u := by
  rw [isBallotSequence_def, isBallotSequence_def]
  simp only [List.count_append, Bool.true_eq_false, List.count_cons, beq_iff_eq, ↓reduceIte,
    List.count_nil, add_zero, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨ht, hf, hpre⟩
    refine ⟨by omega, hf, fun i hi₁ hi₂ ↦ ?_⟩
    have h := hpre i hi₁ (by omega)
    rwa [List.take_append_of_le_length hi₂] at h
  · rintro ⟨ht, hf, hpre⟩
    refine ⟨by omega, hf, fun i hi₁ hi₂ ↦ ?_⟩
    rcases eq_or_lt_of_le hi₂ with rfl | hilt
    · rw [List.take_of_length_le (by simp)]
      simp only [List.count_append, List.count_cons, beq_iff_eq, Bool.true_eq_false,
        ↓reduceIte, List.count_nil, add_zero]
      rcases Nat.eq_zero_or_pos u.length with hlen0 | hlen_pos
      · have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hu_nil
        simp
      · have hfull := hpre u.length hlen_pos le_rfl
        rw [List.take_length] at hfull
        omega
    · rw [List.take_append_of_le_length (by omega)]
      exact hpre i hi₁ (by omega)

/-- For `1 ≤ q` and `q < p`, appending `false` at the end of `u` yields a `(p, q)`-ballot sequence
if and only if `u` is a `(p, q - 1)`-ballot sequence. -/
theorem isBallotSequence_append_false_iff {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) (u : List Bool) :
    IsBallotSequence p q (u ++ [false]) ↔ IsBallotSequence p (q - 1) u := by
  rw [isBallotSequence_def, isBallotSequence_def]
  simp only [List.count_append, List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
    List.count_nil, add_zero, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨ht, hf, hpre⟩
    refine ⟨ht, by omega, fun i hi₁ hi₂ ↦ ?_⟩
    have h := hpre i hi₁ (by omega)
    rwa [List.take_append_of_le_length hi₂] at h
  · rintro ⟨ht, hf, hpre⟩
    refine ⟨ht, by omega, fun i hi₁ hi₂ ↦ ?_⟩
    rcases eq_or_lt_of_le hi₂ with rfl | hilt
    · rw [List.take_of_length_le (by simp)]
      simp only [List.count_append, List.count_cons, beq_iff_eq, Bool.false_eq_true,
        ↓reduceIte, List.count_nil, add_zero]
      omega
    · rw [List.take_append_of_le_length (by omega)]
      exact hpre i hi₁ (by omega)

/-- Membership form of `isBallotSequence_append_true_iff` for `1 ≤ p`. -/
theorem mem_ballotSequences_append_true_iff {p q : ℕ} (hp : 1 ≤ p) (u : List Bool) :
    u ++ [true] ∈ ballotSequences p q ↔ u ∈ ballotSequences (p - 1) q := by
  rw [mem_ballotSequences_iff, mem_ballotSequences_iff, isBallotSequence_append_true_iff hp]

/-- Membership form of `isBallotSequence_append_false_iff` for `1 ≤ q` and `q < p`. -/
theorem mem_ballotSequences_append_false_iff {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p)
    (u : List Bool) :
    u ++ [false] ∈ ballotSequences p q ↔ u ∈ ballotSequences p (q - 1) := by
  rw [mem_ballotSequences_iff, mem_ballotSequences_iff, isBallotSequence_append_false_iff hq hpq]

/-- **Last-step decomposition of `ballotSequences p q`**: for `1 ≤ q` and `q < p`, every
`(p, q)`-ballot sequence decomposes uniquely by its final entry into `ballotSequences (p - 1) q`
followed by `true` or `ballotSequences p (q - 1)` followed by `false`. -/
theorem ballotSequences_eq_union_image {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) :
    ballotSequences p q =
      (ballotSequences (p - 1) q).image (· ++ [true]) ∪
        (ballotSequences p (q - 1)).image (· ++ [false]) := by
  have hp : 1 ≤ p := by omega
  ext w
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hw
    have hw_seq : IsBallotSequence p q w := mem_ballotSequences_iff.mp hw
    have hlen : w.length = p + q := length_of_isBallotSequence hw_seq
    have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsplit : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
    rcases hb : w.getLast hne with _ | _
    · right
      refine ⟨w.dropLast, ?_, ?_⟩
      · rw [← mem_ballotSequences_append_false_iff hq hpq, ← hb, hsplit]
        exact hw
      · rwa [hb] at hsplit
    · left
      refine ⟨w.dropLast, ?_, ?_⟩
      · rw [← mem_ballotSequences_append_true_iff hp, ← hb, hsplit]
        exact hw
      · rwa [hb] at hsplit
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact (mem_ballotSequences_append_true_iff hp u).mpr hu
    · exact (mem_ballotSequences_append_false_iff hq hpq u).mpr hu

/-- Additive recurrence for `(ballotSequences p q).card` when `1 ≤ q` and `q < p`. -/
theorem card_ballotSequences_eq_add {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) :
    (ballotSequences p q).card =
      (ballotSequences (p - 1) q).card + (ballotSequences p (q - 1)).card := by
  rw [ballotSequences_eq_union_image hq hpq]
  have hdisj : Disjoint ((ballotSequences (p - 1) q).image (· ++ [true]))
      ((ballotSequences p (q - 1)).image (· ++ [false])) := by
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨u₂, _, heq⟩
    have hlast := congrArg (fun l ↦ l.getLast?) heq
    simp at hlast
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ ↦ (List.append_left_inj [true]).mp),
    Finset.card_image_of_injective _ (fun _ _ ↦ (List.append_left_inj [false]).mp)]

/-- **Pascal recurrence for `(p, q)`-ballot sequences** with absorbing diagonal boundary: for
`1 ≤ q` and `q < p`, `(ballotSequences p q).card` equals
`(if q + 1 < p then (ballotSequences (p - 1) q).card else 0) + (ballotSequences p (q - 1)).card`. -/
theorem card_ballotSequences_rec {p q : ℕ} (hq : 1 ≤ q) (hpq : q < p) :
    (ballotSequences p q).card =
      (if q + 1 < p then (ballotSequences (p - 1) q).card else 0) +
        (ballotSequences p (q - 1)).card := by
  rw [card_ballotSequences_eq_add hq hpq]
  split_ifs with hlt
  · rfl
  · rw [ballotSequences_eq_empty_of_le (by omega) (by omega), Finset.card_empty]

/-! ### Bertrand's Ballot Theorem and Catalan specialization -/

private lemma add_mul_choose_pred_sub {p q : ℕ} (hq : 1 ≤ q) :
    (p + q) * (p + q - 1).choose (q - 1) = q * (p + q).choose q := by
  rcases q with _ | k
  · omega
  · have h := Nat.add_one_mul_choose_eq (p + k) k
    rw [show p + (k + 1) = p + k + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
    linarith

private lemma add_mul_choose_pred_left {p q : ℕ} (hp : 1 ≤ p) :
    (p + q) * (p + q - 1).choose q = p * (p + q).choose q := by
  rcases p with _ | m
  · omega
  · have h := Nat.add_one_mul_choose_eq (m + q) m
    have hsymm₁ : (m + q + 1).choose (m + 1) = (m + 1 + q).choose q := by
      rw [show m + q + 1 = (m + 1) + q by omega, Nat.choose_symm_add]
    have hsymm₂ : (m + q).choose m = (m + 1 + q - 1).choose q := by
      rw [show m + 1 + q - 1 = m + q by omega, Nat.choose_symm_add]
    rw [hsymm₁, hsymm₂] at h
    rw [show m + 1 + q = m + q + 1 by omega] at h ⊢
    linarith

/-- **Bertrand's Ballot Theorem (multiplicative form)**: for all `p, q : ℕ` with `q < p`,
`(p + q) * (ballotSequences p q).card = (p - q) * (p + q).choose q`. -/
theorem mul_card_ballotSequences {p q : ℕ} (hpq : q < p) :
    (p + q) * (ballotSequences p q).card = (p - q) * (p + q).choose q := by
  have hmain : ∀ n : ℕ, ∀ p q : ℕ, p + q = n → q < p →
      (p + q) * (ballotSequences p q).card = (p - q) * (p + q).choose q := fun n ↦ by
    refine Nat.strong_induction_on n fun n ih p q hn hlt ↦ ?_
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · simp
    · have hq : 1 ≤ q := hq_pos
      have hp : 2 ≤ p := by omega
      apply Nat.eq_of_mul_eq_mul_left (show 0 < p + q - 1 by omega)
      calc
        (p + q - 1) * ((p + q) * (ballotSequences p q).card)
            = (p + q) * ((p + q - 1) * (ballotSequences p q).card) := by ring
        _ = (p + q - 1) * ((p - q) * (p + q).choose q) := by
          rw [card_ballotSequences_rec hq hlt, mul_add]
          split_ifs with hstep
          · have ih₁ := ih (p - 1 + q) (by omega) (p - 1) q rfl (by omega)
            have ih₂ := ih (p + (q - 1)) (by omega) p (q - 1) rfl (by omega)
            rw [show p + q - 1 = p - 1 + q by omega]
            rw [ih₁]
            rw [show p - 1 + q = p + (q - 1) by omega]
            rw [ih₂]
            rw [show p + (q - 1) = p + q - 1 by omega, mul_add]
            have habs₁ := add_mul_choose_pred_left (p := p) (q := q) (by omega)
            have habs₂ := add_mul_choose_pred_sub (p := p) (q := q) hq
            have heq₁ :
                (p + q) * ((p - 1 - q) * (p + q - 1).choose q) =
                  (p - 1 - q) * p * (p + q).choose q := by
              calc
                (p + q) * ((p - 1 - q) * (p + q - 1).choose q)
                    = (p - 1 - q) * ((p + q) * (p + q - 1).choose q) := by ring
                _ = (p - 1 - q) * (p * (p + q).choose q) := by rw [habs₁]
                _ = (p - 1 - q) * p * (p + q).choose q := by ring
            have heq₂ :
                (p + q) * ((p - (q - 1)) * (p + q - 1).choose (q - 1)) =
                  (p - (q - 1)) * q * (p + q).choose q := by
              calc
                (p + q) * ((p - (q - 1)) * (p + q - 1).choose (q - 1))
                    = (p - (q - 1)) * ((p + q) * (p + q - 1).choose (q - 1)) := by ring
                _ = (p - (q - 1)) * (q * (p + q).choose q) := by rw [habs₂]
                _ = (p - (q - 1)) * q * (p + q).choose q := by ring
            rw [heq₁, heq₂, ← add_mul, ← mul_assoc]
            congr 1
            zify [hq, hstep.le, hlt.le, (show 1 ≤ p + q by omega), (show q - 1 ≤ p by omega),
              (show q ≤ p - 1 by omega), (show 1 ≤ p by omega)]
            ring
          · have hp_eq : p = q + 1 := by omega
            subst hp_eq
            simp only [mul_zero, zero_add]
            have ih₂ := ih (q + 1 + (q - 1)) (by omega) (q + 1) (q - 1) rfl (by omega)
            rw [show q + 1 + q - 1 = q + 1 + (q - 1) by omega, ih₂]
            have habs₂ := add_mul_choose_pred_sub (p := q + 1) (q := q) hq
            rw [show q + 1 + (q - 1) = q + 1 + q - 1 by omega]
            calc
              (q + 1 + q) * ((q + 1 - (q - 1)) * (q + 1 + q - 1).choose (q - 1))
                  = (q + 1 - (q - 1)) *
                      ((q + 1 + q) * (q + 1 + q - 1).choose (q - 1)) := by ring
              _ = (q + 1 - (q - 1)) * (q * (q + 1 + q).choose q) := by rw [habs₂]
              _ = (q + 1 + q - 1) * ((q + 1 - q) * (q + 1 + q).choose q) := by
                rw [show q + 1 - (q - 1) = 2 by omega, show q + 1 - q = 1 by omega,
                  show q + 1 + q - 1 = 2 * q by omega]
                ring
  exact hmain (p + q) p q rfl hpq

/-- **Bertrand's Ballot Theorem**: for all `p, q : ℕ` with `q < p`, the number of `(p, q)`-ballot
sequences equals `(p - q) * (p + q).choose q / (p + q)`. -/
theorem card_ballotSequences {p q : ℕ} (hpq : q < p) :
    (ballotSequences p q).card = (p - q) * (p + q).choose q / (p + q) := by
  rw [← mul_card_ballotSequences hpq, Nat.mul_div_right _ (by omega)]

/-- **Bertrand's Ballot Theorem over `ℚ`**: for all `p, q : ℕ` with `q < p`,
`((ballotSequences p q).card : ℚ) = ((p - q) / (p + q) : ℚ) * (p + q).choose q`. -/
theorem card_ballotSequences_rat {p q : ℕ} (hpq : q < p) :
    ((ballotSequences p q).card : ℚ) =
      ((p : ℚ) - (q : ℚ)) / ((p : ℚ) + (q : ℚ)) * ((p + q).choose q : ℚ) := by
  have hmul : (((p + q) * (ballotSequences p q).card : ℕ) : ℚ) =
      (((p - q) * (p + q).choose q : ℕ) : ℚ) :=
    congrArg Nat.cast (mul_card_ballotSequences hpq)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpq.le] at hmul
  have hpos : (p : ℚ) + (q : ℚ) ≠ 0 := by
    exact_mod_cast (show p + q ≠ 0 by omega)
  rw [div_mul_eq_mul_div, eq_div_iff hpos, mul_comm]
  exact hmul

/-- **Catalan specialization of Bertrand's Ballot Theorem**: the number of `(d + 1, d)`-ballot
sequences equals the `d`-th Catalan number `catalan d`. -/
theorem card_ballotSequences_succ_self (d : ℕ) :
    (ballotSequences (d + 1) d).card = catalan d := by
  have hmul := mul_card_ballotSequences (p := d + 1) (q := d) (Nat.lt_succ_self d)
  rw [show d + 1 + d = 2 * d + 1 by omega, show d + 1 - d = 1 by omega, one_mul] at hmul
  have habs := add_mul_choose_pred_left (p := d + 1) (q := d) (by omega)
  rw [show d + 1 + d = 2 * d + 1 by omega, show 2 * d + 1 - 1 = 2 * d by omega] at habs
  have hcat := succ_mul_catalan_eq_centralBinom d
  rw [Nat.centralBinom_eq_two_mul_choose] at hcat
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (d + 1) * (2 * d + 1) by positivity)
  calc
    (d + 1) * (2 * d + 1) * (ballotSequences (d + 1) d).card
        = (d + 1) * ((2 * d + 1) * (ballotSequences (d + 1) d).card) := by ring
    _ = (d + 1) * (2 * d + 1).choose d := by rw [hmul]
    _ = (2 * d + 1) * (2 * d).choose d := habs.symm
    _ = (2 * d + 1) * ((d + 1) * catalan d) := by rw [← hcat]
    _ = (d + 1) * (2 * d + 1) * catalan d := by ring

/-- Rational Catalan specialization of Bertrand's Ballot Theorem: for every `d : ℕ`,
`((ballotSequences (d + 1) d).card : ℚ) = 1 / (2 * d + 1) * (2 * d + 1).choose d`. -/
theorem card_ballotSequences_succ_self_rat (d : ℕ) :
    ((ballotSequences (d + 1) d).card : ℚ) =
      1 / (2 * (d : ℚ) + 1) * ((2 * d + 1).choose d : ℚ) := by
  rw [card_ballotSequences_rat (Nat.lt_succ_self d), show d + 1 + d = 2 * d + 1 by omega]
  push_cast
  congr 1
  ring

/-! ### Concrete witnesses -/

/-- Concrete positive witness: `[true, true, true, false, true, true, false, true]` (`XXXYXXYX`)
belongs to `ballotSequences 6 2`. -/
theorem mem_ballotSequences_six_two :
    [true, true, true, false, true, true, false, true] ∈ ballotSequences 6 2 := by
  rw [mem_ballotSequences_iff]
  decide

/-- Concrete negative witness: `[true, false, true]` (`XYX`) does not belong to
`ballotSequences 2 1` since its length-`2` prefix ties at `1` `true` and `1` `false`. -/
theorem notMem_ballotSequences_two_one :
    [true, false, true] ∉ ballotSequences 2 1 := by
  rw [mem_ballotSequences_iff]
  decide

/-- Concrete count witness: there are `14` `(6, 2)`-ballot sequences. -/
theorem card_ballotSequences_six_two :
    (ballotSequences 6 2).card = 14 := by
  rw [card_ballotSequences (by omega)]
  decide

end Combinatorics
