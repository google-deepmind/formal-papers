module

public import PaperLib.Combinatorics.Words.Standardization
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Deletion Balls, Contiguous Run Counts, and Hirschberg's Periodic Maximality

This module formalizes $t$-deletion balls $D(x, t)$ of finite words `x : List α` over an alphabet
with decidable equality, contiguous run counts $r(x)$, Levenshtein's single-deletion run-count
theorem $|D(x, 1)| = r(x)$, Hirschberg's first-appearance partition over leading symbols
$\Sigma_{x, t}$, cyclic shift self-similarity of the length-$n$ periodic word $p_{m, n}$ over
`Fin m`, Calabi–Hartnett–Hirschberg periodic maximality $|D(x, t)| \le |D(p_{m, |x|}, t)|$, the
canonical skipping-vector bijection, and the formal power series generating-function identity for
$|D(p_{m, n}, t)|$.

## Main declarations

- `List.deletionBall`, `List.mem_deletionBall`, `List.mem_deletionBall_nat`,
  `List.deletionBall_map_of_injective`, `List.card_deletionBall_map_of_injective`,
  `List.deletionBall_subset_of_sublist`, `List.image_extractSubword_eq_deletionBall`:
  $t$-deletion balls of finite words, boundary evaluations, injective alphabet invariance,
  sublist monotonicity at fixed target word length, and extraction bridge.
- `List.runCount`, `List.runCount_pos_iff`, `List.runCount_le_length`, `List.runCount_eq_one_iff`,
  `List.runCount_eq_length_iff`, `List.card_deletionBall_one_eq_runCount`:
  contiguous run counts, characterizations of constant and adjacent-distinct words, and
  Levenshtein's theorem $|D(x, 1)| = r(x)$.
- `List.firstSymbols`, `List.deletionBall_eq_biUnion_firstSymbols`,
  `List.card_deletionBall_eq_sum_firstSymbols`,
  `List.card_deletionBall_ne_sum_firstSymbols_at_length`:
  leading symbol set of `x.take (t + 1)`, Hirschberg's first-appearance partition for $t < |x|$,
  and sharpness at $t = |x|$.
- `List.periodicFinWord`, `List.periodicShiftPerm`, `List.drop_periodicFinWord`,
  `List.card_deletionBall_periodicFinWord_eq_sum`, `List.card_deletionBall_le_periodicFinWord`:
  length-$n$ periodic words over `Fin m`, cyclic-shift suffix invariance, Hirschberg's $m$-step
  recurrence, and universal maximality over any $m$-element alphabet.
- `List.periodicSkipVectors`, `List.wordOfSkipVector`, `List.skipVectorOfWord`,
  `List.deletionBallPeriodicEquivSkipVectors`, `List.card_deletionBall_periodicFinWord_eq_coeff`,
  `List.card_deletionBall_periodicFinWord_eq_coeff_invOneSubPow`,
  `List.card_deletionBall_periodicFinWord_eq_coeff_field`:
  skipping-vector bijection and formal power series coefficient formulas over `ℤ⟦X⟧` and `K⟦X⟧`.

## References

* Boaz Moav, Ryan Gabrys, Eitan Yaakobi, *Complex DNA Synthesis Sequences*, arXiv:2510.21253
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped PowerSeries

namespace List

section DeletionBallBasic

variable {α β : Type*}

section DecidableEq

variable [DecidableEq α]

/-- The $t$-deletion ball $D(x, t)$ of a finite word `x : List α` for `t : ℤ`: when
`0 ≤ t ≤ x.length`, the finite set of scattered subsequences `y <+ x` satisfying
`y.length + t.toNat = x.length` (constructed from `Subword.subwordFinsetIic`), and `∅` otherwise. -/
def deletionBall (x : List α) (t : ℤ) : Finset (List α) :=
  if 0 ≤ t ∧ t ≤ x.length then
    ((Subword.subwordFinsetIic (Subword.toSubword x)).map
      Subword.ofSubword.toEmbedding).filter fun y ↦ y.length + t.toNat = x.length
  else ∅

lemma deletionBall_def (x : List α) (t : ℤ) :
    deletionBall x t =
      if 0 ≤ t ∧ t ≤ x.length then
        ((Subword.subwordFinsetIic (Subword.toSubword x)).map
          Subword.ofSubword.toEmbedding).filter fun y ↦ y.length + t.toNat = x.length
      else ∅ := rfl

@[simp, grind =] theorem mem_deletionBall {x y : List α} {t : ℤ} :
    y ∈ deletionBall x t ↔ 0 ≤ t ∧ t ≤ x.length ∧ y <+ x ∧ y.length + t.toNat = x.length := by
  rw [deletionBall_def]; split_ifs with ht
  · simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding,
      Subword.mem_subwordFinsetIic, ht.1, ht.2, true_and]
    refine ⟨fun ⟨⟨u, hu, huy⟩, hlen⟩ ↦ ⟨by simpa [← huy] using Subword.le_iff.mp hu, hlen⟩,
      fun ⟨hsub, hlen⟩ ↦ ⟨⟨Subword.toSubword y, Subword.toSubword_le_toSubword.mpr hsub, rfl⟩,
        hlen⟩⟩
  · simp only [Finset.notMem_empty, false_iff, not_and]; exact fun h0 hle _ _ ↦ ht ⟨h0, hle⟩

/-- Natural-number radius specialization of `List.mem_deletionBall`. -/
theorem mem_deletionBall_nat {x y : List α} {t : ℕ} :
    y ∈ deletionBall x (t : ℤ) ↔ t ≤ x.length ∧ y <+ x ∧ y.length + t = x.length := by
  simp [mem_deletionBall]

/-- Every word in `deletionBall x t` is a scattered subsequence (`<+`) of `x`. -/
theorem sublist_of_mem_deletionBall {x y : List α} {t : ℤ} (hy : y ∈ deletionBall x t) :
    y <+ x := (mem_deletionBall.mp hy).2.2.1

/-- Every word `y` in `deletionBall x t` satisfies `(y.length : ℤ) + t = x.length`. -/
theorem length_of_mem_deletionBall {x y : List α} {t : ℤ} (hy : y ∈ deletionBall x t) :
    (y.length : ℤ) + t = x.length := by obtain ⟨_, _, _, _⟩ := mem_deletionBall.mp hy; omega

theorem length_add_toNat_of_mem_deletionBall {x y : List α} {t : ℤ} (hy : y ∈ deletionBall x t) :
    y.length + t.toNat = x.length := (mem_deletionBall.mp hy).2.2.2

theorem nonneg_of_mem_deletionBall {x y : List α} {t : ℤ} (hy : y ∈ deletionBall x t) :
    0 ≤ t := (mem_deletionBall.mp hy).1

theorem le_length_of_mem_deletionBall {x y : List α} {t : ℤ} (hy : y ∈ deletionBall x t) :
    t ≤ x.length := (mem_deletionBall.mp hy).2.1

@[simp] theorem deletionBall_of_neg {x : List α} {t : ℤ} (ht : t < 0) : deletionBall x t = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hy ↦ not_le_of_gt ht (nonneg_of_mem_deletionBall hy)

@[simp] theorem deletionBall_of_length_lt {x : List α} {t : ℤ} (ht : (x.length : ℤ) < t) :
    deletionBall x t = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hy ↦
    not_le_of_gt ht (le_length_of_mem_deletionBall hy)

@[simp, grind =] theorem deletionBall_zero (x : List α) : deletionBall x 0 = {x} := by
  ext y
  simp only [mem_deletionBall, le_refl, Nat.cast_nonneg, Int.toNat_zero, add_zero, true_and,
    Finset.mem_singleton]
  exact ⟨fun ⟨hsub, hlen⟩ ↦ hsub.eq_of_length hlen, fun h ↦ by subst h; exact ⟨.refl _, rfl⟩⟩

@[grind =] theorem card_deletionBall_zero (x : List α) : (deletionBall x 0).card = 1 := by simp

@[simp, grind =] theorem deletionBall_length (x : List α) :
    deletionBall x (x.length : ℤ) = {[]} := by
  ext y
  simp only [mem_deletionBall, Nat.cast_nonneg, le_refl, Int.toNat_natCast, true_and,
    Finset.mem_singleton]
  exact ⟨fun ⟨_, hlen⟩ ↦ length_eq_zero_iff.mp (by omega),
    fun h ↦ by subst h; exact ⟨nil_sublist _, by simp⟩⟩

@[grind =] theorem card_deletionBall_length (x : List α) :
    (deletionBall x (x.length : ℤ)).card = 1 := by simp

/-- Evaluation of `deletionBall` on the empty word `[]` for arbitrary `t : ℤ`. -/
theorem deletionBall_nil (t : ℤ) :
    deletionBall ([] : List α) t = if t = 0 then {[]} else ∅ := by
  split_ifs with ht
  · subst ht; exact deletionBall_zero []
  · exact (lt_or_gt_of_ne ht).elim deletionBall_of_neg fun h ↦
      deletionBall_of_length_lt (by simpa using h)

/-- Sublist monotonicity of deletion balls at equal target word length: if `u <+ v`, `0 ≤ s`,
`0 ≤ t`, and `u.length - s = v.length - t`, then `deletionBall u s ⊆ deletionBall v t`. -/
theorem deletionBall_subset_of_sublist {u v : List α} (huv : u <+ v) {s t : ℤ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hlen : (u.length : ℤ) - s = (v.length : ℤ) - t) :
    deletionBall u s ⊆ deletionBall v t := fun _ hy ↦ by
  obtain ⟨_, _, hyu, hylen⟩ := mem_deletionBall.mp hy
  refine mem_deletionBall.mpr ⟨ht, ?_, hyu.trans huv, ?_⟩ <;> omega

/-- Cardinality monotonicity of deletion balls along `u <+ v` at equal target word length. -/
theorem card_deletionBall_le_of_sublist {u v : List α} (huv : u <+ v) {s t : ℤ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hlen : (u.length : ℤ) - s = (v.length : ℤ) - t) :
    (deletionBall u s).card ≤ (deletionBall v t).card :=
  Finset.card_le_card (deletionBall_subset_of_sublist huv hs ht hlen)

/-- Index-subset extraction characterization of `deletionBall`: for `t ≤ x.length`,
`deletionBall x t` is the image of `x.extractSubword` over index subsets `I` with
`I.card + t = x.length`. -/
theorem image_extractSubword_eq_deletionBall (x : List α) {t : ℕ} (ht : t ≤ x.length) :
    (Finset.univ.filter fun I : Finset (Fin x.length) ↦ I.card + t = x.length).image
        x.extractSubword =
      deletionBall x (t : ℤ) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_deletionBall_nat]
  refine ⟨fun ⟨I, hI, hy⟩ ↦ ⟨ht, hy ▸ x.extractSubword_sublist I, by simp [← hy, hI]⟩, ?_⟩
  rintro ⟨_, hsub, hlen⟩
  obtain ⟨e⟩ := Subword.le_iff_nonempty_embedding.mp (Subword.toSubword_le_toSubword.mpr hsub)
  have hcard : e.img.card + t = x.length := by
    rw [SubwordEmbedding.card_img, Subword.length_toSubword]; exact hlen
  exact ⟨e.img, hcard,
    Subword.ofSubword_inj.mpr ((x.toSubword_extractSubword e.img).trans (Subword.extract_img e))⟩

end DecidableEq

/-- An injective alphabet map commutes with `deletionBall` via letterwise `List.map`. -/
theorem deletionBall_map_of_injective [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (x : List α) (t : ℤ) :
    deletionBall (x.map f) t =
      (deletionBall x t).map ⟨List.map f, List.map_injective_iff.mpr hf⟩ := by
  ext z
  simp only [mem_deletionBall, length_map, Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨ht0, htle, hsub, hlen⟩ ↦ ?_, fun ⟨y, ⟨ht0, htle, hyx, hlen⟩, h⟩ ↦ ?_⟩
  · obtain ⟨y, hyx, rfl⟩ := sublist_map_iff.mp hsub
    exact ⟨y, ⟨ht0, htle, hyx, by simpa using hlen⟩, rfl⟩
  · subst h; exact ⟨ht0, htle, hyx.map f, by simpa using hlen⟩

/-- Injective alphabet maps preserve deletion-ball cardinalities. -/
theorem card_deletionBall_map_of_injective [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (x : List α) (t : ℤ) :
    (deletionBall (x.map f) t).card = (deletionBall x t).card := by
  rw [deletionBall_map_of_injective hf, Finset.card_map]

end DeletionBallBasic

section RunCountAndLevenshtein

variable {α β : Type*} [DecidableEq α]

/-- The number $r(x)$ of maximal contiguous runs of equal symbols in a finite word `x : List α`. -/
def runCount : List α → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: xs => runCount (b :: xs) + if a = b then 0 else 1

lemma runCount_def (x : List α) :
    runCount x = match x with
      | [] => 0
      | [_] => 1
      | a :: b :: xs => runCount (b :: xs) + if a = b then 0 else 1 := by
  cases x with | nil => rfl | cons _ tl => cases tl <;> rfl

@[simp, grind =] theorem runCount_nil : runCount ([] : List α) = 0 := rfl

@[simp, grind =] theorem runCount_singleton (a : α) : runCount [a] = 1 := rfl

@[simp, grind =] theorem runCount_cons_cons (a b : α) (xs : List α) :
    runCount (a :: b :: xs) = runCount (b :: xs) + if a = b then 0 else 1 := rfl

theorem runCount_cons_cons_self (a : α) (xs : List α) :
    runCount (a :: a :: xs) = runCount (a :: xs) := by simp

theorem runCount_cons_cons_of_ne {a b : α} (hab : a ≠ b) (xs : List α) :
    runCount (a :: b :: xs) = runCount (b :: xs) + 1 := by simp [hab]

@[simp, grind =] theorem runCount_eq_zero_iff {x : List α} : x.runCount = 0 ↔ x = [] := by
  induction x with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b xs =>
      simp only [runCount_cons_cons, cons_ne_nil, iff_false]
      have hne : (b :: xs).runCount ≠ 0 := mt ih.mp (cons_ne_nil b xs); omega

/-- A finite word has positive run count if and only if it is nonempty. -/
theorem runCount_pos_iff {x : List α} : 0 < x.runCount ↔ x ≠ [] := by
  rw [Nat.pos_iff_ne_zero, ne_eq, runCount_eq_zero_iff]

/-- The contiguous run count of `x` never exceeds `x.length`. -/
theorem runCount_le_length (x : List α) : x.runCount ≤ x.length := by
  induction x with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b xs => simp only [runCount_cons_cons, length_cons] at ih ⊢; split_ifs <;> omega

/-- An injective alphabet map preserves `runCount`. -/
theorem runCount_map_of_injective [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (x : List α) : (x.map f).runCount = x.runCount := by
  induction x with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b xs =>
      rw [map_cons, map_cons, runCount_cons_cons, ← map_cons, ih, runCount_cons_cons]
      simp only [hf.eq_iff]

/-- For `0 < n`, the constant word `replicate n a` has contiguous run count `1`. -/
theorem runCount_replicate {n : ℕ} (hn : 0 < n) (a : α) : (replicate n a).runCount = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => rfl
  | succ k ih => simpa [replicate_succ] using ih (Nat.succ_pos k)

/-- A word `x` satisfies `x.runCount = 1` if and only if `x` is a nonempty constant word
`replicate n a` with `0 < n`. -/
theorem runCount_eq_one_iff {x : List α} :
    x.runCount = 1 ↔ ∃ a : α, ∃ n : ℕ, 0 < n ∧ x = replicate n a := by
  induction x with
  | nil =>
    refine ⟨fun h ↦ by simp at h, fun ⟨_, _, hn, hnil⟩ ↦ ?_⟩
    exact absurd (congrArg length hnil) (by simp; omega)
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨fun _ ↦ ⟨a, 1, Nat.one_pos, rfl⟩, fun _ ↦ rfl⟩
    | cons b xs =>
      have hpos : 0 < (b :: xs).runCount := runCount_pos_iff.mpr (cons_ne_nil b xs)
      constructor
      · intro h1
        have hab : a = b := by by_contra hne; rw [runCount_cons_cons_of_ne hne] at h1; omega
        subst hab; rw [runCount_cons_cons_self] at h1
        obtain ⟨c, n, hn, hrep⟩ := ih.mp h1
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        obtain rfl : a = c := (List.cons.inj hrep).1
        exact ⟨a, m + 2, by omega, congrArg (cons a) hrep⟩
      · rintro ⟨c, n, _, hrep⟩
        have hlen : 2 ≤ n := by have := congrArg length hrep; simp at this; omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        simp only [replicate_succ, List.cons.injEq] at hrep
        rcases hrep with ⟨rfl, rfl, rfl⟩
        rw [runCount_cons_cons_self]
        exact ih.mpr ⟨_, m + 1, Nat.succ_pos m, rfl⟩

/-- A word `x` satisfies `x.runCount = x.length` if and only if adjacent entries of `x` are
distinct (`x.IsChain (· ≠ ·)`). -/
theorem runCount_eq_length_iff {x : List α} : x.runCount = x.length ↔ x.IsChain (· ≠ ·) := by
  induction x with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b xs =>
      have hle : (b :: xs).runCount ≤ (b :: xs).length := runCount_le_length (b :: xs)
      rw [runCount_cons_cons, length_cons, isChain_cons_cons, ← ih]
      split_ifs with hab
      · subst hab
        simp only [add_zero, ne_eq, not_true_eq_false, false_and, iff_false]
        simp only [length_cons] at hle ⊢; omega
      · simp only [ne_eq, hab, not_false_eq_true, true_and]; omega

/-- Decomposition of the single-deletion ball of `a :: b :: xs`: deleting the head gives `b :: xs`,
while retaining the head prepends `a` to `deletionBall (b :: xs) 1`. -/
theorem deletionBall_cons_cons_one (a b : α) (xs : List α) :
    deletionBall (a :: b :: xs) 1 =
      insert (b :: xs)
        ((deletionBall (b :: xs) 1).map ⟨List.cons a, fun _ _ h ↦ (List.cons.inj h).2⟩) := by
  ext y; simp only [Finset.mem_insert, Finset.mem_map]
  change y ∈ deletionBall (a :: b :: xs) ((1 : ℕ) : ℤ) ↔
    y = b :: xs ∨ ∃ z ∈ deletionBall (b :: xs) ((1 : ℕ) : ℤ), a :: z = y
  simp only [mem_deletionBall_nat, length_cons]
  refine ⟨fun ⟨_, hsub, hlen⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases sublist_cons_iff.mp hsub with hy | ⟨z, rfl, hz⟩
    · exact Or.inl (hy.eq_of_length (by simp; omega))
    · exact Or.inr ⟨z, ⟨by omega, hz, by simp at hlen; omega⟩, rfl⟩
  · rcases h with rfl | ⟨z, ⟨_, hz, hlen⟩, rfl⟩
    · exact ⟨by omega, sublist_cons_self a (b :: xs), by simp⟩
    · exact ⟨by omega, cons_sublist_cons.mpr hz, by simp; omega⟩

/-- **Levenshtein's single-deletion theorem**: for every finite word `x : List α`, the cardinality
of the $1$-deletion ball `deletionBall x 1` equals the contiguous run count `x.runCount`. -/
theorem card_deletionBall_one_eq_runCount (x : List α) :
    (deletionBall x 1).card = x.runCount := by
  induction x with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simpa using card_deletionBall_length [a]
    | cons b xs =>
      have hxs : xs ∈ deletionBall (b :: xs) 1 := by
        change xs ∈ deletionBall (b :: xs) ((1 : ℕ) : ℤ)
        exact mem_deletionBall_nat.mpr ⟨by simp, sublist_cons_self b xs, by simp⟩
      by_cases hab : a = b
      · subst hab; rw [deletionBall_cons_cons_one, runCount_cons_cons_self]
        have hmem : a :: xs ∈ (deletionBall (a :: xs) 1).map
            ⟨List.cons a, fun _ _ h ↦ (List.cons.inj h).2⟩ := Finset.mem_map.mpr ⟨xs, hxs, rfl⟩
        rw [Finset.insert_eq_of_mem hmem, Finset.card_map, ih]
      · rw [deletionBall_cons_cons_one, runCount_cons_cons_of_ne hab]
        have hnotMem : b :: xs ∉ (deletionBall (b :: xs) 1).map
            ⟨List.cons a, fun _ _ h ↦ (List.cons.inj h).2⟩ := fun hmem ↦ by
          obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hmem; exact hab (List.cons.inj hz).1
        rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, ih]

/-- Every nonempty word `x` satisfies `1 ≤ (deletionBall x 1).card`. -/
theorem one_le_card_deletionBall_one_of_ne_nil {x : List α} (hx : x ≠ []) :
    1 ≤ (deletionBall x 1).card := by
  rw [card_deletionBall_one_eq_runCount]; exact runCount_pos_iff.mpr hx

/-- For every word `x`, `(deletionBall x 1).card ≤ x.length`. -/
theorem card_deletionBall_one_le_length (x : List α) :
    (deletionBall x 1).card ≤ x.length := by
  rw [card_deletionBall_one_eq_runCount]; exact x.runCount_le_length

/-- Characterization of words with `|D(x, 1)| = 1` as nonempty constant words. -/
theorem card_deletionBall_one_eq_one_iff {x : List α} :
    (deletionBall x 1).card = 1 ↔ ∃ a : α, ∃ n : ℕ, 0 < n ∧ x = replicate n a := by
  rw [card_deletionBall_one_eq_runCount, runCount_eq_one_iff]

/-- Characterization of words with `|D(x, 1)| = |x|` as adjacent-distinct words. -/
theorem card_deletionBall_one_eq_length_iff {x : List α} :
    (deletionBall x 1).card = x.length ↔ x.IsChain (· ≠ ·) := by
  rw [card_deletionBall_one_eq_runCount, runCount_eq_length_iff]

end RunCountAndLevenshtein

section FirstSymbolsAndHirschbergPartition

variable {α : Type*} [DecidableEq α]

/-- The leading symbol set $\Sigma_{x, t}$ of distinct symbols occurring in the prefix
`x.take (t + 1)` of length at most `t + 1`. -/
def firstSymbols (x : List α) (t : ℕ) : Finset α := (x.take (t + 1)).toFinset

lemma firstSymbols_def (x : List α) (t : ℕ) :
    firstSymbols x t = (x.take (t + 1)).toFinset := rfl

@[simp, grind =] theorem mem_firstSymbols {x : List α} {t : ℕ} {a : α} :
    a ∈ firstSymbols x t ↔ a ∈ x.take (t + 1) := by simp [firstSymbols_def]

/-- A symbol `a` belongs to `firstSymbols x t` if and only if `a ∈ x` and its $0$-indexed first
occurrence `x.idxOf a` satisfies `x.idxOf a ≤ t`. -/
theorem mem_firstSymbols_iff_idxOf_le {x : List α} {t : ℕ} {a : α} :
    a ∈ firstSymbols x t ↔ a ∈ x ∧ x.idxOf a ≤ t := by
  rw [mem_firstSymbols]
  induction x generalizing t with
  | nil => simp
  | cons b xs ih =>
    by_cases hba : b = a
    · subst hba; simp
    · have hab : a ≠ b := Ne.symm hba
      cases t with
      | zero => simp [take_succ_cons, hab, idxOf_cons_ne _ hba]
      | succ t =>
        simp only [take_succ_cons, mem_cons, hab, false_or, idxOf_cons_ne _ hba, ih,
          Nat.succ_le_succ_iff]

private lemma card_toFinset_le_length (l : List α) : l.toFinset.card ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [toFinset_cons]; exact (Finset.card_insert_le a l.toFinset).trans (Nat.succ_le_succ ih)

/-- `(firstSymbols x t).card` is bounded by `t + 1`. -/
theorem card_firstSymbols_le_succ (x : List α) (t : ℕ) :
    (firstSymbols x t).card ≤ t + 1 :=
  (card_toFinset_le_length (x.take (t + 1))).trans (length_take_le (t + 1) x)

/-- Over a finite alphabet `α`, `(firstSymbols x t).card ≤ Fintype.card α`. -/
theorem card_firstSymbols_le_card [Fintype α] (x : List α) (t : ℕ) :
    (firstSymbols x t).card ≤ Fintype.card α := Finset.card_le_univ _

private lemma cons_sublist_iff_sublist_drop_idxOf {x : List α} {a : α} {z : List α} :
    a :: z <+ x ↔ a ∈ x ∧ z <+ x.drop (x.idxOf a + 1) := by
  induction x with
  | nil => simp
  | cons b xs ih =>
    rcases eq_or_ne b a with rfl | hba
    · simp only [idxOf_cons_self, zero_add, drop_succ_cons, drop_zero, mem_cons, true_or, true_and]
      refine ⟨fun h ↦ ?_, cons_sublist_cons.mpr⟩
      rcases sublist_cons_iff.mp h with hxs | ⟨w, hw_eq, hw⟩
      · exact (sublist_cons_self _ z).trans hxs
      · exact (List.cons.inj hw_eq).2 ▸ hw
    · have hab : a ≠ b := Ne.symm hba
      simp only [mem_cons, hab, false_or, idxOf_cons_ne _ hba, drop_succ_cons, ← ih]
      refine ⟨fun h ↦ ?_, fun h ↦ h.trans (sublist_cons_self b xs)⟩
      rcases sublist_cons_iff.mp h with hxs | ⟨_, hw_eq, _⟩
      · exact hxs
      · exact absurd (List.cons.inj hw_eq).1 hab

/-- **Hirschberg's first-appearance partition**: for `t < x.length`, the deletion ball
`deletionBall x t` partitions disjointly according to the leading symbol `a ∈ firstSymbols x t`,
matching `a` to its earliest occurrence `x.idxOf a`. -/
theorem deletionBall_eq_biUnion_firstSymbols {x : List α} {t : ℕ} (ht : t < x.length) :
    deletionBall x (t : ℕ) =
      (firstSymbols x t).biUnion fun a ↦
        (deletionBall (x.drop (x.idxOf a + 1)) ((t : ℤ) - x.idxOf a)).map
          ⟨List.cons a, fun _ _ h ↦ (List.cons.inj h).2⟩ := by
  ext y; cases y with
  | nil =>
    simp only [mem_deletionBall_nat, length_nil, zero_add, Finset.mem_biUnion, Finset.mem_map]
    exact ⟨fun ⟨_, _, hlen⟩ ↦ by omega, fun ⟨_, _, _, _, hbw⟩ ↦ by cases hbw⟩
  | cons a z =>
    rw [mem_deletionBall_nat, cons_sublist_iff_sublist_drop_idxOf, length_cons]
    simp only [Finset.mem_biUnion, mem_firstSymbols_iff_idxOf_le, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨hax, hzsub⟩, hlen⟩
      have hidx_lt : x.idxOf a < x.length := idxOf_lt_length_iff.mpr hax
      have hz_le : z.length ≤ x.length - (x.idxOf a + 1) := by
        simpa [length_drop] using hzsub.length_le
      refine ⟨a, ⟨hax, by omega⟩, z, mem_deletionBall.mpr ?_, rfl⟩
      simp only [length_drop]; exact ⟨by omega, by omega, hzsub, by omega⟩
    · rintro ⟨b, ⟨hbx, hb_le⟩, w, hw_mem, hbw⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj hbw
      obtain ⟨_, _, hwsub, hwlen⟩ := mem_deletionBall.mp hw_mem
      simp only [length_drop] at hwlen
      have hidx_lt : x.idxOf b < x.length := idxOf_lt_length_iff.mpr hbx
      exact ⟨ht.le, ⟨hbx, hwsub⟩, by omega⟩

/-- **Hirschberg's deletion-ball cardinality sum**: for `t < x.length`, `(deletionBall x t).card`
equals the sum over `a ∈ firstSymbols x t` of the suffix deletion-ball sizes after `x.idxOf a`. -/
theorem card_deletionBall_eq_sum_firstSymbols {x : List α} {t : ℕ} (ht : t < x.length) :
    (deletionBall x (t : ℕ)).card =
      ∑ a ∈ firstSymbols x t,
        (deletionBall (x.drop (x.idxOf a + 1)) ((t : ℤ) - x.idxOf a)).card := by
  rw [deletionBall_eq_biUnion_firstSymbols ht, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.card_map _
  · intro a _ b _ hab; change _root_.Disjoint _ _; rw [Finset.disjoint_left]
    intro y hya hyb
    obtain ⟨za, _, rfl⟩ := Finset.mem_map.mp hya
    obtain ⟨zb, _, hzb⟩ := Finset.mem_map.mp hyb
    exact hab (List.cons.inj hzb).1.symm

/-- Evaluating Hirschberg's suffix sum at the boundary `t = x.length` yields `0`, because every
suffix `x.drop (x.idxOf a + 1)` has length strictly smaller than `x.length - x.idxOf a`. -/
theorem sum_firstSymbols_card_deletionBall_at_length_eq_zero (x : List α) :
    ∑ a ∈ firstSymbols x x.length,
        (deletionBall (x.drop (x.idxOf a + 1)) ((x.length : ℤ) - x.idxOf a)).card = 0 := by
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have hlt : x.idxOf a < x.length := idxOf_lt_length_iff.mpr (mem_firstSymbols_iff_idxOf_le.mp ha).1
  rw [deletionBall_of_length_lt (by simp only [length_drop]; omega)]; rfl

/-- **Sharpness of `t < x.length` in Hirschberg's partition**: on `x = [0]` and `t = 1 = x.length`,
`(deletionBall [0] 1).card = 1` whereas Hirschberg's first-appearance sum equals `0`. -/
theorem card_deletionBall_ne_sum_firstSymbols_at_length :
    (deletionBall ([0] : List ℕ) (1 : ℕ)).card ≠
      ∑ a ∈ firstSymbols ([0] : List ℕ) 1,
        (deletionBall (([0] : List ℕ).drop (([0] : List ℕ).idxOf a + 1))
          ((1 : ℤ) - ([0] : List ℕ).idxOf a)).card := by
  have h1 : (deletionBall ([0] : List ℕ) (1 : ℕ)).card = 1 := card_deletionBall_length [0]
  have h0 := sum_firstSymbols_card_deletionBall_at_length_eq_zero ([0] : List ℕ)
  dsimp at h0; rw [h1, h0]; exact one_ne_zero

end FirstSymbolsAndHirschbergPartition

section PeriodicFinWordAndMaximality

/-- The length-$n$ cyclic periodic word $p_{m, n}$ over `Fin m`, whose $i$-th letter is
`Fin.ofNat m i.1` ($i \bmod m$). -/
def periodicFinWord (m : ℕ) [NeZero m] (n : ℕ) : List (Fin m) :=
  List.ofFn fun i : Fin n ↦ Fin.ofNat m i.val

lemma periodicFinWord_def (m : ℕ) [NeZero m] (n : ℕ) :
    periodicFinWord m n = List.ofFn fun i : Fin n ↦ Fin.ofNat m i.val := rfl

@[simp, grind =] theorem length_periodicFinWord (m : ℕ) [NeZero m] (n : ℕ) :
    (periodicFinWord m n).length = n := by simp [periodicFinWord_def]

@[simp, grind =] theorem getElem_periodicFinWord (m : ℕ) [NeZero m] (n i : ℕ)
    (hi : i < (periodicFinWord m n).length) :
    (periodicFinWord m n)[i] = Fin.ofNat m i := by simp [periodicFinWord_def]

@[simp, grind =] theorem periodicFinWord_zero (m : ℕ) [NeZero m] : periodicFinWord m 0 = [] := rfl

/-- Appending `Fin.ofNat m n` extends `periodicFinWord m n` to `periodicFinWord m (n + 1)`. -/
theorem periodicFinWord_succ (m : ℕ) [NeZero m] (n : ℕ) :
    periodicFinWord m (n + 1) = periodicFinWord m n ++ [Fin.ofNat m n] := by
  refine ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_periodicFinWord]
  by_cases hin : i < n
  · rw [getElem_append_left (by simpa using hin), getElem_periodicFinWord]
  · obtain rfl : i = n := by simp at hi₁; omega
    simp [getElem_append_right]

/-- Truncating `periodicFinWord m n` to `k` letters yields `periodicFinWord m (min k n)`. -/
@[simp] theorem take_periodicFinWord (m : ℕ) [NeZero m] (n k : ℕ) :
    (periodicFinWord m n).take k = periodicFinWord m (min k n) := by
  refine ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_take, getElem_periodicFinWord, getElem_periodicFinWord]

/-- Whenever `n₁ ≤ n₂`, `periodicFinWord m n₁` is a prefix (hence subsequence) of
`periodicFinWord m n₂`. -/
theorem periodicFinWord_sublist_of_le (m : ℕ) [NeZero m] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    periodicFinWord m n₁ <+ periodicFinWord m n₂ := by
  have htake : (periodicFinWord m n₂).take n₁ = periodicFinWord m n₁ := by
    rw [take_periodicFinWord, Nat.min_eq_left h]
  exact htake ▸ take_sublist n₁ (periodicFinWord m n₂)

private lemma mod_add_sub_mod {m : ℕ} (hm : 0 < m) {a : ℕ} (ha : a < m) (s : ℕ) :
    (s + (a + m - s % m) % m) % m = a := by
  have hr : s % m < m := Nat.mod_lt s hm
  have hsum : s % m + (a + m - s % m) = a + m := by omega
  rw [← Nat.mod_add_mod, Nat.add_mod_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma add_mod_sub_mod {m : ℕ} (hm : 0 < m) {v : ℕ} (hv : v < m) (s : ℕ) :
    ((s + v) % m + m - s % m) % m = v := by
  have hr : s % m < m := Nat.mod_lt s hm
  rw [Nat.add_mod s v m, Nat.mod_eq_of_lt hv]
  by_cases hlt : s % m + v < m
  · rw [Nat.mod_eq_of_lt hlt, show s % m + v + m - s % m = v + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hv]
  · have hge : m ≤ s % m + v := Nat.le_of_not_lt hlt
    have hlt2 : s % m + v - m < m := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2,
      show s % m + v - m + m - s % m = v by omega, Nat.mod_eq_of_lt hv]

/-- The $k$-step cyclic shift permutation `x ↦ Fin.ofNat m (x.1 + k)` on `Fin m`. -/
def periodicShiftPerm (m : ℕ) [NeZero m] (k : ℕ) : Equiv.Perm (Fin m) where
  toFun x := Fin.ofNat m (x.val + k)
  invFun y := Fin.ofNat m (y.val + m - k % m)
  left_inv x := by
    ext; simp only [Fin.val_ofNat]
    simpa [Nat.add_comm] using add_mod_sub_mod (NeZero.pos m) x.isLt k
  right_inv y := by
    ext; simp only [Fin.val_ofNat]; rw [Nat.add_comm]
    exact mod_add_sub_mod (NeZero.pos m) y.isLt k

lemma periodicShiftPerm_def (m : ℕ) [NeZero m] (k : ℕ) (x : Fin m) :
    periodicShiftPerm m k x = Fin.ofNat m (x.val + k) := rfl

@[simp, grind =] theorem periodicShiftPerm_apply (m : ℕ) [NeZero m] (k : ℕ) (x : Fin m) :
    periodicShiftPerm m k x = Fin.ofNat m (x.val + k) := rfl

@[simp, grind =] theorem periodicShiftPerm_symm_apply (m : ℕ) [NeZero m] (k : ℕ) (y : Fin m) :
    (periodicShiftPerm m k).symm y = Fin.ofNat m (y.val + m - k % m) := rfl

/-- Deleting the first `k` symbols of `periodicFinWord m n` yields the image of
`periodicFinWord m (n - k)` under the cyclic shift `x ↦ Fin.ofNat m (x.1 + k)`. -/
theorem drop_periodicFinWord (m : ℕ) [NeZero m] (n k : ℕ) :
    (periodicFinWord m n).drop k =
      (periodicFinWord m (n - k)).map fun x ↦ Fin.ofNat m (x.val + k) := by
  refine ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_drop, getElem_periodicFinWord, getElem_map, getElem_periodicFinWord]
  ext; simp only [Fin.val_ofNat]; rw [Nat.add_comm k i, Nat.mod_add_mod]

/-- Deleting `k` symbols from `periodicFinWord m n` preserves deletion-ball cardinalities at every
radius `s : ℤ`, identifying them with those of `periodicFinWord m (n - k)`. -/
theorem card_deletionBall_drop_periodicFinWord (m : ℕ) [NeZero m] (n k : ℕ) (s : ℤ) :
    (deletionBall ((periodicFinWord m n).drop k) s).card =
      (deletionBall (periodicFinWord m (n - k)) s).card := by
  have hinj : Function.Injective (fun x : Fin m ↦ Fin.ofNat m (x.val + k)) :=
    (periodicShiftPerm m k).injective
  rw [drop_periodicFinWord]; exact card_deletionBall_map_of_injective hinj _ s

private lemma idxOf_periodicFinWord {m n : ℕ} [NeZero m] {a : Fin m} (ha : a.val < n) :
    (periodicFinWord m n).idxOf a = a.val := by
  have hlen : a.val < (periodicFinWord m n).length := by simpa using ha
  have hget : (periodicFinWord m n)[a.val] = a := by
    rw [getElem_periodicFinWord]; ext; simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt a.isLt
  have htake_len : a.val < ((periodicFinWord m n).take (a.val + 1)).length := by simp; omega
  have hmem_fs : a ∈ firstSymbols (periodicFinWord m n) a.val := by
    rw [mem_firstSymbols]
    have hgt : ((periodicFinWord m n).take (a.val + 1))[a.val] = a := by rw [getElem_take, hget]
    have hmem_take := getElem_mem htake_len; rwa [hgt] at hmem_take
  apply le_antisymm (mem_firstSymbols_iff_idxOf_le.mp hmem_fs).2
  by_contra hlt; push Not at hlt
  have hmem : a ∈ periodicFinWord m n := hget ▸ getElem_mem hlen
  have heq := getElem_idxOf (xs := periodicFinWord m n) (idxOf_lt_length_iff.mpr hmem)
  rw [getElem_periodicFinWord] at heq
  have hval : ((periodicFinWord m n).idxOf a) % m = a.val := congrArg Fin.val heq
  rw [Nat.mod_eq_of_lt (lt_trans hlt a.isLt)] at hval; omega

private lemma mem_firstSymbols_periodicFinWord_iff {m n t : ℕ} [NeZero m] (ht : t < n)
    (a : Fin m) : a ∈ firstSymbols (periodicFinWord m n) t ↔ a.val ≤ t := by
  rw [mem_firstSymbols_iff_idxOf_le]
  refine ⟨fun ⟨hmem, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have heq := getElem_idxOf (xs := periodicFinWord m n) (idxOf_lt_length_iff.mpr hmem)
    rw [getElem_periodicFinWord] at heq
    have hval : ((periodicFinWord m n).idxOf a) % m = a.val := congrArg Fin.val heq
    have hmod_le := Nat.mod_le ((periodicFinWord m n).idxOf a) m; omega
  · have ha_lt_n : a.val < n := lt_of_le_of_lt hle ht
    have hlen : a.val < (periodicFinWord m n).length := by simpa using ha_lt_n
    have hget : (periodicFinWord m n)[a.val] = a := by
      rw [getElem_periodicFinWord]; ext; simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt a.isLt
    exact ⟨hget ▸ getElem_mem hlen, by rw [idxOf_periodicFinWord ha_lt_n]; exact hle⟩

/-- **Hirschberg's periodic deletion-ball recurrence**: for `t < n` (in particular, for every
`1 ≤ t < n`), `(deletionBall (periodicFinWord m n) t).card` satisfies the $m$-step recurrence
summing `(deletionBall (periodicFinWord m (n - i)) (t - i + 1)).card` over `1 ≤ i ≤ m`. -/
theorem card_deletionBall_periodicFinWord_eq_sum {m n t : ℕ} [NeZero m] (ht : t < n) :
    (deletionBall (periodicFinWord m n) (t : ℤ)).card =
      ∑ i ∈ Finset.Icc 1 m,
        (deletionBall (periodicFinWord m (n - i)) ((t : ℤ) - i + 1)).card := by
  have hm0 : 0 < m := NeZero.pos m
  have hlen : t < (periodicFinWord m n).length := by simpa using ht
  rw [card_deletionBall_eq_sum_firstSymbols hlen]
  have hfilter : firstSymbols (periodicFinWord m n) t =
      Finset.univ.filter (fun a : Fin m ↦ a.val ≤ t) := by
    ext a; simp [mem_firstSymbols_periodicFinWord_iff ht]
  rw [hfilter]
  have hsum_univ :
      ∑ a ∈ Finset.univ.filter (fun a : Fin m ↦ a.val ≤ t),
          (deletionBall ((periodicFinWord m n).drop ((periodicFinWord m n).idxOf a + 1))
            ((t : ℤ) - (periodicFinWord m n).idxOf a)).card =
        ∑ a : Fin m,
          (deletionBall (periodicFinWord m (n - (a.val + 1))) ((t : ℤ) - a.val)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin m ↦ a.val ≤ t)]
    have hzero : ∑ a ∈ Finset.univ.filter (fun a : Fin m ↦ ¬ a.val ≤ t),
        (deletionBall (periodicFinWord m (n - (a.val + 1))) ((t : ℤ) - a.val)).card = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha
      rw [deletionBall_of_neg (by omega), Finset.card_empty]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [idxOf_periodicFinWord (lt_of_le_of_lt ha ht), card_deletionBall_drop_periodicFinWord]
  rw [hsum_univ]
  refine Finset.sum_bij (fun (a : Fin m) _ ↦ a.val + 1)
    (fun a _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun a₁ _ a₂ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ ⟨⟨i - 1, by have := (Finset.mem_Icc.mp hi).2; omega⟩,
      Finset.mem_univ _, by have := (Finset.mem_Icc.mp hi).1; dsimp; omega⟩)
    (fun a _ ↦ by congr 2; omega)

private lemma sum_eq_sum_orderEmbOfFin (I : Finset ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ I, g k = ∑ r : Fin I.card, g (I.orderEmbOfFin rfl r) := by
  symm
  refine Finset.sum_bij (fun (r : Fin I.card) _ ↦ I.orderEmbOfFin rfl r)
    (fun r _ ↦ Finset.orderEmbOfFin_mem I rfl r)
    (fun r₁ _ r₂ _ h ↦ (I.orderEmbOfFin rfl).injective h)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  have hk_mem : k ∈ Finset.univ.map (I.orderEmbOfFin rfl).toEmbedding := by simpa using hk
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hk_mem; exact ⟨r, Finset.mem_univ r, rfl⟩

private lemma id_le_orderEmbOfFin (I : Finset ℕ) (r : Fin I.card) :
    r.val ≤ I.orderEmbOfFin rfl r := by
  rcases r with ⟨rv, hrv⟩
  induction rv with
  | zero => exact Nat.zero_le _
  | succ rv ihr =>
    have hlt_emb : I.orderEmbOfFin rfl ⟨rv, Nat.lt_of_succ_lt hrv⟩ <
        I.orderEmbOfFin rfl ⟨rv + 1, hrv⟩ :=
      (I.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (Nat.lt_succ_self rv))
    have hprev : rv ≤ I.orderEmbOfFin rfl ⟨rv, Nat.lt_of_succ_lt hrv⟩ :=
      ihr (Nat.lt_of_succ_lt hrv)
    change rv + 1 ≤ I.orderEmbOfFin rfl ⟨rv + 1, hrv⟩; omega

/-- **Calabi–Hartnett–Hirschberg periodic maximality**: over any finite alphabet `α` of cardinality
`m` (`[NeZero m]`), every word `x : List α` and integer `t : ℤ` satisfy
`(deletionBall x t).card ≤ (deletionBall (periodicFinWord m x.length) t).card`. -/
theorem card_deletionBall_le_periodicFinWord {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} [NeZero m] (hm : Fintype.card α = m) (x : List α) (t : ℤ) :
    (deletionBall x t).card ≤ (deletionBall (periodicFinWord m x.length) t).card := by
  have hm0 : 0 < m := NeZero.pos m
  suffices hmain : ∀ n : ℕ, ∀ w : List α, w.length = n → ∀ s : ℤ,
      (deletionBall w s).card ≤ (deletionBall (periodicFinWord m n) s).card from
    hmain x.length x rfl t
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw s
    by_cases hs0 : s < 0
    · simp [deletionBall_of_neg hs0]
    push Not at hs0
    by_cases hsn : (n : ℤ) < s
    · rw [← hw] at hsn; simp [deletionBall_of_length_lt hsn]
    push Not at hsn
    obtain ⟨t₀, rfl⟩ : ∃ t₀ : ℕ, (t₀ : ℤ) = s := ⟨s.toNat, Int.toNat_of_nonneg hs0⟩
    rcases eq_or_lt_of_le (Int.ofNat_le.mp hsn) with rfl | ht₀_lt
    · subst hw
      have h1 := card_deletionBall_length w
      have h2 := card_deletionBall_length (periodicFinWord m w.length)
      rw [length_periodicFinWord] at h2; omega
    · have hlt_w : t₀ < w.length := hw ▸ ht₀_lt
      rw [card_deletionBall_eq_sum_firstSymbols hlt_w,
        card_deletionBall_periodicFinWord_eq_sum ht₀_lt]
      let g : ℕ → ℕ := fun k ↦
        (deletionBall (periodicFinWord m (n - (k + 1))) ((t₀ : ℤ) - k)).card
      have hg_anti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ t₀ → g k₂ ≤ g k₁ :=
        fun {k₁ k₂} hk₁₂ hk₂t ↦ card_deletionBall_le_of_sublist
          (periodicFinWord_sublist_of_le m (by omega : n - (k₂ + 1) ≤ n - (k₁ + 1)))
          (by omega) (by omega) (by simp [length_periodicFinWord]; omega)
      have hstep1 : ∑ a ∈ firstSymbols w t₀,
          (deletionBall (w.drop (w.idxOf a + 1)) ((t₀ : ℤ) - w.idxOf a)).card ≤
            ∑ a ∈ firstSymbols w t₀, g (w.idxOf a) := Finset.sum_le_sum fun a ha ↦ by
        obtain ⟨haw, _⟩ := mem_firstSymbols_iff_idxOf_le.mp ha
        have hidx_lt : w.idxOf a < n := hw ▸ idxOf_lt_length_iff.mpr haw
        exact ih (n - (w.idxOf a + 1)) (by omega) (w.drop (w.idxOf a + 1))
          (by simp [hw]) ((t₀ : ℤ) - w.idxOf a)
      let S := firstSymbols w t₀
      have hinj : Set.InjOn w.idxOf (S : Set α) := fun a ha b hb heq ↦ by
        have heq' : w.idxOf a = w.idxOf b := heq
        obtain ⟨haw, _⟩ := mem_firstSymbols_iff_idxOf_le.mp ha
        obtain ⟨hbw, _⟩ := mem_firstSymbols_iff_idxOf_le.mp hb
        have hga : w[w.idxOf a] = a := getElem_idxOf (idxOf_lt_length_iff.mpr haw)
        have hgb : w[w.idxOf b] = b := getElem_idxOf (idxOf_lt_length_iff.mpr hbw)
        simp only [heq'] at hga; exact hga.symm.trans hgb
      let I : Finset ℕ := S.image w.idxOf
      have hI_card : I.card ≤ m := by
        rw [Finset.card_image_of_injOn hinj, ← hm]; exact card_firstSymbols_le_card w t₀
      have hI_le : ∀ k ∈ I, k ≤ t₀ := fun k hk ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
        exact (mem_firstSymbols_iff_idxOf_le.mp ha).2
      have hsum_I : ∑ a ∈ S, g (w.idxOf a) = ∑ r : Fin I.card, g (I.orderEmbOfFin rfl r) := by
        rw [← Finset.sum_image hinj, sum_eq_sum_orderEmbOfFin I g]
      have hstep2 : ∑ r : Fin I.card, g (I.orderEmbOfFin rfl r) ≤ ∑ r : Fin I.card, g r.val :=
        Finset.sum_le_sum fun r _ ↦
          hg_anti (id_le_orderEmbOfFin I r) (hI_le _ (Finset.orderEmbOfFin_mem I rfl r))
      have hstep3 : ∑ r : Fin I.card, g r.val ≤ ∑ r : Fin m, g r.val := by
        have hmap : ∑ r : Fin I.card, g r.val =
            ∑ r ∈ Finset.univ.map (Fin.castLEEmb hI_card), g r.val := by rw [Finset.sum_map]; rfl
        rw [hmap]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hstep4 : ∑ r : Fin m, g r.val =
          ∑ i ∈ Finset.Icc 1 m,
            (deletionBall (periodicFinWord m (n - i)) ((t₀ : ℤ) - i + 1)).card :=
        Finset.sum_bij (fun (r : Fin m) _ ↦ r.val + 1)
          (fun r _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          (fun r₁ _ r₂ _ h ↦ Fin.ext (by omega))
          (fun i hi ↦ ⟨⟨i - 1, by have := (Finset.mem_Icc.mp hi).2; omega⟩,
            Finset.mem_univ _, by have := (Finset.mem_Icc.mp hi).1; dsimp; omega⟩)
          (fun r _ ↦ by dsimp [g]; congr 2; omega)
      exact hstep1.trans (hsum_I.le.trans (hstep2.trans (hstep3.trans hstep4.le)))

end PeriodicFinWordAndMaximality

section SkipVectorsAndGeneratingFunction

/-- The finite set $\mathcal{S}_{m, k, t}$ of skipping vectors `v : Fin k → Fin m` whose coordinate
sum satisfies `∑ j, (v j : ℕ) ≤ t`. -/
def periodicSkipVectors (m k t : ℕ) : Finset (Fin k → Fin m) :=
  Finset.univ.filter fun v ↦ ∑ j, (v j : ℕ) ≤ t

lemma periodicSkipVectors_def (m k t : ℕ) :
    periodicSkipVectors m k t = Finset.univ.filter fun v ↦ ∑ j, (v j : ℕ) ≤ t := rfl

@[simp, grind =] theorem mem_periodicSkipVectors {m k t : ℕ} {v : Fin k → Fin m} :
    v ∈ periodicSkipVectors m k t ↔ ∑ j, (v j : ℕ) ≤ t := by simp [periodicSkipVectors_def]

/-- Greedy matched index `j + ∑_{r ≤ j} v r` associated to coordinate `j` of a skipping vector
`v : Fin k → Fin m`. -/
def skipPos {m k : ℕ} (v : Fin k → Fin m) (j : Fin k) : ℕ :=
  j.val + ∑ r ∈ Finset.univ.filter (· ≤ j), (v r : ℕ)

lemma skipPos_def {m k : ℕ} (v : Fin k → Fin m) (j : Fin k) :
    skipPos v j = j.val + ∑ r ∈ Finset.univ.filter (· ≤ j), (v r : ℕ) := rfl

private lemma skipPos_zero {m k : ℕ} (v : Fin k → Fin m) (hk : 0 < k) :
    skipPos v ⟨0, hk⟩ = (v ⟨0, hk⟩ : ℕ) := by
  have hfilt : Finset.univ.filter (fun r : Fin k ↦ r ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
    ext r; simp [Fin.le_def, Fin.ext_iff]
  simp [skipPos_def, hfilt]

private lemma skipPos_succ {m k : ℕ} (v : Fin k → Fin m) {j : ℕ} (hj : j + 1 < k) :
    skipPos v ⟨j + 1, hj⟩ = skipPos v ⟨j, Nat.lt_of_succ_lt hj⟩ + 1 + (v ⟨j + 1, hj⟩ : ℕ) := by
  let j₀ : Fin k := ⟨j, Nat.lt_of_succ_lt hj⟩
  let j₁ : Fin k := ⟨j + 1, hj⟩
  have hfilt : Finset.univ.filter (· ≤ j₁) = insert j₁ (Finset.univ.filter (· ≤ j₀)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff, j₀, j₁]; omega
  have hnotMem : j₁ ∉ Finset.univ.filter (· ≤ j₀) := by simp [Fin.le_def, j₀, j₁]
  simp only [skipPos_def]
  change (j + 1) + ∑ r ∈ Finset.univ.filter (· ≤ j₁), (v r : ℕ) =
    (j + ∑ r ∈ Finset.univ.filter (· ≤ j₀), (v r : ℕ)) + 1 + (v j₁ : ℕ)
  rw [hfilt, Finset.sum_insert hnotMem]; omega

private lemma skipPos_lt_of_lt {m k : ℕ} (v : Fin k → Fin m) {a b : ℕ}
    (ha : a < k) (hb : b < k) (hab : a < b) : skipPos v ⟨a, ha⟩ < skipPos v ⟨b, hb⟩ := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hs := skipPos_succ v hb
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · omega
    · have hprev := ih (Nat.lt_of_succ_lt hb) hlt; omega

private lemma skipPos_strictMono {m k : ℕ} (v : Fin k → Fin m) : StrictMono (skipPos v) :=
  fun ⟨_, ha⟩ ⟨_, hb⟩ hab ↦ skipPos_lt_of_lt v ha hb hab

private lemma skipPos_le_add_sum {m k : ℕ} (v : Fin k → Fin m) (j : Fin k) :
    skipPos v j ≤ j.val + ∑ r, (v r : ℕ) :=
  Nat.add_le_add_left (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) j.val

/-- Word of length `k` over `Fin m` constructed from a skipping vector `v : Fin k → Fin m`. -/
def wordOfSkipVector {m k : ℕ} [NeZero m] (v : Fin k → Fin m) : List (Fin m) :=
  List.ofFn fun j : Fin k ↦ Fin.ofNat m (skipPos v j)

lemma wordOfSkipVector_def {m k : ℕ} [NeZero m] (v : Fin k → Fin m) :
    wordOfSkipVector v = List.ofFn fun j : Fin k ↦ Fin.ofNat m (skipPos v j) := rfl

@[simp, grind =] theorem length_wordOfSkipVector {m k : ℕ} [NeZero m] (v : Fin k → Fin m) :
    (wordOfSkipVector v).length = k := by simp [wordOfSkipVector_def]

@[simp, grind =] theorem getElem_wordOfSkipVector {m k : ℕ} [NeZero m] (v : Fin k → Fin m) (j : ℕ)
    (hj : j < (wordOfSkipVector v).length) :
    (wordOfSkipVector v)[j] = Fin.ofNat m (skipPos v ⟨j, by simpa using hj⟩) := by
  simp [wordOfSkipVector_def]

/-- Skipping vector reconstructed from a word `y : List (Fin m)`. -/
def skipVectorOfWord {m : ℕ} [NeZero m] (y : List (Fin m)) (j : Fin y.length) : Fin m :=
  if _ : j.val = 0 then y[j]
  else Fin.ofNat m (y[j].val + m - (y[(⟨j.val - 1, by omega⟩ : Fin y.length)].val + 1) % m)

lemma skipVectorOfWord_def {m : ℕ} [NeZero m] (y : List (Fin m)) (j : Fin y.length) :
    skipVectorOfWord y j =
      if _ : j.val = 0 then y[j]
      else Fin.ofNat m (y[j].val + m - (y[(⟨j.val - 1, by omega⟩ : Fin y.length)].val +
          1) % m) := rfl

@[simp] theorem skipVectorOfWord_zero {m : ℕ} [NeZero m] (y : List (Fin m)) (hy : 0 < y.length) :
    skipVectorOfWord y ⟨0, hy⟩ = y[0] := rfl

@[simp] theorem skipVectorOfWord_succ {m : ℕ} [NeZero m] (y : List (Fin m)) {j : ℕ}
    (hj : j + 1 < y.length) :
    skipVectorOfWord y ⟨j + 1, hj⟩ = Fin.ofNat m (y[j + 1].val + m - (y[j].val + 1) % m) := rfl

/-- `skipVectorOfWord` is a left inverse to `wordOfSkipVector`. -/
@[simp] theorem skipVectorOfWord_wordOfSkipVector {m k : ℕ} [NeZero m] (v : Fin k → Fin m)
    (j : Fin k) :
    skipVectorOfWord (wordOfSkipVector v) (j.cast (length_wordOfSkipVector v).symm) = v j := by
  rcases j with ⟨jv, hjv⟩; cases jv with
  | zero =>
    have hcast : (⟨0, hjv⟩ : Fin k).cast (length_wordOfSkipVector v).symm =
        ⟨0, by simpa using hjv⟩ := rfl
    rw [hcast, skipVectorOfWord_zero]; ext
    simp only [getElem_wordOfSkipVector, Fin.val_ofNat, skipPos_zero v hjv]
    exact Nat.mod_eq_of_lt (v ⟨0, hjv⟩).isLt
  | succ jv =>
    have hcast : (⟨jv + 1, hjv⟩ : Fin k).cast (length_wordOfSkipVector v).symm =
        ⟨jv + 1, by simpa using hjv⟩ := rfl
    rw [hcast, skipVectorOfWord_succ]; ext
    simp only [Fin.val_ofNat, getElem_wordOfSkipVector]
    have hmod1 : (skipPos v ⟨jv + 1, hjv⟩) % m =
        ((skipPos v ⟨jv, Nat.lt_of_succ_lt hjv⟩ + 1) + (v ⟨jv + 1, hjv⟩ : ℕ)) % m := by
      rw [skipPos_succ v hjv]
    have hmod2 : (skipPos v ⟨jv, Nat.lt_of_succ_lt hjv⟩ % m + 1) % m =
        (skipPos v ⟨jv, Nat.lt_of_succ_lt hjv⟩ + 1) % m := by rw [Nat.mod_add_mod]
    rw [hmod1, hmod2]
    exact add_mod_sub_mod (NeZero.pos m) (v ⟨jv + 1, hjv⟩).isLt
      (skipPos v ⟨jv, Nat.lt_of_succ_lt hjv⟩ + 1)

private lemma skipPos_skipVectorOfWord_mod {m : ℕ} [NeZero m] (y : List (Fin m))
    (j : Fin y.length) : (skipPos (skipVectorOfWord y) j) % m = y[j].val := by
  rcases j with ⟨jv, hjv⟩; induction jv with
  | zero => rw [skipPos_zero _ hjv, skipVectorOfWord_zero]; exact Nat.mod_eq_of_lt y[0].isLt
  | succ jv ih =>
    have hjv0 : jv < y.length := Nat.lt_of_succ_lt hjv
    rw [skipPos_succ _ hjv, skipVectorOfWord_succ, Fin.val_ofNat]
    have ih0 : (skipPos (skipVectorOfWord y) ⟨jv, hjv0⟩) % m = y[jv].val := by simpa using ih hjv0
    rw [show (y[jv].val + 1) % m = (skipPos (skipVectorOfWord y) ⟨jv, hjv0⟩ + 1) % m by
      rw [← ih0, Nat.mod_add_mod]]
    exact mod_add_sub_mod (NeZero.pos m) y[jv + 1].isLt
      (skipPos (skipVectorOfWord y) ⟨jv, hjv0⟩ + 1)

/-- `wordOfSkipVector` is a right inverse to `skipVectorOfWord`. -/
@[simp] theorem wordOfSkipVector_skipVectorOfWord {m : ℕ} [NeZero m] (y : List (Fin m)) :
    wordOfSkipVector (skipVectorOfWord y) = y := by
  refine ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  rw [getElem_wordOfSkipVector]; ext; simp [skipPos_skipVectorOfWord_mod y ⟨j, hj₂⟩]

/-- Reindexing `skipVectorOfWord y` along `y.length = k` preserves `wordOfSkipVector`. -/
theorem wordOfSkipVector_skipVectorOfWord_cast {m k : ℕ} [NeZero m] (y : List (Fin m))
    (hlen : y.length = k) :
    (wordOfSkipVector fun j : Fin k ↦ skipVectorOfWord y (j.cast hlen.symm)) = y := by
  subst hlen; exact wordOfSkipVector_skipVectorOfWord y

/-- Every skipping vector in `periodicSkipVectors m (n - t) t` maps into
`deletionBall (periodicFinWord m n) t` under `wordOfSkipVector`. -/
theorem wordOfSkipVector_mem_deletionBall {m n t : ℕ} [NeZero m] (ht : t ≤ n)
    {v : Fin (n - t) → Fin m} (hv : v ∈ periodicSkipVectors m (n - t) t) :
    wordOfSkipVector v ∈ deletionBall (periodicFinWord m n) (t : ℤ) := by
  rw [mem_deletionBall_nat]
  have hsum : ∑ j, (v j : ℕ) ≤ t := mem_periodicSkipVectors.mp hv
  have hbound : ∀ j : Fin (n - t), skipPos v j < (periodicFinWord m n).length := fun j ↦ by
    rw [length_periodicFinWord]; have := skipPos_le_add_sum v j; have := j.isLt; omega
  let f : Fin (wordOfSkipVector v).length ↪o Fin (periodicFinWord m n).length :=
    OrderEmbedding.ofStrictMono
      (fun j ↦ ⟨skipPos v (j.cast (length_wordOfSkipVector v)),
        hbound (j.cast (length_wordOfSkipVector v))⟩)
      (fun a b hab ↦ Fin.lt_def.mpr (skipPos_strictMono v hab))
  have hsub : wordOfSkipVector v <+ periodicFinWord m n := by
    rw [sublist_iff_exists_fin_orderEmbedding_get_eq]
    refine ⟨f, fun j ↦ ?_⟩
    simp only [get_eq_getElem, getElem_wordOfSkipVector, getElem_periodicFinWord]; rfl
  exact ⟨by simp [ht], hsub, by simp; omega⟩

/-- Every word `y` in `deletionBall (periodicFinWord m n) t` maps into
`periodicSkipVectors m (n - t) t` under `skipVectorOfWord`. -/
theorem skipVectorOfWord_mem_periodicSkipVectors {m n t : ℕ} [NeZero m] (ht : t ≤ n)
    {y : List (Fin m)} (hy : y ∈ deletionBall (periodicFinWord m n) (t : ℤ)) :
    (fun j : Fin (n - t) ↦
      skipVectorOfWord y (j.cast (by
        have := (mem_deletionBall_nat.mp hy).2.2; simp at this; omega))) ∈
      periodicSkipVectors m (n - t) t := by
  obtain ⟨_, hsub, hlen_add⟩ := mem_deletionBall_nat.mp hy
  simp only [length_periodicFinWord] at hlen_add
  have hylen : y.length = n - t := by omega
  rw [mem_periodicSkipVectors]
  have hsum_cast : (∑ j : Fin (n - t), (skipVectorOfWord y (j.cast hylen.symm) : ℕ)) =
      ∑ j : Fin y.length, (skipVectorOfWord y j : ℕ) :=
    Finset.sum_bij (fun (j : Fin (n - t)) _ ↦ j.cast hylen.symm) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨j.cast hylen, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum_cast]
  rcases Nat.eq_zero_or_pos y.length with hy0 | hypos
  · have hemp : (Finset.univ : Finset (Fin y.length)) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j _ ↦ by have := j.isLt; omega
    rw [hemp]; simp
  · obtain ⟨f, hf⟩ := sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
    have hpos_le : ∀ (jv : ℕ) (hjv : jv < y.length),
        skipPos (skipVectorOfWord y) ⟨jv, hjv⟩ ≤ (f ⟨jv, hjv⟩ : ℕ) := by
      intro jv; induction jv with
      | zero =>
        intro hjv; rw [skipPos_zero _ hjv, skipVectorOfWord_zero]
        have hf0 : y[0] = (periodicFinWord m n)[(f ⟨0, hjv⟩ : ℕ)] := by
          simpa [get_eq_getElem] using hf ⟨0, hjv⟩
        rw [getElem_periodicFinWord] at hf0
        change y[0].val ≤ (f ⟨0, hjv⟩ : ℕ); rw [congrArg Fin.val hf0]; exact Nat.mod_le _ _
      | succ jv ih =>
        intro hjv
        have hjv0 : jv < y.length := Nat.lt_of_succ_lt hjv
        have hprev := ih hjv0
        have hflt : (f ⟨jv, hjv0⟩ : ℕ) < (f ⟨jv + 1, hjv⟩ : ℕ) :=
          f.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self jv))
        let s := skipPos (skipVectorOfWord y) ⟨jv, hjv0⟩ + 1
        let d := (f ⟨jv + 1, hjv⟩ : ℕ) - s
        have hfd : (f ⟨jv + 1, hjv⟩ : ℕ) = s + d := by dsimp [s, d]; omega
        have hf_get : y[jv + 1] = (periodicFinWord m n)[(f ⟨jv + 1, hjv⟩ : ℕ)] := by
          simpa [get_eq_getElem] using hf ⟨jv + 1, hjv⟩
        rw [getElem_periodicFinWord] at hf_get
        have hy_mod : y[jv + 1].val = (s + d) % m := by rw [hf_get, Fin.val_ofNat, hfd]
        have hsp_mod : (s + (skipVectorOfWord y ⟨jv + 1, hjv⟩ : ℕ)) % m = y[jv + 1].val := by
          simpa [s, skipPos_succ _ hjv] using skipPos_skipVectorOfWord_mod y ⟨jv + 1, hjv⟩
        have hv_eq : (skipVectorOfWord y ⟨jv + 1, hjv⟩ : ℕ) = d % m := by
          have h1 := add_mod_sub_mod (NeZero.pos m) (skipVectorOfWord y ⟨jv + 1, hjv⟩).isLt s
          have h2 := add_mod_sub_mod (NeZero.pos m) (Nat.mod_lt d (NeZero.pos m)) s
          rw [hsp_mod, hy_mod, ← Nat.add_mod_mod, h2] at h1; exact h1.symm
        rw [skipPos_succ _ hjv]; change s + (skipVectorOfWord y ⟨jv + 1, hjv⟩ : ℕ) ≤ _
        rw [hfd, hv_eq]; exact Nat.add_le_add_left (Nat.mod_le d m) s
    let last : Fin y.length := ⟨y.length - 1, by omega⟩
    have hlast_pos : skipPos (skipVectorOfWord y) last =
        (y.length - 1) + ∑ r : Fin y.length, (skipVectorOfWord y r : ℕ) := by
      have hfilt : Finset.univ.filter (· ≤ last) = Finset.univ := by
        ext r; simp [last, Fin.le_def]; omega
      simp [skipPos_def, last, hfilt]
    have hlast_le := hpos_le (y.length - 1) (by omega)
    change skipPos (skipVectorOfWord y) last ≤ (f last : ℕ) at hlast_le
    have hflast_lt : (f last : ℕ) < n := by simpa [length_periodicFinWord] using (f last).isLt
    rw [hlast_pos] at hlast_le; omega

/-- **Canonical skipping-vector bijection**: for `t ≤ n`, the $t$-deletion ball
`deletionBall (periodicFinWord m n) t` is in explicit bijection with
`periodicSkipVectors m (n - t) t`. -/
def deletionBallPeriodicEquivSkipVectors {m n t : ℕ} [NeZero m] (ht : t ≤ n) :
    deletionBall (periodicFinWord m n) (t : ℤ) ≃ periodicSkipVectors m (n - t) t where
  toFun y := ⟨fun j ↦ skipVectorOfWord y.val (j.cast (by
      have := (mem_deletionBall_nat.mp y.property).2.2; simp at this; omega)),
    skipVectorOfWord_mem_periodicSkipVectors ht y.property⟩
  invFun v := ⟨wordOfSkipVector v.val, wordOfSkipVector_mem_deletionBall ht v.property⟩
  left_inv y := Subtype.ext (wordOfSkipVector_skipVectorOfWord_cast y.val
    (by have := (mem_deletionBall_nat.mp y.property).2.2; simp at this; omega))
  right_inv v := Subtype.ext (funext fun j ↦ skipVectorOfWord_wordOfSkipVector v.val j)

@[simp] theorem deletionBallPeriodicEquivSkipVectors_symm_apply_coe {m n t : ℕ} [NeZero m]
    (ht : t ≤ n) (v : periodicSkipVectors m (n - t) t) :
    ((deletionBallPeriodicEquivSkipVectors ht).symm v : List (Fin m)) =
        wordOfSkipVector v.val := rfl

@[simp] theorem deletionBallPeriodicEquivSkipVectors_apply_coe {m n t : ℕ} [NeZero m] (ht : t ≤ n)
    (y : deletionBall (periodicFinWord m n) (t : ℤ)) (j : Fin (n - t)) :
    ((deletionBallPeriodicEquivSkipVectors ht y : Fin (n - t) → Fin m) j) =
      skipVectorOfWord y.val (j.cast (by
        have := (mem_deletionBall_nat.mp y.property).2.2; simp at this; omega)) := rfl

/-- For `t ≤ n`, `(deletionBall (periodicFinWord m n) t).card` equals
`(periodicSkipVectors m (n - t) t).card`. -/
theorem card_deletionBall_periodicFinWord_eq_card_periodicSkipVectors {m n t : ℕ} [NeZero m]
    (ht : t ≤ n) :
    (deletionBall (periodicFinWord m n) (t : ℤ)).card =
      (periodicSkipVectors m (n - t) t).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe (periodicSkipVectors m (n - t) t)]
  exact Fintype.card_congr (deletionBallPeriodicEquivSkipVectors ht)

private lemma coeff_pow_sum_fin {R : Type*} [CommSemiring R] (m k a : ℕ) :
    PowerSeries.coeff a ((∑ c : Fin m, (PowerSeries.X : R⟦X⟧) ^ (c : ℕ)) ^ k) =
      ((Finset.univ.filter fun v : Fin k → Fin m ↦ ∑ j, (v j : ℕ) = a).card : R) := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]; split_ifs with ha
    · subst ha
      rw [show (Finset.univ.filter fun v : Fin 0 → Fin m ↦ ∑ j, (v j : ℕ) = 0) = Finset.univ by
        ext v; simp]; simp
    · rw [show (Finset.univ.filter fun v : Fin 0 → Fin m ↦ ∑ j, (v j : ℕ) = a) = ∅ by
        ext v; simp [Ne.symm ha]]; simp
  | succ k ih =>
    rw [pow_succ', Finset.sum_mul, map_sum]
    have hterm : ∀ c : Fin m,
        PowerSeries.coeff a ((PowerSeries.X : R⟦X⟧) ^ (c : ℕ) *
            (∑ d : Fin m, (PowerSeries.X : R⟦X⟧) ^ (d : ℕ)) ^ k) =
          if (c : ℕ) ≤ a then
            ((Finset.univ.filter fun w : Fin k → Fin m ↦ ∑ j, (w j : ℕ) = a - (c : ℕ)).card : R)
          else 0 := fun c ↦ by
      rw [PowerSeries.coeff_X_pow_mul']; split_ifs with hca
      · exact ih (a - (c : ℕ))
      · rfl
    simp_rw [hterm]
    let P := Finset.univ.filter fun p : Fin m × (Fin k → Fin m) ↦
      (p.1 : ℕ) + ∑ j, (p.2 j : ℕ) = a
    have hcard_eq :
        (Finset.univ.filter fun v : Fin (k + 1) → Fin m ↦ ∑ j, (v j : ℕ) = a).card = P.card :=
      Finset.card_bij (fun v _ ↦ (v 0, Fin.tail v))
        (fun v hv ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, ← hv, Fin.sum_univ_succ]; rfl)
        (fun v₁ _ v₂ _ h ↦ by
          obtain ⟨h0, htail⟩ := Prod.mk.inj h; ext i
          exact congrArg Fin.val
            (Fin.cases (motive := fun i ↦ v₁ i = v₂ i) h0 (fun j ↦ congrFun htail j) i))
        (fun p hp ↦ ⟨Fin.cons p.1 p.2, by
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [Fin.sum_univ_succ, hp], by simp⟩)
    rw [hcard_eq, Finset.card_eq_sum_card_fiberwise (fun p _ ↦ Finset.mem_univ p.1), Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs with hca
    · congr 1
      refine Finset.card_bij (fun (w : Fin k → Fin m) _ ↦ (c, w)) ?_
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) ?_
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_filter, P, Finset.mem_univ, true_and, and_true]; omega
      · intro p hp; simp only [Finset.mem_filter, P, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨_, rfl⟩
        exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
    · rw [show (P.filter fun p ↦ p.1 = c) = ∅ by
        ext p; simp only [Finset.mem_filter, P, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; rintro _ rfl; omega]; simp

private lemma card_periodicSkipVectors_eq_coeff_mk_one {R : Type*} [CommRing R]
    {m n t : ℕ} [NeZero m] (ht : t ≤ n) :
    ((periodicSkipVectors m (n - t) t).card : R) =
      PowerSeries.coeff n
        ((∑ j ∈ Finset.Icc 1 m, (PowerSeries.X : R⟦X⟧) ^ j) ^ (n - t) * PowerSeries.mk 1) := by
  have hm0 : 0 < m := NeZero.pos m
  have hsum_X : (∑ j ∈ Finset.Icc 1 m, (PowerSeries.X : R⟦X⟧) ^ j) =
      PowerSeries.X * ∑ c : Fin m, (PowerSeries.X : R⟦X⟧) ^ (c : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun (j : ℕ) hj ↦ (⟨j - 1, by
        have := (Finset.mem_Icc.mp hj).2; omega⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := (Finset.mem_Icc.mp hj₁).1; have := (Finset.mem_Icc.mp hj₂).1
        have hv : j₁ - 1 = j₂ - 1 := congrArg Fin.val h; omega)
      (fun c _ ↦ ⟨c.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩)
      (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; simp only; rw [← pow_succ']; congr 1; omega)
  rw [hsum_X, mul_pow, mul_assoc]
  have hshift := PowerSeries.coeff_X_pow_mul
    ((∑ c : Fin m, (PowerSeries.X : R⟦X⟧) ^ (c : ℕ)) ^ (n - t) * PowerSeries.mk 1) (n - t) t
  rw [Nat.add_sub_cancel' ht] at hshift
  rw [hshift, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [PowerSeries.coeff_mk, Pi.one_apply, mul_one, coeff_pow_sum_fin]
  have hfib : (periodicSkipVectors m (n - t) t).card =
      ∑ a ∈ Finset.range (t + 1),
        (Finset.univ.filter fun v : Fin (n - t) → Fin m ↦ ∑ j, (v j : ℕ) = a).card := by
    rw [periodicSkipVectors_def, Finset.card_eq_sum_card_fiberwise (t := Finset.range (t + 1))
      (f := fun v : Fin (n - t) → Fin m ↦ ∑ j, (v j : ℕ))]
    · refine Finset.sum_congr rfl fun a ha ↦ congrArg Finset.card ?_
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hat : a ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hat, h⟩⟩
    · intro v hv; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hv)
  rw [hfib, Nat.cast_sum]

/-- **Generating-function coefficient formula over `ℤ⟦X⟧` (`Ring.inverse`)**: for `t ≤ n`,
`(deletionBall (periodicFinWord m n) t).card` equals the degree-$n$ coefficient of
`(∑_{j=1}^m X^j)^{n - t} * Ring.inverse (1 - X)` in `ℤ⟦X⟧`. -/
theorem card_deletionBall_periodicFinWord_eq_coeff {m n t : ℕ} [NeZero m] (ht : t ≤ n) :
    ((deletionBall (periodicFinWord m n) (t : ℤ)).card : ℤ) =
      PowerSeries.coeff n
        ((∑ j ∈ Finset.Icc 1 m, (PowerSeries.X : ℤ⟦X⟧) ^ j) ^ (n - t) *
          Ring.inverse (1 - PowerSeries.X)) := by
  rw [card_deletionBall_periodicFinWord_eq_card_periodicSkipVectors ht,
    card_periodicSkipVectors_eq_coeff_mk_one ht]
  have hmul : (1 - PowerSeries.X : ℤ⟦X⟧) * PowerSeries.mk 1 = 1 := by
    rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  let u : ℤ⟦X⟧ˣ := ⟨1 - PowerSeries.X, PowerSeries.mk 1, hmul,
    PowerSeries.mk_one_mul_one_sub_eq_one ℤ⟩
  rw [show Ring.inverse (1 - PowerSeries.X : ℤ⟦X⟧) = PowerSeries.mk 1 from Ring.inverse_unit u]

/-- **Generating-function coefficient formula over `ℤ⟦X⟧` (`PowerSeries.invOneSubPow`)**: for
`t ≤ n`, `(deletionBall (periodicFinWord m n) t).card` equals the degree-$n$ coefficient of
`(∑_{j=1}^m X^j)^{n - t} * invOneSubPow ℤ 1` in `ℤ⟦X⟧`. -/
theorem card_deletionBall_periodicFinWord_eq_coeff_invOneSubPow {m n t : ℕ} [NeZero m]
    (ht : t ≤ n) :
    ((deletionBall (periodicFinWord m n) (t : ℤ)).card : ℤ) =
      PowerSeries.coeff n
        ((∑ j ∈ Finset.Icc 1 m, (PowerSeries.X : ℤ⟦X⟧) ^ j) ^ (n - t) *
          (PowerSeries.invOneSubPow ℤ 1 : ℤ⟦X⟧)) := by
  rw [card_deletionBall_periodicFinWord_eq_card_periodicSkipVectors ht,
    card_periodicSkipVectors_eq_coeff_mk_one ht]
  have hval : ((PowerSeries.invOneSubPow ℤ 1 : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = PowerSeries.mk 1 := by
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]; ext d; simp
  rw [hval]

/-- **Generating-function coefficient formula over `K⟦X⟧` (`(1 - X)⁻¹`)**: over any field `K`
(such as `ℚ`), for `t ≤ n`, `(deletionBall (periodicFinWord m n) t).card` equals the degree-$n$
coefficient of `(∑_{j=1}^m X^j)^{n - t} * (1 - X)⁻¹` in `K⟦X⟧`. -/
theorem card_deletionBall_periodicFinWord_eq_coeff_field {K : Type*} [Field K] {m n t : ℕ}
    [NeZero m] (ht : t ≤ n) :
    ((deletionBall (periodicFinWord m n) (t : ℤ)).card : K) =
      PowerSeries.coeff n
        ((∑ j ∈ Finset.Icc 1 m, (PowerSeries.X : K⟦X⟧) ^ j) ^ (n - t) *
          (1 - PowerSeries.X)⁻¹) := by
  rw [card_deletionBall_periodicFinWord_eq_card_periodicSkipVectors ht,
    card_periodicSkipVectors_eq_coeff_mk_one ht]
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.X : K⟦X⟧) ≠ 0 := by simp
  rw [(PowerSeries.inv_eq_iff_mul_eq_one hc).mpr (PowerSeries.mk_one_mul_one_sub_eq_one K)]

end SkipVectorsAndGeneratingFunction

section ConcreteWitnesses

/-- Over `Fin 3`, the single-deletion ball of `periodicFinWord 3 5` (`[0, 1, 2, 0, 1]`) has
cardinality `5`. -/
theorem card_deletionBall_periodicFinWord_three_five_one :
    (deletionBall (periodicFinWord 3 5) 1).card = 5 := by
  rw [card_deletionBall_one_eq_runCount]; decide

/-- Over `Fin 3`, the $2$-deletion ball of `periodicFinWord 3 5` has cardinality `10`. -/
theorem card_deletionBall_periodicFinWord_three_five_two :
    (deletionBall (periodicFinWord 3 5) 2).card = 10 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    card_deletionBall_periodicFinWord_eq_card_periodicSkipVectors (by omega)]; decide

/-- Strict periodic maximality witness over `Fin 3`: the non-periodic word `[0, 0, 1, 1, 2]` of
length `5` has $2$-deletion ball of size `5`, strictly smaller than
`(deletionBall (periodicFinWord 3 5) 2).card = 10`. -/
theorem card_deletionBall_nonperiodic_fin3_lt :
    (deletionBall ([0, 0, 1, 1, 2] : List (Fin 3)) 2).card = 5 ∧
      (deletionBall ([0, 0, 1, 1, 2] : List (Fin 3)) 2).card <
        (deletionBall (periodicFinWord 3 5) 2).card := by
  have h5 : (deletionBall ([0, 0, 1, 1, 2] : List (Fin 3)) 2).card = 5 := by decide
  rw [h5, card_deletionBall_periodicFinWord_three_five_two]; omega

/-- Over `Fin 4`, the $2$-deletion ball of `periodicFinWord 4 6` (`[0, 1, 2, 3, 0, 1]`) has
cardinality `15`. -/
theorem card_deletionBall_periodicFinWord_four_six_two :
    (deletionBall (periodicFinWord 4 6) 2).card = 15 := by
  have hstep : ∀ n : ℕ, 2 < n →
      (deletionBall (periodicFinWord 4 n) 2).card =
        (deletionBall (periodicFinWord 4 (n - 1)) 2).card +
          (periodicFinWord 4 (n - 2)).runCount + 1 := fun n hn ↦ by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, card_deletionBall_periodicFinWord_eq_sum hn]
    have hIcc : (Finset.Icc 1 4 : Finset ℕ) = insert 1 (insert 2 (insert 3 {4})) := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : ((2 : ℕ) : ℤ) - ↑(1 : ℕ) + 1 = 2 := by decide
    have h2 : ((2 : ℕ) : ℤ) - ↑(2 : ℕ) + 1 = 1 := by decide
    have h3 : ((2 : ℕ) : ℤ) - ↑(3 : ℕ) + 1 = 0 := by decide
    have h4 : ((2 : ℕ) : ℤ) - ↑(4 : ℕ) + 1 = -1 := by decide
    rw [h1, h2, h3, h4]
    change (deletionBall (periodicFinWord 4 (n - 1)) 2).card +
        ((deletionBall (periodicFinWord 4 (n - 2)) 1).card +
          ((deletionBall (periodicFinWord 4 (n - 3)) 0).card +
            (deletionBall (periodicFinWord 4 (n - 4)) (-1)).card)) =
      (deletionBall (periodicFinWord 4 (n - 1)) 2).card + (periodicFinWord 4 (n - 2)).runCount + 1
    rw [card_deletionBall_one_eq_runCount, card_deletionBall_zero,
      deletionBall_of_neg (t := -1) (by omega), Finset.card_empty]; omega
  rw [hstep 6 (by omega), hstep 5 (by omega), hstep 4 (by omega), hstep 3 (by omega)]
  have hbase : (deletionBall (periodicFinWord 4 (3 - 1)) 2).card = 1 :=
    card_deletionBall_length (periodicFinWord 4 2)
  have hr4 : (periodicFinWord 4 (6 - 2)).runCount = 4 := by decide
  have hr3 : (periodicFinWord 4 (5 - 2)).runCount = 3 := by decide
  have hr2 : (periodicFinWord 4 (4 - 2)).runCount = 2 := by decide
  have hr1 : (periodicFinWord 4 (3 - 2)).runCount = 1 := by decide
  omega

end ConcreteWitnesses

end List
