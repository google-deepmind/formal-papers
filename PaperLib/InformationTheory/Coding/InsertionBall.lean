module

public import PaperLib.Combinatorics.Words.EditDistance
public import PaperLib.Combinatorics.Words.Bifix
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Insertion Balls, Levenshtein Word Distance, and Binary Intersection Extremal Bounds

This module develops fixed-radius insertion balls, Levenshtein's word insertion/deletion distance,
Type-A confusable pairs of alternating words, and Levenshtein's exact extremal formulas for the
maximum intersection of insertion balls over a binary alphabet.

## Main declarations

- `List.insertionBall`, `List.card_insertionBall_eq`, `List.card_insertionBall_bool`: insertion
  balls $I_t(x)$ and exact $q$-ary/binary cardinality formulas.
- `List.levenshteinWordDist`, `List.exists_common_superseq_length_eq`,
  `List.inter_insertionBall_nonempty_iff`, `List.isLeast_levenshteinWordDist`: word distance
  $d_L(x, y)$ and minimal common supersequence characterization.
- `List.altWord`, `List.TypeAConfusable`, `List.inter_insertionBall_one_eq_of_typeAConfusable`,
  `List.card_inter_insertionBall_eq_two_iff_typeAConfusable`: Type-A confusable pairs
  ($|I_1(x) \cap I_1(y)| \le 2$).
- `List.insertionBallInterMax`, `List.insertionBallInterDistMax`,
  `List.insertionBallInterDistMax_eq`, `List.insertionBallInterMax_eq_two_mul_card_insertionBall`,
  `List.insertionBallInterMax_eq`: binary closed forms for $N^+(n, t)$ and $N(n, t, l)$.
- `List.insertionBallInterMax_bool_four_two`, `List.typeAConfusable_bool_witness`,
  `List.insertionBallInterDistMax_bool_sharpness`: positive and sharpness `Bool` witnesses.

## References

* Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge, *Reconstruction of Sequences Distorted by Two
  Insertions*, arXiv:2302.09798 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace List

/-! ### 1. Insertion balls and exact cardinality -/

/-- The insertion ball $I_t(x)$ of radius $t \in \mathbb{N}$ around $x \in \alpha^*$: the finite
set of all words $z \in \alpha^{|x| + t}$ containing $x$ as a subsequence (`List.Sublist`). -/
def insertionBall {α : Type*} [Fintype α] [DecidableEq α] (x : List α) (t : ℕ) :
    Finset (List α) :=
  (wordsOfLength α (x.length + t)).filter (x <+ ·)

/-- Definitional expansion of `List.insertionBall`. -/
theorem insertionBall_def {α : Type*} [Fintype α] [DecidableEq α] (x : List α) (t : ℕ) :
    insertionBall x t = (wordsOfLength α (x.length + t)).filter (x <+ ·) := by
  rfl

/-- Membership characterization for `List.insertionBall`. -/
@[simp, grind =]
theorem mem_insertionBall_iff {α : Type*} [Fintype α] [DecidableEq α] {x z : List α} {t : ℕ} :
    z ∈ insertionBall x t ↔ z.length = x.length + t ∧ x <+ z := by
  rw [insertionBall_def, Finset.mem_filter, mem_wordsOfLength]

/-- The insertion ball of radius `0` around `x` is the singleton `{x}`. -/
@[simp]
theorem insertionBall_zero {α : Type*} [Fintype α] [DecidableEq α] (x : List α) :
    insertionBall x 0 = {x} := by
  ext z; rw [mem_insertionBall_iff, Finset.mem_singleton, Nat.add_zero]
  exact ⟨fun ⟨hlen, hsub⟩ ↦ (hsub.eq_of_length hlen.symm).symm,
    by rintro rfl; exact ⟨rfl, List.Sublist.refl _⟩⟩

/-- The insertion ball of radius `t` around the empty word equals `wordsOfLength α t`. -/
@[simp]
theorem insertionBall_nil {α : Type*} [Fintype α] [DecidableEq α] (t : ℕ) :
    insertionBall ([] : List α) t = wordsOfLength α t := by
  ext z; simp [mem_insertionBall_iff, mem_wordsOfLength]

private def insBallCardSum (q n t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (t + 1), (n + t).choose i * (q - 1) ^ i

private lemma insBallCardSum_zero_left {q : ℕ} (hq : 1 ≤ q) (t : ℕ) :
    insBallCardSum q 0 t = q ^ t := by
  unfold insBallCardSum; conv_rhs => rw [(Nat.sub_add_cancel hq).symm, add_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma insBallCardSum_pascal (q n s : ℕ) :
    insBallCardSum q (n + 1) (s + 1) =
      insBallCardSum q n (s + 1) + (q - 1) * insBallCardSum q (n + 1) s := by
  unfold insBallCardSum
  rw [show n + 1 + (s + 1) = n + s + 1 + 1 by omega, show n + (s + 1) = n + s + 1 by omega,
    show n + 1 + s = n + s + 1 by omega,
    Finset.sum_range_succ' (f := fun i ↦ (n + s + 1 + 1).choose i * (q - 1) ^ i),
    Finset.sum_range_succ' (f := fun i ↦ (n + s + 1).choose i * (q - 1) ^ i), Finset.mul_sum]
  simp_rw [Nat.choose_succ_succ, Nat.add_mul, Finset.sum_add_distrib,
    show ∀ i, (q - 1) * ((n + s + 1).choose i * (q - 1) ^ i) =
      (n + s + 1).choose i * (q - 1) ^ (i + 1) from fun _ ↦ by rw [pow_succ']; ring]
  simp only [Nat.choose_zero_right, pow_zero, mul_one]; omega

private lemma sublist_cons_of_ne {α : Type*} {a c : α} {x z : List α}
    (hca : c ≠ a) (h : a :: x <+ c :: z) : a :: x <+ z :=
  (List.sublist_cons_iff.mp h).elim id fun ⟨_, hc, _⟩ ↦ absurd (List.cons.inj hc).1 hca.symm

private lemma mem_insertionBall_cons {α : Type*} [Fintype α] [DecidableEq α]
    {a c : α} {x z' : List α} {t : ℕ} :
    c :: z' ∈ insertionBall (a :: x) t ↔
      (c = a ∧ z' ∈ insertionBall x t) ∨
      (c ≠ a ∧ 1 ≤ t ∧ z' ∈ insertionBall (a :: x) (t - 1)) := by
  simp only [mem_insertionBall_iff, length_cons]
  by_cases hca : c = a
  · subst hca; simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    exact ⟨fun ⟨hl, hs⟩ ↦ ⟨by omega, List.cons_sublist_cons.mp hs⟩,
      fun ⟨hl, hs⟩ ↦ ⟨by omega, hs.cons_cons c⟩⟩
  · simp only [hca, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    refine ⟨fun ⟨hl, hs⟩ ↦ ?_, fun ⟨_, hl, hs⟩ ↦ ⟨by omega, hs.cons c⟩⟩
    have hsub := sublist_cons_of_ne hca hs
    have := hsub.length_le; rw [length_cons] at this; exact ⟨by omega, by omega, hsub⟩

private lemma card_insertionBall_cons_succ {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (x' : List α) (s : ℕ) :
    (insertionBall (a :: x') (s + 1)).card =
      (insertionBall x' (s + 1)).card +
        (Fintype.card α - 1) * (insertionBall (a :: x') s).card := by
  let branch (c : α) : Finset (List α) :=
    (if c = a then insertionBall x' (s + 1) else insertionBall (a :: x') s).image (c :: ·)
  have hpart : insertionBall (a :: x') (s + 1) = Finset.univ.biUnion branch := by
    ext z; rw [Finset.mem_biUnion]; constructor
    · rcases z with _ | ⟨c, z'⟩
      · intro hz; simp [mem_insertionBall_iff] at hz
      · intro hz; rcases mem_insertionBall_cons.mp hz with ⟨rfl, h⟩ | ⟨hca, _, h⟩
        · exact ⟨c, Finset.mem_univ _, Finset.mem_image.mpr ⟨z', (ite_eq_left rfl).symm ▸ h, rfl⟩⟩
        · exact ⟨c, Finset.mem_univ _, Finset.mem_image.mpr
            ⟨z', (ite_eq_right hca).symm ▸ (Nat.add_sub_cancel s 1 ▸ h), rfl⟩⟩
    · rintro ⟨c, _, hz⟩; rcases Finset.mem_image.mp hz with ⟨z', hz', rfl⟩
      rw [mem_insertionBall_cons]; split_ifs at hz' with hca
      exacts [Or.inl ⟨hca, hz'⟩, Or.inr ⟨hca, by omega, hz'⟩]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset α) branch := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, _, hc⟩; exact hne (cons.inj hc).1.symm
  have hcard (c : α) : (branch c).card =
      if c = a then (insertionBall x' (s + 1)).card else (insertionBall (a :: x') s).card :=
    (Finset.card_image_of_injective _ cons_injective).trans (by split_ifs <;> rfl)
  rw [hpart, Finset.card_biUnion hdisj]; simp_rw [hcard]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ite_eq_left rfl,
    Finset.sum_congr rfl fun _ hc ↦ ite_eq_right (Finset.mem_erase.mp hc).1,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, smul_eq_mul]

/-- Exact cardinality of the insertion ball $I_t(x)$ over any nonempty finite alphabet $\alpha$ of
size $q = |\alpha|$:
$$\lvert I_t(x)\rvert = \sum_{i = 0}^{t} \binom{\lvert x\rvert + t}{i} (q - 1)^i.$$ -/
theorem card_insertionBall_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (x : List α) (t : ℕ) :
    (insertionBall x t).card =
      ∑ i ∈ Finset.range (t + 1), (x.length + t).choose i * (Fintype.card α - 1) ^ i := by
  change (insertionBall x t).card = insBallCardSum (Fintype.card α) x.length t
  induction x generalizing t with
  | nil => rw [insertionBall_nil, card_wordsOfLength, length_nil]
           exact (insBallCardSum_zero_left Fintype.card_pos t).symm
  | cons a x' ih =>
    induction t with
    | zero => rw [insertionBall_zero, Finset.card_singleton]; simp [insBallCardSum]
    | succ s ih_t => rw [card_insertionBall_cons_succ, ih (s + 1), ih_t, length_cons,
        insBallCardSum_pascal]

/-- Exact cardinality of a binary insertion ball ($|\alpha| = 2$):
$$\lvert I_t(x)\rvert = \sum_{i = 0}^{t} \binom{\lvert x\rvert + t}{i}.$$ -/
theorem card_insertionBall_bool {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) (x : List α) (t : ℕ) :
    (insertionBall x t).card = ∑ i ∈ Finset.range (t + 1), (x.length + t).choose i := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega); rw [card_insertionBall_eq]; simp [hα]

/-! ### 2. Levenshtein word distance and minimal common supersequences -/

/-- Levenshtein's word insertion/deletion distance
$d_L(x, y) = \max(|x|, |y|) - \mathrm{LCS}(x, y)$ between two words $x, y \in \alpha^*$. -/
def levenshteinWordDist {α : Type*} [DecidableEq α] (x y : List α) : ℕ :=
  max x.length y.length - lcsLength x y

/-- Definitional expansion of `List.levenshteinWordDist`. -/
theorem levenshteinWordDist_def {α : Type*} [DecidableEq α] (x y : List α) :
    levenshteinWordDist x y = max x.length y.length - lcsLength x y := by rfl

/-- Self-distance is zero: `levenshteinWordDist x x = 0`. -/
@[simp, grind =]
theorem levenshteinWordDist_self {α : Type*} [DecidableEq α] (x : List α) :
    levenshteinWordDist x x = 0 := by simp [levenshteinWordDist_def]

/-- Symmetry of `List.levenshteinWordDist`. -/
theorem levenshteinWordDist_comm {α : Type*} [DecidableEq α] (x y : List α) :
    levenshteinWordDist x y = levenshteinWordDist y x := by
  rw [levenshteinWordDist_def, levenshteinWordDist_def, max_comm, lcsLength_comm]

/-- For equal-length words $x, y$, $d_L(x, y) = 0$ if and only if $x = y$. -/
theorem levenshteinWordDist_eq_zero_iff {α : Type*} [DecidableEq α] {x y : List α}
    (hlen : x.length = y.length) : levenshteinWordDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact levenshteinWordDist_self x⟩
  rw [levenshteinWordDist_def, hlen, max_self, Nat.sub_eq_zero_iff_le] at h
  obtain ⟨w, hwx, hwy, hwlen⟩ := exists_sublist_length_eq_lcsLength x y
  have hwx_len : w.length = x.length := le_antisymm hwx.length_le (hlen ▸ h.trans hwlen.symm.le)
  exact (hwx.eq_of_length hwx_len).symm.trans (hwy.eq_of_length (hwx_len.trans hlen))

/-- Upper bound `levenshteinWordDist x y ≤ max x.length y.length`. -/
theorem levenshteinWordDist_le_length {α : Type*} [DecidableEq α] (x y : List α) :
    levenshteinWordDist x y ≤ max x.length y.length := Nat.sub_le _ _

private lemma lcsLength_le_lcsLength_cons_left {α : Type*} [DecidableEq α]
    (a : α) (u v : List α) : lcsLength u v ≤ lcsLength (a :: u) v := by
  obtain ⟨w, hwu, hwv, hlen⟩ := exists_sublist_length_eq_lcsLength u v
  exact hlen ▸ length_le_lcsLength_of_sublist (hwu.trans (sublist_cons_self a u)) hwv

private lemma lcsLength_le_lcsLength_cons_right {α : Type*} [DecidableEq α]
    (u : List α) (b : α) (v : List α) : lcsLength u v ≤ lcsLength u (b :: v) := by
  rw [lcsLength_comm u v, lcsLength_comm u]; exact lcsLength_le_lcsLength_cons_left b v u

private lemma exists_common_superseq_of_sublist {α : Type*} :
    ∀ (x y w : List α), w <+ x → w <+ y →
      ∃ z : List α, x <+ z ∧ y <+ z ∧ z.length + w.length = x.length + y.length
  | [], y, _, hwx, _ => by
    cases sublist_nil.mp hwx; exact ⟨y, nil_sublist _, Sublist.refl _, by simp⟩
  | x, [], _, _, hwy => by
    cases sublist_nil.mp hwy; exact ⟨x, Sublist.refl _, nil_sublist _, by simp⟩
  | a :: x', b :: y', [], _, _ =>
    ⟨(a :: x') ++ (b :: y'), sublist_append_left _ _, sublist_append_right _ _, by simp; omega⟩
  | a :: x', b :: y', c :: w', hwx, hwy => by
    rcases sublist_cons_iff.mp hwx with hwx' | ⟨_, hca, hwx'⟩
    · obtain ⟨z, h₁, h₂, hl⟩ := exists_common_superseq_of_sublist x' (b :: y') _ hwx' hwy
      exact ⟨a :: z, h₁.cons_cons a, h₂.cons a, by simp only [length_cons] at hl ⊢; omega⟩
    · rcases sublist_cons_iff.mp hwy with hwy' | ⟨_, hcb, hwy'⟩
      · obtain ⟨z, h₁, h₂, hl⟩ := exists_common_superseq_of_sublist (a :: x') y' _ hwx hwy'
        exact ⟨b :: z, h₁.cons b, h₂.cons_cons b, by simp only [length_cons] at hl ⊢; omega⟩
      · rcases cons.inj hca with ⟨rfl, rfl⟩; rcases cons.inj hcb with ⟨hc₂, hw₂⟩
        obtain ⟨z, h₁, h₂, hl⟩ := exists_common_superseq_of_sublist x' y' w' hwx' (hw₂ ▸ hwy')
        exact ⟨c :: z, h₁.cons_cons c, hc₂ ▸ h₂.cons_cons c,
          by simp only [length_cons] at hl ⊢; omega⟩
termination_by x y _ => x.length + y.length

/-- Existence of a minimal common supersequence of `x` and `y` of length
`x.length + y.length - lcsLength x y`. -/
theorem exists_common_superseq_length_eq {α : Type*} [DecidableEq α] (x y : List α) :
    ∃ z : List α, x <+ z ∧ y <+ z ∧ z.length = x.length + y.length - lcsLength x y := by
  obtain ⟨w, hwx, hwy, _⟩ := exists_sublist_length_eq_lcsLength x y
  obtain ⟨z, hxz, hyz, hzlen⟩ := exists_common_superseq_of_sublist x y w hwx hwy
  exact ⟨z, hxz, hyz, by omega⟩

private lemma length_add_length_le_length_add_lcsLength {α : Type*} [DecidableEq α] :
    ∀ {z x y : List α}, x <+ z → y <+ z → x.length + y.length ≤ z.length + lcsLength x y
  | [], _, _, hx, hy => by cases sublist_nil.mp hx; cases sublist_nil.mp hy; simp
  | c :: _, x, y, hx, hy => by
    rcases sublist_cons_iff.mp hx with hx' | ⟨x', rfl, hx'⟩ <;>
      rcases sublist_cons_iff.mp hy with hy' | ⟨y', hcons, hy'⟩
    · have := length_add_length_le_length_add_lcsLength hx' hy'; simp only [length_cons]; omega
    · obtain ⟨rfl⟩ := hcons; have := length_add_length_le_length_add_lcsLength hx' hy'
      have := lcsLength_le_lcsLength_cons_right x c y'; simp only [length_cons]; omega
    · have := length_add_length_le_length_add_lcsLength hx' hy'
      have := lcsLength_le_lcsLength_cons_left c x' y; simp only [length_cons]; omega
    · obtain ⟨rfl⟩ := hcons; have := length_add_length_le_length_add_lcsLength hx' hy'
      rw [lcsLength_cons_cons]; simp only [↓reduceIte, length_cons]; omega

/-- Every common supersequence `z` of `x` and `y` has length at least
`x.length + y.length - lcsLength x y`. -/
theorem length_add_length_sub_lcsLength_le_of_sublist {α : Type*} [DecidableEq α]
    {x y z : List α} (hx : x <+ z) (hy : y <+ z) :
    x.length + y.length - lcsLength x y ≤ z.length :=
  Nat.sub_le_of_le_add (by have := length_add_length_le_length_add_lcsLength hx hy; omega)

/-- For equal-length words $x, y$ over a nonempty finite alphabet, $I_l(x) \cap I_l(y)$ is
nonempty if and only if $d_L(x, y) \le l$. -/
theorem inter_insertionBall_nonempty_iff {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {x y : List α} (hlen : x.length = y.length) (l : ℕ) :
    (insertionBall x l ∩ insertionBall y l).Nonempty ↔ levenshteinWordDist x y ≤ l := by
  constructor
  · rintro ⟨z, hz⟩; rw [Finset.mem_inter, mem_insertionBall_iff, mem_insertionBall_iff] at hz
    have := length_add_length_sub_lcsLength_le_of_sublist hz.1.2 hz.2.2
    have := lcsLength_le_length_left x y; rw [levenshteinWordDist_def, hlen, max_self]; omega
  · intro hl; obtain ⟨c⟩ := ‹Nonempty α›
    obtain ⟨z₀, hxz, hyz, hz₀⟩ := exists_common_superseq_length_eq x y
    have := lcsLength_le_length_left x y; rw [levenshteinWordDist_def, hlen, max_self] at hl
    exact ⟨z₀ ++ replicate (x.length + l - z₀.length) c, Finset.mem_inter.mpr
      ⟨mem_insertionBall_iff.mpr ⟨by simp [length_append]; omega,
        hxz.trans (sublist_append_left _ _)⟩,
      mem_insertionBall_iff.mpr ⟨by simp [length_append]; omega,
        hyz.trans (sublist_append_left _ _)⟩⟩⟩

/-- Variational characterization of Levenshtein word distance: for equal-length words $x, y$ over
a nonempty finite alphabet, $d_L(x, y)$ is the least radius $l$ such that
$I_l(x) \cap I_l(y) \neq \emptyset$. -/
theorem isLeast_levenshteinWordDist {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {x y : List α} (hlen : x.length = y.length) :
    IsLeast {l : ℕ | (insertionBall x l ∩ insertionBall y l).Nonempty}
      (levenshteinWordDist x y) :=
  ⟨(inter_insertionBall_nonempty_iff hlen _).mpr le_rfl,
    fun _ hl ↦ (inter_insertionBall_nonempty_iff hlen _).mp hl⟩

/-! ### 3. Alternating words and Type-A confusability -/

/-- Alternating word $a b a b \cdots$ of length $n$ starting with $a$ and alternating with $b$. -/
def altWord {α : Type*} (a b : α) : ℕ → List α
  | 0 => []
  | n + 1 => a :: altWord b a n

/-- Evaluation of `List.altWord` at length `0`. -/
@[simp] theorem altWord_zero {α : Type*} (a b : α) : altWord a b 0 = [] := by rfl

/-- Recursive step of `List.altWord` at length `n + 1`. -/
@[simp] theorem altWord_succ {α : Type*} (a b : α) (n : ℕ) :
    altWord a b (n + 1) = a :: altWord b a n := by rfl

/-- Length of `List.altWord a b n`. -/
@[simp] theorem length_altWord {α : Type*} (a b : α) (n : ℕ) : (altWord a b n).length = n := by
  induction n generalizing a b with | zero => simp | succ _ ih => simp [ih]

/-- Concatenation formula for `List.altWord a b (m + n)`. -/
theorem altWord_add {α : Type*} (a b : α) (m n : ℕ) :
    altWord a b (m + n) =
      altWord a b m ++ if m % 2 = 0 then altWord a b n else altWord b a n := by
  induction m generalizing a b with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_right_comm, altWord_succ, ih b a, altWord_succ, cons_append]
    congr 2; rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, Nat.add_mod]

private lemma altWord_sublist_succ_left {α : Type*} (a b : α) (n : ℕ) :
    altWord a b n <+ altWord a b (n + 1) := by
  rw [altWord_add]; split_ifs <;> exact sublist_append_left _ _

private lemma altWord_sublist_succ_right {α : Type*} (a b : α) (n : ℕ) :
    altWord b a n <+ altWord a b (n + 1) := sublist_cons_self a _

/-- Coordinate evaluation of `List.altWord a b n`. -/
theorem getElem_altWord {α : Type*} (a b : α) (n i : ℕ) (hi : i < (altWord a b n).length) :
    (altWord a b n)[i] = if i % 2 = 0 then a else b := by
  induction n generalizing a b i with
  | zero => simp at hi
  | succ n ih => cases i with
    | zero => simp
    | succ i =>
      simp only [altWord_succ, length_cons] at hi ⊢
      rw [getElem_cons_succ, ih b a i (by simp only [length_altWord] at hi ⊢; omega)]
      rcases Nat.mod_two_eq_zero_or_one i with hm | hm <;> simp [hm, Nat.add_mod]

/-- Distinct letters yield distinct positive-length alternating words `altWord a b k` and
`altWord b a k`. -/
theorem altWord_ne_altWord {α : Type*} {a b : α} (hab : a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    altWord a b k ≠ altWord b a k := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
  simp only [altWord_succ, ne_eq, cons.injEq]; exact fun h ↦ hab h.1

/-- Two words $x, y \in \alpha^*$ are *Type-A confusable* if they differ only on a contiguous
alternating block of length $k \ge 1$ with distinct letters $a \neq b$:
$x = u \cdot (a b \cdots)_k \cdot v$ and $y = u \cdot (b a \cdots)_k \cdot v$. -/
def TypeAConfusable {α : Type*} (x y : List α) : Prop :=
  ∃ (u v : List α) (a b : α) (k : ℕ),
    a ≠ b ∧ 1 ≤ k ∧ x = u ++ altWord a b k ++ v ∧ y = u ++ altWord b a k ++ v

/-- Definitional expansion of `List.TypeAConfusable`. -/
theorem typeAConfusable_def {α : Type*} (x y : List α) :
    TypeAConfusable x y =
      (∃ (u v : List α) (a b : α) (k : ℕ),
        a ≠ b ∧ 1 ≤ k ∧ x = u ++ altWord a b k ++ v ∧ y = u ++ altWord b a k ++ v) := by rfl

/-- Equivalence characterization of `List.TypeAConfusable`. -/
theorem typeAConfusable_iff {α : Type*} (x y : List α) :
    TypeAConfusable x y ↔
      ∃ (u v : List α) (a b : α) (k : ℕ),
        a ≠ b ∧ 1 ≤ k ∧ x = u ++ altWord a b k ++ v ∧ y = u ++ altWord b a k ++ v := Iff.rfl

/-- Symmetry of `List.TypeAConfusable`. -/
theorem TypeAConfusable.symm {α : Type*} {x y : List α} (h : TypeAConfusable x y) :
    TypeAConfusable y x := by
  rcases h with ⟨u, v, a, b, k, hab, hk, rfl, rfl⟩; exact ⟨u, v, b, a, k, hab.symm, hk, rfl, rfl⟩

/-- Type-A confusable words have equal length. -/
theorem TypeAConfusable.length_eq {α : Type*} {x y : List α} (h : TypeAConfusable x y) :
    x.length = y.length := by
  rcases h with ⟨u, v, a, b, k, _, _, rfl, rfl⟩; simp [length_append]

/-- Type-A confusable words are distinct. -/
theorem TypeAConfusable.ne {α : Type*} {x y : List α} (h : TypeAConfusable x y) : x ≠ y := by
  rcases h with ⟨u, v, a, b, k, hab, hk, rfl, rfl⟩; intro heq
  rw [append_assoc, append_assoc] at heq
  exact altWord_ne_altWord hab hk (append_cancel_right (append_cancel_left heq))

/-- Any pair of Type-A confusable words has Levenshtein word distance $1$. -/
theorem TypeAConfusable.levenshteinWordDist_eq_one {α : Type*} [DecidableEq α]
    {x y : List α} (h : TypeAConfusable x y) : levenshteinWordDist x y = 1 := by
  have hlen : x.length = y.length := h.length_eq
  have hpos : 1 ≤ levenshteinWordDist x y := by
    by_contra hlt; exact h.ne ((levenshteinWordDist_eq_zero_iff hlen).mp (by omega))
  rcases h with ⟨u, v, a, b, k, _, _, rfl, rfl⟩
  have hsub := length_add_length_sub_lcsLength_le_of_sublist
    (((Sublist.refl u).append (altWord_sublist_succ_left a b k)).append (Sublist.refl v))
    (((Sublist.refl u).append (altWord_sublist_succ_right a b k)).append (Sublist.refl v))
  have := lcsLength_le_length_left (u ++ altWord a b k ++ v) (u ++ altWord b a k ++ v)
  rw [levenshteinWordDist_def, hlen, max_self] at hpos ⊢
  simp only [length_append, length_altWord] at hpos hsub ⊢; omega

private lemma exists_common_prefix_strip {α : Type*} :
    ∀ {x y : List α}, x.length = y.length → x ≠ y →
      ∃ (u x' y' : List α) (a b : α),
        a ≠ b ∧ x'.length = y'.length ∧ x = u ++ a :: x' ∧ y = u ++ b :: y'
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen
  | c :: xs, d :: ys, hlen, hne => by
    simp only [length_cons] at hlen; by_cases hcd : c = d
    · subst hcd; obtain ⟨u, x', y', a, b, hab, hl, rfl, rfl⟩ :=
        exists_common_prefix_strip (by omega) fun h ↦ hne (congrArg (c :: ·) h)
      exact ⟨c :: u, x', y', a, b, hab, hl, rfl, rfl⟩
    · exact ⟨[], xs, ys, c, d, hcd, by omega, rfl, rfl⟩

private lemma strip_common_prefix_of_inter_one {α : Type*} :
    ∀ (u : List α) {a b : α} {x' y' z : List α},
      a ≠ b → x'.length = y'.length → z.length = u.length + x'.length + 2 →
      u ++ a :: x' <+ z → u ++ b :: y' <+ z →
      ∃ z_mid : List α, z = u ++ z_mid ∧ z_mid.length = x'.length + 2 ∧
        a :: x' <+ z_mid ∧ b :: y' <+ z_mid
  | [], _, _, _, _, z, _, _, hlen, hx, hy => ⟨z, rfl, by simpa using hlen, hx, hy⟩
  | _ :: _, _, _, _, _, [], _, _, hzlen, _, _ => by simp at hzlen
  | c :: u', a, b, x', y', d :: z', hab, hlen', hzlen, hx, hy => by
    simp only [length_cons] at hzlen; by_cases hdc : d = c
    · subst hdc; obtain ⟨zm, rfl, h⟩ := strip_common_prefix_of_inter_one u' hab hlen'
        (by omega) (cons_sublist_cons.mp hx) (cons_sublist_cons.mp hy)
      exact ⟨zm, rfl, h⟩
    · rw [cons_append] at hx hy
      have hzx := (sublist_cons_of_ne hdc hx).eq_of_length (by simp [length_append]; omega)
      have hzy := (sublist_cons_of_ne hdc hy).eq_of_length (by simp [length_append]; omega)
      exact absurd (cons.inj (append_cancel_left (cons.inj (hzx.trans hzy.symm)).2)).1 hab

private lemma mem_two_of_inter_one_cons {α : Type*} {a b : α} {x' y' z_mid : List α}
    (hab : a ≠ b) (hlen : x'.length = y'.length) (hz : z_mid.length = x'.length + 2)
    (hx : a :: x' <+ z_mid) (hy : b :: y' <+ z_mid) :
    z_mid = a :: b :: y' ∨ z_mid = b :: a :: x' := by
  rcases z_mid with _ | ⟨c, w⟩; · simp at hz
  simp only [length_cons] at hz; by_cases hca : c = a
  · subst hca; exact Or.inl (congrArg (c :: ·) ((sublist_cons_of_ne hab hy).eq_of_length
      (by simp only [length_cons]; omega)).symm)
  · obtain rfl : w = a :: x' :=
      ((sublist_cons_of_ne hca hx).eq_of_length (by simp only [length_cons]; omega)).symm
    rcases sublist_cons_iff.mp hy with h | ⟨_, hc, _⟩
    · exact absurd (cons.inj (h.eq_of_length (by simp only [length_cons]; omega))).1.symm hab
    · exact Or.inr (congrArg (· :: a :: x') (cons.inj hc).1.symm)

private lemma altWord_decomp_of_sublist_cons {α : Type*} :
    ∀ (n : ℕ) {a b : α} {x' y' : List α}, a ≠ b → x'.length = n → y'.length = n →
      x' <+ b :: y' → y' <+ a :: x' →
      ∃ (k : ℕ) (w : List α), 1 ≤ k ∧ a :: x' = altWord a b k ++ w ∧ b :: y' = altWord b a k ++ w
  | 0, a, b, x', y', _, hx, hy, _, _ => by
    rw [length_eq_zero_iff] at hx hy; subst hx hy; exact ⟨1, [], le_rfl, rfl, rfl⟩
  | n + 1, a, b, x', y', hab, hx, hy, hxy, hyx => by
    by_cases heq : x' = y'
    · subst heq; exact ⟨1, x', le_rfl, rfl, rfl⟩
    · rcases x' with _ | ⟨c, x''⟩; · simp at hx
      rcases y' with _ | ⟨d, y''⟩; · simp at hy
      simp only [length_cons] at hx hy
      obtain rfl : c = b := (sublist_cons_iff.mp hxy).elim
        (fun h ↦ absurd (h.eq_of_length (by simp only [length_cons]; omega)) heq)
        fun ⟨_, hc, _⟩ ↦ (cons.inj hc).1
      obtain rfl : d = a := (sublist_cons_iff.mp hyx).elim
        (fun h ↦ absurd (h.eq_of_length (by simp only [length_cons]; omega)).symm heq)
        fun ⟨_, hd, _⟩ ↦ (cons.inj hd).1
      obtain ⟨k, w, hk, hax, hby⟩ := altWord_decomp_of_sublist_cons n hab.symm (by omega)
        (by omega) (cons_sublist_cons.mp hxy) (cons_sublist_cons.mp hyx)
      exact ⟨k + 1, w, by omega, by rw [altWord_succ, cons_append, ← hax],
        by rw [altWord_succ, cons_append, ← hby]⟩

/-- Exact characterization of the intersection of radius-`1` insertion balls around two Type-A
confusable words ($a \neq b$ and $k \ge 1$):
$$I_1(u \cdot (a b \cdots)_k \cdot v) \cap I_1(u \cdot (b a \cdots)_k \cdot v)
  = \{u \cdot (a b \cdots)_{k+1} \cdot v,\; u \cdot (b a \cdots)_{k+1} \cdot v\}.$$ -/
theorem inter_insertionBall_one_eq_of_typeAConfusable {α : Type*} [Fintype α] [DecidableEq α]
    {u v : List α} {a b : α} {k : ℕ} (hab : a ≠ b) (hk : 1 ≤ k) :
    insertionBall (u ++ altWord a b k ++ v) 1 ∩ insertionBall (u ++ altWord b a k ++ v) 1 =
      {u ++ altWord a b (k + 1) ++ v, u ++ altWord b a (k + 1) ++ v} := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩; ext z
  simp only [Finset.mem_inter, mem_insertionBall_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hzlen, hzx⟩, ⟨_, hzy⟩⟩; rw [append_assoc, altWord_succ] at hzx hzy
    have hl' : (altWord b a k' ++ v).length = (altWord a b k' ++ v).length := by simp
    obtain ⟨zm, rfl, hml, hmx, hmy⟩ := strip_common_prefix_of_inter_one u hab hl'
      (by simp only [length_append, length_altWord] at hzlen ⊢; omega) hzx hzy
    rcases mem_two_of_inter_one_cons hab hl' hml hmx hmy with rfl | rfl <;>
      simp [altWord_succ, cons_append, append_assoc]
  · rintro (rfl | rfl) <;> refine ⟨⟨by simp; omega, ?_⟩, ⟨by simp; omega, ?_⟩⟩ <;>
      exact ((Sublist.refl u).append (by first
        | exact altWord_sublist_succ_left _ _ _ | exact altWord_sublist_succ_right _ _ _)).append
        (Sublist.refl v)

private lemma sublist_of_append_left_sublist {α : Type*} :
    ∀ {u s t : List α}, u ++ s <+ u ++ t → s <+ t
  | [], _, _, h => h
  | _ :: _, _, _, h => sublist_of_append_left_sublist (cons_sublist_cons.mp h)

private lemma inter_insertionBall_one_subset_pair {α : Type*} [Fintype α] [DecidableEq α]
    {x y : List α} (hlen : x.length = y.length) (hne : x ≠ y) :
    ∃ z₁ z₂ : List α, z₁ ≠ z₂ ∧ insertionBall x 1 ∩ insertionBall y 1 ⊆ {z₁, z₂} ∧
      (z₁ ∈ insertionBall x 1 ∩ insertionBall y 1 ∧ z₂ ∈ insertionBall x 1 ∩ insertionBall y 1 →
        TypeAConfusable x y) := by
  obtain ⟨u, x', y', a, b, hab, hlen', rfl, rfl⟩ := exists_common_prefix_strip hlen hne
  refine ⟨u ++ a :: b :: y', u ++ b :: a :: x',
    fun h ↦ hab (cons.inj (append_cancel_left h)).1, fun z hz ↦ ?_, fun ⟨hz₁, hz₂⟩ ↦ ?_⟩
  · rw [Finset.mem_inter, mem_insertionBall_iff, mem_insertionBall_iff] at hz
    obtain ⟨_, rfl, hml, hmx, hmy⟩ := strip_common_prefix_of_inter_one u hab hlen'
      (by simp only [length_append, length_cons] at hz ⊢; omega) hz.1.2 hz.2.2
    rcases mem_two_of_inter_one_cons hab hlen' hml hmx hmy with rfl | rfl <;> simp
  · rw [Finset.mem_inter, mem_insertionBall_iff, mem_insertionBall_iff] at hz₁ hz₂
    obtain ⟨k, w, hk, hax, hby⟩ := altWord_decomp_of_sublist_cons x'.length hab rfl hlen'.symm
      (cons_sublist_cons.mp (sublist_of_append_left_sublist hz₁.1.2))
      (cons_sublist_cons.mp (sublist_of_append_left_sublist hz₂.2.2))
    exact ⟨u, w, a, b, k, hab, hk, by rw [hax, append_assoc], by rw [hby, append_assoc]⟩

/-- The intersection of radius-`1` insertion balls around any two distinct equal-length words has
cardinality at most `2`. -/
theorem card_inter_insertionBall_one_le_two {α : Type*} [Fintype α] [DecidableEq α]
    {x y : List α} (hlen : x.length = y.length) (hne : x ≠ y) :
    (insertionBall x 1 ∩ insertionBall y 1).card ≤ 2 := by
  obtain ⟨_, _, _, hsub, _⟩ := inter_insertionBall_one_subset_pair hlen hne
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Two distinct equal-length words have radius-`1` insertion ball intersection of size `2` if and
only if they are Type-A confusable. -/
theorem card_inter_insertionBall_eq_two_iff_typeAConfusable {α : Type*} [Fintype α]
    [DecidableEq α] {x y : List α} (hlen : x.length = y.length) (hne : x ≠ y) :
    (insertionBall x 1 ∩ insertionBall y 1).card = 2 ↔ TypeAConfusable x y := by
  constructor
  · intro hcard; obtain ⟨z₁, z₂, _, hsub, hconf⟩ := inter_insertionBall_one_subset_pair hlen hne
    have hnot (z' : List α) (hz : insertionBall x 1 ∩ insertionBall y 1 ⊆ {z'}) : False := by
      have := Finset.card_le_card hz; simp [hcard] at this
    refine hconf ⟨?_, ?_⟩ <;> (by_contra hn; apply hnot; intro z hz)
    · exact (Finset.mem_insert.mp (hsub hz)).resolve_left (by rintro rfl; exact hn hz)
    · exact (Finset.mem_insert.mp (hsub hz)).elim Finset.mem_singleton.mpr
        fun hz2 ↦ absurd (Finset.mem_singleton.mp hz2 ▸ hz) hn
  · rintro ⟨u, v, a, b, k, hab, hk, rfl, rfl⟩
    rw [inter_insertionBall_one_eq_of_typeAConfusable hab hk, Finset.card_pair]
    intro heq; rw [append_assoc, append_assoc] at heq
    exact altWord_ne_altWord hab (by omega : 1 ≤ k + 1)
      (append_cancel_right (append_cancel_left heq))

/-! ### 4. Maximum intersection of insertion balls and binary closed forms -/

/-- Maximum intersection cardinality $\lvert I_t(x) \cap I_t(y)\rvert$ over all pairs of distinct
words $x \neq y$ of length $n$ over a finite alphabet $\alpha$. -/
def insertionBallInterMax (α : Type*) [Fintype α] [DecidableEq α] (n t : ℕ) : ℕ :=
  ((wordsOfLength α n ×ˢ wordsOfLength α n).filter fun p ↦ p.1 ≠ p.2).sup
    fun p ↦ (insertionBall p.1 t ∩ insertionBall p.2 t).card

/-- Definitional expansion of `List.insertionBallInterMax`. -/
theorem insertionBallInterMax_def (α : Type*) [Fintype α] [DecidableEq α] (n t : ℕ) :
    insertionBallInterMax α n t =
      ((wordsOfLength α n ×ˢ wordsOfLength α n).filter fun p ↦ p.1 ≠ p.2).sup
        fun p ↦ (insertionBall p.1 t ∩ insertionBall p.2 t).card := by
  rfl

/-- Any two distinct words of length `n` satisfy
`(insertionBall x t ∩ insertionBall y t).card ≤ insertionBallInterMax α n t`. -/
theorem card_inter_insertionBall_le_insertionBallInterMax {α : Type*} [Fintype α]
    [DecidableEq α] {n : ℕ} {x y : List α} (hx : x.length = n) (hy : y.length = n)
    (hne : x ≠ y) (t : ℕ) :
    (insertionBall x t ∩ insertionBall y t).card ≤ insertionBallInterMax α n t := by
  rw [insertionBallInterMax_def]
  exact Finset.le_sup (α := ℕ) (b := (x, y))
    (f := fun p : List α × List α ↦ (insertionBall p.1 t ∩ insertionBall p.2 t).card)
    (by simp [mem_wordsOfLength, hx, hy, hne])

/-- Maximum intersection cardinality $\lvert I_t(x) \cap I_t(y)\rvert$ over all pairs of
length-$n$ words $(x, y)$ over $\alpha$ with Levenshtein word distance $d_L(x, y) \ge l$. -/
def insertionBallInterDistMax (α : Type*) [Fintype α] [DecidableEq α] (n t l : ℕ) : ℕ :=
  ((wordsOfLength α n ×ˢ wordsOfLength α n).filter fun p ↦ l ≤ levenshteinWordDist p.1 p.2).sup
    fun p ↦ (insertionBall p.1 t ∩ insertionBall p.2 t).card

/-- Definitional expansion of `List.insertionBallInterDistMax`. -/
theorem insertionBallInterDistMax_def (α : Type*) [Fintype α] [DecidableEq α] (n t l : ℕ) :
    insertionBallInterDistMax α n t l =
      ((wordsOfLength α n ×ˢ wordsOfLength α n).filter
          fun p ↦ l ≤ levenshteinWordDist p.1 p.2).sup
        fun p ↦ (insertionBall p.1 t ∩ insertionBall p.2 t).card := by
  rfl

/-- Any two words of length `n` with `l ≤ levenshteinWordDist x y` satisfy
`(insertionBall x t ∩ insertionBall y t).card ≤ insertionBallInterDistMax α n t l`. -/
theorem card_inter_insertionBall_le_insertionBallInterDistMax {α : Type*} [Fintype α]
    [DecidableEq α] {n l : ℕ} {x y : List α} (hx : x.length = n) (hy : y.length = n)
    (hl : l ≤ levenshteinWordDist x y) (t : ℕ) :
    (insertionBall x t ∩ insertionBall y t).card ≤ insertionBallInterDistMax α n t l := by
  rw [insertionBallInterDistMax_def]
  exact Finset.le_sup (α := ℕ) (b := (x, y))
    (f := fun p : List α × List α ↦ (insertionBall p.1 t ∩ insertionBall p.2 t).card)
    (by simp [mem_wordsOfLength, hx, hy, hl])

/-- Equality of `insertionBallInterMax α n t` and `insertionBallInterDistMax α n t 1`. -/
theorem insertionBallInterMax_eq_insertionBallInterDistMax_one (α : Type*) [Fintype α]
    [DecidableEq α] (n t : ℕ) :
    insertionBallInterMax α n t = insertionBallInterDistMax α n t 1 := by
  rw [insertionBallInterMax_def, insertionBallInterDistMax_def]; congr 1; ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, mem_wordsOfLength]
  refine ⟨fun ⟨hxy, hne⟩ ↦ ⟨hxy, ?_⟩, fun ⟨hxy, hle⟩ ↦ ⟨hxy, by rintro rfl; simp at hle⟩⟩
  by_contra hlt
  exact hne ((levenshteinWordDist_eq_zero_iff (hxy.1.trans hxy.2.symm)).mp (by omega))

private lemma icc_eq_ico (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by ext; simp

private lemma sum_Icc_add_one {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc (a + 1) (b + 1), f k = ∑ k ∈ Finset.Icc a b, f (k + 1) := by
  rw [icc_eq_ico, icc_eq_ico]
  simpa [Nat.add_comm 1] using (Finset.sum_Ico_add f a (b + 1) 1).symm

private lemma sum_Icc_choose_symm {l₁ t₁ l₂ t₂ : ℕ} (hbal : l₁ + t₁ = l₂ + t₂) :
    ∑ j ∈ Finset.Icc l₁ t₂, (l₁ + t₁).choose j = ∑ j ∈ Finset.Icc l₂ t₁, (l₂ + t₂).choose j :=
  Finset.sum_bij (fun j _ ↦ l₁ + t₁ - j) (fun _ hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun _ hj₁ _ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun j hj ↦ ⟨l₁ + t₁ - j, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega),
      by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [← hbal, Nat.choose_symm (by omega)])

private lemma sum_Icc_choose_pascal (a b N : ℕ) :
    ∑ j ∈ Finset.Icc (a + 1) (b + 1), (N + 1).choose j =
      ∑ j ∈ Finset.Icc a b, N.choose j + ∑ j ∈ Finset.Icc (a + 1) (b + 1), N.choose j := by
  rw [← (by rw [sum_Icc_add_one a b fun j ↦ N.choose (j - 1)]; simp :
    ∑ j ∈ Finset.Icc (a + 1) (b + 1), N.choose (j - 1) = ∑ j ∈ Finset.Icc a b, N.choose j),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
  obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0); simp [Nat.choose_succ_succ]

private lemma exists_ne_of_card_eq_two {α : Type*} [Fintype α]
    (hα : Fintype.card α = 2) (a : α) : ∃ b : α, a ≠ b ∧ ∀ c : α, c = a ∨ c = b := by
  classical
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hα])
  exact ⟨b, (Finset.mem_erase.mp (hb ▸ Finset.mem_singleton_self b)).1.symm, fun c ↦
    or_iff_not_imp_left.mpr fun h ↦
      Finset.mem_singleton.mp (hb ▸ Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)⟩

private lemma count_add_count_eq_length {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (hcov : ∀ c : α, c = a ∨ c = b) : ∀ z : List α, z.count a + z.count b = z.length
  | [] => rfl
  | c :: z' => by
    have := count_add_count_eq_length hab hcov z'
    rcases hcov c with rfl | rfl <;> simp [count_cons_self, count_cons_of_ne, hab, hab.symm] <;>
      omega

private lemma sublist_replicate_iff_le_count {α : Type*} [DecidableEq α] (a : α) :
    ∀ (z : List α) (l : ℕ), replicate l a <+ z ↔ l ≤ z.count a
  | [], 0 | [], _ + 1 | _ :: _, 0 => by simp
  | c :: z', l' + 1 => by
    by_cases hca : c = a
    · rw [hca, replicate_succ, cons_sublist_cons, count_cons_self,
        sublist_replicate_iff_le_count a z' l']; omega
    · rw [replicate_succ, count_cons_of_ne hca]
      exact ⟨fun h ↦ (sublist_replicate_iff_le_count a z' (l' + 1)).mp (sublist_cons_of_ne hca h),
        fun h ↦ ((sublist_replicate_iff_le_count a z' (l' + 1)).mpr h).cons c⟩

private lemma card_wordsOfLength_filter_count {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) (a : α) :
    ∀ (N j : ℕ), ((wordsOfLength α N).filter fun z ↦ z.count a = j).card = N.choose j
  | 0, 0 => by
    rw [show (wordsOfLength α 0).filter (fun z ↦ z.count a = 0) = {[]} by
      ext z; simp only [Finset.mem_filter, mem_wordsOfLength, Finset.mem_singleton,
        length_eq_zero_iff]; exact ⟨And.left, by rintro rfl; exact ⟨rfl, rfl⟩⟩]; simp
  | 0, _ + 1 => by
    rw [Finset.filter_eq_empty_iff.mpr fun z hz ↦ by
      simp [length_eq_zero_iff.mp (mem_wordsOfLength.mp hz)]]; simp
  | N + 1, j => by
    obtain ⟨b, hab, hcov⟩ := exists_ne_of_card_eq_two hα a
    let A := ((wordsOfLength α N).filter fun z ↦ z.count a + 1 = j).image (a :: ·)
    let B := ((wordsOfLength α N).filter fun z ↦ z.count a = j).image (b :: ·)
    have hAB : (wordsOfLength α (N + 1)).filter (fun z ↦ z.count a = j) = A ∪ B := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter, mem_wordsOfLength, Finset.mem_image,
        A, B]
      refine ⟨fun ⟨hl, hc⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨_, ⟨hl, hc⟩, hz⟩ ↦ hz ▸ by
        simp [hl, count_cons_self, hc]) (fun ⟨_, ⟨hl, hc⟩, hz⟩ ↦ hz ▸ by
        simp [hl, count_cons_of_ne hab.symm, hc])⟩
      rcases z with _ | ⟨c, z'⟩; · simp at hl
      simp only [length_cons] at hl; rcases hcov c with rfl | rfl
      · exact Or.inl ⟨z', ⟨by omega, by simpa [count_cons_self] using hc⟩, rfl⟩
      · exact Or.inr ⟨z', ⟨by omega, by simpa [count_cons_of_ne hab.symm] using hc⟩, rfl⟩
    have hdisj := (Finset.disjoint_left (s := A) (t := B)).mpr fun _ hzA hzB ↦ by
      rcases Finset.mem_image.mp hzA with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hzB with ⟨_, _, hc⟩; exact hab (cons.inj hc).1.symm
    have hB : B.card = N.choose j := (Finset.card_image_of_injective _ cons_injective).trans
      (card_wordsOfLength_filter_count hα a N j)
    rw [hAB, Finset.card_union_of_disjoint hdisj, hB]; cases j with
    | zero => simp [A]
    | succ j' =>
      have hA : A.card = N.choose j' := (Finset.card_image_of_injective _ cons_injective).trans
        (by simpa using card_wordsOfLength_filter_count hα a N j')
      rw [hA, Nat.choose_succ_succ]

private lemma card_inter_insertionBall_replicate {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {a b : α} (hab : a ≠ b) {l₁ l₂ t₁ t₂ : ℕ}
    (hbal : l₁ + t₁ = l₂ + t₂) :
    (insertionBall (replicate l₁ a) t₁ ∩ insertionBall (replicate l₂ b) t₂).card =
      ∑ j ∈ Finset.Icc l₁ t₂, (l₁ + t₁).choose j := by
  obtain ⟨b', hab', hcov⟩ := exists_ne_of_card_eq_two hα a
  obtain rfl : b = b' := (hcov b).resolve_left hab.symm
  have hpart : insertionBall (replicate l₁ a) t₁ ∩ insertionBall (replicate l₂ b) t₂ =
      (Finset.Icc l₁ t₂).biUnion
        fun j ↦ (wordsOfLength α (l₁ + t₁)).filter fun z ↦ z.count a = j := by
    ext z; simp only [Finset.mem_inter, mem_insertionBall_iff, sublist_replicate_iff_le_count,
      Finset.mem_biUnion, length_replicate, Finset.mem_Icc, Finset.mem_filter, mem_wordsOfLength]
    have := count_add_count_eq_length hab' hcov z
    exact ⟨fun ⟨⟨hl, hc⟩, _⟩ ↦ ⟨z.count a, ⟨hc, by omega⟩, hl, rfl⟩,
      fun ⟨_, _, hl, hc⟩ ↦ by subst hc; exact ⟨⟨hl, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  rw [hpart, Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)]
  exact Finset.sum_congr rfl fun j _ ↦ card_wordsOfLength_filter_count hα a (l₁ + t₁) j

private def interRec : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | k, _, t₂, 0, l₂ => ∑ i ∈ Finset.range (t₂ + 1), (k + l₂ + t₂).choose i
  | k, t₁, _, l₁ + 1, 0 => ∑ i ∈ Finset.range (t₁ + 1), (k + (l₁ + 1) + t₁).choose i
  | 0, t₁, t₂, l₁ + 1, l₂ + 1 => ∑ j ∈ Finset.Icc (l₁ + 1) t₂, (l₁ + 1 + t₁).choose j
  | k + 1, t₁, t₂, l₁ + 1, l₂ + 1 =>
    (if 1 ≤ t₂ then interRec (k + 1) t₁ (t₂ - 1) l₁ (l₂ + 1) else 0) +
      (if 1 ≤ t₁ then interRec (k + 1) (t₁ - 1) t₂ (l₁ + 1) l₂ else 0)
termination_by _ _ _ l₁ l₂ => l₁ + l₂

private lemma interRec_zero_left (k t₁ t₂ l₂ : ℕ) :
    interRec k t₁ t₂ 0 l₂ = ∑ i ∈ Finset.range (t₂ + 1), (k + l₂ + t₂).choose i := by
  rw [interRec]

private lemma interRec_zero_right {k t₁ t₂ l₁ : ℕ} (hbal : l₁ + t₁ = t₂) :
    interRec k t₁ t₂ l₁ 0 = ∑ i ∈ Finset.range (t₁ + 1), (k + l₁ + t₁).choose i := by
  cases l₁ with | zero => rw [show t₂ = t₁ by omega, interRec] | succ => rw [interRec]

private lemma interRec_k_zero {t₁ t₂ l₁ l₂ : ℕ} (hbal : l₁ + t₁ = l₂ + t₂) :
    interRec 0 t₁ t₂ l₁ l₂ = ∑ j ∈ Finset.Icc l₁ t₂, (l₁ + t₁).choose j := by
  cases l₁ with
  | zero =>
    rw [interRec_zero_left, Nat.zero_add, show Finset.Icc 0 t₂ = Finset.range (t₂ + 1) from by
      ext; simp]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [hbal]
  | succ l₁' => cases l₂ with
    | zero =>
      rw [interRec_zero_right (by omega), Nat.zero_add, show Finset.range (t₁ + 1) =
        Finset.Icc 0 t₁ from by ext; simp]
      simpa [Nat.zero_add, show t₂ = l₁' + 1 + t₁ by omega] using sum_Icc_choose_symm
        (l₁ := 0) (t₁ := l₁' + 1 + t₁) (l₂ := l₁' + 1) (t₂ := t₁) (by omega)
    | succ => rw [interRec]

private lemma interRec_succ_succ_pos {k t₁ t₂ l₁ l₂ : ℕ} (hk : 1 ≤ k) :
    interRec k t₁ t₂ (l₁ + 1) (l₂ + 1) =
      (if 1 ≤ t₂ then interRec k t₁ (t₂ - 1) l₁ (l₂ + 1) else 0) +
        (if 1 ≤ t₁ then interRec k (t₁ - 1) t₂ (l₁ + 1) l₂ else 0) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rw [interRec]

private lemma interRec_swap :
    ∀ (s k t₁ t₂ l₁ l₂ : ℕ), l₁ + l₂ = s → l₁ + t₁ = l₂ + t₂ →
      interRec k t₁ t₂ l₁ l₂ = interRec k t₂ t₁ l₂ l₁
  | _, k, t₁, t₂, 0, 0, _, hbal => by rw [show t₁ = t₂ by omega]
  | _, k, t₁, t₂, 0, l₂ + 1, _, hbal => by rw [interRec_zero_left, interRec_zero_right (by omega)]
  | _, k, t₁, t₂, l₁ + 1, 0, _, hbal => by rw [interRec_zero_right (by omega), interRec_zero_left]
  | _, 0, t₁, t₂, l₁ + 1, l₂ + 1, _, hbal => by
    rw [interRec_k_zero hbal, interRec_k_zero hbal.symm]; exact sum_Icc_choose_symm hbal
  | _, k + 1, t₁, t₂, l₁ + 1, l₂ + 1, _, hbal => by
    rw [interRec_succ_succ_pos (by omega), interRec_succ_succ_pos (by omega), Nat.add_comm]
    congr 1 <;> split_ifs <;> first | exact interRec_swap _ (k + 1) _ _ _ _ rfl (by omega) | rfl
termination_by s => s

private lemma interRec_eq_zero_of_lt :
    ∀ (s k t₁ t₂ l₁ l₂ : ℕ), t₁ + t₂ = s → l₁ + t₁ = l₂ + t₂ → t₂ < l₁ → 1 ≤ l₂ →
      interRec k t₁ t₂ l₁ l₂ = 0
  | _, k, t₁, t₂, l₁, l₂, _, hbal, hlt, hl₂ => by
    obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l₁ ≠ 0)
    obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l₂ ≠ 0)
    cases k with
    | zero =>
      rw [interRec_k_zero hbal]; exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; omega
    | succ =>
      rw [interRec_succ_succ_pos (by omega), Nat.add_eq_zero_iff]; constructor <;> split_ifs <;>
        first | exact interRec_eq_zero_of_lt _ _ _ _ _ _ rfl (by omega) (by omega) (by omega)
              | rfl
termination_by s => s

private lemma sum_range_choose_pascal (N : ℕ) : ∀ t : ℕ,
    ∑ i ∈ Finset.range (t + 1), (N + 1).choose i =
      ∑ i ∈ Finset.range (t + 1), N.choose i + ∑ i ∈ Finset.range t, N.choose i
  | 0 => by simp
  | t' + 1 => by
    rw [Finset.sum_range_succ' (f := fun i ↦ (N + 1).choose i),
      Finset.sum_range_succ' (f := fun i ↦ N.choose i)]
    simp_rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Finset.sum_add_distrib,
      Nat.choose_zero_right]; omega

private lemma interRec_ab_eq_zero_left (k t₁ t₂ l₂ : ℕ) (hbal : t₁ = l₂ + t₂) :
    interRec (k + 1) t₁ t₂ 0 l₂ = interRec k t₁ t₂ 0 l₂ +
      if 1 ≤ t₁ ∧ 1 ≤ t₂ then interRec (k + 1) (t₁ - 1) (t₂ - 1) 0 l₂ else 0 := by
  rw [interRec_zero_left, interRec_zero_left]; cases t₂ with
  | zero => simp
  | succ t₂' =>
    simp only [show 1 ≤ t₁ ∧ 1 ≤ t₂' + 1 by omega, interRec_zero_left, Nat.add_sub_cancel]
    rw [show k + 1 + l₂ + (t₂' + 1) = k + l₂ + (t₂' + 1) + 1 by omega,
      show k + 1 + l₂ + t₂' = k + l₂ + (t₂' + 1) by omega]
    exact sum_range_choose_pascal (k + l₂ + (t₂' + 1)) (t₂' + 1)

private lemma interRec_ab_eq :
    ∀ (s k t₁ t₂ l₁ l₂ : ℕ), l₁ + l₂ = s → l₁ + t₁ = l₂ + t₂ →
      interRec (k + 1) t₁ t₂ l₁ l₂ = interRec k t₁ t₂ l₁ l₂ +
        if 1 ≤ t₁ ∧ 1 ≤ t₂ then interRec (k + 1) (t₁ - 1) (t₂ - 1) l₁ l₂ else 0
  | _, k, t₁, t₂, 0, l₂, _, hbal => interRec_ab_eq_zero_left k t₁ t₂ l₂ (by omega)
  | _, k, t₁, t₂, l₁ + 1, 0, _, hbal => by
    rw [interRec_swap _ (k + 1) t₁ t₂ _ 0 rfl hbal, interRec_swap _ k t₁ t₂ _ 0 rfl hbal,
      interRec_ab_eq_zero_left k t₂ t₁ _ (by omega)]
    congr 1; split_ifs <;> first
      | exact interRec_swap _ (k + 1) (t₂ - 1) (t₁ - 1) 0 (l₁ + 1) rfl (by omega) | rfl | tauto
  | _, k, 0, t₂, l₁ + 1, l₂ + 1, _, hbal => by
    simp [interRec_eq_zero_of_lt _ _ 0 t₂ _ _ rfl hbal (by omega) (by omega)]
  | _, k, t₁ + 1, 0, l₁ + 1, l₂ + 1, _, hbal => by
    rw [interRec_swap _ (k + 1) _ 0 _ _ rfl hbal, interRec_swap _ k _ 0 _ _ rfl hbal]
    simp [interRec_eq_zero_of_lt _ _ 0 _ _ _ rfl hbal.symm (by omega) (by omega)]
  | _, k, t₁' + 1, t₂' + 1, l₁ + 1, l₂ + 1, _, hbal => by
    have h1 := interRec_ab_eq (l₁ + l₂ + 1) k (t₁' + 1) t₂' l₁ (l₂ + 1) rfl (by omega)
    have h2 := interRec_ab_eq (l₁ + 1 + l₂) k t₁' (t₂' + 1) (l₁ + 1) l₂ rfl (by omega)
    rw [interRec_succ_succ_pos (k := k + 1) (l₁ := l₁) (l₂ := l₂) (by omega)]
    simp only [Nat.succ_le_succ, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel, true_and, and_true,
      and_self] at h1 h2 ⊢
    rw [h1, h2, interRec_succ_succ_pos (k := k + 1) (l₁ := l₁) (l₂ := l₂) (by omega)]
    cases k with
    | zero =>
      rw [interRec_k_zero hbal, interRec_k_zero (by omega), interRec_k_zero (by omega)]
      have hpas := sum_Icc_choose_pascal l₁ t₂' (l₁ + 1 + t₁')
      simp_rw [show l₁ + (t₁' + 1) = l₁ + 1 + t₁' by omega,
        show l₁ + 1 + (t₁' + 1) = l₁ + 1 + t₁' + 1 by omega] at *; omega
    | succ k' =>
      rw [interRec_succ_succ_pos (k := k' + 1) (l₁ := l₁) (l₂ := l₂) (by omega)]
      simp only [Nat.succ_le_succ, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]; omega
termination_by s => s

private lemma interRec_mono_drop_zero_left :
    ∀ (l₂ k t₁ t₂ : ℕ), t₁ = l₂ + t₂ →
      interRec k t₁ t₂ 1 (l₂ + 1) ≤ interRec (k + 1) t₁ t₂ 0 l₂
  | l₂, 0, t₁, t₂, hbal => by
    rw [interRec_k_zero (by omega), interRec_zero_left]
    exact (Finset.sum_le_sum_of_subset (f := fun j ↦ (1 + t₁).choose j) fun j hj ↦
      Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega)).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ by congr 1; omega)
  | 0, k + 1, t₁, t₂, hbal => by
    obtain rfl : t₁ = t₂ := by omega
    rw [interRec_succ_succ_pos (by omega), interRec_zero_left]; cases t₁ with
    | zero => simp [interRec_zero_left]
    | succ t' =>
      simp only [Nat.succ_le_succ, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel,
        interRec_zero_left, interRec_zero_right (by omega : 1 + t' = t' + 1),
        show k + 1 + (0 + 1) + t' = k + 1 + (t' + 1) by omega,
        show k + 1 + 1 + 0 + (t' + 1) = k + 1 + (t' + 1) + 1 by omega, sum_range_choose_pascal]
      have := Finset.sum_le_sum_of_subset (f := fun i ↦ (k + 1 + (t' + 1)).choose i)
        (Finset.range_mono (by omega : t' + 1 ≤ t' + 1 + 1)); omega
  | l₂ + 1, k + 1, t₁, t₂, hbal => by
    rw [interRec_succ_succ_pos (by omega), interRec_zero_left]
    have hih := interRec_mono_drop_zero_left l₂ (k + 1) (t₁ - 1) t₂ (by omega)
    rw [interRec_zero_left] at hih; cases t₂ with
    | zero =>
      simp only [show ¬ (1 : ℕ) ≤ 0 by omega, ↓reduceIte, show 1 ≤ t₁ by omega, zero_add,
        interRec_zero_left, show k + 1 + 1 + (l₂ + 1) + 0 = (k + 1 + 1 + l₂ + 0) + 1 by omega]
      exact hih.trans (Finset.sum_le_sum fun i _ ↦ Nat.choose_le_succ _ i)
    | succ t₂' =>
      simp only [Nat.succ_le_succ, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel,
        show 1 ≤ t₁ by omega, interRec_zero_left,
        show k + 1 + (l₂ + 1 + 1) + t₂' = k + 1 + (l₂ + 1) + (t₂' + 1) by omega,
        show k + 1 + 1 + (l₂ + 1) + (t₂' + 1) = k + 1 + (l₂ + 1) + (t₂' + 1) + 1 by omega,
        sum_range_choose_pascal]
      rw [show k + 1 + 1 + l₂ + (t₂' + 1) = k + 1 + (l₂ + 1) + (t₂' + 1) by omega] at hih
      change _ + interRec (k + 1) (t₁ - 1) (t₂' + 1) 1 (l₂ + 1) ≤ _; omega

private lemma interRec_mono_drop :
    ∀ (s k t₁ t₂ l₁ l₂ : ℕ), l₁ + l₂ = s → l₁ + t₁ = l₂ + t₂ →
      interRec k t₁ t₂ (l₁ + 1) (l₂ + 1) ≤ interRec (k + 1) t₁ t₂ l₁ l₂
  | _, k, t₁, t₂, 0, l₂, _, hbal => interRec_mono_drop_zero_left l₂ k t₁ t₂ (by omega)
  | _, k, t₁, t₂, l₁ + 1, 0, _, hbal => by
    rw [interRec_swap _ k t₁ t₂ _ 1 rfl (by omega), interRec_swap _ (k + 1) t₁ t₂ _ 0 rfl hbal]
    exact interRec_mono_drop_zero_left (l₁ + 1) k t₂ t₁ (by omega)
  | _, 0, 0, t₂, l₁ + 1, l₂ + 1, _, hbal | _, 0, t₁, 0, l₁ + 1, l₂ + 1, _, hbal => by
    rw [interRec_k_zero (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact Nat.zero_le _
  | _, 0, t₁' + 1, t₂' + 1, l₁ + 1, l₂ + 1, _, hbal => by
    rw [interRec_k_zero (by omega), interRec_succ_succ_pos (by omega),
      show l₁ + 2 + (t₁' + 1) = l₁ + 1 + (t₁' + 1) + 1 by omega]
    simp only [Nat.succ_le_succ, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := interRec_mono_drop (l₁ + l₂ + 1) 0 (t₁' + 1) t₂' l₁ (l₂ + 1) rfl (by omega)
    have h2 := interRec_mono_drop (l₁ + 1 + l₂) 0 t₁' (t₂' + 1) (l₁ + 1) l₂ rfl (by omega)
    rw [interRec_k_zero (by omega)] at h1 h2
    have hpas := sum_Icc_choose_pascal (l₁ + 1) t₂' (l₁ + 1 + (t₁' + 1))
    rw [show l₁ + 1 + 1 + t₁' = l₁ + 1 + (t₁' + 1) by omega] at h2; omega
  | _, k + 1, t₁, t₂, l₁ + 1, l₂ + 1, _, hbal => by
    rw [interRec_succ_succ_pos (k := k + 1) (l₁ := l₁ + 1) (l₂ := l₂ + 1) (by omega),
      interRec_succ_succ_pos (k := k + 2) (l₁ := l₁) (l₂ := l₂) (by omega)]
    refine Nat.add_le_add ?_ ?_ <;> split_ifs <;>
      first | exact interRec_mono_drop _ (k + 1) _ _ _ _ rfl (by omega) | exact le_rfl
termination_by s => s

private lemma eq_replicate_of_lcsLength_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {a b : α} {u' v' : List α}
    (hlcs : lcsLength (a :: u') (b :: v') = 0) :
    a ≠ b ∧ a :: u' = replicate (a :: u').length a ∧ b :: v' = replicate (b :: v').length b := by
  have hne : a ≠ b := by rintro rfl; simp [lcsLength_cons_cons] at hlcs
  obtain ⟨b', _, hcov⟩ := exists_ne_of_card_eq_two hα a
  obtain rfl : b = b' := (hcov b).resolve_left hne.symm
  have hnot : ∀ x : α, [x] <+ a :: u' → [x] <+ b :: v' → False := fun _ h₁ h₂ ↦ by
    have := length_le_lcsLength_of_sublist h₁ h₂; simp [hlcs] at this
  exact ⟨hne,
    eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ (hcov x).resolve_right fun hb ↦ hnot x
      (singleton_sublist.mpr hx) (singleton_sublist.mpr (hb ▸ mem_cons_self))⟩,
    eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ (hcov x).resolve_left fun ha ↦ hnot x
      (singleton_sublist.mpr (ha ▸ mem_cons_self)) (singleton_sublist.mpr hx)⟩⟩

private lemma lcsLength_cons_left_le_succ {α : Type*} [DecidableEq α]
    (a : α) (u v : List α) : lcsLength (a :: u) v ≤ lcsLength u v + 1 := by
  obtain ⟨w, hwu, hwv, hwlen⟩ := exists_sublist_length_eq_lcsLength (a :: u) v; rw [← hwlen]
  rcases sublist_cons_iff.mp hwu with hwu' | ⟨_, rfl, hwu'⟩
  · exact (length_le_lcsLength_of_sublist hwu' hwv).trans (Nat.le_succ _)
  · have := length_le_lcsLength_of_sublist hwu' ((sublist_cons_self a _).trans hwv)
    simp only [length_cons]; omega

private lemma card_sliceHead_inter {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (u' v' : List α) (t₁ t₂ : ℕ) {c₁ c₂ : α} (hcov : ∀ c : α, c = c₁ ∨ c = c₂)
    {T₁ T₂ : Finset (List α)}
    (h₁ : ∀ z', c₁ :: z' ∈ insertionBall (a :: u') t₁ ∩ insertionBall (b :: v') t₂ → z' ∈ T₁)
    (h₂ : ∀ z', c₂ :: z' ∈ insertionBall (a :: u') t₁ ∩ insertionBall (b :: v') t₂ → z' ∈ T₂) :
    (insertionBall (a :: u') t₁ ∩ insertionBall (b :: v') t₂).card ≤ T₁.card + T₂.card := by
  classical
  let S := insertionBall (a :: u') t₁ ∩ insertionBall (b :: v') t₂
  let P (c : α) := S.filter fun z ↦ z.head? = some c
  have hnn : ∀ z ∈ S, z ≠ [] := fun _ hz hnil ↦ by
    have hm := (Finset.mem_inter.mp hz).1; rw [mem_insertionBall_iff, hnil] at hm; simp at hm
  have hpart : S = P c₁ ∪ P c₂ := by
    ext z; simp only [Finset.mem_union, Finset.mem_filter, P]
    refine ⟨fun hz ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases exists_cons_of_ne_nil (hnn z hz) with ⟨c, z', rfl⟩
    rcases hcov c with rfl | rfl <;> [exact Or.inl ⟨hz, rfl⟩; exact Or.inr ⟨hz, rfl⟩]
  have hcard (c : α) (T : Finset (List α)) (hT : ∀ z', c :: z' ∈ S → z' ∈ T) :
      (P c).card ≤ T.card := (Finset.card_le_card (t := T.image (c :: ·)) fun z hz ↦ by
    rw [Finset.mem_filter] at hz; rcases exists_cons_of_ne_nil (hnn z hz.1) with ⟨d, z', rfl⟩
    obtain rfl : d = c := Option.some.inj (by simpa using hz.2)
    exact Finset.mem_image.mpr ⟨z', hT z' hz.1, rfl⟩).trans Finset.card_image_le
  exact (Finset.card_le_card hpart.le).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (hcard c₁ T₁ h₁) (hcard c₂ T₂ h₂)))

private lemma mem_insertionBall_tail_of_eq {α : Type*} [Fintype α] [DecidableEq α]
    {a : α} {x z' : List α} {t : ℕ} (hz : a :: z' ∈ insertionBall (a :: x) t) :
    z' ∈ insertionBall x t := ((mem_insertionBall_cons.mp hz).resolve_right fun h ↦ h.1 rfl).2

private lemma mem_insertionBall_tail_of_ne {α : Type*} [Fintype α] [DecidableEq α]
    {a c : α} {x z' : List α} {t : ℕ} (hca : c ≠ a) (hz : c :: z' ∈ insertionBall (a :: x) t) :
    1 ≤ t ∧ z' ∈ insertionBall (a :: x) (t - 1) :=
  ((mem_insertionBall_cons.mp hz).resolve_left fun h ↦ hca h.1).2

private lemma interRec_cons_left_le {α : Type*} [DecidableEq α] (a : α) (u' v : List α)
    {k' t₁ t₂ : ℕ} (hk : lcsLength (a :: u') v = k' + 1)
    (hbal : u'.length + t₁ = v.length + t₂) (hu : k' + 1 ≤ u'.length) (hv : k' + 1 ≤ v.length) :
    interRec (lcsLength u' v) t₁ t₂ (u'.length - lcsLength u' v) (v.length - lcsLength u' v) ≤
      interRec (k' + 1) t₁ t₂ (u'.length - (k' + 1)) (v.length - (k' + 1)) := by
  have h1 := (lcsLength_le_lcsLength_cons_left a u' v).trans (by rw [hk])
  have h2 := lcsLength_cons_left_le_succ a u' v
  rcases Nat.eq_or_lt_of_le h1 with heq | _; · rw [heq]
  have hkq : lcsLength u' v = k' := by omega
  rw [hkq, show u'.length - k' = u'.length - (k' + 1) + 1 by omega,
    show v.length - k' = v.length - (k' + 1) + 1 by omega]
  exact interRec_mono_drop _ k' t₁ t₂ _ _ rfl (by omega)

private lemma interRec_cons_right_le {α : Type*} [DecidableEq α] (u : List α) (b : α)
    (v' : List α) {k' t₁ t₂ : ℕ} (hk : lcsLength u (b :: v') = k' + 1)
    (hbal : u.length + t₁ = v'.length + t₂) (hu : k' + 1 ≤ u.length) (hv : k' + 1 ≤ v'.length) :
    interRec (lcsLength u v') t₁ t₂ (u.length - lcsLength u v') (v'.length - lcsLength u v') ≤
      interRec (k' + 1) t₁ t₂ (u.length - (k' + 1)) (v'.length - (k' + 1)) := by
  have hk_u := lcsLength_le_length_left u v'; have hk_v := lcsLength_le_length_right u v'
  rw [interRec_swap _ _ t₁ t₂ _ _ rfl (by omega),
    interRec_swap _ (k' + 1) t₁ t₂ _ _ rfl (by omega), lcsLength_comm u v']
  exact interRec_cons_left_le b v' u (by rw [lcsLength_comm, hk]) hbal.symm hv hu

private lemma card_inter_insertionBall_le_interRec {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) (u v : List α) (t₁ t₂ : ℕ) (hbal : u.length + t₁ = v.length + t₂) :
    (insertionBall u t₁ ∩ insertionBall v t₂).card ≤
      interRec (lcsLength u v) t₁ t₂ (u.length - lcsLength u v) (v.length - lcsLength u v) := by
  suffices h : ∀ (N : ℕ) (u v : List α) (t₁ t₂ : ℕ), u.length + v.length + t₁ + t₂ ≤ N →
      u.length + t₁ = v.length + t₂ → (insertionBall u t₁ ∩ insertionBall v t₂).card ≤
        interRec (lcsLength u v) t₁ t₂ (u.length - lcsLength u v) (v.length - lcsLength u v) from
    h _ u v t₁ t₂ le_rfl hbal
  intro N; induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro u v t₁ t₂ hN hbal; let k := lcsLength u v
    have hk_u := lcsLength_le_length_left u v; have hk_v := lcsLength_le_length_right u v
    by_cases hl₁ : u.length - k = 0
    · refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
      rw [card_insertionBall_bool hα v t₂, hl₁, interRec_zero_left]
      exact (Finset.sum_congr rfl fun _ _ ↦ by congr 1; omega).le
    · by_cases hl₂ : v.length - k = 0
      · refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
        rw [card_insertionBall_bool hα u t₁, hl₂, interRec_zero_right (by omega)]
        exact (Finset.sum_congr rfl fun _ _ ↦ by congr 1; omega).le
      · have hlu_pos : k + 1 ≤ u.length := by omega
        have hlv_pos : k + 1 ≤ v.length := by omega
        dsimp only [k] at hlu_pos hlv_pos
        rcases u with _ | ⟨a, u'⟩; · simp at hlu_pos
        rcases v with _ | ⟨b, v'⟩; · simp at hlv_pos
        by_cases hk0 : lcsLength (a :: u') (b :: v') = 0
        · obtain ⟨hab, hu_rep, hv_rep⟩ := eq_replicate_of_lcsLength_eq_zero hα hk0
          have hc := card_inter_insertionBall_replicate hα hab
            (a := a) (b := b) (l₁ := (a :: u').length) (l₂ := (b :: v').length) hbal
          rw [← hu_rep, ← hv_rep] at hc
          rw [hc, hk0, Nat.sub_zero, Nat.sub_zero, interRec_k_zero hbal]
        · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          rw [hk', Nat.succ_eq_add_one] at hlu_pos hlv_pos
          by_cases hab : a = b
          · subst hab; obtain ⟨d, had, hcov⟩ := exists_ne_of_card_eq_two hα a
            simp only [length_cons] at hN hbal hlu_pos hlv_pos
            let T₂ := if 1 ≤ t₁ ∧ 1 ≤ t₂ then
              insertionBall (a :: u') (t₁ - 1) ∩ insertionBall (a :: v') (t₂ - 1) else ∅
            have hS := card_sliceHead_inter u' v' t₁ t₂ hcov
              (T₁ := insertionBall u' t₁ ∩ insertionBall v' t₂) (T₂ := T₂)
              (fun _ hz ↦ Finset.mem_inter.mpr ⟨mem_insertionBall_tail_of_eq
                (Finset.mem_inter.mp hz).1, mem_insertionBall_tail_of_eq
                (Finset.mem_inter.mp hz).2⟩)
              (fun _ hz ↦ by
                have h₁ := mem_insertionBall_tail_of_ne had.symm (Finset.mem_inter.mp hz).1
                have h₂ := mem_insertionBall_tail_of_ne had.symm (Finset.mem_inter.mp hz).2
                simp [T₂, h₁.1, h₂.1, h₁.2, h₂.2])
            have hk_eq : lcsLength u' v' = k' := by simp [lcsLength_cons_cons] at hk'; omega
            conv_rhs => rw [hk']
            refine hS.trans ((Nat.add_le_add ?_ ?_).trans ((interRec_ab_eq _ k' t₁ t₂ _ _ rfl
              (by simp only [length_cons]; omega)).ge))
            · simpa [hk_eq] using ih _ (by omega) u' v' t₁ t₂ le_rfl (by omega)
            · dsimp [T₂]; split_ifs
              · simpa [hk'] using ih _ (by simp only [length_cons]; omega)
                  (a :: u') (a :: v') (t₁ - 1) (t₂ - 1) le_rfl (by simp only [length_cons]; omega)
              · simp
          · obtain ⟨b', hab', hcov⟩ := exists_ne_of_card_eq_two hα a
            obtain rfl : b = b' := (hcov b).resolve_left (Ne.symm hab)
            simp only [length_cons] at hN hbal hlu_pos hlv_pos
            let T₁ := if 1 ≤ t₂ then insertionBall u' t₁ ∩ insertionBall (b :: v') (t₂ - 1) else ∅
            let T₂ := if 1 ≤ t₁ then insertionBall (a :: u') (t₁ - 1) ∩ insertionBall v' t₂ else ∅
            have hS := card_sliceHead_inter u' v' t₁ t₂ hcov (T₁ := T₁) (T₂ := T₂)
              (fun _ hz ↦ by
                have p₂ := mem_insertionBall_tail_of_ne hab' (Finset.mem_inter.mp hz).2
                simp [T₁, p₂.1, mem_insertionBall_tail_of_eq (Finset.mem_inter.mp hz).1, p₂.2])
              (fun _ hz ↦ by
                have p₁ := mem_insertionBall_tail_of_ne hab'.symm (Finset.mem_inter.mp hz).1
                simp [T₂, p₁.1, p₁.2, mem_insertionBall_tail_of_eq (Finset.mem_inter.mp hz).2])
            have hu1 : (a :: u').length - (k' + 1) = u'.length - (k' + 1) + 1 := by simp; omega
            have hv1 : (b :: v').length - (k' + 1) = v'.length - (k' + 1) + 1 := by simp; omega
            conv_rhs => rw [hk', hu1, hv1, interRec_succ_succ_pos (by omega), ← hu1, ← hv1]
            refine hS.trans (Nat.add_le_add ?_ ?_)
            · dsimp [T₁]; split_ifs
              · refine (ih _ ?_ u' (b :: v') t₁ (t₂ - 1) le_rfl ?_).trans (interRec_cons_left_le
                  a u' (b :: v') hk' ?_ (by omega) ?_) <;> (simp only [length_cons]; omega)
              · simp
            · dsimp [T₂]; split_ifs
              · refine (ih _ ?_ (a :: u') v' (t₁ - 1) t₂ le_rfl ?_).trans (interRec_cons_right_le
                  (a :: u') b v' hk' ?_ ?_ (by omega)) <;> (simp only [length_cons]; omega)
              · simp

private lemma lcsLength_replicate_append {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (l₁ l₂ : ℕ) (w : List α) :
    lcsLength (replicate l₁ a ++ w) (replicate l₂ b ++ w) = w.length := by
  refine le_antisymm ?_
    (length_le_lcsLength_of_sublist (sublist_append_right _ _) (sublist_append_right _ _))
  obtain ⟨_, hsx, hsy, hslen⟩ :=
    exists_sublist_length_eq_lcsLength (replicate l₁ a ++ w) (replicate l₂ b ++ w)
  rw [← hslen]
  rcases sublist_append_iff.mp hsx with ⟨s₁, _, rfl, hs₁, hs₂⟩
  rcases sublist_append_iff.mp hsy with ⟨t₁, _, heq, ht₁, ht₂⟩
  cases s₁ with
  | nil => simpa using hs₂.length_le
  | cons => cases t₁ with
    | nil => rw [nil_append] at heq; simpa [heq] using ht₂.length_le
    | cons => exact absurd ((eq_of_mem_replicate (hs₁.subset mem_cons_self)).symm.trans
        ((cons.inj heq).1.trans (eq_of_mem_replicate (ht₁.subset mem_cons_self)))) hab

private lemma card_inter_insertionBall_replicate_zero {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {b : α} {l t₁ t₂ : ℕ} {w : List α} (hbal : t₁ = l + t₂) :
    (insertionBall w t₁ ∩ insertionBall (replicate l b ++ w) t₂).card =
      ∑ i ∈ Finset.range (t₂ + 1), (w.length + l + t₂).choose i := by
  have hsub : insertionBall (replicate l b ++ w) t₂ ⊆ insertionBall w t₁ := fun z hz ↦ by
    rw [mem_insertionBall_iff] at hz ⊢
    exact ⟨by simp at hz ⊢; omega, (sublist_append_right _ _).trans hz.2⟩
  rw [Finset.inter_eq_right.mpr hsub, card_insertionBall_bool hα, length_append,
    length_replicate, Nat.add_comm l w.length]

private lemma mem_insertionBall_rep_tail {α : Type*} [Fintype α] [DecidableEq α]
    {a c : α} {l t : ℕ} {w z' : List α} :
    c :: z' ∈ insertionBall (replicate (l + 1) a ++ w) t ↔
      (c = a ∧ z' ∈ insertionBall (replicate l a ++ w) t) ∨
      (c ≠ a ∧ 1 ≤ t ∧ z' ∈ insertionBall (replicate (l + 1) a ++ w) (t - 1)) := by
  rw [replicate_succ, cons_append, mem_insertionBall_cons, ← cons_append, ← replicate_succ]

private lemma card_inter_insertionBall_witness {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {a b : α} (hab : a ≠ b) (w : List α) :
    ∀ (s l₁ l₂ t₁ t₂ : ℕ), l₁ + l₂ ≤ s → l₁ + t₁ = l₂ + t₂ →
      (insertionBall (replicate l₁ a ++ w) t₁ ∩ insertionBall (replicate l₂ b ++ w) t₂).card =
        interRec w.length t₁ t₂ l₁ l₂ := by
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro l₁ l₂ t₁ t₂ hs hbal; cases l₁ with
    | zero => simp only [replicate_zero, nil_append]
              rw [card_inter_insertionBall_replicate_zero hα (by omega), interRec_zero_left]
    | succ l₁' => cases l₂ with
      | zero => simp only [replicate_zero, nil_append]
                rw [Finset.inter_comm, card_inter_insertionBall_replicate_zero hα (by omega),
                  interRec_zero_right (by omega)]
      | succ l₂' => cases hw : w.length with
        | zero => rw [length_eq_zero_iff.mp hw]; simp only [append_nil]
                  rw [card_inter_insertionBall_replicate hα hab hbal, interRec_k_zero hbal]
        | succ k' =>
          obtain ⟨b', hab', hcov⟩ := exists_ne_of_card_eq_two hα a
          obtain rfl : b = b' := (hcov b).resolve_left hab.symm
          let A := (if 1 ≤ t₂ then insertionBall (replicate l₁' a ++ w) t₁ ∩
            insertionBall (replicate (l₂' + 1) b ++ w) (t₂ - 1) else ∅).image (a :: ·)
          let B := (if 1 ≤ t₁ then insertionBall (replicate (l₁' + 1) a ++ w) (t₁ - 1) ∩
            insertionBall (replicate l₂' b ++ w) t₂ else ∅).image (b :: ·)
          have hpart : insertionBall (replicate (l₁' + 1) a ++ w) t₁ ∩
              insertionBall (replicate (l₂' + 1) b ++ w) t₂ = A ∪ B := by
            ext z; rcases z with _ | ⟨c, z'⟩
            · simp [A, B, mem_insertionBall_iff]
            · rw [Finset.mem_union, Finset.mem_inter, mem_insertionBall_rep_tail,
                mem_insertionBall_rep_tail]
              rcases hcov c with rfl | rfl <;>
                (simp [A, B, hab', hab'.symm]; split_ifs with ht <;> simp [ht])
          have hdisj := (Finset.disjoint_left (s := A) (t := B)).mpr fun _ hzA hzB ↦ by
            dsimp only [A, B] at hzA hzB; rcases Finset.mem_image.mp hzA with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hzB with ⟨_, _, hc⟩; exact hab' (cons.inj hc).1.symm
          rw [hpart, Finset.card_union_of_disjoint hdisj, interRec_succ_succ_pos (by omega)]
          congr 1 <;> (dsimp [A, B]; split_ifs)
          · rw [Finset.card_image_of_injective _ cons_injective]
            simpa [hw] using ih _ (by omega) l₁' (l₂' + 1) t₁ (t₂ - 1) le_rfl (by omega)
          · rfl
          · rw [Finset.card_image_of_injective _ cons_injective]
            simpa [hw] using ih _ (by omega) (l₁' + 1) l₂' (t₁ - 1) t₂ le_rfl (by omega)
          · rfl

private lemma insertionBallInterDistMax_eq_interRec {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {n t l : ℕ} (hln : l ≤ n) :
    insertionBallInterDistMax α n t l = interRec (n - l) t t l l := by
  refine le_antisymm ?_ ?_
  · rw [insertionBallInterDistMax_def]; refine Finset.sup_le fun p hp ↦ ?_
    rw [Finset.mem_filter, Finset.mem_product, mem_wordsOfLength, mem_wordsOfLength] at hp
    rcases hp with ⟨⟨hx, hy⟩, hl⟩
    have hle := card_inter_insertionBall_le_interRec hα p.1 p.2 t t (by omega)
    have hk_le : lcsLength p.1 p.2 ≤ n - l := by
      rw [levenshteinWordDist_def, hx, hy, max_self] at hl
      have := lcsLength_le_length_left p.1 p.2; omega
    have hstep : ∀ d k : ℕ, k + d = n - l →
        interRec k t t (n - k) (n - k) ≤ interRec (n - l) t t l l := fun d ↦ by
      induction d with
      | zero => intro k _; obtain rfl : k = n - l := by omega
                simp [show n - (n - l) = l by omega]
      | succ d ih =>
        intro k _; have hd := interRec_mono_drop _ k t t (n - (k + 1)) (n - (k + 1)) rfl rfl
        rw [show n - (k + 1) + 1 = n - k by omega] at hd; exact hd.trans (ih (k + 1) (by omega))
    rw [hx, hy] at hle; exact hle.trans (hstep (n - l - lcsLength p.1 p.2) _ (by omega))
  · obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
    let w := altWord a b (n - l)
    have hx : (replicate l a ++ w).length = n := by simp [w]; omega
    have hy : (replicate l b ++ w).length = n := by simp [w]; omega
    have hdist : l ≤ levenshteinWordDist (replicate l a ++ w) (replicate l b ++ w) := by
      rw [levenshteinWordDist_def, hx, hy, max_self, lcsLength_replicate_append hab l l w]
      simp only [w, length_altWord]; omega
    have heq := card_inter_insertionBall_witness hα hab w (l + l) l l t t le_rfl rfl
    simpa [w, length_altWord] using
      heq.symm.le.trans (card_inter_insertionBall_le_insertionBallInterDistMax hx hy hdist t)

private lemma neg_one_pow_sub {a b : ℕ} (h : b ≤ a) :
    (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by
  conv_rhs => rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp

private def comNIntTerm (n t j i : ℕ) : ℤ :=
  (((2 * j).choose j * (t + j - i).choose (2 * j) * (n + t).choose i : ℕ) : ℤ) *
    (-1 : ℤ) ^ (t + j - i)

private def comNInt (n t l : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc l t, ∑ i ∈ Finset.range (t - j + 1), comNIntTerm n t j i

private lemma comNInt_pascal (n t l : ℕ) :
    comNInt (n + 1) (t + 1) l = comNInt n (t + 1) l + comNInt (n + 1) t l := by
  let g (j i : ℕ) : ℤ := if 1 ≤ i then (((2 * j).choose j * (t + 1 + j - i).choose (2 * j) *
    (n + (t + 1)).choose (i - 1) : ℕ) : ℤ) * (-1 : ℤ) ^ (t + 1 + j - i) else 0
  have hterm (j i : ℕ) : comNIntTerm (n + 1) (t + 1) j i = comNIntTerm n (t + 1) j i + g j i := by
    cases i with
    | zero => simp [comNIntTerm, g]
    | succ => simp only [comNIntTerm, g, Nat.succ_le_succ, Nat.zero_le, ↓reduceIte,
        Nat.add_sub_cancel, show n + 1 + (t + 1) = n + (t + 1) + 1 by omega,
        Nat.choose_succ_succ]; push_cast; ring
  simp only [comNInt, hterm, Finset.sum_add_distrib]; congr 1
  by_cases hlt : l ≤ t + 1
  · rw [Finset.sum_Icc_succ_top hlt, show ∑ i ∈ Finset.range (t + 1 - (t + 1) + 1),
      g (t + 1) i = 0 from by simp [g], add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
    rw [show t + 1 - j + 1 = (t - j + 1) + 1 by omega, Finset.sum_range_succ']
    simp only [g, show ¬ (1 : ℕ) ≤ 0 by omega, ↓reduceIte, add_zero, Nat.succ_le_succ,
      Nat.zero_le, Nat.add_sub_cancel, comNIntTerm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show t + 1 + j - (i + 1) = t + j - i by omega, show n + (t + 1) = (n + 1) + t by omega]
  · simp [Finset.Icc_eq_empty (by omega : ¬ l ≤ t + 1), Finset.Icc_eq_empty (by omega : ¬ l ≤ t)]

private lemma comNInt_diag (n l : ℕ) : comNInt n l l = (((2 * l).choose l : ℕ) : ℤ) := by
  simp [comNInt, comNIntTerm, two_mul]

private lemma comNInt_j_eq_zero {l d : ℕ} (hd : 1 ≤ d) :
    ∑ i ∈ Finset.range (d + 1), comNIntTerm l (l + d) l i = 0 := by
  have hterm : ∀ i ∈ Finset.range (d + 1), comNIntTerm l (l + d) l i =
      (((2 * l).choose l * (2 * l + d).choose d : ℕ) : ℤ) * (-1 : ℤ) ^ d *
        ((-1 : ℤ) ^ i * (d.choose i : ℤ)) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hmul := Nat.choose_mul (n := 2 * l + d) (k := d) (s := i) (by omega)
    have hsym : (2 * l + d - i).choose (d - i) = (2 * l + d - i).choose (2 * l) := by
      rw [← Nat.choose_symm (by omega : 2 * l ≤ 2 * l + d - i),
        show 2 * l + d - i - 2 * l = d - i by omega]
    have hpow : (-1 : ℤ) ^ (l + d + l - i) = (-1 : ℤ) ^ d * (-1 : ℤ) ^ i := by
      rw [show l + d + l - i = 2 * l + (d - i) by omega, pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul, neg_one_pow_sub (by omega)]
    simp only [comNIntTerm, show l + d + l - i = 2 * l + d - i by omega,
      show l + (l + d) = 2 * l + d by omega, ← hsym]
    rw [mul_assoc, mul_comm ((2 * l + d - i).choose (d - i)), ← hmul]
    simp only [show 2 * l + d - i = l + d + l - i by omega, hpow]; push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Int.alternating_sum_range_choose_of_ne (by omega : d ≠ 0), mul_zero]

private lemma comNInt_n_eq_l : ∀ (d l : ℕ),
    comNInt l (l + d) l = ∑ i ∈ Finset.Icc l (l + d), (((2 * l + d).choose i : ℕ) : ℤ)
  | 0, l => by simp [comNInt_diag]
  | d + 1, l => by
    have hvan : comNInt l (l + (d + 1)) l = comNInt l (l + (d + 1)) (l + 1) := by
      unfold comNInt; rw [icc_eq_ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : l < l + (d + 1) + 1), ← icc_eq_ico]
      simpa [show l + (d + 1) - l = d + 1 by omega, Nat.add_assoc] using
        comNInt_j_eq_zero (l := l) (d := d + 1) (by omega)
    have hpas := comNInt_pascal l (l + d) (l + 1)
    rw [show l + d + 1 = l + (d + 1) by omega] at hpas
    have h1 := comNInt_n_eq_l d (l + 1); rw [show l + 1 + d = l + (d + 1) by omega] at h1
    have h2 : comNInt (l + 1) (l + d) (l + 1) =
        ∑ j ∈ Finset.Icc (l + 1) (l + d), (((2 * l + d + 1).choose j : ℕ) : ℤ) := by
      cases d with | zero => simp [comNInt] | succ d' =>
        simpa [show l + 1 + d' = l + (d' + 1) by omega,
          show 2 * (l + 1) + d' = 2 * l + (d' + 1) + 1 by omega] using comNInt_n_eq_l d' (l + 1)
    have hpasN :
        (∑ j ∈ Finset.Icc (l + 1) (l + d + 1), (((2 * l + d + 2).choose j : ℕ) : ℤ)) =
          ∑ j ∈ Finset.Icc l (l + d), (((2 * l + d + 1).choose j : ℕ) : ℤ) +
            ∑ j ∈ Finset.Icc (l + 1) (l + d + 1), (((2 * l + d + 1).choose j : ℕ) : ℤ) := by
      exact_mod_cast sum_Icc_choose_pascal l (l + d) (2 * l + d + 1)
    rw [hvan, show comNInt l (l + (d + 1)) (l + 1) = comNInt (l + 1) (l + (d + 1)) (l + 1) -
        comNInt (l + 1) (l + d) (l + 1) by omega, h1, h2, show 2 * (l + 1) + d = 2 * l + d + 2
        by omega, show l + (d + 1) = l + d + 1 by omega, hpasN,
      Finset.sum_Icc_succ_top (by omega : l + 1 ≤ l + d + 1),
      Finset.sum_Icc_succ_top (by omega : l ≤ l + d + 1),
      show 2 * l + (d + 1) = 2 * l + d + 1 by omega]; omega

private lemma interRec_diag :
    ∀ (s k l₁ l₂ : ℕ), l₁ + l₂ = s → interRec k l₂ l₁ l₁ l₂ = (l₁ + l₂).choose l₁
  | _, k, 0, l₂, _ => by simp [interRec_zero_left]
  | _, k, l₁ + 1, 0, _ => by rw [interRec_zero_right rfl]; simp
  | _, 0, l₁ + 1, l₂ + 1, _ => by rw [interRec_k_zero (by omega)]; simp [Finset.Icc_self]
  | _, k + 1, l₁ + 1, l₂ + 1, _ => by
    rw [interRec_succ_succ_pos (by omega)]
    have ih1 := interRec_diag (l₁ + l₂ + 1) (k + 1) l₁ (l₂ + 1) rfl
    have ih2 := interRec_diag (l₁ + 1 + l₂) (k + 1) (l₁ + 1) l₂ rfl
    simp only [Nat.succ_le_succ, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel] at ih1 ih2 ⊢
    rw [ih1, ih2, show l₁ + 1 + (l₂ + 1) = (l₁ + l₂ + 1) + 1 by omega, Nat.choose_succ_succ,
      show l₁ + (l₂ + 1) = l₁ + l₂ + 1 by omega, show l₁ + 1 + l₂ = l₁ + l₂ + 1 by omega,
      Nat.succ_eq_add_one]
termination_by s => s

private lemma interRec_eq_comNInt :
    ∀ (k d l : ℕ), (interRec k (l + d) (l + d) l l : ℤ) = comNInt (l + k) (l + d) l
  | 0, d, l => by
    rw [interRec_k_zero rfl, Nat.add_zero, comNInt_n_eq_l d l]
    push_cast; simp [two_mul, add_assoc]
  | k + 1, 0, l => by
    simp only [Nat.add_zero]; rw [interRec_diag (l + l) (k + 1) l l rfl, comNInt_diag, two_mul]
  | k + 1, d + 1, l => by
    have hrec := interRec_ab_eq (l + l) k (l + (d + 1)) (l + (d + 1)) l l rfl rfl
    simp only [show 1 ≤ l + (d + 1) by omega, and_self, ↓reduceIte,
      show l + (d + 1) - 1 = l + d by omega] at hrec
    rw [hrec, Nat.cast_add, interRec_eq_comNInt k (d + 1) l, interRec_eq_comNInt (k + 1) d l,
      show l + (k + 1) = (l + k) + 1 by omega, show l + (d + 1) = (l + d) + 1 by omega]
    exact (comNInt_pascal (l + k) (l + d) l).symm

/-- Exact binary maximum intersection cardinality at Levenshtein distance at least $l$: for any
binary alphabet ($|\alpha| = 2$) and $l \le n$, $l \le t$,
$$N(n, t, l)
  = \sum_{j = l}^{t} \sum_{i = 0}^{t - j} (-1)^{t + j - i}
    \binom{2 j}{j} \binom{t + j - i}{2 j} \binom{n + t}{i}.$$ -/
theorem insertionBallInterDistMax_eq {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {n t l : ℕ} (hln : l ≤ n) (hlt : l ≤ t) :
    (insertionBallInterDistMax α n t l : ℤ) =
      ∑ j ∈ Finset.Icc l t, ∑ i ∈ Finset.range (t - j + 1),
        (((2 * j).choose j * (t + j - i).choose (2 * j) * (n + t).choose i : ℕ) : ℤ) *
          (-1 : ℤ) ^ (t + j - i) := by
  rw [insertionBallInterDistMax_eq_interRec hα hln]
  simpa [comNInt, comNIntTerm, show l + (t - l) = t by omega,
    show l + (n - l) = n by omega] using interRec_eq_comNInt (n - l) (t - l) l

/-- For $1 \le n$, $1 \le t$, and $|\alpha| = 2$, the maximum intersection of radius-$t$ insertion
balls around distinct words of length $n$ equals
$$N^+(n, t) = 2 \sum_{i = 0}^{t - 1} \binom{n + t - 1}{i}.$$ -/
theorem insertionBallInterMax_eq_two_mul_card_insertionBall {α : Type*} [Fintype α]
    [DecidableEq α] (hα : Fintype.card α = 2) {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    insertionBallInterMax α n t = 2 * ∑ i ∈ Finset.range t, (n + t - 1).choose i := by
  rw [insertionBallInterMax_eq_insertionBallInterDistMax_one,
    insertionBallInterDistMax_eq_interRec hα hn]
  by_cases hn1 : n = 1
  · subst hn1; rw [Nat.sub_self, interRec_k_zero rfl]
    have h1 := Nat.sum_range_choose (t + 1)
    rw [Finset.sum_range_succ, Nat.choose_self, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < t + 1), Nat.zero_add,
      Nat.choose_zero_right, ← icc_eq_ico] at h1
    have h2 := Nat.sum_range_choose t; rw [Finset.sum_range_succ, Nat.choose_self] at h2
    simp only [show 1 + t - 1 = t by omega]
    rw [show 1 + t = t + 1 by omega, pow_succ] at *; omega
  · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - 1 ≠ 0)
    rw [hk', interRec_succ_succ_pos (by omega)]; simp only [ht, ↓reduceIte, interRec_zero_left]
    rw [interRec_zero_right (by omega), show k' + 1 + 1 + (t - 1) = n + t - 1 by omega,
      show t - 1 + 1 = t by omega]; omega

private lemma sum_range_choose_one_sub_neg_one (m t' : ℕ) :
    ∑ i ∈ Finset.range (t' + 1), ((m + 1).choose i : ℤ) * (1 - (-1 : ℤ) ^ (t' + 1 - i)) =
      2 * ∑ i ∈ Finset.range (t' + 1), (m.choose i : ℤ) := by
  have halt : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * ((m + 1).choose i : ℤ) =
      (-1 : ℤ) ^ k * (m.choose k : ℤ) := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]; push_cast; rw [pow_succ']; ring
  have hpos : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), ((m + 1).choose i : ℤ) =
      2 * ∑ i ∈ Finset.range (k + 1), (m.choose i : ℤ) - (m.choose k : ℤ) := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun i ↦ (m.choose i : ℤ)), ih,
        Nat.choose_succ_succ]; push_cast; ring
  have hrew : ∀ i ∈ Finset.range (t' + 1),
      ((m + 1).choose i : ℤ) * (1 - (-1 : ℤ) ^ (t' + 1 - i)) =
        ((m + 1).choose i : ℤ) + (-1 : ℤ) ^ t' * ((-1 : ℤ) ^ i * ((m + 1).choose i : ℤ)) :=
    fun i hi ↦ by rw [neg_one_pow_sub (by have := Finset.mem_range.mp hi; omega), pow_succ']; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hpos, halt,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]; ring

/-- Exact alternating binomial formula for binary $N^+(n, t)$ ($1 \le n$, $|\alpha| = 2$):
$$N^+(n, t) = \sum_{i = 0}^{t - 1} \binom{n + t}{i} \bigl(1 - (-1)^{t - i}\bigr).$$ -/
theorem insertionBallInterMax_eq {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {n t : ℕ} (hn : 1 ≤ n) :
    (insertionBallInterMax α n t : ℤ) =
      ∑ i ∈ Finset.range t, ((n + t).choose i : ℤ) * (1 - (-1 : ℤ) ^ (t - i)) := by
  cases t with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Nat.cast_eq_zero, insertionBallInterMax_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun p hp ↦ ?_)
    have hne := (Finset.mem_filter.mp hp).2; simp [insertionBall_zero, hne.symm]
  | succ t' =>
    rw [insertionBallInterMax_eq_two_mul_card_insertionBall hα hn (by omega)]; push_cast
    rw [show n + (t' + 1) - 1 = n + t' by omega, show n + (t' + 1) = n + t' + 1 by omega]
    exact (sum_range_choose_one_sub_neg_one (n + t') t').symm

/-- Exact formula for binary $t = 2$ maximum insertion-ball intersection
($1 \le n$, $|\alpha| = 2$): `insertionBallInterMax α n 2 = 2 * n + 4`. -/
theorem insertionBallInterMax_two {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {n : ℕ} (hn : 1 ≤ n) :
    insertionBallInterMax α n 2 = 2 * n + 4 := by
  rw [insertionBallInterMax_eq_two_mul_card_insertionBall hα hn (by omega),
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right]; omega

/-- Exact formula for binary $t = 2, l = 2$ maximum insertion-ball intersection ($2 \le n$,
$|\alpha| = 2$): `insertionBallInterDistMax α n 2 2 = 6`. -/
theorem insertionBallInterDistMax_two_two {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {n : ℕ} (hn : 2 ≤ n) :
    insertionBallInterDistMax α n 2 2 = 6 := by
  have h := insertionBallInterDistMax_eq hα (n := n) (t := 2) (l := 2) hn le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, zero_add, Finset.range_one,
    Nat.choose_zero_right, mul_one, show (4 : ℕ).choose 2 = 6 by decide, Nat.choose_self] at h
  omega

/-! ### 5. Positive and sharpness witnesses over `Bool` -/

/-- Positive witness on `Bool`: at `n = 4, t = 2`, `insertionBallInterMax Bool 4 2 = 12`. -/
theorem insertionBallInterMax_bool_four_two : insertionBallInterMax Bool 4 2 = 12 := by
  simpa using insertionBallInterMax_two (α := Bool) Fintype.card_bool (n := 4) (by omega)

/-- Sharpness witness for `1 ≤ n`: at `n = 0, t = 2`, `insertionBallInterMax Bool 0 2 = 0 ≠ 4`. -/
theorem insertionBallInterMax_bool_zero_two :
    insertionBallInterMax Bool 0 2 = 0 ∧
      (insertionBallInterMax Bool 0 2 : ℤ) ≠
        ∑ i ∈ Finset.range 2, ((0 + 2).choose i : ℤ) * (1 - (-1 : ℤ) ^ (2 - i)) := by
  have h0 : insertionBallInterMax Bool 0 2 = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun p hp ↦
    by rw [Finset.mem_filter, Finset.mem_product, mem_wordsOfLength, mem_wordsOfLength] at hp
       exact absurd ((length_eq_zero_iff.mp hp.1.1).trans (length_eq_zero_iff.mp hp.1.2).symm)
         hp.2)
  exact ⟨h0, by rw [h0]; norm_num [Finset.sum_range_succ]⟩

/-- Positive witness on `Bool`: at `n = 4, t = 2, l = 2`,
`insertionBallInterDistMax Bool 4 2 2 = 6`. -/
theorem insertionBallInterDistMax_bool_four_two_two :
    insertionBallInterDistMax Bool 4 2 2 = 6 :=
  insertionBallInterDistMax_two_two Fintype.card_bool (by omega)

/-- Sharpness witnesses for `l ≤ n` and `l ≤ t`: when `n = 1 < 2 = l` or `t = 1 < 2 = l`,
`insertionBallInterDistMax Bool n t l = 0`. -/
theorem insertionBallInterDistMax_bool_sharpness :
    insertionBallInterDistMax Bool 1 2 2 = 0 ∧ insertionBallInterDistMax Bool 3 1 2 = 0 := by
  refine ⟨Nat.eq_zero_of_le_zero (Finset.sup_le fun p hp ↦ ?_),
    Nat.eq_zero_of_le_zero (Finset.sup_le fun p hp ↦ ?_)⟩
  · rw [Finset.mem_filter, Finset.mem_product, mem_wordsOfLength, mem_wordsOfLength] at hp
    have := levenshteinWordDist_le_length p.1 p.2; omega
  · rw [Finset.mem_filter, Finset.mem_product, mem_wordsOfLength, mem_wordsOfLength] at hp
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro z hz
    have := (inter_insertionBall_nonempty_iff (hp.1.1.trans hp.1.2.symm) 1).mp ⟨z, hz⟩; omega

/-- Concrete Type-A confusable pair on `Bool` attaining radius-`1` intersection
cardinality `2`. -/
theorem typeAConfusable_bool_witness :
    TypeAConfusable [false, true, false] [false, false, true] ∧
      (insertionBall [false, true, false] 1 ∩ insertionBall [false, false, true] 1).card = 2 := by
  have hconf : TypeAConfusable ([false, true, false] : List Bool) [false, false, true] :=
    ⟨[false], [], true, false, 2, by decide, by omega, rfl, rfl⟩
  exact ⟨hconf,
    (card_inter_insertionBall_eq_two_iff_typeAConfusable (hlen := by rfl) (by decide)).mpr hconf⟩

/-- Concrete non-Type-A confusable pair on `Bool` with empty radius-`1` intersection. -/
theorem not_typeAConfusable_bool_witness :
    ¬ TypeAConfusable [false, false, false] [true, true, true] ∧
      (insertionBall [false, false, false] 1 ∩ insertionBall [true, true, true] 1).card = 0 := by
  have hd : levenshteinWordDist ([false, false, false] : List Bool) [true, true, true] = 3 := by
    have hlcs := lcsLength_replicate_append (a := false) (b := true) (by decide) 3 3 []
    change ([false, false, false] : List Bool).lcsLength [true, true, true] = 0 at hlcs
    rw [levenshteinWordDist_def, hlcs]; simp
  refine ⟨fun h ↦ by have := h.levenshteinWordDist_eq_one; omega, Finset.card_eq_zero.mpr ?_⟩
  rw [← Finset.not_nonempty_iff_eq_empty,
    inter_insertionBall_nonempty_iff (x := [false, false, false]) (y := [true, true, true])
      (by rfl) 1]; omega

end List
